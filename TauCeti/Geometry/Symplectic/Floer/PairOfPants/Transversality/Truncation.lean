/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.UniformFamily
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Family
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.CompactFamily
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.ExtendedOperator
import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent.Truncation

/-!
# Truncating Floer data on the pair of pants

The conformal Floer section on the pair of pants `S = ℂ ∖ {0, 1}`, with its cylindrical metric, is
`C^(n+1)` if the almost complex structures `J(z, y)` and the zeroth-order term of the Floer operator
are uniformly `C^(n+1)` in the target point `y` over `S`
(`TauCeti.SymplecticForm.contDiff_floerConformalSection_of_isUniformlyContDiffOn`). Smooth data on a
symplectic vector space `V` need not satisfy such bounds, since `V` is not compact. For the study of
solutions with values in a compact set `B` the data may be changed away from `B`.

Let `K` be a perturbation which is `H_r(t) dt` far out on every end `r`, and let `J` depend there
only on `t` and `y`. With a smooth compactly supported function `χ` equal to `1` near `B`, this file
replaces `K` by `χ K` and `J(z, y)` by `J(z, χ(y) y)`. Then all derivatives in `y` of the new
almost complex structures and of the new zeroth-order term, in the orthonormal frame of the
cylindrical metric, are bounded uniformly over `S`: over the compact core of `S` because these maps
are constant in `y` off a compact set, and on the ends because they belong there to a compact family
of such maps. For the zeroth-order term, which has a factor `ρ^(-1/2)` for the cylindrical weight
`ρ`, the second point uses that the form `dt` of an end is bounded in the cylindrical metric.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_pairOfPantsFamily_eventually_nhdsSet_eq_and_isUniformlyContDiffOn`: for a smooth family of
  data `(J_p, K_p)` that agree on the ends, a smooth family of data equal to them near `B`, zero
  over the punctures, and bounded in `J_p`, for which `J_p` and the zeroth-order term of the Floer
  operator in the orthonormal frame are uniformly `C^n` in the target point for every `n` and `p`.
* `exists_isCompactlyVaryingFloerFamily_eventually_nhdsSet_eq`: for a family of almost complex
  structures, the truncated structures are almost complex, and the truncated data form a family that
  varies over a compact subset of `S`, to which the results on the conformal Floer section of such
  families apply.
* `exists_almostComplexStructure_pairOfPants_eventually_nhdsSet_eq_and_bounds`: truncated
  data which are again a perturbation, Hamiltonians at the ends and almost complex structures, with
  globally Lipschitz Hamiltonian vector fields and uniform bounds.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.1 and Appendix B.
-/

public section

open Filter Function Set Topology
open TauCeti.ConformalSobolev TauCeti.ThricePuncturedSphere
open scoped NNReal

namespace TauCeti.SymplecticForm

open Floer

/-- **Uniform bounds from the core and the ends.** Let `F(z, y)` be smooth on `S × V`, for the pair
of pants `S = ℂ ∖ {0, 1}`, and constant in `y` off a compact set `D`, for every `z ∈ S`. Suppose
that beyond the height `T` of every end `r`, for angles in `[0, 1)`, the map `F(z, ·)` is one of the
maps `Φ_r(p, ·)` of a smooth family, for a parameter `p` in a compact set `Q`. Then the derivatives
in `y` of any order of `F` are bounded uniformly in `z ∈ S`. -/
private theorem exists_forall_norm_iteratedFDeriv_le {V Y P : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup P]
    [NormedSpace ℝ P] {F : ℝ × ℝ → V → Y} {D : Set V} {Φ : Puncture → P → V → Y} {Q : Set P} {T : ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry F) (thricePuncturedSphereReal ×ˢ univ)) (hD : IsCompact D)
    (hFD : ∀ z ∈ thricePuncturedSphereReal, ∃ c, ∀ y ∉ D, F z y = c)
    (hΦ : ∀ r, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Φ r))) (hQ : IsCompact Q)
    (hΦD : ∀ r, ∀ p ∈ Q, ∃ c, ∀ y ∉ D, Φ r p y = c)
    (hend : ∀ r, ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → ζ.2 ∈ Ico (0 : ℝ) 1 →
      ∃ p ∈ Q, F (positiveEndChart r ζ) = Φ r p) (k : ℕ) :
    ∃ C : ℝ≥0, ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖iteratedFDeriv ℝ k (F z) y‖ ≤ C := by
  have hk : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hcore := preimage_truncation_subset_thricePuncturedSphereReal T
  obtain ⟨C, hC⟩ := (hF.of_le hk).exists_forall_norm_iteratedFDeriv_le_of_isCompact
    isOpen_thricePuncturedSphereReal (isCompact_preimage_truncation T) hcore hD
      fun z hz ↦ hFD z (hcore hz)
  choose C' hC' using fun r ↦ ((hΦ r).of_le hk).contDiffOn
    |>.exists_forall_norm_iteratedFDeriv_le_of_isCompact isOpen_univ hQ (subset_univ Q) hD (hΦD r)
  refine ⟨C ⊔ Finset.univ.sup C', fun z hz y ↦ ?_⟩
  obtain h | h := subset_preimage_truncation_union_iUnion_image_positiveEndChart T hz
  · exact (hC z h y).trans (mod_cast le_sup_left)
  · obtain ⟨r, ζ, ⟨hζ, hζ'⟩, rfl⟩ := mem_iUnion.1 h
    obtain ⟨p, hp, hFp⟩ := hend r ζ (le_of_lt hζ) hζ'
    rw [hFp]
    exact (hC' r p hp y).trans (mod_cast (Finset.le_sup (Finset.mem_univ r)).trans le_sup_right)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ} {J : ℝ × ℝ → V → V →L[ℝ] V}
  {Je : Puncture → ℝ → V → V →L[ℝ] V} {B : Set V} {χ : V → ℝ}

/-- The model on an end `r` of the zeroth-order term of the truncated data: for `p = ((a, b), τ, t)`
it is `-a X_{χ H_r(τ)}(y) - J_r(t, χ(y) y) (b X_{χ H_r(τ)}(y))`. -/
private noncomputable def endModel (ω : SymplecticForm V) (H : Puncture → ℝ → V → ℝ)
    (Je : Puncture → ℝ → V → V →L[ℝ] V) (χ : V → ℝ) (r : Puncture) (p : (ℝ × ℝ) × ℝ × ℝ) (y : V) :
    V :=
  -(p.1.1 • ω.hamiltonianVectorField (fun y ↦ χ y * H r p.2.1 y) y) -
    Je r p.2.2 (χ y • y) (p.1.2 • ω.hamiltonianVectorField (fun y ↦ χ y * H r p.2.1 y) y)

private theorem contDiff_endModel (ω : SymplecticForm V) {r : Puncture}
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry (H r))) (hJe : ContDiff ℝ (⊤ : ℕ∞) (uncurry (Je r)))
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) : ContDiff ℝ (⊤ : ℕ∞) (uncurry (endModel ω H Je χ r)) := by
  have hHχ : ContDiff ℝ ((⊤ : ℕ∞) + 1) (uncurry fun t y ↦ χ y * H r t y) :=
    (hχ.comp contDiff_snd).mul hH
  have hX : ContDiff ℝ (⊤ : ℕ∞) fun q : ((ℝ × ℝ) × ℝ × ℝ) × V ↦
      ω.hamiltonianVectorField (fun y ↦ χ y * H r q.1.2.1 y) q.2 :=
    (ω.contDiff_hamiltonianVectorField_uncurry hHχ).comp (contDiff_fst.snd.fst.prodMk contDiff_snd)
  have hJq : ContDiff ℝ (⊤ : ℕ∞) fun q : ((ℝ × ℝ) × ℝ × ℝ) × V ↦ Je r q.1.2.2 (χ q.2 • q.2) :=
    hJe.comp (contDiff_fst.snd.snd.prodMk ((hχ.comp contDiff_snd).smul contDiff_snd))
  exact (contDiff_fst.fst.fst.smul hX).neg.sub (hJq.clm_apply (contDiff_fst.fst.snd.smul hX))

/-- The zeroth-order term of the Floer operator, for Hamiltonians multiplied by a function `χ` of
the target point, on an end of the pair of pants: it is a member of the compact family of the
models `endModel`. -/
private theorem exists_floerConformalZerothOrder_eq_endModel (ω : SymplecticForm V) {r : Puncture}
    (hKH : ∀ w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : Periodic (H r) 1)
    {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) (hζ' : ζ.2 ∈ Ico (0 : ℝ) 1)
    (hJeq : J (positiveEndChart r ζ) = Je r ζ.2) (χ : V → ℝ) :
    ∃ p ∈ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ω.floerConformalZerothOrder cylindricalWeight (fun z y ↦ J z (χ y • y))
        (fun z y ↦ χ y * K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ χ y * K (Complex.equivRealProdCLM.symm z) y Complex.I) (positiveEndChart r ζ) =
          endModel ω H Je χ r p := by
  set z := positiveEndChart r ζ
  set c := (√(cylindricalWeight z))⁻¹
  set θ := r.endAngularForm (Complex.equivRealProdCLM.symm z)
  set τ := (r.endCoord (Complex.equivRealProdCLM.symm z)).im
  have hτ : H r τ = H r (Int.fract τ) := by
    have h := hH.sub_int_mul_eq (x := τ) ⌊τ⌋
    rw [mul_one] at h
    exact h.symm
  have hKζ (v : ℂ) : (fun y ↦ χ y * K (Complex.equivRealProdCLM.symm z) y v) =
      fun y ↦ θ v * (χ y * H r (Int.fract τ) y) := funext fun y ↦ by
    rw [perturbation_positiveEndChart_eq_mul_of_le hKH hζ, ← hτ]
    ring
  have hθ (v : ℂ) (hv : ‖v‖ ≤ 1) : c * θ v ∈ Icc (-1 : ℝ) 1 :=
    abs_le.1 (abs_inv_sqrt_cylindricalWeight_mul_endAngularForm_le r
      (equivRealProdCLM_symm_positiveEndChart_ne_endCenter r ζ) hv)
  refine ⟨((c * θ 1, c * θ Complex.I), Int.fract τ, ζ.2), ⟨⟨hθ 1 (by simp), hθ _ (by simp)⟩,
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, Ico_subset_Icc_self hζ'⟩, funext fun y ↦ ?_⟩
  rw [ω.floerConformalZerothOrder_eq_of_eq_const_mul cylindricalWeight _ (hKζ 1) (hKζ Complex.I)]
  simp only [endModel, hJeq, c]

omit [FiniteDimensional ℝ V] in
/-- The derivatives of the truncated endomorphisms `J(z, χ(y) y)` in the target point are bounded
over the pair of pants, in every order: they are constant in `y` off the support of `χ`, and on the
ends they are the maps `J_r(t, χ(y) y)` for `t` in a compact interval. -/
private theorem exists_forall_norm_iteratedFDeriv_comp_smul_le
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z y ↦ J z (χ y • y))
      (thricePuncturedSphereReal ×ˢ univ))
    (hJe : ∀ r, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Je r))) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (k : ℕ) :
    ∃ C : ℝ≥0, ∀ z ∈ thricePuncturedSphereReal, ∀ y,
      ‖iteratedFDeriv ℝ k (fun y ↦ J z (χ y • y)) y‖ ≤ C := by
  have hχ0 {y : V} (hy : y ∉ tsupport χ) : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
  exact exists_forall_norm_iteratedFDeriv_le (T := T₀)
    (Φ := fun r (t : ℝ) y ↦ Je r t (χ y • y)) (Q := Icc 0 1) hJ hχc.isCompact
    (fun z _ ↦ ⟨J z 0, fun y hy ↦ by simp only [hχ0 hy, zero_smul]⟩)
    (fun r ↦ (hJe r).comp (contDiff_fst.prodMk ((hχ.comp contDiff_snd).smul contDiff_snd)))
    isCompact_Icc (fun r t _ ↦ ⟨Je r t 0, fun y hy ↦ by simp only [hχ0 hy, zero_smul]⟩)
    (fun r ζ hζ hζ' ↦ ⟨ζ.2, Ico_subset_Icc_self hζ', by simp only [hJeq r ζ hζ]⟩) k

/-- The derivatives in the target point of the zeroth-order term of the truncated data are bounded
over the pair of pants, in every order: the term vanishes off the support of `χ`, and on the ends it
runs through the compact family of the models `endModel`. -/
private theorem exists_forall_norm_iteratedFDeriv_floerConformalZerothOrder_le
    (ω : SymplecticForm V)
    (hKH : ∀ r w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : ∀ r, Periodic (H r) 1)
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (ω.floerConformalZerothOrder cylindricalWeight
        (fun z y ↦ J z (χ y • y)) (fun z y ↦ χ y * K (Complex.equivRealProdCLM.symm z) y 1)
        fun z y ↦ χ y * K (Complex.equivRealProdCLM.symm z) y Complex.I))
      (thricePuncturedSphereReal ×ˢ univ))
    (hHs : ∀ r, ContDiff ℝ (⊤ : ℕ∞) (uncurry (H r)))
    (hJe : ∀ r, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Je r))) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (k : ℕ) :
    ∃ C : ℝ≥0, ∀ z ∈ thricePuncturedSphereReal, ∀ y,
      ‖iteratedFDeriv ℝ k (ω.floerConformalZerothOrder cylindricalWeight
        (fun z y ↦ J z (χ y • y)) (fun z y ↦ χ y * K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ χ y * K (Complex.equivRealProdCLM.symm z) y Complex.I) z) y‖ ≤ C := by
  have hX (k : V → ℝ) {y : V} (hy : y ∉ tsupport χ) :
      ω.hamiltonianVectorField (fun y ↦ χ y * k y) y = 0 :=
    ω.hamiltonianVectorField_eq_zero_of_notMem_tsupport fun h ↦ hy (tsupport_mul_subset_left h)
  exact exists_forall_norm_iteratedFDeriv_le (T := T₀) (Φ := endModel ω H Je χ) hG hχc.isCompact
    (fun z _ ↦ ⟨0, fun _ hy ↦ ω.floerConformalZerothOrder_mul_eq_zero _ _ _ _ z hy⟩)
    (fun r ↦ contDiff_endModel ω (hHs r) (hJe r) hχ)
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
    (fun r p _ ↦ ⟨0, fun y hy ↦ by
      simp only [endModel, hX _ hy, smul_zero, map_zero, neg_zero, sub_zero]⟩)
    (fun r ζ hζ hζ' ↦
      ω.exists_floerConformalZerothOrder_eq_endModel (hKH r) (hH r) hζ hζ' (hJeq r ζ hζ) χ) k

/-- Multiplying the Hamiltonians by a compactly supported function `χ` of the target point, and
composing the endomorphisms with `y ↦ χ(y) y`, gives smooth data for which all derivatives in the
target point of the endomorphisms and of the zeroth-order term of the Floer operator in the
orthonormal frame are bounded over the pair of pants. -/
private theorem contDiffOn_and_exists_forall_norm_iteratedFDeriv_cutoff_le (ω : SymplecticForm V)
    (hKH : ∀ r w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : ∀ r, Periodic (H r) 1)
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry J) (thricePuncturedSphereReal ×ˢ univ))
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) :
    let J₁ : ℝ × ℝ → V → V →L[ℝ] V := fun z y ↦ J z (χ y • y)
    let K₁ : ℂ → ℝ × ℝ → V → ℝ := fun v z y ↦ χ y * K (Complex.equivRealProdCLM.symm z) y v
    let G₁ := ω.floerConformalZerothOrder cylindricalWeight J₁ (K₁ 1) (K₁ Complex.I)
    ContDiffOn ℝ (⊤ : ℕ∞) (uncurry J₁) (thricePuncturedSphereReal ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (K₁ 1)) (thricePuncturedSphereReal ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (K₁ Complex.I)) (thricePuncturedSphereReal ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry G₁) (thricePuncturedSphereReal ×ˢ univ) ∧
      ∀ k, ∃ C : ℝ≥0, ∀ z ∈ thricePuncturedSphereReal, ∀ y,
        ‖iteratedFDeriv ℝ k (J₁ z) y‖ ≤ C ∧ ‖iteratedFDeriv ℝ k (G₁ z) y‖ ≤ C := by
  intro J₁ K₁ G₁
  have hJ₁ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry J₁) (thricePuncturedSphereReal ×ˢ univ) :=
    hJ.comp (contDiff_fst.prodMk ((hχ.comp contDiff_snd).smul contDiff_snd)).contDiffOn
      fun q hq ↦ ⟨hq.1, mem_univ _⟩
  have hKs₁ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (K₁ 1)) (thricePuncturedSphereReal ×ˢ univ) :=
    (hχ.comp contDiff_snd).contDiffOn.mul hKs
  have hKt₁ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (K₁ Complex.I)) (thricePuncturedSphereReal ×ˢ univ) :=
    (hχ.comp contDiff_snd).contDiffOn.mul hKt
  have hG₁ := ω.contDiffOn_uncurry_floerConformalZerothOrder (n := (⊤ : ℕ∞))
    isOpen_thricePuncturedSphereReal contDiffOn_cylindricalWeight
    (fun z hz ↦ isWeight_cylindricalWeight.pos z hz) hJ₁ (by simpa using hKs₁) (by simpa using hKt₁)
  have hJe (r : Puncture) : ContDiff ℝ (⊤ : ℕ∞) (uncurry (Je r)) :=
    contDiff_uncurry_of_forall_positiveEndChart_eq hJ (hJeq r)
  refine ⟨hJ₁, hKs₁, hKt₁, hG₁, fun k ↦ ?_⟩
  obtain ⟨C, hC⟩ := exists_forall_norm_iteratedFDeriv_comp_smul_le hJeq hJ₁ hJe hχ hχc k
  obtain ⟨C', hC'⟩ := ω.exists_forall_norm_iteratedFDeriv_floerConformalZerothOrder_le hKH hH hJeq
    hG₁ (fun r ↦ contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH r) (hH r) hKs hKt) hJe hχ
    hχc k
  exact ⟨C ⊔ C', fun z hz y ↦ ⟨(hC z hz y).trans (mod_cast le_sup_left),
    (hC' z hz y).trans (mod_cast le_sup_right)⟩⟩

/-- For the truncated data of
`TauCeti.SymplecticForm.contDiffOn_and_exists_forall_norm_iteratedFDeriv_cutoff_le`, the
endomorphisms and the zeroth-order term of the Floer operator in the orthonormal frame are uniformly
`C^n` in the target point over the pair of pants, for every `n`. -/
private theorem isUniformlyContDiffOn_cutoff (ω : SymplecticForm V)
    (hKH : ∀ r w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : ∀ r, Periodic (H r) 1)
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry J) (thricePuncturedSphereReal ×ˢ univ))
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) :
    let J₁ : ℝ × ℝ → V → V →L[ℝ] V := fun z y ↦ J z (χ y • y)
    let K₁ : ℂ → ℝ × ℝ → V → ℝ := fun v z y ↦ χ y * K (Complex.equivRealProdCLM.symm z) y v
    ContDiffOn ℝ (⊤ : ℕ∞) (uncurry J₁) (thricePuncturedSphereReal ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (K₁ 1)) (thricePuncturedSphereReal ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (K₁ Complex.I)) (thricePuncturedSphereReal ×ˢ univ) ∧
      (∃ C : ℝ≥0, ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖J₁ z y‖ ≤ C) ∧
      ∀ n, IsUniformlyContDiffOn n thricePuncturedSphereReal univ J₁ ∧
        IsUniformlyContDiffOn n thricePuncturedSphereReal univ
          (ω.floerConformalZerothOrder cylindricalWeight J₁ (K₁ 1) (K₁ Complex.I)) := by
  intro J₁ K₁
  have hSo := isOpen_thricePuncturedSphereReal
  obtain ⟨hJ₁, hKs₁, hKt₁, hG₁, hb⟩ :=
    ω.contDiffOn_and_exists_forall_norm_iteratedFDeriv_cutoff_le hKH hH hJeq hKs hKt hJ hχ hχc
  refine ⟨hJ₁, hKs₁, hKt₁, (hb 0).imp fun C hC z hz y ↦ by simpa using (hC z hz y).1, fun n ↦
    ⟨.of_norm_iteratedFDeriv_le hSo isOpen_univ convex_univ (hJ₁.of_le (mod_cast le_top))
      fun k _ _ ↦ ?_, .of_norm_iteratedFDeriv_le hSo isOpen_univ convex_univ
        (hG₁.of_le (mod_cast le_top)) fun k _ _ ↦ ?_⟩⟩
  · exact (hb k).elim fun C h ↦ ⟨C, fun z hz y _ ↦ (h z hz y).1⟩
  · exact (hb k).elim fun C h ↦ ⟨C, fun z hz y _ ↦ (h z hz y).2⟩

/-- **Truncated families of Floer data on the pair of pants.** For parameters `p` in a set `O` let
`K_p` be a perturbation which is `H_r(t) dt` beyond the height `T₀` of every end `r` of the pair of
pants `S = ℂ ∖ {0, 1}`, for one-periodic Hamiltonians `H_r` that do not depend on `p`, and let
`J_p(z, y)` be a family of endomorphisms which beyond `T₀`, read in the positive end charts, is
`J_r(t, y)`; both are smooth on `O × S × V`. For a compact set `B` there are data `J'_p`,
`K'_{s,p}`, `K'_{t,p}`, smooth on `O × S × V` and zero for `z ∉ S`, that agree with `J_p` and the
components of `K_p` for `y` near `B` and `z ∈ S`, with a neighbourhood of `B` that does not depend
on `p`. For every `p ∈ O` the structure `J'_p` is bounded and, for every `n`, both `J'_p` and the
zeroth-order term of the Floer operator, in the orthonormal frame of the cylindrical weight, are
uniformly `C^n` in `y` over `S`. The values of `J'_p` over `S` are values of `J_p`, so `J'_p` is
almost complex if `J_p` is, and over the points where the data at two parameters agree, the new data
at these parameters agree. -/
theorem exists_pairOfPantsFamily_eventually_nhdsSet_eq_and_isUniformlyContDiffOn {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {O : Set P} {K : P → ℂ → V → ℂ →L[ℝ] ℝ}
    {J : P → ℝ × ℝ → V → V →L[ℝ] V} (ω : SymplecticForm V)
    (hKH : ∀ p ∈ O, ∀ r w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K p w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : ∀ r, Periodic (H r) 1)
    (hJeq : ∀ p ∈ O, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J p (positiveEndChart r ζ) = Je r ζ.2)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry J)) ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hB : IsCompact B) :
    ∃ (J' : P → ℝ × ℝ → V → V →L[ℝ] V) (Ks' Kt' : P → ℝ × ℝ → V → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry J')) ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Ks')) ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Kt')) ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ) ∧
      (∀ p, ∀ z ∉ thricePuncturedSphereReal, J' p z = 0 ∧ Ks' p z = 0 ∧ Kt' p z = 0) ∧
      (∀ᶠ y in 𝓝ˢ B, ∀ p, ∀ z ∈ thricePuncturedSphereReal, J' p z y = J p z y ∧
        Ks' p z y = K p (Complex.equivRealProdCLM.symm z) y 1 ∧
        Kt' p z y = K p (Complex.equivRealProdCLM.symm z) y Complex.I) ∧
      (∀ p, ∀ z ∈ thricePuncturedSphereReal, range (J' p z) ⊆ range (J p z)) ∧
      (∀ p q z, J p z = J q z →
        K p (Complex.equivRealProdCLM.symm z) = K q (Complex.equivRealProdCLM.symm z) →
        J' p z = J' q z ∧ Ks' p z = Ks' q z ∧ Kt' p z = Kt' q z) ∧
      ∀ p ∈ O, (∃ C, ∀ z y, ‖J' p z y‖ ≤ C) ∧
        ∀ n, IsUniformlyContDiffOn n thricePuncturedSphereReal univ (J' p) ∧
          IsUniformlyContDiffOn n thricePuncturedSphereReal univ
            (ω.floerConformalZerothOrder cylindricalWeight (J' p) (Ks' p) (Kt' p)) := by
  set S := thricePuncturedSphereReal
  obtain ⟨χ, hχ, -, hχ1, hχc, -⟩ := hB.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ
    (subset_univ B)
  -- Truncate the data at every parameter, and extend them by zero to the punctures.
  let J₁ : P → ℝ × ℝ → V → V →L[ℝ] V := fun p z y ↦ J p z (χ y • y)
  let K₁ : ℂ → P → ℝ × ℝ → V → ℝ := fun v p z y ↦ χ y * K p (Complex.equivRealProdCLM.symm z) y v
  have hJ₁ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry J₁)) ((O ×ˢ S) ×ˢ univ) :=
    hJ.comp (contDiff_fst.prodMk ((hχ.comp contDiff_snd).smul contDiff_snd)).contDiffOn
      fun q hq ↦ ⟨hq.1, mem_univ _⟩
  have hχ' : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × V ↦ χ q.2) ((O ×ˢ S) ×ˢ univ) :=
    (hχ.comp contDiff_snd).contDiffOn
  refine ⟨fun p ↦ S.indicator (J₁ p), fun p ↦ S.indicator (K₁ 1 p),
    fun p ↦ S.indicator (K₁ Complex.I p),
    hJ₁.congr fun q hq ↦ congrFun (indicator_of_mem hq.1.2 _) _,
    (hχ'.mul hKs).congr fun q hq ↦ congrFun (indicator_of_mem hq.1.2 _) _,
    (hχ'.mul hKt).congr fun q hq ↦ congrFun (indicator_of_mem hq.1.2 _) _,
    fun p z hz ↦ ⟨indicator_of_notMem hz _, indicator_of_notMem hz _, indicator_of_notMem hz _⟩,
    (eventually_nhdsSet_iff_forall.2 hχ1).mono fun y hy p z hz ↦ by simp [hz, J₁, K₁, hy],
    fun p z hz ↦ ?_, fun p q z h₁ h₂ ↦ ?_, fun p hp ↦ ?_⟩
  · simp only [indicator_of_mem hz]
    exact range_subset_iff.2 fun y ↦ mem_range_self _
  · by_cases hz : z ∈ S <;> simp [hz, J₁, K₁, h₁, h₂]
  have hs : MapsTo (Prod.mk p) S (O ×ˢ S) := fun _ ↦ mk_mem_prod hp
  obtain ⟨-, -, -, ⟨C, hC⟩, hu⟩ := ω.isUniformlyContDiffOn_cutoff (hKH p hp) hH (hJeq p hp)
    (hKs.comp_prodMap_prodMk_right hs) (hKt.comp_prodMap_prodMk_right hs)
    (hJ.comp_prodMap_prodMk_right hs) hχ hχc
  refine ⟨⟨C, fun z y ↦ ?_⟩, fun n ↦ ⟨(hu n).1.congr isOpen_univ fun z hz y _ ↦
    congrFun (indicator_of_mem hz _) y, (hu n).2.congr isOpen_univ fun z hz y _ ↦ ?_⟩⟩
  · by_cases hz : z ∈ S
    · simpa [hz] using hC z hz y
    · simp [hz]
  · simp only [floerConformalZerothOrder_def, floerZerothOrder_def,
      indicator_of_mem (show z ∈ S from hz), J₁, K₁]

/-- **Truncated families of Floer data vary over a compact set.** For parameters `p` in an open set
`O` let `(K_p, J_p)` be smooth data on the pair of pants `S = ℂ ∖ {0, 1}`, for almost complex
structures `J_p(z, y)`, which beyond the height `T₀` on the ends are `H_r(t) dt` and `J_r(t, y)`,
for one-periodic Hamiltonians `H_r`, independently of `p`. For a compact set `B` there are data
`J'_p`, `K'_{s,p}`, `K'_{t,p}` that agree with them for `y` near `B` and `z ∈ S`, with a
neighbourhood of `B` that does not depend on `p`, such that

* `J'_p(z, y)² = -1` for `p ∈ O` and `z ∈ S`;
* for every base parameter in `O` and every order of smoothness, the new data are a family that
  varies over a compact subset of `S`
  (`TauCeti.SymplecticForm.IsCompactlyVaryingFloerFamily`), namely the compact core;
* for every `p ∈ O` the structure `J'_p` is bounded and, for every `n`, both `J'_p` and the
  zeroth-order term of the Floer operator, in the orthonormal frame of the cylindrical weight, are
  uniformly `C^n` in `y` over `S`. -/
theorem exists_isCompactlyVaryingFloerFamily_eventually_nhdsSet_eq {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {O : Set P} {K : P → ℂ → V → ℂ →L[ℝ] ℝ}
    {J : P → ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} (ω : SymplecticForm V) (hO : IsOpen O)
    (hKH : ∀ p ∈ O, ∀ r w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K p w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : ∀ r, Periodic (H r) 1)
    (hJeq : ∀ p ∈ O, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J p (positiveEndChart r ζ) = Je r ζ.2)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap)
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hB : IsCompact B) :
    ∃ (J' : P → ℝ × ℝ → V → V →L[ℝ] V) (Ks' Kt' : P → ℝ × ℝ → V → ℝ),
      (∀ᶠ y in 𝓝ˢ B, ∀ p, ∀ z ∈ thricePuncturedSphereReal,
        J' p z y = (J p z y).toLinearMap.toContinuousLinearMap ∧
          Ks' p z y = K p (Complex.equivRealProdCLM.symm z) y 1 ∧
          Kt' p z y = K p (Complex.equivRealProdCLM.symm z) y Complex.I) ∧
      (∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ y,
        J' p z y ∘L J' p z y = -ContinuousLinearMap.id ℝ V) ∧
      (∀ p ∈ O, ∀ n, IsCompactlyVaryingFloerFamily ω thricePuncturedSphereReal cylindricalWeight
        (Complex.equivRealProdCLM.symm ⁻¹' truncation (max T₀ 2)) O p n J' Ks' Kt') ∧
      ∀ p ∈ O, (∃ C, ∀ z y, ‖J' p z y‖ ≤ C) ∧
        ∀ n, IsUniformlyContDiffOn n thricePuncturedSphereReal univ (J' p) ∧
          IsUniformlyContDiffOn n thricePuncturedSphereReal univ
            (ω.floerConformalZerothOrder cylindricalWeight (J' p) (Ks' p) (Kt' p)) := by
  have hle (n : ℕ) : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  obtain ⟨J', Ks', Kt', hJ', hKs', hKt', h0, hag, hJr, hJK, hu⟩ :=
    ω.exists_pairOfPantsFamily_eventually_nhdsSet_eq_and_isUniformlyContDiffOn hKH hH
      (J := fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
      (Je := fun r t y ↦ (Je r t y).toLinearMap.toContinuousLinearMap)
      (fun p hp r ζ hζ ↦ by simp only [hJeq p hp r ζ hζ]) hKs hKt hJ hB
  refine ⟨J', Ks', Kt', hag, fun p _ z hz y ↦ ?_, fun p hp n ↦ ?_, hu⟩
  · obtain ⟨y', hy'⟩ := hJr p z hz (mem_range_self y)
    simpa only [← hy', ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using
      (J p z y').toContinuousLinearMap_mul_self
  obtain ⟨hM, hu⟩ := hu p hp
  obtain ⟨hJd, ⟨K, hK⟩, -⟩ := ((hu 1).1.isUniformlyC1On one_ne_zero)
    |>.forall_hasFDerivAt_and_exists_norm_fderiv_le_and_uniformEquicontinuous
      fun z hz ↦ (h0 p z hz).1
  obtain ⟨hGd, ⟨L, hL⟩, -⟩ := ((hu 1).2.isUniformlyC1On one_ne_zero)
    |>.forall_hasFDerivAt_and_exists_norm_fderiv_le_and_uniformEquicontinuous fun z hz ↦ by
      ext1 y
      simp [floerConformalZerothOrder_def, floerZerothOrder_def, h0 p z hz]
  exact
    { isOpen := hO
      base_mem := hp
      isCompact := isCompact_preimage_truncation _
      subset := preimage_truncation_subset_thricePuncturedSphereReal _
      contDiffOn_structure := hJ'.of_le (mod_cast hle (n + 1))
      contDiffOn_ds := hKs'.of_le (mod_cast hle (n + 2))
      contDiffOn_dt := hKt'.of_le (mod_cast hle (n + 2))
      eq_base := fun q hq z hz hzT ↦ by
        obtain ⟨h₁, h₂⟩ := pairOfPantsFamily_eq_of_notMem_truncation hKH hJeq hq hp hz hzT
        exact hJK q p z (by simp only [h₁]) h₂
      exists_norm_le := hM
      exists_lipschitzWith_structure := ⟨K, fun z ↦
        lipschitzWith_of_nnNorm_fderiv_le (fun y ↦ (hJd z y).differentiableAt) (hK z)⟩
      exists_lipschitzWith_zerothOrder := ⟨L, fun z ↦
        lipschitzWith_of_nnNorm_fderiv_le (fun y ↦ (hGd z y).differentiableAt) (hL z)⟩ }

/-- **Floer pairs of pants in `B` solve the Floer equation of truncated data.** Data
`(J', K'_s, K'_t)` that agree near `B` with the data `(J, K)` have the same Floer operator along
maps into `B`, so it vanishes along every Floer pair of pants in `B` for `(J, K)`. -/
theorem floerOperator_eq_zero_of_eventually_nhdsSet_eq_of_mem_floerPairsOfPants
    {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V} {J' : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks' Kt' : ℝ × ℝ → V → ℝ}
    (hag : ∀ᶠ y in 𝓝ˢ B, ∀ z ∈ thricePuncturedSphereReal,
      J' z y = (J z y).toLinearMap.toContinuousLinearMap ∧
        Ks' z y = K (Complex.equivRealProdCLM.symm z) y 1 ∧
        Kt' z y = K (Complex.equivRealProdCLM.symm z) y Complex.I)
    {E : ℝ} {a : Puncture → ℝ} {u : ℝ × ℝ → V} (hu : u ∈ ω.floerPairsOfPants K J H B E a)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) : ω.floerOperator J' Ks' Kt' u z = 0 := by
  have hy := (eventually_nhdsSet_iff_forall.1 hag _ (mapsTo_of_mem_floerPairsOfPants hu hz)).mono
    fun y h ↦ h z hz
  rw [ω.floerOperator_congr_data_of_eventuallyEq u
    (J' := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (Ks' := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (Kt' := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
    hy.self_of_nhds.1 (hy.mono fun y h ↦ h.2.1) (hy.mono fun y h ↦ h.2.2),
    floerOperator_eq_zero_iff]
  exact isComplexLinearMap_of_mem_floerPairsOfPants hu hz

/-- Let `J₁`, `Ks₁`, `Kt₁` be families over the pair of pants `S = ℂ ∖ {0, 1}` for which `J₁` and
the zeroth-order term of the Floer operator are smooth, with derivatives in `y` bounded uniformly
over `S`. Extend `Ks₁` and `Kt₁` by zero over the punctures, and `J₁` by any of its slices. Then the
slices of the extended family and of its zeroth-order term satisfy the same bounds for all `z`. -/
private theorem forall_contDiff_and_exists_norm_iteratedFDeriv_le_of_eq_zero (ω : SymplecticForm V)
    {J₁ J' : ℝ × ℝ → V → V →L[ℝ] V} {Ks₁ Kt₁ : ℝ × ℝ → V → ℝ} {K' : ℂ → V → ℂ →L[ℝ] ℝ}
    (hJ₁ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry J₁) (thricePuncturedSphereReal ×ˢ univ))
    (hKt₁ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry Kt₁) (thricePuncturedSphereReal ×ˢ univ))
    (hG₁ : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (ω.floerConformalZerothOrder cylindricalWeight J₁ Ks₁ Kt₁))
      (thricePuncturedSphereReal ×ˢ univ))
    (hb : ∀ k, ∃ C : ℝ≥0, ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖iteratedFDeriv ℝ k (J₁ z) y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ k (ω.floerConformalZerothOrder cylindricalWeight J₁ Ks₁ Kt₁ z) y‖ ≤ C)
    (hJ' : ∀ z, ∃ w ∈ thricePuncturedSphereReal, J' z = J₁ w)
    (hJ'S : ∀ z ∈ thricePuncturedSphereReal, J' z = J₁ z)
    (hK'S : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
      K' (Complex.equivRealProdCLM.symm z) y 1 = Ks₁ z y ∧
      K' (Complex.equivRealProdCLM.symm z) y Complex.I = Kt₁ z y)
    (hK'0 : ∀ z ∉ thricePuncturedSphereReal, K' (Complex.equivRealProdCLM.symm z) = 0) :
    letI G := ω.floerConformalZerothOrder cylindricalWeight J'
      (fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x Complex.I)
    (∀ z, ContDiff ℝ (⊤ : ℕ∞) (J' z) ∧ ContDiff ℝ (⊤ : ℕ∞) (G z) ∧
      ContDiff ℝ (⊤ : ℕ∞) fun x ↦ K' (Complex.equivRealProdCLM.symm z) x Complex.I) ∧
    ∀ k, ∃ C : ℝ≥0, ∀ z y, ‖iteratedFDeriv ℝ k (J' z) y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ k (G z) y‖ ≤ C := by
  set G := ω.floerConformalZerothOrder cylindricalWeight J'
    (fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x Complex.I)
  have hGS (z) (hz : z ∈ thricePuncturedSphereReal) :
      G z = ω.floerConformalZerothOrder cylindricalWeight J₁ Ks₁ Kt₁ z := by
    funext y
    simp only [G, floerConformalZerothOrder_def, floerZerothOrder_def, hJ'S z hz, hK'S z hz]
  have hG0 (z) (hz : z ∉ thricePuncturedSphereReal) : G z = fun _ ↦ 0 := by
    funext y
    simp [G, floerConformalZerothOrder_def, floerZerothOrder_def, hK'0 z hz]
  refine ⟨fun z ↦ ⟨?_, ?_⟩, fun k ↦ (hb k).imp fun C hC z y ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨w, hw, h⟩ := hJ' z
    exact h ▸ contDiffOn_univ.1 (hJ₁.uncurry_left hw)
  · by_cases hz : z ∈ thricePuncturedSphereReal
    · rw [hGS z hz, funext fun x ↦ (hK'S z hz x).2]
      exact ⟨contDiffOn_univ.1 (hG₁.uncurry_left hz), contDiffOn_univ.1 (hKt₁.uncurry_left hz)⟩
    · simp only [hG0 z hz, hK'0 z hz, Pi.zero_apply, _root_.zero_apply]
      exact ⟨contDiff_const, contDiff_const⟩
  · obtain ⟨w, hw, h⟩ := hJ' z
    exact h ▸ (hC w hw y).1
  · by_cases hz : z ∈ thricePuncturedSphereReal
    · exact hGS z hz ▸ (hC z hz y).2
    · simp [hG0 z hz]

/-- **Truncated Floer data that remain almost complex.** Let `K` be a perturbation which is
`H_r(t) dt` beyond the height `T₀` of every end `r` of the pair of pants `S = ℂ ∖ {0, 1}`, for
one-periodic Hamiltonians `H_r`, and let `J(z, y)` be almost complex structures which beyond `T₀`,
read in the positive end charts, are `J_r(t, y)`; both are smooth on `S × V`. For a compact set `B`
there are data `K'`, `H_r'`, `J'` and `J_r'` of the same kind, in the same relation beyond the
height `max T₀ 2`, that agree with the given ones for `y` near `B`, and such that

* the suspended Hamiltonian vector fields of the `H_r'` are globally Lipschitz;
* for every `z`, also at the punctures, `J'(z, ·)`, the component `K'(z, ·) i` and the zeroth-order
  term of the Floer operator, in the orthonormal frame of the cylindrical weight, are smooth;
* all derivatives in `y` of `J'` and of the zeroth-order term are bounded uniformly in `z`.

Unlike in `exists_pairOfPantsFamily_eventually_nhdsSet_eq_and_isUniformlyContDiffOn`, the truncated
data are again a perturbation, Hamiltonians at the ends, and almost complex structures. -/
theorem exists_almostComplexStructure_pairOfPants_eventually_nhdsSet_eq_and_bounds
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hKH : ∀ r w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : ∀ r, Periodic (H r) 1)
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hB : IsCompact B) :
    ∃ (K' : ℂ → V → ℂ →L[ℝ] ℝ) (H' : Puncture → ℝ → V → ℝ)
      (J' : ℝ × ℝ → V → AlmostComplexStructure V)
      (Je' : Puncture → ℝ → V → AlmostComplexStructure V),
      (∀ r w x, max T₀ 2 ≤ r.endSign * (r.endCoord w).re →
        K' w x = H' r (r.endCoord w).im x • r.endAngularForm w) ∧
      (∀ r, Periodic (H' r) 1) ∧
      (∀ r, ∀ ζ : ℝ × ℝ, max T₀ 2 ≤ ζ.1 → J' (positiveEndChart r ζ) = Je' r ζ.2) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x 1)
        (thricePuncturedSphereReal ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x Complex.I)
        (thricePuncturedSphereReal ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap)
        (thricePuncturedSphereReal ×ˢ univ) ∧
      (∀ᶠ y in 𝓝ˢ B, (∀ z ∈ thricePuncturedSphereReal, J' z y = J z y ∧
          K' (Complex.equivRealProdCLM.symm z) y = K (Complex.equivRealProdCLM.symm z) y) ∧
        ∀ r t, Je' r t y = Je r t y ∧ H' r t y = H r t y) ∧
      (∀ r, ∃ L, LipschitzWith L (ω.timeDependentHamiltonianSuspension (H' r))) ∧
      letI Jc : ℝ × ℝ → V → V →L[ℝ] V := fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap
      letI G := ω.floerConformalZerothOrder cylindricalWeight Jc
        (fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x Complex.I)
      (∀ z, ContDiff ℝ (⊤ : ℕ∞) (Jc z) ∧ ContDiff ℝ (⊤ : ℕ∞) (G z) ∧
        ContDiff ℝ (⊤ : ℕ∞) fun x ↦ K' (Complex.equivRealProdCLM.symm z) x Complex.I) ∧
      ∀ k, ∃ C : ℝ≥0, ∀ z y, ‖iteratedFDeriv ℝ k (Jc z) y‖ ≤ C ∧
        ‖iteratedFDeriv ℝ k (G z) y‖ ≤ C := by
  classical
  obtain ⟨χ, hχ, -, hχ1, hχc, -⟩ := hB.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ
    (subset_univ B)
  set S := thricePuncturedSphereReal
  obtain ⟨hJ₁, hKs₁, hKt₁, hG₁, hb⟩ :=
    ω.contDiffOn_and_exists_forall_norm_iteratedFDeriv_cutoff_le
      (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (Je := fun r t y ↦ (Je r t y).toLinearMap.toContinuousLinearMap) hKH hH
      (fun r ζ hζ ↦ by simp only [hJeq r ζ hζ]) hKs hKt hJ hχ hχc
  -- Over the punctures take `K' = 0`, and for `J'` its values over a point `z₀` of `S`.
  obtain ⟨z₀, hz₀⟩ : S.Nonempty :=
    ⟨_, positiveEndChart_mem_thricePuncturedSphereReal (q := .zero) (z := (1, 0)) one_pos⟩
  let π (z : ℝ × ℝ) : ℝ × ℝ := if z ∈ S then z else z₀
  have hπS (z : ℝ × ℝ) : π z ∈ S := by simp only [π]; split_ifs <;> assumption
  have hπ {z : ℝ × ℝ} (hz : z ∈ S) : π z = z := ite_eq_left hz
  let K' (w : ℂ) (y : V) : ℂ →L[ℝ] ℝ := if Complex.equivRealProdCLM w ∈ S then χ y • K w y else 0
  have hK'S {z : ℝ × ℝ} (hz : z ∈ S) (y : V) : K' (Complex.equivRealProdCLM.symm z) y =
      χ y • K (Complex.equivRealProdCLM.symm z) y := by simp [K', hz]
  refine ⟨K', fun r t y ↦ χ y * H r t y, fun z y ↦ J (π z) (χ y • y), fun r t y ↦ Je r t (χ y • y),
    fun r w x hw ↦ ?_, fun r t ↦ by simp only [hH r t], fun r ζ hζ ↦ ?_,
    hKs₁.congr fun q hq ↦ ?_, hKt₁.congr fun q hq ↦ ?_, hJ₁.congr fun q hq ↦ ?_, ?_, fun r ↦ ?_,
    ω.forall_contDiff_and_exists_norm_iteratedFDeriv_le_of_eq_zero hJ₁ hKt₁ hG₁ hb
      (fun z ↦ ⟨π z, hπS z, rfl⟩) (fun z hz ↦ by simp only [hπ hz])
      (fun z hz y ↦ by simp [K', show z ∈ S from hz])
      fun z hz ↦ funext fun y ↦ by simp [K', show z ∉ S from hz]⟩
  · have hwS : Complex.equivRealProdCLM w ∈ S :=
      mem_thricePuncturedSphereReal_of_pos_fst_positiveEndCoord (q := r) (by
        rw [fst_positiveEndCoord, ContinuousLinearEquiv.symm_apply_apply]
        exact two_pos.trans_le ((le_max_right _ _).trans hw))
    simp only [K', hwS, ite_true, hKH r w x ((le_max_left _ _).trans hw), smul_smul]
  · simp only [hπ (positiveEndChart_mem_thricePuncturedSphereReal
      (two_pos.trans_le ((le_max_right _ _).trans hζ))), hJeq r ζ ((le_max_left _ _).trans hζ)]
  · simp [uncurry_def, hK'S hq.1]
  · simp [uncurry_def, hK'S hq.1]
  · simp [uncurry_def, hπ hq.1]
  · refine (eventually_nhdsSet_iff_forall.2 hχ1).mono fun y hy ↦ ⟨fun z hz ↦ ?_, fun r t ↦ ?_⟩
    · simp [hK'S hz, hπ hz, hy]
    · simp [hy]
  · exact ω.exists_lipschitzWith_timeDependentHamiltonianSuspension_of_isCompact
      (((hχ.comp contDiff_snd).mul (contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH r) (hH r)
        hKs hKt)).of_le (by simp)) (fun t ↦ by simp only [hH r t]) hχc.isCompact fun t x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport hx]

end TauCeti.SymplecticForm
