/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.UniformFamily
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.CompactFamily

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

* `TauCeti.SymplecticForm.exists_pairOfPantsData_eventually_nhdsSet_eq_and_isUniformlyContDiffOn`:
  data equal to `(J, K)` near `B`, zero over the punctures, and bounded in `J`, for which `J` and
  the zeroth-order term of the Floer operator in the orthonormal frame are uniformly `C^n` in the
  target point for every `n`.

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
composing the endomorphisms with `y ↦ χ(y) y`, gives smooth data for which the endomorphisms and the
zeroth-order term of the Floer operator in the orthonormal frame are uniformly `C^n` in the target
point over the pair of pants, for every `n`. -/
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
  have hJ₁ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry J₁) (thricePuncturedSphereReal ×ˢ univ) :=
    hJ.comp (contDiff_fst.prodMk ((hχ.comp contDiff_snd).smul contDiff_snd)).contDiffOn
      fun q hq ↦ ⟨hq.1, mem_univ _⟩
  have hKs₁ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (K₁ 1)) (thricePuncturedSphereReal ×ˢ univ) :=
    (hχ.comp contDiff_snd).contDiffOn.mul hKs
  have hKt₁ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (K₁ Complex.I)) (thricePuncturedSphereReal ×ˢ univ) :=
    (hχ.comp contDiff_snd).contDiffOn.mul hKt
  have hG₁ := ω.contDiffOn_uncurry_floerConformalZerothOrder (n := (⊤ : ℕ∞)) hSo
    contDiffOn_cylindricalWeight (fun z hz ↦ isWeight_cylindricalWeight.pos z hz) hJ₁
    (by simpa using hKs₁) (by simpa using hKt₁)
  have hJe (r : Puncture) : ContDiff ℝ (⊤ : ℕ∞) (uncurry (Je r)) :=
    contDiff_uncurry_of_forall_positiveEndChart_eq hJ (hJeq r)
  have hJb := exists_forall_norm_iteratedFDeriv_comp_smul_le hJeq hJ₁ hJe hχ hχc
  have hGb := ω.exists_forall_norm_iteratedFDeriv_floerConformalZerothOrder_le hKH hH hJeq hG₁
    (fun r ↦ contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH r) (hH r) hKs hKt) hJe hχ hχc
  refine ⟨hJ₁, hKs₁, hKt₁, (hJb 0).imp fun C hC z hz y ↦ by simpa using hC z hz y, fun n ↦
    ⟨.of_norm_iteratedFDeriv_le hSo isOpen_univ convex_univ (hJ₁.of_le (mod_cast le_top))
      fun k _ _ ↦ ?_, .of_norm_iteratedFDeriv_le hSo isOpen_univ convex_univ
        (hG₁.of_le (mod_cast le_top)) fun k _ _ ↦ ?_⟩⟩
  · exact (hJb k).elim fun C h ↦ ⟨C, fun z hz y _ ↦ h z hz y⟩
  · exact (hGb k).elim fun C h ↦ ⟨C, fun z hz y _ ↦ h z hz y⟩

/-- **Truncated Floer data on the pair of pants.** Let `K` be a perturbation which is `H_r(t) dt`
beyond the height `T₀` of every end `r` of the pair of pants `S = ℂ ∖ {0, 1}`, for one-periodic
Hamiltonians `H_r`, and let `J(z, y)` be a family of endomorphisms which beyond `T₀`, read in the
positive end charts, is `J_r(t, y)`; both are smooth on `S × V`. For a compact set `B` there are
data `J'`, `K_s'`, `K_t'`, smooth on `S × V` and zero for `z ∉ S`, that agree with `J` and the
components of `K` for `y` near `B` and `z ∈ S`, and such that `J'` is bounded and, for every `n`,
both `J'` and the zeroth-order term of the Floer operator, in the orthonormal frame of the
cylindrical weight, are uniformly `C^n` in `y` over `S`. The values of `J'` over `S` are values of
`J`, so `J'` is almost complex if `J` is. -/
theorem exists_pairOfPantsData_eventually_nhdsSet_eq_and_isUniformlyContDiffOn
    (ω : SymplecticForm V)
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
    (hB : IsCompact B) :
    ∃ (J' : ℝ × ℝ → V → V →L[ℝ] V) (Ks' Kt' : ℝ × ℝ → V → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry J') (thricePuncturedSphereReal ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry Ks') (thricePuncturedSphereReal ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry Kt') (thricePuncturedSphereReal ×ˢ univ) ∧
      (∀ z ∉ thricePuncturedSphereReal, J' z = 0 ∧ Ks' z = 0 ∧ Kt' z = 0) ∧
      (∀ᶠ y in 𝓝ˢ B, ∀ z ∈ thricePuncturedSphereReal, J' z y = J z y ∧
        Ks' z y = K (Complex.equivRealProdCLM.symm z) y 1 ∧
        Kt' z y = K (Complex.equivRealProdCLM.symm z) y Complex.I) ∧
      (∀ z ∈ thricePuncturedSphereReal, range (J' z) ⊆ range (J z)) ∧
      (∃ C, ∀ z y, ‖J' z y‖ ≤ C) ∧
      ∀ n, IsUniformlyContDiffOn n thricePuncturedSphereReal univ J' ∧
        IsUniformlyContDiffOn n thricePuncturedSphereReal univ
          (ω.floerConformalZerothOrder cylindricalWeight J' Ks' Kt') := by
  set S := thricePuncturedSphereReal
  obtain ⟨χ, hχ, -, hχ1, hχc, -⟩ := hB.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ
    (subset_univ B)
  obtain ⟨hJ₁, hKs₁, hKt₁, ⟨C, hC⟩, hu⟩ :=
    ω.isUniformlyContDiffOn_cutoff hKH hH hJeq hKs hKt hJ hχ hχc
  -- Extend the truncated data by zero to the punctures.
  set J₁ : ℝ × ℝ → V → V →L[ℝ] V := fun z y ↦ J z (χ y • y)
  set K₁ : ℂ → ℝ × ℝ → V → ℝ := fun v z y ↦ χ y * K (Complex.equivRealProdCLM.symm z) y v
  refine ⟨S.indicator J₁, S.indicator (K₁ 1), S.indicator (K₁ Complex.I),
    hJ₁.congr fun q hq ↦ congrFun (indicator_of_mem hq.1 _) _,
    hKs₁.congr fun q hq ↦ congrFun (indicator_of_mem hq.1 _) _,
    hKt₁.congr fun q hq ↦ congrFun (indicator_of_mem hq.1 _) _,
    fun z hz ↦ ⟨indicator_of_notMem hz _, indicator_of_notMem hz _, indicator_of_notMem hz _⟩,
    (eventually_nhdsSet_iff_forall.2 hχ1).mono fun y hy z hz ↦ by simp [hz, J₁, K₁, hy],
    fun z hz ↦ ?_, ?_, fun n ↦ ⟨?_, ?_⟩⟩
  · rw [indicator_of_mem hz]
    exact range_subset_iff.2 fun y ↦ mem_range_self _
  · refine ⟨C, fun z y ↦ ?_⟩
    by_cases hz : z ∈ S
    · simpa [hz] using hC z hz y
    · simp [hz]
  · exact (hu n).1.congr isOpen_univ fun z hz y _ ↦ congrFun (indicator_of_mem hz _) y
  · exact (hu n).2.congr isOpen_univ fun z hz y _ ↦ by
      simp only [floerConformalZerothOrder_def, floerZerothOrder_def,
        indicator_of_mem (show z ∈ S from hz)]

end TauCeti.SymplecticForm
