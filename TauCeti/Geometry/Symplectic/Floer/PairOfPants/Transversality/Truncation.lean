/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.UniformFamily
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Truncation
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

* `exists_forall_pairOfPantsFamily_eq_mul_of_notMem_truncation`: on the ends the data of a family
  with fixed ends belong to finitely many compact families, which do not depend on the parameter.
* `exists_pairOfPantsFamily_eventually_nhdsSet_eq_and_isUniformlyContDiffOn`: for a smooth family of
  data `(J_p, K_p)` that agree on the ends, a smooth family of data equal to them near `B`, zero
  over the punctures, and bounded in `J_p`, for which `J_p` and the zeroth-order term of the Floer
  operator in the orthonormal frame are uniformly `C^n` in the target point for every `n` and `p`.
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

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Type*}
  {K : P → ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ} {J : P → ℝ × ℝ → V → V →L[ℝ] V}
  {Je : Puncture → ℝ → V → V →L[ℝ] V} {B : Set V} {O : Set P}

/-- **The data on the ends of the pair of pants form compact families.** For `p ∈ O` let `K_p` be
`H_r(t) dt` beyond the height `T₀` on every end `r` of the pair of pants `S`, for one-periodic
Hamiltonians `H_r`, and let `J_p(z, y)` be `J_r(t, y)` there, in the positive end charts. At a point
`z` of `S` outside the truncation at the height `T₀` the components of `K_p` are `a H_r(τ, y)` and
`b H_r(τ, y)`, and `J_p(z, y)` is `J_r(t, y)`, for some end `r`, for `τ, t ∈ [0, 1]`, and for
numbers `a` and `b`, the components of `dt`, that are at most one in the orthonormal frame of the
cylindrical weight. None of these depends on `p`. -/
theorem exists_forall_pairOfPantsFamily_eq_mul_of_notMem_truncation
    (hKH : ∀ p ∈ O, ∀ r w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K p w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : ∀ r, Periodic (H r) 1)
    (hJeq : ∀ p ∈ O, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J p (positiveEndChart r ζ) = Je r ζ.2)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (hzT : z ∉ Complex.equivRealProdCLM.symm ⁻¹' truncation T₀) :
    ∃ r, ∃ τ ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, ∃ a b : ℝ,
      |(√(cylindricalWeight z))⁻¹ * a| ≤ 1 ∧ |(√(cylindricalWeight z))⁻¹ * b| ≤ 1 ∧
        ∀ p ∈ O, J p z = Je r t ∧
          (∀ y, K p (Complex.equivRealProdCLM.symm z) y 1 = a * H r τ y) ∧
          ∀ y, K p (Complex.equivRealProdCLM.symm z) y Complex.I = b * H r τ y := by
  obtain ⟨r, ζ, ⟨hζ, hζ'⟩, rfl⟩ := mem_iUnion.1
    ((subset_preimage_truncation_union_iUnion_image_positiveEndChart T₀ hz).resolve_left hzT)
  set w := Complex.equivRealProdCLM.symm (positiveEndChart r ζ)
  have hτ : H r (r.endCoord w).im = H r (Int.fract (r.endCoord w).im) := by
    have h := (hH r).sub_int_mul_eq (x := (r.endCoord w).im) ⌊(r.endCoord w).im⌋
    rw [mul_one] at h
    exact h.symm
  have hθ {v : ℂ} (hv : ‖v‖ ≤ 1) := abs_inv_sqrt_cylindricalWeight_mul_endAngularForm_le r
    (equivRealProdCLM_symm_positiveEndChart_ne_endCenter r ζ) hv
  have hζ₀ : T₀ ≤ ζ.1 := le_of_lt hζ
  have hK (p) (hp : p ∈ O) (v : ℂ) (y : V) :
      K p w y v = r.endAngularForm w v * H r (Int.fract (r.endCoord w).im) y := by
    rw [perturbation_positiveEndChart_eq_mul_of_le (hKH p hp r) hζ₀, ← hτ]
  exact ⟨r, _, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ζ.2, Ico_subset_Icc_self hζ', _, _,
    hθ (v := 1) (by simp), hθ (v := Complex.I) (by simp),
    fun p hp ↦ ⟨hJeq p hp r ζ hζ₀, hK p hp 1, hK p hp Complex.I⟩⟩

variable [FiniteDimensional ℝ V]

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
theorem exists_pairOfPantsFamily_eventually_nhdsSet_eq_and_isUniformlyContDiffOn
    [NormedAddCommGroup P] [NormedSpace ℝ P] (ω : SymplecticForm V)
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
  -- The end data are smooth; if there are no parameters, they do not matter.
  obtain ⟨H', Je', hH', hJe', hend⟩ : ∃ (H' : Puncture → ℝ → V → ℝ)
      (Je' : Puncture → ℝ → V → V →L[ℝ] V), (∀ r, ContDiff ℝ (⊤ : ℕ∞) (uncurry (H' r))) ∧
      (∀ r, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Je' r))) ∧ (O.Nonempty → H' = H ∧ Je' = Je) := by
    obtain rfl | ⟨p₀, hp₀⟩ := O.eq_empty_or_nonempty
    · exact ⟨0, 0, fun _ ↦ contDiff_const, fun _ ↦ contDiff_const, by simp⟩
    have hs : MapsTo (Prod.mk p₀) thricePuncturedSphereReal (O ×ˢ thricePuncturedSphereReal) :=
      fun _ ↦ mk_mem_prod hp₀
    exact ⟨H, Je, fun r ↦ contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH p₀ hp₀ r) (hH r)
      (hKs.comp_prodMap_prodMk_right hs) (hKt.comp_prodMap_prodMk_right hs),
      fun r ↦ contDiff_uncurry_of_forall_positiveEndChart_eq (hJ.comp_prodMap_prodMk_right hs)
        (hJeq p₀ hp₀ r), fun _ ↦ ⟨rfl, rfl⟩⟩
  obtain ⟨J', Ks', Kt', hJ', hKs', hKt', h0, hag, hr, hJK, hu⟩ :=
    ω.exists_floerFamily_eventually_nhdsSet_eq_and_isUniformlyContDiffOn
      isOpen_thricePuncturedSphereReal contDiffOn_cylindricalWeight isWeight_cylindricalWeight.pos
      (isCompact_preimage_truncation T₀) (preimage_truncation_subset_thricePuncturedSphereReal T₀)
      hH' hJe' (fun p hp z hz hzT ↦ by
        obtain ⟨rfl, rfl⟩ := hend ⟨p, hp⟩
        obtain ⟨r, τ, hτ, t, ht, a, b, ha, hb, h⟩ :=
          exists_forall_pairOfPantsFamily_eq_mul_of_notMem_truncation hKH hH hJeq hz hzT
        exact ⟨r, τ, hτ, t, ht, a, b, ha, hb, h p hp⟩) hJ hKs hKt hB
  exact ⟨J', Ks', Kt', hJ', hKs', hKt', h0, hag, hr,
    fun p q z h₁ h₂ ↦ hJK p q z h₁ (by simp only [h₂]) (by simp only [h₂]), hu⟩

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
    (ω : SymplecticForm V) {K : ℂ → V → ℂ →L[ℝ] ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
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
  have hHs (r) := contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH r) (hH r) hKs hKt
  obtain ⟨hJ₁, hKs₁, hKt₁, hG₁, hb⟩ :=
    ω.contDiffOn_and_exists_forall_norm_iteratedFDeriv_cutoff_le
      (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (Je := fun r t y ↦ (Je r t y).toLinearMap.toContinuousLinearMap)
      isOpen_thricePuncturedSphereReal contDiffOn_cylindricalWeight isWeight_cylindricalWeight.pos
      (isCompact_preimage_truncation T₀) (preimage_truncation_subset_thricePuncturedSphereReal T₀)
      hHs (fun r ↦ contDiff_uncurry_of_forall_positiveEndChart_eq
        (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (Je := fun t y ↦ (Je r t y).toLinearMap.toContinuousLinearMap) hJ
        fun ζ hζ ↦ congrArg (fun A y ↦ (A y).toLinearMap.toContinuousLinearMap) (hJeq r ζ hζ))
      (fun z hz hzT ↦ by
        simpa using exists_forall_pairOfPantsFamily_eq_mul_of_notMem_truncation (O := univ)
          (K := fun _ : Unit ↦ K) (J := fun _ z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (Je := fun r t y ↦ (Je r t y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ hKH) hH
          (fun _ _ r ζ hζ ↦ by simp only [hJeq r ζ hζ]) hz hzT) hJ hKs hKt hχ hχc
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
    hKs₁.congr fun q hq ↦ by simp [uncurry_def, hK'S hq.1],
    hKt₁.congr fun q hq ↦ by simp [uncurry_def, hK'S hq.1],
    hJ₁.congr fun q hq ↦ by simp [uncurry_def, hπ hq.1], ?_, fun r ↦ ?_,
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
  · exact (eventually_nhdsSet_iff_forall.2 hχ1).mono fun y hy ↦
      ⟨fun z hz ↦ by simp [hK'S hz, hπ hz, hy], fun r t ↦ by simp [hy]⟩
  · exact ω.exists_lipschitzWith_timeDependentHamiltonianSuspension_of_isCompact
      (((hχ.comp contDiff_snd).mul (hHs r)).of_le (by simp)) (fun t ↦ by simp only [hH r t])
      hχc.isCompact fun t x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]

end TauCeti.SymplecticForm
