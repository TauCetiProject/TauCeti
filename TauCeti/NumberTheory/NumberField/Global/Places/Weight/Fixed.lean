/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Places.Weight.Action
public import TauCeti.NumberTheory.NumberField.Global.Places.Weight.Extension
import TauCeti.NumberTheory.NumberField.Global.Places.Weight.LocalSlope

/-!
# Galois-fixed integral families and global weights

Let `L/K` be a Galois extension with `L` a number field, and let `x` be an integral family of
degree zero on the places of `L` that is fixed by `Gal(L/K)`. Then `v ↦ x_w / [L_w : K_v]`, for a
place `w` above `v`, is a global weight of `K` (`fixedToGlobalWeight`). This map is injective
(`fixedToGlobalWeight_injective`), and its image consists of the global weights whose extension to
`L` is integral (`mem_range_fixedToGlobalWeight_iff`).

## References

* R. E. Kottwitz, *B(G) for all local and global fields* (2014), §10.6, pp. 47–48.
-/

public section

open NumberField Finsupp
open scoped Pointwise

namespace TauCeti.GlobalNumberFields

open Place

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [NumberField L]

/-- An integral family whose weight is extended from `K` is fixed by `Gal(L/K)`. -/
theorem mem_fixedPoints_of_integralWeight_eq
    {x : (degree : (Place L →₀ ℤ) →+ ℤ).ker} {l : globalWeight K}
    (h : integralWeight L x = globalWeightPullback K L l) :
    x ∈ FixedPoints.addSubgroup (L ≃ₐ[K] L) (degree : (Place L →₀ ℤ) →+ ℤ).ker := by
  refine (mem_fixedPoints_degreeZero x).mpr fun σ w ↦ ?_
  have key (w : Place L) : (x.val w : ℚ) = localDegree K w * l.val (under K w) := by
    rw [← integralWeight_apply, h, globalWeightPullback_apply]
  have hσ := key (σ • w)
  rw [localDegree_smul, σ.placeUnder_smul, ← key w] at hσ
  exact_mod_cast hσ

variable [IsGalois K L]

/-- The slopes `x_w / [L_w : K_v]` of a fixed family, computed at a chosen place `w` above `v`. -/
private noncomputable def fixedSlope
    (x : FixedPoints.addSubgroup (L ≃ₐ[K] L) (degree : (Place L →₀ ℤ) →+ ℤ).ker)
    (v : Place K) : ℚ :=
  x.val.val (Function.surjInv (under_surjective K L) v) /
    localDegree K (Function.surjInv (under_surjective K L) v)

private theorem fixedSlope_under
    (x : FixedPoints.addSubgroup (L ≃ₐ[K] L) (degree : (Place L →₀ ℤ) →+ ℤ).ker)
    (w : Place L) : fixedSlope x (under K w) = x.val.val w / localDegree K w := by
  obtain ⟨σ, hσ⟩ := exists_smul_eq_of_under_eq (K := K)
    (Function.surjInv_eq (under_surjective K L) (under K w)).symm
  rw [fixedSlope, ← hσ, localDegree_smul, (mem_fixedPoints_degreeZero x.val).mp x.property σ w]

/-- The slopes are the local slope totals of the family with the one member `integralWeight L x`. -/
private theorem fixedSlope_eq
    (x : FixedPoints.addSubgroup (L ≃ₐ[K] L) (degree : (Place L →₀ ℤ) →+ ℤ).ker)
    (v : Place K) : fixedSlope x v =
      ∑ _i : Unit, 1 • ((integralWeight L x.val).val (Function.surjInv (under_surjective K L) v) /
        localDegree K (Function.surjInv (under_surjective K L) v)) := by
  simp [fixedSlope]

private noncomputable def fixedFamily
    (x : FixedPoints.addSubgroup (L ≃ₐ[K] L) (degree : (Place L →₀ ℤ) →+ ℤ).ker) :
    Place K →₀ ℚ :=
  Finsupp.ofSupportFinite (fixedSlope x) <| by
    have : Filter.TendstoCofinite (Function.surjInv (under_surjective K L)) :=
      Filter.tendstoCofinite_of_injective (Function.injective_surjInv _)
    rw [funext (fixedSlope_eq x)]
    exact hasFiniteSupport_sum_div_localDegree (fun _ : Unit ↦ (integralWeight L x.val).val)
      fun _ ↦ 1

private theorem fixedFamily_under
    (x : FixedPoints.addSubgroup (L ≃ₐ[K] L) (degree : (Place L →₀ ℤ) →+ ℤ).ker)
    (w : Place L) : fixedFamily x (under K w) = x.val.val w / localDegree K w := by
  rw [fixedFamily, Finsupp.ofSupportFinite_coe, fixedSlope_under]

private theorem fixedFamily_mem
    (x : FixedPoints.addSubgroup (L ≃ₐ[K] L) (degree : (Place L →₀ ℤ) →+ ℤ).ker) :
    fixedFamily x ∈ globalWeight K := by
  refine (mem_globalWeight K _).mpr ⟨?_, fun v ↦ ?_⟩
  · rw [Finsupp.degree_apply, ← finsum_eq_sum_of_support_subset (fixedFamily x)
        (fixedFamily x).fun_support_eq.subset,
      ← finsum_sum_div_localDegree_eq_zero (K := K) (fun _ : Unit ↦ integralWeight L x.val)
        (fun _ ↦ 1) (fun σ ↦ ⟨Equiv.refl _, fun _ ↦ rfl, fun _ v ↦ by
          rw [integralWeight_apply, integralWeight_apply,
            (mem_fixedPoints_degreeZero x.val).mp x.property σ v]⟩)
        (Function.rightInverse_surjInv (under_surjective K L))]
    exact finsum_congr fun v ↦ by
      rw [fixedFamily, Finsupp.ofSupportFinite_coe, fixedSlope_eq]
  · obtain ⟨w, hw⟩ := InfinitePlace.comap_surjective (K := L) v
    obtain rfl : w.comap (algebraMap K L) = v := hw
    rw [← under_inr, fixedFamily_under, localDegree_inr]
    rcases w.isUnramified_or_isRamified K with h | h
    · rw [InfinitePlace.inertiaDeg_eq_one (Set.mem_ofPred.mpr ⟨⟨rfl⟩, h⟩)]
      exact ⟨2 * x.val.val (.inr w), by push_cast; ring, fun _ ↦ even_two_mul _⟩
    · rw [InfinitePlace.inertiaDeg_eq_two (Set.mem_ofPred.mpr ⟨⟨rfl⟩, h⟩)]
      exact ⟨x.val.val (.inr w), by push_cast; rfl,
        fun hc ↦ (InfinitePlace.not_isReal_iff_isComplex.mpr hc h.isReal).elim⟩

variable (K L) in
/-- The global weight `v ↦ x_w / [L_w : K_v]` of `K` attached to an integral family `x` of degree
zero on the places of `L` that is fixed by `Gal(L/K)`. -/
noncomputable def fixedToGlobalWeight :
    FixedPoints.addSubgroup (L ≃ₐ[K] L) (degree : (Place L →₀ ℤ) →+ ℤ).ker →+ globalWeight K where
  toFun x := ⟨fixedFamily x, fixedFamily_mem x⟩
  map_zero' := by
    ext v
    obtain ⟨w, rfl⟩ := under_surjective K L v
    simp [fixedFamily_under]
  map_add' x y := by
    ext v
    obtain ⟨w, rfl⟩ := under_surjective K L v
    simp [fixedFamily_under, add_div]

/-- The slope of the weight of a fixed family, computed at any place above. -/
@[simp] theorem fixedToGlobalWeight_apply_under
    (x : FixedPoints.addSubgroup (L ≃ₐ[K] L) (degree : (Place L →₀ ℤ) →+ ℤ).ker) (w : Place L) :
    (fixedToGlobalWeight K L x).val (under K w) = x.val.val w / localDegree K w :=
  fixedFamily_under x w

/-- Extending the weight of a fixed family to `L` recovers the family. -/
@[simp] theorem globalWeightPullback_fixedToGlobalWeight
    (x : FixedPoints.addSubgroup (L ≃ₐ[K] L) (degree : (Place L →₀ ℤ) →+ ℤ).ker) :
    globalWeightPullback K L (fixedToGlobalWeight K L x) = integralWeight L x.val := by
  ext w
  rw [globalWeightPullback_apply, fixedToGlobalWeight_apply_under, integralWeight_apply]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (localDegree_pos K w).ne')

/-- The weight of a fixed family is `l` exactly when the extension of `l` to `L` is the family. -/
theorem fixedToGlobalWeight_eq_iff
    {x : FixedPoints.addSubgroup (L ≃ₐ[K] L) (degree : (Place L →₀ ℤ) →+ ℤ).ker}
    {l : globalWeight K} :
    fixedToGlobalWeight K L x = l ↔ integralWeight L x.val = globalWeightPullback K L l := by
  rw [← globalWeightPullback_fixedToGlobalWeight, (globalWeightPullback_injective K L).eq_iff]

variable (K L) in
/-- A fixed family is determined by its global weight. -/
theorem fixedToGlobalWeight_injective : Function.Injective (fixedToGlobalWeight K L) := by
  intro x y h
  rw [fixedToGlobalWeight_eq_iff, globalWeightPullback_fixedToGlobalWeight] at h
  exact Subtype.ext (integralWeight_injective L h)

/-- A global weight `l` of `K` comes from a fixed family on the places of `L` exactly when
`[L_w : K_v] l_v` is an integer for every place `w` of `L`, where `v` is the place below `w`. -/
theorem mem_range_fixedToGlobalWeight_iff (l : globalWeight K) :
    l ∈ (fixedToGlobalWeight K L).range ↔
      ∀ w : Place L, ∃ n : ℤ, (localDegree K w : ℚ) * l.val (under K w) = n := by
  simp only [← globalWeightPullback_apply, ← mem_range_integralWeight_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, (globalWeightPullback_fixedToGlobalWeight x).symm⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨x, mem_fixedPoints_of_integralWeight_eq hx⟩, fixedToGlobalWeight_eq_iff.mpr hx⟩

end TauCeti.GlobalNumberFields
