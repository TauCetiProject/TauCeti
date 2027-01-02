/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Places.Weight.Action
public import TauCeti.NumberTheory.NumberField.Global.Places.Weight.Extension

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
  rw [localDegree_smul, under_smul, ← key w] at hσ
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

private noncomputable def fixedFamily
    (x : FixedPoints.addSubgroup (L ≃ₐ[K] L) (degree : (Place L →₀ ℤ) →+ ℤ).ker) :
    Place K →₀ ℚ :=
  Finsupp.ofSupportFinite (fixedSlope x) <| by
    refine (x.val.val.support.finite_toSet.image (under K)).subset fun v hv ↦ ?_
    obtain ⟨w, rfl⟩ := under_surjective K L v
    refine ⟨w, Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr fun h ↦ hv ?_), rfl⟩
    rw [fixedSlope_under, h, Int.cast_zero, zero_div]

private theorem fixedFamily_under
    (x : FixedPoints.addSubgroup (L ≃ₐ[K] L) (degree : (Place L →₀ ℤ) →+ ℤ).ker)
    (w : Place L) : fixedFamily x (under K w) = x.val.val w / localDegree K w := by
  rw [fixedFamily, Finsupp.ofSupportFinite_coe, fixedSlope_under]

private theorem fixedFamily_mem
    (x : FixedPoints.addSubgroup (L ≃ₐ[K] L) (degree : (Place L →₀ ℤ) →+ ℤ).ker) :
    fixedFamily x ∈ globalWeight K := by
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := NumberField.of_tower ℚ L K
  have hpos (w : Place L) : (localDegree K w : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (localDegree_pos K w).ne'
  refine (mem_globalWeight K _).mpr ⟨?_, fun v ↦ ?_⟩
  · have h : Filter.TendstoCofinite.weightedPullback ℚ (under K : Place L → Place K)
        (localDegree K) (fixedFamily x) = (integralWeight L x.val).val := by
      ext w
      rw [Filter.TendstoCofinite.weightedPullback_apply, fixedFamily_under, integralWeight_apply]
      exact mul_div_cancel₀ _ (hpos w)
    have h0 := degree_weightedPullback K L (fixedFamily x)
    rw [h, ((mem_globalWeight L _).mp (integralWeight L x.val).property).left] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left
      (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := K) (M := L)).ne')
  · obtain ⟨w, hw⟩ := under_surjective K L (.inr v)
    cases w with
    | inl p => simp at hw
    | inr w =>
      have hm := mult_mul_localDegree_inr K w
      obtain rfl : w.comap (algebraMap K L) = v := by simpa using hw
      rw [← hw, fixedFamily_under]
      by_cases hv : (w.comap (algebraMap K L)).IsComplex
      · have hd : localDegree K (.inr w) = 1 := by
          have h1 : w.mult ≤ 2 := by unfold InfinitePlace.mult; split_ifs <;> omega
          have h2 := localDegree_pos K (.inr w : Place L)
          rw [InfinitePlace.mult_isComplex ⟨_, hv⟩] at hm
          omega
        exact ⟨2 * x.val.val (.inr w), by rw [hd]; push_cast; ring, fun _ ↦ even_two_mul _⟩
      · rw [InfinitePlace.mult_isReal ⟨_, InfinitePlace.not_isComplex_iff_isReal.mp hv⟩,
          one_mul] at hm
        have h1 : w.mult = 1 ∨ w.mult = 2 := by unfold InfinitePlace.mult; split_ifs <;> simp
        rcases h1 with h1 | h1
        · exact ⟨2 * x.val.val (.inr w), by rw [hm, h1]; push_cast; ring, fun h ↦ (hv h).elim⟩
        · exact ⟨x.val.val (.inr w), by rw [hm, h1]; norm_num, fun h ↦ (hv h).elim⟩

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
