/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.SiegelTransvection

/-!
# Heisenberg elements of the floor unipotent subgroups

Defines `TauCeti.floorHeisenbergElement` as a Siegel transformation in
`Matrix.unitaryGroupOf (TauCeti.splitGram ϱ T)` and proves its vector action, Heisenberg group law,
and membership in `TauCeti.floorUnipotent ϱ T a`.

## References

* lsernau/grh-lean (`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0),
  `src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean`: `New.Floors.TraceOne.heisenbergElem`.
-/

public section

open Matrix

namespace TauCeti

section SplitIndex

variable {R μ : Type*} [CommRing R] [StarRing R] [Fintype μ] [DecidableEq μ]
  {ϱ : ℕ} {T : Matrix μ μ R}

private lemma star_single_inl_dotProduct_splitGram_mulVec (a : Fin ϱ) (w : SplitIndex ϱ μ → R) :
    star (Pi.single (.inl a) (1 : R)) ⬝ᵥ splitGram ϱ T *ᵥ w = w (.inr (.inr a)) := by
  rw [Pi.star_single, star_one, single_dotProduct, one_mul]
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, splitGram_inl_inl, splitGram_inl_middle,
    splitGram_inl_eStar, zero_mul, Finset.sum_const_zero, zero_add, Matrix.one_apply, ite_mul,
    one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma star_single_eStar_dotProduct_splitGram_mulVec (a : Fin ϱ) (w : SplitIndex ϱ μ → R) :
    star (Pi.single (.inr (.inr a)) (1 : R)) ⬝ᵥ splitGram ϱ T *ᵥ w = w (.inl a) := by
  rw [Pi.star_single, star_one, single_dotProduct, one_mul]
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, splitGram_eStar_inl, splitGram_eStar_middle,
    splitGram_eStar_eStar, zero_mul, Finset.sum_const_zero, add_zero, Matrix.one_apply, ite_mul,
    one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

omit [DecidableEq μ] in
private lemma heisenberg_param_admissible (hT : T.IsHermitian) {τ β : R} (hτ : τ + star τ = 1)
    (hβ : star β = -β) (v : SplitIndex ϱ μ → R) :
    (β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v)) + star (β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v)) +
        star v ⬝ᵥ splitGram ϱ T *ᵥ v = 0 := by
  simp only [star_sub, star_mul', hβ, (isHermitian_splitGram hT).star_dotProduct_mulVec_comm v v]
  linear_combination -(star v ⬝ᵥ splitGram ϱ T *ᵥ v) * hτ

/-- **The Heisenberg element of floor `a`**: the Siegel transformation `S(e_a, v, β - τ * h(v, v))`
in `Matrix.unitaryGroupOf (TauCeti.splitGram ϱ T)`. -/
def floorHeisenbergElement (hT : T.IsHermitian) {τ : R} (hτ : τ + star τ = 1) (a : Fin ϱ)
    {v : SplitIndex ϱ μ → R} (hv : v (.inr (.inr a)) = 0) {β : R} (hβ : star β = -β) :
    unitaryGroupOf (splitGram ϱ T) :=
  unitaryGroupOf.siegelTransvection (isHermitian_splitGram hT)
    (by rw [star_single_inl_dotProduct_splitGram_mulVec a, Pi.single_eq_of_ne (by simp)])
    (by rw [star_single_inl_dotProduct_splitGram_mulVec a, hv])
    (heisenberg_param_admissible hT hτ hβ v)

/-- Explicit action of `TauCeti.floorHeisenbergElement` on a vector `w`. -/
theorem floorHeisenbergElement_mulVec (hT : T.IsHermitian) {τ : R} (hτ : τ + star τ = 1)
    (a : Fin ϱ) {v : SplitIndex ϱ μ → R} (hv : v (.inr (.inr a)) = 0) {β : R} (hβ : star β = -β)
    (w : SplitIndex ϱ μ → R) :
    ((floorHeisenbergElement hT hτ a hv hβ : GL (SplitIndex ϱ μ) R) :
        Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) *ᵥ w =
      w + w (.inr (.inr a)) • v + ((β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v)) * w (.inr (.inr a)) -
        star v ⬝ᵥ splitGram ϱ T *ᵥ w) • Pi.single (.inl a) 1 := by
  have hstar (u : SplitIndex ϱ μ → R) : ⇑(starRingEnd R) ∘ u = star u :=
    funext fun _ ↦ starRingEnd_apply _
  rw [floorHeisenbergElement, unitaryGroupOf.val_siegelTransvection, siegelTransvection_mulVec,
    hstar, hstar, one_mul, star_single_inl_dotProduct_splitGram_mulVec a, smul_add, smul_smul,
    mul_comm (w (.inr (.inr a)))]
  module

private lemma floorHeisenbergElement_apply (hT : T.IsHermitian) {τ : R} (hτ : τ + star τ = 1)
    (a : Fin ϱ) {v : SplitIndex ϱ μ → R} (hv : v (.inr (.inr a)) = 0) {β : R} (hβ : star β = -β)
    (i j : SplitIndex ϱ μ) :
    ((floorHeisenbergElement hT hτ a hv hβ : GL (SplitIndex ϱ μ) R) :
        Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) i j =
      (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) i j + (if j = .inr (.inr a) then v i else 0)
        + (if i = .inl a then (if j = .inr (.inr a) then β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v)
          else 0) - star v ⬝ᵥ splitGram ϱ T *ᵥ Pi.single j 1 else 0) := by
  simpa only [mulVec_single_one, col_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    eq_comm (a := (Sum.inr (Sum.inr a) : SplitIndex ϱ μ)),
    eq_comm (a := (Sum.inl a : SplitIndex ϱ μ))] using
    congrFun (floorHeisenbergElement_mulVec hT hτ a hv hβ (Pi.single j 1)) i

/-- **The Heisenberg group law** on floor `a`. -/
theorem floorHeisenbergElement_mul (hT : T.IsHermitian) {τ : R} (hτ : τ + star τ = 1) (a : Fin ϱ)
    {v v' : SplitIndex ϱ μ → R} (hv : v (.inr (.inr a)) = 0) (hv' : v' (.inr (.inr a)) = 0)
    {β β' : R} (hβ : star β = -β) (hβ' : star β' = -β') :
    floorHeisenbergElement hT hτ a hv hβ * floorHeisenbergElement hT hτ a hv' hβ' =
      floorHeisenbergElement hT hτ a (v := v + v') (by simp only [Pi.add_apply, hv, hv', add_zero])
        (β := β + β' + (τ * (star v' ⬝ᵥ splitGram ϱ T *ᵥ v) -
          star (τ * (star v' ⬝ᵥ splitGram ϱ T *ᵥ v))))
        (by simp only [star_add, star_sub, star_star, hβ, hβ']; abel) := by
  have hstar (u : SplitIndex ϱ μ → R) : ⇑(starRingEnd R) ∘ u = star u :=
    funext fun _ ↦ starRingEnd_apply _
  have hmul := siegelTransvection_mul_siegelTransvection (Q := splitGram ϱ T) (σ := starRingEnd R)
    (ε := 1) (u := Pi.single (.inl a) 1) (w₁ := v) (w₂ := v')
    (by rw [hstar, star_single_inl_dotProduct_splitGram_mulVec a, Pi.single_eq_of_ne (by simp)])
    (by rw [hstar, star_single_inl_dotProduct_splitGram_mulVec a, hv'])
    (by rw [hstar, ← (isHermitian_splitGram hT).star_dotProduct_mulVec_comm,
      star_single_inl_dotProduct_splitGram_mulVec a, hv, star_zero])
    (β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v)) (β' - τ * (star v' ⬝ᵥ splitGram ϱ T *ᵥ v'))
  rw [hstar] at hmul
  have hc : (β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v)) +
      (β' - τ * (star v' ⬝ᵥ splitGram ϱ T *ᵥ v')) - 1 * (star v ⬝ᵥ splitGram ϱ T *ᵥ v') =
      β + β' + (τ * (star v' ⬝ᵥ splitGram ϱ T *ᵥ v) -
        star (τ * (star v' ⬝ᵥ splitGram ϱ T *ᵥ v))) -
        τ * (star (v + v') ⬝ᵥ splitGram ϱ T *ᵥ (v + v')) := by
    simp only [star_add, add_dotProduct, mulVec_add, dotProduct_add, star_mul',
      (isHermitian_splitGram hT).star_dotProduct_mulVec_comm v' v]
    linear_combination (star v ⬝ᵥ splitGram ϱ T *ᵥ v') * hτ
  ext i j
  simpa only [floorHeisenbergElement, Subgroup.coe_mul, Units.val_mul,
    unitaryGroupOf.val_siegelTransvection, hc] using congrFun₂ hmul i j

end SplitIndex

section FloorUnipotent

variable {R κ : Type*} [CommRing R] [StarRing R] [Fintype κ] [DecidableEq κ]
  {ϱ : ℕ} {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- A floor Heisenberg element of floor `a` lies in `TauCeti.floorUnipotent ϱ T a` when `v`
vanishes on floors `< a` (as well as at `e*_a`). -/
theorem floorHeisenbergElement_mem_floorUnipotent (hT : T.IsHermitian) {τ : R}
    (hτ : τ + star τ = 1) (a : Fin ϱ) {v : BesselIndex ϱ κ → R} (hv : v (.inr (.inr a)) = 0)
    (hv_lt : ∀ i, besselFloor i < a → v i = 0) {β : R} (hβ : star β = -β) :
    floorHeisenbergElement hT hτ a hv hβ ∈ floorUnipotent ϱ T a := by
  have horth {j : BesselIndex ϱ κ} (hj : besselFloor j ≤ a) (hje : j ≠ .inr (.inr a)) :
      star v ⬝ᵥ splitGram ϱ T *ᵥ Pi.single j 1 = 0 := by
    rw [← (isHermitian_splitGram hT).star_dotProduct_mulVec_comm]
    rcases j with c | ((m | u) | c)
    · rcases eq_or_lt_of_le (by simpa only [besselFloor_inl] using hj : (c : ℕ) ≤ a) with h | h
      · rw [Fin.ext h, star_single_inl_dotProduct_splitGram_mulVec a, hv, star_zero]
      · rw [star_single_inl_dotProduct_splitGram_mulVec c,
          hv_lt _ (by simpa only [besselFloor_eStar] using h), star_zero]
    · simp only [besselFloor_x] at hj; omega
    · simp only [besselFloor_z] at hj; omega
    · have hne : (c : ℕ) ≠ a := fun h ↦ hje (by rw [Fin.ext h])
      rw [star_single_eStar_dotProduct_splitGram_mulVec c, hv_lt _ (by
        simp only [besselFloor_inl, besselFloor_eStar] at hj ⊢; omega), star_zero]
  rw [mem_floorUnipotent, mem_floorFixingSubgroup, mem_unipotentBelow]
  refine ⟨fun i j hj ↦ ?_, fun i j hij ↦ ?_⟩
  · have hje : j ≠ .inr (.inr a) := by rintro rfl; simp only [besselFloor_eStar] at hj; omega
    simp only [floorHeisenbergElement_apply, hje, ↓reduceIte, horth (le_of_lt hj) hje, sub_self,
      ite_self, add_zero]
  · by_cases hje : j = .inr (.inr a)
    · subst hje
      rcases i with c | ((m | u) | c) <;>
        simp only [besselFloor_inl, besselFloor_x, besselFloor_z, besselFloor_eStar,
          splitLevel_inl, splitLevel_middle, splitLevel_eStar, Nat.lt_succ_self, ↓reduceIte] at hij
      all_goals try (split_ifs at hij <;> omega)
      have hvi : v (.inr (.inr c)) = 0 := by
        rcases eq_or_lt_of_le (by split_ifs at hij <;> omega : (c : ℕ) ≤ a) with h | h
        · rw [Fin.ext h, hv]
        · exact hv_lt _ (by simpa only [besselFloor_eStar] using h)
      simp only [floorHeisenbergElement_apply, reduceCtorEq, ↓reduceIte, hvi, add_zero]
    · by_cases hia : i = .inl a
      · subst hia
        have hjle : besselFloor j ≤ a := by
          simp only [besselFloor_inl, splitLevel_inl, Nat.lt_succ_self, ↓reduceIte] at hij
          split_ifs at hij <;> omega
        simp only [floorHeisenbergElement_apply, hje, ↓reduceIte, horth hjle hje, sub_self,
          add_zero]
      · simp only [floorHeisenbergElement_apply, hje, hia, ↓reduceIte, add_zero]

end FloorUnipotent

end TauCeti
