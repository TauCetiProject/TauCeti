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

Let `R` be a commutative star ring with a fixed element `τ` satisfying `τ + star τ = 1` (for
example `τ = 1 / 2` when `2` is invertible), and let `h(v, w) = star v ⬝ᵥ splitGram ϱ T *ᵥ w` be
the hermitian form defined by `TauCeti.splitGram ϱ T` for a hermitian middle block `T`. For a floor
`a : Fin ϱ`, a vector `v` with `v (e*_a) = 0`, and a skew-adjoint scalar `β` (`star β = -β`), the
choice of `τ` makes `β - τ * h(v, v)` admissible for every skew-adjoint `β`, so the Siegel
transformation `ν_a(v, β) = S(e_a, v, β - τ * h(v, v))` (`TauCeti.floorHeisenbergElement`) lies in
`Matrix.unitaryGroupOf (TauCeti.splitGram ϱ T)`.

These Heisenberg elements parametrize and generate the floor unipotent subgroup
`𝒩_a = TauCeti.floorUnipotent ϱ T a` used in the Bessel/floor analysis. We prove their vector
action (`TauCeti.floorHeisenbergElement_mulVec`,
`TauCeti.floorHeisenbergElement_mulVec_single_eStar`), matrix entries
(`TauCeti.floorHeisenbergElement_apply`), identity, multiplication, and inverse laws
(`TauCeti.floorHeisenbergElement_zero`, `TauCeti.floorHeisenbergElement_mul_floorHeisenbergElement`,
`TauCeti.floorHeisenbergElement_inv`), and membership in `TauCeti.floorUnipotent ϱ T a`
(`TauCeti.floorHeisenbergElement_mem_floorUnipotent`).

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

omit [Fintype μ] [DecidableEq μ] in
private lemma starRingEnd_comp_eq_star (u : SplitIndex ϱ μ → R) :
    ⇑(starRingEnd R) ∘ u = star u :=
  funext fun _ ↦ starRingEnd_apply _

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
    (by rw [Pi.star_single, star_one, single_dotProduct, one_mul, splitGram_mulVec_inl T a,
      Pi.single_eq_of_ne (by simp)])
    (by rw [Pi.star_single, star_one, single_dotProduct, one_mul, splitGram_mulVec_inl, hv])
    (heisenberg_param_admissible hT hτ hβ v)

/-- Explicit action of `TauCeti.floorHeisenbergElement` on a vector `w`. -/
theorem floorHeisenbergElement_mulVec (hT : T.IsHermitian) {τ : R} (hτ : τ + star τ = 1)
    (a : Fin ϱ) {v : SplitIndex ϱ μ → R} (hv : v (.inr (.inr a)) = 0) {β : R} (hβ : star β = -β)
    (w : SplitIndex ϱ μ → R) :
    ((floorHeisenbergElement hT hτ a hv hβ : GL (SplitIndex ϱ μ) R) :
        Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) *ᵥ w =
      w + w (.inr (.inr a)) • v + ((β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v)) * w (.inr (.inr a)) -
        star v ⬝ᵥ splitGram ϱ T *ᵥ w) • Pi.single (.inl a) 1 := by
  rw [floorHeisenbergElement, unitaryGroupOf.val_siegelTransvection, siegelTransvection_mulVec,
    starRingEnd_comp_eq_star, starRingEnd_comp_eq_star, one_mul, Pi.star_single, star_one,
    single_dotProduct, one_mul, splitGram_mulVec_inl, smul_add, smul_smul,
    mul_comm (w (.inr (.inr a)))]
  module

/-- Action of `TauCeti.floorHeisenbergElement` on the basis vector `e*_a`. -/
theorem floorHeisenbergElement_mulVec_single_eStar (hT : T.IsHermitian) {τ : R}
    (hτ : τ + star τ = 1) (a : Fin ϱ) {v : SplitIndex ϱ μ → R} (hv : v (.inr (.inr a)) = 0)
    {β : R} (hβ : star β = -β) :
    ((floorHeisenbergElement hT hτ a hv hβ : GL (SplitIndex ϱ μ) R) :
        Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) *ᵥ Pi.single (.inr (.inr a)) 1 =
      Pi.single (.inr (.inr a)) 1 + v +
        (β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v) - star (v (.inl a))) • Pi.single (.inl a) 1 := by
  rw [floorHeisenbergElement_mulVec, Pi.single_eq_same, one_smul, mul_one,
    ← (isHermitian_splitGram hT).star_dotProduct_mulVec_comm (Pi.single (.inr (.inr a)) 1) v,
    Pi.star_single, star_one, single_dotProduct, one_mul, splitGram_mulVec_eStar]

/-- Explicit matrix entries of `TauCeti.floorHeisenbergElement`. -/
theorem floorHeisenbergElement_apply (hT : T.IsHermitian) {τ : R} (hτ : τ + star τ = 1)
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

/-- The floor Heisenberg element with `v = 0` and `β = 0` is the identity `1`. -/
@[simp]
theorem floorHeisenbergElement_zero (hT : T.IsHermitian) {τ : R} (hτ : τ + star τ = 1)
    (a : Fin ϱ) :
    floorHeisenbergElement hT hτ a (v := 0) rfl (β := 0)
      (by simp only [star_zero, neg_zero]) = 1 := by
  ext i j
  simp [floorHeisenbergElement_apply]

/-- **The Heisenberg group law** on floor `a`:
`ν_a(v, β) * ν_a(v', β') = ν_a(v + v', β + β' + τ * h(v', v) - star (τ * h(v', v)))`. -/
theorem floorHeisenbergElement_mul_floorHeisenbergElement (hT : T.IsHermitian) {τ : R}
    (hτ : τ + star τ = 1) (a : Fin ϱ) {v v' : SplitIndex ϱ μ → R}
    (hv : v (.inr (.inr a)) = 0) (hv' : v' (.inr (.inr a)) = 0)
    {β β' : R} (hβ : star β = -β) (hβ' : star β' = -β') :
    floorHeisenbergElement hT hτ a hv hβ * floorHeisenbergElement hT hτ a hv' hβ' =
      floorHeisenbergElement hT hτ a (v := v + v') (by simp only [Pi.add_apply, hv, hv', add_zero])
        (β := β + β' + (τ * (star v' ⬝ᵥ splitGram ϱ T *ᵥ v) -
          star (τ * (star v' ⬝ᵥ splitGram ϱ T *ᵥ v))))
        (by simp only [star_add, star_sub, star_star, hβ, hβ']; abel) := by
  have hmul := siegelTransvection_mul_siegelTransvection (Q := splitGram ϱ T) (σ := starRingEnd R)
    (ε := 1) (u := Pi.single (.inl a) 1) (w₁ := v) (w₂ := v')
    (by rw [starRingEnd_comp_eq_star, Pi.star_single, star_one, single_dotProduct, one_mul,
      splitGram_mulVec_inl, Pi.single_eq_of_ne (by simp)])
    (by rw [starRingEnd_comp_eq_star, Pi.star_single, star_one, single_dotProduct, one_mul,
      splitGram_mulVec_inl, hv'])
    (by rw [starRingEnd_comp_eq_star, ← (isHermitian_splitGram hT).star_dotProduct_mulVec_comm,
      Pi.star_single, star_one, single_dotProduct, one_mul, splitGram_mulVec_inl, hv, star_zero])
    (β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v)) (β' - τ * (star v' ⬝ᵥ splitGram ϱ T *ᵥ v'))
  rw [starRingEnd_comp_eq_star] at hmul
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

/-- The inverse of `ν_a(v, β)` is `ν_a(-v, -β + (τ * h(v, v) - star (τ * h(v, v))))`
(which simplifies to `ν_a(-v, -β)` when `star τ = τ`). -/
theorem floorHeisenbergElement_inv (hT : T.IsHermitian) {τ : R} (hτ : τ + star τ = 1) (a : Fin ϱ)
    {v : SplitIndex ϱ μ → R} (hv : v (.inr (.inr a)) = 0) {β : R} (hβ : star β = -β) :
    (floorHeisenbergElement hT hτ a hv hβ)⁻¹ =
      floorHeisenbergElement hT hτ a (v := -v) (by simp only [Pi.neg_apply, hv, neg_zero])
        (β := -β + (τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v) -
          star (τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v))))
        (by simp only [star_add, star_neg, star_sub, star_star, hβ]; abel) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [floorHeisenbergElement_mul_floorHeisenbergElement]
  convert floorHeisenbergElement_zero hT hτ a using 2
  · exact add_neg_cancel v
  · simp only [star_neg, neg_dotProduct, mul_neg, star_neg]
    abel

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
  have hv_le (c : Fin ϱ) (hc : (c : ℕ) ≤ a) : v (.inr (.inr c)) = 0 := by
    rcases eq_or_lt_of_le hc with h | h
    · rw [Fin.ext h, hv]
    · exact hv_lt _ (by simpa only [besselFloor_eStar] using h)
  have horth {j : BesselIndex ϱ κ} (hj : besselFloor j ≤ a) (hje : j ≠ .inr (.inr a)) :
      star v ⬝ᵥ splitGram ϱ T *ᵥ Pi.single j 1 = 0 := by
    rw [← (isHermitian_splitGram hT).star_dotProduct_mulVec_comm]
    rcases j with c | ((m | u) | c)
    · rw [Pi.star_single, star_one, single_dotProduct, one_mul, splitGram_mulVec_inl,
        hv_le c (by simpa only [besselFloor_inl] using hj), star_zero]
    · simp only [besselFloor_x] at hj; omega
    · simp only [besselFloor_z] at hj; omega
    · have hne : (c : ℕ) ≠ a := fun h ↦ hje (by rw [Fin.ext h])
      rw [Pi.star_single, star_one, single_dotProduct, one_mul, splitGram_mulVec_eStar,
        hv_lt (.inl c) (by simp only [besselFloor_inl, besselFloor_eStar] at hj ⊢; omega),
        star_zero]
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
      · split_ifs at hij <;> omega
      · split_ifs at hij <;> omega
      · split_ifs at hij <;> omega
      · simp only [floorHeisenbergElement_apply, reduceCtorEq, ↓reduceIte,
          hv_le c (by split_ifs at hij <;> omega), add_zero]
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
