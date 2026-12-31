/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# Valuation characterization and monomial conjugation for parahoric subgroups of `GL_m(K)`

Over a field `K` with valuation subring `A` and maximal ideal `𝔪 = IsLocalRing.maximalIdeal A`,
combining the integral-lifting criterion between `GL m A` and `GL m K` with the entry formula
`TauCeti.coe_permutationGL_mul_diagGL_inv_mul_mul_apply` yields the valuation criterion for
membership in the image of `TauCeti.parahoricSubgroup τ 𝔪`, a general valuation criterion for
monomial conjugation into a parahoric subgroup, a uniformizer criterion between two parahoric
subgroups, and diagonal conjugations by `GeneralLinearGroup.diagonal (Pi.mulSingle i ϖ⁻¹)` and
`GeneralLinearGroup.diagonal (Pi.mulSingle b ϖ)`.

## Main declarations

* `Valuation.Integers.mem_map_parahoricSubgroup_iff`: valuation criterion for membership in the
  image of `TauCeti.parahoricSubgroup τ 𝔪` in `GL_m(K)`, for the integers `O` of any valuation of
  `K` and the maximal ideal `𝔪` of `O`.
* `TauCeti.mem_map_parahoricSubgroup_iff`: the same criterion for a valuation subring `A`.
* `ValuationSubring.permutationGL_mul_diagGL_inv_mul_mul_mem_map_parahoricSubgroup`: valuation
  criterion for conjugation by `permutationGL σ * GeneralLinearGroup.diagonal t` into the image of
  `TauCeti.parahoricSubgroup τ 𝔪`.
* `ValuationSubring.permutationGL_mul_diagGL_inv_mul_mul_mem_map_parahoricSubgroup_of_uniformizer`:
  uniformizer criterion for conjugation by `permutationGL σ * GeneralLinearGroup.diagonal t` between
  two parahoric
  subgroups.
* `ValuationSubring.conj_diagGL_mulSingle_inv_mem_map_parahoricSubgroup`: conjugation by
  `GeneralLinearGroup.diagonal (Pi.mulSingle i ϖ⁻¹)` sends elements of the parahoric subgroup for
  `OrderDual.toDual (min · i)` with off-diagonal `i`-th column in `𝔪` into the parahoric subgroup
  obtained from it by moving index `i` to the bottom of the order (off-diagonal `i`-th row in `𝔪`,
  `i`-th column unconstrained, and remaining entries keeping the `OrderDual.toDual (min · i)`
  conditions).
* `ValuationSubring.conj_diagGL_mulSingle_mem_map_parahoricSubgroup`: conjugating an element of the
  line-stabilizer parahoric subgroup at an index `b` whose `b`-row vanishes off `(b, b)` by
  `GeneralLinearGroup.diagonal (Pi.mulSingle b ϖ)` (`v ϖ ≤ 1`) keeps it in the line-stabilizer
  parahoric subgroup.

## References

* Adapted from `New.conj_monomial_mem_blockParahoric_of_mem` and `New.conj_monomial_apply_self_mem`
  in `src/Lib/LocalGL/Iwahori/QuadraticRelation.lean` and
  `New.conj_diagGL_mulSingle_mem_blockParahoric` and
  `New.Patching.conj_diagGL_mulSingle_zero_mem_blockParahoric` in
  `src/Lib/LocalGL/Iwahori/SphericalExponents.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), generalized from
  `GL_N` over a `ℤᵐ⁰`-valued field with `log` bounds to an arbitrary field `K`, valuation subring
  `A`, finite index type `m`, and linear-order labellings.
-/

public section

open Matrix

namespace ValuationSubring

open TauCeti

/-- **Valuation criterion for a parahoric subgroup.** Let the local ring `O` be the ring of integers
of a valuation `v` of a field `K`. An invertible matrix over `K` comes from the parahoric subgroup
of `GL_m(O)` for the labelling `τ` and the maximal ideal exactly when its entries have valuation at
most `1`, its entries `(i, j)` with `τ i < τ j` have valuation less than `1`, and its determinant
has valuation `1`. -/
theorem _root_.Valuation.Integers.mem_map_parahoricSubgroup_iff {K Γ₀ O m α : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} [CommRing O] [IsLocalRing O]
    [Algebra O K] [Fintype m] [DecidableEq m] [LinearOrder α] (hv : v.Integers O) {τ : m → α}
    {g : GL m K} :
    g ∈ (parahoricSubgroup τ (IsLocalRing.maximalIdeal O)).map
        (GeneralLinearGroup.map (algebraMap O K)) ↔
      (∀ i j, v (g i j) ≤ 1) ∧ (∀ i j, τ i < τ j → v (g i j) < 1) ∧ v g.val.det = 1 := by
  have hlt (k : GL m O) (i j : m) : k i j ∈ IsLocalRing.maximalIdeal O ↔
      v (GeneralLinearGroup.map (algebraMap O K) k i j) < 1 := by
    rw [GeneralLinearGroup.map_apply, IsLocalRing.mem_maximalIdeal,
      _root_.mem_nonunits_iff, (hv.map_le_one _).lt_iff_ne, hv.isUnit_iff_valuation_eq_one]
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨hle, hdet⟩ := hv.mem_range_map_algebraMap_iff.1 ⟨k, rfl⟩
    exact ⟨hle, fun i j hij ↦ (hlt k i j).1 ((mem_parahoricSubgroup _ _).1 hk i j hij), hdet⟩
  · rintro ⟨hle, hlow, hdet⟩
    obtain ⟨k, rfl⟩ := hv.mem_range_map_algebraMap_iff.2 ⟨hle, hdet⟩
    exact ⟨k, (mem_parahoricSubgroup _ _).2 fun i j hij ↦ (hlt k i j).2 (hlow i j hij), rfl⟩

variable {K : Type*} [Field K] (A : ValuationSubring K)

/-- **Valuation criterion for membership in a parahoric subgroup of `GL_m(K)`.** An invertible
matrix `g : GL m K` lies in the image of `parahoricSubgroup τ (maximalIdeal A)` if and only if all
of its entries have valuation at most `1`, its entries `(i, j)` with `τ i < τ j` have valuation
strictly less than `1`, and its determinant has valuation `1`. -/
theorem _root_.TauCeti.mem_map_parahoricSubgroup_iff {m α : Type*} [Fintype m] [DecidableEq m]
    [LinearOrder α] {τ : m → α} {g : GL m K} :
    g ∈ (parahoricSubgroup τ (IsLocalRing.maximalIdeal A)).map
      (GeneralLinearGroup.map (algebraMap A K)) ↔
      (∀ i j : m, A.valuation ((g : Matrix m m K) i j) ≤ 1) ∧
      (∀ i j : m, τ i < τ j → A.valuation ((g : Matrix m m K) i j) < 1) ∧
      A.valuation (g : Matrix m m K).det = 1 :=
  (ValuationRing.integers A K).mem_map_parahoricSubgroup_iff

/-- Valuation criterion for a monomial conjugate
`(permutationGL σ * GeneralLinearGroup.diagonal t)⁻¹ * g *
(permutationGL σ * GeneralLinearGroup.diagonal t)` to lie in the image of `TauCeti.parahoricSubgroup
τ (maximalIdeal A)`
in `GL m K`. -/
theorem permutationGL_mul_diagGL_inv_mul_mul_mem_map_parahoricSubgroup {m α : Type*} [Fintype m]
    [DecidableEq m] [LinearOrder α] (τ : m → α) (σ : Equiv.Perm m) (t : m → Kˣ) {g : GL m K}
    (hdet : A.valuation (g : Matrix m m K).det = 1)
    (hint : ∀ a b : m,
      A.valuation ((g : Matrix m m K) (σ a) (σ b)) * A.valuation (t b : K) ≤
        A.valuation (t a : K))
    (hlow : ∀ a b : m, τ a < τ b →
      A.valuation ((g : Matrix m m K) (σ a) (σ b)) * A.valuation (t b : K) <
        A.valuation (t a : K)) :
    (permutationGL (k := K) σ * GeneralLinearGroup.diagonal t)⁻¹ * g *
        (permutationGL (k := K) σ * GeneralLinearGroup.diagonal t) ∈
      (parahoricSubgroup τ (IsLocalRing.maximalIdeal A)).map
        (GeneralLinearGroup.map (algebraMap A K)) := by
  set c : GL m K :=
    (permutationGL (k := K) σ * GeneralLinearGroup.diagonal t)⁻¹ * g *
        (permutationGL (k := K) σ * GeneralLinearGroup.diagonal t)
  have hval (a b : m) : A.valuation ((c : Matrix m m K) a b) = (A.valuation (t a : K))⁻¹ *
      (A.valuation ((g : Matrix m m K) (σ a) (σ b)) * A.valuation (t b : K)) := by
    rw [TauCeti.coe_permutationGL_mul_diagGL_inv_mul_mul_apply, map_mul, map_mul,
      Units.val_inv_eq_inv_val, map_inv₀, mul_assoc]
  rw [mem_map_parahoricSubgroup_iff]
  refine ⟨fun a b ↦ ?_, fun a b hab ↦ ?_, ?_⟩
  · rw [hval]
    exact (inv_mul_le_iff₀ (pos_iff_ne_zero.mpr (by simp))).mpr (by simpa using hint a b)
  · rw [hval, inv_mul_lt_iff₀ (pos_iff_ne_zero.mpr (by simp))]; simpa using hlow a b hab
  · have hcdet : (c : Matrix m m K).det = (g : Matrix m m K).det := by
      simpa only [c, Units.val_mul] using
        Matrix.det_units_conj' (permutationGL (k := K) σ *
            GeneralLinearGroup.diagonal t) (g : Matrix m m K)
    rw [hcdet, hdet]

/-- **Uniformizer criterion for monomial conjugation between parahoric subgroups.** Given a
uniformizer `ϖ : Kˣ` of `A` and `g` in the image of `parahoricSubgroup τ₂ (maximalIdeal A)`, the
conjugate `p⁻¹ * g * p` by the monomial matrix
`p = permutationGL σ * GeneralLinearGroup.diagonal t` lies in the image of
`parahoricSubgroup τ₁ (maximalIdeal A)` whenever every nonzero entry `g (σ a) (σ b)` satisfies the
valuation-step inequality between `τ₂` and `τ₁`. -/
theorem permutationGL_mul_diagGL_inv_mul_mul_mem_map_parahoricSubgroup_of_uniformizer
    {m α β : Type*} [Fintype m] [DecidableEq m] [LinearOrder α] [LinearOrder β]
    (τ₁ : m → α) (τ₂ : m → β) (σ : Equiv.Perm m) (t : m → Kˣ) {ϖ : Kˣ}
    (hϖ : A.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, A.valuation x < 1 → A.valuation x ≤ A.valuation (ϖ : K)) {g : GL m K}
    (hg : g ∈ (parahoricSubgroup τ₂ (IsLocalRing.maximalIdeal A)).map
      (GeneralLinearGroup.map (algebraMap A K)))
    (ht : ∀ a b : m, (g : Matrix m m K) (σ a) (σ b) = 0 ∨
      A.valuation (t b : K) * (if τ₂ (σ a) < τ₂ (σ b) then A.valuation (ϖ : K) else 1) ≤
        A.valuation (t a : K) * (if τ₁ a < τ₁ b then A.valuation (ϖ : K) else 1)) :
    (permutationGL (k := K) σ * GeneralLinearGroup.diagonal t)⁻¹ * g *
        (permutationGL (k := K) σ * GeneralLinearGroup.diagonal t) ∈
      (parahoricSubgroup τ₁ (IsLocalRing.maximalIdeal A)).map
        (GeneralLinearGroup.map (algebraMap A K)) := by
  obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hg
  rw [mem_parahoricSubgroup] at hk
  have hstep (a b : m) (hle : A.valuation (t b : K) *
      (if τ₂ (σ a) < τ₂ (σ b) then A.valuation (ϖ : K) else 1) ≤
      A.valuation (t a : K) * (if τ₁ a < τ₁ b then A.valuation (ϖ : K) else 1)) :
      A.valuation (((k : Matrix m m A) (σ a) (σ b) : K)) * A.valuation (t b : K) ≤
        A.valuation (t a : K) * (if τ₁ a < τ₁ b then A.valuation (ϖ : K) else 1) := by
    have hentry : A.valuation (((k : Matrix m m A) (σ a) (σ b) : K)) ≤
        if τ₂ (σ a) < τ₂ (σ b) then A.valuation (ϖ : K) else 1 := by
      by_cases h : τ₂ (σ a) < τ₂ (σ b)
      · simp only [h, ↓reduceIte]
        exact hϖ_max _ ((A.valuation_lt_one_iff _).mp (hk (σ a) (σ b) h))
      · simp only [h, ↓reduceIte]
        exact (A.valuation_le_one_iff _).mpr ((k : Matrix m m A) (σ a) (σ b)).prop
    calc _ ≤ (if τ₂ (σ a) < τ₂ (σ b) then A.valuation (ϖ : K) else 1) * A.valuation (t b : K) := by
            gcongr
      _ = A.valuation (t b : K) * _ := mul_comm _ _
      _ ≤ _ := hle
  refine A.permutationGL_mul_diagGL_inv_mul_mul_mem_map_parahoricSubgroup τ₁ σ t
    (A.valuation_det_map_eq_one k) (fun a b ↦ ?_) (fun a b hab ↦ ?_)
  · rcases ht a b with h0 | hle
    · simp [h0]
    · refine (hstep a b hle).trans ?_
      by_cases h : τ₁ a < τ₁ b
      · simp only [h, ↓reduceIte]; exact mul_le_of_le_one_right' hϖ.le
      · simp only [h, ↓reduceIte, mul_one, le_rfl]
  · rcases ht a b with h0 | hle
    · simp [h0, pos_iff_ne_zero]
    · exact ((hstep a b hle).trans_eq (by simp only [hab, ↓reduceIte])).trans_lt
        (mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr (by simp)) hϖ)

/-- Conjugating an element `p` of the parahoric subgroup for `OrderDual.toDual (min · i)` whose
off-diagonal entries in column `i` lie in `maximalIdeal A` by
`GeneralLinearGroup.diagonal (Pi.mulSingle i ϖ⁻¹)` (for a
uniformizer `ϖ`) lands in the parahoric subgroup obtained from it by moving index `i` to the bottom
of the order (`Function.update (fun a ↦ OrderDual.toDual (min a i : WithTop m)) i`
`(OrderDual.toDual ⊤)`): its off-diagonal entries in row `i` lie in `maximalIdeal A`, its column
`i` is unconstrained, and all other entries keep the `OrderDual.toDual (min · i)` conditions. -/
theorem conj_diagGL_mulSingle_inv_mem_map_parahoricSubgroup
    {m : Type*} [Fintype m] [LinearOrder m] (i : m) {ϖ : Kˣ}
    (hϖ : A.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, A.valuation x < 1 → A.valuation x ≤ A.valuation (ϖ : K)) {p : GL m K}
    (hp : p ∈ (parahoricSubgroup (fun a : m ↦ OrderDual.toDual (min a i))
        (IsLocalRing.maximalIdeal A)).map (GeneralLinearGroup.map (algebraMap A K)))
    (hp_col : ∀ r ≠ i, A.valuation ((p : Matrix m m K) r i) < 1) :
    (GeneralLinearGroup.diagonal (Pi.mulSingle i ϖ⁻¹))⁻¹ * p *
        GeneralLinearGroup.diagonal (Pi.mulSingle i ϖ⁻¹) ∈
      (parahoricSubgroup
          (Function.update (fun a : m ↦ OrderDual.toDual ((min a i : m) : WithTop m)) i
            (OrderDual.toDual ⊤))
          (IsLocalRing.maximalIdeal A)).map (GeneralLinearGroup.map (algebraMap A K)) := by
  let τ₁ : m → (WithTop m)ᵒᵈ := Function.update
    (fun a : m ↦ OrderDual.toDual ((min a i : m) : WithTop m)) i (OrderDual.toDual ⊤)
  let τ₂ : m → (WithBot m)ᵒᵈ := Function.update
    (fun a : m ↦ OrderDual.toDual ((min a i : m) : WithBot m)) i (OrderDual.toDual ⊥)
  obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hp
  rw [mem_parahoricSubgroup] at hk
  have hp₂ : GeneralLinearGroup.map (algebraMap A K) k ∈
      (parahoricSubgroup τ₂ (IsLocalRing.maximalIdeal A)).map
        (GeneralLinearGroup.map (algebraMap A K)) := by
    refine Subgroup.mem_map.mpr ⟨k, (mem_parahoricSubgroup ..).mpr fun a b hab ↦ ?_, rfl⟩
    by_cases ha : a = i
    · simp [τ₂, ha] at hab
    · by_cases hb : b = i
      · subst hb; exact (A.valuation_lt_one_iff _).mpr (by simpa using hp_col a ha)
      · exact hk a b (by simpa [τ₂, ha, hb] using hab)
  simpa only [map_one, one_mul] using
    A.permutationGL_mul_diagGL_inv_mul_mul_mem_map_parahoricSubgroup_of_uniformizer τ₁ τ₂ 1
      (Pi.mulSingle i ϖ⁻¹) hϖ hϖ_max hp₂ fun a b ↦ Or.inr <| by
        rcases eq_or_ne a i with ha | ha <;> rcases eq_or_ne b i with hb | hb
        · simp [τ₁, τ₂, ha, hb]
        · subst ha
          have hlt : τ₁ a < τ₁ b := by
            dsimp only [τ₁]; rw [Function.update_self, Function.update_of_ne hb]
            exact WithTop.coe_lt_top (min b a)
          have hnlt : ¬ τ₂ a < τ₂ b := by
            dsimp only [τ₂]; rw [Function.update_self]; exact not_lt_of_ge _root_.le_top
          simp [hb, hlt, hnlt, Units.val_inv_eq_inv_val, map_inv₀]
        · subst hb
          have hlt : τ₂ a < τ₂ b := by
            dsimp only [τ₂]; rw [Function.update_self, Function.update_of_ne ha]
            exact WithBot.bot_lt_coe (min a b)
          have hnlt : ¬ τ₁ a < τ₁ b := by
            dsimp only [τ₁]; rw [Function.update_self]; exact not_lt_of_ge _root_.bot_le
          simp [ha, hlt, hnlt, Units.val_inv_eq_inv_val, map_inv₀]
        · have hiff : τ₂ a < τ₂ b ↔ τ₁ a < τ₁ b := by simp [τ₁, τ₂, ha, hb]
          simp [ha, hb, hiff]

/-- **Conjugation in the line-stabilizer parahoric.** Let `A` be a valuation subring of `K`, `m` a
finite index type with decidable equality, `b : m`, and `ϖ : Kˣ` with `A.valuation ϖ ≤ 1`. If `g`
lies in the image in `GL m K` of the line-stabilizer parahoric subgroup
`parahoricSubgroup (fun i ↦ decide (i = b)) (maximalIdeal A)` and its `b`-row vanishes off `(b, b)`,
then `d⁻¹ * g * d` again lies in that parahoric subgroup, where
`d = GeneralLinearGroup.diagonal (Pi.mulSingle b ϖ)`. -/
theorem conj_diagGL_mulSingle_mem_map_parahoricSubgroup
    {m : Type*} [Fintype m] [DecidableEq m] (b : m)
    {ϖ : Kˣ} (hϖ : A.valuation (ϖ : K) ≤ 1) {g : GL m K}
    (hg : g ∈ (parahoricSubgroup (fun i : m ↦ decide (i = b)) (IsLocalRing.maximalIdeal A)).map
      (GeneralLinearGroup.map (algebraMap A K)))
    (hrow : ∀ j ≠ b, (g : Matrix m m K) b j = 0) :
    (GeneralLinearGroup.diagonal (Pi.mulSingle b ϖ))⁻¹ * g *
        GeneralLinearGroup.diagonal (Pi.mulSingle b ϖ) ∈
      (parahoricSubgroup (fun i : m ↦ decide (i = b)) (IsLocalRing.maximalIdeal A)).map
        (GeneralLinearGroup.map (algebraMap A K)) := by
  obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hg
  rw [mem_parahoricSubgroup] at hk
  simpa only [map_one, one_mul] using
    A.permutationGL_mul_diagGL_inv_mul_mul_mem_map_parahoricSubgroup (fun i : m ↦ decide (i = b)) 1
      (Pi.mulSingle b ϖ) (A.valuation_det_map_eq_one k)
      (fun i j ↦ by
        rcases eq_or_ne b i with rfl | hi <;> rcases eq_or_ne b j with rfl | hj
        · simpa using mul_le_of_le_one_left'
            ((A.valuation_le_one_iff _).mpr ((k : Matrix m m A) b b).prop)
        · have h0 : ((k : Matrix m m A) b j : K) = 0 := by simpa using hrow j hj.symm
          simp [h0]
        · simpa [hi.symm] using mul_le_one
            ((A.valuation_lt_one_iff _).mp (hk i b (by simp [hi.symm]))).le hϖ
        · simp [hi.symm, hj.symm])
      (fun i j hij ↦ by
        have hi : i ≠ b := by contrapose! hij; simp [hij]
        have hj : j = b := by by_contra hne; simp [hi, hne] at hij
        subst hj
        simpa [hi] using (mul_le_of_le_one_right' hϖ).trans_lt
          ((A.valuation_lt_one_iff _).mp (hk i j hij)))

end ValuationSubring
