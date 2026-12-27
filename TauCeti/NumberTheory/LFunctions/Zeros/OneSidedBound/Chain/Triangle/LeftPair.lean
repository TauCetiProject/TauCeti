/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Grid.Step
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.RatioPairs
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Triangle.Lift

/-!
# Left pairs, reversed pairs and square data of the triangles of the theta chain

In a triangle `z` of spaces of the theta chain, each square has nodes `(i, n + 1)`, `(i, n + 2)`,
`(i + 1, n)` and `(i + 1, n + 1)`. The horizontal arrows along the rows are the lifts
`triangleLift` (here generalized to an arbitrary finite datum `Ψ` modulo the triangle modulus as
`triangleDatumLift`). The vertical arrows between consecutive rows go along the **left pair**
`(i + 1, n) → (i, n + 1)` and its **reversed pair** `(i, n + 1) → (i + 1, n)`, which carry the
character `leftPairChar υ ξ z i r = (gridChar υ ξ (!z) i r)⁻¹ * υ ^ r` at an end of rank `r`.

This file supplies the characters, parameter correspondences, sign and weight bounds, and
theta-lift maps for the left pairs, reversed pairs and squares of the triangles:

* `leftPairChar` and `leftPairAutChar`: the character of the left and reversed pairs of row `i`,
  with its weight and tame part (`hasWeightTamePart_leftPairChar`).
* `gridChar_mul_leftPairChar` and `gridChar_mul_leftPairChar_eq_quotientPair`: the product of the
  character of the lift adding block `n + i + 2` and the left-pair character of row `i`, at two
  ranks with even sum `r`, is the quotient character of distance `n + 1`, twisted by `ξ ^ (n + 1)`
  for `z = false`, times `υ ^ (r / 2)`.
* `occCount_gridSign_add_lt` and `card_gridIndex_le_negWeight_quotientPair`: the sign-count range
  and weight bounds for a square of the triangle.
* `paramsCorrespond_leftPair` and `paramsCorrespond_reversedPair`: for `i + j < 2 ^ D.e`, the
  negated parameters of `(i + 1, 0, j)` and `(i, 0, j + 1)` correspond in both directions for the
  left-pair weights.
* `triangleDatumLift`, `leftPairKernel`, `reversedPairKernel`, `triangleTransposedLift` and
  `triangleReversedLift`: the datum lifts along the rows, the descents along the left pairs, and
  the ascents along the reversed pairs.

## Provenance

Adapted from `New.Data.paramsCorrespond_leftPair` in `src/New/UpperBound/Objects/Parameters.lean`,
`New.Data.leftPairChar`, `New.Data.triangleDatumLift`, `New.Data.triangleTransposedLift` and
`New.Data.triangleReversedLift` in `src/New/Determinant/Chain/TriangleLifts.lean`, and
`New.Data.negCount_gridSigns_add_lt`, `New.Data.card_gridIndex_le_quotientPair_negWeight` and
`New.Data.gridChar_mul_leftPairChar` in `src/New/Determinant/Chain/ChainNorms.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean).
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NNReal NumberField.AdeleRing

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

local notation "U" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (ideleNormMap (maximalRealSubfield (P.hostField (22 * D.e))) (P.hostField (22 * D.e))))

/-! ### Square sign and parameter bounds -/

/-- Fewer than half of the combined signs at the nodes `(i, n + 1)` and `(i + 1, n + 1)` of the
triangle `z` are negative: only base entries can be negative, and each added block is strictly
larger than the base. -/
theorem occCount_gridSign_add_lt (z : Bool) (i n : ℕ) :
    Function.occCount (D.gridSign z i 0 (n + 1)) (-1) +
        Function.occCount (D.gridSign z (i + 1) 0 (n + 1)) (-1) <
      Fintype.card (D.GridIndex z 0 (n + 1)) := by
  have hle (o : ℕ) : Function.occCount (D.gridSign z o 0 (n + 1)) (-1) ≤
      3 ^ D.e' + z.toNat := by
    simpa [D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow] using
      ThetaLift.occCount_gridSign_neg_one_le (enlarged := z)
        (r := 3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e) (t := 5 * 3 ^ D.e') (i := 0) (j := n + 1)
        (3 ^ D.e' + 1 - 2 ^ D.e) o
  have hcard : Fintype.card (D.GridIndex z 0 (n + 1)) =
      3 ^ D.e' + z.toNat + (n + 1) * (5 * 3 ^ D.e' - z.toNat) := by
    rw [← Nat.card_eq_fintype_card, ThetaLift.card_gridIndex,
      D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow, zero_mul, zero_add]
  have hpow : 1 ≤ 3 ^ D.e' := Nat.one_le_pow D.e' 3 (by norm_num)
  have hz : z.toNat ≤ 1 := Bool.toNat_le z
  have hblock : 3 ^ D.e' + z.toNat < 5 * 3 ^ D.e' - z.toNat := by omega
  nlinarith [hle i, hle (i + 1), hcard]

/-- **The parameters correspond along a left pair.** For `i + j < 2 ^ D.e`, the negated doubled
parameters of the nodes `(i + 1, j)` and `(i, j + 1)` of the triangle `z` correspond
(`TauCeti.ParamsCorrespond`) for the left-pair weights `N - gridWeight (!z) i N`. -/
theorem paramsCorrespond_leftPair (z : Bool) {i j : ℕ} (hij : i + j < 2 ^ D.e) :
    ParamsCorrespond
      (fun τ ↦ (Fintype.card (D.GridIndex z 0 j) : ℤ) -
        D.gridWeight (!z) i (Fintype.card (D.GridIndex z 0 j)) τ)
      (fun τ ↦ (Fintype.card (D.GridIndex z 0 (j + 1)) : ℤ) -
        D.gridWeight (!z) i (Fintype.card (D.GridIndex z 0 (j + 1))) τ)
      (fun τ ↦ -D.gridParam z (i + 1) 0 j τ) (fun τ ↦ -D.gridParam z i 0 (j + 1) τ)
      (D.gridSign z (i + 1) 0 j) (D.gridSign z i 0 (j + 1)) := by
  refine (paramsCorrespond_iff ..).2 fun τ ↦ ?_
  have hm := D.chainLength_le_rank
  have h2 := Nat.one_le_two_pow (n := D.e)
  have h5 := D.five_mul_rank_le_halfGap
  have h3 : Odd ((3 : ℕ) ^ D.e') := Odd.pow (by decide)
  have hj : j < 2 ^ D.e := (Nat.le_add_left j i).trans_lt hij
  have h := ThetaLift.isBlockRule_neg_gridParam_insert_first (enlarged := z)
    (k := 3 ^ D.e' + 1 - 2 ^ D.e) (o := i) (j := j)
    (κ := D.cutoffWeight (P.hostPlaceEquiv _ τ)) (g := ((3 : ℕ) ^ D.e') ^ 8)
    (gap := 500 * (Fintype.card (D.GridIndex z 0 j) +
      Fintype.card (D.GridIndex z 0 (j + 1))) ^ 3)
    ((by decide : Odd 5).mul h3) (by omega) (by omega) (by omega)
    (by rw [D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow]; exact h3) hij
    (D.five_hundred_mul_card_gridIndex_add_pow_three_le (Nat.zero_le _) hj.le (Nat.zero_le _) hj)
  have hw (b : ℕ) : D.gridWeight (!z) i (Fintype.card (D.GridIndex z 0 b)) τ =
      -((D.cutoffWeight (P.hostPlaceEquiv _ τ) : ℤ) + (2 * (i : ℤ) + 3) *
        (((3 : ℕ) ^ D.e') ^ 8 : ℕ)) + (Fintype.card (D.GridIndex z 0 b) / 2 : ℕ) := by
    rw [gridWeight_eq_neg_add]
    cases z
    · simp only [Bool.not_not, Bool.toNat_false, Nat.add_zero]
    · simp only [Bool.not_not, Bool.toNat_true,
        Nat.succ_div_of_not_dvd (D.even_card_gridIndex_true 0 b).add_one.not_two_dvd_nat]
  simpa only [hw, gridParam_def] using h

/-- **The parameters correspond along a reversed pair.** For `i + j < 2 ^ D.e`, the negated doubled
parameters of the nodes `(i, j + 1)` and `(i + 1, j)` of the triangle `z` correspond
(`TauCeti.ParamsCorrespond`) for the left-pair weights `N - gridWeight (!z) i N`. -/
theorem paramsCorrespond_reversedPair (z : Bool) {i j : ℕ} (hij : i + j < 2 ^ D.e) :
    ParamsCorrespond
      (fun τ ↦ (Fintype.card (D.GridIndex z 0 (j + 1)) : ℤ) -
        D.gridWeight (!z) i (Fintype.card (D.GridIndex z 0 (j + 1))) τ)
      (fun τ ↦ (Fintype.card (D.GridIndex z 0 j) : ℤ) -
        D.gridWeight (!z) i (Fintype.card (D.GridIndex z 0 j)) τ)
      (fun τ ↦ -D.gridParam z i 0 (j + 1) τ) (fun τ ↦ -D.gridParam z (i + 1) 0 j τ)
      (D.gridSign z i 0 (j + 1)) (D.gridSign z (i + 1) 0 j) :=
  (D.paramsCorrespond_leftPair z hij).symm

/-- For `1 ≤ j ≤ 2 m`, the rank of the node `(0, j)` of the triangle `z` is at most the negated
weight `2 j (3 ^ D.e') ^ 8` of `D.quotientPair` at every infinite place. -/
theorem card_gridIndex_le_negWeight_quotientPair (W : WeilData (P.hostCMType (22 * D.e)))
    (z : Bool) {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ 2 * 2 ^ D.e) (τ : InfinitePlace E) :
    Fintype.card (D.GridIndex z 0 j) ≤ (D.quotientPair W hj hjm).negWeight τ := by
  rw [negWeight_quotientPair]
  have hcard : Fintype.card (D.GridIndex z 0 j) =
      3 ^ D.e' + z.toNat + j * (5 * 3 ^ D.e' - z.toNat) := by
    rw [← Nat.card_eq_fintype_card, ThetaLift.card_gridIndex,
      D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow, zero_mul, zero_add]
  have h5 := D.five_mul_rank_le_halfGap
  have hpow : 1 ≤ 3 ^ D.e' := Nat.one_le_pow D.e' 3 (by norm_num)
  have hz : z.toNat ≤ 1 := Bool.toNat_le z
  have hsub : 5 * 3 ^ D.e' - z.toNat ≤ 5 * 3 ^ D.e' := Nat.sub_le _ _
  nlinarith

/-! ### Left-pair characters and the square character identity -/

variable [IsCMField (P.hostField (22 * D.e))]

/-- The character of the left and reversed pairs of row `i` of the triangle `z`, at an end of rank
`r`: the inverse of `gridChar υ ξ (!z) i r`, times `υ ^ r`. -/
def leftPairChar {m : ℕ} (υ : U →ₜ* Circle) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (z : Bool) (i r : ℕ) : U →ₜ* Circle :=
  (D.gridChar υ ξ (!z) i r)⁻¹ * υ ^ r

/-- Unfolding lemma for `leftPairChar`. -/
theorem leftPairChar_def {m : ℕ} (υ : U →ₜ* Circle) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (z : Bool) (i r : ℕ) :
    D.leftPairChar υ ξ z i r = (D.gridChar υ ξ (!z) i r)⁻¹ * υ ^ r :=
  (rfl)

/-- The left-pair character `leftPairChar` read as an automorphic character of `U(1)`, given that
it is trivial on the principal norm-one ideles. -/
def leftPairAutChar {m : ℕ} (υ : U →ₜ* Circle) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (z : Bool) (i r : ℕ) (h : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.leftPairChar υ ξ z i r x = 1) :
    normOneAutomorphicCharacters E :=
  circleNormOneAutomorphicCharacter (D.leftPairChar υ ξ z i r) h

/-- Unfolding lemma for `leftPairAutChar`. -/
theorem leftPairAutChar_def {m : ℕ} (υ : U →ₜ* Circle) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (z : Bool) (i r : ℕ) (h : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.leftPairChar υ ξ z i r x = 1) :
    D.leftPairAutChar υ ξ z i r h =
      circleNormOneAutomorphicCharacter (D.leftPairChar υ ξ z i r) h :=
  (rfl)

/-- **The weight of a left-pair character.** If `υ` has weight one and trivial tame part, then on
any finite set `S` of places containing the auxiliary places and, when `z = false`, the modulus of
`ξ`, the left-pair character `D.leftPairChar υ ξ z i r` has weight `r - gridWeight (!z) i r` and
tame part `(gridTamePart ξ (!z) i S)⁻¹`. -/
theorem hasWeightTamePart_leftPairChar {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) 1 1 υ)
    (z : Bool) (i r : ℕ) {S : Finset (HeightOneSpectrum (𝓞 E))}
    (hauxS : D.auxiliaryPrimePlaces ⊆ S) (hξS : z = false → ξ.modulus ⊆ S) :
    (P.hostCMType (22 * D.e)).HasWeightTamePart
      (fun τ ↦ (r : ℤ) - D.gridWeight (!z) i r τ) (D.gridTamePart ξ (!z) i S)⁻¹
      (D.leftPairChar υ ξ z i r) := by
  have h₁ := (D.hasWeightTamePart_gridChar ξ hυ (!z) i r hauxS
    (fun h ↦ hξS (by cases z <;> simp_all))).inv
  have h₂ := (hυ.extendTamePart hauxS).pow r
  rw [CMType.extendTamePart_one, one_pow] at h₂
  convert h₁.mul h₂ using 1
  · funext τ
    simp [sub_eq_neg_add]
  · simp
  · exact D.leftPairChar_def υ ξ z i r

/-- **The character of a square of the triangle.** For `p + q = r` with `r` even, the product of
the character `gridChar υ ξ (!z) (n + i + 1) p` of the lift adding block `n + i + 2` and the
left-pair character `leftPairChar υ ξ z i q` of row `i` is the quotient character
`(υ ^ (-Δ) χ_M) ^ (n + 1)` twisted by `ξ ^ (n + 1)` for `z = false`, times `υ ^ (r / 2)`. -/
theorem gridChar_mul_leftPairChar {m : ℕ} (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (z : Bool) (i n : ℕ) {p q r : ℕ}
    (hpq : p + q = r) (hr : Even r) :
    D.gridChar υ ξ (!z) (n + i + 1) p * D.leftPairChar υ ξ z i q =
      (υ ^ (-(2 * ((((3 : ℕ) ^ D.e') ^ 8 : ℕ) : ℤ))) * D.chiM) ^ (n + 1) *
        (bif z then 1 else (ξ.toTameCharacter ^ (n + 1)).toContinuousMonoidHom) *
        υ ^ (r / 2) := by
  have hdiv := D.untwistedLiftChar_add_div_untwistedLiftChar υ (i + 1) (n + 1)
  rw [show i + 1 + (n + 1) = n + i + 1 + 1 by omega, div_eq_mul_inv] at hdiv
  have hexp : (p + z.toNat) / 2 + q = r / 2 + (q + z.toNat) / 2 := by
    obtain ⟨k, rfl⟩ := hr
    omega
  have hpow : υ ^ ((p + z.toNat) / 2) * (υ ^ ((q + z.toNat) / 2))⁻¹ * υ ^ q = υ ^ (r / 2) := by
    rw [mul_right_comm, mul_inv_eq_iff_eq_mul, ← pow_add, ← pow_add, hexp]
  cases z
  · have hξ : (ξ.toTameCharacter ^ (n + i + 1 + 1)).toContinuousMonoidHom *
        ((ξ.toTameCharacter ^ (i + 1)).toContinuousMonoidHom)⁻¹ =
        (ξ.toTameCharacter ^ (n + 1)).toContinuousMonoidHom := by
      rw [mul_inv_eq_iff_eq_mul, show n + i + 1 + 1 = (n + 1) + (i + 1) by omega, pow_add,
        NormOneTameCharacter.toContinuousMonoidHom_mul]
    simp only [gridChar_def, leftPairChar_def, Bool.not_false, Bool.not_true, Bool.cond_true,
      Bool.cond_false, Bool.toNat_false, mul_inv] at hpow ⊢
    rw [← mul_assoc, mul_mul_mul_comm (D.untwistedLiftChar υ _ * _) _ (_ * _),
      mul_mul_mul_comm (D.untwistedLiftChar υ _), mul_assoc, hdiv, hξ, hpow]
  · simp only [gridChar_def, leftPairChar_def, Bool.not_true, Bool.not_false, Bool.cond_false,
      Bool.cond_true, Bool.toNat_true, mul_one, mul_inv] at hpow ⊢
    rw [← mul_assoc, mul_mul_mul_comm (D.untwistedLiftChar υ _), mul_assoc, hdiv, hpow]

/-- The square character identity `gridChar_mul_leftPairChar`, written with `D.quotientPair W`. -/
theorem gridChar_mul_leftPairChar_eq_quotientPair {m : ℕ}
    (W : WeilData (P.hostCMType (22 * D.e))) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (z : Bool) (i : ℕ) {n p q r : ℕ} (hn : n + 1 ≤ 2 * 2 ^ D.e) (hpq : p + q = r)
    (hr : Even r) :
    D.gridChar W.υ.normOneRestriction ξ (!z) (n + i + 1) p *
        D.leftPairChar W.υ.normOneRestriction ξ z i q =
      (D.quotientPair W (Nat.succ_pos n) hn).character *
        (bif z then 1 else (ξ.toTameCharacter ^ (n + 1)).toContinuousMonoidHom) *
        W.υ.normOneRestriction ^ (r / 2) := by
  rw [quotientPair_character]
  exact D.gridChar_mul_leftPairChar W.υ.normOneRestriction ξ z i n hpq hr

/-! ### Datum lifts, left-pair descents and reversed-pair ascents -/

section Lifts

variable {ζ₄ ζ₇ : P.hostField (22 * D.e)} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (W : WeilData (P.hostCMType (22 * D.e))) [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  {D} (T : D.TriangleTypes)

/-- **The lift of the triangle with an arbitrary finite datum `Ψ`** from the node `(i, n)` to
`(i, n + 1)` of the triangle `z`, modulo the triangle ray modulus. When `Ψ` is the point datum
`ThetaLift.pointDatum`, this is `triangleLift` (`triangleLift_eq_triangleDatumLift`). -/
def triangleDatumLift {m : ℕ} (z : Bool) (i n : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ (!z) (n + i) r x = 1)
    {θ : W.spaceOfData (pairSigns (D.gridSign z i 0 (n + 1)) (D.gridSign z i 0 n)) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W i z 0 n).hom (D.gridSpace W i z 0 (n + 1))).rationalVectors θ)
    (Ψ : (D.GridIndex z 0 (n + 1) × D.GridIndex z 0 n →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.triangleRayModulus z ξ).finitePart) → ℂ) :
    TriangleForm W T z i n →ₗ[ℂ] TriangleForm W T z i (n + 1) :=
  (triangleKernel h₄ h₇ W z i n υ ξ hχ hθ).arrowLift (triangleMeasure W T z i n)
    (T.μ z i n) (T.μ z i (n + 1)) (T.e z i n) (T.e z i (n + 1))
    (W.modDatum (D.isConjFree_triangleRayModulus z ξ) Ψ
      (Fock.polyVector _ (D.gridHarmonic i false (!z) (n + i) z 0 n 0 (n + 1))))

/-- If the datum is an arrow, `triangleDatumLift` is `IsArrow.formLift`. -/
@[simp]
theorem triangleDatumLift_of_isArrow {m : ℕ} {z : Bool} {i n : ℕ} {υ : U →ₜ* Circle}
    {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m}
    {hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ (!z) (n + i) r x = 1}
    {θ : W.spaceOfData (pairSigns (D.gridSign z i 0 (n + 1)) (D.gridSign z i 0 n)) →L[ℂ] ℂ}
    {hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W i z 0 n).hom (D.gridSpace W i z 0 (n + 1))).rationalVectors θ}
    {Ψ : (D.GridIndex z 0 (n + 1) × D.GridIndex z 0 n →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.triangleRayModulus z ξ).finitePart) → ℂ}
    (h_arr : (triangleKernel h₄ h₇ W z i n υ ξ hχ hθ).IsArrow (triangleMeasure W T z i n)
      (T.μ z i n) (T.μ z i (n + 1)) (T.e z i n) (T.e z i (n + 1))
      (W.modDatum (D.isConjFree_triangleRayModulus z ξ) Ψ
        (Fock.polyVector _ (D.gridHarmonic i false (!z) (n + i) z 0 n 0 (n + 1))))) :
    triangleDatumLift h₄ h₇ W T z i n υ ξ hχ hθ Ψ = h_arr.formLift :=
  FramedHermitianSpace.ThetaKernel.arrowLift_of_isArrow h_arr

/-- If the datum is not an arrow, `triangleDatumLift` is `0`. -/
@[simp]
theorem triangleDatumLift_of_not_isArrow {m : ℕ} {z : Bool} {i n : ℕ} {υ : U →ₜ* Circle}
    {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m}
    {hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ (!z) (n + i) r x = 1}
    {θ : W.spaceOfData (pairSigns (D.gridSign z i 0 (n + 1)) (D.gridSign z i 0 n)) →L[ℂ] ℂ}
    {hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W i z 0 n).hom (D.gridSpace W i z 0 (n + 1))).rationalVectors θ}
    {Ψ : (D.GridIndex z 0 (n + 1) × D.GridIndex z 0 n →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.triangleRayModulus z ξ).finitePart) → ℂ}
    (h_arr : ¬(triangleKernel h₄ h₇ W z i n υ ξ hχ hθ).IsArrow (triangleMeasure W T z i n)
      (T.μ z i n) (T.μ z i (n + 1)) (T.e z i n) (T.e z i (n + 1))
      (W.modDatum (D.isConjFree_triangleRayModulus z ξ) Ψ
        (Fock.polyVector _ (D.gridHarmonic i false (!z) (n + i) z 0 n 0 (n + 1))))) :
    triangleDatumLift h₄ h₇ W T z i n υ ξ hχ hθ Ψ = 0 :=
  FramedHermitianSpace.ThetaKernel.arrowLift_of_not_isArrow h_arr

/-- `triangleLift` is `triangleDatumLift` at the point datum `ThetaLift.pointDatum`. -/
theorem triangleLift_eq_triangleDatumLift {m : ℕ} (z : Bool) (i n : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ (!z) (n + i) r x = 1)
    {θ : W.spaceOfData (pairSigns (D.gridSign z i 0 (n + 1)) (D.gridSign z i 0 n)) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W i z 0 n).hom (D.gridSpace W i z 0 (n + 1))).rationalVectors θ) :
    triangleLift h₄ h₇ W T z i n υ ξ hχ hθ =
      triangleDatumLift h₄ h₇ W T z i n υ ξ hχ hθ
        (ThetaLift.pointDatum _ (ThetaLift.GridIndex.castSucc z _ _ 0 n)) := by
  by_cases h_arr : (triangleKernel h₄ h₇ W z i n υ ξ hχ hθ).IsArrow (triangleMeasure W T z i n)
      (T.μ z i n) (T.μ z i (n + 1)) (T.e z i n) (T.e z i (n + 1)) (triangleDatum W z i n ξ)
  · rw [triangleLift_of_isArrow _ _ _ _ h_arr, triangleDatumLift_of_isArrow _ _ _ _ h_arr]
  · rw [triangleLift_of_not_isArrow _ _ _ _ h_arr, triangleDatumLift_of_not_isArrow _ _ _ _ h_arr]

/-- The theta kernel of the left pair from `(i + 1, n)` to `(i, n + 1)` of the triangle `z`, with
the left-pair characters `leftPairAutChar`. -/
abbrev leftPairKernel {m : ℕ} (z : Bool) (i n : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.leftPairChar υ ξ z i r x = 1)
    {θ : W.spaceOfData (pairSigns (D.gridSign z i 0 (n + 1)) (D.gridSign z (i + 1) 0 n)) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W (i + 1) z 0 n).hom (D.gridSpace W i z 0 (n + 1))).rationalVectors θ) :=
  W.pairThetaKernel (D.leftPairAutChar υ ξ z i (Fintype.card (D.GridIndex z 0 n)) (hχ _))
    (D.leftPairAutChar υ ξ z i (Fintype.card (D.GridIndex z 0 (n + 1))) (hχ _)) h₄ h₇ hθ

/-- **The descent along a left pair of the triangle**: the transposed lift from `(i, n + 1)` to
`(i + 1, n)` by `leftPairKernel`, with finite datum `Ψ` modulo the triangle ray modulus and
polynomial `Φ` at infinity. -/
def triangleTransposedLift {m : ℕ} (z : Bool) (i n : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.leftPairChar υ ξ z i r x = 1)
    {θ : W.spaceOfData (pairSigns (D.gridSign z i 0 (n + 1)) (D.gridSign z (i + 1) 0 n)) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W (i + 1) z 0 n).hom (D.gridSpace W i z 0 (n + 1))).rationalVectors θ)
    (Φ : MvPolynomial (InfinitePlace E × D.GridIndex z 0 (n + 1) × D.GridIndex z 0 n) ℂ)
    (Ψ : (D.GridIndex z 0 (n + 1) × D.GridIndex z 0 n →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.triangleRayModulus z ξ).finitePart) → ℂ) :
    TriangleForm W T z i (n + 1) →ₗ[ℂ] TriangleForm W T z (i + 1) n :=
  (leftPairKernel h₄ h₇ W z i n υ ξ hχ hθ).swap.arrowLift (triangleMeasure W T z i (n + 1))
    (T.μ z i (n + 1)) (T.μ z (i + 1) n) (T.e z i (n + 1)) (T.e z (i + 1) n)
    (W.modDatum (D.isConjFree_triangleRayModulus z ξ) Ψ (Fock.polyVector _ Φ))

/-- If the datum is an arrow for the swapped left-pair kernel, `triangleTransposedLift` is
`IsArrow.formLift`. -/
@[simp]
theorem triangleTransposedLift_of_isArrow {m : ℕ} {z : Bool} {i n : ℕ} {υ : U →ₜ* Circle}
    {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m}
    {hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.leftPairChar υ ξ z i r x = 1}
    {θ : W.spaceOfData (pairSigns (D.gridSign z i 0 (n + 1)) (D.gridSign z (i + 1) 0 n)) →L[ℂ] ℂ}
    {hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W (i + 1) z 0 n).hom (D.gridSpace W i z 0 (n + 1))).rationalVectors θ}
    {Φ : MvPolynomial (InfinitePlace E × D.GridIndex z 0 (n + 1) × D.GridIndex z 0 n) ℂ}
    {Ψ : (D.GridIndex z 0 (n + 1) × D.GridIndex z 0 n →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.triangleRayModulus z ξ).finitePart) → ℂ}
    (h_arr : (leftPairKernel h₄ h₇ W z i n υ ξ hχ hθ).swap.IsArrow
      (triangleMeasure W T z i (n + 1)) (T.μ z i (n + 1)) (T.μ z (i + 1) n)
      (T.e z i (n + 1)) (T.e z (i + 1) n)
      (W.modDatum (D.isConjFree_triangleRayModulus z ξ) Ψ (Fock.polyVector _ Φ))) :
    triangleTransposedLift h₄ h₇ W T z i n υ ξ hχ hθ Φ Ψ = h_arr.formLift :=
  FramedHermitianSpace.ThetaKernel.arrowLift_of_isArrow h_arr

/-- If the datum is not an arrow for the swapped left-pair kernel, `triangleTransposedLift` is `0`.
-/
@[simp]
theorem triangleTransposedLift_of_not_isArrow {m : ℕ} {z : Bool} {i n : ℕ} {υ : U →ₜ* Circle}
    {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m}
    {hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.leftPairChar υ ξ z i r x = 1}
    {θ : W.spaceOfData (pairSigns (D.gridSign z i 0 (n + 1)) (D.gridSign z (i + 1) 0 n)) →L[ℂ] ℂ}
    {hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W (i + 1) z 0 n).hom (D.gridSpace W i z 0 (n + 1))).rationalVectors θ}
    {Φ : MvPolynomial (InfinitePlace E × D.GridIndex z 0 (n + 1) × D.GridIndex z 0 n) ℂ}
    {Ψ : (D.GridIndex z 0 (n + 1) × D.GridIndex z 0 n →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.triangleRayModulus z ξ).finitePart) → ℂ}
    (h_arr : ¬(leftPairKernel h₄ h₇ W z i n υ ξ hχ hθ).swap.IsArrow
      (triangleMeasure W T z i (n + 1)) (T.μ z i (n + 1)) (T.μ z (i + 1) n)
      (T.e z i (n + 1)) (T.e z (i + 1) n)
      (W.modDatum (D.isConjFree_triangleRayModulus z ξ) Ψ (Fock.polyVector _ Φ))) :
    triangleTransposedLift h₄ h₇ W T z i n υ ξ hχ hθ Φ Ψ = 0 :=
  FramedHermitianSpace.ThetaKernel.arrowLift_of_not_isArrow h_arr

/-- The theta kernel of the reversed pair from `(i, n + 1)` to `(i + 1, n)` of the triangle `z`,
with the left-pair characters `leftPairAutChar`. -/
abbrev reversedPairKernel {m : ℕ} (z : Bool) (i n : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.leftPairChar υ ξ z i r x = 1)
    {θ : W.spaceOfData (pairSigns (D.gridSign z (i + 1) 0 n) (D.gridSign z i 0 (n + 1))) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W i z 0 (n + 1)).hom (D.gridSpace W (i + 1) z 0 n)).rationalVectors θ) :=
  W.pairThetaKernel (D.leftPairAutChar υ ξ z i (Fintype.card (D.GridIndex z 0 (n + 1))) (hχ _))
    (D.leftPairAutChar υ ξ z i (Fintype.card (D.GridIndex z 0 n)) (hχ _)) h₄ h₇ hθ

/-- **The ascent along a reversed pair of the triangle**: the transposed lift from forms at
`(i + 1, n)` to forms at `(i, n + 1)` by `reversedPairKernel`, with finite datum `Ψ` modulo the
triangle ray modulus and polynomial `Φ` at infinity. -/
def triangleReversedLift {m : ℕ} (z : Bool) (i n : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.leftPairChar υ ξ z i r x = 1)
    {θ : W.spaceOfData (pairSigns (D.gridSign z (i + 1) 0 n) (D.gridSign z i 0 (n + 1))) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W i z 0 (n + 1)).hom (D.gridSpace W (i + 1) z 0 n)).rationalVectors θ)
    (Φ : MvPolynomial (InfinitePlace E × D.GridIndex z 0 n × D.GridIndex z 0 (n + 1)) ℂ)
    (Ψ : (D.GridIndex z 0 n × D.GridIndex z 0 (n + 1) →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.triangleRayModulus z ξ).finitePart) → ℂ) :
    TriangleForm W T z (i + 1) n →ₗ[ℂ] TriangleForm W T z i (n + 1) :=
  (reversedPairKernel h₄ h₇ W z i n υ ξ hχ hθ).swap.arrowLift (triangleMeasure W T z (i + 1) n)
    (T.μ z (i + 1) n) (T.μ z i (n + 1)) (T.e z (i + 1) n) (T.e z i (n + 1))
    (W.modDatum (D.isConjFree_triangleRayModulus z ξ) Ψ (Fock.polyVector _ Φ))

/-- If the datum is an arrow for the swapped reversed-pair kernel, `triangleReversedLift` is
`IsArrow.formLift`. -/
@[simp]
theorem triangleReversedLift_of_isArrow {m : ℕ} {z : Bool} {i n : ℕ} {υ : U →ₜ* Circle}
    {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m}
    {hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.leftPairChar υ ξ z i r x = 1}
    {θ : W.spaceOfData (pairSigns (D.gridSign z (i + 1) 0 n) (D.gridSign z i 0 (n + 1))) →L[ℂ] ℂ}
    {hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W i z 0 (n + 1)).hom (D.gridSpace W (i + 1) z 0 n)).rationalVectors θ}
    {Φ : MvPolynomial (InfinitePlace E × D.GridIndex z 0 n × D.GridIndex z 0 (n + 1)) ℂ}
    {Ψ : (D.GridIndex z 0 n × D.GridIndex z 0 (n + 1) →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.triangleRayModulus z ξ).finitePart) → ℂ}
    (h_arr : (reversedPairKernel h₄ h₇ W z i n υ ξ hχ hθ).swap.IsArrow
      (triangleMeasure W T z (i + 1) n) (T.μ z (i + 1) n) (T.μ z i (n + 1))
      (T.e z (i + 1) n) (T.e z i (n + 1))
      (W.modDatum (D.isConjFree_triangleRayModulus z ξ) Ψ (Fock.polyVector _ Φ))) :
    triangleReversedLift h₄ h₇ W T z i n υ ξ hχ hθ Φ Ψ = h_arr.formLift :=
  FramedHermitianSpace.ThetaKernel.arrowLift_of_isArrow h_arr

/-- If the datum is not an arrow for the swapped reversed-pair kernel, `triangleReversedLift` is
`0`. -/
@[simp]
theorem triangleReversedLift_of_not_isArrow {m : ℕ} {z : Bool} {i n : ℕ} {υ : U →ₜ* Circle}
    {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m}
    {hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.leftPairChar υ ξ z i r x = 1}
    {θ : W.spaceOfData (pairSigns (D.gridSign z (i + 1) 0 n) (D.gridSign z i 0 (n + 1))) →L[ℂ] ℂ}
    {hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W i z 0 (n + 1)).hom (D.gridSpace W (i + 1) z 0 n)).rationalVectors θ}
    {Φ : MvPolynomial (InfinitePlace E × D.GridIndex z 0 n × D.GridIndex z 0 (n + 1)) ℂ}
    {Ψ : (D.GridIndex z 0 n × D.GridIndex z 0 (n + 1) →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.triangleRayModulus z ξ).finitePart) → ℂ}
    (h_arr : ¬(reversedPairKernel h₄ h₇ W z i n υ ξ hχ hθ).swap.IsArrow
      (triangleMeasure W T z (i + 1) n) (T.μ z (i + 1) n) (T.μ z i (n + 1))
      (T.e z (i + 1) n) (T.e z i (n + 1))
      (W.modDatum (D.isConjFree_triangleRayModulus z ξ) Ψ (Fock.polyVector _ Φ))) :
    triangleReversedLift h₄ h₇ W T z i n υ ξ hχ hθ Φ Ψ = 0 :=
  FramedHermitianSpace.ThetaKernel.arrowLift_of_not_isArrow h_arr

end Lifts

end TauCeti.OneSidedBound.AdmissibleData
