/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.ClosedPoint.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.WorkedExamples
public import TauCeti.FieldTheory.FunctionField.TameKernel.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Basic
-- Proof-only: `ℚ(√d)` has degree two, and its norm.
import Mathlib.RingTheory.QuadraticAlgebra
-- Proof-only: `2` is not a square in `ℚ`.
import TauCeti.Data.Rat.Lemmas
-- Proof-only: `x - a` and `y - b` vanish at the place of the point `(a, b)`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Reduction
-- Proof-only: the divisors of `x`, `y - 3` and `x - 1`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Line

/-!
# Worked example: a residue at a closed point of degree two on the curve 36.a4

On the elliptic curve 36.a4 (Cremona label 36a1), `y² = x³ + 1` over `ℚ`, the line `y = 3` meets
the curve in the rational point `(2, 3)` and in the closed point `Z = {x² + 2x + 4 = 0, y = 3}` of
degree two, whose residue field is `ℚ(x₀) = ℚ(√-3)` with `x₀ = -1 + √-3`. The divisors are
`div (y - 3) = (2, 3) + Z - 3(O)` and `div x = (0, 1) + (0, -1) - 2(O)`, and the tame values of the
symbol `{y - 3, x}` are

| place | `(2, 3)` | `Z` | `(0, 1)` | `(0, -1)` | `O` |
|---|---|---|---|---|---|
| tame value | `1/2` | `1/x₀ = -x₀/4 - 1/2` | `-2` | `-4` | `1` |

and `1` at every other place. The norm of `1/x₀` from `ℚ(√-3)` to `ℚ` is `1/4`, so the product of
the norms of the tame values is `(1/2)(1/4)(-2)(-4)(1) = 1`, as Weil reciprocity asserts. Without
the norm the statement is false: the product of the tame values themselves, read in a field that
contains all the residue fields, is `-1 - √-3`, which is not `1`.

The norm also loses information. The function `x - 1` vanishes only at the closed point
`{x = 1, y² = 2}`, of degree two, where the tame value of `{x - 1, -1}` is `-1`, of norm one. Every
normed tame value of `{x - 1, -1}` is therefore one, while its class does not lie in the kernel of
the tame symbol.

## Main definitions

* `TauCeti.WorkedExamples.curve36a4Place`: the place of a rational point.
* `TauCeti.WorkedExamples.curve36a4PlaceSqrtNegThree`: the closed point `x² + 2x + 4 = 0`, `y = 3`.
* `TauCeti.WorkedExamples.curve36a4PlaceSqrtTwo`: the closed point `x = 1`, `y² = 2`.
* `TauCeti.WorkedExamples.curve36a4ResidueFieldSqrtNegThree`: the residue field of the closed
  point `x² + 2x + 4 = 0`, `y = 3` is `ℚ(√-3)`.
* `TauCeti.WorkedExamples.curve36a4Places`: the zeros and poles of `y - 3` and `x`.

## Main results

* `TauCeti.WorkedExamples.principal_curve36a4YSubThree`,
  `TauCeti.WorkedExamples.principal_curve36a4X` and
  `TauCeti.WorkedExamples.principal_curve36a4XSubOne`: the divisors of `y - 3`, `x` and `x - 1`.
* `TauCeti.WorkedExamples.tameValue_curve36a4Place_two_three`,
  `TauCeti.WorkedExamples.tameValue_curve36a4PlaceSqrtNegThree`,
  `TauCeti.WorkedExamples.tameValue_curve36a4Place_zero_one`,
  `TauCeti.WorkedExamples.tameValue_curve36a4Place_zero_neg_one` and
  `TauCeti.WorkedExamples.tameValue_infinity_curve36a4`: the tame values of `{y - 3, x}`.
* `TauCeti.WorkedExamples.prod_norm_tameValue_curve36a4`: the product of their norms is one.
* `TauCeti.WorkedExamples.prod_tameValue_curve36a4` and
  `TauCeti.WorkedExamples.prod_tameValue_curve36a4_ne_one`: the product without norms is
  `-1 - √-3`, which is not one.
* `TauCeti.WorkedExamples.norm_tameValue_curve36a4XSubOne_neg_one` and
  `TauCeti.WorkedExamples.toK2_curve36a4XSubOne_neg_one_notMem_tameKernel`: every tame value of
  `{x - 1, -1}` has norm one, but its class is not in the tame kernel.

## References

* J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., the tables, curve 36A1.
* The L-functions and modular forms database, elliptic curve 36.a4.
-/

public section

open WeierstrassCurve Affine CoordinateRing TauCeti.AlgebraicGeometry
open scoped IntermediateField QuadraticAlgebra

namespace TauCeti.WorkedExamples

/-- The curve 36.a4 over `ℚ`, as an affine curve. -/
local notation "E" => WeierstrassCurve.toAffine (WeierstrassCurve.baseChange curve36a4 ℚ)

/-! ### Two quadratic fields -/

/-- `-3` is not a square in `ℚ`, so `ℚ(√-3)` is a field. -/
instance fact_not_isSquare_neg_three : Fact (¬ IsSquare (-3 : ℚ)) :=
  ⟨fun h ↦ absurd h.nonneg (by norm_num)⟩

/-- `2` is not a square in `ℚ`, so `ℚ(√2)` is a field. -/
instance fact_not_isSquare_two : Fact (¬ IsSquare (2 : ℚ)) :=
  ⟨Rat.not_isSquare_two⟩

/-! ### The functions -/

/-- The rational solutions of `y² = x³ + 1` are nonsingular points of 36.a4. -/
theorem nonsingular_curve36a4 {a b : ℚ} (h : b ^ 2 = a ^ 3 + 1) : (E).Nonsingular a b :=
  equation_iff_nonsingular.1 ((equation_curve36a4_iff a b).2 h)

/-- The coordinate function `x` of 36.a4, as a unit of the function field. -/
noncomputable def curve36a4X : (E).FunctionFieldˣ :=
  .mk0 (genericX _) (by simpa using genericX_ne_algebraMap E 0)

/-- The function `y - 3` on 36.a4, as a unit of the function field. -/
noncomputable def curve36a4YSubThree : (E).FunctionFieldˣ :=
  .mk0 (genericY _ - 3) (by
    simpa using (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (E).CoordinateRing
      (E).FunctionField)).2 (YClass_ne_zero (W' := E) (.C 3)))

/-- The function `x - 1` on 36.a4, as a unit of the function field. -/
noncomputable def curve36a4XSubOne : (E).FunctionFieldˣ :=
  .mk0 (genericX _ - 1) (by simpa [sub_eq_zero] using genericX_ne_algebraMap E 1)

@[simp]
theorem coe_curve36a4X : (curve36a4X : (E).FunctionField) = genericX _ := (rfl)

@[simp]
theorem coe_curve36a4YSubThree : (curve36a4YSubThree : (E).FunctionField) = genericY _ - 3 :=
  (rfl)

@[simp]
theorem coe_curve36a4XSubOne : (curve36a4XSubOne : (E).FunctionField) = genericX _ - 1 := (rfl)

/-- The equation `y² = x³ + 1` of 36.a4, in the function field. -/
theorem genericY_sq_curve36a4 : genericY E ^ 2 = genericX E ^ 3 + 1 := by
  have h := (equation_baseChange_iff _ _ _).1 (equation_genericX_genericY E)
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ : (E).a₁ = 0 ∧ (E).a₂ = 0 ∧ (E).a₃ = 0 ∧ (E).a₄ = 0 ∧ (E).a₆ = 1 := by
    simp [WeierstrassCurve.baseChange]
  simp only [h₁, h₂, h₃, h₄, h₆, map_zero, map_one] at h
  linear_combination h

/-! ### The places -/

/-- The place of the rational point `(a, b)` of 36.a4. -/
noncomputable def curve36a4Place (a b : ℚ) (h : b ^ 2 = a ^ 3 + 1) : Place ℚ (E).FunctionField :=
  (pointEquivDegreeOnePlace _ (.some a b (nonsingular_curve36a4 h))).val

/-- The place of `(a, b)` is the one given by the point--place dictionary. -/
theorem curve36a4Place_def {a b : ℚ} (h : b ^ 2 = a ^ 3 + 1) :
    curve36a4Place a b h =
      (pointEquivDegreeOnePlace _ (.some a b (nonsingular_curve36a4 h))).val :=
  (rfl)

private theorem sqrt_neg_three_sq : (ω : QuadraticAlgebra ℚ (-3) 0) ^ 2 = -3 := by
  rw [QuadraticAlgebra.omega_pow_two_eq_add]
  simp [neg_smul, ofNat_smul_eq_nsmul]

private theorem sqrt_two_sq : (ω : QuadraticAlgebra ℚ 2 0) ^ 2 = 2 := by
  rw [QuadraticAlgebra.omega_pow_two_eq_add]
  simp [ofNat_smul_eq_nsmul]

/-- Solutions of `y² = x³ + 1` in a `ℚ`-algebra are points of the base change of 36.a4. -/
private theorem equation_baseChange_curve36a4 {L : Type*} [CommRing L] [Algebra ℚ L] {a b : L}
    (h : b ^ 2 = a ^ 3 + 1) : (E⁄L).toAffine.Equation a b := by
  rw [equation_baseChange_iff]
  simp [WeierstrassCurve.baseChange, h]

/-- `(-1 + √-3, 3)` is a point of 36.a4 over `ℚ(√-3)`. -/
theorem equation_curve36a4_sqrt_neg_three :
    (E⁄(QuadraticAlgebra ℚ (-3) 0)).toAffine.Equation (-1 + ω) 3 :=
  equation_baseChange_curve36a4 (by linear_combination (3 - ω) * sqrt_neg_three_sq)

/-- `(1, √2)` is a point of 36.a4 over `ℚ(√2)`. -/
theorem equation_curve36a4_sqrt_two :
    (E⁄(QuadraticAlgebra ℚ 2 0)).toAffine.Equation 1 ω :=
  equation_baseChange_curve36a4 (by linear_combination sqrt_two_sq)

/-- The closed point `Z` of 36.a4 given by `x² + 2x + 4 = 0` and `y = 3`, as the closed point of
`(-1 + √-3, 3)`. The equations are `eq_curve36a4PlaceSqrtNegThree_iff`. -/
noncomputable def curve36a4PlaceSqrtNegThree : Place ℚ (E).FunctionField :=
  Place.ofPrime ℚ _ (closedPointPlace equation_curve36a4_sqrt_neg_three
    (Algebra.IsAlgebraic.isAlgebraic _))

/-- `Z` is the closed point of `(-1 + √-3, 3)`. -/
theorem curve36a4PlaceSqrtNegThree_def :
    curve36a4PlaceSqrtNegThree = Place.ofPrime ℚ _
      (closedPointPlace equation_curve36a4_sqrt_neg_three (Algebra.IsAlgebraic.isAlgebraic _)) :=
  (rfl)

/-- The closed point of 36.a4 given by `x = 1` and `y² = 2`, as the closed point of `(1, √2)`. It is
the only zero of `x - 1`, by `eq_curve36a4PlaceSqrtTwo_iff`. -/
noncomputable def curve36a4PlaceSqrtTwo : Place ℚ (E).FunctionField :=
  Place.ofPrime ℚ _ (closedPointPlace equation_curve36a4_sqrt_two
    (Algebra.IsAlgebraic.isAlgebraic _))

/-- The closed point `x = 1`, `y² = 2` is the closed point of `(1, √2)`. -/
theorem curve36a4PlaceSqrtTwo_def :
    curve36a4PlaceSqrtTwo = Place.ofPrime ℚ _
      (closedPointPlace equation_curve36a4_sqrt_two (Algebra.IsAlgebraic.isAlgebraic _)) :=
  (rfl)

private theorem adjoin_sqrt_neg_three :
    ℚ⟮(-1 + ω : QuadraticAlgebra ℚ (-3) 0), 3⟯ = ⊤ := by
  refine IntermediateField.adjoin_eq_top_of_algebra _ _ (top_unique ?_)
  rw [← QuadraticAlgebra.adjoin_omega_eq_top, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
  have h := add_mem (Algebra.subset_adjoin (R := ℚ) (Set.mem_insert
    (-1 + ω : QuadraticAlgebra ℚ (-3) 0) {3})) (one_mem _)
  rwa [neg_add_cancel_comm] at h

private theorem adjoin_sqrt_two :
    ℚ⟮(1 : QuadraticAlgebra ℚ 2 0), ω⟯ = ⊤ := by
  refine IntermediateField.adjoin_eq_top_of_algebra _ _ (top_unique ?_)
  rw [← QuadraticAlgebra.adjoin_omega_eq_top]
  exact Algebra.adjoin_mono (by simp)

/-- **The residue field of `Z` is `ℚ(√-3)`**, by evaluation at `(-1 + √-3, 3)`. -/
noncomputable def curve36a4ResidueFieldSqrtNegThree :
    curve36a4PlaceSqrtNegThree.ResidueField ≃ₐ[ℚ] QuadraticAlgebra ℚ (-3) 0 :=
  -- `closedPointResidueHom` applies because `curve36a4PlaceSqrtNegThree` is by definition the place
  -- of the closed point of `(-1 + √-3, 3)` (`curve36a4PlaceSqrtNegThree_def`).
  .ofBijective (closedPointResidueHom _ _) ((bijective_closedPointResidueHom_iff _ _).2
    adjoin_sqrt_neg_three)

/-- The residue at `Z` of a function given by an element of the coordinate ring is its value at
`(-1 + √-3, 3)`; in particular the residue of `x` is `x₀ = -1 + √-3`. -/
theorem curve36a4ResidueFieldSqrtNegThree_residueUnit {f : (E).FunctionFieldˣ}
    {r : (E).CoordinateRing} (hf : curve36a4PlaceSqrtNegThree.ord (f : (E).FunctionField) = 0)
    (hr : (f : (E).FunctionField) = algebraMap (E).CoordinateRing _ r) :
    curve36a4ResidueFieldSqrtNegThree (curve36a4PlaceSqrtNegThree.residueUnit f hf) =
      evalAlgHom equation_curve36a4_sqrt_neg_three r :=
  -- By definition the equivalence is `closedPointResidueHom`, on the residue field of the place
  -- that `curve36a4PlaceSqrtNegThree` names. The two residue fields agree only by unfolding that
  -- name, so `AlgEquiv.ofBijective_apply` cannot rewrite here and the unfolding is deliberate.
  closedPointResidueHom_residueUnit _ _ hf hr

/-- `Z` has degree two. -/
@[simp]
theorem degree_curve36a4PlaceSqrtNegThree : curve36a4PlaceSqrtNegThree.degree = 2 := by
  rw [Place.degree_eq_finrank, curve36a4ResidueFieldSqrtNegThree.toLinearEquiv.finrank_eq,
    QuadraticAlgebra.finrank_eq_two]

/-- The closed point `x = 1`, `y² = 2` has degree two. -/
@[simp]
theorem degree_curve36a4PlaceSqrtTwo : curve36a4PlaceSqrtTwo.degree = 2 := by
  rw [curve36a4PlaceSqrtTwo, degree_closedPointPlace, adjoin_sqrt_two,
    IntermediateField.finrank_top', QuadraticAlgebra.finrank_eq_two]

/-! ### Divisors -/

/-- The place of a rational point has degree one. -/
@[simp]
theorem degree_curve36a4Place {a b : ℚ} (h : b ^ 2 = a ^ 3 + 1) :
    (curve36a4Place a b h).degree = 1 := by
  rw [curve36a4Place]
  exact (pointEquivDegreeOnePlace _ _).property

/-- Distinct rational points have distinct places. -/
theorem curve36a4Place_inj {a b c d : ℚ} (h : b ^ 2 = a ^ 3 + 1) (h' : d ^ 2 = c ^ 3 + 1) :
    curve36a4Place a b h = curve36a4Place c d h' ↔ a = c ∧ b = d := by
  rw [curve36a4Place, curve36a4Place, Subtype.val_inj, EmbeddingLike.apply_eq_iff_eq,
    Point.some.injEq]

private theorem infinity_ne_curve36a4Place {a b : ℚ} (h : b ^ 2 = a ^ 3 + 1) :
    Place.infinity E ≠ curve36a4Place a b h := by
  rw [curve36a4Place, coe_pointEquivDegreeOnePlace_some]
  exact Place.infinity_ne_ofPrime _

private theorem ne_of_degree {P Q : Place ℚ (E).FunctionField} (hP : P.degree = 1)
    (hQ : Q.degree = 2) : P ≠ Q := by
  rintro rfl
  omega

private theorem ord_infinity_YSubThree :
    (Place.infinity E).ord (curve36a4YSubThree : (E).FunctionField) = -3 := by
  simpa using Place.ord_infinity_genericY_sub_algebraMap E 3

/-- **The divisor of `x`** on 36.a4 is `(0, 1) + (0, -1) - 2(O)`. -/
theorem principal_curve36a4X : Divisor.principal (isFunctionField _) curve36a4X =
    WeilDivisor.ofPoint (curve36a4Place 0 1 (by norm_num)) +
      WeilDivisor.ofPoint (curve36a4Place 0 (-1) (by norm_num)) -
      (2 : ℤ) • WeilDivisor.ofPoint (Place.infinity E) := by
  rw [principal_eq_of_eq_genericX_sub_algebraMap _ (nonsingular_curve36a4 (a := 0) (b := 1)
    (by norm_num)) (by simp), Point.neg_some]
  simp [curve36a4Place, WeierstrassCurve.baseChange, negY]

/-- **The divisor of `y - 3`** on 36.a4 is `(2, 3) + Z - 3(O)`. -/
theorem principal_curve36a4YSubThree :
    Divisor.principal (isFunctionField _) curve36a4YSubThree =
      WeilDivisor.ofPoint (curve36a4Place 2 3 (by norm_num)) +
        WeilDivisor.ofPoint curve36a4PlaceSqrtNegThree -
        (3 : ℤ) • WeilDivisor.ofPoint (Place.infinity E) := by
  classical
  have hr : (curve36a4YSubThree : (E).FunctionField) =
      algebraMap (E).CoordinateRing _ (YClass E (.C 3)) := by
    rw [algebraMap_YClass, coe_curve36a4YSubThree, map_ofNat]
  have hne := ne_of_degree (degree_curve36a4Place (a := 2) (b := 3) (by norm_num))
    degree_curve36a4PlaceSqrtNegThree
  rw [principal_eq_sum_ofPoint_sub hr (n := 3) (by simpa using ord_infinity_YSubThree)
    {curve36a4Place 2 3 (by norm_num), curve36a4PlaceSqrtNegThree} ?_
    (by simp [Finset.sum_pair hne, degree_curve36a4PlaceSqrtNegThree]), Finset.sum_pair hne,
    Nat.cast_ofNat]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  constructor
  · rw [← Place.valuation_lt_one_iff_ord_pos _ (Units.ne_zero _), curve36a4Place,
      coe_pointEquivDegreeOnePlace_some]
    simpa using valuation_pointPlace_genericY_sub_lt_one E
      (nonsingular_curve36a4 (a := 2) (b := 3) (by norm_num)).1
  · rw [hr, curve36a4PlaceSqrtNegThree,
      ord_closedPointPlace_algebraMap_pos_iff _ _ (YClass_ne_zero _)]
    simp [YClass, -AdjoinRoot.mk_C]

/-- **The divisor of `x - 1`** on 36.a4 is `V - 2(O)`, for `V` the closed point `x = 1`,
`y² = 2`. -/
theorem principal_curve36a4XSubOne :
    Divisor.principal (isFunctionField _) curve36a4XSubOne =
      WeilDivisor.ofPoint curve36a4PlaceSqrtTwo -
        (2 : ℤ) • WeilDivisor.ofPoint (Place.infinity E) := by
  classical
  have hr : (curve36a4XSubOne : (E).FunctionField) =
      algebraMap (E).CoordinateRing _ (XClass E 1) := by
    rw [algebraMap_XClass, coe_curve36a4XSubOne, map_one]
  rw [principal_eq_sum_ofPoint_sub hr (n := 2)
    (by simpa using Place.ord_infinity_genericX_sub_algebraMap E 1)
    {curve36a4PlaceSqrtTwo} ?_ (by simp [degree_curve36a4PlaceSqrtTwo]), Finset.sum_singleton,
    Nat.cast_ofNat]
  simp only [Finset.mem_singleton, forall_eq]
  rw [hr, curve36a4PlaceSqrtTwo,
    ord_closedPointPlace_algebraMap_pos_iff _ _ (XClass_ne_zero _)]
  simp [XClass]

/-! ### Orders of `x`, `y - 3` and `x - 1` -/

private theorem ord_X (Q : Place ℚ (E).FunctionField) : Q.ord (curve36a4X : (E).FunctionField) =
    (WeilDivisor.ofPoint (curve36a4Place 0 1 (by norm_num))).coeff Q +
      (WeilDivisor.ofPoint (curve36a4Place 0 (-1) (by norm_num))).coeff Q -
      2 * (WeilDivisor.ofPoint (Place.infinity E)).coeff Q := by
  rw [← Divisor.coeff_principal (isFunctionField _), principal_curve36a4X, WeilDivisor.coeff_sub,
    WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul]

private theorem ord_YSubThree (Q : Place ℚ (E).FunctionField) :
    Q.ord (curve36a4YSubThree : (E).FunctionField) =
      (WeilDivisor.ofPoint (curve36a4Place 2 3 (by norm_num))).coeff Q +
        (WeilDivisor.ofPoint curve36a4PlaceSqrtNegThree).coeff Q -
        3 * (WeilDivisor.ofPoint (Place.infinity E)).coeff Q := by
  rw [← Divisor.coeff_principal (isFunctionField _), principal_curve36a4YSubThree,
    WeilDivisor.coeff_sub, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul]

private theorem ord_XSubOne (Q : Place ℚ (E).FunctionField) :
    Q.ord (curve36a4XSubOne : (E).FunctionField) =
      (WeilDivisor.ofPoint curve36a4PlaceSqrtTwo).coeff Q -
        2 * (WeilDivisor.ofPoint (Place.infinity E)).coeff Q := by
  rw [← Divisor.coeff_principal (isFunctionField _), principal_curve36a4XSubOne,
    WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul]

private theorem curve36a4Place_ne_sqrtNegThree {a b : ℚ} (h : b ^ 2 = a ^ 3 + 1) :
    curve36a4Place a b h ≠ curve36a4PlaceSqrtNegThree :=
  ne_of_degree (degree_curve36a4Place h) degree_curve36a4PlaceSqrtNegThree

private theorem infinity_ne_sqrtNegThree : Place.infinity E ≠ curve36a4PlaceSqrtNegThree :=
  ne_of_degree Place.degree_infinity degree_curve36a4PlaceSqrtNegThree

private theorem infinity_ne_sqrtTwo : Place.infinity E ≠ curve36a4PlaceSqrtTwo :=
  ne_of_degree Place.degree_infinity degree_curve36a4PlaceSqrtTwo

private theorem coeff_ofPoint_curve36a4Place {a b c d : ℚ} (h : b ^ 2 = a ^ 3 + 1)
    (h' : d ^ 2 = c ^ 3 + 1) :
    (WeilDivisor.ofPoint (curve36a4Place a b h)).coeff (curve36a4Place c d h') =
      if c = a ∧ d = b then 1 else 0 := by
  classical
  rw [curve36a4Place, curve36a4Place, coeff_ofPoint_pointEquivDegreeOnePlace]
  simp only [Point.some.injEq]

/-- The order of `x` at the place of a rational point. -/
private theorem ord_X_place {a b : ℚ} (h : b ^ 2 = a ^ 3 + 1) :
    (curve36a4Place a b h).ord (curve36a4X : (E).FunctionField) = if a = 0 then 1 else 0 := by
  rw [ord_X, coeff_ofPoint_curve36a4Place, coeff_ofPoint_curve36a4Place,
    WeilDivisor.coeff_ofPoint_of_ne (infinity_ne_curve36a4Place h).symm]
  by_cases ha : a = 0
  · subst ha
    obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (by simpa using h : b ^ 2 = 1 ^ 2) <;>
      norm_num
  · simp [ha]

/-- The order of `y - 3` at the place of a rational point. -/
private theorem ord_YSubThree_place {a b : ℚ} (h : b ^ 2 = a ^ 3 + 1) :
    (curve36a4Place a b h).ord (curve36a4YSubThree : (E).FunctionField) =
      if a = 2 ∧ b = 3 then 1 else 0 := by
  rw [ord_YSubThree, coeff_ofPoint_curve36a4Place,
    WeilDivisor.coeff_ofPoint_of_ne (curve36a4Place_ne_sqrtNegThree h),
    WeilDivisor.coeff_ofPoint_of_ne (infinity_ne_curve36a4Place h).symm]
  ring

/-- The function `y - 3` has a simple zero at `Z`. -/
private theorem ord_YSubThree_sqrtNegThree :
    curve36a4PlaceSqrtNegThree.ord (curve36a4YSubThree : (E).FunctionField) = 1 := by
  rw [ord_YSubThree, WeilDivisor.coeff_ofPoint_of_ne (curve36a4Place_ne_sqrtNegThree _).symm,
    WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne infinity_ne_sqrtNegThree.symm]
  norm_num

/-- **The equations of `Z`**: it is the only place at which `x² + 2x + 4` and `y - 3` both
vanish. -/
theorem eq_curve36a4PlaceSqrtNegThree_iff {Q : Place ℚ (E).FunctionField} :
    Q = curve36a4PlaceSqrtNegThree ↔
      Q.valuation (genericX E ^ 2 + 2 * genericX E + 4) < 1 ∧
        Q.valuation (genericY E - 3) < 1 := by
  have hr : genericX E ^ 2 + 2 * genericX E + 4 = algebraMap (E).CoordinateRing _
      (AdjoinRoot.of _ .X ^ 2 + 2 * AdjoinRoot.of _ .X + 4) := by
    rw [genericX_def, CoordinateRing.mk, AdjoinRoot.mk_C]
    simp only [map_add, map_mul, map_pow, map_ofNat]
  constructor
  · rintro rfl
    have hY : 0 < curve36a4PlaceSqrtNegThree.ord (curve36a4YSubThree : (E).FunctionField) := by
      rw [ord_YSubThree_sqrtNegThree]
      exact one_pos
    rw [← Place.valuation_lt_one_iff_ord_pos _ (Units.ne_zero _), coe_curve36a4YSubThree] at hY
    refine ⟨?_, hY⟩
    rw [hr, curve36a4PlaceSqrtNegThree, valuation_closedPointPlace_algebraMap_lt_one_iff]
    simp only [map_add, map_mul, map_pow, map_ofNat, evalAlgHom_of_X]
    linear_combination sqrt_neg_three_sq
  · rintro ⟨hX, hY⟩
    rw [← coe_curve36a4YSubThree, Place.valuation_lt_one_iff_ord_pos _ (Units.ne_zero _),
      ord_YSubThree] at hY
    by_contra hZ
    rw [WeilDivisor.coeff_ofPoint_of_ne hZ] at hY
    rcases eq_or_ne Q (curve36a4Place 2 3 (by norm_num)) with rfl | hQ
    · -- at `(2, 3)` the function `x² + 2x + 4` takes the value `12`
      rw [hr, curve36a4Place, coe_pointEquivDegreeOnePlace_some,
        ← closedPointPlace_algebraMap (L := ℚ) _ (equation_baseChange_curve36a4 (by norm_num)),
        valuation_closedPointPlace_algebraMap_lt_one_iff] at hX
      simp only [map_add, map_mul, map_pow, map_ofNat, evalAlgHom_of_X] at hX
      norm_num at hX
    · rw [WeilDivisor.coeff_ofPoint_of_ne hQ] at hY
      have := WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg (Place.infinity E)) Q
      omega

/-- The closed point `x = 1`, `y² = 2` is the only place at which `x - 1` vanishes. -/
theorem eq_curve36a4PlaceSqrtTwo_iff {Q : Place ℚ (E).FunctionField} :
    Q = curve36a4PlaceSqrtTwo ↔ Q.valuation (genericX E - 1) < 1 := by
  rw [← coe_curve36a4XSubOne, Place.valuation_lt_one_iff_ord_pos _ (Units.ne_zero _), ord_XSubOne]
  constructor
  · rintro rfl
    simp [WeilDivisor.coeff_ofPoint_of_ne infinity_ne_sqrtTwo.symm]
  · intro h
    by_contra hQ
    rw [WeilDivisor.coeff_ofPoint_of_ne hQ] at h
    have := WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg (Place.infinity E)) Q
    omega

/-! ### Tame values -/

/-- **The tame value of `{y - 3, x}` at `(2, 3)` is `1/2`.** -/
@[simp]
theorem tameValue_curve36a4Place_two_three :
    ((curve36a4Place 2 3 (by norm_num)).tameValue curve36a4YSubThree curve36a4X :
      (curve36a4Place 2 3 (by norm_num)).ResidueField) = algebraMap ℚ _ (1 / 2) := by
  have h : (3 : ℚ) ^ 2 = 2 ^ 3 + 1 := by norm_num
  have hX : (curve36a4Place 2 3 h).valuation ((curve36a4X : (E).FunctionField) -
      algebraMap ℚ _ ((Units.mk0 2 two_ne_zero : ℚˣ) : ℚ)) < 1 := by
    rw [curve36a4Place, coe_pointEquivDegreeOnePlace_some, coe_curve36a4X, Units.val_mk0]
    exact valuation_pointPlace_genericX_sub_lt_one E (nonsingular_curve36a4 h).1
  rw [Place.tameValue_of_valuation_sub_algebraMap_lt_one_right _ _ _ hX, ord_YSubThree_place]
  simp

/-- At a point `(0, b)`, where `x` has a simple zero, the tame value of `{y - 3, x}` is `b - 3`. -/
private theorem tameValue_curve36a4Place_zero {b : ℚ} (h : b ^ 2 = 0 ^ 3 + 1) :
    ((curve36a4Place 0 b h).tameValue curve36a4YSubThree curve36a4X :
      (curve36a4Place 0 b h).ResidueField) = algebraMap ℚ _ (b - 3) := by
  have hb : b - 3 ≠ 0 := by
    intro hb
    rw [sub_eq_zero.1 hb] at h
    norm_num at h
  have hY : (curve36a4Place 0 b h).valuation ((curve36a4YSubThree : (E).FunctionField) -
      algebraMap ℚ _ ((Units.mk0 (b - 3) hb : ℚˣ) : ℚ)) < 1 := by
    rw [curve36a4Place, coe_pointEquivDegreeOnePlace_some, coe_curve36a4YSubThree, Units.val_mk0,
      map_sub (algebraMap ℚ _), map_ofNat, sub_sub_sub_cancel_right]
    exact valuation_pointPlace_genericY_sub_lt_one E (nonsingular_curve36a4 h).1
  rw [Place.tameValue_of_valuation_sub_algebraMap_lt_one_left _ _ hY, ord_X_place]
  simp

/-- **The tame value of `{y - 3, x}` at `(0, 1)` is `-2`.** -/
@[simp]
theorem tameValue_curve36a4Place_zero_one :
    ((curve36a4Place 0 1 (by norm_num)).tameValue curve36a4YSubThree curve36a4X :
      (curve36a4Place 0 1 (by norm_num)).ResidueField) = algebraMap ℚ _ (-2) := by
  rw [tameValue_curve36a4Place_zero]
  norm_num

/-- **The tame value of `{y - 3, x}` at `(0, -1)` is `-4`.** -/
@[simp]
theorem tameValue_curve36a4Place_zero_neg_one :
    ((curve36a4Place 0 (-1) (by norm_num)).tameValue curve36a4YSubThree curve36a4X :
      (curve36a4Place 0 (-1) (by norm_num)).ResidueField) = algebraMap ℚ _ (-4) := by
  rw [tameValue_curve36a4Place_zero]
  norm_num

/-- `1/x₀ = -x₀/4 - 1/2` for `x₀ = -1 + √-3`. -/
theorem inv_neg_one_add_sqrt_neg_three :
    (-1 + ω : QuadraticAlgebra ℚ (-3) 0)⁻¹ = -(-1 + ω) / 4 - 1 / 2 := by
  refine inv_eq_of_mul_eq_one_right ?_
  have := algebraRat.charZero (QuadraticAlgebra ℚ (-3) 0)
  linear_combination (-1 / 4) * sqrt_neg_three_sq

/-- **The tame value of `{y - 3, x}` at `Z` is `1/x₀`**, for `x₀ = -1 + √-3` in the residue field
`ℚ(√-3)`; this is `-x₀/4 - 1/2` by `inv_neg_one_add_sqrt_neg_three`. -/
@[simp]
theorem tameValue_curve36a4PlaceSqrtNegThree :
    curve36a4ResidueFieldSqrtNegThree
      (curve36a4PlaceSqrtNegThree.tameValue curve36a4YSubThree curve36a4X) =
        (-1 + ω)⁻¹ := by
  have hX : curve36a4PlaceSqrtNegThree.ord (curve36a4X : (E).FunctionField) = 0 := by
    rw [ord_X, WeilDivisor.coeff_ofPoint_of_ne (curve36a4Place_ne_sqrtNegThree _).symm,
      WeilDivisor.coeff_ofPoint_of_ne (curve36a4Place_ne_sqrtNegThree _).symm,
      WeilDivisor.coeff_ofPoint_of_ne infinity_ne_sqrtNegThree.symm]
    norm_num
  rw [Place.tameValue_of_ord_eq_one_of_ord_eq_zero _ ord_YSubThree_sqrtNegThree hX,
    Units.val_inv_eq_inv_val, map_inv₀]
  congr 1
  refine (curve36a4ResidueFieldSqrtNegThree_residueUnit hX (r := AdjoinRoot.of _ .X) ?_).trans
    (evalAlgHom_of_X _)
  rw [coe_curve36a4X, genericX_def, CoordinateRing.mk, AdjoinRoot.mk_C]

/-- **The tame value of `{y - 3, x}` at `O` is `1`.** -/
@[simp]
theorem tameValue_infinity_curve36a4 :
    (Place.infinity E).tameValue curve36a4YSubThree curve36a4X = 1 := by
  have hY := ord_infinity_YSubThree
  have hX : (Place.infinity E).ord (curve36a4X : (E).FunctionField) = -2 := by
    simpa using Place.ord_infinity_genericX_sub_algebraMap E 0
  have hne := curve36a4YSubThree.ne_zero
  have hinv : (Place.infinity E).valuation (curve36a4YSubThree : (E).FunctionField)⁻¹ < 1 := by
    rw [Place.valuation_lt_one_iff_ord_pos _ (inv_ne_zero hne), Place.ord_inv, hY]
    norm_num
  rw [Place.tameValue_eq_residueUnit]
  simp only [hX, hY]
  rw [← map_one (Units.map (algebraMap ℚ (Place.infinity E).ResidueField : ℚ →* _)),
    (Place.residueUnit_eq_map_algebraMap_iff _ _ 1).2]
  · rw [map_one, mul_one]
    exact Even.neg_one_zpow (by decide)
  -- with `t = y - 3`, the function `x³ / t²` is `1 + (6 + 8 t⁻¹) t⁻¹`
  have key : ((curve36a4YSubThree ^ (-2 : ℤ) / curve36a4X ^ (-3 : ℤ) : (E).FunctionFieldˣ) :
      (E).FunctionField) - algebraMap ℚ _ ((1 : ℚˣ) : ℚ) =
      (algebraMap ℚ _ 6 + algebraMap ℚ _ 8 * (curve36a4YSubThree : (E).FunctionField)⁻¹) *
        (curve36a4YSubThree : (E).FunctionField)⁻¹ := by
    simp only [Units.val_one, map_one, map_ofNat, zpow_neg, div_inv_eq_mul]
    rw [zpow_ofNat, zpow_ofNat, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val]
    field_simp
    rw [coe_curve36a4X, coe_curve36a4YSubThree]
    linear_combination -genericY_sq_curve36a4
  have hc (c : ℚ) := Valuation.IsTrivialOn.valuation_algebraMap_le_one
    (Place.infinity E).valuation c
  rw [key, map_mul]
  refine (mul_le_of_le_one_left zero_le (Valuation.map_add_le _ (hc 6) ?_)).trans_lt hinv
  rw [map_mul]
  exact mul_le_of_le_one_left zero_le (hc 8) |>.trans hinv.le

open Classical in
/-- The zeros and poles of `y - 3` and `x` on 36.a4: the points `(2, 3)`, `(0, 1)`, `(0, -1)` and
`O` and the closed point `Z` of degree two. -/
noncomputable def curve36a4Places : Finset (Place ℚ (E).FunctionField) :=
  {curve36a4Place 2 3 (by norm_num), curve36a4PlaceSqrtNegThree, curve36a4Place 0 1 (by norm_num),
    curve36a4Place 0 (-1) (by norm_num), Place.infinity E}

@[simp]
theorem mem_curve36a4Places_iff {Q : Place ℚ (E).FunctionField} :
    Q ∈ curve36a4Places ↔ Q = curve36a4Place 2 3 (by norm_num) ∨ Q = curve36a4PlaceSqrtNegThree ∨
      Q = curve36a4Place 0 1 (by norm_num) ∨ Q = curve36a4Place 0 (-1) (by norm_num) ∨
      Q = Place.infinity E := by
  simp [curve36a4Places]

/-- **The tame value of `{y - 3, x}` is `1` at every place outside `curve36a4Places`.** -/
theorem tameValue_eq_one_of_notMem_curve36a4Places {Q : Place ℚ (E).FunctionField}
    (hQ : Q ∉ curve36a4Places) : Q.tameValue curve36a4YSubThree curve36a4X = 1 := by
  rw [mem_curve36a4Places_iff] at hQ
  push Not at hQ
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hQ
  refine Q.tameValue_of_ord_eq_zero ?_ ?_
  · rw [ord_YSubThree, WeilDivisor.coeff_ofPoint_of_ne h₁, WeilDivisor.coeff_ofPoint_of_ne h₂,
      WeilDivisor.coeff_ofPoint_of_ne h₅]
    norm_num
  · rw [ord_X, WeilDivisor.coeff_ofPoint_of_ne h₃, WeilDivisor.coeff_ofPoint_of_ne h₄,
      WeilDivisor.coeff_ofPoint_of_ne h₅]
    norm_num

/-- A product over `curve36a4Places`, written out. -/
theorem prod_curve36a4Places {M : Type*} [CommMonoid M] (f : Place ℚ (E).FunctionField → M) :
    ∏ Q ∈ curve36a4Places, f Q =
      f (curve36a4Place 2 3 (by norm_num)) * (f curve36a4PlaceSqrtNegThree *
        (f (curve36a4Place 0 1 (by norm_num)) * (f (curve36a4Place 0 (-1) (by norm_num)) *
          f (Place.infinity E)))) := by
  classical
  rw [curve36a4Places, Finset.prod_insert, Finset.prod_insert, Finset.prod_insert,
    Finset.prod_insert, Finset.prod_singleton]
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton, curve36a4Place_inj,
      curve36a4Place_ne_sqrtNegThree, (curve36a4Place_ne_sqrtNegThree _).symm,
      (infinity_ne_curve36a4Place _).symm, infinity_ne_sqrtNegThree.symm]
    norm_num

/-- **The norm of the tame value `1/x₀` at `Z` is `1/4`.** -/
@[simp]
theorem norm_tameValue_curve36a4PlaceSqrtNegThree :
    Algebra.norm ℚ (curve36a4PlaceSqrtNegThree.tameValue curve36a4YSubThree curve36a4X :
      curve36a4PlaceSqrtNegThree.ResidueField) = 1 / 4 := by
  rw [← Algebra.norm_eq_of_algEquiv curve36a4ResidueFieldSqrtNegThree,
    tameValue_curve36a4PlaceSqrtNegThree, Algebra.norm_inv,
    Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def]
  norm_num

/-- **The product of the norms of the tame values of `{y - 3, x}` is one**, computed from the
values: `(1/2)(1/4)(-2)(-4)(1) = 1`. -/
theorem prod_norm_tameValue_curve36a4 :
    ∏ Q ∈ curve36a4Places,
      Algebra.norm ℚ (Q.tameValue curve36a4YSubThree curve36a4X : Q.ResidueField) = 1 := by
  have hdeg {a b : ℚ} (h : b ^ 2 = a ^ 3 + 1) :
      Module.finrank ℚ (curve36a4Place a b h).ResidueField = 1 := by
    rw [← Place.degree_eq_finrank, degree_curve36a4Place]
  rw [prod_curve36a4Places, tameValue_curve36a4Place_two_three, tameValue_curve36a4Place_zero_one,
    tameValue_curve36a4Place_zero_neg_one, tameValue_infinity_curve36a4,
    norm_tameValue_curve36a4PlaceSqrtNegThree]
  simp only [Algebra.norm_algebraMap, hdeg, Units.val_one, map_one]
  norm_num

/-- **The product of the tame values of `{y - 3, x}` without norms**, read in a `ℚ`-algebra `L`
through any homomorphisms from the residue fields, is `-1 - √-3`, for `√-3` the image in `L` of the
square root of `-3` in the residue field of `Z`. -/
theorem prod_tameValue_curve36a4 {L : Type*} [CommRing L] [Algebra ℚ L]
    (τ : ∀ Q : Place ℚ (E).FunctionField, Q.ResidueField →ₐ[ℚ] L) :
    ∏ Q ∈ curve36a4Places, τ Q (Q.tameValue curve36a4YSubThree curve36a4X) =
      -1 - τ _ (curve36a4ResidueFieldSqrtNegThree.symm ω) := by
  have hZ : (curve36a4PlaceSqrtNegThree.tameValue curve36a4YSubThree curve36a4X :
      curve36a4PlaceSqrtNegThree.ResidueField) = algebraMap ℚ _ (-1 / 4) -
        algebraMap ℚ _ (1 / 4) * curve36a4ResidueFieldSqrtNegThree.symm ω := by
    apply curve36a4ResidueFieldSqrtNegThree.injective
    rw [tameValue_curve36a4PlaceSqrtNegThree, map_sub, map_mul, AlgEquiv.apply_symm_apply,
      AlgEquiv.commutes, AlgEquiv.commutes, inv_neg_one_add_sqrt_neg_three]
    have := algebraRat.charZero (QuadraticAlgebra ℚ (-3) 0)
    simp only [map_div₀, map_neg, map_one, map_ofNat]
    ring
  rw [prod_curve36a4Places, tameValue_curve36a4Place_two_three, tameValue_curve36a4Place_zero_one,
    tameValue_curve36a4Place_zero_neg_one, tameValue_infinity_curve36a4, hZ]
  simp only [map_sub, map_smul, Units.val_one, map_one, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

/-- **Without norms the product formula fails** for `{y - 3, x}`: the product of the tame values is
not one, whichever homomorphisms from the residue fields to a common `ℚ`-algebra are chosen. -/
theorem prod_tameValue_curve36a4_ne_one {L : Type*} [CommRing L] [Nontrivial L] [Algebra ℚ L]
    (τ : ∀ Q : Place ℚ (E).FunctionField, Q.ResidueField →ₐ[ℚ] L) :
    ∏ Q ∈ curve36a4Places, τ Q (Q.tameValue curve36a4YSubThree curve36a4X) ≠ 1 := by
  rw [prod_tameValue_curve36a4]
  intro h
  have := algebraRat.charZero L
  have hs := congrArg (fun z ↦ τ _ (curve36a4ResidueFieldSqrtNegThree.symm z)) sqrt_neg_three_sq
  simp only [map_pow, map_neg, map_ofNat] at hs
  rw [show τ _ (curve36a4ResidueFieldSqrtNegThree.symm ω) = -2 by
    linear_combination -h] at hs
  norm_num at hs

/-! ### The symbol `{x - 1, -1}` -/

/-- **The tame value of `{x - 1, -1}` at the closed point `x = 1`, `y² = 2` is `-1`.** -/
@[simp]
theorem tameValue_curve36a4XSubOne_neg_one_sqrtTwo :
    curve36a4PlaceSqrtTwo.tameValue curve36a4XSubOne (-1) = -1 := by
  rw [Place.tameValue_neg_one_right, ord_XSubOne, WeilDivisor.coeff_ofPoint_self,
    WeilDivisor.coeff_ofPoint_of_ne infinity_ne_sqrtTwo.symm, mul_zero, sub_zero, zpow_one]

/-- The tame value of `{x - 1, -1}` is `1` away from the closed point `x = 1`, `y² = 2`. -/
theorem tameValue_curve36a4XSubOne_neg_one_of_ne {Q : Place ℚ (E).FunctionField}
    (hQ : Q ≠ curve36a4PlaceSqrtTwo) : Q.tameValue curve36a4XSubOne (-1) = 1 := by
  rw [Place.tameValue_neg_one_right, ord_XSubOne, WeilDivisor.coeff_ofPoint_of_ne hQ, zero_sub]
  exact (even_two_mul _).neg.neg_one_zpow

/-- **Every tame value of `{x - 1, -1}` has norm one.** -/
theorem norm_tameValue_curve36a4XSubOne_neg_one (Q : Place ℚ (E).FunctionField) :
    Algebra.norm ℚ (Q.tameValue curve36a4XSubOne (-1) : Q.ResidueField) = 1 := by
  by_cases hQ : Q = curve36a4PlaceSqrtTwo
  · subst hQ
    rw [tameValue_curve36a4XSubOne_neg_one_sqrtTwo, Units.val_neg, Units.val_one,
      ← map_one (algebraMap ℚ _), ← map_neg, Algebra.norm_algebraMap, ← Place.degree_eq_finrank,
      degree_curve36a4PlaceSqrtTwo]
    norm_num
  · simp [tameValue_curve36a4XSubOne_neg_one_of_ne hQ]

/-- **The class of `{x - 1, -1}` is not in the kernel of the tame symbol**, although all its normed
tame values are one. -/
theorem toK2_curve36a4XSubOne_neg_one_notMem_tameKernel :
    SymbolCandidate.toK2 (.single (curve36a4XSubOne, -1) 1) ∉ tameKernel ℚ (E).FunctionField := by
  rw [SymbolCandidate.toK2_mem_tameKernel_iff]
  intro h
  have := algebraRat.charZero curve36a4PlaceSqrtTwo.ResidueField
  have h' := h curve36a4PlaceSqrtTwo
  rw [SymbolCandidate.tame_single, tameValue_curve36a4XSubOne_neg_one_sqrtTwo, zpow_one,
    Units.ext_iff, Units.val_neg, Units.val_one] at h'
  norm_num at h'

end TauCeti.WorkedExamples
