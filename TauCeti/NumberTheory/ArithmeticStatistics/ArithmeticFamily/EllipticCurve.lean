/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalPairModel
public import TauCeti.NumberTheory.ArithmeticStatistics.ArithmeticFamily.Basic
public import TauCeti.NumberTheory.BinaryQuartic.Eligible
public import TauCeti.NumberTheory.BinaryQuartic.Height
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange

/-!
# Elliptic curves over `ℚ` ordered by height

Every elliptic curve over `ℚ` has exactly one integral short equation `y² = x³ + Ax + B` that is a
minimal pair, meaning that no prime `ℓ` has `ℓ⁴ ∣ A` and `ℓ⁶ ∣ B`
(`WeierstrassCurve.exists_minimalPairModel`, `WeierstrassCurve.minimalPairModel_unique`). These
equations, with `4A³ + 27B² ≠ 0`, are the carrier of the arithmetic family of elliptic curves over
`ℚ`: each `ℚ`-isomorphism class is counted once, and the height
`H(E) = max (4|A|³, 27B²)` is Northcott because finitely many minimal pairs have bounded height.

The rank of a member is the integral rank of its group of rational points. The subfamilies
defined by lower bounds on this rank are the events used in rank density estimates.

The family carries the invariant map `E ↦ (I, J) = (-3A, -27B)` into the pairs of invariants of
integral binary quartic forms, through which Bhargava and Shankar parametrise the `2`-Selmer
elements of `E`. It is injective, its values are eligible pairs, and `4I³ - J² = -27(4A³ + 27B²)`,
so the quartic discriminant `(4I³ - J²)/27` is `Δ_E / 16`. The height `H'(E) = H(I, J)` of the
invariant pair is the constant multiple `27/4 · H(E)`: ordering curves by either height gives the
same counts at rescaled cutoffs.

## Main definitions

* `TauCeti.EllipticFamily.Carrier`: the minimal-pair integral short equations with
  `4A³ + 27B² ≠ 0`.
* `TauCeti.EllipticFamily.Carrier.height`: `H(E) = max (4|A|³, 27B²)`.
* `TauCeti.EllipticFamily.family`: the arithmetic family of elliptic curves over `ℚ`, ordered by
  `H`.
* `TauCeti.EllipticFamily.Carrier.toIsoClass`: the `ℚ`-isomorphism class of `E`.
* `TauCeti.EllipticFamily.Carrier.rank` and `TauCeti.EllipticFamily.ofRankAtLeast`: the
  Mordell–Weil rank and the subfamily of curves of rank at least a given threshold.
* `TauCeti.EllipticFamily.Carrier.invI`, `TauCeti.EllipticFamily.Carrier.invJ`,
  `TauCeti.EllipticFamily.Carrier.invariants`: `(I(E), J(E)) = (-3A, -27B)`.
* `TauCeti.EllipticFamily.Carrier.heightPrime`: `H'(E) = H(I(E), J(E))`.
* `TauCeti.EllipticFamily.familyPrime`: the same family ordered by `H'`.

## Main results

* `TauCeti.EllipticFamily.Carrier.toIsoClass_injective` and
  `TauCeti.EllipticFamily.Carrier.exists_toIsoClass_eq`: the carrier is in bijection with the
  `ℚ`-isomorphism classes of elliptic curves over `ℚ`.
* `TauCeti.EllipticFamily.mem_ofRankAtLeast`: membership is the corresponding rank inequality.
* `TauCeti.EllipticFamily.Carrier.naiveHeight_eq_height`: `H` is the naïve height of the curve.
* `TauCeti.EllipticFamily.Carrier.invariants_injective` and
  `TauCeti.EllipticFamily.Carrier.isEligible_invI_invJ`: the invariant map is injective with
  eligible values.
* `TauCeti.EllipticFamily.Carrier.four_mul_invI_pow_three_sub_invJ_sq` and
  `TauCeti.EllipticFamily.Carrier.sixteen_mul_four_mul_invI_pow_three_sub_invJ_sq`: the
  discriminant identities `4I³ - J² = -27(4A³ + 27B²)` and `16(4I³ - J²) = 27 Δ_E`.
* `TauCeti.BinaryQuartic.four_mul_pairHeight_neg_three_mul_neg_twentySeven_mul`:
  `4 H(-3A, -27B) = 27 max (4|A|³, 27B²)` for real `A`, `B`.
* `TauCeti.EllipticFamily.Carrier.twentySeven_mul_height_eq_four_mul_heightPrime`:
  `27 H(E) = 4 H'(E)`, and `TauCeti.EllipticFamily.count_familyPrime`: the count with `H' ≤ X` is
  the count with `H ≤ 4X/27`.

## References

* M. Bhargava, A. Shankar, *Binary quartic forms having bounded invariants, and the
  boundedness of the average rank of elliptic curves*, Ann. of Math. 181 (2015), §1.1 and §3,
  (48)–(49).
-/

public section

namespace TauCeti

namespace EllipticFamily

open WeierstrassCurve

/-- **A member of the family of elliptic curves over `ℚ`**: an integral short equation
`y² = x³ + Ax + B` that is a minimal pair (no prime `ℓ` has `ℓ⁴ ∣ A` and `ℓ⁶ ∣ B`) and is elliptic
over `ℚ`. Each elliptic curve over `ℚ` is isomorphic to exactly one member
(`Carrier.exists_toIsoClass_eq`, `Carrier.toIsoClass_injective`). -/
@[ext]
structure Carrier where
  /-- The integral short equation. -/
  model : WeierstrassCurve ℤ
  /-- It is short and a minimal pair. -/
  isMinimalPairNF : model.IsMinimalPairNF
  /-- It is elliptic over `ℚ`. -/
  isElliptic : (model.baseChange ℚ).IsElliptic

attribute [instance] Carrier.isElliptic

namespace Carrier

variable (E : Carrier)

instance instIsShortNFModel : E.model.IsShortNF :=
  E.isMinimalPairNF.isShortNF

/-- A member is determined by its equation. -/
theorem model_injective : Function.Injective model :=
  fun _ _ ↦ Carrier.ext

/-- The equation of a member is nonsingular: `4A³ + 27B² ≠ 0`. -/
theorem four_mul_a₄_pow_three_add_ne_zero : 4 * E.model.a₄ ^ 3 + 27 * E.model.a₆ ^ 2 ≠ 0 :=
  (isElliptic_baseChange_iff_of_isShortNF E.model).mp E.isElliptic

/-- **A member from its equation**: a minimal-pair integral short equation with
`4A³ + 27B² ≠ 0`. -/
def ofNeZero (W : WeierstrassCurve ℤ) (hW : W.IsMinimalPairNF)
    (h : 4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2 ≠ 0) : Carrier where
  model := W
  isMinimalPairNF := hW
  isElliptic :=
    have := hW.isShortNF
    (isElliptic_baseChange_iff_of_isShortNF W).mpr h

@[simp]
theorem model_ofNeZero (W : WeierstrassCurve ℤ) (hW : W.IsMinimalPairNF)
    (h : 4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2 ≠ 0) : (ofNeZero W hW h).model = W :=
  (rfl)

/-! ### The height and the family -/

/-- **The height of a member**, `H(E) = max (4|A|³, 27B²)` for `E : y² = x³ + Ax + B`. -/
def height : ℕ :=
  E.model.shortEquationHeight

/-- `Carrier.height`, unfolded. -/
theorem height_def : E.height = max (4 * E.model.a₄.natAbs ^ 3) (27 * E.model.a₆.natAbs ^ 2) :=
  E.model.shortEquationHeight_def

/-- Only finitely many members have bounded height. -/
instance instNorthcottHeight : Northcott height where
  finite_le b := by
    refine ((finite_minimalPairEquations_bounded_height b).preimage
      model_injective.injOn).subset fun E hE ↦ ?_
    rw [Set.mem_ofPred_eq, height_def] at hE
    exact ⟨E.isMinimalPairNF, hE⟩

/-- The height of a member is the naïve height of every elliptic curve over `ℚ` in its
isomorphism class. -/
theorem naiveHeight_eq_height {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {C : VariableChange ℚ} (h : C • W = E.model.baseChange ℚ) : naiveHeight W = E.height :=
  (naiveHeight_eq ⟨E.model, E.isMinimalPairNF, C⁻¹, by rw [← h, inv_smul_smul]⟩).trans <|
    (MinimalPairModel.height_def _).trans E.height_def.symm

/-! ### Isomorphism classes -/

/-- The `ℚ`-isomorphism class of a member: the orbit of its base change to `ℚ` under changes of
variables. -/
def toIsoClass : MulAction.orbitRel.Quotient (VariableChange ℚ) (WeierstrassCurve ℚ) :=
  ⟦E.model.baseChange ℚ⟧

/-- `Carrier.toIsoClass`, unfolded. -/
theorem toIsoClass_def : E.toIsoClass = ⟦E.model.baseChange ℚ⟧ :=
  (rfl)

/-- **Distinct members are not isomorphic over `ℚ`**, by uniqueness of the minimal-pair
equation. -/
theorem toIsoClass_injective : Function.Injective toIsoClass := by
  intro E F h
  obtain ⟨C, hC⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
  exact Carrier.ext (minimalPairModel_unique (E.model.baseChange ℚ)
    ⟨E.model, E.isMinimalPairNF, 1, one_smul _ _⟩ ⟨F.model, F.isMinimalPairNF, C, hC⟩)

/-- **Every elliptic curve over `ℚ` is isomorphic to a member**, its minimal-pair equation. -/
theorem exists_toIsoClass_eq (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ E : Carrier, E.toIsoClass = ⟦W⟧ := by
  obtain ⟨C, hC⟩ := (minimalPairModel W).isomorphic
  exact ⟨⟨_, (minimalPairModel W).isMinimalPair, inferInstance⟩,
    (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨C, hC⟩)).symm⟩

/-- The family is nonempty. -/
instance instNonempty : Nonempty Carrier :=
  have := isElliptic_shortCurve_zero (one_ne_zero : (1 : ℚ) ≠ 0)
  (exists_toIsoClass_eq (shortCurve 0 1)).nonempty

/-- The Mordell–Weil rank of the rational elliptic curve represented by `E`. -/
noncomputable def rank : ℕ :=
  Module.finrank ℤ (E.model.baseChange ℚ).toAffine.Point

/-- The rank is the integral rank of the group of rational points. -/
theorem rank_def :
    E.rank = Module.finrank ℤ (E.model.baseChange ℚ).toAffine.Point :=
  (rfl)

/-- The rank of a member agrees with the rank of the rational points on any
Weierstrass equation in its isomorphism class. -/
theorem finrank_point_eq_rank {W : WeierstrassCurve ℚ} {C : VariableChange ℚ}
    (h : C • W = E.model.baseChange ℚ) : Module.finrank ℤ W.toAffine.Point = E.rank := by
  rw [rank_def, ← h]
  exact (Affine.Point.addEquivVariableChange W C).toIntLinearEquiv.finrank_eq.symm

/-! ### The invariant map -/

/-- The first invariant `I(E) = -3A` of `E : y² = x³ + Ax + B`. -/
def invI : ℤ :=
  -3 * E.model.a₄

/-- The second invariant `J(E) = -27B` of `E : y² = x³ + Ax + B`. -/
def invJ : ℤ :=
  -27 * E.model.a₆

/-- `Carrier.invI`, unfolded. -/
theorem invI_def : E.invI = -3 * E.model.a₄ :=
  (rfl)

/-- `Carrier.invJ`, unfolded. -/
theorem invJ_def : E.invJ = -27 * E.model.a₆ :=
  (rfl)

/-- **The invariant map** `E ↦ (I(E), J(E)) = (-3A, -27B)`, into the pairs of invariants of
integral binary quartic forms. -/
def invariants : ℤ × ℤ :=
  (E.invI, E.invJ)

/-- `Carrier.invariants`, unfolded. -/
@[simp]
theorem invariants_def : E.invariants = (E.invI, E.invJ) :=
  (rfl)

/-- The invariant pair determines the member. -/
theorem invariants_injective : Function.Injective invariants := by
  intro E F h
  simp only [invariants_def, invI_def, invJ_def, Prod.mk.injEq, mul_eq_mul_left_iff,
    neg_eq_zero, OfNat.ofNat_ne_zero, or_false] at h
  apply Carrier.ext
  rw [← E.model.shortCurve_a₄_a₆, ← F.model.shortCurve_a₄_a₆, h.1, h.2]

/-- **The invariants of a member are eligible**: `(-3A, -27B)` is the pair of invariants of an
integral binary quartic form, by the case `3 ∣ I`, `27 ∣ J` of the eligibility criterion. -/
theorem isEligible_invI_invJ : BinaryQuartic.IsEligible E.invI E.invJ := by
  rw [BinaryQuartic.isEligible_iff, BinaryQuartic.eligibilityCongruence_iff]
  left
  simp only [invI_def, invJ_def, Int.modEq_zero_iff_dvd]
  exact ⟨dvd_mul_of_dvd_left (by norm_num) _, dvd_mul_of_dvd_left (by norm_num) _⟩

/-- The discriminant identity `4I³ - J² = -27(4A³ + 27B²)`. -/
theorem four_mul_invI_pow_three_sub_invJ_sq :
    4 * E.invI ^ 3 - E.invJ ^ 2 = -27 * (4 * E.model.a₄ ^ 3 + 27 * E.model.a₆ ^ 2) := by
  simp only [invI_def, invJ_def]
  ring

/-- The quartic discriminant `(4I³ - J²)/27` of the invariants is `Δ_E / 16`:
`16 (4I³ - J²) = 27 Δ_E`. -/
theorem sixteen_mul_four_mul_invI_pow_three_sub_invJ_sq :
    16 * (4 * E.invI ^ 3 - E.invJ ^ 2) = 27 * E.model.Δ := by
  rw [four_mul_invI_pow_three_sub_invJ_sq, Δ_of_isShortNF]
  ring

/-! ### The invariant height -/

/-- **The invariant height** `H'(E) = H(I(E), J(E)) = max (|I(E)|³, J(E)²/4)`. -/
noncomputable def heightPrime : ℝ :=
  BinaryQuartic.pairHeight E.invI E.invJ

/-- `Carrier.heightPrime`, unfolded. -/
theorem heightPrime_def : E.heightPrime = BinaryQuartic.pairHeight E.invI E.invJ :=
  (rfl)

/-- **The height of the invariants of a short Weierstrass equation.** The curve
`y² = x³ + Ax + B` has invariants `(I, J) = (-3A, -27B)`, and `4 H(-3A, -27B)` is `27` times its
height `max (4|A|³, 27B²)`. -/
theorem _root_.TauCeti.BinaryQuartic.four_mul_pairHeight_neg_three_mul_neg_twentySeven_mul
    (A B : ℝ) :
    4 * BinaryQuartic.pairHeight (-3 * A) (-27 * B) = 27 * max (4 * |A| ^ 3) (27 * B ^ 2) := by
  rw [BinaryQuartic.pairHeight_def, mul_max_of_nonneg _ _ (by norm_num),
    mul_max_of_nonneg _ _ (by norm_num), abs_mul, abs_neg,
    abs_of_nonneg (zero_le_three : (0 : ℝ) ≤ 3)]
  congr 1 <;> ring

/-- **The invariant height is a constant multiple of the height**: `27 H(E) = 4 H'(E)`. -/
theorem twentySeven_mul_height_eq_four_mul_heightPrime :
    27 * (E.height : ℝ) = 4 * E.heightPrime := by
  -- `4 H(-3A, -27B) = 27 max (4|A|³, 27B²)`, with `H(E)` cast from `ℕ` to `ℝ`.
  simpa [heightPrime_def, invI_def, invJ_def, height_def, Nat.cast_natAbs, sq_abs] using
    (BinaryQuartic.four_mul_pairHeight_neg_three_mul_neg_twentySeven_mul
      (E.model.a₄ : ℝ) E.model.a₆).symm

/-- The invariant height is `27/4` times the height. -/
theorem heightPrime_eq_mul_height : E.heightPrime = 27 / 4 * E.height := by
  linarith [E.twentySeven_mul_height_eq_four_mul_heightPrime]

end Carrier

/-- The subfamily of curves whose Mordell–Weil rank is at least `r`. -/
def ofRankAtLeast (r : ℕ) : Set Carrier :=
  {E | r ≤ E.rank}

/-- The rank subfamily as a set of minimal pairs, with the rank written directly
in terms of rational points. -/
theorem ofRankAtLeast_eq_setOf (r : ℕ) :
    ofRankAtLeast r =
      {E : Carrier | r ≤ Module.finrank ℤ (E.model.baseChange ℚ).toAffine.Point} := by
  simp only [ofRankAtLeast, Carrier.rank_def]

/-- Membership in the rank subfamily is a lower bound on the rank. -/
@[simp]
theorem mem_ofRankAtLeast {r : ℕ} {E : Carrier} :
    E ∈ ofRankAtLeast r ↔ r ≤ E.rank :=
  Iff.rfl

/-- Raising the rank threshold shrinks the subfamily. -/
theorem ofRankAtLeast_antitone : Antitone ofRankAtLeast :=
  fun _ _ h _ hE ↦ mem_ofRankAtLeast.mpr (h.trans (mem_ofRankAtLeast.mp hE))

/-- The rank threshold zero includes every curve. -/
@[simp]
theorem ofRankAtLeast_zero : ofRankAtLeast 0 = Set.univ := by
  ext E
  simp

/-- **The arithmetic family of elliptic curves over `ℚ`**: the minimal-pair equations, one for
each `ℚ`-isomorphism class, ordered by `H(E) = max (4|A|³, 27B²)`. -/
def family : ArithmeticFamily Carrier :=
  ArithmeticFamily.ofNat Carrier.height

/-- The height of the family is the height `max (4|A|³, 27B²)` of the equation. -/
@[simp]
theorem height_family (E : Carrier) : family.height E = E.height :=
  ArithmeticFamily.height_ofNat _ E

/-- **The family of elliptic curves over `ℚ` ordered by the invariant height**
`H'(E) = H(I(E), J(E))`, the rescaling of `family` by `27/4`. -/
noncomputable def familyPrime : ArithmeticFamily Carrier :=
  family.rescale (27 / 4) (by norm_num)

/-- The height of `familyPrime` is the invariant height. -/
@[simp]
theorem height_familyPrime (E : Carrier) : familyPrime.height E = E.heightPrime := by
  rw [familyPrime, ArithmeticFamily.height_rescale, height_family, E.heightPrime_eq_mul_height]

/-- Ordering by the invariant height counts the curves with `H'(E) ≤ X` as those with
`H(E) ≤ 4X/27`. -/
theorem count_familyPrime (S : Set Carrier) (X : ℝ) :
    familyPrime.count S X = family.count S (4 * X / 27) := by
  rw [familyPrime, ArithmeticFamily.count_rescale]
  congr 1
  ring

/-- The curve `y² = x³ - x` is the member `(A, B) = (-1, 0)`, of height `4`, invariants
`(3, 0)` and invariant height `27`. -/
example :
    let E := Carrier.ofNeZero (shortCurve (-1) 0)
      (IsMinimalPairNF.of_forall_le 1 (by simp) (by simp)
        fun ℓ hℓ hp ↦ absurd hp.two_le (by omega))
      (by simp)
    E.height = 4 ∧ E.invariants = (3, 0) ∧ E.heightPrime = 27 := by
  norm_num [Carrier.height_def, Carrier.invI_def, Carrier.invJ_def, Carrier.heightPrime_def,
    BinaryQuartic.pairHeight_def]

end EllipticFamily

end TauCeti
