/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Free.Enveloping
public import TauCeti.Algebra.Lie.UniversalEnveloping.BCH
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Embedding
public import TauCeti.RingTheory.Nilpotent.BCH
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Ideal.Quotient.Nilpotent

/-!
# The universal Baker–Campbell–Hausdorff element

Let `𝔣` be the free Lie algebra over `ℚ` on two generators `X` and `Y`, and let `U⁺` be the
augmentation ideal of its enveloping algebra. In the truncated enveloping algebra
`U(𝔣) ⧸ (U⁺) ^ (c + 1)` the classes of `X` and `Y` are nilpotent, and the product
`exp X * exp Y` is the exponential of the image of a unique element of the free nilpotent Lie
algebra `𝔣 ⧸ lowerCentralSeries c` of class at most `c`. This element is the Baker–Campbell–
Hausdorff element `bchElement c`; equivalently, its image is the finite logarithm
`log (exp X * exp Y)`. The elements of different classes are compatible under the quotient maps
between free nilpotent Lie algebras, and through degree three `bchElement 3` is the familiar
polynomial `X + Y + ½ ⁅X, Y⁆ + 1/12 (⁅X, ⁅X, Y⁆⁆ + ⁅Y, ⁅Y, X⁆⁆)`. These elements are the universal
formulas for the group law of a nilpotent Lie algebra over a rational algebra.

Existence holds for any two Lie elements of the free Lie algebra on any set of generators
(`TauCeti.FreeLieAlgebra.exists_exp_ι_eq_exp_mul_exp`); it is the case of the word-length
grading of `TauCeti.UniversalEnvelopingAlgebra.exists_exp_ι_eq_exp_mul_exp`, whose total-degree
filtration consists of the powers of the augmentation ideal. Uniqueness comes from injectivity
of the canonical map from the free nilpotent Lie algebra into the truncated enveloping algebra.

In the full enveloping algebra, `logPoly c` takes the first `c` terms of the logarithm
about one after truncating each exponential at degree `c`. This polynomial can contain
words longer than `c`. Its reduction modulo `(U⁺) ^ (c + 1)` is the image of `bchElement c`.

The compatible classes determine a formal series graded by word length. Its degree-`n`
term can be read from any representative at any cutoff `c ≥ n`, since the lower central
ideal at index `c` consists of the terms of length greater than `c`. In particular this applies
to the right-normed bracket sum in `TauCeti.Algebra.Lie.Free.Dynkin.Formula`. In degrees two
and three the homogeneous terms are the quadratic and cubic summands of the polynomial above.

## Main definitions

* `TauCeti.FreeLieAlgebra.bchElement`: the Baker–Campbell–Hausdorff element of class `c`.
* `TauCeti.FreeLieAlgebra.truncatedExpProductSubOne`: the product of the two truncated
  exponentials in the order `X`, `Y`, minus one.
* `TauCeti.FreeLieAlgebra.logPoly`: the finite logarithm of that product.
* `TauCeti.FreeLieAlgebra.bchTerm`: the homogeneous terms of the formal BCH series.

## Main results

* `TauCeti.FreeLieAlgebra.exists_exp_ι_eq_exp_mul_exp`: in `U(F) ⧸ (U⁺) ^ (c + 1)` for a free
  Lie algebra `F` over `ℚ`, a product of exponentials of Lie elements is the exponential of a Lie
  element.
* `TauCeti.FreeLieAlgebra.exp_lowerCentralQuotientι_bchElement`: `exp` of the image of
  `bchElement c` is `exp X * exp Y`.
* `TauCeti.FreeLieAlgebra.eq_bchElement_iff`: this property characterizes `bchElement c`.
* `TauCeti.FreeLieAlgebra.lowerCentralQuotientι_bchElement`: the image of `bchElement c` is
  `log (exp X * exp Y)`.
* `TauCeti.FreeLieAlgebra.truncatedExpProductSubOne_mem_augmentation` and
  `TauCeti.FreeLieAlgebra.mk_truncatedExpProductSubOne`: the product minus one lies in
  `U⁺` and reduces to `exp X * exp Y - 1` modulo `(U⁺) ^ (c + 1)`.
* `TauCeti.FreeLieAlgebra.logPoly_eq_sum_Icc`: the expansion by powers from `1` to `c`.
* `TauCeti.FreeLieAlgebra.mk_logPoly`: reducing `logPoly c` gives the image of `bchElement c`.
* `TauCeti.FreeLieAlgebra.factor_bchElement`: the elements of different classes are compatible.
* `TauCeti.FreeLieAlgebra.bchElement_one`: the element of class one is `X + Y`.
* `TauCeti.FreeLieAlgebra.bchElement_three`: the element of class three is the cubic
  Baker–Campbell–Hausdorff polynomial.
* `TauCeti.FreeLieAlgebra.bchElement_two`: the element of class two is `X + Y + ½ ⁅X, Y⁆`.
* `TauCeti.FreeLieAlgebra.decompose_eq_bchTerm`: projection through the cutoff is independent
  of the representative.
* `TauCeti.FreeLieAlgebra.bchTerm_zero` and `TauCeti.FreeLieAlgebra.coe_bchTerm_one`:
  the constant and linear terms are `0` and `X + Y`.
* `TauCeti.FreeLieAlgebra.coe_bchTerm_two` and `TauCeti.FreeLieAlgebra.coe_bchTerm_three`:
  the quadratic and cubic terms as brackets of the free generators.
* `TauCeti.FreeLieAlgebra.mk_sum_range_bchTerm`: summing through degree `c` recovers `bchElement c`.

## References

* C. Reutenauer, *Free Lie Algebras*, Oxford University Press (1993), §3.1.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 1–3*, Springer (1989), Chapter II, §6.
-/

public section

namespace TauCeti.FreeLieAlgebra

open _root_.TauCeti.UniversalEnvelopingAlgebra

-- The canonical map `ι` is a Lie homomorphism into the commutator Lie algebra of `U(F)`.
attribute [local instance 100] LieRing.ofAssociativeRing

section Existence

variable (S : Type*)

local notation "F" => _root_.FreeLieAlgebra ℚ S
local notation "U" => _root_.UniversalEnvelopingAlgebra ℚ F
local notation "J" => HopfIdeal.toIdeal (HopfIdeal.augmentation ℚ U)
local notation "ι" => _root_.UniversalEnvelopingAlgebra.ι ℚ

/-- In the enveloping algebra of a free Lie algebra over `ℚ`, truncated at the `(c + 1)`-st
power of the augmentation ideal, a product of the exponentials of two Lie elements is the
exponential of a Lie element. -/
theorem exists_exp_ι_eq_exp_mul_exp (c : ℕ) (x y : F) :
    ∃ b : F, IsNilpotent.exp (Ideal.Quotient.mk (J ^ (c + 1)) (ι b)) =
      IsNilpotent.exp (Ideal.Quotient.mk (J ^ (c + 1)) (ι x)) *
        IsNilpotent.exp (Ideal.Quotient.mk (J ^ (c + 1)) (ι y)) := by
  -- Transport the graded statement along the equality of the word-length filtration with the
  -- augmentation powers.
  have h := degreeFiltration_eq_augmentation_pow ℚ S (c + 1)
  obtain ⟨b, hb⟩ := UniversalEnvelopingAlgebra.exists_exp_ι_eq_exp_mul_exp
    (homogeneousSubmodule ℚ S) (homogeneousSubmodule_zero ℚ S) c x y
  have he : ∀ z : F, IsNilpotent.exp (Ideal.Quotient.mk (J ^ (c + 1)) (ι z)) =
      Ideal.Quotient.factor h.le (IsNilpotent.exp (Ideal.Quotient.mk _ (ι z))) := by
    intro z
    have hz := (isNilpotent_mk_ι ℚ F c z).map (Ideal.Quotient.factor h.ge)
    rw [Ideal.Quotient.factor_mk] at hz
    rw [hz.map_exp, Ideal.Quotient.factor_mk]
  exact ⟨b, by rw [he, he, he, hb, map_mul]⟩

end Existence

local notation "𝔣" => _root_.FreeLieAlgebra ℚ (Fin 2)
local notation "J" =>
  HopfIdeal.toIdeal (HopfIdeal.augmentation ℚ (_root_.UniversalEnvelopingAlgebra ℚ 𝔣))
local notation "ι" => _root_.UniversalEnvelopingAlgebra.ι ℚ
local notation "X" => _root_.FreeLieAlgebra.of ℚ (0 : Fin 2)
local notation "Y" => _root_.FreeLieAlgebra.of ℚ (1 : Fin 2)

/-- The Baker–Campbell–Hausdorff element of class `c`: the element of the free nilpotent Lie
algebra `𝔣 ⧸ lowerCentralSeries c` on the generators `X = of 0` and `Y = of 1` whose image `b` in
`U(𝔣) ⧸ (U⁺) ^ (c + 1)` satisfies `exp b = exp X * exp Y`, so that `b = log (exp X * exp Y)`. -/
noncomputable def bchElement (c : ℕ) : 𝔣 ⧸ LieModule.lowerCentralSeries ℚ 𝔣 𝔣 c :=
  LieSubmodule.Quotient.mk (exists_exp_ι_eq_exp_mul_exp (Fin 2) c X Y).choose

/-- The defining property of the Baker–Campbell–Hausdorff element: the exponential of its image
in the truncated enveloping algebra is `exp X * exp Y`. -/
theorem exp_lowerCentralQuotientι_bchElement (c : ℕ) :
    IsNilpotent.exp (lowerCentralQuotientι ℚ 𝔣 c (bchElement c)) =
      IsNilpotent.exp (Ideal.Quotient.mk (J ^ (c + 1)) (ι X)) *
        IsNilpotent.exp (Ideal.Quotient.mk (J ^ (c + 1)) (ι Y)) := by
  rw [bchElement, lowerCentralQuotientι_mk]
  exact (exists_exp_ι_eq_exp_mul_exp (Fin 2) c X Y).choose_spec

/-- The Baker–Campbell–Hausdorff element is the unique element of the free nilpotent Lie algebra
whose image `b` in the truncated enveloping algebra satisfies `exp b = exp X * exp Y`. -/
theorem eq_bchElement_iff {c : ℕ} {z : 𝔣 ⧸ LieModule.lowerCentralSeries ℚ 𝔣 𝔣 c} :
    z = bchElement c ↔ IsNilpotent.exp (lowerCentralQuotientι ℚ 𝔣 c z) =
      IsNilpotent.exp (Ideal.Quotient.mk (J ^ (c + 1)) (ι X)) *
        IsNilpotent.exp (Ideal.Quotient.mk (J ^ (c + 1)) (ι Y)) := by
  refine ⟨fun h => h ▸ exp_lowerCentralQuotientι_bchElement c, fun h => ?_⟩
  apply lowerCentralQuotientι_injective ℚ (Fin 2) (ι_injective ℚ 𝔣) c
  rw [← IsNilpotent.log_exp (isNilpotent_lowerCentralQuotientι ℚ 𝔣 c z), h,
    ← exp_lowerCentralQuotientι_bchElement,
    IsNilpotent.log_exp (isNilpotent_lowerCentralQuotientι ℚ 𝔣 c _)]

/-- The image of the Baker–Campbell–Hausdorff element in the truncated enveloping algebra is the
finite logarithm of `exp X * exp Y`. -/
theorem lowerCentralQuotientι_bchElement (c : ℕ) :
    lowerCentralQuotientι ℚ 𝔣 c (bchElement c) =
      IsNilpotent.log (IsNilpotent.exp (Ideal.Quotient.mk (J ^ (c + 1)) (ι X)) *
        IsNilpotent.exp (Ideal.Quotient.mk (J ^ (c + 1)) (ι Y))) := by
  rw [← exp_lowerCentralQuotientι_bchElement,
    IsNilpotent.log_exp (isNilpotent_lowerCentralQuotientι ℚ 𝔣 c _)]

/-- The Baker–Campbell–Hausdorff elements of different classes are compatible: the quotient map
from class at most `d` to class at most `c ≤ d` sends `bchElement d` to `bchElement c`. -/
@[simp]
theorem factor_bchElement {c d : ℕ} (h : c ≤ d) :
    LieIdeal.factor (LieModule.antitone_lowerCentralSeries ℚ 𝔣 𝔣 h) (bchElement d) =
      bchElement c := by
  rw [eq_bchElement_iff, lowerCentralQuotientι_factor ℚ 𝔣 h,
    ← (isNilpotent_lowerCentralQuotientι ℚ 𝔣 d _).map_exp, exp_lowerCentralQuotientι_bchElement,
    map_mul, (isNilpotent_mk_ι ℚ 𝔣 d X).map_exp, (isNilpotent_mk_ι ℚ 𝔣 d Y).map_exp,
    Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk]

/-- The Baker–Campbell–Hausdorff element of class one is `X + Y`: modulo brackets, the product
of exponentials is the exponential of the sum. -/
theorem bchElement_one : bchElement 1 = LieSubmodule.Quotient.mk (X + Y) := by
  -- In `U(𝔣) ⧸ (U⁺) ^ 2` any two classes of Lie elements have zero product, so they commute.
  have h : ∀ a b : 𝔣, Ideal.Quotient.mk (J ^ (1 + 1)) (ι a) * Ideal.Quotient.mk _ (ι b) = 0 :=
    fun a b => by
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Submodule.pow_succ, Submodule.pow_one]
      exact Ideal.mul_mem_mul (HopfIdeal.mem_toIdeal.mpr (ι_mem_augmentation ℚ 𝔣 a))
        (HopfIdeal.mem_toIdeal.mpr (ι_mem_augmentation ℚ 𝔣 b))
  symm
  rw [eq_bchElement_iff, lowerCentralQuotientι_mk, map_add, map_add]
  exact IsNilpotent.exp_add_of_commute ((h X Y).trans (h Y X).symm) (isNilpotent_mk_ι ℚ 𝔣 1 X)
    (isNilpotent_mk_ι ℚ 𝔣 1 Y)

/-- **The Baker–Campbell–Hausdorff element through degree three**: the element of class three is
`X + Y + ½ ⁅X, Y⁆ + 1/12 (⁅X, ⁅X, Y⁆⁆ + ⁅Y, ⁅Y, X⁆⁆)`. -/
theorem bchElement_three :
    bchElement 3 = LieSubmodule.Quotient.mk (X + Y + (1 / 2 : ℚ) • ⁅X, Y⁆ +
      (1 / 12 : ℚ) • (⁅X, ⁅X, Y⁆⁆ + ⁅Y, ⁅Y, X⁆⁆)) := by
  -- The classes of the augmentation ideal form an ideal with vanishing fourth power.
  have hI : Ideal.map (Ideal.Quotient.mk (J ^ (3 + 1))) J ^ 4 = ⊥ :=
    le_bot_iff.mp ((Ideal.pow_map_le_map_pow_of_surjective Ideal.Quotient.mk_surjective J 4).trans
      (Ideal.map_quotient_self _).le)
  have hmem : ∀ z : 𝔣, Ideal.Quotient.mk (J ^ (3 + 1)) (ι z) ∈ Ideal.map (Ideal.Quotient.mk _) J :=
    fun z => Ideal.mem_map_of_mem _ (HopfIdeal.mem_toIdeal.mpr (ι_mem_augmentation ℚ 𝔣 z))
  symm
  rw [eq_bchElement_iff, lowerCentralQuotientι_mk,
    ← Ideal.exp_bch_of_pow_four_eq_bot _ hI (hmem X) (hmem Y)]
  simp only [map_add, map_smul, LieHom.map_lie, Ring.lie_def, map_add, map_sub,
    map_mul, map_rat_smul]

/-- The Baker–Campbell–Hausdorff element of class two is the class of `X + Y + ½ ⁅X, Y⁆`. -/
theorem bchElement_two :
    bchElement 2 = LieSubmodule.Quotient.mk (X + Y + (1 / 2 : ℚ) • ⁅X, Y⁆) := by
  rw [← factor_bchElement (show 2 ≤ 3 by norm_num), bchElement_three, LieIdeal.factor_apply]
  refine (Submodule.Quotient.eq _).mpr ?_
  have hmem : ∀ a b c : 𝔣, ⁅a, ⁅b, c⁆⁆ ∈ LieModule.lowerCentralSeries ℚ 𝔣 𝔣 2 := fun a b c => by
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_succ,
      LieModule.lowerCentralSeries_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a)
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top b) (LieSubmodule.mem_top c))
  rw [add_sub_cancel_left]
  exact Submodule.smul_mem _ _ (add_mem (hmem _ _ _) (hmem _ _ _))

/-! ## A polynomial lift in the enveloping algebra

Keeping the exponential sums separate gives the homogeneous terms of their product
by convolution. Expanding the product into words instead gives the blocks used in
`TauCeti.Algebra.Lie.Free.Dynkin.Formula`.
-/

section LogPoly

open Associative Finset

local notation "U" => _root_.UniversalEnvelopingAlgebra ℚ 𝔣

/-- The ordered product of the exponential sums through degree `c`, minus one.
The product itself can have terms of degree greater than `c`. -/
noncomputable def truncatedExpProductSubOne (c : ℕ) : U :=
  (∑ i ∈ range (c + 1), dividedPower i (ι X)) *
    (∑ i ∈ range (c + 1), dividedPower i (ι Y)) - 1

/-- The two factors in the truncated product are sums of divided powers. -/
theorem truncatedExpProductSubOne_def (c : ℕ) :
    truncatedExpProductSubOne c =
      (∑ i ∈ range (c + 1), dividedPower i (ι X)) *
        (∑ i ∈ range (c + 1), dividedPower i (ι Y)) - 1 := (rfl)

/-- At cutoff zero both exponential sums are one. -/
@[simp]
theorem truncatedExpProductSubOne_zero : truncatedExpProductSubOne 0 = 0 := by
  simp [truncatedExpProductSubOne_def]

/-- The truncated product has constant term one before subtraction. -/
@[simp↓]
theorem truncatedExpProductSubOne_mem_augmentation (c : ℕ) :
    truncatedExpProductSubOne c ∈ J := by
  rw [HopfIdeal.augmentation_toIdeal, RingHom.mem_ker]
  simp [truncatedExpProductSubOne_def, sum_range_succ']

/-- Modulo the next augmentation power the two exponential sums are exact. -/
@[simp↓]
theorem mk_truncatedExpProductSubOne (c : ℕ) :
    Ideal.Quotient.mk (J ^ (c + 1)) (truncatedExpProductSubOne c) =
      IsNilpotent.exp (Ideal.Quotient.mk (J ^ (c + 1)) (ι X)) *
        IsNilpotent.exp (Ideal.Quotient.mk (J ^ (c + 1)) (ι Y)) - 1 := by
  have h (z : 𝔣) := Ideal.Quotient.mk_pow_eq_zero_of_mem
    (HopfIdeal.mem_toIdeal.mpr (ι_mem_augmentation ℚ 𝔣 z)) (c + 1)
  rw [IsNilpotent.exp_eq_sum (h X), IsNilpotent.exp_eq_sum (h Y)]
  simp [truncatedExpProductSubOne_def, dividedPower_def, map_rat_smul]

/-- The first `c` positive powers in the series for `log (1 + T)`, with `T` the product
of the truncated exponentials minus one, in the full enveloping algebra. -/
noncomputable def logPoly (c : ℕ) : U :=
  ∑ j ∈ range c, PowerSeries.coeff (j + 1) (PowerSeries.log ℚ) •
    truncatedExpProductSubOne c ^ (j + 1)

/-- The finite logarithm as a sum weighted by the coefficients of `PowerSeries.log`. -/
theorem logPoly_def (c : ℕ) :
    logPoly c = ∑ j ∈ range c, PowerSeries.coeff (j + 1) (PowerSeries.log ℚ) •
      truncatedExpProductSubOne c ^ (j + 1) := (rfl)

/-- The explicit alternating weights in the finite logarithm, starting with `+1`. -/
theorem logPoly_eq_sum_range (c : ℕ) :
    logPoly c = ∑ j ∈ range c, ((-1 : ℚ) ^ (j + 2) / (j + 1 : ℚ)) •
      truncatedExpProductSubOne c ^ (j + 1) := by
  simp [logPoly_def]

/-- Index the finite logarithm by the positive powers from `1` through `c`. -/
theorem logPoly_eq_sum_Icc (c : ℕ) :
    logPoly c = ∑ j ∈ Icc 1 c, ((-1 : ℚ) ^ (j + 1) / j) • truncatedExpProductSubOne c ^ j := by
  rw [sum_Icc_one_eq_sum_range, logPoly_eq_sum_range]
  simp only [Nat.cast_add, Nat.cast_one]

/-- At cutoff zero the logarithm is the empty sum. -/
@[simp]
theorem logPoly_zero : logPoly 0 = 0 := by
  simp [logPoly_eq_sum_range]

/-- At cutoff one the logarithm retains just the product minus one. -/
@[simp]
theorem logPoly_one : logPoly 1 = truncatedExpProductSubOne 1 := by
  simp [logPoly_eq_sum_range]

/-- Reducing the finite logarithm modulo the `(c + 1)`-st augmentation power gives the
image of the universal BCH element of class `c`. -/
@[simp↓]
theorem mk_logPoly (c : ℕ) :
    Ideal.Quotient.mk (J ^ (c + 1)) (logPoly c) =
      lowerCentralQuotientι ℚ 𝔣 c (bchElement c) := by
  have hp := Ideal.Quotient.mk_pow_eq_zero_of_mem
    (truncatedExpProductSubOne_mem_augmentation c) (c + 1)
  rw [mk_truncatedExpProductSubOne] at hp
  rw [lowerCentralQuotientι_bchElement, IsNilpotent.log_eq_sum hp, sum_range_succ']
  simp [logPoly_eq_sum_range, map_rat_smul]

end LogPoly

/-! ## Homogeneous terms -/

open _root_.DirectSum Finset

local notation "ℒ" => homogeneousSubmodule ℚ (Fin 2)
local notation "C" => LieModule.lowerCentralSeries ℚ 𝔣 𝔣

/-- The degree-`n` term of the formal Baker–Campbell–Hausdorff series on two free generators
over `ℚ`. It is the word-length-`n` part of any representative of `bchElement c` with `n ≤ c`
(see `decompose_eq_bchTerm`). -/
noncomputable def bchTerm (n : ℕ) : ℒ n :=
  decompose ℒ (Quotient.out (bchElement n)) n

/-- Every representative of `bchElement c` gives the same term in degree `n ≤ c`. -/
theorem decompose_eq_bchTerm {c n : ℕ} {z : 𝔣}
    (hz : (LieSubmodule.Quotient.mk z : 𝔣 ⧸ C c) = bchElement c) (hn : n ≤ c) :
    decompose ℒ z n = bchTerm n := by
  have h : (LieSubmodule.Quotient.mk z : 𝔣 ⧸ C n) = bchElement n := by
    rw [← LieIdeal.factor_apply (LieModule.antitone_lowerCentralSeries ℚ 𝔣 𝔣 hn),
      hz, factor_bchElement hn]
  rw [bchTerm]
  exact (mk_eq_mk_iff_forall_decompose_eq ℚ).mp
    (h.trans (Submodule.Quotient.mk_out (bchElement n)).symm) n le_rfl

/-- The formal Baker–Campbell–Hausdorff series has no constant term. -/
@[simp]
theorem bchTerm_zero : bchTerm 0 = 0 := by
  apply Subtype.ext
  simpa only [homogeneousSubmodule_zero, Submodule.mem_bot, Submodule.coe_zero] using
    (bchTerm 0).property

/-- The linear term of the formal Baker–Campbell–Hausdorff series is the sum of the two
free generators. -/
@[simp]
theorem coe_bchTerm_one : (bchTerm 1 : 𝔣) = X + Y := by
  rw [← decompose_eq_bchTerm bchElement_one.symm le_rfl]
  exact DirectSum.decompose_of_mem_same ℒ (add_mem (of_mem_homogeneousSubmodule_one ℚ 0)
    (of_mem_homogeneousSubmodule_one ℚ 1))

open SetLike.GradedBracket (bracket_mem)

-- In a representative split into a lower part and a homogeneous top term,
-- only the latter contributes in degree n.
private theorem coe_bchTerm_eq_of_add {n : ℕ} {a b : 𝔣}
    (h : bchElement n = LieSubmodule.Quotient.mk (a + b))
    (ha : decompose ℒ a n = 0) (hb : b ∈ ℒ n) :
    (bchTerm n : 𝔣) = b := by
  rw [← decompose_eq_bchTerm h.symm le_rfl, decompose_add, DirectSum.add_apply, ha, zero_add,
    decompose_of_mem_same ℒ hb]

/-- The quadratic BCH term is half the bracket of the free generators. -/
@[simp]
theorem coe_bchTerm_two : (bchTerm 2 : 𝔣) = (1 / 2 : ℚ) • ⁅X, Y⁆ := by
  apply coe_bchTerm_eq_of_add bchElement_two
  · rw [← coe_bchTerm_one]
    exact decompose_apply_of_mem_ne ℒ (bchTerm 1).property (by decide)
  · exact Submodule.smul_mem _ _ (bracket_mem (of_mem_homogeneousSubmodule_one ℚ 0)
      (of_mem_homogeneousSubmodule_one ℚ 1))

/-- The cubic BCH term is the sum of the two repeated brackets of the generators
divided by twelve. -/
@[simp]
theorem coe_bchTerm_three :
    (bchTerm 3 : 𝔣) = (1 / 12 : ℚ) • (⁅X, ⁅X, Y⁆⁆ + ⁅Y, ⁅Y, X⁆⁆) := by
  apply coe_bchTerm_eq_of_add bchElement_three
  · rw [← coe_bchTerm_one, ← coe_bchTerm_two]
    simp only [decompose_add, DirectSum.add_apply,
      decompose_apply_of_mem_ne ℒ (bchTerm 1).property (by decide : 1 ≠ 3),
      decompose_apply_of_mem_ne ℒ (bchTerm 2).property (by decide : 2 ≠ 3), zero_add]
  · have hx := of_mem_homogeneousSubmodule_one ℚ (0 : Fin 2)
    have hy := of_mem_homogeneousSubmodule_one ℚ (1 : Fin 2)
    exact Submodule.smul_mem _ _
      (add_mem (bracket_mem hx (bracket_mem hx hy)) (bracket_mem hy (bracket_mem hy hx)))

/-- Summing the homogeneous BCH terms through degree `c` recovers the
universal BCH element in the free nilpotent Lie algebra of class at most `c`. -/
@[simp]
theorem mk_sum_range_bchTerm (c : ℕ) :
    (LieSubmodule.Quotient.mk (∑ n ∈ range (c + 1), (bchTerm n : 𝔣)) : 𝔣 ⧸ C c) =
      bchElement c := by
  let z := Quotient.out (bchElement c)
  have hz : (LieSubmodule.Quotient.mk z : 𝔣 ⧸ C c) = bchElement c :=
    Submodule.Quotient.mk_out (bchElement c)
  rw [← hz, mk_eq_mk_iff_forall_decompose_eq]
  intro n hn
  simp only [decompose_eq_bchTerm hz hn, decompose_sum, decompose_coe, DirectSum.sum_apply,
    DirectSum.of_apply, sum_dite_eq', ite_eq_left (mem_range_succ_iff.mpr hn)]

end TauCeti.FreeLieAlgebra
