/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Density
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Unique
import TauCeti.Algebra.CharP.Two
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Invertibility of one minus the square of a random matrix

For a uniform `g × g` matrix `F` over a finite field `K`, `1 - F²` is invertible exactly when
`1 - F` and `1 + F` are both invertible. This is the finite-field test for simultaneous
vanishing of the cokernels of `1 - F` and `1 - F²`. Each translated event has probability
`glDensity K g`. In characteristic two the events coincide, so `oneSubSquareMass K g` decreases
to the positive value `eulerFunction q⁻¹ = ∏_{j ≥ 1} (1 - q⁻ʲ)`, where `q = Nat.card K`.

The densities use `Nat.card` of the full matrix space as denominator. They are probabilities
over finite rings and vanish in positive dimension over infinite rings.

## Main results

* `oneSubSquareMass_eq_inter` expresses the mass as the density of the intersection of
  the two translated unit groups, even for noncommutative rings.
* `oneSubSquareMass_eq_prod_of_two_eq_zero`, `strictAnti_oneSubSquareMass_of_two_eq_zero` and
  `tendsto_oneSubSquareMass_of_two_eq_zero` give the finite product, strict decrease and limit in
  characteristic two.
* `two_mul_eulerFunction_three_inv_sub_one_le_oneSubSquareMass`: for every finite field `K` and
  every `g`, `oneSubSquareMass K g ≥ 2 * ∏_{j ≥ 1} (1 - 3⁻ʲ) - 1`, which is positive by
  `two_mul_eulerFunction_three_inv_sub_one_pos`. Thus `liminf_oneSubSquareMass_pos` needs
  no convergence assumption. We leave convergence in odd characteristic and the reduction
  from Haar measure over the ℓ-adic integers open here.

## References

Michael Lipnowski and Jacob Tsimerman, *How large is A_g(F_q)?*, Duke Math. J. 167 (2018),
3403–3453, arXiv:1511.02212v1, Example 5.17, pp. 35–36 of the arXiv version: the product at two
and the bound at odd primes. Counting the two translates directly, we extend them respectively to
finite fields of characteristic two and to all finite fields. The comparison at two is added here.
-/

public section

noncomputable section

open Filter Matrix
open scoped Topology

namespace TauCeti

/-- The number of `g × g` matrices `F` over a ring with `1 - F²` invertible, divided by the number
of all `g × g` matrices, both counted by `Nat.card`: the probability that `1 - F²` is invertible
for uniform `F` when the ring is finite. -/
def oneSubSquareMass (R : Type*) [Ring R] (g : ℕ) : ℝ :=
  (Nat.card {F : Matrix (Fin g) (Fin g) R // IsUnit (1 - F ^ 2)} : ℝ) /
    (Nat.card (Matrix (Fin g) (Fin g) R) : ℝ)

/-- `oneSubSquareMass R g` is the number of `g × g` matrices `F` with `1 - F²` invertible divided
by the number of `g × g` matrices. -/
theorem oneSubSquareMass_def (R : Type*) [Ring R] (g : ℕ) :
    oneSubSquareMass R g =
      (Nat.card {F : Matrix (Fin g) (Fin g) R // IsUnit (1 - F ^ 2)} : ℝ) /
        (Nat.card (Matrix (Fin g) (Fin g) R) : ℝ) := (rfl)

section Ring

variable (R : Type*) [Ring R]

/-- In dimension zero `oneSubSquareMass R 0 = 1`. -/
@[simp]
theorem oneSubSquareMass_zero : oneSubSquareMass R 0 = 1 := by
  have : Nonempty {F : Matrix (Fin 0) (Fin 0) R // IsUnit (1 - F ^ 2)} :=
    ⟨0, by simp⟩
  simp [oneSubSquareMass_def]

/-- `oneSubSquareMass R g` is nonnegative. -/
theorem oneSubSquareMass_nonneg (g : ℕ) : 0 ≤ oneSubSquareMass R g := by
  rw [oneSubSquareMass_def]
  positivity

/-- `oneSubSquareMass R g` is at most one. -/
theorem oneSubSquareMass_le_one (g : ℕ) : oneSubSquareMass R g ≤ 1 := by
  rw [oneSubSquareMass_def]
  exact Nat.card_div_card_le_one_of_injective _ Subtype.val_injective

/-- `oneSubSquareMass R g` is the number of `g × g` matrices `F` with both `1 + F` and `1 - F`
invertible, divided by the number of all `g × g` matrices. The ring need not be commutative. -/
theorem oneSubSquareMass_eq_inter (g : ℕ) :
    oneSubSquareMass R g =
      (({F : Matrix (Fin g) (Fin g) R | IsUnit (1 + F)} ∩
        {F | IsUnit (1 - F)}).ncard : ℝ) / (Nat.card (Matrix (Fin g) (Fin g) R) : ℝ) := by
  have heq : {F : Matrix (Fin g) (Fin g) R | IsUnit (1 - F ^ 2)} =
      {F | IsUnit (1 + F)} ∩ {F | IsUnit (1 - F)} := by
    ext F
    have hc : Commute (1 + F) (1 - F) :=
      (Commute.one_right _).sub_right ((Commute.one_left F).add_left (Commute.refl F))
    simpa only [Set.mem_ofPred_eq, Set.mem_inter_iff, ← (Commute.one_left F).sq_sub_sq,
      one_pow] using hc.isUnit_mul_iff
  rw [oneSubSquareMass_def, ← Set.ncard_ofPred, heq]

/-- Over every ring `R`, `oneSubSquareMass R g` is at least `2 * glDensity R g - 1`. For finite
`R` the mass is the probability that `1 - F²` is invertible for uniform `F`. -/
theorem two_mul_glDensity_sub_one_le_oneSubSquareMass (g : ℕ) :
    2 * glDensity R g - 1 ≤ oneSubSquareMass R g := by
  have hsum := congrArg₂ (· + ·) (ncard_isUnit_div_eq_glDensity R g (.addLeft 1))
    (ncard_isUnit_div_eq_glDensity R g (.subLeft 1))
  simp only [Equiv.coe_addLeft, Equiv.subLeft_apply] at hsum
  rw [oneSubSquareMass_eq_inter, two_mul, ← hsum]
  by_cases h : Nat.card (Matrix (Fin g) (Fin g) R) = 0
  · simp [h]
  have : Finite (Matrix (Fin g) (Fin g) R) := Nat.finite_of_card_ne_zero h
  rw [sub_le_iff_le_add, ← add_div, div_add_one (by positivity),
    div_le_div_iff_of_pos_right (by positivity)]
  let s := {F : Matrix (Fin g) (Fin g) R | IsUnit (1 + F)}
  let t := {F : Matrix (Fin g) (Fin g) R | IsUnit (1 - F)}
  exact_mod_cast (Set.ncard_inter_add_ncard_union s t).symm.trans_le
    (Nat.add_le_add_left (s ∪ t).ncard_le_card _)

/-- If `2 = 0` in `R`, then `oneSubSquareMass R g = glDensity R g` for every `g`. -/
theorem oneSubSquareMass_eq_glDensity_of_two_eq_zero (h : (2 : R) = 0) :
    oneSubSquareMass R = glDensity R := by
  funext g
  have hneg (F : Matrix (Fin g) (Fin g) R) : -F = F := by
    rw [neg_eq_iff_add_eq_zero, ← two_smul R, h, zero_smul]
  rw [oneSubSquareMass_eq_inter]
  simp only [sub_eq_add_neg, hneg, Set.inter_self]
  simpa only [Equiv.coe_addLeft] using ncard_isUnit_div_eq_glDensity R g (.addLeft 1)

end Ring

/-- Over a division ring `K` with `2 ≠ 0`, `oneSubSquareMass K 1 = (|K| - 2) / |K|`: in dimension
one exactly the matrices `1` and `-1` are excluded. -/
theorem oneSubSquareMass_one_of_two_ne_zero (K : Type*) [DivisionRing K] (h : (2 : K) ≠ 0) :
    oneSubSquareMass K 1 = ((Nat.card K - 2 : ℕ) : ℝ) / Nat.card K := by
  let e : Matrix (Fin 1) (Fin 1) K ≃+* K := Matrix.uniqueRingEquiv
  have heq : {F : Matrix (Fin 1) (Fin 1) K | IsUnit (1 - F ^ 2)} =
      e ⁻¹' ({1, -1} : Set K)ᶜ := by
    ext F
    rw [Set.mem_ofPred_eq, ← MulEquiv.isUnit_map e, map_sub, map_one, map_pow]
    simp [isUnit_iff_ne_zero, sub_eq_zero, eq_comm (a := (1 : K)), sq_eq_one_iff]
  rw [oneSubSquareMass_def, ← Set.ncard_ofPred, heq, e.bijective.bijOn_preimage.ncard_eq,
    Set.ncard_compl _ ((Set.finite_singleton _).insert _),
    Set.ncard_pair (one_ne_neg_one_of_two_ne_zero h), Matrix.card_matrix]
  simp

section Field

variable (K : Type*) [Field K] [Finite K]

/-- Over a finite field with `q` elements and characteristic two, the probability that `1 - F²` is
invertible for a `g × g` matrix `F` is `∏_{j=1}^{g} (1 - q⁻ʲ)`. -/
theorem oneSubSquareMass_eq_prod_of_two_eq_zero (h : (2 : K) = 0) (g : ℕ) :
    oneSubSquareMass K g =
      ∏ i ∈ Finset.range g, (1 - (Nat.card K : ℝ)⁻¹ ^ (i + 1)) := by
  rw [oneSubSquareMass_eq_glDensity_of_two_eq_zero K h, glDensity_eq_qPochhammer, qPochhammer_self]

/-- Over a finite field of characteristic two, the probability that `1 - F²` is invertible
strictly decreases with the dimension. -/
theorem strictAnti_oneSubSquareMass_of_two_eq_zero (h : (2 : K) = 0) :
    StrictAnti (oneSubSquareMass K) := by
  rw [oneSubSquareMass_eq_glDensity_of_two_eq_zero K h]
  exact strictAnti_glDensity K

/-- Over a finite field with `q` elements and characteristic two, the probability that `1 - F²` is
invertible tends to `eulerFunction q⁻¹ = ∏_{j ≥ 1} (1 - q⁻ʲ)` as the dimension tends to
infinity. -/
theorem tendsto_oneSubSquareMass_of_two_eq_zero (h : (2 : K) = 0) :
    Tendsto (oneSubSquareMass K) atTop (𝓝 (eulerFunction (Nat.card K : ℝ)⁻¹)) := by
  rw [oneSubSquareMass_eq_glDensity_of_two_eq_zero K h]
  exact tendsto_glDensity K

/-- Over a finite field with `q` elements, the probability that `1 - F²` is invertible is at least
`2 * eulerFunction q⁻¹ - 1` in every dimension. -/
theorem two_mul_eulerFunction_sub_one_le_oneSubSquareMass (g : ℕ) :
    2 * eulerFunction (Nat.card K : ℝ)⁻¹ - 1 ≤ oneSubSquareMass K g := by
  refine le_trans ?_ (two_mul_glDensity_sub_one_le_oneSubSquareMass K g)
  gcongr
  exact eulerFunction_le_glDensity K g

/-- The lower bound `2 * eulerFunction 3⁻¹ - 1 = 2 * ∏_{j ≥ 1} (1 - 3⁻ʲ) - 1` is positive. -/
theorem two_mul_eulerFunction_three_inv_sub_one_pos : 0 < 2 * eulerFunction (3 : ℝ)⁻¹ - 1 := by
  have h := Nat.one_sub_inv_sub_inv_sq_le_eulerFunction_natCast_inv 3
  rw [Nat.cast_ofNat] at h
  linarith

/-- For every finite field `K` and every `g`, a uniform `g × g` matrix `F` has `1 - F²` invertible
with probability at least `2 * eulerFunction 3⁻¹ - 1 = 2 * ∏_{j ≥ 1} (1 - 3⁻ʲ) - 1`. Lipnowski and
Tsimerman prove this for fields of odd prime order. The comparison over the field with two elements
is an additional step here. -/
theorem two_mul_eulerFunction_three_inv_sub_one_le_oneSubSquareMass (g : ℕ) :
    2 * eulerFunction (3 : ℝ)⁻¹ - 1 ≤ oneSubSquareMass K g := by
  by_cases h : 3 ≤ Nat.card K
  · refine le_trans ?_ (two_mul_eulerFunction_sub_one_le_oneSubSquareMass K g)
    have hle := monotoneOn_eulerFunction_natCast_inv (by simp : 3 ∈ Set.Ici 1)
      (Set.mem_Ici.mpr Finite.one_lt_card.le) h
    simp only [Nat.cast_ofNat] at hle
    gcongr
  -- For q = 2 use the exact probability. Two factors already give a sufficient
  -- upper bound on the product at three.
  have hc : Nat.card K = 2 := by
    have := Finite.one_lt_card (α := K)
    omega
  have h2 : (2 : K) = 0 := by
    let := Fintype.ofFinite K
    rw [← Nat.cast_ofNat, ← hc, Nat.card_eq_fintype_card, Nat.cast_card_eq_zero]
  have h3 : eulerFunction (3 : ℝ)⁻¹ ≤ 16 / 27 := by
    have hle := eulerFunction_le_glDensity (ZMod 3) 2
    rw [glDensity_eq_qPochhammer, Nat.card_zmod, qPochhammer_self, Nat.cast_ofNat] at hle
    refine hle.trans ?_
    norm_num [Finset.prod_range_succ]
  rw [oneSubSquareMass_eq_glDensity_of_two_eq_zero K h2]
  refine le_trans ?_ (eulerFunction_le_glDensity K g)
  rw [hc]
  linarith [Nat.one_sub_inv_sub_inv_sq_le_eulerFunction_natCast_inv 2]

end Field

/-- Over a finite field `K`, the lower limit of `oneSubSquareMass K g` as `g → ∞` is positive. -/
theorem liminf_oneSubSquareMass_pos (K : Type*) [Field K] [Finite K] :
    0 < liminf (oneSubSquareMass K) atTop := by
  have hb : IsBoundedUnder (· ≤ ·) atTop (oneSubSquareMass K) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall (oneSubSquareMass_le_one K))
  exact two_mul_eulerFunction_three_inv_sub_one_pos.trans_le <|
    le_liminf_of_le hb.isCoboundedUnder_ge <|
      Eventually.of_forall (two_mul_eulerFunction_three_inv_sub_one_le_oneSubSquareMass K)

/-- If `oneSubSquareMass K g` tends to `a` as `g → ∞` for a finite field `K`, then `a` is
positive. -/
theorem _root_.Filter.Tendsto.pos_of_oneSubSquareMass {K : Type*} [Field K] [Finite K] {a : ℝ}
    (ha : Tendsto (oneSubSquareMass K) atTop (𝓝 a)) : 0 < a := by
  rw [← ha.liminf_eq]
  exact liminf_oneSubSquareMass_pos K

/-! ## Small prime fields -/

example : oneSubSquareMass (ZMod 2) 1 = 1 / 2 := by
  rw [oneSubSquareMass_eq_prod_of_two_eq_zero _ (by decide), Nat.card_zmod]
  norm_num

example : oneSubSquareMass (ZMod 2) 2 = 3 / 8 := by
  rw [oneSubSquareMass_eq_prod_of_two_eq_zero _ (by decide), Nat.card_zmod]
  norm_num [Finset.prod_range_succ]

example : oneSubSquareMass (ZMod 3) 1 = 1 / 3 := by
  rw [oneSubSquareMass_one_of_two_ne_zero _ (by decide), Nat.card_zmod]
  norm_num

end TauCeti
