/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Units.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.JucysMurphy.Basic
public import TauCeti.Combinatorics.Young.Addable
public import TauCeti.QuantumGroups.QuantumInteger.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.LinearCombination

/-!
# Additive quantum contents

The additive content `[c]_Q` is the Laurent polynomial extending
`(Q ^ c - 1) / (Q - 1)` to `Q = 1`, where its value is the ordinary integer
content `c`. Negative contents use negative powers of `Q`. These are the scalar
values associated with the rescaled Jucys–Murphy elements, in the convention
`g_i = q T_i` and `Q = q²`.

The ring-valued `unitAdditiveContent Q c` gives `[c]_Q` over every ring
at a unit `Q`, without division by `Q - 1`. It commutes with coefficient change
(`map_unitAdditiveContent`) and agrees with `additiveContent` over fields
(`unitAdditiveContent_eq_additiveContent`).

For positive real `Q`, additive contents are strictly increasing in `c`, including
at `Q = 1`. Consequently they separate the addable boxes of each fixed Young
diagram, and the inverse differences used in Lagrange interpolation are continuous
on the entire positive half-line. This supplies the scalar denominators for
continuous path projectors without dividing by `Q - 1`. No tableau eigenvalue
theorem is assumed or asserted here. The one-row and one-column values are
identified with the existing scalar characters of the actual Hecke algebra.

## References

* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

/-- The additive quantum content at a unit parameter, over any ring.
Finite geometric sums give `[c]_Q` without division by `Q - 1`, including at `Q = 1`. -/
def unitAdditiveContent {R : Type*} [Ring R] (Q : Rˣ) : ℤ → R
  | .ofNat n => ∑ i ∈ Finset.range n, (Q : R) ^ i
  | .negSucc n => -∑ i ∈ Finset.range (n + 1), (↑Q⁻¹ : R) ^ (i + 1)

/-- A nonnegative unit-parameter content is a geometric sum. -/
@[simp]
theorem unitAdditiveContent_natCast {R : Type*} [Ring R] (Q : Rˣ) (n : ℕ) :
    unitAdditiveContent Q (n : ℤ) = ∑ i ∈ Finset.range n, (Q : R) ^ i := (rfl)

/-- A negative unit-parameter content is a negative sum of inverse powers. -/
theorem unitAdditiveContent_neg_natCast {R : Type*} [Ring R] (Q : Rˣ) (n : ℕ) :
    unitAdditiveContent Q (-(n : ℤ)) = -∑ i ∈ Finset.range n, (↑Q⁻¹ : R) ^ (i + 1) := by
  cases n with
  | zero => simp [unitAdditiveContent]
  | succ n => rfl

/-- The content zero has value zero at every unit parameter. -/
@[simp]
theorem unitAdditiveContent_zero {R : Type*} [Ring R] (Q : Rˣ) :
    unitAdditiveContent Q 0 = 0 := by
  simp [unitAdditiveContent]

/-- The content one has value one at every unit parameter. -/
@[simp]
theorem unitAdditiveContent_one_right {R : Type*} [Ring R] (Q : Rˣ) :
    unitAdditiveContent Q 1 = 1 := by
  simp [unitAdditiveContent]

/-- At the unit parameter one, additive content is the ordinary integer content. -/
@[simp]
theorem unitAdditiveContent_one {R : Type*} [Ring R] (c : ℤ) :
    unitAdditiveContent (1 : Rˣ) c = c := by
  cases c <;> simp [unitAdditiveContent, Int.cast_negSucc]

/-- Consecutive contents at a unit parameter differ by the corresponding power of the unit. -/
theorem unitAdditiveContent_add_one {R : Type*} [Ring R] (Q : Rˣ) (c : ℤ) :
    unitAdditiveContent Q (c + 1) = unitAdditiveContent Q c + ↑(Q ^ c) := by
  cases c with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, ← Int.natCast_add_one, unitAdditiveContent_natCast,
      Finset.sum_range_succ, unitAdditiveContent_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
  | negSucc n =>
    rw [show Int.negSucc n + 1 = -(n : ℤ) by omega, unitAdditiveContent_neg_natCast,
      unitAdditiveContent, Finset.sum_range_succ, zpow_negSucc, ← inv_pow,
      Units.val_pow_eq_pow_val]
    abel

/-- The additive content of a sum at a unit parameter, without dividing by `Q - 1`. -/
theorem unitAdditiveContent_add {R : Type*} [Ring R] (Q : Rˣ) (a b : ℤ) :
    unitAdditiveContent Q (a + b) =
      unitAdditiveContent Q a + ↑(Q ^ a) * unitAdditiveContent Q b := by
  induction b using Int.induction_on with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, unitAdditiveContent_add_one, ih, unitAdditiveContent_add_one,
      zpow_add, Units.val_mul, mul_add, add_assoc]
  | pred b ih =>
    apply add_right_cancel (b := ((Q ^ (a + (-(b : ℤ) - 1)) : Rˣ) : R))
    rw [← unitAdditiveContent_add_one, add_assoc, sub_add_cancel, ih, zpow_add,
      Units.val_mul, add_assoc, ← mul_add, ← unitAdditiveContent_add_one, sub_add_cancel]

/-- Unequal contents less than `n` apart have unit difference whenever all positive quantum
integers strictly below `n` are units. -/
theorem isUnit_sub_unitAdditiveContent {R : Type*} [Ring R] (Q : Rˣ) {n : ℕ}
    (hn : ∀ d : ℕ, 0 < d → d < n → IsUnit (unitAdditiveContent Q d))
    {x y : ℤ} (hxy : |x - y| < n) (hne : x ≠ y) :
    IsUnit (unitAdditiveContent Q x - unitAdditiveContent Q y) := by
  have aux (a b : ℤ) (hab : b < a) (h : a - b < n) :
      IsUnit (unitAdditiveContent Q a - unitAdditiveContent Q b) := by
    have hu := hn (a - b).toNat (by omega) (by omega)
    rw [Int.toNat_of_nonneg (by omega)] at hu
    have hadd := unitAdditiveContent_add Q b (a - b)
    rw [add_sub_cancel] at hadd
    rw [hadd, add_sub_cancel_left]
    exact (Q ^ b).isUnit.mul hu
  rw [abs_lt] at hxy
  rcases hne.lt_or_gt with h | h
  · rw [← neg_sub]
    exact (aux y x h (by omega)).neg
  · exact aux x y h (by omega)

/-- The Laurent-polynomial identity relating unit-parameter additive and multiplicative
contents, without division by the parameter minus one. -/
theorem sub_one_mul_unitAdditiveContent {R : Type*} [Ring R] (Q : Rˣ) (c : ℤ) :
    ((Q : R) - 1) * unitAdditiveContent Q c = ((Q ^ c : Rˣ) : R) - 1 := by
  cases c with
  | ofNat n =>
    simpa only [unitAdditiveContent, Int.ofNat_eq_natCast, zpow_natCast,
      Units.val_pow_eq_pow_val] using mul_geom_sum (Q : R) n
  | negSucc n =>
    simp only [unitAdditiveContent, zpow_negSucc]
    rw [← inv_pow, Units.val_pow_eq_pow_val]
    simp_rw [pow_succ' (↑Q⁻¹ : R)]
    rw [← Finset.mul_sum, mul_neg]
    have h : -((Q : R) - 1) * (↑Q⁻¹ : R) = (↑Q⁻¹ : R) - 1 := by
      rw [neg_mul, sub_mul, Units.mul_inv, one_mul, neg_sub]
    rw [← mul_assoc, ← neg_mul, ← neg_mul, h, mul_geom_sum, pow_succ']

/-- Additive content at a unit parameter commutes with change of coefficients. -/
@[simp]
theorem map_unitAdditiveContent {R S G : Type*} [Ring R] [Ring S]
    [FunLike G R S] [RingHomClass G R S] (g : G) (Q : Rˣ) (c : ℤ) :
    g (unitAdditiveContent Q c) = unitAdditiveContent (Units.map (g : R →* S) Q) c := by
  cases c <;> simp [unitAdditiveContent, map_sum]

/-- A coefficient map sending a unit to another unit preserves their additive contents. -/
theorem map_unitAdditiveContent_of_eq {R S G : Type*} [Ring R] [Ring S]
    [FunLike G R S] [RingHomClass G R S] {g : G} {u : Rˣ} {v : Sˣ}
    (h : g u = v) (c : ℤ) :
    g (unitAdditiveContent u c) = unitAdditiveContent v c := by
  rw [map_unitAdditiveContent, Units.map_eq_of_val_eq h]

variable {R : Type*} [Field R]

/-- The additive quantum content `[c]_Q`, defined by finite geometric sums so
that it is regular at `Q = 1`. The parameter must be nonzero when negative
contents are used. -/
def additiveContent (Q : R) : ℤ → R
  | .ofNat n => ∑ i ∈ Finset.range n, Q ^ i
  | .negSucc n => -∑ i ∈ Finset.range (n + 1), (Q⁻¹) ^ (i + 1)

/-- Additive quantum content commutes with homomorphisms of fields, including at parameter one. -/
@[simp]
theorem map_additiveContent {S F : Type*} [Field S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (Q : R) (c : ℤ) :
    f (additiveContent Q c) = additiveContent (f Q) c := by
  cases c <;> simp [additiveContent, map_sum]

/-- Over a field, the unit-parameter content agrees with the scalar-parameter content. -/
@[simp]
theorem unitAdditiveContent_eq_additiveContent (Q : Rˣ) (c : ℤ) :
    unitAdditiveContent Q c = additiveContent (Q : R) c := by
  cases c <;> simp [unitAdditiveContent, additiveContent, Units.val_inv_eq_inv_val]

/-- A nonnegative additive content is a geometric sum. -/
theorem additiveContent_natCast (Q : R) (n : ℕ) :
    additiveContent Q (n : ℤ) = ∑ i ∈ Finset.range n, Q ^ i := (rfl)

/-- A negative additive content is a negative geometric sum of inverse powers. -/
theorem additiveContent_neg_natCast (Q : R) (n : ℕ) :
    additiveContent Q (-(n : ℤ)) = -∑ i ∈ Finset.range n, (Q⁻¹) ^ (i + 1) := by
  cases n with
  | zero => simp [additiveContent]
  | succ n => rfl

/-- The content zero has value zero. -/
@[simp]
theorem additiveContent_zero (Q : R) : additiveContent Q 0 = 0 := by
  simp [additiveContent]

/-- A content with nonzero additive content is nonzero. -/
theorem ne_zero_of_additiveContent_ne_zero {Q : R} {c : ℤ} (h : additiveContent Q c ≠ 0) :
    c ≠ 0 := by
  rintro rfl
  exact h (additiveContent_zero Q)

/-- The content one has value one. -/
@[simp]
theorem additiveContent_one_right (Q : R) : additiveContent Q 1 = 1 := by
  simpa using additiveContent_natCast Q 1

/-- If the quantum integer `[2]_Q` at `Q = q ^ 2` is nonzero, then so is `q + q⁻¹`, since
`[2]_Q = 1 + q ^ 2 = q * (q + q⁻¹)`. -/
theorem val_add_val_inv_ne_zero_of_additiveContent_two_ne_zero {q : Rˣ}
    (h : additiveContent ((q : R) ^ 2) 2 ≠ 0) : (q : R) + ↑q⁻¹ ≠ 0 := by
  intro h0
  apply h
  rw [← Nat.cast_ofNat (R := ℤ) (n := 2), additiveContent_natCast, Finset.sum_range_succ,
    Finset.sum_range_one]
  have hq : (q : R) * ↑q⁻¹ = 1 := q.mul_inv
  linear_combination (q : R) * h0 - hq

/-- At `Q = 1` the additive content is the ordinary integer content. -/
@[simp]
theorem additiveContent_one (c : ℤ) : additiveContent (1 : R) c = c := by
  cases c <;> simp [additiveContent, Int.cast_negSucc]

/-- At `Q = 1` the split-semisimplicity criterion `[d]_Q ≠ 0`, `0 < d ≤ n`, is implied by
`n!` being nonzero. -/
theorem additiveContent_ne_zero_of_factorial_ne_zero {Q : R} (hQ : Q = 1) {n : ℕ}
    (hn : (n.factorial : R) ≠ 0) : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent Q d ≠ 0 := by
  intro d hd hdn h
  rw [hQ, additiveContent_one, Int.cast_natCast] at h
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hd hdn
  exact hn (by rw [hc, Nat.cast_mul, h, zero_mul])

/-- At a group-algebra parameter `q = q⁻¹` in characteristic zero, a positive natural number
has nonzero additive content at `q ^ 2`: there `q ^ 2 = 1`, and the additive content of `d` is
`d`. -/
theorem additiveContent_sq_natCast_ne_zero_of_eq_inv [CharZero R] {q : Rˣ} (hq : q = q⁻¹)
    {d : ℕ} (hd : 0 < d) : additiveContent ((q : R) ^ 2) d ≠ 0 := by
  have h1 : (q : R) ^ 2 = 1 := by
    rw [sq]
    nth_rewrite 2 [hq]
    exact q.mul_inv
  simpa [h1, additiveContent_one] using hd.ne'

/-- At a group-algebra parameter `q = q⁻¹` in characteristic zero, the split-semisimplicity
criterion `[d]_(q ^ 2) ≠ 0`, `0 < d ≤ m`, holds. -/
theorem additiveContent_sq_ne_zero_of_eq_inv [CharZero R] {q : Rˣ} (hq : q = q⁻¹) {m : ℕ} :
    ∀ d : ℕ, 0 < d → d ≤ m → additiveContent ((q : R) ^ 2) d ≠ 0 :=
  fun _ hd _ => additiveContent_sq_natCast_ne_zero_of_eq_inv hq hd

/-- At `Q = 1` the split-semisimplicity criterion `[d]_Q ≠ 0`, `0 < d ≤ n`, implies that `n!` is
nonzero. -/
theorem factorial_ne_zero_of_additiveContent_ne_zero {Q : R} (hQ : Q = 1) {n : ℕ}
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent Q d ≠ 0) : (n.factorial : R) ≠ 0 := by
  rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
  refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
  have h := hn (i + 1) i.succ_pos (Finset.mem_range.mp hi)
  rwa [hQ, additiveContent_one, Int.cast_natCast] at h

/-- Consecutive additive contents differ by `Q ^ c`. This identity also holds
at `Q = 1`, unlike a computation using division by `Q - 1`. -/
theorem additiveContent_add_one (Q : R) (c : ℤ) :
    additiveContent Q (c + 1) = additiveContent Q c + Q ^ c := by
  by_cases hQ : Q = 0
  · subst Q
    cases c with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, ← Int.natCast_add_one, additiveContent_natCast,
        Finset.sum_range_succ, additiveContent_natCast, zpow_natCast]
    | negSucc n =>
      rw [show Int.negSucc n + 1 = -(n : ℤ) by omega, additiveContent_neg_natCast]
      simp [additiveContent, zpow_negSucc]
  · simpa only [unitAdditiveContent_eq_additiveContent, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      using unitAdditiveContent_add_one (Units.mk0 Q hQ) c

/-- The Laurent-polynomial identity relating additive and multiplicative contents. -/
theorem sub_one_mul_additiveContent {Q : R} (hQ : Q ≠ 0) (c : ℤ) :
    (Q - 1) * additiveContent Q c = Q ^ c - 1 := by
  induction c using Int.induction_on with
  | zero => simp
  | succ c ih =>
    rw [additiveContent_add_one, mul_add, ih, zpow_add₀ hQ]
    simp only [zpow_one]
    ring
  | pred c ih =>
    have hrec := additiveContent_add_one Q (-(c : ℤ) - 1)
    have hpow : Q ^ (-(c : ℤ)) = Q ^ (-(c : ℤ) - 1) * Q := by
      rw [← zpow_add_one₀ hQ, sub_add_cancel]
    rw [sub_add_cancel] at hrec
    rw [hrec, mul_add, hpow] at ih
    linear_combination ih

/-- Positive additive contents do not vanish at a generic quantum parameter. In particular,
this supplies the separation hypothesis for the seminormal construction at every rank. -/
theorem additiveContent_ne_zero_of_isGenericQuantumParameter {Q : R}
    (hQ : IsGenericQuantumParameter Q) {d : ℕ} (hd : 0 < d) :
    additiveContent Q d ≠ 0 := by
  intro hz
  have h := sub_one_mul_additiveContent hQ.ne_zero (d : ℤ)
  rw [hz, mul_zero, zpow_natCast] at h
  exact hQ.pow_ne_one hd (sub_eq_zero.mp h.symm)

/-- The cocycle identity `[a + b]_Q = [a]_Q + Q ^ a * [b]_Q` of additive contents. Like
`additiveContent_add_one`, it holds also at `Q = 1`. -/
theorem additiveContent_add {Q : R} (hQ : Q ≠ 0) (a b : ℤ) :
    additiveContent Q (a + b) = additiveContent Q a + Q ^ a * additiveContent Q b := by
  simpa only [unitAdditiveContent_eq_additiveContent, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    using unitAdditiveContent_add (Units.mk0 Q hQ) a b

/-- Negating the content: `[-c]_Q = -Q ^ (-c) * [c]_Q`. -/
theorem additiveContent_neg {Q : R} (hQ : Q ≠ 0) (c : ℤ) :
    additiveContent Q (-c) = -(Q ^ (-c) * additiveContent Q c) := by
  have h := additiveContent_add hQ (-c) c
  rw [neg_add_cancel, additiveContent_zero] at h
  linear_combination -h

/-- A content and its negative vanish together. -/
theorem additiveContent_neg_eq_zero_iff {Q : R} (hQ : Q ≠ 0) (c : ℤ) :
    additiveContent Q (-c) = 0 ↔ additiveContent Q c = 0 := by
  rw [additiveContent_neg hQ, neg_eq_zero, mul_eq_zero, or_iff_right (zpow_ne_zero _ hQ)]

/-- Additive contents separate contents less than `n` apart as soon as the `Q`-integers
`[d]_Q`, `0 < d < n`, are nonzero: `[x]_Q - [y]_Q = Q ^ y [x - y]_Q`. -/
theorem additiveContent_inj {Q : R} (hQ : Q ≠ 0) {n : ℕ}
    (hn : ∀ d : ℕ, 0 < d → d < n → additiveContent Q d ≠ 0) {x y : ℤ} (hxy : |x - y| < n) :
    additiveContent Q x = additiveContent Q y ↔ x = y := by
  refine ⟨fun h => ?_, congrArg _⟩
  by_contra hne
  have hu := isUnit_sub_unitAdditiveContent (Units.mk0 Q hQ) (n := n)
    (fun d hd hdn ↦ by simpa using hn d hd hdn) hxy hne
  simpa [h] using hu.ne_zero

/-- Away from `Q = 1`, the additive content is the usual quotient. -/
theorem additiveContent_eq_div {Q : R} (hQ : Q ≠ 0) (hQ1 : Q ≠ 1) (c : ℤ) :
    additiveContent Q c = (Q ^ c - 1) / (Q - 1) := by
  apply (eq_div_iff (sub_ne_zero.mpr hQ1)).mpr
  simpa only [mul_comm] using sub_one_mul_additiveContent hQ c

/-- Each additive content varies continuously on the nonzero parameters; in
particular `Q = 1` is not removed from its domain. -/
@[fun_prop]
theorem continuousOn_additiveContent [TopologicalSpace R] [IsTopologicalDivisionRing R]
    (c : ℤ) : ContinuousOn (fun Q : R => additiveContent Q c) {Q | Q ≠ 0} := by
  cases c with
  | ofNat n =>
    exact (continuous_finsetSum _ fun i _ => continuous_id.pow i).continuousOn
  | negSucc n =>
    simp only [additiveContent]
    exact (continuousOn_finsetSum _ fun i _ =>
      (continuousOn_id.inv₀ fun _ h => h).pow (i + 1)).neg

/-- On a positive parameter, additive contents increase strictly with the integer
content. This includes the ordinary symmetric-group parameter `Q = 1`. -/
theorem strictMono_additiveContent [LinearOrder R] [IsStrictOrderedRing R]
    {Q : R} (hQ : 0 < Q) : StrictMono (additiveContent Q) := by
  apply strictMono_int_of_lt_succ
  intro c
  rw [additiveContent_add_one]
  exact lt_add_of_pos_right _ (zpow_pos hQ c)

/-- A positive natural content has nonzero additive content at a positive parameter. -/
theorem additiveContent_natCast_ne_zero_of_pos [LinearOrder R] [IsStrictOrderedRing R]
    {Q : R} (hQ : 0 < Q) {d : ℕ} (hd : 0 < d) : additiveContent Q d ≠ 0 := by
  simpa only [additiveContent_zero] using
    (strictMono_additiveContent hQ (Int.natCast_pos.mpr hd)).ne'

/-- Squares of positive parameters have nonzero additive contents at positive natural indices. -/
theorem additiveContent_sq_ne_zero [LinearOrder R] [IsStrictOrderedRing R]
    {q : R} (hq : 0 < q) {m : ℕ} :
    ∀ d : ℕ, 0 < d → d ≤ m → additiveContent (q ^ 2) d ≠ 0 :=
  fun _ hd _ => additiveContent_natCast_ne_zero_of_pos (sq_pos_of_pos hq) hd

/-- At the image of a positive real parameter in a field, the additive contents in the
seminormal splitting criterion are nonzero. -/
theorem additiveContent_sq_ne_zero_of_pos_real [Algebra ℝ R] {q : Rˣ} {r : ℝˣ}
    (hq : 0 < (r : ℝ)) (h : algebraMap ℝ R r = q) {n : ℕ} :
    ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : R) ^ 2) d ≠ 0 := by
  intro d hd hdn
  simpa only [map_additiveContent, map_pow, h] using
    (map_ne_zero (algebraMap ℝ R)).mpr (additiveContent_sq_ne_zero hq d hd hdn)

/-- The positive-real additive content family is continuous through `Q = 1`. -/
@[fun_prop]
theorem continuousOn_additiveContent_pos (c : ℤ) :
    ContinuousOn (fun Q : ℝ => additiveContent Q c) (Set.Ioi 0) :=
  (continuousOn_additiveContent c).mono fun _ h => ne_of_gt h

end TauCeti.TypeAHeckeAlgebra

namespace YoungDiagram

open TauCeti.TypeAHeckeAlgebra

/-- Additive contents separate the addable cells when the quantum integers through
`μ.card + 1` are nonzero. -/
theorem injOn_additiveContent_cellContent_of_forall_ne_zero (μ : YoungDiagram)
    {R : Type*} [Field R] {Q : R} (hQ : Q ≠ 0)
    (hQint : ∀ d : ℕ, 0 < d → d ≤ μ.card + 1 → additiveContent Q d ≠ 0) :
    Set.InjOn (fun c => additiveContent Q (cellContent c)) {c | IsAddable μ c} := by
  intro c hc d hd he
  by_contra hne
  have hbound := (Finset.mem_Icc.mp (hc.natAbs_cellContent_sub_mem hd hne)).2
  have habs : |cellContent c - cellContent d| < ((μ.card + 2 : ℕ) : ℤ) := by
    rw [← Int.natCast_natAbs]
    have hnat : (cellContent c - cellContent d).natAbs < μ.card + 2 := by omega
    exact_mod_cast hnat
  exact hne (μ.injOn_cellContent hc hd
    ((additiveContent_inj hQ (fun e he' he'' => hQint e he' (by omega)) habs).mp he))

/-- Additive contents separate the addable cells of a fixed diagram at every
positive parameter, including `Q = 1`. No bound on the diagram size is needed. -/
theorem injOn_additiveContent_cellContent (μ : YoungDiagram) {R : Type*} [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] {Q : R} (hQ : 0 < Q) :
    Set.InjOn (fun c => additiveContent Q (cellContent c)) {c | IsAddable μ c} :=
  (strictMono_additiveContent hQ).injective.comp_injOn μ.injOn_cellContent

/-- The inverse content differences appearing in one-box Lagrange interpolation
are continuous across the entire positive-real parameter family, including at `1`. -/
@[fun_prop]
theorem continuousOn_inv_sub_additiveContent_cellContent {μ : YoungDiagram}
    {c d : ℕ × ℕ} (hc : IsAddable μ c) (hd : IsAddable μ d) (hne : c ≠ d) :
    ContinuousOn (fun Q : ℝ =>
      (additiveContent Q (cellContent c) - additiveContent Q (cellContent d))⁻¹)
      (Set.Ioi 0) := by
  refine ((continuousOn_additiveContent_pos _).sub
    (continuousOn_additiveContent_pos _)).inv₀ ?_
  intro Q hQ
  exact sub_ne_zero.mpr fun h =>
    hne (injOn_additiveContent_cellContent μ hQ hc hd h)

end YoungDiagram

namespace TauCeti.InfiniteTypeAHeckeAlgebra

open TypeAHeckeAlgebra

/-- The one-row scalar character evaluates the additive Jucys–Murphy element
at the additive content of its new box. -/
theorem indexCharacter_additiveJucysMurphy_eq_additiveContent {R : Type*} [Field R]
    (q : Rˣ) (k : ℕ) :
    indexCharacter R q (additiveJucysMurphy q k) = additiveContent ((q : R) ^ 2) (k : ℤ) := by
  rw [indexCharacter_additiveJucysMurphy, additiveContent_natCast]

/-- The one-column scalar character evaluates the additive Jucys–Murphy element
at the negative content of its new box. -/
theorem signCharacter_additiveJucysMurphy_eq_additiveContent {R : Type*} [Field R]
    (q : Rˣ) (k : ℕ) :
    signCharacter R q (additiveJucysMurphy q k) =
      additiveContent ((q : R) ^ 2) (-(k : ℤ)) := by
  simp only [signCharacter_additiveJucysMurphy, additiveContent_neg_natCast,
    inv_pow, Units.val_inv_eq_inv_val]

end TauCeti.InfiniteTypeAHeckeAlgebra
