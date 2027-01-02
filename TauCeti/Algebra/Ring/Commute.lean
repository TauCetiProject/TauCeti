/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.Group.Semiconj

/-!
# Commutation with homotopy projectors, `1 - a • u`, `1 - a * b` and finite sums

An element of a ring commuting with `u` also commutes with `1 - a • u`, for any scalar `a` acting
compatibly with the multiplication, and an element commuting with `a` and `b` commutes with
`1 - a * b`. For an operator `u`, `1 - a • u` is the operator whose generalised kernel at a zero
`a` of the Fredholm determinant of `u` carries the Riesz projector.
Likewise an element commuting with `u` commutes with `1 - u ^ n`; in particular `u` commutes with
`1 - u ^ n`, the operator whose kernel consists of the points of period `n` of `u`.
Since `1 + x` and `1 - x` commute, `1 - x ^ 2` is a unit exactly when both of them are units.

Each member of a pairwise commuting finite family commutes with the family's sum, so it preserves
the eigenvalue equations of that sum.

The product of two elements which anticommute with `b` commutes with `b`. If `F * F = 1`, the
commutator `F * X - X * F` anticommutes with `F`; an element `γ` anticommuting with `F` turns the
anticommutator `F * X + X * F` into minus the commutator of `F` with `γ * X`; and if `η`
anticommutes with `F`, the anticommutator of `X * η` with `F` is `(F * X - X * F) * η`. These are
the algebraic steps behind the commutator identities of the conditional trace of a Fredholm module.

Powers of an element against an inhomogeneous recurrence: in a semiring, not necessarily
commutative, let `C` commute with `u` and let `Wₖ` satisfy `C W₀ = d₀` and
`C Wₖ₊₁ = dₖ₊₁ + u Wₖ` for `k < h`. If `dⱼ = 0` for `j < h`, then `C ^ (h + 1) W_h = C ^ h d_h`.
For `C = 1 - a • u`, `Wₖ` the values at `a` of the Hasse derivatives of the Fredholm resolvent of
`u` and `dₖ` the corresponding scalar multiples of `1`, this is the identity behind the Riesz
projector at a good zero `a` of order `h` of the Fredholm determinant: one where the order-`h`
Hasse derivative of the determinant at `a` is moreover a unit, so that `C ^ h d_h` can be
normalised to `C ^ h`.

If `a` commutes with `b` and `a * b = 0`, the cross terms of `(a + b) ^ m` vanish, so
`(a + b) ^ m = a ^ m + b ^ m` for `m ≠ 0`. Similarly, if `e` commutes with `a` and `e * b = 0`,
then `e * (a + b) ^ k = e * a ^ k`.

A square-zero differential commutes with any element `e` satisfying a homotopy identity
`d * h + h * d = 1 - e`.

Ring elements `r` and `s` with `r + s = 1` commute, since `s = 1 - r`. Scalar multiples
`g i • 1` of the identity commute pairwise, as for the scalar operators of a Koszul complex.

## Main results

* `TauCeti.commute_of_add_eq_one`: elements `r` and `s` with `r + s = 1` commute.
* `TauCeti.isUnit_one_sub_sq_iff`: `1 - x ^ 2` is a unit iff `1 + x` and `1 - x` are both units.
* `TauCeti.pairwise_commute_smul_one`: scalar multiples `g i • 1` of the identity commute
  pairwise.
* `Commute.of_smul_left` cancels a scalar acting injectively and compatibly with multiplication.
* `Commute.of_mul_eq_one_sub`: if `C * w = 1 - E` and `w * C = 1 - E`, then `Commute C E`.
* `Commute.one_sub_smul_left`, `Commute.one_sub_smul_right`: commutation with `1 - a • u`.
* `Commute.one_sub_mul_left`, `Commute.one_sub_mul_right`: commutation with `1 - a * b`.
* `Commute.one_sub_mul_add_sub`: `1 - a * (b + c - a * b * c) = (1 - a * b) * (1 - a * c)` when `a`
  commutes with `b`.
* `Commute.one_sub_add_sub_mul`: `1 - (b + c - b * c * a) * a = (1 - b * a) * (1 - c * a)` when `a`
  commutes with `c`.
* `Commute.one_sub_pow_left`, `Commute.one_sub_pow_right`: commutation with `1 - u ^ n`.
* `Commute.pow_succ_mul_eq_pow_mul_of_mul_eq`: `C ^ (h + 1) W_h = C ^ h d_h` when `C` commutes
  with `u` and `Wₖ` satisfies the inhomogeneous recurrence `C W₀ = d₀`, `C Wₖ₊₁ = dₖ₊₁ + u Wₖ`
  for `k < h`, with `dⱼ = 0` for `j < h`.
* `Commute.add_pow_eq_pow_add_pow_of_mul_eq_zero`: `(a + b) ^ m = a ^ m + b ^ m` for `m ≠ 0`
  when `a` commutes with `b` and `a * b = 0`.
* `Commute.mul_add_pow_of_mul_eq_zero`: `e * (a + b) ^ k = e * a ^ k` when `e` commutes with `a`
  and `e * b = 0`.
* `TauCeti.commute_of_sq_zero_of_homotopy`: commutation of a square-zero differential with its
  homotopy projector.
* `TauCeti.commute_mul_of_mul_eq_neg_mul`: a product of two elements anticommuting with `b`
  commutes with `b`.
* `TauCeti.mul_mul_sub_mul_eq_neg_of_mul_self_eq_one`: if `F * F = 1`, the commutator
  `F * X - X * F` anticommutes with `F`.
* `TauCeti.mul_mul_add_mul_eq_neg_of_mul_eq_neg_mul`: if `γ` anticommutes with `F`, then
  `γ * (F * X + X * F) = -(F * (γ * X) - γ * X * F)`.
* `TauCeti.mul_mul_add_mul_mul_eq_of_mul_eq_neg_mul`: if `η` anticommutes with `F`, then
  `F * (X * η) + X * η * F = (F * X - X * F) * η`.
* `Finset.sum_smul_smul_eq_smul_smul`: if the sum of a pairwise commuting family scales `x` by
  `μ`, it scales `p a • x` by `μ` for each member `p a`. The vector `p a • x` may be zero.

`Commute.pow_mul_eq_zero_of_recurrence` propagates a zero tail to earlier terms.
`TauCeti.exists_pow_mul_one_sub_pow_eq_zero_of_recurrence` applies it in both directions
to a finitely supported recurrence over a ring.
-/

public section

namespace Commute

/-- Cancelling an injective scalar action preserves commutation. -/
theorem of_smul_left {R A : Type*} [Mul A] [SMul R A] [IsScalarTower R A A]
    [SMulCommClass R A A] {r t : A} {c : R} (h : Commute (c • r) t)
    (hc : IsSMulRegular A c) : Commute r t :=
  hc ((smul_mul_assoc c r t).symm.trans (h.eq.trans (mul_smul_comm c t r)))

/-- If `C * w = 1 - E` and `w * C = 1 - E` in a ring, then `C` commutes with `E`. -/
theorem of_mul_eq_one_sub {A : Type*} [Ring A] {C E w : A}
    (hw : C * w = 1 - E) (hw' : w * C = 1 - E) : Commute C E := by
  simpa only [sub_sub_cancel] using (Commute.one_right C).sub_right (Commute.of_mul_eq hw hw')

section OneSubSmul

variable {R A : Type*} [Ring A] [SMul R A] [IsScalarTower R A A] [SMulCommClass R A A] {u x : A}

/-- An element commuting with `u` commutes with `1 - a • u`, on the left. -/
theorem one_sub_smul_left (h : Commute u x) (a : R) : Commute (1 - a • u) x :=
  (Commute.one_left x).sub_left (h.smul_left a)

/-- An element commuting with `u` commutes with `1 - a • u`, on the right. -/
theorem one_sub_smul_right (h : Commute x u) (a : R) : Commute x (1 - a • u) :=
  (h.symm.one_sub_smul_left a).symm

end OneSubSmul

section OneSubMul

variable {A : Type*} [Ring A] {a b x : A}

/-- An element commuting with `a` and `b` commutes with `1 - a * b`, on the left. -/
theorem one_sub_mul_left (ha : Commute a x) (hb : Commute b x) : Commute (1 - a * b) x :=
  (Commute.one_left x).sub_left (ha.mul_left hb)

/-- An element commuting with `a` and `b` commutes with `1 - a * b`, on the right. -/
theorem one_sub_mul_right (ha : Commute x a) (hb : Commute x b) : Commute x (1 - a * b) :=
  (Commute.one_right x).sub_right (ha.mul_right hb)

/-- If `a` commutes with `b`, then `1 - a * (b + c - a * b * c) = (1 - a * b) * (1 - a * c)`. In
particular the left side is a unit when `1 - a * b` and `1 - a * c` are, which is what the
Dennis–Stein relation D2 needs. -/
theorem one_sub_mul_add_sub (hab : Commute a b) (c : A) :
    1 - a * (b + c - a * b * c) = (1 - a * b) * (1 - a * c) := by
  have h : a * b * (a * c) = a * (a * b * c) := by
    rw [← mul_assoc, mul_assoc a b a, ← hab.eq, mul_assoc a]
  rw [mul_sub, mul_add, sub_mul, one_mul, mul_sub, mul_one, h]
  abel

/-- If `a` commutes with `c`, then `1 - (b + c - b * c * a) * a = (1 - b * a) * (1 - c * a)`. This
is `Commute.one_sub_mul_add_sub` with all products reversed. -/
theorem one_sub_add_sub_mul {c : A} (hac : Commute a c) (b : A) :
    1 - (b + c - b * c * a) * a = (1 - b * a) * (1 - c * a) := by
  have h : b * a * (c * a) = b * c * a * a := by
    rw [mul_assoc b a, hac.left_comm, ← mul_assoc, ← mul_assoc]
  rw [sub_mul, add_mul, mul_sub, mul_one, sub_mul, one_mul, h]
  abel

end OneSubMul

section OneSubPow

variable {A : Type*} [Ring A] {u x : A}

/-- An element commuting with `u` commutes with `1 - u ^ n`, on the left. -/
theorem one_sub_pow_left (h : Commute u x) (n : ℕ) : Commute (1 - u ^ n) x :=
  (Commute.one_left x).sub_left (h.pow_left n)

/-- An element commuting with `u` commutes with `1 - u ^ n`, on the right. -/
theorem one_sub_pow_right (h : Commute x u) (n : ℕ) : Commute x (1 - u ^ n) :=
  (h.symm.one_sub_pow_left n).symm

end OneSubPow

/-- Let `C` commute with `u`, and let `Wₖ` satisfy `C W₀ = d₀` and `C Wₖ₊₁ = dₖ₊₁ + u Wₖ` for
`k < h`. If `dⱼ = 0` for `j < h`, then `C ^ (h + 1) W_h = C ^ h d_h`. -/
theorem pow_succ_mul_eq_pow_mul_of_mul_eq {A : Type*} [Semiring A] {C u : A} {W d : ℕ → A}
    (hu : Commute u C) (h0 : C * W 0 = d 0) {h : ℕ}
    (hsucc : ∀ k < h, C * W (k + 1) = d (k + 1) + u * W k) (hd : ∀ j < h, d j = 0) :
    C ^ (h + 1) * W h = C ^ h * d h := by
  induction h with
  | zero => simpa using h0
  | succ h ih =>
    -- `C ^ (h + 1) W_h = 0` by induction, and `u` commutes past `C ^ (h + 1)`
    have hz : C ^ (h + 1) * W h = 0 := by
      rw [ih (fun k hk ↦ hsucc k (by omega)) fun j hj ↦ hd j (by omega), hd h (by omega),
        mul_zero]
    calc C ^ (h + 1 + 1) * W (h + 1) = C ^ (h + 1) * (d (h + 1) + u * W h) := by
          rw [pow_succ, mul_assoc, hsucc h (by omega)]
      _ = C ^ (h + 1) * d (h + 1) + u * (C ^ (h + 1) * W h) := by
          rw [mul_add, (hu.pow_right (h + 1)).symm.left_comm]
      _ = C ^ (h + 1) * d (h + 1) := by rw [hz, mul_zero, add_zero]

/-- If `a` commutes with `b` and `a * b = 0`, then the cross terms of `(a + b) ^ m` vanish:
`(a + b) ^ m = a ^ m + b ^ m` for `m ≠ 0`. -/
theorem add_pow_eq_pow_add_pow_of_mul_eq_zero {A : Type*} [Semiring A] {a b : A}
    (hc : Commute a b) (h : a * b = 0) {m : ℕ} (hm : m ≠ 0) : (a + b) ^ m = a ^ m + b ^ m := by
  induction m with
  | zero => exact absurd rfl hm
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm'
    · simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm'
      have ha : a ^ (k + 1) * b = 0 := by rw [pow_succ, mul_assoc, h, mul_zero]
      have hb : b ^ (k + 1) * a = 0 := by rw [pow_succ, mul_assoc, ← hc.eq, h, mul_zero]
      rw [pow_succ, ih hm', add_mul, mul_add, mul_add, ha, hb, add_zero, zero_add, ← pow_succ,
        ← pow_succ]

/-- If `e` commutes with `a` and `e * b = 0`, then `e * (a + b) ^ k = e * a ^ k`. For instance,
`ε * (a + ε * b) ^ k = ε * a ^ k` over the dual numbers. -/
theorem mul_add_pow_of_mul_eq_zero {A : Type*} [Semiring A] {e a b : A}
    (ha : Commute e a) (hb : e * b = 0) (k : ℕ) : e * (a + b) ^ k = e * a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc e * (a + b) ^ (k + 1) = (e * a + e * b) * (a + b) ^ k := by
          rw [pow_succ', ← mul_assoc, mul_add]
      _ = a * (e * (a + b) ^ k) := by rw [hb, add_zero, ha.eq, mul_assoc]
      _ = e * a ^ (k + 1) := by rw [ih, ← mul_assoc, ← ha.eq, mul_assoc, ← pow_succ']

/-- Propagate a zero tail back through a homogeneous recurrence with commuting coefficients. -/
theorem pow_mul_eq_zero_of_recurrence {S : Type*} [Ring S] {b c : S}
    (hbc : Commute b c) (γ : ℕ → S) (B : ℕ) (hB : ∀ i, B < i → γ i = 0)
    (hγ : ∀ i, c * γ (i + 1) + b * γ i = 0) (k i : ℕ) (h : B < i + k) :
    b ^ k * γ i = 0 := by
  induction k generalizing i with
  | zero => rw [hB i (by omega), mul_zero]
  | succ k ih =>
    rw [pow_succ, mul_assoc, eq_neg_of_add_eq_zero_right (hγ i), mul_neg, ← mul_assoc,
      (hbc.pow_left k).eq, mul_assoc, ih (i + 1) (by omega), mul_zero, neg_zero]

end Commute

namespace TauCeti

/-- A finitely supported solution of `(1 - b) γᵢ + b γᵢ₋₁ = δᵢ₀` forces
`b ^ N (1 - b) ^ N = 0`. -/
theorem exists_pow_mul_one_sub_pow_eq_zero_of_recurrence {S : Type*} [Ring S] (b : S)
    (γ : ℤ → S) (B : ℕ) (hB : ∀ i : ℤ, B < i.natAbs → γ i = 0)
    (heq : ∀ i, (1 - b) * γ i + b * γ (i - 1) = if i = 0 then 1 else 0) :
    ∃ N ≠ 0, b ^ N * (1 - b) ^ N = 0 := by
  have hcomm : Commute b (1 - b) := (Commute.one_right b).sub_right (Commute.refl b)
  refine ⟨B + 1, Nat.succ_ne_zero B, ?_⟩
  have h0 := heq 0
  rw [ite_eq_left rfl, zero_sub] at h0
  have a1 : b ^ (B + 1) * γ 0 = 0 := by
    simpa using hcomm.pow_mul_eq_zero_of_recurrence (fun i : ℕ => γ i) B
      (fun i hi => hB _ (by omega)) (fun i => by
        simpa [show (i : ℤ) + 1 ≠ 0 by omega] using heq (i + 1)) (B + 1) 0 (by omega)
  have a2 : (1 - b) ^ (B + 1) * γ (-1) = 0 := by
    simpa using hcomm.symm.pow_mul_eq_zero_of_recurrence (fun i : ℕ => γ (-1 - i)) B
      (fun i hi => hB _ (by omega)) (fun i => by
        rw [add_comm, Nat.cast_add, Nat.cast_one, ← sub_sub]
        exact (heq (-1 - i)).trans (ite_eq_right (by omega))) (B + 1) 0 (by omega)
  have c1 : b ^ (B + 1) * (1 - b) ^ (B + 1) * ((1 - b) * γ 0) = 0 := by
    rw [(hcomm.pow_pow _ _).eq, mul_assoc, ← mul_assoc (b ^ (B + 1)), (hcomm.pow_left _).eq,
      mul_assoc (1 - b), a1, mul_zero, mul_zero]
  have c2 : b ^ (B + 1) * (1 - b) ^ (B + 1) * (b * γ (-1)) = 0 := by
    rw [mul_assoc, ← mul_assoc ((1 - b) ^ (B + 1)), (hcomm.symm.pow_left _).eq, mul_assoc b, a2,
      mul_zero, mul_zero]
  calc b ^ (B + 1) * (1 - b) ^ (B + 1)
      = b ^ (B + 1) * (1 - b) ^ (B + 1) * ((1 - b) * γ 0 + b * γ (-1)) := by rw [h0, mul_one]
    _ = 0 := by rw [mul_add, c1, c2, add_zero]

/-- Elements `r` and `s` with `r + s = 1` commute, since `s = 1 - r`. -/
theorem commute_of_add_eq_one {α : Type*} [NonAssocRing α] {r s : α} (h : r + s = 1) :
    Commute r s := by
  rw [eq_sub_of_add_eq' h]
  exact (Commute.one_right _).sub_right (Commute.refl _)

/-- In any ring, `1 - x ^ 2` is a unit exactly when `1 + x` and `1 - x` are both units. -/
theorem isUnit_one_sub_sq_iff {A : Type*} [Ring A] {x : A} :
    IsUnit (1 - x ^ 2) ↔ IsUnit (1 + x) ∧ IsUnit (1 - x) := by
  have h : Commute (1 + x) (1 - x) :=
    (Commute.one_right _).sub_right ((Commute.one_left x).add_left (.refl x))
  rw [← h.isUnit_mul_iff, ← (Commute.one_left x).sq_sub_sq, one_pow]

/-- A square-zero differential commutes with an element satisfying its contracting homotopy
identity. Thus contraction constructions can derive this compatibility rather than requiring
it separately from callers. No idempotence assumption on that element is needed. -/
theorem commute_of_sq_zero_of_homotopy {A : Type*} [Ring A] {d h e : A}
    (hd : d * d = 0) (hdh : d * h + h * d = 1 - e) : Commute d e := by
  have he : e = 1 - (d * h + h * d) := by rw [hdh, sub_sub_cancel]
  have hddh : d * (d * h) = 0 := by
    simpa only [mul_assoc, zero_mul] using congrArg (· * h) hd
  rw [commute_iff_eq, he]
  noncomm_ring [hd, hddh]

/-- If `a` and `w` both anticommute with `b`, then their product `a * w` commutes with `b`. -/
theorem commute_mul_of_mul_eq_neg_mul {A : Type*} [Semigroup A] [HasDistribNeg A] {a w b : A}
    (ha : a * b = -(b * a)) (hw : w * b = -(b * w)) : Commute (a * w) b := by
  rw [commute_iff_eq, mul_assoc, hw, mul_neg, ← mul_assoc, ha, neg_mul, neg_neg, mul_assoc]

/-- If `F * F = 1`, the commutator `F * X - X * F` anticommutes with `F`. -/
theorem mul_mul_sub_mul_eq_neg_of_mul_self_eq_one {A : Type*} [Ring A] {F : A} (hF : F * F = 1)
    (X : A) : F * (F * X - X * F) = -((F * X - X * F) * F) := by
  have h : F * (F * X - X * F) + (F * X - X * F) * F = F * F * X - X * (F * F) := by
    noncomm_ring
  rw [eq_neg_iff_add_eq_zero, h, hF, one_mul, mul_one, sub_self]

/-- If `γ` anticommutes with `F`, then `γ (F X + X F)` is minus the commutator of `F` with
`γ X`. -/
theorem mul_mul_add_mul_eq_neg_of_mul_eq_neg_mul {A : Type*} [Ring A] {F γ : A}
    (hγ : γ * F = -(F * γ)) (X : A) :
    γ * (F * X + X * F) = -(F * (γ * X) - γ * X * F) := by
  calc γ * (F * X + X * F) = γ * F * X + γ * X * F := by noncomm_ring
    _ = -(F * γ) * X + γ * X * F := by rw [hγ]
    _ = _ := by noncomm_ring

/-- If `η` anticommutes with `F`, the anticommutator of `X η` with `F` is `(F X - X F) η`. -/
theorem mul_mul_add_mul_mul_eq_of_mul_eq_neg_mul {A : Type*} [Ring A] {F η : A}
    (hη : F * η = -(η * F)) (X : A) :
    F * (X * η) + X * η * F = (F * X - X * F) * η := by
  have h : η * F = -(F * η) := by rw [hη, neg_neg]
  calc F * (X * η) + X * η * F = F * X * η + X * (η * F) := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

/-- Multiplications by scalars commute with each other. -/
theorem pairwise_commute_smul_one {R ι A : Type*} [MulOneClass A] [SMul R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (g : ι → R) :
    Pairwise fun i j ↦ Commute (g i • (1 : A)) (g j • 1) :=
  fun _ _ _ ↦ (Commute.one_left _).smul_left _

end TauCeti

namespace Finset

/-- If the sum of a pairwise commuting family scales `x` by `μ`, it also scales `p a • x` by `μ`
for each member `p a` of the family, since `p a` commutes with the sum. -/
theorem sum_smul_smul_eq_smul_smul {K A M ι : Type*} [Semiring A] [MulAction A M] [SMul K M]
    [SMulCommClass A K M] (s : Finset ι) (p : ι → A)
    (hcomm : (s : Set ι).Pairwise fun i j => Commute (p i) (p j)) {a : ι} (ha : a ∈ s)
    {x : M} {μ : K} (heigen : (∑ i ∈ s, p i) • x = μ • x) :
    (∑ i ∈ s, p i) • p a • x = μ • p a • x := by
  have hsumcomm : Commute (∑ i ∈ s, p i) (p a) := .sum_left _ _ _ fun i hi =>
    (eq_or_ne i a).elim (fun hia => hia ▸ .refl _) (hcomm hi ha)
  rw [smul_smul, hsumcomm.eq, mul_smul, heigen, smul_comm]

end Finset
