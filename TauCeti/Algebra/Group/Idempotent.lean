/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.Set.Finite.Basic

/-!
# Idempotents

Passing to or from the multiplicative opposite preserves idempotents.

An injective multiplicative map reflects idempotents (`IsIdempotentElem.map_iff`), and a pair of
idempotents is an idempotent of the product (`IsIdempotentElem.prodMk`).
A pair is idempotent exactly when both coordinates are idempotent (`Prod.isIdempotentElem_iff`).

If `b * a = 1` in a monoid, then `a * e * b` is idempotent whenever `e` is. In particular,
conjugating an idempotent by a unit gives an idempotent, as does conjugating by a one-sided
inverse pair such as `1 + N` and `1 - N` for a square-zero element `N` of a ring.

In a semigroup, an element `s` commuting with an idempotent `p` gives the element `s * p` of the
corner `p * M * p` (`IsIdempotentElem.mul_mul_mul_of_commute`), and `p * (s * p) = s * p`
(`IsIdempotentElem.mul_mul_eq_mul_of_commute`). If `m * v = u`, `u * v = v` and `u` commutes with
`v`, then `u` is idempotent (`IsIdempotentElem.of_mul_eq_of_mul_eq`); in a commutative semigroup,
`u` and `v` are then determined by `m` and `u * m = m` (`TauCeti.eq_and_eq_of_mul_eq_of_mul_eq`),
so every multiplicative map fixing `m` fixes `u` and `v`
(`TauCeti.map_eq_self_and_map_eq_self_of_mul_eq_of_mul_eq`).

If `x ^ n = x` in a monoid, then `x ^ (n - 1)` is idempotent
(`TauCeti.isIdempotentElem_pow_sub_one_of_pow_eq_self`).

If the families `f` and `g` differ from a family of idempotents `e` at finitely many places, so does
their product `f * g` (`Set.Finite.mul_ne_of_isIdempotentElem`).

In a monoid, a finite noncommutative product of pairwise commuting idempotents is idempotent
(`Finset.isIdempotentElem_noncommProd`), absorbs each idempotent factor on either side
(`Finset.mul_noncommProd_of_mem`, `Finset.noncommProd_mul_of_mem`), absorbs any subproduct
of idempotents (`Finset.noncommProd_mul_noncommProd_of_subset`), and fixes an element under a
monoid action iff every factor does (`Finset.noncommProd_smul_eq_self_iff`).
-/

public section

namespace IsIdempotentElem

/-- An idempotent remains idempotent in the multiplicative opposite. -/
protected theorem op {M : Type*} [Mul M] {e : M} (he : IsIdempotentElem e) :
    IsIdempotentElem (MulOpposite.op e) := by
  rw [IsIdempotentElem, ← MulOpposite.op_mul, he.eq]

/-- An idempotent of the multiplicative opposite gives an idempotent of the original type. -/
protected theorem unop {M : Type*} [Mul M] {e : Mᵐᵒᵖ} (he : IsIdempotentElem e) :
    IsIdempotentElem (MulOpposite.unop e) := by
  rw [IsIdempotentElem, ← MulOpposite.unop_mul, he.eq]

section Semigroup

variable {M : Type*} [Semigroup M] {p s : M}

/-- If `s` commutes with an idempotent `p`, then `s * p` lies in the corner `p * M * p`. -/
theorem mul_mul_mul_of_commute (hp : IsIdempotentElem p) (hsp : Commute s p) :
    p * (s * p) * p = s * p := by
  simp only [mul_assoc, hsp.symm.left_comm, hp.eq]

/-- If `s` commutes with an idempotent `p`, then `p * (s * p) = s * p`. -/
theorem mul_mul_eq_mul_of_commute (hp : IsIdempotentElem p) (hsp : Commute s p) :
    p * (s * p) = s * p := by
  rw [← mul_assoc, ← hsp.eq, mul_assoc, hp.eq]

/-- If `m * v = u`, `u * v = v` and `u` commutes with `v`, then `u` is idempotent. -/
theorem of_mul_eq_of_mul_eq {m u v : M} (hmv : m * v = u) (huv : u * v = v) (h : Commute u v) :
    IsIdempotentElem u := by
  calc u * u = m * (v * u) := by rw [← mul_assoc, hmv]
    _ = u := by rw [← h.eq, huv, hmv]

end Semigroup

variable {M : Type*} [Monoid M] {e a b : M}

/-- If `b * a = 1`, then `a * e * b` is idempotent whenever `e` is. -/
theorem mul_mul_of_mul_eq_one (he : IsIdempotentElem e) (h : b * a = 1) :
    IsIdempotentElem (a * e * b) := by
  calc a * e * b * (a * e * b) = a * e * (b * a) * e * b := by simp only [mul_assoc]
    _ = a * e * b := by rw [h, mul_one, he.mul_mul_self]

/-- Idempotency is reflected by an injective multiplicative map. -/
theorem map_iff {M N F : Type*} [Mul M] [Mul N] [FunLike F M N] [MulHomClass F M N] {f : F}
    (hf : Function.Injective f) {e : M} : IsIdempotentElem (f e) ↔ IsIdempotentElem e :=
  ⟨fun h ↦ hf (by rw [map_mul]; exact h.eq), fun h ↦ h.map f⟩

/-- A pair of idempotents is an idempotent of the product. -/
theorem prodMk {M N : Type*} [Mul M] [Mul N] {a : M} {b : N} (ha : IsIdempotentElem a)
    (hb : IsIdempotentElem b) : IsIdempotentElem (a, b) :=
  Prod.ext ha.eq hb.eq

end IsIdempotentElem

/-- A pair is idempotent exactly when both coordinates are idempotent. -/
@[simp]
theorem Prod.isIdempotentElem_iff {M N : Type*} [Mul M] [Mul N] (x : M × N) :
    IsIdempotentElem x ↔ IsIdempotentElem x.1 ∧ IsIdempotentElem x.2 := by
  simp only [_root_.isIdempotentElem_iff, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul]

/-- If `f` and `g` differ from a family `e` of idempotents at finitely many places, so does
`f * g`. -/
theorem Set.Finite.mul_ne_of_isIdempotentElem {ι : Type*} {A : ι → Type*} [∀ i, Mul (A i)]
    {e f g : ∀ i, A i} (hf : {i | f i ≠ e i}.Finite) (hg : {i | g i ≠ e i}.Finite)
    (he : ∀ i, IsIdempotentElem (e i)) : {i | (f * g) i ≠ e i}.Finite :=
  (hf.union hg).subset fun i hi ↦ by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hi (by rw [Pi.mul_apply, h.1, h.2, (he i).eq])

namespace TauCeti

/-- If `x ^ n = x` in a monoid, then `x ^ (n - 1)` is idempotent. For `n ≤ 1` it is `1`. -/
theorem isIdempotentElem_pow_sub_one_of_pow_eq_self {M : Type*} [Monoid M] {x : M} {n : ℕ}
    (h : x ^ n = x) : IsIdempotentElem (x ^ (n - 1)) := by
  obtain _ | _ | k := n
  · simpa using IsIdempotentElem.one
  · simpa using IsIdempotentElem.one
  · rw [IsIdempotentElem, ← pow_add, Nat.add_sub_cancel,
      show k + 1 + (k + 1) = k + 2 + k by omega, pow_add, h, ← pow_succ']

section CommSemigroup

variable {M : Type*} [CommSemigroup M] {m u v u' v' : M}

/-- In a commutative semigroup, the elements `u` and `v` with `m * v = u`, `u * v = v` and
`u * m = m` are determined by `m`: two such `u` absorb each other, and then
`v = m * v' * v = m * v * v' = v'`. -/
theorem eq_and_eq_of_mul_eq_of_mul_eq (hmv : m * v = u) (huv : u * v = v) (hum : u * m = m)
    (hmv' : m * v' = u') (huv' : u' * v' = v') (hum' : u' * m = m) : u = u' ∧ v = v' := by
  have h (u u' v' : M) (hmv' : m * v' = u') (hum : u * m = m) : u * u' = u' := by
    rw [← hmv', ← mul_assoc, hum]
  have hu : u = u' := by rw [← h u' u v hmv hum', mul_comm, h u u' v' hmv' hum]
  subst hu
  refine ⟨rfl, ?_⟩
  calc v = m * v' * v := by rw [hmv', huv]
    _ = m * v * v' := mul_right_comm _ _ _
    _ = v' := by rw [hmv, huv']

/-- In a commutative semigroup, let `m * v = u`, `u * v = v` and `u * m = m`. Then every
multiplicative map `φ` fixing `m` fixes `u` and `v`, as these are determined by `m`. -/
theorem map_eq_self_and_map_eq_self_of_mul_eq_of_mul_eq {F : Type*} [FunLike F M M]
    [MulHomClass F M M] (hmv : m * v = u) (huv : u * v = v) (hum : u * m = m) {φ : F}
    (hφ : φ m = m) : φ u = u ∧ φ v = v := by
  obtain ⟨h1, h2⟩ := eq_and_eq_of_mul_eq_of_mul_eq hmv huv hum
    (by rw [← hφ, ← map_mul, hmv]) (by rw [← map_mul, huv]) (by rw [← hφ, ← map_mul, hum])
  exact ⟨h1.symm, h2.symm⟩

end CommSemigroup

end TauCeti

namespace Finset

section NoncommProd

open Function

variable {ι M : Type*} [Monoid M]

/-- Left absorption of an idempotent factor in a finite product of pairwise commuting elements. -/
theorem mul_noncommProd_of_mem (s : Finset ι) (P : ι → M)
    (hC : (s : Set ι).Pairwise (Commute on P)) {i : ι} (hi : i ∈ s)
    (hPi : IsIdempotentElem (P i)) :
    P i * s.noncommProd P hC = s.noncommProd P hC := by
  classical
  rw [← Finset.mul_noncommProd_erase s hi P hC, ← mul_assoc, hPi.eq]

/-- Right absorption of an idempotent factor in a finite product of pairwise commuting elements. -/
theorem noncommProd_mul_of_mem (s : Finset ι) (P : ι → M)
    (hC : (s : Set ι).Pairwise (Commute on P)) {i : ι} (hi : i ∈ s)
    (hPi : IsIdempotentElem (P i)) :
    s.noncommProd P hC * P i = s.noncommProd P hC := by
  classical
  rw [← Finset.noncommProd_erase_mul s hi P hC, mul_assoc, hPi.eq]

/-- Multiplying a product of pairwise commuting elements by a subproduct of idempotents leaves the
larger product unchanged. -/
theorem noncommProd_mul_noncommProd_of_subset {s t : Finset ι} (ht : t ⊆ s) (P : ι → M)
    (hP : ∀ i ∈ t, IsIdempotentElem (P i)) (hC : (s : Set ι).Pairwise (Commute on P)) :
    s.noncommProd P hC * t.noncommProd P (hC.mono (Finset.coe_subset.2 ht)) =
      s.noncommProd P hC :=
  Finset.noncommProd_induction t P _ (fun X => s.noncommProd P hC * X = s.noncommProd P hC)
    (fun _ _ ha hb => by rw [← mul_assoc, ha, hb])
    (mul_one _)
    (fun i hi => noncommProd_mul_of_mem s P hC (ht hi) (hP i hi))

/-- A finite product of pairwise commuting idempotents in a monoid is idempotent. -/
theorem isIdempotentElem_noncommProd (s : Finset ι) (P : ι → M)
    (hP : ∀ i ∈ s, IsIdempotentElem (P i)) (hC : (s : Set ι).Pairwise (Commute on P)) :
    IsIdempotentElem (s.noncommProd P hC) :=
  noncommProd_mul_noncommProd_of_subset (Finset.Subset.refl s) P hP hC

/-- An element of a type acted on by a monoid is fixed by a finite product of pairwise
commuting idempotents iff it is fixed by every factor. -/
theorem noncommProd_smul_eq_self_iff {X : Type*} [MulAction M X] (s : Finset ι)
    (P : ι → M) (hP : ∀ i ∈ s, IsIdempotentElem (P i))
    (hC : (s : Set ι).Pairwise (Commute on P)) (x : X) :
    s.noncommProd P hC • x = x ↔ ∀ i ∈ s, P i • x = x :=
  ⟨fun hx i hi => by
     rw [← hx, ← mul_smul, Finset.mul_noncommProd_of_mem s P hC hi (hP i hi)],
   fun hx => Finset.noncommProd_induction s P hC (fun a => a • x = x)
     (fun _ _ ha hb => by rw [mul_smul, hb, ha]) (one_smul M x) hx⟩

end NoncommProd

end Finset
