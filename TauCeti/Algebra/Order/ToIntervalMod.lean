/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.GroupTheory.QuotientGroup.ModEq

/-!
# Periodic functions on fundamental intervals

Two `c`-periodic functions on an Archimedean linearly ordered additive group that agree on one
interval `[a, a + c)` are equal (`Function.Periodic.eq_of_eqOn_Ico`): every point reduces modulo
`c` to a point of `[a, a + c)`, where both functions take the value they take at the point.

A `c`-periodic function on an Archimedean linearly ordered additive group that is injective on
`[0, c)` is injective on every half-open interval `[s, s + c)` of length `c`
(`Function.Periodic.injOn_Ico`): two points of `[s, s + c)` with the same value reduce modulo `c`
to the same point of `[0, c)`, hence to the same point of `[s, s + c)`. Such a function descends to
an injective function on the quotient `α ⧸ zmultiples c` (`Function.Periodic.lift_injective`).

On a densely ordered Archimedean group, a function having every period in an interval `(0, ε)` is
constant (`Function.apply_eq_of_forall_periodic_Ioo`): each point differs from `0` by a multiple of
such a period `c` plus its remainder modulo `c`, which lies in `[0, c)` and so is either `0` or
another such period.

A monotone or antitone function with a nonzero period is constant
(`Function.Periodic.apply_eq_of_monotone`, `Function.Periodic.apply_eq_of_antitone`): every point is
at most the translate of any other point by some multiple of the period.

On the circle `α ⧸ zmultiples p`, with its circular order, a point `b` lies strictly between `a`
and `a + δ`, for `0 < δ < p`, exactly when its representative in `[a, a + p)` lies in
`(a, a + δ)` (`QuotientAddGroup.sbtw_coe_add_iff`).

In an ordered field, the interval `(x - p, x]` contains exactly one multiple of `p > 0`, namely
`p ⌊x / p⌋` (`TauCeti.mul_intCast_mem_Ioc_sub_iff`).
-/

public section

namespace Function

variable {α β : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] [Archimedean α]
  {f : α → β} {c : α}

/-- A `c`-periodic function that is injective on `[0, c)` is injective on every interval
`[s, s + c)`. -/
theorem Periodic.injOn_Ico (hf : Periodic f c) (hc : 0 < c) (h : Set.InjOn f (Set.Ico 0 c))
    (s : α) : Set.InjOn f (Set.Ico s (s + c)) := by
  have hred : ∀ t, f (toIcoMod hc 0 t) = f t := fun t ↦ by
    rw [toIcoMod, hf.sub_zsmul_eq]
  intro t₁ ht₁ t₂ ht₂ heq
  have h₀ : toIcoMod hc 0 t₁ = toIcoMod hc 0 t₂ :=
    h (toIcoMod_mem_Ico' hc t₁) (toIcoMod_mem_Ico' hc t₂) (by rw [hred, hred, heq])
  have hs : toIcoMod hc s t₁ = toIcoMod hc s t₂ :=
    (toIcoMod_eq_toIcoMod hc).2 ((toIcoMod_eq_toIcoMod hc).1 h₀)
  rwa [(toIcoMod_eq_self hc).2 ht₁, (toIcoMod_eq_self hc).2 ht₂] at hs

/-- Two `c`-periodic functions that agree on an interval `[a, a + c)` are equal. -/
theorem Periodic.eq_of_eqOn_Ico {g : α → β} (hf : Periodic f c) (hg : Periodic g c) (hc : 0 < c)
    (a : α) (h : Set.EqOn f g (Set.Ico a (a + c))) : f = g :=
  funext fun t ↦ calc
    f t = f (toIcoMod hc a t) := by rw [toIcoMod, hf.sub_zsmul_eq]
    _ = g (toIcoMod hc a t) := h (toIcoMod_mem_Ico hc a t)
    _ = g t := by rw [toIcoMod, hg.sub_zsmul_eq]

/-- A `c`-periodic function that is injective on `[0, c)` descends to an injective function on
`α ⧸ zmultiples c`: it takes equal values exactly at points that agree modulo `c`. -/
theorem Periodic.lift_injective (hf : Periodic f c) (hc : 0 < c) (h : Set.InjOn f (Set.Ico 0 c)) :
    Injective hf.lift := by
  intro x y hxy
  induction x using QuotientAddGroup.induction_on with | H s => ?_
  induction y using QuotientAddGroup.induction_on with | H t => ?_
  have hs : s ∈ Set.Ico s (s + c) := Set.left_mem_Ico.2 (lt_add_of_pos_right s hc)
  have hst : toIcoMod hc s t = toIcoMod hc s s := by
    rw [(toIcoMod_eq_self hc).2 hs]
    exact hf.injOn_Ico hc h s (toIcoMod_mem_Ico hc s t) hs
      (by rw [toIcoMod, hf.sub_zsmul_eq]; exact hxy.symm)
  exact (AddCommGroup.modEq_iff_eq_mod_zmultiples.1 ((toIcoMod_inj hc).1 hst)).symm

/-- **A function with all small periods is constant.** On a densely ordered Archimedean group, a
function having every period in an interval `(0, ε)` takes the same value at every point. -/
theorem apply_eq_of_forall_periodic_Ioo [DenselyOrdered α] {ε : α} (hε : 0 < ε)
    (h : ∀ c ∈ Set.Ioo 0 ε, Periodic f c) (x y : α) : f x = f y := by
  -- Reduce every point modulo one small period `c`; the remainder is `0` or a smaller period.
  obtain ⟨c, hc, hcε⟩ := exists_between hε
  have h₀ (x : α) : f x = f 0 := by
    have hr := toIcoMod_mem_Ico' hc x
    rw [← toIcoMod_add_toIcoDiv_zsmul hc 0 x, ((h c ⟨hc, hcε⟩).zsmul _) _]
    rcases hr.1.eq_or_lt with hr₀ | hr₀
    · rw [← hr₀]
    · exact (h _ ⟨hr₀, hr.2.trans hcε⟩).eq
  rw [h₀ x, h₀ y]

/-- A monotone function with a nonzero period `c`, on an Archimedean linearly ordered additive group
and with values in a partial order, takes the same value at every point. -/
theorem Periodic.apply_eq_of_monotone [PartialOrder β] (hf : Periodic f c) (hmono : Monotone f)
    (hc : c ≠ 0) (x y : α) : f x = f y := by
  wlog hc₀ : 0 < c generalizing c
  · exact this hf.neg (neg_ne_zero.2 hc) (neg_pos.2 (hc.lt_of_le (not_lt.1 hc₀)))
  have hle (x y : α) : f x ≤ f y := by
    obtain ⟨n, hn⟩ := Archimedean.arch (x - y) hc₀
    exact (hmono (sub_le_iff_le_add'.1 hn)).trans_eq (hf.nsmul n y)
  exact (hle x y).antisymm (hle y x)

/-- An antitone function with a nonzero period `c`, on an Archimedean linearly ordered additive
group and with values in a partial order, takes the same value at every point. -/
theorem Periodic.apply_eq_of_antitone [PartialOrder β] (hf : Periodic f c) (hanti : Antitone f)
    (hc : c ≠ 0) (x y : α) : f x = f y :=
  OrderDual.toDual.injective <|
    (hf.comp OrderDual.toDual).apply_eq_of_monotone hanti.dual_right hc x y

end Function

namespace QuotientAddGroup

variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] [Archimedean α]
  {p : α} [hp : Fact (0 < p)]

/-- **Strict betweenness on a circle.** For `0 < δ < p`, a point `b` of the circle
`α ⧸ zmultiples p` lies strictly between `a` and `a + δ` in its circular order exactly when the
representative of `b` in `[a, a + p)` lies in the open interval `(a, a + δ)`. -/
theorem sbtw_coe_add_iff {a b δ : α} (hδ₀ : 0 < δ) (hδ : δ < p) :
    sbtw (a : α ⧸ AddSubgroup.zmultiples p) b ↑(a + δ) ↔
      a < toIcoMod hp.out a b ∧ toIcoMod hp.out a b < a + δ := by
  have hδp : a + δ < a + p := by gcongr
  have hpδ : a + p ≤ a + δ + p := by
    gcongr; exact le_add_of_nonneg_right hδ₀.le
  have hIoc : toIocMod hp.out a (a + δ) = a + δ :=
    (toIocMod_eq_self _).2 ⟨lt_add_of_pos_right a hδ₀, hδp.le⟩
  -- Seen from `a + δ`, the point `a` has the representative `a + p` in `(a + δ, a + δ + p]`.
  have hIoc' : toIocMod hp.out (a + δ) a = a + p :=
    (toIocMod_eq_iff _).2 ⟨⟨hδp, hpδ⟩, -1, by rw [neg_one_zsmul, add_neg_cancel_right]⟩
  obtain ⟨⟨ht₀, ht₁⟩, z, hz⟩ := (toIcoMod_eq_iff hp.out).1 (rfl : toIcoMod hp.out a b = _)
  set t := toIcoMod hp.out a b
  -- Seen from `a + δ`, the representative `t ∈ [a, a + p)` of `b` moves up to `t + p` when
  -- `t < a + δ`, and stays otherwise.
  have hlow (htδ : t < a + δ) : toIcoMod hp.out (a + δ) b = t + p :=
    (toIcoMod_eq_iff _).2 ⟨⟨hδp.le.trans (by gcongr), by gcongr⟩, z - 1, by
        rw [hz, sub_zsmul, one_zsmul]; abel⟩
  have hhigh (htδ : a + δ ≤ t) : toIcoMod hp.out (a + δ) b = t :=
    (toIcoMod_eq_iff _).2 ⟨⟨htδ, ht₁.trans_le hpδ⟩, z, hz⟩
  rw [sbtw_iff_btw_not_btw, btw_coe_iff, btw_coe_iff, hIoc, hIoc', not_le]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ⟨h₂.le, ?_⟩⟩
  · rcases h₁.lt_or_eq with h₁ | h₁
    · refine ⟨ht₀.lt_of_ne fun h ↦ ?_, h₁⟩
      rw [hlow h₁, ← h] at h₂
      exact h₂.false
    · rw [hhigh h₁.ge] at h₂
      exact absurd h₂ (not_lt.2 (h₁.le.trans hδp.le))
  · rw [hlow h₂]
    gcongr

end QuotientAddGroup

namespace TauCeti

/-- A multiple `p * k` of `p > 0` lies in `(x - p, x]` exactly when `k = ⌊x / p⌋`. -/
theorem mul_intCast_mem_Ioc_sub_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [FloorRing K] {p : K} (hp : 0 < p) (x : K) (k : ℤ) :
    p * k ∈ Set.Ioc (x - p) x ↔ k = ⌊x / p⌋ := by
  have h := toIcoDiv_eq_iff hp (a := 0) (b := x) (n := k)
  rw [toIcoDiv_eq_floor, sub_zero, zsmul_eq_mul, mul_comm (k : K)] at h
  rw [eq_comm, h, Set.mem_Ioc, Set.mem_Ico, sub_nonneg, zero_add, sub_lt_comm, and_comm]

end TauCeti
