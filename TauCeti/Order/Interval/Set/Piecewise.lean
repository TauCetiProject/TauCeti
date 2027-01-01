/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Algebra.Group.Indicator
import Mathlib.Order.Interval.Set.LinearOrder

/-!
# Functions pasted at a point of an order

For `b` in an order, `t ↦ if t ≤ b then f t else g t` follows `f` up to `b` and `g` after it:
on `Iic b` it is `f` by `ite_eq_left`, as Mathlib's `Set.piecewise_eqOn` says for
`(Iic b).piecewise f g`. It agrees with `g` on `Ici b` when `f` and `g` agree at `b`
(`Set.eqOn_ite_le_Ici`), and in a linear order it maps `Icc a c` into a set into which `f` maps
`Icc a b` and `g` maps `Icc b c` (`Set.MapsTo.ite_le_Icc`). A property of functions on closed
intervals that passes to functions pasted in this way on `Icc a c` also passes to functions pasted
on the union of a set of parameters ending at `b` with one beginning at `b`
(`TauCeti.forall_Icc_ite_le`).

For half-open intervals `(a, b]`, restricting a value to `a < x ∧ x ≤ b` decomposes as a
difference of initial cutoffs `x ≤ b` and `x ≤ a` (`TauCeti.ite_Ioc_eq_sub_ite_le`).
-/

public section

namespace Set

variable {α β : Type*}

/-- The function following `f` up to `b` and `g` after it agrees with `g` on `Ici b` when `f` and
`g` agree at `b`. -/
theorem eqOn_ite_le_Ici [PartialOrder α] [DecidableLE α] {f g : α → β} {b : α} (h : f b = g b) :
    EqOn (fun t ↦ if t ≤ b then f t else g t) g (Ici b) := fun t ht ↦ by
  rcases (mem_Ici.1 ht).eq_or_lt with rfl | hlt
  · simp [h]
  · exact ite_eq_right hlt.not_ge

/-- The function following `f` up to `b` and `g` after it maps `Icc a c` into `s` when `f` maps
`Icc a b` and `g` maps `Icc b c` into `s`. -/
theorem MapsTo.ite_le_Icc [LinearOrder α] {f g : α → β} {a b c : α} {s : Set β}
    (hf : MapsTo f (Icc a b) s) (hg : MapsTo g (Icc b c) s) :
    MapsTo (fun t ↦ if t ≤ b then f t else g t) (Icc a c) s :=
  fun t ht ↦ by
    by_cases htb : t ≤ b
    · simpa [htb] using hf ⟨ht.1, htb⟩
    · simpa [htb] using hg ⟨(not_le.1 htb).le, ht.2⟩

end Set

namespace TauCeti

open Set

/-- **Pasting on arbitrary parameter sets.** Let `P f c d` be a property of functions `f` on closed
intervals `[c, d]` that depends only on the values there and passes to functions pasted at `b` on
`[a, c]`. If it holds for `f` on all `[c, d]` with `c < d` in `s`, a set with greatest element `b`,
and for `g` on those with `c < d` in `t`, a set with least element `b`, and `f b = g b`, then it
holds for the pasted function on all `[c, d]` with `c < d` in `s ∪ t`. -/
theorem forall_Icc_ite_le {α β : Type*} [LinearOrder α] {P : (α → β) → α → α → Prop}
    (hcongr : ∀ {f g : α → β} {c d : α}, P f c d → EqOn g f (Icc c d) → P g c d)
    (hite : ∀ {f g : α → β} {a b c : α}, P f a b → P g b c → f b = g b →
      P (fun x ↦ if x ≤ b then f x else g x) a c)
    {f g : α → β} {s t : Set α} {b : α}
    (hf : ∀ c ∈ s, ∀ d ∈ s, c < d → P f c d) (hg : ∀ c ∈ t, ∀ d ∈ t, c < d → P g c d)
    (hs : IsGreatest s b) (ht : IsLeast t b) (hb : f b = g b) :
    ∀ c ∈ s ∪ t, ∀ d ∈ s ∪ t, c < d → P (fun x ↦ if x ≤ b then f x else g x) c d := by
  have hmem_s : ∀ x ∈ s ∪ t, x ≤ b → x ∈ s := fun x hx hxb ↦
    hx.elim id fun hxt ↦ le_antisymm hxb (ht.2 hxt) ▸ hs.1
  have hmem_t : ∀ x ∈ s ∪ t, b ≤ x → x ∈ t := fun x hx hbx ↦
    hx.elim (fun hxs ↦ le_antisymm hbx (hs.2 hxs) ▸ ht.1) id
  intro c hc d hd hcd
  rcases le_or_gt d b with hdb | hbd
  · exact hcongr (hf c (hmem_s c hc (hcd.le.trans hdb)) d (hmem_s d hd hdb) hcd)
      fun x hx ↦ ite_eq_left (hx.2.trans hdb)
  rcases le_or_gt b c with hbc | hcb
  · exact hcongr (hg c (hmem_t c hc hbc) d (hmem_t d hd hbd.le) hcd)
      ((eqOn_ite_le_Ici hb).mono fun x hx ↦ hbc.trans hx.1)
  · exact hite (hf c (hmem_s c hc hcb.le) b hs.1 hcb) (hg b ht.1 d (hmem_t d hd hbd.le) hbd) hb

/-- Restricting a value to a half-open interval `(a, b]` equals subtracting its initial cutoff at
`a` from its initial cutoff at `b`, whenever `a ≤ b`. -/
theorem ite_Ioc_eq_sub_ite_le {α G : Type*} [LinearOrder α] [AddGroup G]
    {a b x : α} (hab : a ≤ b) (r : G) :
    (if a < x ∧ x ≤ b then r else 0) = (if x ≤ b then r else 0) - (if x ≤ a then r else 0) := by
  have h1 := congrFun (Set.indicator_sdiff (Iic_subset_Iic.mpr hab) (fun _ : α ↦ r)) x
  simpa only [Iic_sdiff_Iic, Set.indicator_apply, mem_Ioc, mem_Iic, Pi.sub_apply] using h1

end TauCeti
