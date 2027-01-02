/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Defs
import Mathlib.Logic.Equiv.Set

/-!
# Injectivity on order intervals

Injectivity criteria for functions on intervals of an order.
A function on a closed interval `Icc a b` which is injective on the interior `Ioo a b`, and sends
that interior into a set to which neither endpoint value belongs, repeats values at most between the
two endpoints: on the unit interval, a path is then a simple arc, except that it may be a loop.
A function on a linear order which is injective on `Iic a`, `Icc a b` and `Ici b`, sends the two
outer pieces into disjoint sets, and meets those sets inside `Icc a b` only at the endpoint values,
is injective.

If a function is injective on `Ico a b` and has equal endpoint values, its value at a point
of `Ioo a b` is attained nowhere else on `Icc a b`.

On a densely ordered partial order with a greatest element `⊤`, if a function is injective on
`Iic a` and has equal values at `a` and `⊤`, it takes equal values at two points `s < t` of
`Iic a ∪ {⊤}` exactly when no point of this set lies strictly between `s` and `t`. If the order is
moreover a complete linear order with the order topology, the set is a maximal loop cancellation of
the function in the sense of `TauCeti.Topology.Order.LoopCancellation`. Density is needed: the
function on `{0, 1, 2}` with `0 ↦ 0`, `1 ↦ 1` and `2 ↦ 1` satisfies the other hypotheses for
`a = 1`, but it has different values at `0` and `1`, and no point lies between these.

## Main results

* `Set.InjOn.eq_of_mem_Ioo_of_mem_Icc`: uniqueness of values at points of an open interval.
* `Set.InjOn.eq_iff_Ioo_inter_Iic_union_singleton_top_eq_empty` and its dual
  `Set.InjOn.eq_iff_Ioo_inter_singleton_bot_union_Ici_eq_empty`: on a densely ordered partial order,
  equal values on an initial segment together with `⊤`, or on a final segment together with `⊥`.
* `TauCeti.injective_of_injOn_Iic_Icc_Ici`: injectivity from the three injective pieces.
* `TauCeti.eq_or_eq_endpoints_of_notMem_of_forall_mem_Ioo`: repetitions only between the
  endpoints.
-/

public section

open OrderDual Set

/-- If `γ` is injective on `Ico a b` and `γ a = γ b`, then any `t ∈ Icc a b` with
`γ t = γ t₀` for `t₀ ∈ Ioo a b` equals `t₀`. -/
theorem Set.InjOn.eq_of_mem_Ioo_of_mem_Icc {ι α : Type*} [PartialOrder ι]
    {γ : ι → α} {a b t₀ t : ι}
    (hinj : InjOn γ (Ico a b)) (hclosed : γ a = γ b) (ht₀ : t₀ ∈ Ioo a b) (ht : t ∈ Icc a b)
    (heq : γ t = γ t₀) : t = t₀ := by
  rcases ht.2.eq_or_lt with rfl | htb
  · exact absurd (hinj ⟨le_rfl, ht₀.1.trans ht₀.2⟩ (Ioo_subset_Ico_self ht₀) (hclosed.trans heq))
      ht₀.1.ne
  · exact hinj ⟨ht.1, htb⟩ (Ioo_subset_Ico_self ht₀) heq

namespace Set.InjOn

/-- In a densely ordered partial order with a greatest element `⊤`, if `f` is injective on `Iic a`
and `f a = f ⊤`, then for `s < t` in `Iic a ∪ {⊤}` we have `f s = f t` exactly when no point of
`Iic a ∪ {⊤}` lies strictly between `s` and `t`. In this sense the whole part of `f` after `a` can
be cut out as a loop. -/
theorem eq_iff_Ioo_inter_Iic_union_singleton_top_eq_empty {α X : Type*} [PartialOrder α]
    [DenselyOrdered α] [OrderTop α] {f : α → X} {a s t : α} (hf : InjOn f (Iic a))
    (ha : f a = f ⊤) (hs : s ∈ Iic a ∪ {⊤}) (ht : t ∈ Iic a ∪ {⊤}) (hst : s < t) :
    f s = f t ↔ Ioo s t ∩ (Iic a ∪ {⊤}) = ∅ := by
  have hsa : s ≤ a := hs.resolve_right (ne_top_of_lt hst)
  by_cases hta : t ≤ a
  · obtain ⟨z, hz⟩ := exists_between hst
    exact iff_of_false (fun h ↦ hst.ne (hf hsa hta h))
      (Nonempty.ne_empty ⟨z, hz, .inl (hz.2.le.trans hta)⟩)
  obtain rfl : t = ⊤ := ht.resolve_left hta
  rw [← ha, hf.eq_iff hsa self_mem_Iic]
  refine ⟨?_, fun h ↦ hsa.eq_of_not_lt fun h' ↦
    h.subset ⟨⟨h', lt_top_iff_ne_top.2 fun ha ↦ hta ha.ge⟩, .inl le_rfl⟩⟩
  rintro rfl
  exact eq_empty_iff_forall_notMem.2 fun z hz ↦ hz.2.elim hz.1.1.not_ge hz.1.2.ne

/-- In a densely ordered partial order with a least element `⊥`, if `f` is injective on `Ici a` and
`f ⊥ = f a`, then for `s < t` in `{⊥} ∪ Ici a` we have `f s = f t` exactly when no point of
`{⊥} ∪ Ici a` lies strictly between `s` and `t`. In this sense the whole part of `f` before `a` can
be cut out as a loop. -/
theorem eq_iff_Ioo_inter_singleton_bot_union_Ici_eq_empty {α X : Type*} [PartialOrder α]
    [DenselyOrdered α] [OrderBot α] {f : α → X} {a s t : α} (hf : InjOn f (Ici a))
    (ha : f ⊥ = f a) (hs : s ∈ {⊥} ∪ Ici a) (ht : t ∈ {⊥} ∪ Ici a) (hst : s < t) :
    f s = f t ↔ Ioo s t ∩ ({⊥} ∪ Ici a) = ∅ := by
  have hset : Iic (toDual a) ∪ {⊤} = ofDual ⁻¹' ({⊥} ∪ Ici a) := by
    ext x
    simp [ofDual_eq_bot]
  have h := eq_iff_Ioo_inter_Iic_union_singleton_top_eq_empty (f := f ∘ ofDual)
    (s := toDual t) (t := toDual s)
    (Iic_toDual (a := a) ▸ hf.comp ofDual.injective.injOn (mapsTo_preimage _ _))
    (by simpa using ha.symm) (by rwa [hset]) (by rwa [hset]) (toDual_lt_toDual.2 hst)
  simpa only [hset, Ioo_toDual, ← preimage_inter, ofDual.preimage_eq_iff_eq_image, image_empty,
    Function.comp_apply, ofDual_toDual, eq_comm (a := f t)] using h

end Set.InjOn

namespace TauCeti

/-- **Injectivity from three injective pieces.** Let `f` be injective on each of `Iic a`, `Icc a b`
and `Ici b`, with `a ≤ b`. If `f` maps `Iic a` into `S` and `Ici b` into `T` with `S` and `T`
disjoint, and a point of `Icc a b` mapped into `S` (respectively `T`) has the value `f a`
(respectively `f b`), then `f` is injective. -/
theorem injective_of_injOn_Iic_Icc_Ici {ι X : Type*} [LinearOrder ι] {f : ι → X} {a b : ι}
    {S T : Set X} (hab : a ≤ b) (hl : InjOn f (Iic a)) (hm : InjOn f (Icc a b))
    (hr : InjOn f (Ici b)) (hS : ∀ x ≤ a, f x ∈ S) (hT : ∀ x, b ≤ x → f x ∈ T)
    (hST : Disjoint S T) (hSa : ∀ y ∈ Icc a b, f y ∈ S → f y = f a)
    (hTb : ∀ y ∈ Icc a b, f y ∈ T → f y = f b) : Function.Injective f := by
  apply Function.Injective.of_lt_imp_ne
  intro x y hxy heq
  by_cases hy₀ : y ≤ a
  · exact hxy.ne (hl (hxy.le.trans hy₀) hy₀ heq)
  by_cases hxn : b ≤ x
  · exact hxy.ne (hr hxn (hxn.trans hxy.le) heq)
  have hya := lt_of_not_ge hy₀
  have hxb := lt_of_not_ge hxn
  by_cases hx₀ : x ≤ a
  · by_cases hyn : b ≤ y
    · exact Set.disjoint_left.mp hST (hS x hx₀) (heq ▸ hT y hyn)
    · have hy := hSa y ⟨hya.le, (lt_of_not_ge hyn).le⟩ (heq ▸ hS x hx₀)
      exact hya.ne' (hm ⟨hya.le, (lt_of_not_ge hyn).le⟩ ⟨le_rfl, hab⟩ hy)
  · by_cases hyn : b ≤ y
    · have hx := hTb x ⟨(lt_of_not_ge hx₀).le, hxb.le⟩ (heq ▸ hT y hyn)
      exact hxb.ne (hm ⟨(lt_of_not_ge hx₀).le, hxb.le⟩ ⟨hab, le_rfl⟩ hx)
    · exact hxy.ne (hm ⟨(lt_of_not_ge hx₀).le, hxb.le⟩ ⟨hya.le, (lt_of_not_ge hyn).le⟩ heq)

/-- **A function on a closed interval repeats only at the endpoints when the interior avoids both
endpoint values.** If `γ` maps the open interval `Ioo a b` into `S`, neither endpoint value lies in
`S`, and `γ` is injective on the open interval, then two points of `Icc a b` with a common value
are equal or are the two endpoints.

Purely a statement about function values, with no topology anywhere: a `Path` specializes through
its coercion, with `a = 0` and `b = 1` in `unitInterval`. It is stated for a bare function, with no
hypothesis on how it was built, because a consumer typically receives its path from an existential
and knows only a parametrisation formula for it, from which it establishes the membership and
injectivity hypotheses. -/
theorem eq_or_eq_endpoints_of_notMem_of_forall_mem_Ioo {X α : Type*} [PartialOrder α]
    {a b x y : α} {γ : α → X} {S : Set X}
    (ha : γ a ∉ S) (hb : γ b ∉ S) (hmem : ∀ t ∈ Ioo a b, γ t ∈ S) (hinj : InjOn γ (Ioo a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : γ x = γ y) :
    x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  grind [eq_endpoints_or_mem_Ioo_of_mem_Icc, InjOn]

end TauCeti
