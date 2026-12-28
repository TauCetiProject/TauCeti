/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Sub.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Infinite

/-!
# Convergence along the cofinite filter

If a function tending to `atTop` along the cofinite filter takes all its values strictly above `b`,
then they are bounded below by a single `c > b` (`Filter.Tendsto.exists_gt_forall_le`); for
instance, positive periods tending to infinity are bounded below by a positive constant. This
complements Mathlib's `Filter.Tendsto.exists_forall_le`, which needs a nonempty domain. That such a
function takes only finitely many values below each bound is Mathlib's Northcott property
(`northcott_iff_tendsto`, `Northcott.finite_le`).

In an order with finite lower sets `Iic a` and a truncated subtraction, subtracting a constant has
finite fibres, so it maps the cofinite filter into itself (`Filter.tendsto_tsub_const_cofinite`);
for instance, shifting the multi-indices `n : σ →₀ ℕ` down by a fixed `d`.

Extending a function along any map preserves convergence along the cofinite filter if the
fallback has the same limit (`Filter.Tendsto.extend_cofinite_of_tendsto`). For instance, the
extension by zero of a function vanishing at infinity on a subgroup vanishes at infinity on
the whole group (`Filter.Tendsto.extend_cofinite`).

On a sigma type with finitely many components, convergence along the cofinite filter can be checked
on each component (`Filter.tendsto_cofinite_sigma_iff`); for instance, the row norms of an operator
into a finite sum of coefficient models tend to zero when they do on each summand.

Reindexing a family of multi-indices `ι → ℕ` along the addition `(β, β') ↦ β + β'` of two
multi-indices, written in the coordinates `ι ⊕ ι`, preserves and reflects convergence along the
cofinite filter (`Filter.tendsto_comp_inl_add_comp_inr_cofinite_iff`), since this map is surjective
with finite fibres.

Let `A` be a finite subset of a dense linear order without a largest element, and let `F x` be
subsets of it. For generic `t`, eventually along a filter `F x` has as many points above `t` as `A`,
provided that for generic `t` and `s` eventually `F x` has no point above `t` if `A` has none, and
exactly one point in `(t, s]` if `A` has exactly one (`Filter.eventually_encard_inter_Ioi_eq`).
-/

public section

open Filter

/-- Let `A` be a finite subset of a dense linear order without a largest element, and let `F x` be
subsets of it. Suppose that for all but finitely many `t`, if `A` has no point above `t`, then
eventually `F x` has none, and that for all but finitely many `t` and then all but finitely many
`s`, if `A` has exactly one point in `(t, s]`, then eventually so does `F x`. Then for all but
finitely many `t`, eventually `F x` has as many points above `t` as `A`. -/
theorem Filter.eventually_encard_inter_Ioi_eq {X α : Type*} [LinearOrder α] [DenselyOrdered α]
    [NoMaxOrder α] {l : Filter X} {F : X → Set α} {A : Set α} (hA : A.Finite)
    (h₀ : ∀ᶠ t in cofinite, A ∩ Set.Ioi t = ∅ → ∀ᶠ x in l, F x ∩ Set.Ioi t = ∅)
    (h₁ : ∀ᶠ t in cofinite, ∀ᶠ s in cofinite, (A ∩ Set.Ioc t s).encard = 1 →
      ∀ᶠ x in l, (F x ∩ Set.Ioc t s).encard = 1) :
    ∀ᶠ t in cofinite, ∀ᶠ x in l, (F x ∩ Set.Ioi t).encard = (A ∩ Set.Ioi t).encard := by
  have h := h₀.and h₁
  refine h.mono fun t ht ↦ ?_
  obtain ⟨m, hm⟩ := (hA.inter_of_left (Set.Ioi t)).exists_encard_eq_coe
  induction m generalizing t with
  | zero =>
    have hm' := Set.encard_eq_zero.1 (hm.trans Nat.cast_zero)
    filter_upwards [ht.1 hm'] with x hx
    rw [hx, hm']
  | succ m ih =>
    obtain ⟨r, hr, hmin⟩ := Set.exists_min_image _ id (hA.inter_of_left (Set.Ioi t))
      (Set.nonempty_of_encard_ne_zero (by rw [hm]; simp))
    -- Separate the least point `r` above `t` from the later points by a generic `s`.
    obtain ⟨u, hu, hsub⟩ : ∃ u, r < u ∧ ∀ v ∈ A, r < v → u ≤ v := by
      obtain h | h := (A ∩ Set.Ioi r).eq_empty_or_nonempty
      · exact (exists_gt r).imp fun u hu ↦ ⟨hu, fun v hv hrv ↦ (h.subset ⟨hv, hrv⟩).elim⟩
      · obtain ⟨u, hu, hmin⟩ := Set.exists_min_image _ id (hA.inter_of_left _) h
        exact ⟨u, hu.2, fun v hv hrv ↦ hmin v ⟨hv, hrv⟩⟩
    obtain ⟨s, hs, hs'⟩ := (Set.Ioo_infinite hu).exists_notMem_finite
      (eventually_cofinite.1 (h.and ht.2))
    simp only [Set.mem_ofPred_eq, not_not] at hs'
    have hrs : A ∩ Set.Ioc t s = {r} := by
      ext v
      refine ⟨fun hv ↦ by_contra fun hvr ↦ ?_, fun hv ↦ hv ▸ ⟨hr.1, hr.2, hs.1.le⟩⟩
      exact (hsub v hv.1 ((hmin v ⟨hv.1, hv.2.1⟩).lt_of_ne' hvr)).not_gt (hv.2.2.trans_lt hs.2)
    have hsplit (B : Set α) :
        (B ∩ Set.Ioi t).encard = (B ∩ Set.Ioc t s).encard + (B ∩ Set.Ioi s).encard := by
      rw [← Set.encard_union_eq, ← Set.inter_union_distrib_left,
        Set.Ioc_union_Ioi_eq_Ioi (hr.2.trans hs.1).le]
      exact Set.disjoint_left.2 fun v hv hv' ↦ hv.2.2.not_gt hv'.2
    have hsm : (A ∩ Set.Ioi s).encard = m := by
      rw [hsplit, hrs, Set.encard_singleton, Nat.cast_add, Nat.cast_one, add_comm] at hm
      exact le_antisymm ((ENat.add_le_add_iff_right ENat.one_ne_top).1 hm.le)
        ((ENat.add_le_add_iff_right ENat.one_ne_top).1 hm.ge)
    filter_upwards [ih s hs'.1 hsm, hs'.2 (by rw [hrs, Set.encard_singleton])] with x hx hx'
    rw [hsplit, hsplit, hx, hx', hrs, Set.encard_singleton]

/-- In an order whose lower sets `Iic a` are finite, subtracting a constant `d` has finite fibres
(`n - d = m` forces `n ≤ m + d`), so it maps the cofinite filter into itself. -/
theorem Filter.tendsto_tsub_const_cofinite {α : Type*} [Preorder α] [Add α] [Sub α]
    [OrderedSub α] [LocallyFiniteOrderBot α] (d : α) : Tendsto (· - d) cofinite cofinite :=
  Tendsto.cofinite_of_finite_preimage_singleton fun m ↦
    ((Set.finite_Iic (m + d)).subset fun _ hn ↦ tsub_le_iff_right.1 (le_of_eq hn)).to_subtype

namespace Filter.Tendsto

variable {α β : Type*} {f : α → β}

/-- If a function tending to `atTop` along the cofinite filter takes all its values above `b`, it
is bounded below by some `c > b`. -/
theorem exists_gt_forall_le [LinearOrder β] [NoMaxOrder β] (hf : Tendsto f cofinite atTop)
    {b : β} (hb : ∀ a, b < f a) : ∃ c, b < c ∧ ∀ a, c ≤ f a := by
  cases isEmpty_or_nonempty α
  · obtain ⟨c, hc⟩ := exists_gt b
    exact ⟨c, hc, isEmptyElim⟩
  · obtain ⟨a₀, ha₀⟩ := hf.exists_forall_le
    exact ⟨f a₀, hb a₀, ha₀⟩

/-- Extending along any map preserves convergence along the cofinite filter when the
fallback converges to the same filter. -/
theorem extend_cofinite_of_tendsto {γ : Type*} {l : Filter γ} {φ : α → γ} {ψ : β → γ}
    (hφ : Tendsto φ cofinite l) (f : α → β) (hψ : Tendsto ψ cofinite l) :
    Tendsto (Function.extend f φ ψ) cofinite l := by
  classical
  intro s hs
  rw [mem_map, mem_cofinite]
  refine (((mem_cofinite.mp (hφ hs)).image f).union (mem_cofinite.mp (hψ hs))).subset
    fun b hb ↦ ?_
  rw [Set.mem_compl_iff, Set.mem_preimage, Function.extend_def] at hb
  split at hb
  · rename_i h
    exact Or.inl ⟨h.choose, hb, h.choose_spec⟩
  · exact Or.inr hb

/-- Extending `φ : α → γ` along any map `f : α → β` by a constant `e` preserves convergence along
the cofinite filter to any filter `l` with `pure e ≤ l`. -/
theorem extend_cofinite {γ : Type*} {l : Filter γ} {φ : α → γ} (hφ : Tendsto φ cofinite l)
    (f : α → β) {e : γ} (he : pure e ≤ l) :
    Tendsto (Function.extend f φ fun _ ↦ e) cofinite l :=
  hφ.extend_cofinite_of_tendsto f (tendsto_const_pure.mono_right he)

end Filter.Tendsto

namespace Filter

/-- Over finitely many components, a function on a sigma type tends to `l` along the cofinite
filter exactly when its restriction to each component does. -/
theorem tendsto_cofinite_sigma_iff {ι β : Type*} [Finite ι] {α : ι → Type*}
    {f : (Σ i, α i) → β} {l : Filter β} :
    Tendsto f cofinite l ↔ ∀ i, Tendsto (fun a ↦ f ⟨i, a⟩) cofinite l := by
  refine ⟨fun hf i ↦ hf.comp sigma_mk_injective.tendsto_cofinite, fun hf s hs ↦ ?_⟩
  rw [mem_map, mem_cofinite]
  exact (Set.finite_univ.sigma fun i _ ↦ mem_cofinite.mp (hf i hs)).subset
    fun _ hx ↦ ⟨Set.mem_univ _, hx⟩

/-- Reindexing a family of multi-indices `ι → ℕ` along the addition `(β, β') ↦ β + β'`, written in
the coordinates `ι ⊕ ι`, preserves and reflects convergence along the cofinite filter: this map is
surjective with finite fibres. -/
theorem tendsto_comp_inl_add_comp_inr_cofinite_iff {ι Y : Type*} [Finite ι] {u : (ι → ℕ) → Y}
    {l : Filter Y} :
    Tendsto (fun γ : ι ⊕ ι → ℕ ↦ u (γ ∘ Sum.inl + γ ∘ Sum.inr)) cofinite l ↔
      Tendsto u cofinite l := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp <| Tendsto.cofinite_of_finite_preimage_singleton fun α ↦ ?_⟩
  · -- `u` is the reindexed family restricted along the injection `α ↦ (α, 0)`.
    have hinj : Function.Injective fun α : ι → ℕ ↦ (Sum.elim α 0 : ι ⊕ ι → ℕ) := fun α α' hα ↦
      funext fun i ↦ congrFun hα (Sum.inl i)
    have hu : (fun γ : ι ⊕ ι → ℕ ↦ u (γ ∘ Sum.inl + γ ∘ Sum.inr)) ∘ (fun α ↦ Sum.elim α 0) = u :=
      funext fun α ↦ by simp
    exact hu ▸ h.comp hinj.tendsto_cofinite
  · -- A multi-index `γ` with `γ ∘ inl + γ ∘ inr = α` is bounded by `α` in both halves.
    refine (Set.Finite.pi (t := fun k ↦ Set.Iic (Sum.elim α α k)) fun _ ↦ Set.finite_Iic _).subset
      fun γ hγ k _ ↦ ?_
    have hγ' := congrFun (Set.mem_singleton_iff.1 hγ)
    rcases k with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr, Set.mem_Iic, ← hγ' i,
      Pi.add_apply, Function.comp_apply] <;> omega

end Filter
