/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.TendstoCofinite

/-!
# Products and fiber sums of maps with finite fibers

A product `Prod.map f g` of maps with finite fibers has finite fibers: its fiber over `(x, y)` is
the product of the fiber of `f` over `x` and the fiber of `g` over `y`. In particular
`Prod.map e id` has finite fibers when `e` does, so renaming along `e` extends to pairs.
The fiber sum `Filter.TendstoCofinite.mapDomain` from Mathlib preserves identities
and composition. Removing a point from its fiber lowers the cardinality of the fiber by one
(`card_erase_finite_preimage_singleton_toFinset`). On finite types, `sum_mul_mapDomain`
expresses its adjunction with pullback for the finite-sum pairing.
-/

public section

namespace Filter.TendstoCofinite

/-- Evaluating `mapDomain` at `b` sums the values over the finite fiber over `b`. -/
@[simp] theorem mapDomain_apply {α β R : Type*} [AddCommMonoid R]
    (f : α → β) [TendstoCofinite f] (v : α → R) (b : β) :
    mapDomain f v b = ∑ a ∈ (finite_preimage_singleton f b).toFinset, v a :=
  rfl

/-- If the fiber of `f` through `a` has `q + 1` elements, then removing `a` from it leaves `q`
elements. -/
theorem card_erase_finite_preimage_singleton_toFinset {α β : Type*} [DecidableEq α] (f : α → β)
    [TendstoCofinite f] {q : ℕ} (a : α) (ha : (f ⁻¹' {f a}).ncard = q + 1) :
    ((finite_preimage_singleton f (f a)).toFinset.erase a).card = q := by
  rw [Finset.card_erase_of_mem (by simp),
    ← Set.ncard_eq_toFinset_card _ (finite_preimage_singleton f (f a)), ha, Nat.add_sub_cancel]

/-- On a finite source, `mapDomain` sums over the elements satisfying `f a = b`. -/
theorem mapDomain_eq_sum_filter {α β R : Type*} [Fintype α] [AddCommMonoid R]
    (f : α → β) (v : α → R) (b : β) [DecidablePred (fun a ↦ f a = b)] :
    mapDomain f v b = ∑ a with f a = b, v a := by
  rw [mapDomain_apply]
  exact congrArg (fun s : Finset α ↦ s.sum v)
    (Set.Finite.toFinset_ofPred (fun a ↦ f a = b) (finite_preimage_singleton f b))

/-- A product of maps with finite fibers has finite fibers: the fiber over `(x, y)` is the product
of the fibers over `x` and over `y`. -/
instance prodMap {α β γ δ : Type*} (f : α → β) (g : γ → δ) [TendstoCofinite f]
    [TendstoCofinite g] : TendstoCofinite (Prod.map f g) := by
  refine (tendstoCofinite_iff_finite_preimage_singleton _).2 fun y ↦ ?_
  have h : Prod.map f g ⁻¹' {y} = (f ⁻¹' {y.1}) ×ˢ (g ⁻¹' {y.2}) := by
    ext t
    simp [Prod.ext_iff]
  rw [h]
  exact (finite_preimage_singleton f y.1).prod (finite_preimage_singleton g y.2)

/-- Tracing along `id` leaves the function unchanged, since each fiber is a singleton. -/
@[simp] theorem mapDomain_id {α R : Type*} [AddCommMonoid R] (g : α → R) :
    mapDomain _root_.id g = g := by
  funext a
  classical
  have hfiber : (finite_preimage_singleton _root_.id a).toFinset = {a} := by
    ext x
    simp
  simp only [mapDomain_apply, hfiber, Finset.sum_singleton]

/-- The trace along `π ∘ σ` is the trace along `σ` followed by the trace along `π`. -/
@[simp] theorem mapDomain_comp {α β γ R : Type*} [AddCommMonoid R]
    (π : β → γ) (σ : α → β) [TendstoCofinite π] [TendstoCofinite σ] (g : α → R) :
    mapDomain (π ∘ σ) g = mapDomain π (mapDomain σ g) := by
  funext c
  classical
  let s := (finite_preimage_singleton (π ∘ σ) c).toFinset
  let t := (finite_preimage_singleton π c).toFinset
  have hmaps : ∀ a ∈ s, σ a ∈ t := by
    simpa only [s, t, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
      Function.comp_apply] using fun a (ha : π (σ a) = c) ↦ ha
  have hfiber (b : β) (hb : b ∈ t) :
      s.filter (fun a ↦ σ a = b) = (finite_preimage_singleton σ b).toFinset := by
    have hbc : π b = c := by simpa [t] using hb
    ext a
    simp only [Finset.mem_filter, s, Set.Finite.mem_toFinset, Set.mem_preimage,
      Set.mem_singleton_iff, Function.comp_apply]
    exact ⟨And.right, fun hab ↦ ⟨(congrArg π hab).trans hbc, hab⟩⟩
  calc
    mapDomain (π ∘ σ) g c = ∑ a ∈ s, g a := by
      rw [mapDomain_apply]
    _ = ∑ b ∈ t, ∑ a ∈ s with σ a = b, g a :=
      (Finset.sum_fiberwise_of_maps_to hmaps g).symm
    _ = mapDomain π (mapDomain σ g) c := by
      rw [mapDomain_apply π]
      exact Finset.sum_congr rfl fun b hb ↦ by rw [hfiber b hb, mapDomain_apply]

open Finset in
/-- For the finite-sum pairing, pulling back `f` along `π` is adjoint to tracing `g`
along `π` with `mapDomain`. -/
theorem sum_mul_mapDomain {α β R : Type*} [Fintype α] [Fintype β]
    [NonUnitalNonAssocSemiring R]
    (π : α → β) (f : β → R) (g : α → R) :
    ∑ a, f (π a) * g a = ∑ b, f b * mapDomain π g b := by
  classical
  calc
    (∑ a, f (π a) * g a) = ∑ b, ∑ a ∈ univ with π a = b, f (π a) * g a :=
      (sum_fiberwise univ π _).symm
    _ = ∑ b, ∑ a ∈ univ with π a = b, f b * g a :=
      sum_congr rfl fun b _ ↦ sum_congr rfl fun a ha ↦ by rw [(mem_filter.mp ha).2]
    _ = ∑ b, f b * mapDomain π g b :=
      sum_congr rfl fun b _ ↦ by
        rw [mapDomain_eq_sum_filter, mul_sum]

end Filter.TendstoCofinite
