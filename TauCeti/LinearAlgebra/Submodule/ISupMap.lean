/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Order.SupIndep
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Suprema of submodules and linear maps

A submodule which contains the summands in the `W i` of each of its elements is compatible with the
sum of the submodules `W i` (`Submodule.inf_iSup_eq_iSup_inf_of_forall_sum_mem`).

For a finite family of semilinear maps `f i : M i → N` and submodules `p i` of `M i`, the elements
of the sum `⨆ i, (p i).map (f i)` of the images are the sums `∑ i, f i (x i)` with `x i ∈ p i`
(`Submodule.mem_iSup_map_iff_exists_sum`).

A surjective semilinear map carrying each member of a spanning family of submodules into the
corresponding member of an independent family carries it onto that member
(`iSupIndep.map_eq_of_surjective`).
-/

public section

namespace Submodule

/-- **Submodules compatible with a sum.** Let `p` be a submodule that contains every summand of each
finite sum `∑ i ∈ s, x i ∈ p` with `x i ∈ W i`. Then the part of `p` in the sum of the `W i` is the
sum of its parts in the `W i`. Neither the `W i` nor their parts in `p` need be independent. -/
theorem inf_iSup_eq_iSup_inf_of_forall_sum_mem {R V ι : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] {p : Submodule R V} {W : ι → Submodule R V}
    (h : ∀ (s : Finset ι) (x : ι → V), (∀ i ∈ s, x i ∈ W i) → ∑ i ∈ s, x i ∈ p →
      ∀ i ∈ s, x i ∈ p) : p ⊓ ⨆ i, W i = ⨆ i, p ⊓ W i := by
  refine le_antisymm (fun x ⟨hxp, hx⟩ ↦ ?_) (iSup_le fun i ↦ inf_le_inf_left _ (le_iSup W i))
  obtain ⟨c, hc, rfl⟩ := (mem_iSup_iff_exists_finsupp W x).1 hx
  exact sum_mem fun i hi ↦ mem_iSup_of_mem i ⟨h _ c (fun i _ ↦ hc i) hxp i hi, hc i⟩

/-- An element lies in the sum of the images of the submodules `p i` under a finite family of
semilinear maps `f i` exactly when it is a sum `∑ i, f i (x i)` with `x i ∈ p i`. -/
theorem mem_iSup_map_iff_exists_sum {ι R R₂ N : Type*} {M : ι → Type*} [Fintype ι] [Semiring R]
    [Semiring R₂] {σ : R →+* R₂} [RingHomSurjective σ] [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] [AddCommMonoid N] [Module R₂ N] {p : ∀ i, Submodule R (M i)}
    {f : ∀ i, M i →ₛₗ[σ] N} {y : N} :
    y ∈ ⨆ i, (p i).map (f i) ↔ ∃ x : ∀ i, M i, (∀ i, x i ∈ p i) ∧ ∑ i, f i (x i) = y := by
  refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨μ, hμ⟩ := (mem_iSup_finset_iff_exists_sum (s := Finset.univ)
      (fun i ↦ (p i).map (f i)) y).1 (by simpa only [Finset.mem_univ, iSup_pos] using hy)
    choose x hx hxμ using fun i ↦ mem_map.1 (μ i).property
    exact ⟨x, hx, by simpa only [hxμ] using hμ⟩
  · rintro ⟨x, hx, rfl⟩
    exact sum_mem fun i _ ↦ mem_iSup_of_mem i (mem_map_of_mem (hx i))

end Submodule

/-- If the submodules `p i` span `M` and the submodules `q i` of `N` are independent, then a
surjective semilinear map `f : M → N` sending each `p i` into `q i` maps `p i` onto `q i`. -/
theorem iSupIndep.map_eq_of_surjective {ι R R₂ M N : Type*} [Semiring R] [Ring R₂] {σ : R →+* R₂}
    [RingHomSurjective σ] [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R₂ N]
    {p : ι → Submodule R M} {q : ι → Submodule R₂ N} (hq : iSupIndep q) (hp : ⨆ i, p i = ⊤)
    {f : M →ₛₗ[σ] N} (hf : Function.Surjective f) (hle : ∀ i, (p i).map f ≤ q i) (i : ι) :
    (p i).map f = q i := by
  have htop : ⨆ i, (p i).map f = ⊤ := by
    rw [← Submodule.map_iSup, hp, Submodule.map_top, LinearMap.range_eq_top.2 hf]
  exact congrFun ((hq.le_iff_eq_of_iSup_eq_top htop).1 hle) i
