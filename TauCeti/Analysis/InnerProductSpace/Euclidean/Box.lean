/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Sets.Opens

/-!
# Open boxes in Euclidean space

`TauCeti.PDE.boxDomain a b` bundles a product of open intervals as an open subset of
Euclidean space. Taking `a = 0` and `b = 1` gives the open unit cube used in boundary charts.
-/

public section

open Bornology Set TopologicalSpace

namespace TauCeti.PDE

variable {ι : Type*} [Finite ι]

/-- The product of the open intervals `(aᵢ,bᵢ)` in Euclidean space. -/
def boxDomain (a b : ι → ℝ) : Opens (EuclideanSpace ℝ ι) :=
  ⟨⋂ i, (fun x : EuclideanSpace ℝ ι ↦ x i) ⁻¹' Ioo (a i) (b i),
    isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i)⟩

@[simp]
theorem mem_boxDomain {a b : ι → ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ boxDomain a b ↔ ∀ i, x i ∈ Ioo (a i) (b i) := by
  simp only [boxDomain, Opens.mem_mk, mem_iInter, mem_preimage]

/-- The underlying set of an open box is the product of its coordinate intervals
pulled back along the coordinate map. -/
theorem coe_boxDomain (a b : ι → ℝ) :
    (boxDomain a b : Set (EuclideanSpace ℝ ι)) =
      WithLp.ofLp ⁻¹' univ.pi fun i ↦ Ioo (a i) (b i) := by
  ext x
  simp

/-- A finite product of bounded intervals is bounded in the Euclidean norm. -/
theorem isBounded_boxDomain (a b : ι → ℝ) :
    IsBounded (boxDomain a b : Set (EuclideanSpace ℝ ι)) := by
  let := Fintype.ofFinite ι
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
  have hc : IsCompact (e ⁻¹' Icc a b) := e.toHomeomorph.isCompact_preimage.mpr isCompact_Icc
  exact hc.isBounded.subset fun x hx ↦
    ⟨fun i ↦ (mem_boxDomain.mp hx i).1.le, fun i ↦ (mem_boxDomain.mp hx i).2.le⟩

/-- The closure of the open box is contained in the corresponding closed box, including
when one of the intervals is empty. -/
theorem closure_boxDomain_subset (a b : ι → ℝ) :
    closure (boxDomain a b : Set (EuclideanSpace ℝ ι)) ⊆
      {x | ∀ i, x i ∈ Icc (a i) (b i)} := by
  intro x hx i
  have hsub : (boxDomain a b : Set (EuclideanSpace ℝ ι)) ⊆
      (fun y : EuclideanSpace ℝ ι ↦ y i) ⁻¹' Icc (a i) (b i) :=
    fun y hy ↦ Ioo_subset_Icc_self (mem_boxDomain.mp hy i)
  exact closure_minimal hsub (isClosed_Icc.preimage
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i)) hx

/-- A point on the frontier of a box lies on at least one of its coordinate faces. -/
theorem exists_eq_endpoint_of_mem_frontier_boxDomain {a b : ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hx : x ∈ frontier (boxDomain a b : Set (EuclideanSpace ℝ ι))) :
    ∃ i, x i = a i ∨ x i = b i := by
  have hc := closure_boxDomain_subset a b (frontier_subset_closure hx)
  by_contra! h
  have hi : x ∈ boxDomain a b := mem_boxDomain.mpr fun i ↦
    ⟨lt_of_le_of_ne (hc i).1 (h i).1.symm, lt_of_le_of_ne (hc i).2 (h i).2⟩
  exact disjoint_frontier_iff_isOpen.mpr (boxDomain a b).isOpen |>.notMem_of_mem_right hi hx

/-- A box `∏ⱼ (aⱼ, bⱼ)` with `aⱼ < bⱼ` for every `j` is nonempty: it contains its centre. -/
theorem nonempty_boxDomain {a b : ι → ℝ} (hab : ∀ j, a j < b j) :
    (boxDomain a b : Set (EuclideanSpace ℝ ι)).Nonempty :=
  ⟨WithLp.toLp 2 fun j ↦ (a j + b j) / 2, mem_boxDomain.2 fun j ↦
    ⟨by simp; linarith [hab j], by simp; linarith [hab j]⟩⟩

/-- The line through `x` parallel to the `i`-th axis meets the box in its `i`-th side exactly when
the other coordinates of `x` lie in the box. -/
theorem toLp_update_mem_boxDomain_iff [DecidableEq ι] {a b : ι → ℝ} {i : ι} (x : ι → ℝ)
    (t : ℝ) :
    WithLp.toLp 2 (Function.update x i t) ∈ (boxDomain a b : Set (EuclideanSpace ℝ ι)) ↔
      t ∈ Ioo (a i) (b i) ∧ ∀ j ≠ i, x j ∈ Ioo (a j) (b j) := by
  simp only [SetLike.mem_coe, mem_boxDomain]
  refine ⟨fun h ↦ ⟨by simpa using h i, fun j hj ↦ by simpa [hj] using h j⟩, fun h j ↦ ?_⟩
  by_cases hj : j = i
  · subst hj
    simpa using h.1
  · simpa [hj] using h.2 j hj

/-- A part of the hyperplane `xᵢ = aᵢ` misses the box `∏ⱼ (aⱼ, bⱼ)`. -/
theorem disjoint_boxDomain_of_forall_apply_eq_left {a b : ι → ℝ} {i : ι}
    {Γ : Set (EuclideanSpace ℝ ι)} (hΓ : ∀ x ∈ Γ, x i = a i) :
    Disjoint Γ (boxDomain a b : Set (EuclideanSpace ℝ ι)) :=
  Set.disjoint_left.2 fun x hx hxΩ ↦ by
    have := (mem_boxDomain.1 hxΩ i).1
    rw [hΓ x hx] at this
    exact lt_irrefl _ this

end TauCeti.PDE
