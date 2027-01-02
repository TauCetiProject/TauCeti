/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Sets.Opens

/-!
# Boxes in Euclidean space

`TauCeti.PDE.boxDomain a b` bundles a product of open intervals as an open subset of
Euclidean space. Taking `a = 0` and `b = 1` gives the open unit cube used in boundary charts.

`TauCeti.boxFace L S ε` is an open face of the closed box `∏ᵢ [0, Lᵢ]`: the coordinates in `S` are
free in the open intervals `(0, Lᵢ)`, and each other coordinate `i` is fixed at the end `Lᵢ`
(`ε i = true`) or `0` (`ε i = false`). The faces cover the box (`TauCeti.iUnion_boxFace`), and
distinct faces are disjoint when every `Lᵢ` is nonzero (`TauCeti.disjoint_boxFace_of_free_ne`,
`TauCeti.disjoint_boxFace_of_end_ne`).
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

namespace TauCeti

variable {ι : Type*}

section BoxFace

variable {L : ι → ℝ} {S S' : Finset ι} {ε : {i // i ∉ S} → Bool} {t : EuclideanSpace ℝ ι}

/-- The open face of the box `∏ᵢ [0, Lᵢ]` with free coordinates `S`: the coordinates in `S` range
over the open intervals `(0, Lᵢ)`, and each other coordinate is fixed at `Lᵢ` if `ε i` holds and at
`0` otherwise. -/
def boxFace (L : ι → ℝ) (S : Finset ι) (ε : {i // i ∉ S} → Bool) : Set (EuclideanSpace ℝ ι) :=
  {t | (∀ i ∈ S, 0 < t i ∧ t i < L i) ∧ ∀ i : {i // i ∉ S}, t i = if ε i then L i else 0}

@[simp]
theorem mem_boxFace_iff :
    t ∈ boxFace L S ε ↔
      (∀ i ∈ S, 0 < t i ∧ t i < L i) ∧ ∀ i : {i // i ∉ S}, t i = if ε i then L i else 0 :=
  Iff.rfl

/-- A point of a face has its free coordinates exactly at the coordinates where it lies strictly
between `0` and `Lᵢ`. -/
theorem mem_iff_of_mem_boxFace (ht : t ∈ boxFace L S ε) (i : ι) :
    i ∈ S ↔ 0 < t i ∧ t i < L i := by
  refine ⟨fun hi ↦ ht.1 i hi, fun h ↦ by_contra fun hi ↦ ?_⟩
  have hti := ht.2 ⟨i, hi⟩
  split_ifs at hti <;> rw [hti] at h
  · exact lt_irrefl _ h.2
  · exact lt_irrefl _ h.1

/-- A point lies on at most one set of free coordinates. -/
theorem eq_of_mem_boxFace_of_mem_boxFace {ε' : {i // i ∉ S'} → Bool} (ht : t ∈ boxFace L S ε)
    (ht' : t ∈ boxFace L S' ε') : S = S' := by
  ext i
  rw [mem_iff_of_mem_boxFace ht, mem_iff_of_mem_boxFace ht']

/-- Faces with different free coordinates are disjoint. -/
theorem disjoint_boxFace_of_free_ne {ε' : {i // i ∉ S'} → Bool} (h : S ≠ S') :
    Disjoint (boxFace L S ε) (boxFace L S' ε') :=
  Set.disjoint_left.mpr fun _ ht ht' ↦ h (eq_of_mem_boxFace_of_mem_boxFace ht ht')

/-- Faces with the same free coordinates and different ends are disjoint, provided the fixed
coordinates have two distinct ends `0 ≠ Lᵢ`. -/
theorem disjoint_boxFace_of_end_ne {ε' : {i // i ∉ S} → Bool} (hL : ∀ i ∉ S, L i ≠ 0)
    (h : ε ≠ ε') :
    Disjoint (boxFace L S ε) (boxFace L S ε') := by
  refine Set.disjoint_left.mpr fun t ht ht' ↦ h (funext fun i ↦ ?_)
  have h₁ := ht.2 i
  have h₂ := ht'.2 i
  have hLi := hL i i.property
  cases hε : ε i <;> cases hε' : ε' i <;> simp_all

/-- A face lies in the box when its fixed coordinates have nonnegative sides. -/
theorem boxFace_subset (hL : ∀ i ∉ S, 0 ≤ L i) :
    boxFace L S ε ⊆ {t : EuclideanSpace ℝ ι | ∀ i, t i ∈ Icc 0 (L i)} := by
  intro t ht i
  by_cases hi : i ∈ S
  · exact ⟨(ht.1 i hi).1.le, (ht.1 i hi).2.le⟩
  · rw [ht.2 ⟨i, hi⟩]
    split_ifs
    · exact ⟨hL i hi, le_rfl⟩
    · exact ⟨le_rfl, hL i hi⟩

/-- **The faces cover the box.** The box `∏ᵢ [0, Lᵢ]` with nonnegative sides is the union of its
open faces. -/
theorem iUnion_boxFace [Finite ι] (hL : ∀ i, 0 ≤ L i) :
    ⋃ (S : Finset ι) (ε : {i // i ∉ S} → Bool), boxFace L S ε =
      {t : EuclideanSpace ℝ ι | ∀ i, t i ∈ Icc 0 (L i)} := by
  refine Subset.antisymm (iUnion₂_subset fun S ε ↦ boxFace_subset fun i _ ↦ hL i) fun t ht ↦ ?_
  classical
  have := Fintype.ofFinite ι
  let S : Finset ι := {i | 0 < t i ∧ t i < L i}
  refine mem_iUnion₂.mpr ⟨S, fun i ↦ decide (t i = L i), ?_, fun i ↦ ?_⟩
  · exact fun i hi ↦ (Finset.mem_filter.mp hi).2
  · have hi : ¬(0 < t i ∧ t i < L i) := by simpa [S] using i.property
    obtain ⟨h₀, h₁⟩ := ht i
    by_cases hL' : t i = L i
    · simp [hL']
    · simp only [hL', decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (h₀.eq_or_lt.resolve_right fun h ↦ hi ⟨h, h₁.lt_of_ne hL'⟩).symm

/-- The face with every coordinate free is the interior of the box. -/
theorem boxFace_univ [Fintype ι] (ε : {i // i ∉ (Finset.univ : Finset ι)} → Bool) :
    boxFace L Finset.univ ε = {t : EuclideanSpace ℝ ι | ∀ i, 0 < t i ∧ t i < L i} := by
  ext t
  simp [mem_boxFace_iff]

end BoxFace

end TauCeti
