/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Compact operators and finite products

A map into a finite product is compact when each component is compact. No linearity is needed:
the finitely many neighbourhoods witnessing compactness have a common intersection. Likewise the
product map `(x, y) ↦ (f x, g y)` of two compact operators is compact, and so is the difference
of the product maps of two pairs of continuous linear maps with compact differences. Similarly,
the difference `piMap B - piMap A` of the coordinatewise maps of two finite families of
continuous linear maps with compact differences `B i - A i` is compact.
-/

public section

open Filter Set Topology

/-- A finite family of compact operators with a common source defines a compact operator into
the product of their targets. -/
theorem IsCompactOperator.pi {E : Type*} [Zero E] [TopologicalSpace E]
    {ι : Type*} [Finite ι] {F : ι → Type*} [∀ i, TopologicalSpace (F i)]
    {f : (i : ι) → E → F i} (hf : ∀ i, IsCompactOperator (f i)) :
    IsCompactOperator (fun x i ↦ f i x) := by
  choose K hK hfK using hf
  exact ⟨Set.pi Set.univ K, isCompact_univ_pi hK,
    (Filter.eventually_all.2 hfK).mono fun _ hx ↦ fun i _ ↦ hx i⟩

/-- The product map `(x, y) ↦ (f x, g y)` of two compact operators is a compact operator. -/
theorem IsCompactOperator.prodMap {E E' F F' : Type*} [Zero E] [TopologicalSpace E] [Zero E']
    [TopologicalSpace E'] [TopologicalSpace F] [TopologicalSpace F'] {f : E → F} {g : E' → F'}
    (hf : IsCompactOperator f) (hg : IsCompactOperator g) :
    IsCompactOperator (Prod.map f g) := by
  obtain ⟨K, hK, hfK⟩ := hf
  obtain ⟨L, hL, hgL⟩ := hg
  refine ⟨K ×ˢ L, hK.prod hL, ?_⟩
  rw [Set.preimage_prod_map_prod, ← Prod.mk_zero_zero]
  exact prod_mem_nhds hfK hgL

/-- If `B - A` and `B' - A'` are compact operators, then so is the difference
`B.prodMap B' - A.prodMap A'` of their product maps. -/
theorem IsCompactOperator.prodMap_sub_prodMap {R M M' N N' : Type*} [Ring R]
    [TopologicalSpace M] [AddCommGroup M] [Module R M] [TopologicalSpace M'] [AddCommGroup M']
    [Module R M'] [TopologicalSpace N] [AddCommGroup N] [Module R N] [IsTopologicalAddGroup N]
    [TopologicalSpace N'] [AddCommGroup N'] [Module R N'] [IsTopologicalAddGroup N']
    {A B : M →L[R] N} {A' B' : M' →L[R] N'} (h : IsCompactOperator ⇑(B - A))
    (h' : IsCompactOperator ⇑(B' - A')) :
    IsCompactOperator ⇑(B.prodMap B' - A.prodMap A') := by
  have e : ⇑(B.prodMap B' - A.prodMap A') = Prod.map ⇑(B - A) ⇑(B' - A') := by
    ext <;> simp
  rw [e]
  exact h.prodMap h'

/-- If `B i - A i` is a compact operator for each `i` in a finite index type, then so is the
difference `piMap B - piMap A` of the coordinatewise maps. -/
theorem IsCompactOperator.piMap_sub_piMap {R ι : Type*} [Ring R] [Finite ι] {M N : ι → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, TopologicalSpace (N i)] [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    [∀ i, IsTopologicalAddGroup (N i)] {A B : ∀ i, M i →L[R] N i}
    (h : ∀ i, IsCompactOperator ⇑(B i - A i)) :
    IsCompactOperator ⇑(ContinuousLinearMap.piMap B - ContinuousLinearMap.piMap A) := by
  have e : ⇑(ContinuousLinearMap.piMap B - ContinuousLinearMap.piMap A) =
      fun x i ↦ (⇑(B i - A i) ∘ ContinuousLinearMap.proj (R := R) (φ := M) i) x := by
    ext x i
    simp
  rw [e]
  exact IsCompactOperator.pi fun i ↦ (h i).comp_clm _
