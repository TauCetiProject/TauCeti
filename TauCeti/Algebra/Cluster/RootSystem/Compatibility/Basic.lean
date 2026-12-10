/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.RootSystem.Bipartite.Duality
public import TauCeti.LinearAlgebra.RootSystem.Component.Base

/-!
# The compatibility degree on almost-positive roots

Given a base `b` of a finite crystallographic reduced root system over a field of characteristic
zero, the compatibility degree `(α || β)` is the unique `ℕ`-valued function on pairs of
almost-positive roots `b.almostPosRoots` satisfying:
* `(-α_i || β) = max [β : α_i] 0` for every simple root `α_i` and `β ∈ b.almostPosRoots`;
* invariance under the bipartite almost-positive reflections `τ_x` (`x : Bool`).

Its construction reduces to each irreducible component using `RootPairing.componentPairing` and
`RootPairing.Base.componentBase`, and is independent of the chosen two-colouring of the Dynkin
diagram.

## Main definitions

* `RootPairing.Base.almostPosComponentEquiv`: identification of the almost-positive roots lying in
  an irreducible component `C` with the almost-positive roots of `b.componentBase C`.
* `RootPairing.Base.coloringComponent`: restriction of a Dynkin-diagram two-colouring to an
  irreducible component.
* `RootPairing.Base.compatibilityDegree`: the canonical compatibility degree `(α || β) : ℕ` on
  `b.almostPosRoots`.

## Main results

* `RootPairing.Base.existsUnique_compatibilityDegree`: existence and uniqueness of the
  compatibility degree on `b.almostPosRoots` for any two-colouring of the Dynkin diagram.
* `RootPairing.Base.compatibilityDegree_almostPosNegativeSimple`,
  `RootPairing.Base.compatibilityDegree_bipartiteAlmostPosReflection`: the defining axioms.
* `RootPairing.Base.compatibilityDegree_componentBase`: restriction to irreducible components.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §3 (Theorem 3.1).
-/

public noncomputable section

namespace RootPairing.Base

open TauCeti
open Bool (altBool altBool_eq_iff_even altBool_eq_not_iff_odd altBool_not altBool_succ altBool_zero)

/-! ### Component decomposition for almost-positive roots -/

section Components

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [Finite ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] (b : P.Base)

omit [P.IsCrystallographic] [P.IsReduced] in
omit [P.IsCrystallographic] [P.IsReduced] in
private lemma rootCoefficients_eq_extend_componentBase (C : P.Component) (r : C.supp) :
    b.rootCoefficients (r : ι) = fun k : b.support ↦
      open scoped Classical in
      if hk : (k : ι) ∈ C.supp then
        (b.componentBase C).rootCoefficients r
          ⟨⟨k, hk⟩, (b.mem_support_componentBase C).mpr k.property⟩
      else 0 := by
  classical
  refine b.rootCoefficients_eq_iff.mpr ?_
  let s : Finset b.support := Finset.univ.filter fun k : b.support ↦ (k : ι) ∈ C.supp
  let f : b.support → ℤ := fun k ↦
    if hk : (k : ι) ∈ C.supp then
      (b.componentBase C).rootCoefficients r
        ⟨⟨k, hk⟩, (b.mem_support_componentBase C).mpr k.property⟩
    else 0
  have hbij : ∑ k ∈ s, f k • P.root (k : ι) =
      ∑ j : (b.componentBase C).support,
        (b.componentBase C).rootCoefficients r j • P.root (j : ι) := by
    refine (Finset.sum_bij (s := Finset.univ)
      (fun j _ ↦ ⟨j.val.val, (b.mem_support_componentBase C).mp j.property⟩)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.val.property⟩)
      (fun j₁ _ j₂ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
      (fun k hk ↦ ⟨⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩,
        (b.mem_support_componentBase C).mpr k.property⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ by
        dsimp only [f]
        simp [j.val.property])).symm
  have hsub : ∑ k : b.support, f k • P.root (k : ι) = ∑ k ∈ s, f k • P.root (k : ι) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_).symm
    have hk' : ¬ (k : ι) ∈ C.supp := fun h ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
    dsimp only [f]
    simp [hk']
  have hsum := congrArg Subtype.val ((b.componentBase C).sum_rootCoefficients_smul_root r)
  rw [Submodule.coe_sum] at hsum
  simp only [Submodule.coe_smul_of_tower, P.coe_componentPairing_root] at hsum
  exact hsub.trans (hbij.trans hsum)

omit [P.IsCrystallographic] [P.IsReduced] in
/-- Simple-root coefficients in a component base agree with those in the ambient base. -/
theorem rootCoefficients_componentBase (C : P.Component) (r : C.supp)
    (j : (b.componentBase C).support) :
    (b.componentBase C).rootCoefficients r j =
      b.rootCoefficients (r : ι) ⟨j.val.val, (b.mem_support_componentBase C).mp j.property⟩ := by
  classical
  have h := congrFun (b.rootCoefficients_eq_extend_componentBase C r)
    ⟨j.val.val, (b.mem_support_componentBase C).mp j.property⟩
  simpa [j.val.property] using h.symm

omit [P.IsCrystallographic] [P.IsReduced] in
/-- A root has zero coefficient at every simple root in a different irreducible component. -/
theorem rootCoefficients_eq_zero_of_componentOf_ne {r : ι} {j : b.support}
    (h : P.componentOf r ≠ P.componentOf (j : ι)) :
    b.rootCoefficients r j = 0 := by
  classical
  let C := P.componentOf r
  have hr : r ∈ C.supp := rfl
  have hj : ¬ (j : ι) ∈ C.supp := fun hj' ↦
    h ((SimpleGraph.ConnectedComponent.mem_supp_iff C (j : ι)).mp hj').symm
  have hfun := congrFun (b.rootCoefficients_eq_extend_componentBase C ⟨r, hr⟩) j
  simpa [hj] using hfun

/-- The Dynkin diagram of an irreducible component base is connected. -/
theorem connected_diagramGraph_cartanMatrix_componentBase (C : P.Component) :
    (diagramGraph (b.componentBase C).cartanMatrix).Connected := by
  obtain ⟨j, hj, hjk⟩ := b.exists_mem_support_componentOf_eq C.nonempty_supp.some
  have hmem : j ∈ C.supp := by
    change P.componentOf j = C
    rw [hjk]
    exact C.nonempty_supp.some_mem
  have : Nonempty (b.componentBase C).support :=
    ⟨⟨⟨j, hmem⟩, (b.mem_support_componentBase C).mpr hj⟩⟩
  exact ⟨TauCeti.preconnected_diagramGraph_cartanMatrix (b.componentBase C)⟩

/-- Restrict a two-colouring of the Dynkin diagram to an irreducible component base. -/
def coloringComponent (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (C : P.Component) :
    (coxeterMatrixOfBase (P.componentPairing C) (b.componentBase C)).graph.Coloring Bool :=
  SimpleGraph.Coloring.mk
    (fun i ↦ c ⟨i.val.val, (b.mem_support_componentBase C).mp i.property⟩)
    fun {i j} hij ↦ by
      rw [RootPairing.graph_coxeterMatrixOfBase, diagramGraph_adj] at hij
      refine c.valid ?_
      rw [RootPairing.graph_coxeterMatrixOfBase, diagramGraph_adj]
      refine ⟨fun h ↦ hij.1 (Subtype.ext (Subtype.ext (Subtype.mk.inj h))), ?_⟩
      simpa only [← b.cartanMatrix_componentBase C] using hij.2

omit [P.IsReduced] in
@[simp]
theorem coloringComponent_apply (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (C : P.Component) (i : (b.componentBase C).support) :
    b.coloringComponent c C i = c ⟨i.val.val, (b.mem_support_componentBase C).mp i.property⟩ :=
  (rfl)

/-- Identification of the almost-positive roots lying in an irreducible component `C` with the
almost-positive roots of `b.componentBase C`. -/
def almostPosComponentEquiv (C : P.Component) :
    {α : b.almostPosRoots // (α : ι) ∈ C.supp} ≃ (b.componentBase C).almostPosRoots where
  toFun α := ⟨⟨(α.val : ι), α.property⟩, by
    rcases b.mem_almostPosRoots.mp α.val.property with hpos | ⟨j, hj⟩
    · exact (b.componentBase C).mem_almostPosRoots.mpr
        (Or.inl ((b.isPos_componentBase_iff C ⟨_, α.property⟩).mpr hpos))
    · have hjC : (j : ι) ∈ C.supp := by
        change P.componentOf (j : ι) = C
        rw [← P.componentOf_reflectionPerm j j, hj]
        exact α.property
      exact (b.componentBase C).mem_almostPosRoots.mpr
        (Or.inr ⟨⟨⟨j, hjC⟩, (b.mem_support_componentBase C).mpr j.property⟩,
          Subtype.ext (by simp [hj])⟩)⟩
  invFun α := ⟨⟨(α.val : ι), by
    rcases (b.componentBase C).mem_almostPosRoots.mp α.property with hpos | ⟨j, hj⟩
    · exact b.mem_almostPosRoots.mpr (Or.inl ((b.isPos_componentBase_iff C α.val).mp hpos))
    · refine b.mem_almostPosRoots.mpr
        (Or.inr ⟨⟨j.val.val, (b.mem_support_componentBase C).mp j.property⟩, ?_⟩)
      have hj' : ((P.componentPairing C).reflectionPerm j j : ι) = (α.val : ι) :=
        congrArg Subtype.val hj
      simpa only [P.coe_componentPairing_reflectionPerm] using hj'⟩,
    α.val.property⟩
  left_inv α := Subtype.ext (Subtype.ext rfl)
  right_inv α := Subtype.ext (Subtype.ext rfl)

omit [P.IsCrystallographic] [P.IsReduced] in
@[simp]
theorem coe_almostPosComponentEquiv (C : P.Component)
    (α : {α : b.almostPosRoots // (α : ι) ∈ C.supp}) :
    ((b.almostPosComponentEquiv C α : (b.componentBase C).almostPosRoots) : ι) = (α.val : ι) :=
  (rfl)

omit [P.IsCrystallographic] [P.IsReduced] in
@[simp]
theorem coe_almostPosComponentEquiv_symm (C : P.Component)
    (α : (b.componentBase C).almostPosRoots) :
    ((b.almostPosComponentEquiv C).symm α : ι) = (α : ι) :=
  (rfl)

omit [P.IsCrystallographic] [P.IsReduced] in
@[simp]
theorem almostPosComponentEquiv_symm_almostPosNegativeSimple (C : P.Component)
    (j : (b.componentBase C).support) :
    (b.almostPosComponentEquiv C).symm ((b.componentBase C).almostPosNegativeSimple j) =
      b.almostPosNegativeSimple ⟨j.val.val, (b.mem_support_componentBase C).mp j.property⟩ :=
  Subtype.ext (by simp [P.coe_componentPairing_reflectionPerm])

variable [DecidableEq ι]

private lemma rootCoefficients_bipartiteAlmostPosReflection_component_mem
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (C : P.Component)
    (α : (b.componentBase C).almostPosRoots) {k : b.support} (hk : (k : ι) ∈ C.supp) :
    b.rootCoefficients
        (b.bipartiteAlmostPosReflection c x ((b.almostPosComponentEquiv C).symm α) : ι) k =
      b.rootCoefficients
        ((b.almostPosComponentEquiv C).symm
          ((b.componentBase C).bipartiteAlmostPosReflection (b.coloringComponent c C) x α) : ι)
        k := by
  classical
  have hβC : P.componentOf ((b.almostPosComponentEquiv C).symm α : ι) = C := α.val.property
  let k' : (b.componentBase C).support := ⟨⟨k, hk⟩, (b.mem_support_componentBase C).mpr k.property⟩
  rw [b.coe_almostPosComponentEquiv_symm,
    (b.rootCoefficients_componentBase C _ k').symm]
  by_cases hck : c k = x
  · rw [b.rootCoefficients_bipartiteAlmostPosReflection_of_eq c hck,
      (b.componentBase C).rootCoefficients_bipartiteAlmostPosReflection_of_eq
        (b.coloringComponent c C) hck,
      b.coe_almostPosComponentEquiv_symm, b.rootCoefficients_componentBase C α.val k']
    congr 1
    let s : Finset b.support :=
      (Finset.univ.erase k).filter fun j : b.support ↦ (j : ι) ∈ C.supp
    have hsub : ∑ j ∈ Finset.univ.erase k,
        b.cartanMatrix j k * max (b.rootCoefficients (α.val : ι) j) 0 =
        ∑ j ∈ s, b.cartanMatrix j k * max (b.rootCoefficients (α.val : ι) j) 0 := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun j hju hj ↦ ?_).symm
      have hjC : P.componentOf (α.val : ι) ≠ P.componentOf (j : ι) := fun heq ↦
        hj (Finset.mem_filter.mpr ⟨hju, hβC ▸ heq.symm⟩)
      rw [b.rootCoefficients_eq_zero_of_componentOf_ne hjC, max_self, mul_zero]
    rw [hsub]
    refine (Finset.sum_bij (s := Finset.univ.erase k')
      (fun j _ ↦ ⟨j.val.val, (b.mem_support_componentBase C).mp j.property⟩)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨fun hjk ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext (Subtype.ext (Subtype.mk.inj hjk))),
          Finset.mem_univ _⟩, j.val.property⟩)
      (fun j₁ _ j₂ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
      (fun j hj ↦ ⟨⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩,
        (b.mem_support_componentBase C).mpr j.property⟩,
        Finset.mem_erase.mpr
          ⟨fun hjk ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
            (Subtype.ext (Subtype.mk.inj (Subtype.mk.inj hjk))), Finset.mem_univ _⟩, rfl⟩)
      (fun j _ ↦ by
        rw [← b.cartanMatrix_componentBase C j k',
          b.rootCoefficients_componentBase C α.val j])).symm
  · rw [b.rootCoefficients_bipartiteAlmostPosReflection_of_ne c hck,
      (b.componentBase C).rootCoefficients_bipartiteAlmostPosReflection_of_ne
        (b.coloringComponent c C) hck,
      b.coe_almostPosComponentEquiv_symm, b.rootCoefficients_componentBase C α.val k']

private lemma rootCoefficients_bipartiteAlmostPosReflection_component_notMem
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (C : P.Component)
    (α : (b.componentBase C).almostPosRoots) {k : b.support} (hk : ¬ (k : ι) ∈ C.supp) :
    b.rootCoefficients
        (b.bipartiteAlmostPosReflection c x ((b.almostPosComponentEquiv C).symm α) : ι) k =
      b.rootCoefficients
        ((b.almostPosComponentEquiv C).symm
          ((b.componentBase C).bipartiteAlmostPosReflection (b.coloringComponent c C) x α) : ι)
        k := by
  have hβC : P.componentOf ((b.almostPosComponentEquiv C).symm α : ι) = C := α.val.property
  have hk_ne : C ≠ P.componentOf (k : ι) := fun h ↦
    hk ((SimpleGraph.ConnectedComponent.mem_supp_iff C (k : ι)).mpr h.symm)
  let β' := (b.componentBase C).bipartiteAlmostPosReflection (b.coloringComponent c C) x α
  have hcoeff_rhs : b.rootCoefficients ((b.almostPosComponentEquiv C).symm β' : ι) k = 0 := by
    refine b.rootCoefficients_eq_zero_of_componentOf_ne ?_
    rw [b.coe_almostPosComponentEquiv_symm]
    exact ne_of_eq_of_ne β'.val.property hk_ne
  rw [hcoeff_rhs]
  by_cases hck : c k = x
  · rw [b.rootCoefficients_bipartiteAlmostPosReflection_of_eq c hck,
      b.coe_almostPosComponentEquiv_symm,
      b.rootCoefficients_eq_zero_of_componentOf_ne (hβC.symm ▸ hk_ne),
      neg_zero, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : P.componentOf (j : ι) = C
    · have hjk_ortho : P.IsOrthogonal (j : ι) k :=
        isOrthogonal_of_componentOf_ne (hj.symm ▸ hk_ne)
      rw [(b.cartanMatrix_apply_eq_zero_iff_pairing).mpr hjk_ortho.1, zero_mul]
    · rw [b.rootCoefficients_eq_zero_of_componentOf_ne (hβC.symm ▸ Ne.symm hj),
        max_self, mul_zero]
  · rw [b.rootCoefficients_bipartiteAlmostPosReflection_of_ne c hck,
      b.coe_almostPosComponentEquiv_symm,
      b.rootCoefficients_eq_zero_of_componentOf_ne (hβC.symm ▸ hk_ne)]

/-- Each bipartite reflection preserves the irreducible component of an almost-positive root and
agrees with the component bipartite reflection on `b.componentBase C`. -/
theorem bipartiteAlmostPosReflection_almostPosComponentEquiv_symm
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (C : P.Component)
    (α : (b.componentBase C).almostPosRoots) :
    b.bipartiteAlmostPosReflection c x ((b.almostPosComponentEquiv C).symm α) =
      (b.almostPosComponentEquiv C).symm
        ((b.componentBase C).bipartiteAlmostPosReflection (b.coloringComponent c C) x α) := by
  classical
  apply b.rootCoefficients_coe_almostPosRoots_injective
  ext k
  by_cases hk : (k : ι) ∈ C.supp
  · exact b.rootCoefficients_bipartiteAlmostPosReflection_component_mem c x C α hk
  · exact b.rootCoefficients_bipartiteAlmostPosReflection_component_notMem c x C α hk

/-- Each bipartite almost-positive reflection preserves the irreducible component of a root. -/
@[simp]
theorem componentOf_bipartiteAlmostPosReflection
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (α : b.almostPosRoots) :
    P.componentOf (b.bipartiteAlmostPosReflection c x α : ι) = P.componentOf (α : ι) := by
  let C := P.componentOf (α : ι)
  let αC := b.almostPosComponentEquiv C ⟨α, rfl⟩
  have hα : α = (b.almostPosComponentEquiv C).symm αC := by simp [αC]
  rw [hα, b.bipartiteAlmostPosReflection_almostPosComponentEquiv_symm,
    b.coe_almostPosComponentEquiv_symm]
  exact ((b.componentBase C).bipartiteAlmostPosReflection
    (b.coloringComponent c C) x αC).val.property

/-- An alternating walk on `b.almostPosRoots` agrees with the alternating walk on
`b.componentBase C`. -/
theorem almostPosWalk_almostPosComponentEquiv_symm
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (m : ℕ) (C : P.Component)
    (α : (b.componentBase C).almostPosRoots) :
    b.almostPosWalk c x m ((b.almostPosComponentEquiv C).symm α) =
      (b.almostPosComponentEquiv C).symm
        ((b.componentBase C).almostPosWalk (b.coloringComponent c C) x m α) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [almostPosWalk_succ, almostPosWalk_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih,
      b.bipartiteAlmostPosReflection_almostPosComponentEquiv_symm]

/-- Any element of `⟨τ_true, τ_false⟩` preserves each component and restricts to an element of the
component bipartite closure. -/
private theorem exists_mem_closure_component_of_mem_closure
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {g : Equiv.Perm b.almostPosRoots}
    (hg : g ∈ Subgroup.closure
      ({b.bipartiteAlmostPosReflection c true, b.bipartiteAlmostPosReflection c false} :
        Set (Equiv.Perm b.almostPosRoots)))
    (C : P.Component) :
    ∃ gC ∈ Subgroup.closure
      ({(b.componentBase C).bipartiteAlmostPosReflection (b.coloringComponent c C) true,
        (b.componentBase C).bipartiteAlmostPosReflection (b.coloringComponent c C) false} :
        Set (Equiv.Perm (b.componentBase C).almostPosRoots)),
      ∀ α : (b.componentBase C).almostPosRoots,
        g ((b.almostPosComponentEquiv C).symm α) = (b.almostPosComponentEquiv C).symm (gC α) := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ⟨_, Subgroup.subset_closure (Set.mem_insert _ _), fun α ↦
        b.bipartiteAlmostPosReflection_almostPosComponentEquiv_symm c true C α⟩
    · rw [Set.mem_singleton_iff.mp hx]
      exact ⟨_, Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)), fun α ↦
        b.bipartiteAlmostPosReflection_almostPosComponentEquiv_symm c false C α⟩
  | one => exact ⟨1, Subgroup.one_mem _, fun _ ↦ rfl⟩
  | mul _ _ _ _ ih₁ ih₂ =>
    obtain ⟨g₁, hg₁, h₁⟩ := ih₁
    obtain ⟨g₂, hg₂, h₂⟩ := ih₂
    exact ⟨g₁ * g₂, Subgroup.mul_mem _ hg₁ hg₂, fun α ↦ by simp [h₁, h₂]⟩
  | inv _ _ ih =>
    obtain ⟨gC, hgC, h⟩ := ih
    refine ⟨gC⁻¹, Subgroup.inv_mem _ hgC, fun α ↦ ?_⟩
    rw [Equiv.Perm.inv_def, Equiv.Perm.inv_def, Equiv.symm_apply_eq, h, Equiv.apply_symm_apply]

private theorem componentOf_mem_closure_bipartiteAlmostPosReflection
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {g : Equiv.Perm b.almostPosRoots}
    (hg : g ∈ Subgroup.closure
      ({b.bipartiteAlmostPosReflection c true, b.bipartiteAlmostPosReflection c false} :
        Set (Equiv.Perm b.almostPosRoots)))
    (γ : b.almostPosRoots) : P.componentOf (g γ : ι) = P.componentOf (γ : ι) := by
  induction hg using Subgroup.closure_induction generalizing γ with
  | mem _ hx =>
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact b.componentOf_bipartiteAlmostPosReflection c true γ
    · rw [Set.mem_singleton_iff.mp hx]
      exact b.componentOf_bipartiteAlmostPosReflection c false γ
  | one => rfl
  | mul _ _ _ _ ih₁ ih₂ => rw [Equiv.Perm.mul_apply, ih₁, ih₂]
  | inv g₁ _ ih => simpa using (ih (g₁⁻¹ γ)).symm

/-- Every almost-positive root lies in the `⟨τ_true, τ_false⟩`-orbit of some negative simple
root, without requiring connectedness of the Dynkin diagram. -/
theorem exists_mem_closure_bipartiteAlmostPosReflection_apply_almostPosNegativeSimple
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (α : b.almostPosRoots) :
    ∃ (i : b.support) (g : Equiv.Perm b.almostPosRoots),
      g ∈ Subgroup.closure
        ({b.bipartiteAlmostPosReflection c true, b.bipartiteAlmostPosReflection c false} :
          Set (Equiv.Perm b.almostPosRoots)) ∧
      g (b.almostPosNegativeSimple i) = α := by
  let C := P.componentOf (α : ι)
  let αC := b.almostPosComponentEquiv C ⟨α, rfl⟩
  obtain ⟨j, m, _, hm⟩ :=
    (b.componentBase C).exists_almostPosChain_eq (b.coloringComponent c C)
      (b.connected_diagramGraph_cartanMatrix_componentBase C) αC
  let i : b.support := ⟨j.val.val, (b.mem_support_componentBase C).mp j.property⟩
  refine ⟨i, b.almostPosWalk c (c i) m, b.almostPosWalk_mem_closure c (c i) m, ?_⟩
  rw [← b.almostPosComponentEquiv_symm_almostPosNegativeSimple C j,
    b.almostPosWalk_almostPosComponentEquiv_symm]
  have hcol : b.coloringComponent c C j = c i := rfl
  rw [← hcol, ← almostPosChain_def, hm]
  exact Subtype.ext rfl

/-- If `g ∈ ⟨τ_true, τ_false⟩` sends `-α_i` to `-α_j`, then it identifies the `i`-th root
coefficient of any `β : b.almostPosRoots` with the `j`-th root coefficient of `g β`. -/
theorem rootCoefficients_apply_eq_of_bipartiteClosure
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (i j : b.support)
    {g : Equiv.Perm b.almostPosRoots}
    (hg : g ∈ Subgroup.closure
      ({b.bipartiteAlmostPosReflection c true, b.bipartiteAlmostPosReflection c false} :
        Set (Equiv.Perm b.almostPosRoots)))
    (hgj : g (b.almostPosNegativeSimple i) = b.almostPosNegativeSimple j)
    (β : b.almostPosRoots) :
    b.rootCoefficients (g β : ι) j = b.rootCoefficients (β : ι) i := by
  let C := P.componentOf (i : ι)
  obtain ⟨gC, hgC, hmap⟩ := b.exists_mem_closure_component_of_mem_closure c hg C
  have hj_comp : P.componentOf (j : ι) = C := by
    have hcomp := b.componentOf_mem_closure_bipartiteAlmostPosReflection c hg
      (b.almostPosNegativeSimple i)
    rw [hgj] at hcomp
    simpa only [coe_almostPosNegativeSimple, P.componentOf_reflectionPerm] using hcomp
  by_cases hβ : (β : ι) ∈ C.supp
  · let iC : (b.componentBase C).support :=
      ⟨⟨i, by change P.componentOf (i : ι) = C; rfl⟩,
        (b.mem_support_componentBase C).mpr i.property⟩
    let jC : (b.componentBase C).support :=
      ⟨⟨j, hj_comp⟩, (b.mem_support_componentBase C).mpr j.property⟩
    let βC : (b.componentBase C).almostPosRoots := b.almostPosComponentEquiv C ⟨β, hβ⟩
    have hgjC : gC ((b.componentBase C).almostPosNegativeSimple iC) =
        (b.componentBase C).almostPosNegativeSimple jC := by
      apply (b.almostPosComponentEquiv C).symm.injective
      apply Subtype.ext
      change ((b.almostPosComponentEquiv C).symm
          (gC ((b.componentBase C).almostPosNegativeSimple iC)) : b.almostPosRoots) =
        ((b.almostPosComponentEquiv C).symm
          ((b.componentBase C).almostPosNegativeSimple jC) : b.almostPosRoots)
      rw [← hmap ((b.componentBase C).almostPosNegativeSimple iC)]
      simpa only [b.almostPosComponentEquiv_symm_almostPosNegativeSimple] using hgj
    have hcoeff := (b.componentBase C).rootCoefficients_apply_eq_of_mem_closure
      (b.coloringComponent c C) (b.connected_diagramGraph_cartanMatrix_componentBase C)
      iC jC hgC hgjC βC
    have hβ_eq : (β : ι) = (βC : ι) := rfl
    calc b.rootCoefficients (g β : ι) j
        = (b.componentBase C).rootCoefficients (gC βC).val jC := by
            have hgβ : g β = ((b.almostPosComponentEquiv C).symm (gC βC) : b.almostPosRoots) := by
              simpa [βC] using hmap βC
            rw [hgβ, b.coe_almostPosComponentEquiv_symm]
            exact (b.rootCoefficients_componentBase C (gC βC).val jC).symm
      _ = (b.componentBase C).rootCoefficients βC.val iC := hcoeff
      _ = b.rootCoefficients (β : ι) i := by
            rw [b.rootCoefficients_componentBase C βC.val iC, hβ_eq]
  · have hβ_ne : P.componentOf (β : ι) ≠ P.componentOf (i : ι) := fun h ↦
      hβ (by change P.componentOf (β : ι) = C; exact h)
    have hgβ_ne : P.componentOf (g β : ι) ≠ P.componentOf (j : ι) := by
      rw [b.componentOf_mem_closure_bipartiteAlmostPosReflection c hg β, hj_comp]
      exact hβ_ne
    rw [b.rootCoefficients_eq_zero_of_componentOf_ne hgβ_ne,
      b.rootCoefficients_eq_zero_of_componentOf_ne hβ_ne]

end Components

/-! ### Existence, uniqueness, and colouring independence of the compatibility degree -/

section CompatibilityDegree

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [Finite ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] (b : P.Base)

/-- Auxiliary compatibility degree constructed from a fixed two-colouring of the Dynkin diagram. -/
private def compatibilityDegreeOfColoring [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (α β : b.almostPosRoots) : ℕ :=
  let h := b.exists_mem_closure_bipartiteAlmostPosReflection_apply_almostPosNegativeSimple c α
  let i := h.choose
  let g := h.choose_spec.choose
  (b.rootCoefficients (g⁻¹ β : ι) i).toNat

private theorem compatibilityDegreeOfColoring_eq_of_mem_closure [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {i : b.support}
    {g : Equiv.Perm b.almostPosRoots}
    (hg : g ∈ Subgroup.closure
      ({b.bipartiteAlmostPosReflection c true, b.bipartiteAlmostPosReflection c false} :
        Set (Equiv.Perm b.almostPosRoots)))
    {α : b.almostPosRoots} (hα : g (b.almostPosNegativeSimple i) = α) (β : b.almostPosRoots) :
    b.compatibilityDegreeOfColoring c α β = (b.rootCoefficients (g⁻¹ β : ι) i).toNat := by
  let hex := b.exists_mem_closure_bipartiteAlmostPosReflection_apply_almostPosNegativeSimple c α
  let i₀ := hex.choose
  let g₀ := hex.choose_spec.choose
  have hg₀ : g₀ ∈ Subgroup.closure
      ({b.bipartiteAlmostPosReflection c true, b.bipartiteAlmostPosReflection c false} :
        Set (Equiv.Perm b.almostPosRoots)) := hex.choose_spec.choose_spec.1
  have hα₀ : g₀ (b.almostPosNegativeSimple i₀) = α := hex.choose_spec.choose_spec.2
  have hdiff : (g₀⁻¹ * g) (b.almostPosNegativeSimple i) = b.almostPosNegativeSimple i₀ := by
    rw [Equiv.Perm.mul_apply, hα, ← hα₀, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  have hmem : g₀⁻¹ * g ∈ Subgroup.closure
      ({b.bipartiteAlmostPosReflection c true, b.bipartiteAlmostPosReflection c false} :
        Set (Equiv.Perm b.almostPosRoots)) :=
    Subgroup.mul_mem _ (Subgroup.inv_mem _ hg₀) hg
  have hcoeff := b.rootCoefficients_apply_eq_of_bipartiteClosure c i i₀ hmem hdiff (g⁻¹ β)
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hcoeff
  change (b.rootCoefficients ((g₀.symm β) : ι) i₀).toNat =
    (b.rootCoefficients ((g.symm β) : ι) i).toNat
  rw [hcoeff]

private theorem compatibilityDegreeOfColoring_almostPosNegativeSimple [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (i : b.support) (β : b.almostPosRoots) :
    b.compatibilityDegreeOfColoring c (b.almostPosNegativeSimple i) β =
      (b.rootCoefficients (β : ι) i).toNat := by
  simpa using b.compatibilityDegreeOfColoring_eq_of_mem_closure c (Subgroup.one_mem _)
    (Equiv.Perm.one_apply _) β

private theorem compatibilityDegreeOfColoring_bipartiteAlmostPosReflection [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (α β : b.almostPosRoots) :
    b.compatibilityDegreeOfColoring c
        (b.bipartiteAlmostPosReflection c x α) (b.bipartiteAlmostPosReflection c x β) =
      b.compatibilityDegreeOfColoring c α β := by
  obtain ⟨i, g, hg, hα⟩ :=
    b.exists_mem_closure_bipartiteAlmostPosReflection_apply_almostPosNegativeSimple c α
  have hτ : b.bipartiteAlmostPosReflection c x ∈ Subgroup.closure
      ({b.bipartiteAlmostPosReflection c true, b.bipartiteAlmostPosReflection c false} :
        Set (Equiv.Perm b.almostPosRoots)) :=
    Subgroup.subset_closure (by cases x <;> simp)
  have hα' : (b.bipartiteAlmostPosReflection c x * g) (b.almostPosNegativeSimple i) =
      b.bipartiteAlmostPosReflection c x α := by
    rw [Equiv.Perm.mul_apply, hα]
  rw [b.compatibilityDegreeOfColoring_eq_of_mem_closure c (Subgroup.mul_mem _ hτ hg) hα',
    b.compatibilityDegreeOfColoring_eq_of_mem_closure c hg hα]
  simp [mul_inv_rev]

private theorem compatibilityDegreeOfColoring_eq_zero_of_componentOf_ne [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {α β : b.almostPosRoots}
    (h : P.componentOf (α : ι) ≠ P.componentOf (β : ι)) :
    b.compatibilityDegreeOfColoring c α β = 0 := by
  obtain ⟨i, g, hg, hα⟩ :=
    b.exists_mem_closure_bipartiteAlmostPosReflection_apply_almostPosNegativeSimple c α
  rw [b.compatibilityDegreeOfColoring_eq_of_mem_closure c hg hα]
  have hi : P.componentOf (i : ι) = P.componentOf (α : ι) := by
    have hcomp := b.componentOf_mem_closure_bipartiteAlmostPosReflection c hg
      (b.almostPosNegativeSimple i)
    rw [hα, coe_almostPosNegativeSimple, P.componentOf_reflectionPerm] at hcomp
    exact hcomp.symm
  have hginv : P.componentOf ((g⁻¹ β : b.almostPosRoots) : ι) = P.componentOf (β : ι) :=
    b.componentOf_mem_closure_bipartiteAlmostPosReflection c (Subgroup.inv_mem _ hg) β
  rw [b.rootCoefficients_eq_zero_of_componentOf_ne (by rw [hginv, hi]; exact h.symm)]
  rfl

private theorem existsUnique_compatibilityDegreeOfColoring [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) :
    ∃! f : b.almostPosRoots → b.almostPosRoots → ℕ,
      (∀ i β, f (b.almostPosNegativeSimple i) β = (b.rootCoefficients (β : ι) i).toNat) ∧
      ∀ x α β, f (b.bipartiteAlmostPosReflection c x α) (b.bipartiteAlmostPosReflection c x β) =
        f α β := by
  refine ⟨b.compatibilityDegreeOfColoring c,
    ⟨b.compatibilityDegreeOfColoring_almostPosNegativeSimple c,
      b.compatibilityDegreeOfColoring_bipartiteAlmostPosReflection c⟩,
    fun f ⟨hneg, hτ⟩ ↦ ?_⟩
  funext α β
  have hclosure : ∀ g ∈ Subgroup.closure
      ({b.bipartiteAlmostPosReflection c true, b.bipartiteAlmostPosReflection c false} :
        Set (Equiv.Perm b.almostPosRoots)),
      ∀ u v, f (g u) (g v) = f u v := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem _ hx =>
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact hτ true
      · rw [Set.mem_singleton_iff.mp hx]; exact hτ false
    | one => intro _ _; rfl
    | mul _ _ _ _ ih₁ ih₂ => intro u v; simp [ih₁, ih₂]
    | inv g₁ _ ih =>
      intro u v
      have h' := ih (g₁⁻¹ u) (g₁⁻¹ v)
      simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using h'.symm
  obtain ⟨i, g, hg, hα⟩ :=
    b.exists_mem_closure_bipartiteAlmostPosReflection_apply_almostPosNegativeSimple c α
  rw [b.compatibilityDegreeOfColoring_eq_of_mem_closure c hg hα, ← hneg i (g⁻¹ β),
    ← hclosure g hg (b.almostPosNegativeSimple i) (g⁻¹ β), hα]
  simp

/-- On a connected graph, any two 2-colourings either coincide or are complements of each other. -/
private theorem coloring_eq_or_eq_not_of_reachable {V : Type*} {G : SimpleGraph V}
    (c₁ c₂ : G.Coloring Bool) {u v : V} (h : G.Reachable u v) :
    (c₂ u = c₁ u ∧ c₂ v = c₁ v) ∨ (c₂ u = !(c₁ u) ∧ c₂ v = !(c₁ v)) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => cases h₁ : c₁ _ <;> cases h₂ : c₂ _ <;> simp
  | @cons a b' c' hab _ ih =>
    have hc₁ : c₁ b' = !(c₁ a) := Bool.eq_not_iff.mpr (c₁.valid hab).symm
    have hc₂ : c₂ b' = !(c₂ a) := Bool.eq_not_iff.mpr (c₂.valid hab).symm
    rcases ih with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · left; refine ⟨?_, hc⟩; rw [hc₁] at hb; simpa [hc₂] using congrArg Bool.not hb
    · right; refine ⟨?_, hc⟩; rw [hc₁] at hb; simpa [hc₂] using congrArg Bool.not hb

/-- A two-colouring agrees with a second two-colouring up to a constant flip on each irreducible
component of `P`. -/
private theorem exists_coloring_eq_on_component
    (c₁ c₂ : (coxeterMatrixOfBase P b).graph.Coloring Bool) (C : P.Component) :
    ∃ s : Bool, ∀ i : (b.componentBase C).support,
      b.coloringComponent c₂ C i =
        if s then !(b.coloringComponent c₁ C i) else b.coloringComponent c₁ C i := by
  classical
  have hconn := b.connected_diagramGraph_cartanMatrix_componentBase C
  let i₀ : (b.componentBase C).support := hconn.nonempty.some
  let s : Bool := decide (b.coloringComponent c₂ C i₀ ≠ b.coloringComponent c₁ C i₀)
  refine ⟨s, fun i ↦ ?_⟩
  have hreach : (coxeterMatrixOfBase (P.componentPairing C) (b.componentBase C)).graph.Reachable
      i₀ i := by
    rw [RootPairing.graph_coxeterMatrixOfBase]
    exact hconn.preconnected i₀ i
  rcases coloring_eq_or_eq_not_of_reachable (b.coloringComponent c₁ C)
      (b.coloringComponent c₂ C) hreach with ⟨h0, hi⟩ | ⟨h0, hi⟩
  · simp [s, h0, hi]
  · simp [s, h0, hi]

/-- Any two two-colourings of the Dynkin diagram produce the exact same compatibility degree. -/
private theorem compatibilityDegreeOfColoring_eq [DecidableEq ι]
    (c₁ c₂ : (coxeterMatrixOfBase P b).graph.Coloring Bool) :
    b.compatibilityDegreeOfColoring c₁ = b.compatibilityDegreeOfColoring c₂ := by
  refine (b.existsUnique_compatibilityDegreeOfColoring c₂).unique ?_
    ⟨b.compatibilityDegreeOfColoring_almostPosNegativeSimple c₂,
      b.compatibilityDegreeOfColoring_bipartiteAlmostPosReflection c₂⟩
  refine ⟨b.compatibilityDegreeOfColoring_almostPosNegativeSimple c₁, fun x α β ↦ ?_⟩
  by_cases hcomp : P.componentOf (α : ι) = P.componentOf (β : ι)
  · let C := P.componentOf (α : ι)
    let αC := b.almostPosComponentEquiv C ⟨α, rfl⟩
    let βC := b.almostPosComponentEquiv C ⟨β, hcomp.symm⟩
    have hα : α = (b.almostPosComponentEquiv C).symm αC := by simp [αC]
    have hβ : β = (b.almostPosComponentEquiv C).symm βC := by simp [βC]
    obtain ⟨s, hs⟩ := b.exists_coloring_eq_on_component c₁ c₂ C
    have hcomp_refl (y : Bool) (γ : (b.componentBase C).almostPosRoots) :
        (b.componentBase C).bipartiteAlmostPosReflection (b.coloringComponent c₂ C) y γ =
          (b.componentBase C).bipartiteAlmostPosReflection (b.coloringComponent c₁ C)
            (if s then !y else y) γ := by
      apply (b.componentBase C).rootCoefficients_coe_almostPosRoots_injective
      ext k
      have hk := hs k
      by_cases hck : b.coloringComponent c₂ C k = y
      · have hck' : b.coloringComponent c₁ C k = if s then !y else y := by
          cases s <;> simp_all
        dsimp only
        rw [(b.componentBase C).rootCoefficients_bipartiteAlmostPosReflection_of_eq
            (b.coloringComponent c₂ C) hck,
          (b.componentBase C).rootCoefficients_bipartiteAlmostPosReflection_of_eq
            (b.coloringComponent c₁ C) hck']
      · have hck' : b.coloringComponent c₁ C k ≠ if s then !y else y := by
          cases s <;> simp_all
        dsimp only
        rw [(b.componentBase C).rootCoefficients_bipartiteAlmostPosReflection_of_ne
            (b.coloringComponent c₂ C) hck,
          (b.componentBase C).rootCoefficients_bipartiteAlmostPosReflection_of_ne
            (b.coloringComponent c₁ C) hck']
    rw [hα, hβ, b.bipartiteAlmostPosReflection_almostPosComponentEquiv_symm,
      b.bipartiteAlmostPosReflection_almostPosComponentEquiv_symm, hcomp_refl, hcomp_refl,
      ← b.bipartiteAlmostPosReflection_almostPosComponentEquiv_symm,
      ← b.bipartiteAlmostPosReflection_almostPosComponentEquiv_symm,
      b.compatibilityDegreeOfColoring_bipartiteAlmostPosReflection]
  · rw [b.compatibilityDegreeOfColoring_eq_zero_of_componentOf_ne c₁ hcomp,
      b.compatibilityDegreeOfColoring_eq_zero_of_componentOf_ne c₁ (by simpa using hcomp)]

/-- The **compatibility degree** `(α || β)` on `b.almostPosRoots`, uniquely characterized by
`(-α_i || β) = max [β : α_i] 0` and invariance under the bipartite reflections `τ_x`. -/
def compatibilityDegree (α β : b.almostPosRoots) : ℕ :=
  open scoped Classical in
  b.compatibilityDegreeOfColoring
    (RootPairing.nonempty_coloring_graph_coxeterMatrixOfBase P b).some α β

/-- Compatibility degree from a negative simple root: `(-α_i || β) = max [β : α_i] 0`. -/
theorem compatibilityDegree_almostPosNegativeSimple (i : b.support) (β : b.almostPosRoots) :
    b.compatibilityDegree (b.almostPosNegativeSimple i) β =
      (b.rootCoefficients (β : ι) i).toNat := by
  classical
  exact b.compatibilityDegreeOfColoring_almostPosNegativeSimple _ i β

/-- Compatibility degree is invariant under every bipartite reflection `τ_x`. -/
@[simp]
theorem compatibilityDegree_bipartiteAlmostPosReflection [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (α β : b.almostPosRoots) :
    b.compatibilityDegree (b.bipartiteAlmostPosReflection c x α)
        (b.bipartiteAlmostPosReflection c x β) =
      b.compatibilityDegree α β := by
  have heq := b.compatibilityDegreeOfColoring_eq
    (RootPairing.nonempty_coloring_graph_coxeterMatrixOfBase P b).some c
  have hcomp : ∀ u v, b.compatibilityDegree u v = b.compatibilityDegreeOfColoring c u v :=
    fun u v ↦ by
      simp only [compatibilityDegree]
      convert congrFun (congrFun heq u) v
  rw [hcomp, hcomp]
  exact b.compatibilityDegreeOfColoring_bipartiteAlmostPosReflection c x α β

/-- Compatibility degree is invariant under the subgroup generated by `τ_true` and `τ_false`. -/
theorem compatibilityDegree_eq_of_mem_closure [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {g : Equiv.Perm b.almostPosRoots}
    (hg : g ∈ Subgroup.closure
      ({b.bipartiteAlmostPosReflection c true, b.bipartiteAlmostPosReflection c false} :
        Set (Equiv.Perm b.almostPosRoots)))
    (α β : b.almostPosRoots) :
    b.compatibilityDegree (g α) (g β) = b.compatibilityDegree α β := by
  induction hg using Subgroup.closure_induction generalizing α β with
  | mem _ hx =>
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact b.compatibilityDegree_bipartiteAlmostPosReflection c true α β
    · rw [Set.mem_singleton_iff.mp hx]
      exact b.compatibilityDegree_bipartiteAlmostPosReflection c false α β
  | one => rfl
  | mul _ _ _ _ ih₁ ih₂ =>
    simp only [Equiv.Perm.mul_apply]
    rw [ih₁, ih₂]
  | inv g₁ _ ih =>
    have h' := ih (g₁⁻¹ α) (g₁⁻¹ β)
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using h'.symm

/-- **Uniqueness of the compatibility degree** (Fomin–Zelevinsky II, Theorem 3.1(1)): for any
two-colouring `c` of the Dynkin diagram, `b.compatibilityDegree` is the unique function
`b.almostPosRoots → b.almostPosRoots → ℕ` satisfying `(-α_i || β) = max [β : α_i] 0` and
`τ_x`-invariance. -/
theorem existsUnique_compatibilityDegree [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) :
    ∃! f : b.almostPosRoots → b.almostPosRoots → ℕ,
      (∀ i β, f (b.almostPosNegativeSimple i) β = (b.rootCoefficients (β : ι) i).toNat) ∧
      ∀ x α β, f (b.bipartiteAlmostPosReflection c x α) (b.bipartiteAlmostPosReflection c x β) =
        f α β := by
  obtain ⟨_, _, hunique⟩ := b.existsUnique_compatibilityDegreeOfColoring c
  refine ⟨b.compatibilityDegree, ⟨b.compatibilityDegree_almostPosNegativeSimple,
    b.compatibilityDegree_bipartiteAlmostPosReflection c⟩, fun f hf ↦ ?_⟩
  exact (hunique f hf).trans (hunique _ ⟨b.compatibilityDegree_almostPosNegativeSimple,
    b.compatibilityDegree_bipartiteAlmostPosReflection c⟩).symm

@[simp]
theorem compatibilityDegree_almostPosNegativeSimple_almostPosNegativeSimple (i j : b.support) :
    b.compatibilityDegree (b.almostPosNegativeSimple i) (b.almostPosNegativeSimple j) = 0 := by
  classical
  rw [compatibilityDegree_almostPosNegativeSimple, coe_almostPosNegativeSimple,
    b.rootCoefficients_reflectionPerm_self, b.rootCoefficients_coe, Pi.neg_apply, Pi.single_apply]
  split_ifs <;> decide

@[simp]
theorem compatibilityDegree_almostPosNegativeSimple_almostPosSimple [DecidableEq ι]
    (i j : b.support) :
    b.compatibilityDegree (b.almostPosNegativeSimple i) (b.almostPosSimple j) =
      if i = j then 1 else 0 := by
  rw [compatibilityDegree_almostPosNegativeSimple, coe_almostPosSimple, b.rootCoefficients_coe,
    Pi.single_apply, eq_comm]
  split_ifs <;> decide

@[simp]
theorem compatibilityDegree_self (α : b.almostPosRoots) :
    b.compatibilityDegree α α = 0 := by
  classical
  let c := (RootPairing.nonempty_coloring_graph_coxeterMatrixOfBase P b).some
  obtain ⟨i, g, hg, rfl⟩ :=
    b.exists_mem_closure_bipartiteAlmostPosReflection_apply_almostPosNegativeSimple c α
  rw [b.compatibilityDegree_eq_of_mem_closure c hg,
    compatibilityDegree_almostPosNegativeSimple_almostPosNegativeSimple]

/-- Almost-positive roots in distinct irreducible components have compatibility degree zero. -/
theorem compatibilityDegree_eq_zero_of_componentOf_ne {α β : b.almostPosRoots}
    (h : P.componentOf (α : ι) ≠ P.componentOf (β : ι)) :
    b.compatibilityDegree α β = 0 := by
  classical
  exact b.compatibilityDegreeOfColoring_eq_zero_of_componentOf_ne _ h

/-- Restricting to an irreducible component preserves the compatibility degree. -/
theorem compatibilityDegree_componentBase (C : P.Component)
    (α β : (b.componentBase C).almostPosRoots) :
    (b.componentBase C).compatibilityDegree α β =
      b.compatibilityDegree ((b.almostPosComponentEquiv C).symm α)
        ((b.almostPosComponentEquiv C).symm β) := by
  classical
  let c := (RootPairing.nonempty_coloring_graph_coxeterMatrixOfBase P b).some
  let f : (b.componentBase C).almostPosRoots → (b.componentBase C).almostPosRoots → ℕ :=
    fun x y ↦ b.compatibilityDegree ((b.almostPosComponentEquiv C).symm x)
      ((b.almostPosComponentEquiv C).symm y)
  have hf : f = (b.componentBase C).compatibilityDegree :=
    ((b.componentBase C).existsUnique_compatibilityDegree (b.coloringComponent c C)).unique
      ⟨fun i y ↦ by
        dsimp only [f]
        rw [b.almostPosComponentEquiv_symm_almostPosNegativeSimple,
          b.compatibilityDegree_almostPosNegativeSimple, b.coe_almostPosComponentEquiv_symm,
          b.rootCoefficients_componentBase C y.val i],
        fun x u v ↦ by
          dsimp only [f]
          rw [← b.bipartiteAlmostPosReflection_almostPosComponentEquiv_symm,
            ← b.bipartiteAlmostPosReflection_almostPosComponentEquiv_symm,
            b.compatibilityDegree_bipartiteAlmostPosReflection]⟩
      ⟨(b.componentBase C).compatibilityDegree_almostPosNegativeSimple,
        (b.componentBase C).compatibilityDegree_bipartiteAlmostPosReflection
          (b.coloringComponent c C)⟩
  exact congrFun (congrFun hf.symm α) β

end CompatibilityDegree

end RootPairing.Base
