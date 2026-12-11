/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.RootSystem.Bipartite.Duality
public import TauCeti.LinearAlgebra.RootSystem.Component.Coefficients
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Bipartite.Coloring
import TauCeti.GroupTheory.GroupAction.Closure

/-!
# Bipartite reflections and irreducible components

Given a base `b` of a finite crystallographic reduced root system over a field of characteristic
zero and a two-colouring `c` of its Dynkin diagram, the bipartite reflections `τ_x` preserve the
irreducible component of each almost-positive root and restrict on a component `C` to the
bipartite reflections of `b.componentBase C` for the restricted colouring
`b.coloringComponent c C`. The connected-diagram orbit results therefore extend to arbitrary
Dynkin diagrams.

## Main results

* `RootPairing.Base.bipartiteAlmostPosReflection_almostPosComponentEquiv_symm`: `τ_x` agrees with
  the component bipartite reflection on each irreducible component.
* `RootPairing.Base.componentOf_bipartiteAlmostPosReflection`: `τ_x` preserves components.
* `RootPairing.Base.exists_mem_closure_bipartiteAlmostPosReflection_apply_almostPosNegativeSimple`:
  every `⟨τ_true, τ_false⟩`-orbit meets the negative simple roots.
* `RootPairing.Base.rootCoefficients_apply_eq_of_mem_closure`: an element of `⟨τ_true, τ_false⟩`
  sending `-α_i` to `-α_j` matches the `i`-th coefficient of `β` with the `j`-th coefficient of
  its image.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §3 (Theorem 3.1).
-/

public noncomputable section

namespace RootPairing.Base

open TauCeti

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [Finite ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] [DecidableEq ι] (b : P.Base)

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
  have hβC : P.componentOf (α : ι) = C :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp α.val.property
  let k' : (b.componentBase C).support := ⟨⟨k, hk⟩, (b.mem_support_componentBase C).mpr k.property⟩
  rw [b.coe_almostPosComponentEquiv_symm,
    (b.rootCoefficients_componentBase C _ k').symm]
  by_cases hck : c k = x
  · have hck' : b.coloringComponent c C k' = x := by rwa [coloringComponent_apply]
    rw [b.rootCoefficients_bipartiteAlmostPosReflection_of_eq c hck,
      (b.componentBase C).rootCoefficients_bipartiteAlmostPosReflection_of_eq
        (b.coloringComponent c C) hck',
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
  · have hck' : b.coloringComponent c C k' ≠ x := by rwa [coloringComponent_apply]
    rw [b.rootCoefficients_bipartiteAlmostPosReflection_of_ne c hck,
      (b.componentBase C).rootCoefficients_bipartiteAlmostPosReflection_of_ne
        (b.coloringComponent c C) hck',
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
  have hβC : P.componentOf (α : ι) = C :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp α.val.property
  have hk_ne : C ≠ P.componentOf (k : ι) := fun h ↦
    hk ((SimpleGraph.ConnectedComponent.mem_supp_iff C (k : ι)).mpr h.symm)
  let β' := (b.componentBase C).bipartiteAlmostPosReflection (b.coloringComponent c C) x α
  have hcoeff_rhs : b.rootCoefficients ((b.almostPosComponentEquiv C).symm β' : ι) k = 0 := by
    refine b.rootCoefficients_eq_zero_of_componentOf_ne ?_
    rw [b.coe_almostPosComponentEquiv_symm]
    exact ((SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp β'.val.property).trans_ne hk_ne
  rw [hcoeff_rhs]
  by_cases hck : c k = x
  · rw [b.rootCoefficients_bipartiteAlmostPosReflection_of_eq c hck,
      b.coe_almostPosComponentEquiv_symm,
      b.rootCoefficients_eq_zero_of_componentOf_ne (hβC.trans_ne hk_ne),
      neg_zero, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : P.componentOf (j : ι) = C
    · have hjk_ortho : P.IsOrthogonal (j : ι) k :=
        isOrthogonal_of_componentOf_ne (hj.symm ▸ hk_ne)
      rw [(b.cartanMatrix_apply_eq_zero_iff_pairing).mpr hjk_ortho.1, zero_mul]
    · rw [b.rootCoefficients_eq_zero_of_componentOf_ne (hβC.trans_ne (Ne.symm hj)),
        max_self, mul_zero]
  · rw [b.rootCoefficients_bipartiteAlmostPosReflection_of_ne c hck,
      b.coe_almostPosComponentEquiv_symm,
      b.rootCoefficients_eq_zero_of_componentOf_ne (hβC.trans_ne hk_ne)]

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
    b.coe_almostPosComponentEquiv_symm, b.coe_almostPosComponentEquiv_symm]
  exact ((SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp
    ((b.componentBase C).bipartiteAlmostPosReflection (b.coloringComponent c C) x αC).val.property
    ).trans ((SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp αC.val.property).symm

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

/-- Every element of `⟨τ_true, τ_false⟩` preserves the irreducible component of an almost-positive
root. -/
theorem componentOf_mem_closure_bipartiteAlmostPosReflection
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {g : Equiv.Perm b.almostPosRoots}
    (hg : g ∈ Subgroup.closure
      ({b.bipartiteAlmostPosReflection c true, b.bipartiteAlmostPosReflection c false} :
        Set (Equiv.Perm b.almostPosRoots)))
    (γ : b.almostPosRoots) : P.componentOf (g γ : ι) = P.componentOf (γ : ι) := by
  refine TauCeti.apply_eq_of_mem_closure (f := fun a : b.almostPosRoots ↦ P.componentOf (a : ι))
    (fun t ht a ↦ ?_) hg γ
  rcases Set.mem_insert_iff.mp ht with rfl | ht
  · exact b.componentOf_bipartiteAlmostPosReflection c true a
  · rw [Set.mem_singleton_iff.mp ht]
    exact b.componentOf_bipartiteAlmostPosReflection c false a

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
  let : Nonempty C.supp := C.nonempty_supp.to_subtype
  let αC := b.almostPosComponentEquiv C ⟨α, rfl⟩
  obtain ⟨j, m, _, hm⟩ :=
    (b.componentBase C).exists_almostPosChain_eq (b.coloringComponent c C)
      (TauCeti.connected_diagramGraph_cartanMatrix (b.componentBase C)) αC
  let i : b.support := ⟨j.val.val, (b.mem_support_componentBase C).mp j.property⟩
  refine ⟨i, b.almostPosWalk c (c i) m, b.almostPosWalk_mem_closure c (c i) m, ?_⟩
  rw [← b.almostPosComponentEquiv_symm_almostPosNegativeSimple C j,
    b.almostPosWalk_almostPosComponentEquiv_symm]
  rw [← b.coloringComponent_apply c C j, ← almostPosChain_def, hm, Equiv.symm_apply_apply]

/-- If `g ∈ ⟨τ_true, τ_false⟩` sends `-α_i` to `-α_j`, then it identifies the `i`-th root
coefficient of any `β : b.almostPosRoots` with the `j`-th root coefficient of `g β`. -/
theorem rootCoefficients_apply_eq_of_mem_closure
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
      ⟨⟨i, (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mpr rfl⟩,
        (b.mem_support_componentBase C).mpr i.property⟩
    let jC : (b.componentBase C).support :=
      ⟨⟨j, hj_comp⟩, (b.mem_support_componentBase C).mpr j.property⟩
    let βC : (b.componentBase C).almostPosRoots := b.almostPosComponentEquiv C ⟨β, hβ⟩
    have hgjC : gC ((b.componentBase C).almostPosNegativeSimple iC) =
        (b.componentBase C).almostPosNegativeSimple jC := by
      apply (b.almostPosComponentEquiv C).symm.injective
      apply Subtype.ext
      rw [← hmap, b.almostPosComponentEquiv_symm_almostPosNegativeSimple,
        b.almostPosComponentEquiv_symm_almostPosNegativeSimple]
      exact hgj
    let : Nonempty C.supp := C.nonempty_supp.to_subtype
    have hcoeff := (b.componentBase C).rootCoefficients_apply_eq_of_mem_closure_of_connected
      (b.coloringComponent c C) (TauCeti.connected_diagramGraph_cartanMatrix (b.componentBase C))
      iC jC hgC hgjC βC
    have hβ_eq : (β : ι) = (βC : ι) := (b.coe_almostPosComponentEquiv C ⟨β, hβ⟩).symm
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
      hβ ((SimpleGraph.ConnectedComponent.mem_supp_iff C _).mpr h)
    have hgβ_ne : P.componentOf (g β : ι) ≠ P.componentOf (j : ι) := by
      rw [b.componentOf_mem_closure_bipartiteAlmostPosReflection c hg β, hj_comp]
      exact hβ_ne
    rw [b.rootCoefficients_eq_zero_of_componentOf_ne hgβ_ne,
      b.rootCoefficients_eq_zero_of_componentOf_ne hβ_ne]


end RootPairing.Base
