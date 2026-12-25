/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Op

/-!
# Underlying limits and colimits of coherent actions

For a connected Kan complex `S` and a quasicategory `C`, evaluation at any vertex reflects
limits and colimits in `Fun(S, C)`. Applied to the classifying space of a group, this detects
limit cones and colimit cocones on diagrams of actions after forgetting the action. In
particular it applies to the pullbacks and pushouts used to form fibres and cofibres.

The argument transports the universal property of the evaluated cone along a path in `S`.
Thus reflection needs no assumptions on existence. Moreover, if a limit or colimit
exists after evaluating at one vertex, then it exists for the diagram of actions.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 5.1.2.3.
* T. Nikolaus and P. Scholze, *On topological cyclic homology*, §I.1, Definition I.1.13.
-/

public section

universe u

open CategoryTheory MonoidalClosed Simplicial

namespace SSet

variable {C K S : SSet.{u}} [Quasicategory C]

namespace slice

variable {p q : K ⟶ C} {c : (slice p) _⦋0⦌} {d : (slice q) _⦋0⦌}

/-- A cone equivalent to a limit cone is a limit cone. The equivalence is in the functor
quasicategory on the entire cone shape, so the two base diagrams may differ. -/
theorem IsLimit.of_isEquivalence (hd : IsLimit q d)
    (e : Edge ((ihomObj₀Equiv _ C).symm (objEquiv c).val)
      ((ihomObj₀Equiv _ C).symm (objEquiv d).val)) (he : e.IsEquivalence) :
    IsLimit p c := by
  rw [isLimit_iff, isTerminalVertex_iff_last_vertex]
  intro n σ hσ
  -- Change the boundary by an equivalence so that its last vertex is the given limit cone.
  let v : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundary.vertex n (Fin.last (n + 1))
  let j := join.map (yonedaEquiv.symm v) (𝟙 K)
  have := stdSimplex.isTerminalObj₀.mono_from (yonedaEquiv.symm v)
  have hv : (objEquiv c).val = j ≫ (homEquiv σ).val := by
    rw [← hσ, objEquiv_app_coe]
  obtain ⟨g, τ, hτ, hg⟩ := exists_comp_eq_of_isEquivalence j (homEquiv σ).val
    (e.ofEq (congrArg _ hv) rfl) ((Edge.isEquivalence_ofEq_iff _ _).2 he)
  have hg' : join.inr _ _ ≫ g = q := by
    rw [← (objEquiv d).property, ← hg]
    simp [j]
  -- Fill the changed boundary in the slice over the second diagram.
  obtain ⟨δ, hδ⟩ := (isTerminalVertex_iff_last_vertex _).1 ((isLimit_iff _).1 hd)
    (n := n) (homEquiv.symm ⟨g, hg'⟩) (by
      apply objEquiv.injective
      apply Subtype.ext
      rw [objEquiv_app_coe, Equiv.apply_symm_apply]
      exact hg)
  have hδ' : g = join.map ∂Δ[n + 1].ι (𝟙 K) ≫ (homEquiv δ).val := by
    have := congr((homEquiv $hδ).val)
    rwa [homEquiv_comp_coe, Equiv.apply_symm_apply] at this
  -- Lift the inverse equivalence to a filler with exactly the original boundary.
  obtain ⟨φ, -, -, hφ⟩ := exists_comp_eq_of_isEquivalence (join.map ∂Δ[n + 1].ι (𝟙 K))
    (homEquiv δ).val (hτ.invStruct.inv.ofEq (congrArg _ hδ') rfl)
    ((Edge.isEquivalence_ofEq_iff _ _).2 hτ.invStruct.invStructInv.isEquivalence)
  have hφ' : join.inr _ _ ≫ φ = p := by
    rw [← (homEquiv σ).property, ← hφ, ← Category.assoc, join.inr_map, Category.id_comp]
  refine ⟨homEquiv.symm ⟨φ, hφ'⟩, hom_ext ?_⟩
  rw [homEquiv_comp_coe, Equiv.apply_symm_apply]
  exact hφ.symm

/-- A diagram equivalent to a diagram admitting a limit admits a limit as well. -/
theorem exists_isLimit_of_isEquivalence (e : Edge ((ihomObj₀Equiv K C).symm p)
    ((ihomObj₀Equiv K C).symm q)) (he : e.IsEquivalence) (h : ∃ c, IsLimit p c) :
    ∃ d, IsLimit q d := by
  obtain ⟨c, hc⟩ := h
  -- Lift the equivalence of diagrams to an equivalence of cones.
  obtain ⟨g, τ, hτ, hg⟩ := exists_comp_eq_of_isEquivalence (join.inr Δ[0] K) (objEquiv c).val
    (e.ofEq (congrArg _ (objEquiv c).property.symm) rfl) ((Edge.isEquivalence_ofEq_iff _ _).2 he)
  let d : (slice q) _⦋0⦌ := objEquiv.symm ⟨g, hg⟩
  have hd : g = (objEquiv d).val := by simp [d]
  exact ⟨d, hc.of_isEquivalence (hτ.invStruct.inv.ofEq (congrArg _ hd) rfl)
    ((Edge.isEquivalence_ofEq_iff _ _).2 hτ.invStruct.invStructInv.isEquivalence)⟩

/-- Transport existence of a pointwise limit along an equivalence of parameters. -/
lemma exists_isLimit_evalAt_of_isEquivalence (f : K ⟶ (ihom S).obj C) {s t : S _⦋0⦌}
    (e : Edge s t) (he : e.IsEquivalence) (h : ∃ c, IsLimit (f ≫ evalAt s C) c) :
    ∃ d, IsLimit (f ≫ evalAt t C) d := by
  have hv (x : S _⦋0⦌) :
      (ihomSwapEquiv _ _ _ f).app _ x = (ihomObj₀Equiv _ C).symm (f ≫ evalAt x C) := by
    rw [Equiv.eq_symm_apply, ihomObj₀Equiv_ihomSwapEquiv_app]
  exact exists_isLimit_of_isEquivalence ((e.map _).ofEq (hv s) (hv t))
    ((Edge.isEquivalence_ofEq_iff _ _).2 (he.map _)) h

/-- Evaluate a family of cones along an equivalence in the parameter. -/
private lemma isLimit_of_family (f : join Δ[0] K ⟶ (ihom S).obj C)
    {s t : S _⦋0⦌} (e : Edge s t) (he : e.IsEquivalence)
    (hc : (objEquiv c).val = f ≫ evalAt s C) (hd : (objEquiv d).val = f ≫ evalAt t C)
    (h : IsLimit q d) : IsLimit p c := by
  let g := ihomSwapEquiv _ _ _ f
  have hs : g.app _ s = (ihomObj₀Equiv _ C).symm (objEquiv c).val := by
    unfold g
    rw [Equiv.eq_symm_apply, ihomObj₀Equiv_ihomSwapEquiv_app, hc]
  have ht : g.app _ t = (ihomObj₀Equiv _ C).symm (objEquiv d).val := by
    unfold g
    rw [Equiv.eq_symm_apply, ihomObj₀Equiv_ihomSwapEquiv_app, hd]
  exact h.of_isEquivalence ((e.map g).ofEq hs ht) ((Edge.isEquivalence_ofEq_iff _ _).2 (he.map g))

end slice

variable [KanComplex S] [S.IsPreconnected] {p : K ⟶ (ihom S).obj C}

/-- Evaluation at one vertex of a connected Kan complex reflects limits of coherent diagrams. -/
theorem slice.isLimit_of_evalAt (c : (slice p) _⦋0⦌) (s : S _⦋0⦌)
    (h : IsLimit (p ≫ evalAt s C) ((map (𝟙 K) (evalAt s C) (Category.id_comp _)).app _ c)) :
    IsLimit p c := by
  refine isLimit_of_forall_evalAt c fun t ↦ ?_
  obtain ⟨e⟩ := (π₀.mk_eq_mk_iff_nonempty_edge t s).1 (Subsingleton.elim _ _)
  refine isLimit_of_family (objEquiv c).val e e.isEquivalence_of_kanComplex ?_ ?_ h <;>
    rw [objEquiv_map_app_coe, join.map_id, Category.id_comp]

/-- Evaluation at one vertex of a connected Kan complex reflects colimits of coherent diagrams. -/
theorem coslice.isColimit_of_evalAt (c : (coslice p) _⦋0⦌) (s : S _⦋0⦌)
    (h : IsColimit (p ≫ evalAt s C) ((map (𝟙 K) (evalAt s C) (Category.id_comp _)).app _ c)) :
    IsColimit p c := by
  refine isColimit_of_forall_evalAt c fun t ↦ ?_
  obtain ⟨e⟩ := (π₀.mk_eq_mk_iff_nonempty_edge s t).1 (Subsingleton.elim _ _)
  rw [isColimit_map_iff_isLimit_op _ _ _ (CategoryTheory.Functor.map_id _ _) rfl] at h ⊢
  let d := (slice (opFunctor.map p)).opObjEquiv ((opSliceIso p).hom.app _ c)
  refine slice.isLimit_of_family ((slice.objEquiv d).val ≫ (ihomOpIso S C).hom) (Edge.opEquiv e)
    (Edge.isEquivalence_opEquiv_iff e |>.2 e.isEquivalence_of_kanComplex) ?_ ?_ h <;>
    rw [slice.objEquiv_map_app_coe, join.map_id, Category.id_comp, Category.assoc,
      ihomOpIso_hom_comp_evalAt]

/-- Existence of an underlying limit at the chosen vertex suffices for existence of the
limit in the functor quasicategory. -/
theorem slice.exists_isLimit_of_evalAt (s : S _⦋0⦌) (h : ∃ c, IsLimit (p ≫ evalAt s C) c) :
    ∃ c, IsLimit p c := by
  refine exists_isLimit_of_forall_evalAt fun t ↦ ?_
  obtain ⟨e⟩ := (π₀.mk_eq_mk_iff_nonempty_edge s t).1 (Subsingleton.elim _ _)
  exact exists_isLimit_evalAt_of_isEquivalence p e e.isEquivalence_of_kanComplex h

/-- Existence of an underlying colimit at the chosen vertex suffices for existence of the
colimit in the functor quasicategory. -/
theorem coslice.exists_isColimit_of_evalAt (s : S _⦋0⦌)
    (h : ∃ c, IsColimit (p ≫ evalAt s C) c) : ∃ c, IsColimit p c := by
  refine exists_isColimit_of_forall_evalAt fun t ↦ ?_
  obtain ⟨e⟩ := (π₀.mk_eq_mk_iff_nonempty_edge t s).1 (Subsingleton.elim _ _)
  rw [exists_isColimit_iff_exists_isLimit_op] at h ⊢
  have h' := slice.exists_isLimit_evalAt_of_isEquivalence
    (opFunctor.map p ≫ (ihomOpIso S C).hom) (Edge.opEquiv e)
    ((Edge.isEquivalence_opEquiv_iff e).2 e.isEquivalence_of_kanComplex)
  rw [Category.assoc, ihomOpIso_hom_comp_evalAt, ← Functor.map_comp, Category.assoc,
    ihomOpIso_hom_comp_evalAt, ← Functor.map_comp] at h'
  exact h' h

end SSet
