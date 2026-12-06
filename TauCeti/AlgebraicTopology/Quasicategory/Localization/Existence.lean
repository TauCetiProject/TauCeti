/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization.Attachment
public import TauCeti.AlgebraicTopology.Quasicategory.Localization.Uniqueness
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner

/-!
# Existence of localizations

Every simplicial set `C` has a localization at every set `W` of its edges, with a quasicategory as
target. The construction has two stages.

* The map from `C` to its walking-equivalence attachment at `W` is a localization
  (`SSet.equivalenceAttachment.isLocalization_ι`): for a quasicategory `E`, restriction from the
  functors on the attachment to the functors on `C` inverting `W` is a trivial fibration
  (`SSet.equivalenceAttachment.rlp_monomorphisms_precomp`).
* A localization followed by an inner anodyne extension is a localization
  (`SSet.IsLocalization.comp_innerAnodyneExtensions`).

Factoring a map from the attachment to a simplicial set `B` as an inner anodyne extension followed
by an inner fibration gives localizations over `B`. A map `C ⟶ B` to a quasicategory extends to the
attachment exactly when it sends `W` to equivalences, and a map to any simplicial set extends when
it sends `W` to degenerate edges.

As an example, the map `Δ[1] ⟶ Δ[0]` is a localization at the nondegenerate edge of `Δ[1]`, whose
attachment is the contractible coherent isomorphism, and it is not a localization at the empty set
of edges.

## Main results

* `SSet.exists_isLocalization`: existence of localizations.
* `SSet.exists_isLocalization_innerFibration`: the relative form, for a map to a quasicategory
  sending the marked edges to equivalences.
* `SSet.exists_isLocalization_innerFibration_of_degenerate`: the relative form, for a map to an
  arbitrary simplicial set sending the marked edges to degenerate edges.
* `SSet.stdSimplex.isLocalization_isTerminalObj₀_from` and
  `SSet.stdSimplex.not_isLocalization_isTerminalObj₀_from_empty`: the map `Δ[1] ⟶ Δ[0]`.

## References

* R. Haugseng, [*Introduction to ∞-Categories*]
  (https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Haugseng-intro.pdf),
  Proposition 6.5.3 and Corollary 6.5.4.
* J. Lurie, *Higher Algebra*, Definition 1.3.4.1 and Remark 1.3.4.2.
* J. Lurie, *Higher Topos Theory*, §1.2.7.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Limits MorphismProperty Simplicial

namespace SSet

variable {C D : SSet.{u}}

namespace equivalenceAttachment

variable (W : Set (C _⦋1⦌))

/-- The map to the attachment sends every marked edge to an isomorphism of homotopy categories. -/
lemma isIso_homotopyCategoryHomMk_map_ι (w : C _⦋1⦌) (hw : w ∈ W) :
    IsIso (HomotopyCategory.homMk ((Edge.mk' w).map (ι W))) := by
  have he : ((Edge.mk' w).map (ι W)).IsEquivalence := by
    rw [← Edge.isEquivalence_mk'_edge_iff, Edge.map_edge, Edge.mk'_edge]
    exact isEquivalence_ι_app W ⟨w, hw⟩
  exact he.isIso_homotopyCategoryHomMk

/-- **The functor-space universal property of the attachment.** For a quasicategory `E`, restriction
from `Fun(C.equivalenceAttachment W, E)` to the functors `C ⟶ E` inverting `W` is a trivial
fibration. -/
theorem rlp_monomorphisms_precomp (E : SSet.{u}) [Quasicategory E] :
    (monomorphisms SSet.{u}).rlp
      (functorsInverting.precomp (ι W) (isIso_homotopyCategoryHomMk_map_ι W) E) := by
  intro K L j (_ : Mono j)
  refine ⟨fun {a b} sq ↦ ?_⟩
  -- Exchanging exponents, extend `C ⟶ Fun(L, E)` across the attachment, over `Fun(K, E)`.
  let b' : L ⟶ (ihom C).obj E := b ≫ (functorsInverting W E).ι
  have hw : a ≫ (pre (ι W)).app E = j ≫ b' := by
    rw [← functorsInverting.precomp_ι _ (isIso_homotopyCategoryHomMk_map_ι W), sq.w_assoc]
  obtain ⟨l, hl, hlp⟩ := exists_lift W ((pre j).app E) (ihomSwapEquiv C L E b')
    (ihomSwapEquiv _ K E a)
    (by rw [← ihomSwapEquiv_comp, ← hw, ihomSwapEquiv_comp_pre_app]) fun w ↦ by
      rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
      intro x
      -- The component at `x` is the image of `w` under the functor `b x`, which inverts `W`.
      have hx : ihomObj₀Equiv C E (b.app _ x).val = ihomSwapEquiv C L E b' ≫ evalAt x E := by
        rw [ihomSwapEquiv_evalAt]
        simp [b', Subfunctor.ι_app]
      have hb := (ihomObj₀Equiv_symm_mem_functorsInverting_iff W
        (ihomObj₀Equiv C E (b.app _ x).val)).1 (by
          rw [Equiv.symm_apply_apply]
          exact (b.app _ x).property) w.val w.property
      rw [hx] at hb
      exact (Edge.isEquivalence_iff_of_edge_eq (by
        simp only [Edge.map_edge, Edge.mk'_edge, NatTrans.comp_app, types_comp_apply])).1 hb
  refine ⟨⟨{ l := (ihomSwapEquiv _ L E).symm l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply (ihomSwapEquiv _ K E).injective
    rw [ihomSwapEquiv_comp, Equiv.apply_symm_apply, hlp]
  · rw [← cancel_mono (functorsInverting W E).ι, Category.assoc, functorsInverting.precomp_ι]
    apply (ihomSwapEquiv _ L E).injective
    rw [ihomSwapEquiv_comp_pre_app, Equiv.apply_symm_apply, hl]

/-- **The map to the walking-equivalence attachment is a localization.** -/
theorem isLocalization_ι : IsLocalization (ι W) W where
  isIso_homotopyCategoryHomMk_map := isIso_homotopyCategoryHomMk_map_ι W
  isCategoricalEquivalence E _ := .of_rlp_monomorphisms (rlp_monomorphisms_precomp W E)

end equivalenceAttachment

/-- **A localization followed by an inner anodyne extension is a localization.** No fibrancy of the
targets is assumed. -/
theorem IsLocalization.comp_innerAnodyneExtensions {D' : SSet.{u}} {W : Set (C _⦋1⦌)} {f : C ⟶ D}
    (hf : IsLocalization f W) {i : D ⟶ D'} (hi : innerAnodyneExtensions i) :
    IsLocalization (f ≫ i) W where
  isIso_homotopyCategoryHomMk_map :=
    isIso_homotopyCategoryHomMk_map_comp W hf.isIso_homotopyCategoryHomMk_map i
  isCategoricalEquivalence E _ := by
    have h := QCat.IsCategoricalEquivalence.of_rlp_monomorphisms
      (X := ⟨(ihom D').obj E, inferInstance⟩) (Y := ⟨(ihom D).obj E, inferInstance⟩)
      (p := ObjectProperty.homMk ((pre i).app E)) (hi.rlp_monomorphisms_pre_app E)
    exact functorsInverting.homMk_precomp_comp f hf.isIso_homotopyCategoryHomMk_map i E ▸
      h.comp (hf.isCategoricalEquivalence E)

variable {B : SSet.{u}} (W : Set (C _⦋1⦌))

/-- Every map from the attachment to a simplicial set `B` gives a localization over `B`, by
factoring it as an inner anodyne extension followed by an inner fibration. -/
private lemma exists_isLocalization_of_equivalenceAttachment (g : C.equivalenceAttachment W ⟶ B) :
    ∃ (D : SSet.{u}) (f : C ⟶ D) (q : D ⟶ B), InnerFibration q ∧ IsLocalization f W ∧
      f ≫ q = equivalenceAttachment.ι W ≫ g := by
  let F := factorizationData innerAnodyneExtensions.{u} innerFibrations.{u} g
  exact ⟨F.Z, equivalenceAttachment.ι W ≫ F.i, F.p, ⟨F.hp⟩,
    (equivalenceAttachment.isLocalization_ι W).comp_innerAnodyneExtensions F.hi, by simp⟩

/-- **Existence of relative localizations.** A map `p : C ⟶ B` to a quasicategory that sends every
edge of `W` to an equivalence factors as a localization `f : C ⟶ D` at `W` followed by an inner
fibration `q : D ⟶ B`. In particular `D` is a quasicategory. -/
theorem exists_isLocalization_innerFibration [Quasicategory B] (p : C ⟶ B)
    (hp : ∀ w ∈ W, ((Edge.mk' w).map p).IsEquivalence) :
    ∃ (D : SSet.{u}) (f : C ⟶ D) (q : D ⟶ B), Quasicategory D ∧ InnerFibration q ∧
      IsLocalization f W ∧ f ≫ q = p := by
  obtain ⟨g, rfl⟩ := (equivalenceAttachment.exists_extension_iff W p).2 fun w ↦ by
    simpa only [Edge.map_edge, Edge.mk'_edge] using
      (Edge.isEquivalence_mk'_edge_iff _).2 (hp w w.property)
  obtain ⟨D, f, q, hq, hf, h⟩ := exists_isLocalization_of_equivalenceAttachment W g
  exact ⟨D, f, q, quasicategory_of_innerFibration q, hq, hf, h⟩

/-- **Existence of relative localizations, for degenerate edges.** A map `p : C ⟶ B` to a simplicial
set that sends every edge of `W` to a degenerate edge factors as a localization `f : C ⟶ D` at `W`
followed by an inner fibration `q : D ⟶ B`. If `B` is a quasicategory, then so is `D`
(`SSet.quasicategory_of_innerFibration`). -/
theorem exists_isLocalization_innerFibration_of_degenerate (p : C ⟶ B)
    (hp : ∀ w ∈ W, p.app _ w ∈ B.degenerate 1) :
    ∃ (D : SSet.{u}) (f : C ⟶ D) (q : D ⟶ B), InnerFibration q ∧ IsLocalization f W ∧
      f ≫ q = p := by
  have hp' (w : W) : ∃ b : B _⦋0⦌, p.app _ w.val = B.σ 0 b := by
    have h := hp w w.property
    rw [degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at h
    obtain ⟨i, b, hb⟩ := h
    exact ⟨b, by rw [← hb, Fin.fin_one_eq_zero i]⟩
  choose b hb using hp'
  simpa using exists_isLocalization_of_equivalenceAttachment W
    (equivalenceAttachment.descOfDegenerate W p b hb)

variable (C) in
/-- **Existence of localizations.** Every simplicial set has a localization at every set of its
edges, with a quasicategory as target. -/
theorem exists_isLocalization :
    ∃ (D : SSet.{u}) (f : C ⟶ D), Quasicategory D ∧ IsLocalization f W := by
  have := kanComplex_of_isTerminal stdSimplex.isTerminalObj₀.{u}
  obtain ⟨D, f, _, hD, _, hf, _⟩ := exists_isLocalization_innerFibration W
    (stdSimplex.isTerminalObj₀.from C) fun w _ ↦ Edge.isEquivalence_of_kanComplex _
  exact ⟨D, f, hD, hf⟩

namespace stdSimplex

/-- **The map `Δ[1] ⟶ Δ[0]` is a localization at the nondegenerate edge of `Δ[1]`.** -/
theorem isLocalization_isTerminalObj₀_from :
    IsLocalization (isTerminalObj₀.from (Δ[1] : SSet.{u})) {yonedaEquiv (𝟙 Δ[1])} := by
  have hJ : IsLocalization coherentIso.edgeInclusion.{u} {yonedaEquiv (𝟙 Δ[1])} := by
    rw [← equivalenceAttachment.ι_stdSimplexOneIso_hom]
    exact (equivalenceAttachment.isLocalization_ι _).comp_innerAnodyneExtensions
      (innerAnodyneExtensions.of_isIso _)
  have h := coherentIso.rlp_monomorphisms_of_isTerminal (isTerminalObj₀.from _) isTerminalObj₀
  rw [← isTerminalObj₀.comp_from coherentIso.edgeInclusion]
  have hg : QCat.IsCategoricalEquivalence (X := ⟨coherentIso, inferInstance⟩)
      (Y := ⟨Δ[0], inferInstance⟩) (ObjectProperty.homMk (isTerminalObj₀.from coherentIso)) :=
    .of_rlp_monomorphisms h
  exact (IsLocalization.comp_iff hg).2 hJ

/-- The map `Δ[1] ⟶ Δ[0]` is not a localization at the empty set of edges: the nondegenerate edge of
`Δ[1]` is not an equivalence. -/
theorem not_isLocalization_isTerminalObj₀_from_empty :
    ¬ IsLocalization (isTerminalObj₀.from (Δ[1] : SSet.{u})) ∅ := by
  rw [isLocalization_empty_iff]
  intro h
  have : KanComplex (Δ[0] : SSet.{u}) := kanComplex_of_isTerminal isTerminalObj₀
  have he := (h.isEquivalence_map_iff (Edge.mk' (yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))).1
    (Edge.isEquivalence_of_kanComplex _)
  rw [← Edge.edge_mem_core_iff, mem_core_obj_one_iff] at he
  simp at he

end stdSimplex

end SSet
