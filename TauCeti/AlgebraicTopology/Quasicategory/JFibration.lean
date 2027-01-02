/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoherentIso
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Categorical
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# J-fibrant simplicial sets

The categorical anodyne lifting condition detects quasicategories. The key input is
that restriction along a monomorphism into a quasicategory is a categorical fibration.
See Cisinski, *Higher Categories and Homotopical Algebra*, §3.5.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial HomotopicalAlgebra

namespace SSet
open modelCategoryQuillen

variable {X Y : SSet.{u}}

/-- Categorical fibrations over quasicategories lift coherent isomorphisms at either end. -/
lemma CategoricalFibration.hasLiftingProperty_endpoint [Quasicategory Y]
    (p : X ⟶ Y) [CategoricalFibration p] (ε : coherentIso.{u} _⦋0⦌) :
    HasLiftingProperty (yonedaEquiv.symm ε) p := by
  have := coherentIso.anodyneExtensions_endpoint ε _ (mem_fibrations (core.map p))
  have := kanComplex_of_isTerminal stdSimplex.isTerminalObj₀.{u}
  refine ⟨fun {a b} sq ↦ ?_⟩
  have liftSq : CommSq (Subcomplex.lift a (range_le_core_of_kanComplex a))
      (yonedaEquiv.symm ε) (core.map p) (Subcomplex.lift b (range_le_core_of_kanComplex b)) :=
    ⟨by rw [← cancel_mono Y.core.ι, Category.assoc, core.map_ι, Subcomplex.lift_ι_assoc,
      sq.w, Category.assoc, Subcomplex.lift_ι]⟩
  refine ⟨⟨{ l := liftSq.lift ≫ X.core.ι, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← Category.assoc, liftSq.fac_left, Subcomplex.lift_ι]
  · rw [Category.assoc, ← core.map_ι, ← Category.assoc, liftSq.fac_right, Subcomplex.lift_ι]

/-- J-fibrant objects are precisely quasicategories. -/
theorem rlp_categoricalAnodyneExtensions_iff_of_isTerminal (p : X ⟶ Y) (hY : IsTerminal Y) :
    categoricalAnodyneExtensions.rlp p ↔ Quasicategory X := by
  refine ⟨fun hp ↦ (quasicategory_iff_of_isTerminal p hY).mpr
    ((rlp_categoricalAnodyneExtensions_iff p).mp hp).1, fun hX ↦ ?_⟩
  rw [categoricalAnodyneExtensions_rlp]
  rintro A B i (hi | hi)
  · exact ((quasicategory_iff_of_isTerminal p hY).mp hX).mem _ hi
  · obtain ⟨⟨n, ε⟩⟩ := hi
    let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet)
      (yonedaEquiv.symm ε) ∂Δ[n].ι
    rw [HasLiftingProperty.iff_of_arrow_iso_left
        (show Arrow.mk t.ι ≅ Arrow.mk t.flipTensor.ι from Arrow.isoMk (Iso.refl _) (β_ _ _)),
      internalHomAdjunction₂.hasLiftingProperty_iff t.flipTensor
        (Functor.PullbackObjObj.ofIsTerminal internalHom _ p hY)]
    exact CategoricalFibration.hasLiftingProperty_endpoint ((pre ∂Δ[n].ι).app _) ε

/-- A J-fibration over a quasicategory lifts equivalences with prescribed source. -/
theorem categoricalFibration_of_rlp_categoricalAnodyneExtensions [Quasicategory Y]
    {p : X ⟶ Y} (hp : categoricalAnodyneExtensions.rlp p) : CategoricalFibration p where
  mem := ((rlp_categoricalAnodyneExtensions_iff p).mp hp).1.mem
  exists_isEquivalence_lift x y e he := by
    obtain ⟨b, hb⟩ := (exists_extension_coherentIso_iff (yonedaEquiv.symm e.edge)).mpr
      (by rw [Equiv.apply_symm_apply, Edge.isEquivalence_mk'_edge_iff]; exact he)
    have h : b.app _ coherentIso.x₀ = p.app _ x := by
      rw [← coherentIso.hom.yonedaEquiv_symm_edge_app_zero]
      have hinc : yonedaEquiv.symm coherentIso.hom.edge = coherentIso.edgeInclusion := by
        rw [← coherentIso.yonedaEquiv_edgeInclusion, Equiv.symm_apply_apply]
      rw [hinc, ← types_comp_apply, ← NatTrans.comp_app, hb]
      exact e.yonedaEquiv_symm_edge_app_zero
    have := hp _ (coherentIso.categoricalAnodyneExtensions_endpoint coherentIso.x₀)
    have sq : CommSq (yonedaEquiv.symm x) (yonedaEquiv.symm coherentIso.x₀) p b :=
      ⟨by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h]⟩
    have hl : sq.lift.app _ coherentIso.x₀ = x := by
      apply yonedaEquiv.symm.injective
      rw [← yonedaEquiv_symm_comp, sq.fac_left]
    let lifted := coherentIso.hom.map sq.lift
    refine ⟨_, lifted.ofEq hl rfl, ?_, ?_⟩
    · exact (Edge.isEquivalence_ofEq_iff hl rfl).mpr
        (coherentIso.invStructHom.isEquivalence.map sq.lift)
    · have hmap := congrArg yonedaEquiv hb
      rw [yonedaEquiv_comp, coherentIso.yonedaEquiv_edgeInclusion, Equiv.apply_symm_apply] at hmap
      rw [← sq.fac_right, NatTrans.comp_app, types_comp_apply] at hmap
      exact hmap

/-- Restricting diagrams in a quasicategory along a categorical anodyne extension
is a trivial Kan fibration. -/
theorem categoricalAnodyneExtensions.rlp_monomorphisms_pre_app
    {i : X ⟶ Y} (hi : categoricalAnodyneExtensions i) (C : SSet.{u}) [Quasicategory C] :
    (MorphismProperty.monomorphisms SSet).rlp ((pre i).app C) := by
  intro A B j (_ : Mono j)
  let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  let sq := Functor.PullbackObjObj.ofIsTerminal internalHom i (terminal.from C) terminalIsTerminal
  have hp := (rlp_categoricalAnodyneExtensions_iff_of_isTerminal
    (terminal.from C) terminalIsTerminal).mpr ‹Quasicategory C›
  exact (internalHomAdjunction₂.hasLiftingProperty_iff t sq).mp
    (hp _ (categoricalAnodyneExtensions_pushoutObjObjι' t hi))

end SSet
