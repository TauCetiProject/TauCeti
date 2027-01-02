/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.DiagramTransport
public import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration
import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# Limits and colimits of naturally equivalent diagrams

Transport on cone spaces carries pointwise equivalences to isomorphisms. Both ends
of the cylinder of such a natural transformation therefore induce trivial fibrations
on slices. In particular a diagram admits a limit exactly when a naturally equivalent
diagram does, and similarly for colimits.
-/

public section

open CategoryTheory MorphismProperty MonoidalCategory Simplicial

universe u

namespace SSet

variable {K C : SSet.{u}} [C.Quasicategory] {p q : K ⟶ C}

namespace Homotopy

/-- A natural transformation with invertible components acts invertibly on cone spaces. -/
theorem isIso_diagramTransportClass (H : Homotopy p q)
    (h : ∀ k, (H.component k).IsEquivalence) (x : C _⦋0⦌) :
    IsIso (H.diagramTransportClass x) := by
  have he : ((ihomEdgeEquiv p q).symm H).IsEquivalence := by
    apply (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2
    intro k
    simpa only [component_eq_ofEq_map_evalAt, Edge.isEquivalence_ofEq_iff] using h k
  let I := he.invStruct
  let J := ihomEdgeEquiv q p I.inv
  refine ⟨J.diagramTransportClass x, ?_, ?_⟩
  · rw [diagramTransportClass_comp_of_homMk_comp_eq H J
      (ihomEdgeEquiv p p (Edge.id _)) _ x, diagramTransportClass_ihomEdgeEquiv_id]
    unfold J
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact HomotopyCategory.homMk_comp_homMk I.homInvId
  · rw [diagramTransportClass_comp_of_homMk_comp_eq J H
      (ihomEdgeEquiv q q (Edge.id _)) _ x, diagramTransportClass_ihomEdgeEquiv_id]
    unfold J
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact HomotopyCategory.homMk_comp_homMk I.invHomId

/-- Restriction of cones to the final end of a cylinder of a pointwise equivalence
is a trivial fibration. -/
theorem rlp_slice_map_ι₁ (H : Homotopy p q) (h : ∀ k, (H.component k).IsEquivalence) :
    (monomorphisms SSet.{u}).rlp
      (slice.map (p := H.h) (q := q) ι₁ (𝟙 C) (by rw [Category.comp_id, H.h₁])) := by
  have : Mono (ι₁ : K ⟶ K ⊗ Δ[1]) := mono_of_mono_fac (ι₁_fst K)
  apply (slice.rlp_map_iff_forall_isIso_restrictionClass ι₁ H.h₁).2
  intro x
  have := slice.isIso_restrictionClass_of_leftAnodyneExtensions ι₀
    (leftAnodyneExtensions_ι₀ K) H.h₀ x
  have := H.isIso_diagramTransportClass h x
  rw [← H.restrictionClass_ι₀_comp_diagramTransportClass]
  infer_instance

end Homotopy

omit [C.Quasicategory] in
private lemma exists_isLimit_iff_of_rlp {L : SSet.{u}} {r : L ⟶ C} {f : slice p ⟶ slice r}
    (hf : (monomorphisms SSet.{u}).rlp f) :
    (∃ c, slice.IsLimit p c) ↔ ∃ d, slice.IsLimit r d := by
  simp only [slice.isLimit_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨_, (isTerminalVertex_app_iff_of_rlp_monomorphisms hf c).2 hc⟩
  · rintro ⟨d, hd⟩
    obtain ⟨c, rfl⟩ := exists_app_eq_of_rlp hf d
    exact ⟨_, (isTerminalVertex_app_iff_of_rlp_monomorphisms hf c).1 hd⟩

/-- Existence of limits is invariant under natural equivalence of diagrams. -/
theorem slice.exists_isLimit_iff_of_pointwiseEquivalence (H : Homotopy p q)
    (h : ∀ k, (H.component k).IsEquivalence) :
    (∃ c, IsLimit p c) ↔ ∃ d, IsLimit q d := by
  refine Iff.trans (exists_isLimit_iff_of_rlp (f :=
    map (p := H.h) (q := p) ι₀ (𝟙 C) (by rw [Category.comp_id, H.h₀])) ?_).symm
    (exists_isLimit_iff_of_rlp (H.rlp_slice_map_ι₁ h))
  exact (map_mem_iff _ _ _).2 (rlp_map_of_leftAnodyneExtensions _ (leftAnodyneExtensions_ι₀ _))

/-- Existence of colimits is invariant under natural equivalence of diagrams. -/
theorem coslice.exists_isColimit_iff_of_pointwiseEquivalence (H : Homotopy p q)
    (h : ∀ k, (H.component k).IsEquivalence) :
    (∃ c, IsColimit p c) ↔ ∃ d, IsColimit q d := by
  rw [exists_isColimit_iff_exists_isLimit_op, exists_isColimit_iff_exists_isLimit_op]
  apply (slice.exists_isLimit_iff_of_pointwiseEquivalence H.op _).symm
  intro k
  rw [Homotopy.component_op]
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).2
    ((Edge.isEquivalence_opEquiv_iff _).2 (h (K.opObjEquiv k)))
  exact (Edge.op_edge _).trans (Edge.opEquiv_edge _).symm

end SSet
