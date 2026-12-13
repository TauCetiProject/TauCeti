/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.TopologicalSimplex
public import TauCeti.Topology.Homotopy.HurewiczFibration.LocallyTrivial
import TauCeti.Topology.FiberBundle.Pullback
import TauCeti.Topology.FiberBundle.Trivialization

/-!
# Lifting simplices through fibre bundles

The singular map of a fibre bundle with nonempty fibre is a degreewise surjection.
-/

public section

open CategoryTheory Bundle TauCeti.TopCat

universe u

/-- A map into the total space over a given map to the base is a family in those fibres. -/
theorem Bundle.TotalSpace.exists_section_eq_of_proj_eq {X B F : Type*} {E : B → Type*}
    (f : X → B) (y : X → TotalSpace F E) (h : ∀ t, f t = (y t).proj) :
    ∃ q : ∀ t, E (f t), (fun t ↦ TotalSpace.mk' F (f t) (q t)) = y := by
  rw [funext h]
  exact ⟨fun t ↦ (y t).snd, rfl⟩

namespace FiberBundle

variable {B : Type u} [TopologicalSpace B] (F : Type*) [TopologicalSpace F]
  (E : B → Type u) [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E]

/-- Every singular simplex lifts to a fibre bundle with nonempty model fibre. -/
theorem epi_toSSet_map_proj [Nonempty F] :
    Epi (TopCat.toSSet.map (TopCat.ofHom ⟨TotalSpace.proj, continuous_proj F E⟩ :
      TopCat.of (TotalSpace F E) ⟶ TopCat.of B)) := by
  refine (NatTrans.epi_iff_epi_app _).2 fun n ↦ (epi_iff_surjective _).2 fun σ ↦ ?_
  let f : C(SimplexCategory.toTop.{u}.obj n.unop, B) := simplexMap σ
  have := TauCeti.nonempty_fiber_of_nonempty F E
  obtain ⟨b, hb⟩ := id_nullhomotopic (SimplexCategory.toTop.{u}.obj n.unop)
  obtain ⟨H⟩ := hb.symm
  obtain ⟨e, he⟩ := surjective_proj F ((⇑f) *ᵖ E) b
  obtain ⟨L, hL, -⟩ := hasHomotopyLiftingProperty_proj F ((⇑f) *ᵖ E) _
    (.const _ e) H.toContinuousMap
    (fun x ↦ (H.apply_zero x).trans he.symm)
  let s : C(SimplexCategory.toTop.{u}.obj n.unop, TotalSpace F E) :=
    ⟨fun x ↦ Pullback.lift (⇑f) (L (1, x)), (Pullback.continuous_lift F E _).comp
      (L.continuous.comp (continuous_const.prodMk continuous_id))⟩
  refine ⟨ULift.up (TopCat.ofHom s), simplexMap_injective ?_⟩
  ext x
  exact congrArg f ((congrFun hL (1, x)).trans (H.apply_one x))

end FiberBundle
