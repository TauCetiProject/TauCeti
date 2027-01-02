/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.PrecompositionFiber
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.OfEdge

/-!
# Realizing precomposition by a map of left fibrations

For each edge, one map between the two coslices computes the orthogonality
test on all fibres simultaneously.
-/

public section

open CategoryTheory CartesianMonoidalCategory Simplicial

universe u

namespace SSet

variable {C E E' : SSet.{u}} {p : E ⟶ C} {p' : E' ⟶ C} {x y : C _⦋0⦌}
  {a : E _⦋0⦌} {b : E' _⦋0⦌}

/-- Transport an initial value along an edge, then extend that value over the
entire source of a representable left fibration. -/
theorem LeftFibration.exists_map_of_edge [LeftFibration p] (ha : p.app _ a = x)
    (hb : p'.app _ b = y) (hi : E'.IsInitialVertex b) (e : Edge x y) :
    ∃ (k : E' ⟶ E) (f : Edge a (k.app _ b)), k ≫ p = p' ∧ p.app _ f.edge = e.edge := by
  have := (leftAnodyneExtensions_ι₀ (Δ[0] : SSet.{u})).hasLiftingProperty p
  have sq : CommSq (const a : Δ[0] ⟶ E) ι₀ p
      (snd _ Δ[1] ≫ yonedaEquiv.symm e.edge) :=
    ⟨by rw [const_comp, ha, e.ι₀_snd_yonedaEquiv_symm_edge]⟩
  let H : Homotopy (const a : Δ[0] ⟶ E) (ι₁ ≫ sq.lift) :=
    Homotopy.mk' sq.lift sq.fac_left rfl
  let t : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.{u}.symm 0
  let c := (ι₁ ≫ sq.lift).app _ t
  have hc : p.app _ c = y := by
    unfold c
    rw [← NatTrans.comp_app_apply, Category.assoc, sq.fac_right, e.ι₁_snd_yonedaEquiv_symm_edge]
    simp
  have := hi.leftAnodyneExtensions_const.hasLiftingProperty p
  have sq' : CommSq (const c : Δ[0] ⟶ E) (const b) p p' :=
    ⟨by rw [const_comp, const_comp, hc, hb]⟩
  have hj : c = sq'.lift.app _ b := by
    have h := sq'.fac_left
    rw [const_comp] at h
    simpa using congrArg (fun l : Δ[0] ⟶ E ↦ l.app _ t) h.symm
  have h₀ : (const a : Δ[0] ⟶ E).app _ t = a := by simp
  refine ⟨sq'.lift, (H.component t).ofEq h₀ hj, sq'.fac_right, ?_⟩
  refine (congrArg (fun s ↦ p.app _ s) (Edge.ofEq_edge (H.component t) h₀ hj)).trans ?_
  erw [Homotopy.component_edge, ← yonedaEquiv_comp, Category.assoc,
    show H.h = sq.lift from Homotopy.mk'_h .., sq.fac_right, lift_snd_assoc, Category.id_comp,
    Equiv.apply_symm_apply]

/-- A single map between the coslices realizes the mapping-space test
for all vertices of the ambient quasicategory. -/
theorem Edge.exists_coslice_map_precomp [C.Quasicategory] (e : Edge x y) :
    ∃ (k : coslice (const y : Δ[0] ⟶ C) ⟶ coslice (const x : Δ[0] ⟶ C))
      (hk : k ≫ coslice.π _ = coslice.π _), ∀ z : C _⦋0⦌,
      IsWeakHomotopyEquivalence (rightMappingSpace.precomp z e) ↔
        IsWeakHomotopyEquivalence (fiber.map k hk z) := by
  obtain ⟨k, f, hk, hf⟩ := LeftFibration.exists_map_of_edge (coslice.π_app_idVertex x)
    (coslice.π_app_idVertex y) (coslice.isInitialVertex_idVertex y) e
  exact ⟨k, hk, fun z ↦ rightMappingSpace.isWeakHomotopyEquivalence_precomp_iff_fiber_map z
    k hk (coslice.π_app_idVertex x) (coslice.π_app_idVertex y)
    (coslice.isInitialVertex_idVertex x) (coslice.isInitialVertex_idVertex y) f e hf⟩

end SSet
