/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.ConeSpaces
import TauCeti.AlgebraicTopology.Quasicategory.InnerFibration
import TauCeti.AlgebraicTopology.Quasicategory.Core

/-!
# Lifting cones across a comparison of cone spaces

A comparison that is invertible in the homotopy category of spaces permits lifts with an
exactly prescribed edge at the apex. We first establish the underlying lifting lemma
for right fibrations using only surjectivity on connected components.
-/

public section

open CategoryTheory CartesianMonoidalCategory Simplicial

universe u

namespace SSet

variable {T E S : SSet.{u}} {x y : S _⦋0⦌}

/-- A family meeting every component after transport along an edge admits a lift of
that edge from any prescribed source to some member of the family. -/
theorem RightFibration.exists_edge_of_surjective_mapπ₀ (p : E ⟶ S) [RightFibration p]
    (e : Edge x y) (m : T ⟶ fiber p y)
    (h : Function.Surjective (mapπ₀ (m ≫ transport p e))) (a : E _⦋0⦌) (ha : p.app _ a = x) :
    ∃ (b : T _⦋0⦌) (l : Edge a ((m ≫ (fiber p y).ι).app _ b)), p.app _ l.edge = e.edge := by
  let v : (fiber p x : SSet) _⦋0⦌ := ⟨a, by simp [ha, SimplexCategory.const_eq_id]⟩
  obtain ⟨t, ht⟩ := h (π₀.mk v)
  obtain ⟨b, rfl⟩ := π₀.mk_surjective t
  rw [mapπ₀_mk] at ht
  have := fiber.kanComplex_of_rightFibration p x
  obtain ⟨d⟩ := (π₀.mk_eq_mk_iff_nonempty_edge _ _).1 ht.symm
  obtain ⟨H, hH⟩ := fiber.hasLiftOver_iff.1 (hasLiftOver_transport p e)
  let τ := Edge.CompStruct.idComp e
  obtain ⟨l, c, hc⟩ := InnerFibration.exists_compStruct p τ.simplex
    (d.map (fiber p x).ι) (H.component (m.app _ b)) (by
      rw [τ.d₂, Edge.map_edge, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
        fiber.ι_comp, const_app_one]) (by
      rw [τ.d₀, Homotopy.component_edge, ← yonedaEquiv_comp, Category.assoc, hH,
        lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply])
  have hl : p.app _ l.edge = e.edge := by
    rw [← c.d₁, δ_naturality_apply, hc, τ.d₁]
  exact ⟨b, l, hl⟩

variable {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

/-- A cone lifts across a functor and an edge of apices whenever the comparison of
cone spaces is invertible in the homotopy category of spaces. -/
theorem slice.exists_edge_of_isIso_coneComparison (g : C ⟶ D) (p : K ⟶ C) (c : C _⦋0⦌)
    {z : D _⦋0⦌} (e : Edge z (g.app _ c)) (h : IsIso (coneComparison g p c e))
    (a : (slice (p ≫ g)) _⦋0⦌) (ha : (π _).app _ a = z) :
    ∃ b : (slice p) _⦋0⦌, (π p).app _ b = c ∧
      ∃ l : Edge a ((map (𝟙 K) g (Category.id_comp (p ≫ g))).app _ b),
        (π _).app _ l.edge = e.edge := by
  rw [coneComparison_def, pushforwardClass_def, RightFibration.transportClass_eq _
    (RightFibration.hasLiftOver_transport _ e), ← SpacesΔ.homotopyClass_comp,
    SpacesΔ.isIso_homotopyClass_iff] at h
  obtain ⟨b, hb⟩ := RightFibration.exists_edge_of_surjective_mapπ₀ (π (p ≫ g)) e
    (pushforward g rfl c) (IsWeakHomotopyEquivalence.bijective_mapπ₀ _).surjective a ha
  rw [pushforward_ι, NatTrans.comp_app, ConcreteCategory.comp_apply] at hb
  refine ⟨(fiber (π p) c).ι.app _ b, ?_, hb⟩
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, fiber.ι_comp]
  simp [SimplexCategory.const_eq_id]

end SSet
