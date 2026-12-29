/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceCartesian
public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Basic

/-!
# Right and left fibrations via Cartesian edges

A map is a right fibration if and only if it is a Cartesian fibration in which every
edge is Cartesian. In dimension one, a last horn prescribes the target of an edge.
In higher dimensions, the last edge of the horn is already present, so the Cartesian
horn criterion applies. Reversing simplices gives the criterion for left fibrations.

In particular a Cartesian fibration lifts edges with prescribed target, that is, it has the right
lifting property against `Λ[1, 1] ⟶ Δ[1]`, and a coCartesian fibration lifts edges with prescribed
source (`SSet.CartesianFibration.hasLiftingProperty_horn₁₁`,
`SSet.CoCartesianFibration.hasLiftingProperty_horn₁₀`).

This is the all-edges criterion of Higher Topos Theory, Proposition 2.4.2.4.
-/

public section

open CategoryTheory Simplicial

universe u

namespace SSet

variable {X S : SSet.{u}} (p : X ⟶ S)

/-- A Cartesian fibration lifts edges with prescribed target. -/
instance CartesianFibration.hasLiftingProperty_horn₁₁ [CartesianFibration p] :
    HasLiftingProperty Λ[1, 1].ι p :=
  Edge.hasLiftingProperty_horn_one_of_exists_edge p (j := 0) (by decide) fun y e he ↦ by
    obtain ⟨_, f, -, hf⟩ := CartesianFibration.exists_isCartesian_lift (p := p) (y := y)
      (Edge.mk e rfl he)
    exact ⟨f.edge, f.tgt_eq, hf⟩

/-- A coCartesian fibration lifts edges with prescribed source. -/
instance CoCartesianFibration.hasLiftingProperty_horn₁₀ [CoCartesianFibration p] :
    HasLiftingProperty Λ[1, 0].ι p :=
  Edge.hasLiftingProperty_horn_one_of_exists_edge p (j := 1) (by decide) fun x e he ↦ by
    obtain ⟨_, f, -, hf⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := p) (x := x)
      (Edge.mk e he rfl)
    exact ⟨f.edge, f.src_eq, hf⟩

/-- Every edge of a right fibration is Cartesian. -/
theorem Edge.isCartesian_of_rightFibration [RightFibration p] {x y : X _⦋0⦌}
    (f : Edge x y) : f.IsCartesian p := by
  refine Edge.isCartesian_of_hornFilling_last f p fun n a b _ hab ↦ ?_
  have := (rightFibration_iff_hasLiftingProperty p).1 inferInstance
    (Fin.last (n + 2)) Fin.last_pos
  have sq : CommSq a Λ[n + 2, Fin.last (n + 2)].ι p b := ⟨hab⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- A right fibration admits Cartesian lifts with prescribed target. -/
instance RightFibration.cartesianFibration [RightFibration p] : CartesianFibration p where
  exists_isCartesian_lift {y s} e := by
    have := (rightFibration_iff_hasLiftingProperty p).1 inferInstance (1 : Fin 2) (by decide)
    obtain ⟨g, hg, hpg⟩ := Edge.exists_edge_of_hasLiftingProperty_horn_one p (i := 1) (j := 0)
      (by decide) y e.edge e.tgt_eq
    exact ⟨_, Edge.mk g rfl hg, Edge.isCartesian_of_rightFibration p _, hpg⟩

/-- A right fibration is exactly a Cartesian fibration for which every edge is Cartesian. -/
theorem rightFibration_iff_cartesianFibration_and_forall_isCartesian :
    RightFibration p ↔ CartesianFibration p ∧
      ∀ ⦃x y : X _⦋0⦌⦄ (f : Edge x y), f.IsCartesian p := by
  refine ⟨fun _ ↦ ⟨inferInstance, fun _ _ f ↦ f.isCartesian_of_rightFibration p⟩, ?_⟩
  rintro ⟨hp, h⟩
  rw [rightFibration_iff_hasLiftingProperty]
  intro n i hi
  rcases (Fin.le_last i).eq_or_lt with rfl | hlast
  · rcases n with _ | _ | n
    · simp at hi
    · exact CartesianFibration.hasLiftingProperty_horn₁₁ p
    · refine ⟨fun {a b} sq ↦ ?_⟩
      let e := horn.edge (n + 2) (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc
        (Fin.last (n + 2)) (Fin.le_last _) (by simp)
      obtain ⟨l, hl, hlp⟩ := (h (Edge.mk' (a.app _ e))).exists_lift_horn_last a rfl b sq.w
      exact ⟨⟨{ l := l, fac_left := hl, fac_right := hlp }⟩⟩
  · exact mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions hi hlast)

/-- A left fibration is exactly a coCartesian fibration for which every edge is coCartesian. -/
theorem leftFibration_iff_coCartesianFibration_and_forall_isCoCartesian :
    LeftFibration p ↔ CoCartesianFibration p ∧
      ∀ ⦃x y : X _⦋0⦌⦄ (f : Edge x y), f.IsCoCartesian p := by
  rw [← rightFibration_opFunctor_map_iff,
    rightFibration_iff_cartesianFibration_and_forall_isCartesian,
    cartesianFibration_opFunctor_map_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x y f ↦
    (Edge.isCoCartesian_iff_isCartesian_opEquiv f p).2 (h _), fun h x y f ↦ ?_⟩
  -- Both vertices reduce under `opObjEquiv.symm ∘ opObjEquiv`, so `f` has the required endpoints.
  exact (Edge.isCoCartesian_opEquiv_symm_iff (x := X.opObjEquiv y)
    (y := X.opObjEquiv x) f p).1 (h _)

/-- A left fibration admits coCartesian lifts with prescribed source. -/
instance LeftFibration.coCartesianFibration [LeftFibration p] : CoCartesianFibration p :=
  ((leftFibration_iff_coCartesianFibration_and_forall_isCoCartesian p).1 inferInstance).1

/-- Every edge of a left fibration is coCartesian. -/
theorem Edge.isCoCartesian_of_leftFibration [LeftFibration p] {x y : X _⦋0⦌}
    (f : Edge x y) : f.IsCoCartesian p :=
  ((leftFibration_iff_coCartesianFibration_and_forall_isCoCartesian p).1 inferInstance).2 f

end SSet
