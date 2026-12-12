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

This is the all-edges criterion of Higher Topos Theory, Proposition 2.4.2.4.
-/

public section

open CategoryTheory Simplicial

universe u

namespace SSet

variable {X S : SSet.{u}} (p : X ⟶ S)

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
    obtain ⟨g, hg, hpg⟩ := Edge.exists_edge_of_hasLiftingProperty_horn₁₁ p y e.edge e.tgt_eq
    exact ⟨_, Edge.mk g rfl hg, Edge.isCartesian_of_rightFibration p _, hpg⟩

/-- To lift the last one-dimensional horn it suffices to lift edges with prescribed target. -/
lemma hasLiftingProperty_horn_one_one_of_exists_edge
    (lift : ∀ (x : X _⦋0⦌) (e : S _⦋1⦌), S.δ 0 e = p.app _ x →
      ∃ g : X _⦋1⦌, X.δ 0 g = x ∧ p.app _ g = e) :
    HasLiftingProperty Λ[1, 1].ι p where
  sq_hasLift {a b} sq := by
    let x := yonedaEquiv (horn.ι 1 0 (by decide) ≫ a)
    have hx : S.δ 0 (yonedaEquiv b) = p.app _ x := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc (n := 0) 1 0 (by decide), ← sq.w,
        ← Category.assoc, yonedaEquiv_comp]
    obtain ⟨g, hg, hpg⟩ := lift x _ hx
    refine ⟨⟨{ l := yonedaEquiv.symm g, fac_left := ?_, fac_right := ?_ }⟩⟩
    · have := horn.isIso_ι_one (1 : Fin 2) 0 (by decide)
      rw [← cancel_epi (horn.ι 1 0 (by decide)), horn.ι_ι_assoc,
        stdSimplex.δ_comp_yonedaEquiv_symm, hg]
      exact yonedaEquiv.symm_apply_apply _
    · rw [yonedaEquiv_symm_comp, hpg, Equiv.symm_apply_apply]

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
    · refine hasLiftingProperty_horn_one_one_of_exists_edge p fun y e he ↦ ?_
      obtain ⟨_, f, _, hf⟩ := CartesianFibration.exists_isCartesian_lift (p := p) (y := y)
        (Edge.mk e rfl he)
      exact ⟨f.edge, f.tgt_eq, hf⟩
    · refine ⟨fun {a b} sq ↦ ?_⟩
      let e := horn.edge (n + 2) (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc
        (Fin.last (n + 2)) (Fin.le_last _) (by simp)
      obtain ⟨l, hl, hlp⟩ := (h (Edge.mk' (a.app _ e))).exists_lift_horn_last a rfl b sq.w
      exact ⟨⟨{ l := l, fac_left := hl, fac_right := hlp }⟩⟩
  · exact mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions hi hlast)

/-- A map is a coCartesian fibration if and only if its opposite is a Cartesian fibration. -/
theorem coCartesianFibration_iff_cartesianFibration_opFunctor_map :
    CoCartesianFibration p ↔ CartesianFibration (opFunctor.map p) := by
  constructor
  · intro hp
    refine { exists_isCartesian_lift := fun {y s} e ↦ ?_ }
    let e' : Edge (p.app _ (X.opObjEquiv y)) (S.opObjEquiv s) := Edge.opEquiv.symm e
    obtain ⟨x, f, hf, h⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := p) e'
    refine ⟨_, Edge.opEquiv f, (Edge.isCoCartesian_iff_isCartesian_opEquiv f p).1 hf, ?_⟩
    refine (Edge.opEquiv_map_edge f p).symm.trans ?_
    rw [Edge.opEquiv_edge, h, show e'.edge = S.opObjEquiv e.edge from Edge.opEquiv_symm_edge _]
    exact S.opObjEquiv.symm_apply_apply _
  · intro hp
    have := (innerFibration_opFunctor_map_iff p).1 hp.toInnerFibration
    refine { exists_isCoCartesian_lift := fun {x t} e ↦ ?_ }
    obtain ⟨y, f, hf, h⟩ := CartesianFibration.exists_isCartesian_lift
      (p := opFunctor.map p) (y := X.opObjEquiv.symm x) (Edge.opEquiv e)
    let g : Edge x (X.opObjEquiv y) := Edge.opEquiv.symm f
    refine ⟨_, g, (Edge.isCoCartesian_iff_isCartesian_opEquiv g p).2 ?_, ?_⟩
    · exact hf.of_edge_eq (congrArg Edge.edge
        ((@Edge.opEquiv X x (X.opObjEquiv y)).apply_symm_apply f).symm)
    · rw [Edge.map_edge, show g.edge = X.opObjEquiv f.edge from Edge.opEquiv_symm_edge _]
      exact congrArg S.opObjEquiv (h.trans (Edge.opEquiv_edge e))

/-- A left fibration is exactly a coCartesian fibration for which every edge is coCartesian. -/
theorem leftFibration_iff_coCartesianFibration_and_forall_isCoCartesian :
    LeftFibration p ↔ CoCartesianFibration p ∧
      ∀ ⦃x y : X _⦋0⦌⦄ (f : Edge x y), f.IsCoCartesian p := by
  rw [← rightFibration_opFunctor_map_iff,
    rightFibration_iff_cartesianFibration_and_forall_isCartesian,
    coCartesianFibration_iff_cartesianFibration_opFunctor_map]
  refine and_congr_right fun _ ↦ ⟨fun h x y f ↦
    (Edge.isCoCartesian_iff_isCartesian_opEquiv f p).2 (h _), fun h x y f ↦ ?_⟩
  let g : Edge (X.opObjEquiv y) (X.opObjEquiv x) := Edge.opEquiv.symm f
  exact ((Edge.isCoCartesian_iff_isCartesian_opEquiv g p).1 (h g)).of_edge_eq
    (congrArg Edge.edge ((@Edge.opEquiv X (X.opObjEquiv y) (X.opObjEquiv x)).apply_symm_apply f))

end SSet
