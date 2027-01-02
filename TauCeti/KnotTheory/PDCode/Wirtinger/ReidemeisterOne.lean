/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.PDCode.Wirtinger.Basic
public import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.One.Basic

/-!
# The Wirtinger group under the first Reidemeister move

Inserting a kink into the arc ending at a half-edge `h` of an oriented PD-code `D`
(`TauCeti.OrientedPDCode.reidemeisterOne`) does not change the Wirtinger group:
`TauCeti.OrientedPDCode.wirtingerGroupReidemeisterOneEquiv` is an isomorphism
`D.WirtingerGroup ≃* (D.reidemeisterOne h b).WirtingerGroup`. It sends the meridian of every old
half-edge to the meridian of its inclusion; its inverse sends the four slots of the kink to the
meridian of the cut arc.

The four slots of the kink have one meridian (`meridian_reidemeisterOne_inr`): two of them lie on
the arc of the kink's loop, one more is joined to the over-strand through the crossing, and the
Wirtinger relation of the kink conjugates the last one by that same meridian. This holds for both
over-strand choices and both orientations of the cut arc.

## Main definitions

* `TauCeti.OrientedPDCode.wirtingerGroupReidemeisterOneEquiv`: the isomorphism of Wirtinger groups.

## Main results

* `TauCeti.OrientedPDCode.meridian_reidemeisterOne_inr`: every slot of the kink has the meridian
  of the cut arc.
* `TauCeti.OrientedPDCode.wirtingerGroupReidemeisterOneEquiv_apply_meridian` and
  `TauCeti.OrientedPDCode.wirtingerGroupReidemeisterOneEquiv_symm_apply_meridian_inr`: the
  isomorphism on generators.

## References

* M. Goussarov, M. Polyak, O. Viro, *Finite type invariants of classical and virtual knots*,
  Topology 39 (2000), 1045–1068, arXiv:math/9810073, Section 1.4 (the group of a Gauss diagram:
  one generator for each arc between arrowheads, one conjugation relation for each arrow, written
  there as `c = a^(-ε) b a^ε`, the inverse convention of ours).
-/

public section

namespace TauCeti.OrientedPDCode

open PDCode

variable {n : ℕ} (D : OrientedPDCode n) (h : Fin (4 * n)) (b : Bool)

/-- **Every slot of the kink has the meridian of the cut arc.** -/
@[simp] theorem meridian_reidemeisterOne_inr (s : Fin 4) :
    (D.reidemeisterOne h b).meridian (halfEdgeSuccEquiv n (.inr s)) =
      (D.reidemeisterOne h b).meridian (halfEdgeSuccEquiv n (.inl h)) := by
  have k0 := (D.reidemeisterOne h b).meridian_edgePair (halfEdgeSuccEquiv n (.inl h))
  have k32 := (D.reidemeisterOne h b).meridian_edgePair (halfEdgeSuccEquiv n (.inr 2))
  have hover := (D.reidemeisterOne h b).meridian_overSlot_add_two (Fin.last n)
  have hunder := (D.reidemeisterOne h b).meridian_underOut (Fin.last n)
  set k := (D.reidemeisterOne h b).crossingSign (Fin.last n)
  set m : Fin 4 → (D.reidemeisterOne h b).WirtingerGroup :=
    fun s ↦ (D.reidemeisterOne h b).meridian (halfEdgeSuccEquiv n (.inr s)) with hm
  have k0' : m 0 = (D.reidemeisterOne h b).meridian (halfEdgeSuccEquiv n (.inl h)) := by
    simpa [hm] using k0
  have k32' : m 3 = m 2 := by simpa [hm] using k32
  suffices hs : m s = m 0 from hs.trans k0'
  cases b
  · have hover' : m 2 = m 0 := by simpa [hm, overSlot_def] using hover
    have e3 := k32'.trans hover'
    have h1 : m 1 = m 0 := by
      cases ho : D.orientation h
      · have hu : m 3 = m 0 ^ k * m 1 * (m 0 ^ k)⁻¹ := by
          simpa [hm, overSlot_def, underIn_eq_ite, underOut_eq_ite, ho] using hunder
        have hz := e3.symm.trans hu
        rw [eq_mul_inv_iff_mul_eq, (Commute.self_zpow (m 0) k).eq] at hz
        exact (mul_left_cancel hz).symm
      · have hu : m 1 = m 0 ^ k * m 3 * (m 0 ^ k)⁻¹ := by
          simpa [hm, overSlot_def, underIn_eq_ite, underOut_eq_ite, ho] using hunder
        rw [hu, e3, (Commute.zpow_self (m 0) k).mul_inv_cancel]
    fin_cases s <;> first | rfl | exact h1 | exact hover' | exact e3
  · have hover' : m 3 = m 1 := by simpa [hm, overSlot_def] using hover
    have e2 := k32'.symm.trans hover'
    have h0 : m 0 = m 1 := by
      cases ho : D.orientation h
      · have hu : m 0 = m 1 ^ k * m 2 * (m 1 ^ k)⁻¹ := by
          simpa [hm, overSlot_def, underIn_eq_ite, underOut_eq_ite, ho] using hunder
        rw [hu, e2, (Commute.zpow_self (m 1) k).mul_inv_cancel]
      · have hu : m 2 = m 1 ^ k * m 0 * (m 1 ^ k)⁻¹ := by
          simpa [hm, overSlot_def, underIn_eq_ite, underOut_eq_ite, ho] using hunder
        have hz := e2.symm.trans hu
        rw [eq_mul_inv_iff_mul_eq, (Commute.self_zpow (m 1) k).eq] at hz
        exact (mul_left_cancel hz).symm
    fin_cases s <;> first
      | rfl
      | exact h0.symm
      | exact e2.trans h0.symm
      | exact hover'.trans h0.symm

/-- The meridian of the far end of the cut arc is the meridian of the cut arc in the code with a
kink: both are joined to slots of the kink. -/
private theorem meridian_reidemeisterOne_edgePair_self :
    (D.reidemeisterOne h b).meridian (halfEdgeSuccEquiv n (.inl (D.edgePair.val h))) =
      (D.reidemeisterOne h b).meridian (halfEdgeSuccEquiv n (.inl h)) := by
  rw [← (D.reidemeisterOne h b).meridian_edgePair, toPDCode_reidemeisterOne,
    reidemeisterOne_edgePair_inl_edgePair, meridian_reidemeisterOne_inr]

/-- The homomorphism from the Wirtinger group of a code to that of the code with a kink, sending
the meridian of every old half-edge to the meridian of its inclusion. -/
private noncomputable def wirtingerGroupReidemeisterOneHom :
    D.WirtingerGroup →* (D.reidemeisterOne h b).WirtingerGroup :=
  D.wirtingerLift (fun x ↦ (D.reidemeisterOne h b).meridian (halfEdgeSuccEquiv n (.inl x)))
    (fun j ↦ (D.reidemeisterOne h b).circleMeridian (Fin.cast (by simp) j))
    (fun x ↦ by
      by_cases hx : x = h
      · subst hx
        exact meridian_reidemeisterOne_edgePair_self D x b
      by_cases hx' : x = D.edgePair.val h
      · subst hx'
        rw [D.edgePair.apply_apply]
        exact (meridian_reidemeisterOne_edgePair_self D h b).symm
      rw [← (D.reidemeisterOne h b).meridian_edgePair (halfEdgeSuccEquiv n (.inl x)),
        toPDCode_reidemeisterOne, reidemeisterOne_edgePair_inl_of_ne _ _ _ hx hx'])
    (fun i ↦ by
      have := (D.reidemeisterOne h b).meridian_overSlot_add_two i.castSucc
      rwa [toPDCode_reidemeisterOne, overSlot_reidemeisterOne_castSucc,
        crossing_reidemeisterOne_castSucc, crossing_reidemeisterOne_castSucc] at this)
    (fun i ↦ by
      simpa only [underOut_reidemeisterOne_castSucc, underIn_reidemeisterOne_castSucc,
        toPDCode_reidemeisterOne, overSlot_reidemeisterOne_castSucc,
        crossing_reidemeisterOne_castSucc, crossingSign_reidemeisterOne_castSucc] using
        (D.reidemeisterOne h b).meridian_underOut i.castSucc)

/-- The value of a half-edge of the code with a kink under the inverse map: an old half-edge
keeps its meridian and a slot of the kink gets the meridian of the cut arc. -/
private noncomputable def reidemeisterOneInvValue (y : Fin (4 * (n + 1))) : D.WirtingerGroup :=
  Sum.elim D.meridian (fun _ ↦ D.meridian h) ((halfEdgeSuccEquiv n).symm y)

@[simp] private theorem reidemeisterOneInvValue_inl (x : Fin (4 * n)) :
    reidemeisterOneInvValue D h (halfEdgeSuccEquiv n (.inl x)) = D.meridian x := by
  simp [reidemeisterOneInvValue]

@[simp] private theorem reidemeisterOneInvValue_inr (s : Fin 4) :
    reidemeisterOneInvValue D h (halfEdgeSuccEquiv n (.inr s)) = D.meridian h := by
  simp [reidemeisterOneInvValue]

/-- The homomorphism from the Wirtinger group of the code with a kink back to that of the code,
sending the four slots of the kink to the meridian of the cut arc. -/
private noncomputable def wirtingerGroupReidemeisterOneInvHom :
    (D.reidemeisterOne h b).WirtingerGroup →* D.WirtingerGroup :=
  (D.reidemeisterOne h b).wirtingerLift (reidemeisterOneInvValue D h)
    (fun j ↦ D.circleMeridian (Fin.cast (by simp) j))
    (fun y ↦ by
      obtain ⟨y | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective y
      · by_cases hx : y = h
        · subst hx
          simp
        by_cases hx' : y = D.edgePair.val h
        · subst hx'
          simp [D.meridian_edgePair]
        rw [toPDCode_reidemeisterOne, reidemeisterOne_edgePair_inl_of_ne _ _ _ hx hx',
          reidemeisterOneInvValue_inl, reidemeisterOneInvValue_inl, D.meridian_edgePair]
      · fin_cases s <;> simp [D.meridian_edgePair])
    (fun i ↦ by
      induction i using Fin.lastCases with
      | last => simp
      | cast i =>
        rw [toPDCode_reidemeisterOne, overSlot_reidemeisterOne_castSucc,
          crossing_reidemeisterOne_castSucc, crossing_reidemeisterOne_castSucc,
          reidemeisterOneInvValue_inl, reidemeisterOneInvValue_inl]
        exact D.meridian_overSlot_add_two i)
    (fun i ↦ by
      induction i using Fin.lastCases with
      | last =>
        simp only [underOut_eq_ite, underIn_eq_ite, toPDCode_reidemeisterOne,
          crossing_reidemeisterOne_last]
        split_ifs <;>
          simp only [reidemeisterOneInvValue_inr, zpow_neg,
            (Commute.zpow_self (D.meridian h) _).mul_inv_cancel]
      | cast i =>
        rw [underOut_reidemeisterOne_castSucc, underIn_reidemeisterOne_castSucc,
          toPDCode_reidemeisterOne, overSlot_reidemeisterOne_castSucc,
          crossing_reidemeisterOne_castSucc, crossingSign_reidemeisterOne_castSucc,
          reidemeisterOneInvValue_inl,
          reidemeisterOneInvValue_inl, reidemeisterOneInvValue_inl]
        exact D.meridian_underOut i)

/-- **The first Reidemeister move keeps the Wirtinger group.** The isomorphism sends the meridian
of every old half-edge to the meridian of its inclusion, and its inverse sends the four slots of
the kink to the meridian of the cut arc. -/
noncomputable def wirtingerGroupReidemeisterOneEquiv :
    D.WirtingerGroup ≃* (D.reidemeisterOne h b).WirtingerGroup :=
  MonoidHom.toMulEquiv (wirtingerGroupReidemeisterOneHom D h b)
    (wirtingerGroupReidemeisterOneInvHom D h b)
    (WirtingerGroup.hom_ext D
      (fun x ↦ by simp [wirtingerGroupReidemeisterOneHom, wirtingerGroupReidemeisterOneInvHom])
      (fun j ↦ by simp [wirtingerGroupReidemeisterOneHom, wirtingerGroupReidemeisterOneInvHom]))
    (WirtingerGroup.hom_ext (D.reidemeisterOne h b)
      (fun y ↦ by
        obtain ⟨y | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective y
        · simp [wirtingerGroupReidemeisterOneHom, wirtingerGroupReidemeisterOneInvHom]
        · simp [wirtingerGroupReidemeisterOneHom, wirtingerGroupReidemeisterOneInvHom])
      (fun j ↦ by simp [wirtingerGroupReidemeisterOneHom, wirtingerGroupReidemeisterOneInvHom]))

/-- The isomorphism sends the meridian of an old half-edge to the meridian of its inclusion. -/
@[simp] theorem wirtingerGroupReidemeisterOneEquiv_apply_meridian (x : Fin (4 * n)) :
    D.wirtingerGroupReidemeisterOneEquiv h b (D.meridian x) =
      (D.reidemeisterOne h b).meridian (halfEdgeSuccEquiv n (.inl x)) := by
  simp [wirtingerGroupReidemeisterOneEquiv, wirtingerGroupReidemeisterOneHom]

/-- The inverse isomorphism sends the meridian of an old half-edge back. -/
@[simp] theorem wirtingerGroupReidemeisterOneEquiv_symm_apply_meridian_inl (x : Fin (4 * n)) :
    (D.wirtingerGroupReidemeisterOneEquiv h b).symm
        ((D.reidemeisterOne h b).meridian (halfEdgeSuccEquiv n (.inl x))) = D.meridian x := by
  simp [wirtingerGroupReidemeisterOneEquiv, wirtingerGroupReidemeisterOneInvHom]

/-- The inverse isomorphism sends every slot of the kink to the meridian of the cut arc. -/
theorem wirtingerGroupReidemeisterOneEquiv_symm_apply_meridian_inr (s : Fin 4) :
    (D.wirtingerGroupReidemeisterOneEquiv h b).symm
        ((D.reidemeisterOne h b).meridian (halfEdgeSuccEquiv n (.inr s))) = D.meridian h := by
  simp [wirtingerGroupReidemeisterOneEquiv, wirtingerGroupReidemeisterOneInvHom]

/-- The isomorphism keeps the meridian of every crossing-free component. -/
@[simp] theorem wirtingerGroupReidemeisterOneEquiv_apply_circleMeridian
    (j : Fin D.crossinglessComponentCount) :
    D.wirtingerGroupReidemeisterOneEquiv h b (D.circleMeridian j) =
      (D.reidemeisterOne h b).circleMeridian (Fin.cast (by simp) j) := by
  simp [wirtingerGroupReidemeisterOneEquiv, wirtingerGroupReidemeisterOneHom]

/-- The inverse isomorphism keeps every crossing-free circle meridian. -/
@[simp] theorem wirtingerGroupReidemeisterOneEquiv_symm_apply_circleMeridian
    (j : Fin (D.reidemeisterOne h b).crossinglessComponentCount) :
    (D.wirtingerGroupReidemeisterOneEquiv h b).symm
        ((D.reidemeisterOne h b).circleMeridian j) = D.circleMeridian (Fin.cast (by simp) j) := by
  simp [wirtingerGroupReidemeisterOneEquiv, wirtingerGroupReidemeisterOneInvHom]

end TauCeti.OrientedPDCode
