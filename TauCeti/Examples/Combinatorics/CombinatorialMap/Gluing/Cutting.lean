/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.CombinatorialMap.Gluing.Cutting
import TauCeti.Examples.Combinatorics.CombinatorialMap.SmallMaps

/-!
# Cutting gluings into the digon

The host of the first two examples is the digon, with the face of the dart `0` as the hole; the
darts `1` and `2` survive.

* A gluing into the digon and the image of one surviving dart determine the filling.
* If the seam pairs the darts `1` and `2` of the host, then a connected filling is the single edge.
* The single edge beside a separate loop is a filling with a folded seam that is not the single
  edge: the filling has to be connected in the previous statement.
-/

namespace TauCeti.Examples.SmallMaps

open Equiv TauCeti.CombinatorialMap

-- The glued map and the image of one surviving dart of the digon determine the filling.
example {E E' X : Type*} {F : CombinatorialMap E} {F' : CombinatorialMap E'} {r : E} {r' : E'}
    {G : CombinatorialMap X} {iM jM : digon.offFace 0 → X} {iF : F.offFace r → X}
    {jF : F'.offFace r' → X} (h : IsGluing digon 0 F r G iM iF)
    (h' : IsGluing digon 0 F' r' G jM jF) {ρ : digon.offFace 0} (hρ : iM ρ = jM ρ) :
    ∃ f : E ≃ E', f r = r' ∧ F.transport f = F' := by
  obtain ⟨f, hf, -, hf'⟩ := h.exists_equiv_filling_of_apply_eq h' isPlanar_digon.isConnected
    (fun d _ ↦ digon.σ.injective.mem_periodicPts d) (Equiv.refl X) (by simp) (by simp) hρ
  exact ⟨f, hf, transport_eq_iff.2 hf'⟩

-- A connected filling is the single edge when the two surviving darts of the digon are paired.
example {E X : Type*} {F : CombinatorialMap E} {r : E} {G : CombinatorialMap X}
    {iM : digon.offFace 0 → X} {iF : F.offFace r → X} (h : IsGluing digon 0 F r G iM iF)
    (hF : F.IsConnected) {d d' : digon.offFace 0} (hd : (d : Fin 4) = 1) (hd' : (d' : Fin 4) = 2)
    (hG : G.α (iM d) = iM d') (x : E) :
    x = r ∨ x = F.α r := by
  obtain ⟨p, -, hr⟩ := h.simple
  exact hr.hasSimpleBoundary.eq_or_eq_α_of_faceOf_α_eq hF
    ((hr.hasSimpleBoundary.faceOf_α_eq_iff_offFace_eq_empty hF rfl).2
      ((h.offFace_filling_eq_empty_iff hF).2 ⟨d, d', hG, by rw [hd, hd']; decide +kernel⟩)) x

-- A hole that the single edge fills is also filled by the edge `{0, 1}` beside the loop `{2, 3}`.
-- The seam is folded, and the loop survives.
example {D X : Type*} {M : CombinatorialMap D} {η : D} {G : CombinatorialMap X}
    {iM : M.offFace η → X} {iF : singleEdge.offFace 0 → X}
    (h : IsGluing M η singleEdge 0 G iM iF) :
    let F := ofFinFour (swap 2 3)
    ∃ G' : CombinatorialMap (M.offFace η ⊕ F.offFace 0),
      IsGluing M η F 0 G' Sum.inl Sum.inr ∧
      (∃ d d' : M.offFace η, G'.α (.inl d) = .inl d' ∧ M.α d ≠ d') ∧ (2 : Fin 4) ∈ F.offFace 0 := by
  intro F
  obtain ⟨p, hM, hE⟩ := h.simple
  obtain rfl : 2 = p := (faceDegree_singleEdge 0).symm.trans hE.faceDegree_eq
  have hF : F.IsSimpleFace 0 2 := by
    rw [isSimpleFace_iff, hasSimpleBoundary_iff, faceDegree_def, ← Perm.cycleLenOf_eq_minimalPeriod]
    simp only [faceOf_eq_faceOf_iff, vertexOf_eq_vertexOf_iff, facePerm_def]
    decide +kernel
  have hα : F.α ((F.facePerm ^ 0) 0) = (F.facePerm ^ 1) 0 := by rw [facePerm_def]; decide +kernel
  have hd (j : ℕ) := h.genuine _ (.of_inv ((Perm.SameCycle.refl M.facePerm⁻¹ η).pow_right (n := j)))
  obtain ⟨G', hG'⟩ := M.exists_isGluing η F 0 hM hF h.genuine
  refine ⟨G', hG', ⟨⟨_, hd 0⟩, ⟨_, hd 1⟩, hG'.edge (.fold 0 1 rfl rfl hα), fun hη ↦ ?_⟩, ?_⟩
  · rw [M.α_α] at hη
    have hη' : (M.facePerm⁻¹ ^ 0) η ∈ M.offFace η := by rw [hη]; exact hd 1
    exact M.mem_offFace.1 hη' (.of_inv (Perm.SameCycle.refl _ _).pow_right)
  · rw [mem_offFace, facePerm_def]; decide +kernel

end TauCeti.Examples.SmallMaps
