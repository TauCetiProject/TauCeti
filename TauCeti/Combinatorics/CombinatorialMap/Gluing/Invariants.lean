/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Gluing.Basic
import TauCeti.Dynamics.PeriodicPts.Basic
import TauCeti.GroupTheory.Perm.Cycle.Invariant
import TauCeti.GroupTheory.Perm.Cycle.PeriodicOrbit
import TauCeti.GroupTheory.Perm.Semiconj

/-!
# The cells, the connectedness and the genus of a gluing

Let `G` be obtained by gluing a filling `F`, along the face of `r`, into the hole of `η` in a host
`M`, as in `TauCeti.IsGluing`. This file computes the cells of `G` from those of the two pieces.

* The faces of `G` are the faces of `M` other than the hole and the faces of `F` other than the
  removed one, with their degrees.
* The vertices of `G` are those of `M` and those of `F`, except that the `p` vertices of the hole
  are identified with the `p` vertices of the removed filling face. Because the two faces are glued
  with opposite orientations, the vertex at which the hole dart `φ⁻ʲ η` starts is identified with
  the one at which the filling dart `φʲ r` ends.
* Hence `V_G = V_M + V_F - p`, `E_G = E_M + E_F - p` and `F_G = F_M + F_F - 2`, so the Euler
  characteristics satisfy `χ_G = χ_M + χ_F - 2`. The numbers are stated below without subtraction.
* A gluing of connected maps is connected, and its genus is the sum of the two genera. Conversely
  the pieces of a connected gluing are connected. Hence a gluing of finite maps is planar iff both
  pieces are planar.

The statements on vertices and on connectedness allow infinite maps. Those on vertices, and the one
that a gluing of connected maps is connected, assume that every hole dart is a periodic point of the
rotation of the host. This holds if the host has finitely many darts or is locally finite, and
nothing is assumed on the rotation of the filling. Without this hypothesis they can fail: if a
vertex of the hole and the matching vertex of the filling both have infinitely many darts, then the
gluing separates the darts before the hole from those after it, and for `p ≥ 2` the glued map can be
disconnected.

## Main statements

* `TauCeti.IsGluing.faceOf_host_eq_iff`, `TauCeti.IsGluing.faceOf_filling_eq_iff`,
  `TauCeti.IsGluing.faceOf_host_ne_faceOf_filling`: when two darts of the gluing lie in one face.
* `TauCeti.IsGluing.vertexOf_host_eq_iff`, `TauCeti.IsGluing.vertexOf_filling_eq_iff`,
  `TauCeti.IsGluing.vertexOf_host_eq_vertexOf_filling_iff`: when two darts of the gluing start at
  one vertex.
* `TauCeti.IsGluing.vertexCount_add_faceDegree`, `TauCeti.IsGluing.edgeCount_add_faceDegree`,
  `TauCeti.IsGluing.faceCount_add_two`, `TauCeti.IsGluing.eulerChar_add_two`: the numbers of cells
  and the Euler characteristic.
* `TauCeti.IsGluing.isConnected`, `TauCeti.IsGluing.isConnected_host`,
  `TauCeti.IsGluing.isConnected_filling`, `TauCeti.IsGluing.genus_eq`, `TauCeti.IsGluing.isPlanar`,
  `TauCeti.IsGluing.isPlanar_iff`: the connectedness, the genus and the planarity.

## References

* J. Bertoin, N. Curien, I. Kortchemski, *Random planar maps & growth-fragmentations*, Ann. Probab.
  46 (2018), 207–260, §§2.1–2.2 (arXiv:1507.02265), for the geometric operation.
-/

public section

open Equiv Function Set

namespace TauCeti.IsGluing

variable {D E X : Type*} {M : CombinatorialMap D} {F : CombinatorialMap E} {η : D} {r : E}
variable {G : CombinatorialMap X} {iM : M.offFace η → X} {iF : F.offFace r → X}

/-! ### Faces -/

private theorem semiconj_host (h : IsGluing M η F r G iM iF) :
    Semiconj iM (M.facePerm.subtypePerm fun _ ↦ M.facePerm_mem_offFace_iff (r := η)) G.facePerm :=
  fun d ↦ (h.face_host d).symm

private theorem semiconj_filling (h : IsGluing M η F r G iM iF) :
    Semiconj iF (F.facePerm.subtypePerm fun _ ↦ F.facePerm_mem_offFace_iff (r := r)) G.facePerm :=
  fun x ↦ (h.face_filling x).symm

/-- Two surviving host darts lie in one face of the gluing iff they lie in one face of the host. -/
theorem faceOf_host_eq_iff (h : IsGluing M η F r G iM iF) {d d' : M.offFace η} :
    G.faceOf (iM d) = G.faceOf (iM d') ↔ M.faceOf d = M.faceOf d' := by
  rw [G.faceOf_eq_faceOf_iff, M.faceOf_eq_faceOf_iff,
    h.semiconj_host.sameCycle_iff_of_injective h.host_injective, Perm.sameCycle_subtypePerm]

/-- Two surviving filling darts lie in one face of the gluing iff they lie in one face of the
filling. -/
theorem faceOf_filling_eq_iff (h : IsGluing M η F r G iM iF) {x x' : F.offFace r} :
    G.faceOf (iF x) = G.faceOf (iF x') ↔ F.faceOf x = F.faceOf x' := by
  rw [G.faceOf_eq_faceOf_iff, F.faceOf_eq_faceOf_iff,
    h.semiconj_filling.sameCycle_iff_of_injective h.filling_injective, Perm.sameCycle_subtypePerm]

/-- No face of the gluing contains both a host dart and a filling dart. -/
theorem faceOf_host_ne_faceOf_filling (h : IsGluing M η F r G iM iF) (d : M.offFace η)
    (x : F.offFace r) : G.faceOf (iM d) ≠ G.faceOf (iF x) := by
  intro hdx
  obtain ⟨k, hk⟩ := G.faceOf_eq_faceOf_iff.mp hdx
  rw [← h.semiconj_host.perm_zpow_right k d] at hk
  exact h.host_ne_filling _ _ hk

/-- A surviving host face keeps its degree. -/
theorem faceDegree_host (h : IsGluing M η F r G iM iF) (d : M.offFace η) :
    G.faceDegree (iM d) = M.faceDegree d := by
  rw [G.faceDegree_def, M.faceDegree_def, h.semiconj_host.minimalPeriod_eq_of_injective
    h.host_injective, Perm.minimalPeriod_subtypePerm]

/-- A surviving filling face keeps its degree. -/
theorem faceDegree_filling (h : IsGluing M η F r G iM iF) (x : F.offFace r) :
    G.faceDegree (iF x) = F.faceDegree x := by
  rw [G.faceDegree_def, F.faceDegree_def, h.semiconj_filling.minimalPeriod_eq_of_injective
    h.filling_injective, Perm.minimalPeriod_subtypePerm]

/-! ### Vertices -/

/-- Every hole dart is reached by walking backwards around the hole. -/
private theorem exists_hole_eq (h : IsGluing M η F r G iM iF) {d : D} (hd : d ∉ M.offFace η) :
    ∃ j : ℕ, (M.facePerm⁻¹ ^ j) η = d := by
  obtain ⟨p, hM, -⟩ := h.simple
  obtain ⟨j, -, hj⟩ := (Perm.sameCycle_inv.mpr
    (not_not.mp (M.mem_offFace.not.mp hd))).exists_pos_pow_eq_of_mem_periodicPts
      (by rw [Perm.inv_def, Perm.mem_periodicPts_symm]; exact hM.mem_periodicPts)
  exact ⟨j, hj⟩

/-- Every dart of the removed filling face is reached by a nonempty walk around this face. -/
private theorem exists_boundary_eq (h : IsGluing M η F r G iM iF) {x : E}
    (hx : x ∉ F.offFace r) : ∃ j : ℕ, (F.facePerm ^ (j + 1)) r = x := by
  obtain ⟨p, -, hF⟩ := h.simple
  obtain ⟨j, hj, hjx⟩ := (not_not.mp
    (F.mem_offFace.not.mp hx)).exists_pos_pow_eq_of_mem_periodicPts hF.mem_periodicPts
  exact ⟨j - 1, by rwa [Nat.sub_add_cancel hj]⟩

private theorem hole_notMem (j : ℕ) : (M.facePerm⁻¹ ^ j) η ∉ M.offFace η :=
  M.mem_offFace.not.mpr <| not_not.mpr <|
    Perm.SameCycle.of_inv ((Perm.SameCycle.refl _ _).pow_right (n := j))

private theorem boundary_notMem (j : ℕ) : (F.facePerm ^ j) r ∉ F.offFace r :=
  F.mem_offFace.not.mpr <| not_not.mpr <| (Perm.SameCycle.refl _ _).pow_right

/-- Two hole darts at the same vertex are equal. -/
private theorem hole_eq_of_vertexOf_eq (h : IsGluing M η F r G iM iF) {d d' : D}
    (hd : d ∉ M.offFace η) (hd' : d' ∉ M.offFace η) (hv : M.vertexOf d = M.vertexOf d') :
    d = d' := by
  obtain ⟨p, hM, -⟩ := h.simple
  rw [CombinatorialMap.mem_offFace_iff_faceOf_ne, not_not] at hd hd'
  exact M.hasSimpleBoundary_iff.mp hM.hasSimpleBoundary _ _ hd hd' hv

/-- Two darts of the removed filling face at the same vertex are equal. -/
private theorem boundary_eq_of_vertexOf_eq (h : IsGluing M η F r G iM iF) {x x' : E}
    (hx : x ∉ F.offFace r) (hx' : x' ∉ F.offFace r) (hv : F.vertexOf x = F.vertexOf x') :
    x = x' := by
  obtain ⟨p, -, hF⟩ := h.simple
  rw [CombinatorialMap.mem_offFace_iff_faceOf_ne, not_not] at hx hx'
  exact F.hasSimpleBoundary_iff.mp hF.hasSimpleBoundary _ _ hx hx' hv

/-- The opposite of a hole dart lies off the hole. -/
private theorem α_hole_mem (h : IsGluing M η F r G iM iF) {d : D} (hd : d ∉ M.offFace η) :
    M.α d ∈ M.offFace η :=
  h.genuine d (not_not.mp (M.mem_offFace.not.mp hd))

/-- The successor of a hole dart around its vertex lies off the hole. -/
private theorem σ_hole_mem (h : IsGluing M η F r G iM iF) {d : D} (hd : d ∉ M.offFace η) :
    M.σ d ∈ M.offFace η := by
  rw [M.mem_offFace_iff_faceOf_ne, M.faceOf_σ, ← M.mem_offFace_iff_faceOf_ne]
  exact h.α_hole_mem hd

/-- The rotation carries the opposite of a hole dart to the next hole dart. -/
private theorem σ_α_hole (j : ℕ) :
    M.σ (M.α ((M.facePerm⁻¹ ^ (j + 1)) η)) = (M.facePerm⁻¹ ^ j) η := by
  simp [← M.facePerm_apply, pow_succ']

/-- Crossing the seam out of the host: the rotation enters the filling behind the matching dart of
the removed filling face. -/
private theorem σ_host_seam (h : IsGluing M η F r G iM iF) {d : M.offFace η} {j : ℕ}
    (hd : M.σ d = (M.facePerm⁻¹ ^ j) η) (hx : F.σ ((F.facePerm ^ (j + 1)) r) ∈ F.offFace r) :
    G.σ (iM d) = iF ⟨_, hx⟩ := by
  have hα : F.α ((F.facePerm ^ (j + 1)) r) ∈ F.offFace r := by
    rwa [CombinatorialMap.mem_offFace_iff_faceOf_ne, ← F.faceOf_σ,
      ← CombinatorialMap.mem_offFace_iff_faceOf_ne]
  have hd' : M.α ((M.facePerm⁻¹ ^ (j + 1)) η) = d :=
    M.σ.injective ((σ_α_hole j).trans hd.symm)
  have hG : G.α (iM d) = iF ⟨_, hα⟩ := h.edge (.seam (j + 1) hd' rfl)
  rw [← G.facePerm_mul_α, Perm.mul_apply, hG, h.face_filling]
  simp only [F.facePerm_apply, F.α_α]

/-- Crossing a folded seam: the rotation returns directly to the host. -/
private theorem σ_host_fold (h : IsGluing M η F r G iM iF) {d : M.offFace η} {j : ℕ}
    (hd : M.σ d = (M.facePerm⁻¹ ^ j) η) (hx : F.σ ((F.facePerm ^ (j + 1)) r) ∉ F.offFace r) :
    G.σ (iM d) = iM ⟨_, h.σ_hole_mem (hole_notMem j)⟩ := by
  -- The matching dart `b` of the filling is fixed by the rotation, so `α b` precedes `b`.
  have hfix := h.boundary_eq_of_vertexOf_eq hx (boundary_notMem (j + 1)) (F.vertexOf_σ _)
  have hα : F.α ((F.facePerm ^ (j + 1)) r) = (F.facePerm ^ j) r := by
    rw [← F.facePerm.injective.eq_iff, F.facePerm_apply, F.α_α, hfix, pow_succ', Perm.mul_apply]
  have hd' : M.α ((M.facePerm⁻¹ ^ (j + 1)) η) = d :=
    M.σ.injective ((σ_α_hole j).trans hd.symm)
  have hG : G.α (iM d) = iM ⟨_, h.α_hole_mem (hole_notMem j)⟩ := h.edge (.fold (j + 1) j hd' rfl hα)
  rw [← G.facePerm_mul_α, Perm.mul_apply, hG, h.face_host]
  simp only [M.facePerm_apply, M.α_α]

/-- Crossing the seam out of the filling: the rotation enters the host behind the matching hole
dart. -/
private theorem σ_filling_seam (h : IsGluing M η F r G iM iF) {x : F.offFace r} {j : ℕ}
    (hx : F.σ x = (F.facePerm ^ (j + 1)) r) :
    G.σ (iF x) = iM ⟨_, h.σ_hole_mem (hole_notMem j)⟩ := by
  have hx' : F.α ((F.facePerm ^ j) r) = x := F.σ.injective <| by
    rw [hx, ← F.facePerm_apply, pow_succ', Perm.mul_apply]
  have hG : G.α (iF x) = iM ⟨_, h.α_hole_mem (hole_notMem j)⟩ := h.edge (.seamSymm j rfl hx')
  rw [← G.facePerm_mul_α, Perm.mul_apply, hG, h.face_host]
  simp only [M.facePerm_apply, M.α_α]

/-- Two surviving host darts at one host vertex start at one vertex of the gluing. -/
private theorem vertexOf_host_eq (h : IsGluing M η F r G iM iF)
    (hM : ∀ d, M.facePerm.SameCycle η d → d ∈ periodicPts M.σ) {d d' : M.offFace η}
    (hdd' : M.vertexOf d = M.vertexOf d') : G.vertexOf (iM d) = G.vertexOf (iM d') := by
  classical
  -- Read a hole dart at its successor, which survives.
  let a (z : D) : G.Vertex := if hz : z ∈ M.offFace η then G.vertexOf (iM ⟨z, hz⟩) else
    G.vertexOf (iM ⟨M.σ z, h.σ_hole_mem hz⟩)
  have ha (z : M.offFace η) : a z = G.vertexOf (iM z) := dite_eq_left z.property
  have ha' {z : D} (hz : z ∉ M.offFace η) : a z = G.vertexOf (iM ⟨M.σ z, h.σ_hole_mem hz⟩) :=
    dite_eq_right hz
  have hstep {z : D} (hz : M.σ z ∈ M.offFace η) : a (M.σ z) = a z := by
    by_cases hz' : z ∈ M.offFace η
    · rw [ha ⟨_, hz⟩, ha ⟨z, hz'⟩, ← h.σ_host (d := ⟨z, hz'⟩) hz, G.vertexOf_σ]
    · rw [ha ⟨_, hz⟩, ha' hz']
  have hinv (z : D) : a (M.σ z) = a z := by
    by_cases hz : M.σ z ∈ M.offFace η
    · exact hstep hz
    -- On the cycle of `σ z`, which is finite, only the step into `σ z` can change `a`.
    have hfin : Finite {w // M.σ.SameCycle (M.σ z) w} :=
      (Perm.finite_setOf_sameCycle_of_mem_periodicPts
        (hM _ (not_not.mp (M.mem_offFace.not.mp hz)))).to_subtype
    refine Perm.SameCycle.apply_eq_of_forall_ne_apply_eq (f := fun w ↦ a w.val)
      (σ := M.σ.subtypePerm fun _ ↦ Perm.sameCycle_apply_right)
      (x := ⟨M.σ z, .refl _ _⟩) (y := ⟨z, Perm.sameCycle_apply_left.mpr (.refl _ _)⟩)
      (Perm.sameCycle_subtypePerm.mpr (Perm.sameCycle_apply_left.mpr (.refl _ _)))
      fun w hwz ↦ hstep ?_
    by_contra hw
    refine hwz (Subtype.ext (M.σ.injective (h.hole_eq_of_vertexOf_eq hw hz ?_)))
    rw [M.vertexOf_σ, M.vertexOf_eq_vertexOf_iff]
    exact w.property.symm
  rw [← ha, ← ha]
  exact (M.vertexOf_eq_vertexOf_iff.mp hdd').apply_eq_of_apply_eq hinv

/-- Match the vertices of the removed filling face with the vertices of the hole, and keep the other
vertices of the filling. -/
private theorem exists_vertexMatching (h : IsGluing M η F r G iM iF) :
    ∃ w : F.Vertex → M.Vertex ⊕ F.Vertex,
      (∀ j : ℕ, w (F.vertexOf ((F.facePerm ^ (j + 1)) r)) =
        .inl (M.vertexOf ((M.facePerm⁻¹ ^ j) η))) ∧
      ∀ v, (∃ j : ℕ, F.vertexOf ((F.facePerm ^ (j + 1)) r) = v) ∨ w v = .inr v := by
  classical
  let w (v : F.Vertex) : M.Vertex ⊕ F.Vertex :=
    if hv : ∃ j : ℕ, F.vertexOf ((F.facePerm ^ (j + 1)) r) = v then
      .inl (M.vertexOf ((M.facePerm⁻¹ ^ hv.choose) η)) else .inr v
  refine ⟨w, fun j ↦ ?_, fun v ↦ or_iff_not_imp_left.mpr fun hv ↦ dite_eq_right hv⟩
  have hv : ∃ k : ℕ, F.vertexOf ((F.facePerm ^ (k + 1)) r) =
    F.vertexOf ((F.facePerm ^ (j + 1)) r) := ⟨j, rfl⟩
  have hb : (F.facePerm ^ hv.choose) r = (F.facePerm ^ j) r := F.facePerm.injective <| by
    rw [← Perm.mul_apply, ← pow_succ', ← Perm.mul_apply, ← pow_succ']
    exact h.boundary_eq_of_vertexOf_eq (boundary_notMem _) (boundary_notMem _) hv.choose_spec
  exact (dite_eq_left hv).trans
    (by rw [(CombinatorialMap.inv_facePerm_pow_apply_eq_iff h.faceDegree_eq).mpr hb])

/-- A matching of the vertices along the seam extends to a map from the vertices of the gluing: a
vertex of a host dart goes to its host vertex, and a vertex of a filling dart to the match of its
filling vertex. -/
private theorem exists_vertexMap (h : IsGluing M η F r G iM iF)
    {w : F.Vertex → M.Vertex ⊕ F.Vertex}
    (hw : ∀ j : ℕ, w (F.vertexOf ((F.facePerm ^ (j + 1)) r)) =
      .inl (M.vertexOf ((M.facePerm⁻¹ ^ j) η))) :
    ∃ c : G.Vertex → M.Vertex ⊕ F.Vertex, (∀ d, c (G.vertexOf (iM d)) = .inl (M.vertexOf d)) ∧
      ∀ x, c (G.vertexOf (iF x)) = w (F.vertexOf x) := by
  let g : M.offFace η ⊕ F.offFace r → M.Vertex ⊕ F.Vertex :=
    Sum.elim (fun d ↦ .inl (M.vertexOf d)) fun x ↦ w (F.vertexOf x)
  let f (z : X) : M.Vertex ⊕ F.Vertex := g ((Equiv.ofBijective _ h.bijective).symm z)
  have hfg (y) : f (Sum.elim iM iF y) = g y := by
    simp only [f, Equiv.ofBijective_symm_apply_apply]
  have hfM (d) : f (iM d) = .inl (M.vertexOf d) := by simpa [g] using hfg (.inl d)
  have hfF (x) : f (iF x) = w (F.vertexOf x) := by simpa [g] using hfg (.inr x)
  have hf : f ∘ G.σ = f := by
    funext z
    obtain ⟨d | x, rfl⟩ := h.bijective.surjective z
    · rw [comp_apply, Sum.elim_inl, hfM]
      by_cases hd : M.σ d ∈ M.offFace η
      · rw [h.σ_host hd, hfM, M.vertexOf_σ]
      obtain ⟨j, hj⟩ := h.exists_hole_eq hd
      by_cases hx : F.σ ((F.facePerm ^ (j + 1)) r) ∈ F.offFace r
      · rw [h.σ_host_seam hj.symm hx, hfF, F.vertexOf_σ, hw, hj, M.vertexOf_σ]
      · rw [h.σ_host_fold hj.symm hx, hfM, M.vertexOf_σ, hj, M.vertexOf_σ]
    · rw [comp_apply, Sum.elim_inr, hfF]
      by_cases hx : F.σ x ∈ F.offFace r
      · rw [h.σ_filling hx, hfF, F.vertexOf_σ]
      obtain ⟨j, hj⟩ := h.exists_boundary_eq hx
      rw [h.σ_filling_seam hj.symm, hfM, M.vertexOf_σ, ← hw, hj, F.vertexOf_σ]
  obtain ⟨c, hc⟩ := G.comp_σ_eq_self_iff.mp hf
  exact ⟨c, fun d ↦ by rw [← hfM, ← hc, comp_apply], fun x ↦ by rw [← hfF, ← hc, comp_apply]⟩

/-- **The host vertices stay distinct.** Two surviving host darts start at one vertex of the gluing
iff they start at one vertex of the host, provided the rotation of the host returns to each hole
dart. -/
theorem vertexOf_host_eq_iff (h : IsGluing M η F r G iM iF)
    (hM : ∀ d, M.facePerm.SameCycle η d → d ∈ periodicPts M.σ) {d d' : M.offFace η} :
    G.vertexOf (iM d) = G.vertexOf (iM d') ↔ M.vertexOf d = M.vertexOf d' := by
  refine ⟨fun hdd' ↦ ?_, h.vertexOf_host_eq hM⟩
  obtain ⟨w, hw, -⟩ := h.exists_vertexMatching
  obtain ⟨c, hc, -⟩ := h.exists_vertexMap hw
  exact Sum.inl_injective (by rw [← hc, hdd', hc])

/-- Every vertex of the host is the vertex of a surviving dart. -/
private theorem exists_vertexOf_host_eq (h : IsGluing M η F r G iM iF) (v : M.Vertex) :
    ∃ d : M.offFace η, M.vertexOf d = v := by
  obtain ⟨d, rfl⟩ := M.vertexOf_surjective v
  by_cases hd : d ∈ M.offFace η
  · exact ⟨⟨d, hd⟩, rfl⟩
  · exact ⟨⟨_, h.σ_hole_mem hd⟩, M.vertexOf_σ d⟩

/-- The vertices of the filling map to those of the gluing: the vertex of a surviving filling dart
goes to its vertex in the gluing, and a vertex of the removed filling face goes to the matching hole
vertex. -/
private theorem exists_fillingVertexMap (h : IsGluing M η F r G iM iF)
    (hM : ∀ d, M.facePerm.SameCycle η d → d ∈ periodicPts M.σ) :
    ∃ b : F.Vertex → G.Vertex ⊕ F.Vertex,
      (∀ x : F.offFace r, b (F.vertexOf x) = .inl (G.vertexOf (iF x))) ∧
      ∀ (j : ℕ) (d : M.offFace η), M.vertexOf d = M.vertexOf ((M.facePerm⁻¹ ^ j) η) →
        b (F.vertexOf ((F.facePerm ^ (j + 1)) r)) = .inl (G.vertexOf (iM d)) := by
  classical
  obtain ⟨w, hw, -⟩ := h.exists_vertexMatching
  choose s hs using h.exists_vertexOf_host_eq
  have hsG (d : M.offFace η) : G.vertexOf (iM (s (M.vertexOf d))) = G.vertexOf (iM d) :=
    h.vertexOf_host_eq hM (hs _)
  let a (z : E) : G.Vertex ⊕ F.Vertex := if hz : z ∈ F.offFace r then .inl (G.vertexOf (iF ⟨z, hz⟩))
    else (w (F.vertexOf z)).map (fun v ↦ G.vertexOf (iM (s v))) id
  have ha (x : F.offFace r) : a x = .inl (G.vertexOf (iF x)) := dite_eq_left x.property
  have ha' (j : ℕ) (d : M.offFace η) (hd : M.vertexOf d = M.vertexOf ((M.facePerm⁻¹ ^ j) η)) :
      a ((F.facePerm ^ (j + 1)) r) = .inl (G.vertexOf (iM d)) := by
    refine (dite_eq_right (boundary_notMem _)).trans ?_
    rw [hw, Sum.map_inl, ← hd, hsG]
  have hinv : a ∘ F.σ = a := by
    funext x
    rw [comp_apply]
    by_cases hx : x ∈ F.offFace r <;> by_cases hσ : F.σ x ∈ F.offFace r
    · rw [ha ⟨_, hσ⟩, ha ⟨x, hx⟩, ← h.σ_filling (x := ⟨x, hx⟩) hσ, G.vertexOf_σ]
    · obtain ⟨j, hj⟩ := h.exists_boundary_eq hσ
      rw [← hj, ha' j ⟨_, h.σ_hole_mem (hole_notMem j)⟩ (M.vertexOf_σ _), ha ⟨x, hx⟩,
        ← h.σ_filling_seam (x := ⟨x, hx⟩) hj.symm, G.vertexOf_σ]
    · obtain ⟨j, rfl⟩ := h.exists_boundary_eq hx
      have hg := h.α_hole_mem (hole_notMem (j + 1))
      rw [ha ⟨_, hσ⟩, ← h.σ_host_seam (d := ⟨_, hg⟩) (σ_α_hole j) hσ, G.vertexOf_σ,
        ha' j ⟨_, hg⟩ (by rw [← σ_α_hole j, M.vertexOf_σ])]
    · rw [h.boundary_eq_of_vertexOf_eq hσ hx (F.vertexOf_σ x)]
  obtain ⟨b, hb⟩ := F.comp_σ_eq_self_iff.mp hinv
  exact ⟨b, fun x ↦ by rw [← ha, ← hb, comp_apply],
    fun j d hd ↦ by rw [← ha' j d hd, ← hb, comp_apply]⟩

/-- **The filling vertices stay distinct.** Two surviving filling darts start at one vertex of the
gluing iff they start at one vertex of the filling, provided the rotation of the host returns to
each hole dart. -/
theorem vertexOf_filling_eq_iff (h : IsGluing M η F r G iM iF)
    (hM : ∀ d, M.facePerm.SameCycle η d → d ∈ periodicPts M.σ) {x x' : F.offFace r} :
    G.vertexOf (iF x) = G.vertexOf (iF x') ↔ F.vertexOf x = F.vertexOf x' := by
  refine ⟨fun hxx' ↦ ?_, fun hxx' ↦ ?_⟩
  · obtain ⟨w, hw, hw'⟩ := h.exists_vertexMatching
    obtain ⟨c, -, hc⟩ := h.exists_vertexMap hw
    have hwx : w (F.vertexOf x) = w (F.vertexOf x') := by rw [← hc, hxx', hc]
    obtain ⟨j, hj⟩ | hx := hw' (F.vertexOf x) <;> obtain ⟨k, hk⟩ | hx' := hw' (F.vertexOf x')
    · rw [← hj, ← hk, hw, hw, Sum.inl.injEq] at hwx
      have hjk := (CombinatorialMap.inv_facePerm_pow_apply_eq_iff h.faceDegree_eq).mp
        (h.hole_eq_of_vertexOf_eq (hole_notMem j) (hole_notMem k) hwx)
      rw [← hj, ← hk, pow_succ', Perm.mul_apply, hjk, pow_succ', Perm.mul_apply]
    · simp [← hj, hw, hx'] at hwx
    · simp [← hk, hw, hx] at hwx
    · rwa [hx, hx', Sum.inr.injEq] at hwx
  · obtain ⟨b, hb, -⟩ := h.exists_fillingVertexMap hM
    exact Sum.inl_injective (by rw [← hb, hxx', hb])

/-- **The vertices on the seam.** If the rotation of the host returns to each hole dart, then a host
dart and a filling dart start at one vertex of the gluing iff they start at matching vertices of the
two removed faces: the hole dart `j` steps before `η` starts where the filling dart `j` steps after
`r` ends. -/
theorem vertexOf_host_eq_vertexOf_filling_iff (h : IsGluing M η F r G iM iF)
    (hM : ∀ d, M.facePerm.SameCycle η d → d ∈ periodicPts M.σ) {d : M.offFace η}
    {x : F.offFace r} :
    G.vertexOf (iM d) = G.vertexOf (iF x) ↔
      ∃ j : ℕ, M.vertexOf d = M.vertexOf ((M.facePerm⁻¹ ^ j) η) ∧
        F.vertexOf x = F.vertexOf ((F.facePerm ^ (j + 1)) r) := by
  constructor
  · intro hdx
    obtain ⟨w, hw, hw'⟩ := h.exists_vertexMatching
    obtain ⟨c, hcM, hcF⟩ := h.exists_vertexMap hw
    have hwx : w (F.vertexOf x) = .inl (M.vertexOf d) := by rw [← hcF, ← hdx, hcM]
    obtain ⟨j, hj⟩ | hx := hw' (F.vertexOf x)
    · exact ⟨j, Sum.inl_injective (by rw [← hwx, ← hj, hw]), hj.symm⟩
    · simp [hx] at hwx
  · rintro ⟨j, hd, hx⟩
    obtain ⟨b, hb, hb'⟩ := h.exists_fillingVertexMap hM
    exact Sum.inl_injective (by rw [← hb' j d hd, ← hx, hb])

/-- The vertices of the removed filling face are the starting points of the walk around it. -/
private theorem mem_boundaryVertices_iff (h : IsGluing M η F r G iM iF) (v : F.Vertex) :
    v ∈ F.boundaryVertices (F.faceOf r) ↔
      ∃ j : ℕ, F.vertexOf ((F.facePerm ^ (j + 1)) r) = v := by
  rw [F.mem_boundaryVertices]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨j, rfl⟩ := h.exists_boundary_eq
      (F.mem_offFace_iff_faceOf_ne.not.mpr (not_not.mpr hy))
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, not_not.mp (F.mem_offFace_iff_faceOf_ne.not.mp (boundary_notMem (j + 1))), rfl⟩

/-- **The number of vertices of a gluing** of maps with finitely many vertices, provided the
rotation of the host returns to each hole dart. The vertices of the two removed faces, as many as
the degree of the hole, are identified in pairs. -/
theorem vertexCount_add_faceDegree [Finite M.Vertex] [Finite F.Vertex]
    (h : IsGluing M η F r G iM iF) (hM : ∀ d, M.facePerm.SameCycle η d → d ∈ periodicPts M.σ) :
    G.vertexCount + M.faceDegree η = M.vertexCount + F.vertexCount := by
  have hF (v : ↥(F.boundaryVertices (F.faceOf r))ᶜ) : ∃ x : F.offFace r, F.vertexOf x = v := by
    obtain ⟨x, hx⟩ := F.vertexOf_surjective v
    refine ⟨⟨x, F.mem_offFace_iff_faceOf_ne.mpr fun hxr ↦ v.property ?_⟩, hx⟩
    exact F.mem_boundaryVertices.mpr ⟨x, hxr, hx⟩
  choose s hs using h.exists_vertexOf_host_eq
  choose t ht using hF
  have hbij : Bijective
      (Sum.elim (fun v ↦ G.vertexOf (iM (s v))) fun v ↦ G.vertexOf (iF (t v))) := by
    constructor
    · refine Injective.sumElim (fun v v' hv ↦ ?_) (fun v v' hv ↦ ?_) fun v v' hv ↦ ?_
      · rwa [h.vertexOf_host_eq_iff hM, hs, hs] at hv
      · rwa [h.vertexOf_filling_eq_iff hM, ht, ht, Subtype.coe_inj] at hv
      · obtain ⟨j, -, hj⟩ := (h.vertexOf_host_eq_vertexOf_filling_iff hM).mp hv
        exact v'.property ((h.mem_boundaryVertices_iff _).mpr ⟨j, by rw [← hj, ht]⟩)
    · intro z
      obtain ⟨z, rfl⟩ := G.vertexOf_surjective z
      obtain ⟨d | x, rfl⟩ := h.bijective.surjective z
      · exact ⟨.inl (M.vertexOf d), (h.vertexOf_host_eq_iff hM).mpr (hs _)⟩
      · by_cases hx : F.vertexOf x ∈ F.boundaryVertices (F.faceOf r)
        · obtain ⟨j, hj⟩ := (h.mem_boundaryVertices_iff _).mp hx
          exact ⟨.inl (M.vertexOf ((M.facePerm⁻¹ ^ j) η)),
            (h.vertexOf_host_eq_vertexOf_filling_iff hM).mpr ⟨j, hs _, hj.symm⟩⟩
        · exact ⟨.inr ⟨_, hx⟩, (h.vertexOf_filling_eq_iff hM).mpr (ht _)⟩
  obtain ⟨p, -, hFp⟩ := h.simple
  have hG := Nat.card_congr (Equiv.ofBijective _ hbij)
  have hF := ncard_add_ncard_compl (F.boundaryVertices (F.faceOf r))
  rw [Nat.card_sum, M.natCard_vertex, G.natCard_vertex, Nat.card_coe_set_eq] at hG
  rw [hFp.ncard_boundaryVertices, ← hFp.faceDegree_eq, ← h.faceDegree_eq, F.natCard_vertex] at hF
  omega

/-- **The number of edges of a gluing** of finite maps. Gluing removes as many edges
as the degree of the hole: each edge of the hole is identified with an edge of the removed filling
face or, if a filling edge has both darts on this face, with another edge of the hole. -/
theorem edgeCount_add_faceDegree [Finite D] [Finite E] (h : IsGluing M η F r G iM iF) :
    G.edgeCount + M.faceDegree η = M.edgeCount + F.edgeCount := by
  have hM := ncard_add_ncard_compl (M.faceOf ⁻¹' {M.faceOf η})
  have hF := ncard_add_ncard_compl (F.faceOf ⁻¹' {F.faceOf r})
  rw [M.ncard_preimage_faceOf, M.preimage_faceOf_singleton, ← M.offFace_def,
    ← M.two_mul_edgeCount] at hM
  rw [F.ncard_preimage_faceOf, F.preimage_faceOf_singleton, ← F.offFace_def,
    ← F.two_mul_edgeCount, ← h.faceDegree_eq] at hF
  have hG := Nat.card_congr (Equiv.ofBijective _ h.bijective)
  rw [Nat.card_sum, Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← G.two_mul_edgeCount] at hG
  omega

/-- **The number of faces of a gluing** of maps with finitely many faces. The faces of the gluing
are those of the host other than the hole and those of the filling other than the removed one. -/
theorem faceCount_add_two [Finite M.Face] [Finite F.Face] (h : IsGluing M η F r G iM iF) :
    G.faceCount + 2 = M.faceCount + F.faceCount := by
  classical
  have hM (f : {f // f ≠ M.faceOf η}) : ∃ d : M.offFace η, M.faceOf d = f :=
    ⟨⟨f.val.out, M.mem_offFace_iff_faceOf_ne.mpr (by rw [M.faceOf_out]; exact f.property)⟩,
      M.faceOf_out _⟩
  have hF (f : {f // f ≠ F.faceOf r}) : ∃ x : F.offFace r, F.faceOf x = f :=
    ⟨⟨f.val.out, F.mem_offFace_iff_faceOf_ne.mpr (by rw [F.faceOf_out]; exact f.property)⟩,
      F.faceOf_out _⟩
  choose s hs using hM
  choose t ht using hF
  have hbij : Bijective (Sum.elim (fun f ↦ G.faceOf (iM (s f))) fun f ↦ G.faceOf (iF (t f))) := by
    constructor
    · refine Injective.sumElim (fun f f' hf ↦ ?_) (fun f f' hf ↦ ?_) fun f f' ↦
        h.faceOf_host_ne_faceOf_filling _ _
      · rwa [h.faceOf_host_eq_iff, hs, hs, Subtype.coe_inj] at hf
      · rwa [h.faceOf_filling_eq_iff, ht, ht, Subtype.coe_inj] at hf
    · intro z
      obtain ⟨z, rfl⟩ := G.faceOf_surjective z
      obtain ⟨d | x, rfl⟩ := h.bijective.surjective z
      · exact ⟨.inl ⟨_, M.mem_offFace_iff_faceOf_ne.mp d.property⟩,
          h.faceOf_host_eq_iff.mpr (hs _)⟩
      · exact ⟨.inr ⟨_, F.mem_offFace_iff_faceOf_ne.mp x.property⟩,
          h.faceOf_filling_eq_iff.mpr (ht _)⟩
  have hG := Nat.card_congr (Equiv.ofBijective _ hbij)
  have hM := Nat.card_congr (Equiv.optionSubtypeNe (M.faceOf η))
  have hF := Nat.card_congr (Equiv.optionSubtypeNe (F.faceOf r))
  rw [Finite.card_option, CombinatorialMap.natCard_face] at hM hF
  rw [Nat.card_sum, G.natCard_face] at hG
  omega

/-! ### Connectedness, Euler characteristic and planarity -/

/-- If the host is connected, then all surviving host darts lie in one component of the gluing. -/
private theorem componentOf_host_eq (h : IsGluing M η F r G iM iF) (hMc : M.IsConnected)
    (hM : ∀ d, M.facePerm.SameCycle η d → d ∈ periodicPts M.σ) (d d' : M.offFace η) :
    G.componentOf (iM d) = G.componentOf (iM d') := by
  classical
  -- Read a hole dart at its opposite, which survives.
  let a (z : D) : G.ConnectedComponent := if hz : z ∈ M.offFace η then G.componentOf (iM ⟨z, hz⟩)
    else G.componentOf (iM ⟨M.α z, h.α_hole_mem hz⟩)
  have ha (z : M.offFace η) : a z = G.componentOf (iM z) := dite_eq_left z.property
  have ha' {z : D} (hz : z ∉ M.offFace η) : a z = G.componentOf (iM ⟨M.α z, h.α_hole_mem hz⟩) :=
    dite_eq_right hz
  have haα (z : D) : a (M.α z) = a z := by
    by_cases hz : z ∈ M.offFace η <;> by_cases hz' : M.α z ∈ M.offFace η
    · have hG : G.α (iM ⟨z, hz⟩) = iM ⟨_, hz'⟩ := h.edge (.host rfl)
      rw [ha ⟨_, hz'⟩, ha ⟨z, hz⟩, ← hG, G.componentOf_α]
    · rw [ha' hz', ha ⟨z, hz⟩]
      simp only [M.α_α]
    · rw [ha ⟨_, hz'⟩, ha' hz]
    · exact (hz' (h.α_hole_mem hz)).elim
  have hface {z : D} (hz : z ∉ M.offFace η) : a z = a (M.σ z) := by
    rw [ha' hz, ha ⟨_, h.σ_hole_mem hz⟩]
    exact G.componentOf_eq_of_faceOf_eq (h.faceOf_host_eq_iff.mpr (M.faceOf_σ z).symm)
  have haσ (z : D) : a (M.σ z) = a z := by
    by_cases hz : z ∈ M.offFace η <;> by_cases hz' : M.σ z ∈ M.offFace η
    · rw [ha ⟨_, hz'⟩, ha ⟨z, hz⟩, ← h.σ_host (d := ⟨z, hz⟩) hz', G.componentOf_σ]
    · rw [hface hz', ha ⟨_, h.σ_hole_mem hz'⟩, ha ⟨z, hz⟩]
      refine G.componentOf_eq_of_vertexOf_eq ((h.vertexOf_host_eq_iff hM).mpr ?_)
      rw [M.vertexOf_σ, M.vertexOf_σ]
    · exact (hface hz).symm
    · exact (hz' (h.σ_hole_mem hz)).elim
  rw [← ha, ← ha]
  exact ((M.isConnected_iff_forall_invariant.mp hMc).2 (a · = a d) (fun z ↦ by rw [haσ])
    (fun z ↦ by rw [haα]) d d' rfl).symm

/-- **A gluing of connected maps is connected**, provided the rotation of the host returns to each
hole dart. -/
theorem isConnected (h : IsGluing M η F r G iM iF) (hMc : M.IsConnected) (hFc : F.IsConnected)
    (hM : ∀ d, M.facePerm.SameCycle η d → d ∈ periodicPts M.σ) : G.IsConnected := by
  classical
  let d₀ : M.offFace η := ⟨M.α η, h.genuine η (.refl _ _)⟩
  -- Collapse the removed filling face to the component of the host.
  let b (z : E) : G.ConnectedComponent := if hz : z ∈ F.offFace r then G.componentOf (iF ⟨z, hz⟩)
    else G.componentOf (iM d₀)
  have hb (x : F.offFace r) : b x = G.componentOf (iF x) := dite_eq_left x.property
  have hb' {z : E} (hz : z ∉ F.offFace r) : b z = G.componentOf (iM d₀) := dite_eq_right hz
  have hcross {z : E} (hz : z ∉ F.offFace r) (hz' : F.α z ∈ F.offFace r) : b (F.α z) = b z := by
    obtain ⟨j, hj⟩ := h.exists_boundary_eq hz
    have hG : G.α (iM ⟨_, h.α_hole_mem (hole_notMem (j + 1))⟩) = iF ⟨_, hz'⟩ :=
      h.edge (.seam (j + 1) rfl (by rw [hj]))
    rw [hb ⟨_, hz'⟩, hb' hz, ← hG, G.componentOf_α]
    exact h.componentOf_host_eq hMc hM _ _
  have hbα (z : E) : b (F.α z) = b z := by
    by_cases hz : z ∈ F.offFace r <;> by_cases hz' : F.α z ∈ F.offFace r
    · have hG : G.α (iF ⟨z, hz⟩) = iF ⟨_, hz'⟩ := h.edge (.filling rfl)
      rw [hb ⟨_, hz'⟩, hb ⟨z, hz⟩, ← hG, G.componentOf_α]
    · simpa only [F.α_α] using (hcross hz' (by rwa [F.α_α])).symm
    · exact hcross hz hz'
    · rw [hb' hz, hb' hz']
  have hbφ (z : E) : b (F.facePerm z) = b z := by
    by_cases hz : z ∈ F.offFace r
    · have hz' := F.facePerm_mem_offFace_iff.mpr hz
      rw [hb ⟨_, hz'⟩, hb ⟨z, hz⟩, ← h.face_filling ⟨z, hz⟩]
      exact G.componentOf_eq_of_faceOf_eq (G.faceOf_facePerm _)
    · rw [hb' hz, hb' (F.facePerm_mem_offFace_iff.not.mpr hz)]
  have hbσ (z : E) : b (F.σ z) = b z := by
    rw [← hbα z, ← hbφ (F.α z), F.facePerm_apply, F.α_α]
  have hconst (z : X) : G.componentOf z = G.componentOf (iM d₀) := by
    obtain ⟨d | x, rfl⟩ := h.bijective.surjective z
    · exact h.componentOf_host_eq hMc hM _ _
    · rw [Sum.elim_inr, ← hb]
      exact (F.isConnected_iff_forall_invariant.mp hFc).2 (b · = G.componentOf (iM d₀))
        (fun z ↦ by rw [hbσ]) (fun z ↦ by rw [hbα]) r x
        (hb' fun hr ↦ F.mem_offFace.mp hr (.refl _ _))
  exact G.isConnected_iff_componentOf_eq.mpr
    ⟨⟨iM d₀⟩, fun z z' ↦ (hconst z).trans (hconst z').symm⟩

/-- A function on the surviving darts that is constant along the prescribed edges and along the
surviving faces is constant if the gluing is connected. -/
private theorem apply_eq_of_isConnected (h : IsGluing M η F r G iM iF) (hG : G.IsConnected)
    {β : Type*} {c : M.offFace η ⊕ F.offFace r → β}
    (hα : ∀ a b, GluingPair M η F r a b → c b = c a)
    (hM : ∀ d : M.offFace η, c (.inl ⟨_, M.facePerm_mem_offFace_iff.mpr d.property⟩) = c (.inl d))
    (hF : ∀ x : F.offFace r, c (.inr ⟨_, F.facePerm_mem_offFace_iff.mpr x.property⟩) = c (.inr x))
    (a b : M.offFace η ⊕ F.offFace r) : c a = c b := by
  let q (z : X) : β := c ((Equiv.ofBijective _ h.bijective).symm z)
  have hq (a) : q (Sum.elim iM iF a) = c a := by
    simp only [q, Equiv.ofBijective_symm_apply_apply]
  have hqα (z : X) : q (G.α z) = q z := by
    obtain ⟨a, rfl⟩ := h.bijective.surjective z
    obtain ⟨p, hMp, hFp⟩ := h.simple
    obtain ⟨b, hb⟩ := GluingPair.exists_pair hMp.mem_periodicPts hFp.mem_periodicPts h.genuine a
    rw [h.edge hb, hq, hq, hα a b hb]
  have hqφ (z : X) : q (G.facePerm z) = q z := by
    obtain ⟨d | x, rfl⟩ := h.bijective.surjective z
    · rw [hq, Sum.elim_inl, h.face_host, ← hM]
      exact hq (.inl _)
    · rw [hq, Sum.elim_inr, h.face_filling, ← hF]
      exact hq (.inr _)
  have hqσ (z : X) : q (G.σ z) = q z := by
    rw [← hqα z, ← hqφ (G.α z), G.facePerm_apply, G.α_α]
  rw [← hq a, ← hq b]
  exact (G.isConnected_iff_forall_invariant.mp hG).2 (q · = q (Sum.elim iM iF b))
    (fun z ↦ by rw [hqσ]) (fun z ↦ by rw [hqα]) _ _ rfl

/-- If a gluing is connected, then so is the host. -/
theorem isConnected_host (h : IsGluing M η F r G iM iF) (hG : G.IsConnected) : M.IsConnected := by
  have hη (j : ℕ) : M.componentOf ((M.facePerm⁻¹ ^ j) η) = M.componentOf η :=
    M.componentOf_eq_of_faceOf_eq (not_not.mp (M.mem_offFace_iff_faceOf_ne.not.mp (hole_notMem j)))
  -- Collapse the filling to the component of the hole.
  have hc (d : M.offFace η) : M.componentOf d = M.componentOf η := by
    have := h.apply_eq_of_isConnected hG
      (c := Sum.elim (fun d ↦ M.componentOf d) fun _ ↦ M.componentOf η) ?_ ?_ ?_ (.inl d)
      (.inl ⟨M.α η, h.genuine η (.refl _ _)⟩)
    · simpa using this
    · rintro _ _ (hd | _ | ⟨j, hd, -⟩ | ⟨j, hd, -⟩ | ⟨j, k, hd, hd', -⟩)
      · simp [← hd]
      · rfl
      · simp only [Sum.elim_inl, Sum.elim_inr, ← hd, M.componentOf_α, hη]
      · simp only [Sum.elim_inl, Sum.elim_inr, ← hd, M.componentOf_α, hη]
      · simp only [Sum.elim_inl, ← hd, ← hd', M.componentOf_α, hη]
    · exact fun d ↦ M.componentOf_eq_of_faceOf_eq (M.faceOf_facePerm d)
    · exact fun _ ↦ rfl
  have hall (d : D) : M.componentOf d = M.componentOf η := by
    by_cases hd : d ∈ M.offFace η
    · exact hc ⟨d, hd⟩
    · rw [← M.componentOf_α, hc ⟨_, h.α_hole_mem hd⟩]
  exact M.isConnected_iff_componentOf_eq.mpr ⟨⟨η⟩, fun d d' ↦ (hall d).trans (hall d').symm⟩

/-- If a gluing is connected, then so is the filling. -/
theorem isConnected_filling (h : IsGluing M η F r G iM iF) (hG : G.IsConnected) :
    F.IsConnected := by
  have hr (j : ℕ) : F.componentOf ((F.facePerm ^ j) r) = F.componentOf r :=
    F.componentOf_eq_of_faceOf_eq
      (not_not.mp (F.mem_offFace_iff_faceOf_ne.not.mp (boundary_notMem j)))
  -- Collapse the host to the component of the removed filling face.
  have hc (x : F.offFace r) : F.componentOf x = F.componentOf r := by
    refine h.apply_eq_of_isConnected hG
      (c := Sum.elim (fun _ ↦ F.componentOf r) fun x ↦ F.componentOf x) ?_ ?_ ?_ (.inr x)
      (.inl ⟨M.α η, h.genuine η (.refl _ _)⟩)
    · rintro _ _ (_ | hx | ⟨j, -, hx⟩ | ⟨j, -, hx⟩ | _)
      · rfl
      · simp [← hx]
      · simp [← hx, hr]
      · simp [← hx, hr]
      · rfl
    · exact fun _ ↦ rfl
    · exact fun x ↦ F.componentOf_eq_of_faceOf_eq (F.faceOf_facePerm x)
  have hall (x : E) : F.componentOf x = F.componentOf r := by
    by_cases hx : x ∈ F.offFace r
    · exact hc ⟨x, hx⟩
    · exact F.componentOf_eq_of_faceOf_eq (not_not.mp (F.mem_offFace_iff_faceOf_ne.not.mp hx))
  exact F.isConnected_iff_componentOf_eq.mpr ⟨⟨r⟩, fun x x' ↦ (hall x).trans (hall x').symm⟩

section Finite

variable [Finite D] [Finite E] [Finite X]

/-- **The Euler characteristic of a gluing** of finite maps is the sum of those of the two pieces
minus `2`. The pieces can be disconnected. -/
theorem eulerChar_add_two (h : IsGluing M η F r G iM iF) :
    G.eulerChar + 2 = M.eulerChar + F.eulerChar := by
  have hV := h.vertexCount_add_faceDegree fun d _ ↦ M.σ.injective.mem_periodicPts d
  have hE := h.edgeCount_add_faceDegree
  have hF := h.faceCount_add_two
  simp only [CombinatorialMap.eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount]
  omega

/-- **The genus is additive**: a gluing of finite connected maps has the sum of their genera. In
particular the handles of the host survive every filling. -/
theorem genus_eq (h : IsGluing M η F r G iM iF) (hM : M.IsConnected) (hF : F.IsConnected) :
    G.genus = M.genus + F.genus := by
  have hG := h.isConnected hM hF fun d _ ↦ M.σ.injective.mem_periodicPts d
  have := hG.two_sub_two_mul_genus
  have := hM.two_sub_two_mul_genus
  have := hF.two_sub_two_mul_genus
  have := h.eulerChar_add_two
  omega

/-- **A gluing of finite planar maps is planar.** -/
theorem isPlanar (h : IsGluing M η F r G iM iF) (hM : M.IsPlanar) (hF : F.IsPlanar) :
    G.IsPlanar := by
  rw [CombinatorialMap.isPlanar_iff_genus_eq_zero, h.genus_eq hM.isConnected hF.isConnected,
    hM.genus_eq_zero, hF.genus_eq_zero]
  exact ⟨h.isConnected hM.isConnected hF.isConnected fun d _ ↦ M.σ.injective.mem_periodicPts d, rfl⟩

/-- **A gluing of finite maps is planar iff both pieces are planar.** -/
theorem isPlanar_iff (h : IsGluing M η F r G iM iF) :
    G.IsPlanar ↔ M.IsPlanar ∧ F.IsPlanar := by
  refine ⟨fun hG ↦ ?_, fun hp ↦ h.isPlanar hp.1 hp.2⟩
  have hM := h.isConnected_host hG.isConnected
  have hF := h.isConnected_filling hG.isConnected
  have hg := h.genus_eq hM hF
  rw [hG.genus_eq_zero] at hg
  simp only [CombinatorialMap.isPlanar_iff_genus_eq_zero]
  exact ⟨⟨hM, by omega⟩, hF, by omega⟩

end Finite

end TauCeti.IsGluing
