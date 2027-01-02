/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Gluing
import TauCeti.GroupTheory.Perm.Cycle.PeriodicOrbit

/-!
# Cutting a gluing of combinatorial maps

Let `G` be a gluing of a filling `F`, at its boundary dart `r`, into the hole of a host `M`
(`TauCeti.IsGluing`), with injections `iM` and `iF` of the surviving darts. This file recovers
the filling from `G`.

* If `M` is connected and the vertices on the hole have finitely many darts, then `iM` is
  determined by `G` and its value at one dart: one traces `M` and `G` together, along the boundaries
  of the faces and across the edges whose two darts survive
  (`TauCeti.IsGluing.comp_host_eq_of_apply_eq`).
* The map `iM` determines the filling. The darts of `F` are the darts of `G` off the image of `iM`
  and the darts of the removed boundary, which the seam matches with the hole. Hence two fillings of
  `M` whose gluings are the same map `G` with the same injection of the host are isomorphic, with
  their boundary darts (`TauCeti.IsGluing.exists_equiv_filling`). Neither the pieces nor the gluing
  need be connected.
* Therefore two fillings of `M` with isomorphic gluings, rooted at the image of one host dart, are
  isomorphic (`TauCeti.IsGluing.exists_equiv_filling_of_apply_eq`).
* The seam pairs two host darts exactly when a connected filling is the single edge
  (`TauCeti.IsGluing.offFace_filling_eq_empty_iff`).

The geometric operation is described by Bertoin, Curien and Kortchemski, *Random planar maps &
growth-fragmentations*, Ann. Probab. 46 (2018), 207–260, §§2.1–2.2 (arXiv:1507.02265).
-/

public section

open Equiv Function Set

namespace TauCeti

namespace IsGluing

variable {D E E' X Y : Type*} {M : CombinatorialMap D} {F : CombinatorialMap E}
variable {F' : CombinatorialMap E'} {η : D} {r : E} {r' : E'}
variable {G : CombinatorialMap X} {G' : CombinatorialMap Y}
variable {iM : M.offFace η → X} {iF : F.offFace r → X}

/-- **Tracing the host in a gluing.** Let the host be connected, with finitely many darts at each
vertex on the hole. A map of darts between two gluings into this host that commutes with the
rotations and the edge involutions, and carries the image of one surviving host dart to its image
in the other gluing, does so for all of them. In particular, for the identity of one glued map, the
injection of the surviving host darts is determined by its value at one dart. -/
theorem comp_host_eq_of_apply_eq {jM : M.offFace η → Y} {jF : F'.offFace r' → Y}
    (h : IsGluing M η F r G iM iF) (h' : IsGluing M η F' r' G' jM jF) (hM : M.IsConnected)
    (hfin : ∀ d, M.facePerm.SameCycle η d → d ∈ periodicPts M.σ) {e : X → Y}
    (hσ : ∀ z, e (G.σ z) = G'.σ (e z)) (hα : ∀ z, e (G.α z) = G'.α (e z))
    {ρ : M.offFace η} (hρ : e (iM ρ) = jM ρ) : e ∘ iM = jM := by
  have hφ (z) : e (G.facePerm z) = G'.facePerm (e z) := by
    simp only [CombinatorialMap.facePerm_apply, hσ, hα]
  obtain ⟨p, hη, -⟩ := h.simple
  have key := hM.forall_mem_offFace_of_invariant hη.hasSimpleBoundary hfin
    (p := fun d ↦ ∀ hd : d ∈ M.offFace η, e (iM ⟨d, hd⟩) = jM ⟨d, hd⟩) ?_ ?_ ρ.property fun _ ↦ hρ
  · exact funext fun d ↦ key d d.property d.property
  · intro d hd
    have hd' := M.facePerm_mem_offFace_iff.2 hd
    rw [forall_prop_of_true hd, forall_prop_of_true hd', ← h.face_host ⟨d, hd⟩,
      ← h'.face_host ⟨d, hd⟩, hφ, G'.facePerm.injective.eq_iff]
  · intro d hd hd'
    have hG : G.α (iM ⟨d, hd⟩) = iM ⟨M.α d, hd'⟩ := h.edge (.host rfl)
    have hG' : G'.α (jM ⟨d, hd⟩) = jM ⟨M.α d, hd'⟩ := h'.edge (.host rfl)
    rw [forall_prop_of_true hd, forall_prop_of_true hd', ← hG, ← hG', hα, G'.α.injective.eq_iff]

section Filling

variable {jF : F'.offFace r' → X}

/-- Indices along the hole and along the boundary of the filling repeat at the same time. -/
private theorem hole_pow_eq_iff (h : IsGluing M η F r G iM iF) {j k : ℕ} :
    (M.facePerm⁻¹ ^ j) η = (M.facePerm⁻¹ ^ k) η ↔ (F.facePerm ^ j) r = (F.facePerm ^ k) r := by
  obtain ⟨p, hM, hF⟩ := h.simple
  simp only [← zpow_natCast, Perm.zpow_apply_eq_zpow_apply_iff_minimalPeriod_dvd, Perm.inv_def,
    Perm.minimalPeriod_symm, ← CombinatorialMap.faceDegree_def, hM.faceDegree_eq, hF.faceDegree_eq]

/-- The darts of the hole do not survive. -/
private theorem hole_notMem (j : ℕ) : (M.facePerm⁻¹ ^ j) η ∉ M.offFace η := by
  rw [M.mem_offFace, not_not]
  exact .of_inv (Perm.SameCycle.refl _ _).pow_right

/-- The darts opposite to the hole survive. -/
private theorem α_hole_mem (h : IsGluing M η F r G iM iF) (j : ℕ) :
    M.α ((M.facePerm⁻¹ ^ j) η) ∈ M.offFace η :=
  h.genuine _ (.of_inv (Perm.SameCycle.refl _ _).pow_right)

/-- Every dart of the removed boundary of the filling has an index. -/
private theorem exists_pow_eq (h : IsGluing M η F r G iM iF) {x : E} (hx : x ∉ F.offFace r) :
    ∃ j : ℕ, (F.facePerm ^ j) r = x := by
  obtain ⟨p, -, hF⟩ := h.simple
  rw [F.mem_offFace, not_not] at hx
  obtain ⟨j, -, hj⟩ := hx.exists_pos_pow_eq_of_mem_periodicPts hF.mem_periodicPts
  exact ⟨j, hj⟩

/-- A surviving dart of one filling has the same image in the gluing as a surviving dart of any
other filling with the same injection of the host. -/
private theorem exists_filling_eq (h : IsGluing M η F r G iM iF) (h' : IsGluing M η F' r' G iM jF)
    (x : F.offFace r) : ∃ x', jF x' = iF x := by
  obtain ⟨d | x', hx'⟩ := h'.bijective.surjective (iF x)
  · exact ((Sum.elim_injective.1 h.bijective.injective).2.2 d x hx').elim
  · exact ⟨x', hx'⟩

/-- The darts of a filling are carried to those of another filling of the same hole with the same
injection of the host: a boundary dart to the one with the same index, and a surviving dart to the
one with the same image in the gluing. -/
private theorem exists_fillingMap (h : IsGluing M η F r G iM iF)
    (h' : IsGluing M η F' r' G iM jF) :
    ∃ f : E → E', (∀ j : ℕ, f ((F.facePerm ^ j) r) = (F'.facePerm ^ j) r') ∧
      ∀ x : F.offFace r, ∃ x' : F'.offFace r', f x = x' ∧ jF x' = iF x := by
  have hx (x : E) : ∃ y, (∀ j : ℕ, (F.facePerm ^ j) r = x → y = (F'.facePerm ^ j) r') ∧
      ∀ hx : x ∈ F.offFace r, ∃ x' : F'.offFace r', y = x' ∧ jF x' = iF ⟨x, hx⟩ := by
    by_cases hx : x ∈ F.offFace r
    · obtain ⟨x', hx'⟩ := h.exists_filling_eq h' ⟨x, hx⟩
      refine ⟨x', ?_, fun _ ↦ ⟨x', rfl, hx'⟩⟩
      rintro j rfl
      exact (F.mem_offFace.1 hx (Perm.SameCycle.refl _ _).pow_right).elim
    · obtain ⟨j, rfl⟩ := h.exists_pow_eq hx
      exact ⟨_, fun k hk ↦ h'.hole_pow_eq_iff.1 (h.hole_pow_eq_iff.2 hk.symm), fun h ↦ (hx h).elim⟩
  choose f hf hf' using hx
  exact ⟨f, fun j ↦ hf _ j rfl, fun x ↦ hf' x x.property⟩

/-- A map of darts that matches the boundary indices of two fillings and the images of their
surviving darts commutes with the face permutations. -/
private theorem fillingMap_facePerm (h : IsGluing M η F r G iM iF)
    (h' : IsGluing M η F' r' G iM jF) {f : E → E'}
    (hf : ∀ j : ℕ, f ((F.facePerm ^ j) r) = (F'.facePerm ^ j) r')
    (hf' : ∀ x : F.offFace r, ∃ x' : F'.offFace r', f x = x' ∧ jF x' = iF x) (x : E) :
    f (F.facePerm x) = F'.facePerm (f x) := by
  by_cases hx : x ∈ F.offFace r
  · obtain ⟨y, hy, hyx⟩ := hf' ⟨x, hx⟩
    obtain ⟨z, hz, hzx⟩ := hf' ⟨_, F.facePerm_mem_offFace_iff.2 hx⟩
    have : jF z = jF ⟨_, F'.facePerm_mem_offFace_iff.2 y.property⟩ := by
      rw [hzx, ← h.face_filling ⟨x, hx⟩, ← h'.face_filling, hyx]
    rw [hz, hy, (Sum.elim_injective.1 h'.bijective.injective).2.1 this]
  · obtain ⟨j, rfl⟩ := h.exists_pow_eq hx
    rw [← Perm.mul_apply, ← pow_succ', hf, hf, pow_succ', Perm.mul_apply]

/-- A map of darts that matches the boundary indices of two fillings and the images of their
surviving darts commutes with the edge involutions. -/
private theorem fillingMap_α (h : IsGluing M η F r G iM iF)
    (h' : IsGluing M η F' r' G iM jF) {f : E → E'}
    (hf : ∀ j : ℕ, f ((F.facePerm ^ j) r) = (F'.facePerm ^ j) r')
    (hf' : ∀ x : F.offFace r, ∃ x' : F'.offFace r', f x = x' ∧ jF x' = iF x) (x : E) :
    f (F.α x) = F'.α (f x) := by
  -- It is enough to treat an edge with a surviving dart, and an edge with two boundary darts.
  have hoff {x : E} (hx : F.α x ∈ F.offFace r) : f (F.α x) = F'.α (f x) := by
    obtain ⟨y, hy, hyx⟩ := hf' ⟨_, hx⟩
    by_cases hx' : x ∈ F.offFace r
    · obtain ⟨z, hz, hzx⟩ := hf' ⟨x, hx'⟩
      have hG : G.α (jF z) = jF y := by rw [hzx, hyx]; exact h.edge (.filling rfl)
      rw [hy, hz, GluingPair.inr_inr_iff.1 (h'.edge_iff (a := .inr z) (b := .inr y) |>.1 hG)]
    · obtain ⟨j, rfl⟩ := h.exists_pow_eq hx'
      have hd := h.α_hole_mem j
      have hG : G.α (iM ⟨_, hd⟩) = jF y := by rw [hyx]; exact h.edge (.seam j rfl rfl)
      obtain ⟨k, hk, hky⟩ :=
        GluingPair.inl_inr_iff.1 (h'.edge_iff (a := .inl ⟨_, hd⟩) (b := .inr y) |>.1 hG)
      rw [hy, ← hky, hf, h'.hole_pow_eq_iff.1 (M.α.injective hk)]
  by_cases hx : F.α x ∈ F.offFace r
  · exact hoff hx
  by_cases hx' : x ∈ F.offFace r
  · rw [← F'.α.injective.eq_iff, F'.α_α, ← hoff (by rwa [F.α_α]), F.α_α]
  obtain ⟨j, rfl⟩ := h.exists_pow_eq hx'
  obtain ⟨k, hk⟩ := h.exists_pow_eq hx
  have hd := h.α_hole_mem
  have hG : G.α (iM ⟨_, hd j⟩) = iM ⟨_, hd k⟩ := h.edge (.fold j k rfl rfl hk.symm)
  obtain hα | ⟨j', k', hj, hk', hα⟩ := GluingPair.inl_inl_iff.1
    (h'.edge_iff (a := .inl ⟨_, hd j⟩) (b := .inl ⟨_, hd k⟩) |>.1 hG)
  · -- The seam edge would be an edge of the host with both darts on the hole.
    rw [M.α_α] at hα
    exact (hole_notMem j (by rw [hα]; exact hd k)).elim
  · rw [← hk, hf, hf, ← h'.hole_pow_eq_iff.1 (M.α.injective hj), hα,
      h'.hole_pow_eq_iff.1 (M.α.injective hk')]

/-- The maps of darts between two fillings in the two directions, each matching the boundary indices
and the images of the surviving darts, are inverse to each other. -/
private theorem fillingMap_leftInverse (h : IsGluing M η F r G iM iF) {f : E → E'} {g : E' → E}
    (hf : ∀ j : ℕ, f ((F.facePerm ^ j) r) = (F'.facePerm ^ j) r')
    (hf' : ∀ x : F.offFace r, ∃ x' : F'.offFace r', f x = x' ∧ jF x' = iF x)
    (hg : ∀ j : ℕ, g ((F'.facePerm ^ j) r') = (F.facePerm ^ j) r)
    (hg' : ∀ x' : F'.offFace r', ∃ x : F.offFace r, g x' = x ∧ iF x = jF x') :
    LeftInverse g f := by
  intro x
  by_cases hx : x ∈ F.offFace r
  · obtain ⟨y, hy, hyx⟩ := hf' ⟨x, hx⟩
    obtain ⟨z, hz, hzy⟩ := hg' y
    rw [hy, hz, (Sum.elim_injective.1 h.bijective.injective).2.1 (hzy.trans hyx)]
  · obtain ⟨j, rfl⟩ := h.exists_pow_eq hx
    rw [hf, hg]

/-- **Cutting a gluing recovers the filling.** Two fillings of the same hole whose gluings are the
same map with the same injection of the surviving host darts are isomorphic, by an isomorphism that
carries the marked boundary dart to the marked boundary dart and each surviving dart to the one with
the same image in the gluing. Neither the pieces nor the gluing need be connected. -/
theorem exists_equiv_filling (h : IsGluing M η F r G iM iF) (h' : IsGluing M η F' r' G iM jF) :
    ∃ f : E ≃ E', f r = r' ∧ (∀ x : F.offFace r, ∃ x' : F'.offFace r', f x = x' ∧ jF x' = iF x) ∧
      ∀ x, f (F.σ x) = F'.σ (f x) ∧ f (F.α x) = F'.α (f x) := by
  obtain ⟨f, hf, hf'⟩ := h.exists_fillingMap h'
  obtain ⟨g, hg, hg'⟩ := h'.exists_fillingMap h
  have hα := h.fillingMap_α h' hf hf'
  refine ⟨⟨f, g, h.fillingMap_leftInverse hf hf' hg hg', h'.fillingMap_leftInverse hg hg' hf hf'⟩,
    by simpa using hf 0, hf', fun x ↦ ⟨?_, hα x⟩⟩
  simp only [Equiv.coe_fn_mk, ← F.facePerm_mul_α, ← F'.facePerm_mul_α, Perm.mul_apply,
    h.fillingMap_facePerm h' hf hf', hα]

end Filling

/-- **Fillings with isomorphic rooted gluings are isomorphic.** Let the host be connected, with
finitely many darts at each vertex on the hole. If an isomorphism between two gluings into this host
carries the image of one surviving host dart to its image in the other gluing, then the two fillings
are isomorphic, by an isomorphism that preserves the marked boundary darts and is compatible with
the isomorphism of the gluings on the surviving darts. The fillings need not be connected. -/
theorem exists_equiv_filling_of_apply_eq {jM : M.offFace η → Y} {jF : F'.offFace r' → Y}
    (h : IsGluing M η F r G iM iF) (h' : IsGluing M η F' r' G' jM jF) (hM : M.IsConnected)
    (hfin : ∀ d, M.facePerm.SameCycle η d → d ∈ periodicPts M.σ) (e : X ≃ Y)
    (hσ : ∀ z, e (G.σ z) = G'.σ (e z)) (hα : ∀ z, e (G.α z) = G'.α (e z))
    {ρ : M.offFace η} (hρ : e (iM ρ) = jM ρ) :
    ∃ f : E ≃ E', f r = r' ∧
      (∀ x : F.offFace r, ∃ x' : F'.offFace r', f x = x' ∧ jF x' = e (iF x)) ∧
      ∀ x, f (F.σ x) = F'.σ (f x) ∧ f (F.α x) = F'.α (f x) := by
  have he := h.comp_equiv e hσ hα
  rw [h.comp_host_eq_of_apply_eq h' hM hfin hσ hα hρ] at he
  exact he.exists_equiv_filling h'

/-- **The folded seam.** The seam pairs the images of two host darts that are not opposite in the
host exactly when a connected filling has no dart off its boundary, that is, when the filling is the
single edge (`TauCeti.CombinatorialMap.HasSimpleBoundary.eq_or_eq_α_of_faceOf_α_eq`). A disconnected
filling made of the single edge and of other components has surviving darts and a folded seam. -/
theorem offFace_filling_eq_empty_iff (h : IsGluing M η F r G iM iF) (hF : F.IsConnected) :
    F.offFace r = ∅ ↔ ∃ d d' : M.offFace η, G.α (iM d) = iM d' ∧ M.α d ≠ d' := by
  obtain ⟨p, -, hr⟩ := h.simple
  constructor
  · intro hempty
    obtain ⟨k, hk⟩ := h.exists_pow_eq (x := F.α r) (by simp [hempty])
    have hα : F.α ((F.facePerm ^ 0) r) = (F.facePerm ^ k) r := by
      rw [hk, pow_zero, Perm.one_apply]
    have hd := h.α_hole_mem
    refine ⟨⟨_, hd 0⟩, ⟨_, hd k⟩, h.edge (.fold 0 k rfl rfl hα), fun hη ↦ ?_⟩
    rw [M.α_α] at hη
    exact hole_notMem 0 (by rw [hη]; exact hd k)
  · rintro ⟨d, d', hG, hdd'⟩
    obtain hα | ⟨j, k, -, -, hjk⟩ :=
      GluingPair.inl_inl_iff.1 (h.edge_iff (a := .inl d) (b := .inl d') |>.1 hG)
    · exact (hdd' hα).elim
    have hj (i : ℕ) : F.faceOf ((F.facePerm ^ i) r) = F.faceOf r := by
      rw [Perm.coe_pow, F.faceOf_iterate_facePerm]
    exact (hr.hasSimpleBoundary.faceOf_α_eq_iff_offFace_eq_empty hF (hj j)).1 (by rw [hjk, hj])

end IsGluing

end TauCeti
