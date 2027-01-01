/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.LocallyFinite
public import TauCeti.Combinatorics.CombinatorialMap.SimpleBoundary
import TauCeti.Dynamics.PeriodicPts.Finite
import TauCeti.GroupTheory.Perm.Cycle.PeriodicOrbit
import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Gluing combinatorial maps along a face

The hole and the filling boundary must be simple faces of the same positive degree, and every
hole dart must have its opposite outside the hole. The two marked faces are removed. Their
opposite darts are paired by matching the boundary walks in reverse order, starting at the marked
darts. When both darts of a filling edge lie on
the removed face, their two host partners are paired directly. In particular, a single-edge
filling folds a digon. All other faces survive with their original cyclic orders.

The gluing presentation determines the result up to isomorphism. For locally finite pieces,
the construction gives a locally finite gluing.

The geometric operation is described by Bertoin, Curien and Kortchemski, *Random planar maps &
growth-fragmentations*, Ann. Probab. 46 (2018), 207–260, §§2.1–2.2 (arXiv:1507.02265).
-/

public section

open Equiv Function Set
open Equiv.Perm

namespace TauCeti

variable {D E : Type*}

/-- The pairs of opposite darts prescribed by gluing the face of `r` into that of `η`.
The removed walks are matched at nonnegative indices, starting at `η` and `r` with opposite
orientations. When the marked faces have the same finite positive degree, the indices cover
both faces. Opposite darts on the removed filling face give a pair of host darts. -/
inductive GluingPair (M : CombinatorialMap D) (η : D) (F : CombinatorialMap E) (r : E) :
    M.offFace η ⊕ F.offFace r → M.offFace η ⊕ F.offFace r → Prop
  | host {d d' : M.offFace η} (h : M.α d = d') : GluingPair M η F r (.inl d) (.inl d')
  | filling {x x' : F.offFace r} (h : F.α x = x') : GluingPair M η F r (.inr x) (.inr x')
  | seam {d : M.offFace η} {x : F.offFace r} (j : ℕ)
      (hd : M.α ((M.facePerm⁻¹ ^ j) η) = d) (hx : F.α ((F.facePerm ^ j) r) = x) :
      GluingPair M η F r (.inl d) (.inr x)
  | seamSymm {d : M.offFace η} {x : F.offFace r} (j : ℕ)
      (hd : M.α ((M.facePerm⁻¹ ^ j) η) = d) (hx : F.α ((F.facePerm ^ j) r) = x) :
      GluingPair M η F r (.inr x) (.inl d)
  | fold {d d' : M.offFace η} (j k : ℕ)
      (hd : M.α ((M.facePerm⁻¹ ^ j) η) = d) (hd' : M.α ((M.facePerm⁻¹ ^ k) η) = d')
      (h : F.α ((F.facePerm ^ j) r) = (F.facePerm ^ k) r) :
      GluingPair M η F r (.inl d) (.inl d')

namespace GluingPair

variable {M : CombinatorialMap D} {F : CombinatorialMap E} {η : D} {r : E}
variable {a b : M.offFace η ⊕ F.offFace r}

/-- The prescribed edge pairs are symmetric. -/
theorem symm (h : GluingPair M η F r a b) : GluingPair M η F r b a := by
  cases h with
  | host h => exact .host (by rw [← h, M.α_α])
  | filling h => exact .filling (by rw [← h, F.α_α])
  | seam j hd hx => exact .seamSymm j hd hx
  | seamSymm j hd hx => exact .seam j hd hx
  | fold j k hd hd' h => exact .fold k j hd' hd (by rw [← h, F.α_α])

/-- Two surviving host darts are paired along an old edge or by folding a filling edge whose
two darts lie on the removed filling face. -/
@[simp]
theorem inl_inl_iff {d d' : M.offFace η} :
    GluingPair M η F r (.inl d) (.inl d') ↔ M.α d = d' ∨
      ∃ j k : ℕ, M.α ((M.facePerm⁻¹ ^ j) η) = d ∧ M.α ((M.facePerm⁻¹ ^ k) η) = d' ∧
        F.α ((F.facePerm ^ j) r) = (F.facePerm ^ k) r := by
  constructor
  · intro h
    cases h with
    | host h => exact Or.inl h
    | fold j k hd hd' h => exact Or.inr ⟨j, k, hd, hd', h⟩
  · rintro (h | ⟨j, k, hd, hd', h⟩)
    · exact .host h
    · exact .fold j k hd hd' h

/-- Two surviving filling darts are paired exactly when they were opposite in the filling. -/
@[simp]
theorem inr_inr_iff {x x' : F.offFace r} :
    GluingPair M η F r (.inr x) (.inr x') ↔ F.α x = x' :=
  ⟨fun h ↦ by cases h with | filling h => exact h, .filling⟩

/-- A host dart and a filling dart are paired when they lie opposite the same index along
the two oppositely oriented walks. -/
@[simp]
theorem inl_inr_iff {d : M.offFace η} {x : F.offFace r} :
    GluingPair M η F r (.inl d) (.inr x) ↔
      ∃ j : ℕ, M.α ((M.facePerm⁻¹ ^ j) η) = d ∧ F.α ((F.facePerm ^ j) r) = x := by
  constructor
  · intro h
    cases h with | seam j hd hx => exact ⟨j, hd, hx⟩
  · rintro ⟨j, hd, hx⟩
    exact .seam j hd hx

/-- A filling dart and a host dart are paired exactly when they lie opposite the same index along
the two oppositely oriented walks. -/
@[simp]
theorem inr_inl_iff {d : M.offFace η} {x : F.offFace r} :
    GluingPair M η F r (.inr x) (.inl d) ↔
      ∃ j : ℕ, M.α ((M.facePerm⁻¹ ^ j) η) = d ∧ F.α ((F.facePerm ^ j) r) = x :=
  ⟨fun h ↦ inl_inr_iff.mp h.symm, fun h ↦ (inl_inr_iff.mpr h).symm⟩

private theorem boundary_pow_eq_iff (hp : M.faceDegree η = F.faceDegree r) (j k : ℕ) :
    (M.facePerm⁻¹ ^ j) η = (M.facePerm⁻¹ ^ k) η ↔
      (F.facePerm ^ j) r = (F.facePerm ^ k) r := by
  simp only [← zpow_natCast, zpow_apply_eq_zpow_apply_iff_minimalPeriod_dvd,
    Perm.inv_def, minimalPeriod_symm, ← CombinatorialMap.faceDegree_def, hp]

/-- Every surviving dart has a prescribed opposite when the marked faces have the same finite
positive degree and each hole dart has its opposite outside the hole. -/
theorem exists_pair (hp : M.faceDegree η = F.faceDegree r)
    (hη : η ∈ periodicPts M.facePerm)
    (hg : ∀ d, M.facePerm.SameCycle η d → M.α d ∈ M.offFace η)
    (a : M.offFace η ⊕ F.offFace r) : ∃ b, GluingPair M η F r a b := by
  classical
  have hη' : η ∈ periodicPts (↑(M.facePerm⁻¹) : D → D) := by
    simpa only [← minimalPeriod_pos_iff_mem_periodicPts, Perm.inv_def, minimalPeriod_symm] using hη
  have hr := F.faceDegree_pos_iff.mp (hp ▸ M.faceDegree_pos_iff.mpr hη)
  have hostDart (j : ℕ) : M.α ((M.facePerm⁻¹ ^ j) η) ∈ M.offFace η :=
    hg _ (SameCycle.of_inv ((SameCycle.refl _ _).pow_right (n := j)))
  cases a with
  | inl d =>
    by_cases hd : M.α d ∈ M.offFace η
    · exact ⟨.inl ⟨_, hd⟩, .host rfl⟩
    have hc : M.facePerm⁻¹.SameCycle η (M.α d) := by
      simpa only [CombinatorialMap.mem_offFace, not_not, sameCycle_inv] using hd
    obtain ⟨j, -, hj⟩ := hc.exists_pos_pow_eq_of_mem_periodicPts hη'
    have h : M.α ((M.facePerm⁻¹ ^ j) η) = d := by rw [hj, M.α_α]
    by_cases hx : F.α ((F.facePerm ^ j) r) ∈ F.offFace r
    · exact ⟨.inr ⟨_, hx⟩, .seam j h rfl⟩
    have hc : F.facePerm.SameCycle r (F.α ((F.facePerm ^ j) r)) := by
      simpa only [CombinatorialMap.mem_offFace, not_not] using hx
    obtain ⟨k, -, hk⟩ := hc.exists_pos_pow_eq_of_mem_periodicPts hr
    exact ⟨.inl ⟨_, hostDart k⟩, .fold j k h rfl hk.symm⟩
  | inr x =>
    by_cases hx : F.α x ∈ F.offFace r
    · exact ⟨.inr ⟨_, hx⟩, .filling rfl⟩
    have hc : F.facePerm.SameCycle r (F.α x) := by
      simpa only [CombinatorialMap.mem_offFace, not_not] using hx
    obtain ⟨j, -, hj⟩ := hc.exists_pos_pow_eq_of_mem_periodicPts hr
    exact ⟨.inl ⟨_, hostDart j⟩, .seamSymm j rfl (by rw [hj, F.α_α])⟩

/-- Equal marked face degrees ensure that a surviving dart has at most one prescribed opposite.
This also applies when both marked faces are infinite and have degree zero. -/
theorem right_unique (hp : M.faceDegree η = F.faceDegree r)
    {c : M.offFace η ⊕ F.offFace r}
    (hab : GluingPair M η F r a b) (hac : GluingPair M η F r a c) : b = c := by
  have hM (j : ℕ) : M.facePerm.SameCycle η ((M.facePerm⁻¹ ^ j) η) :=
    SameCycle.of_inv ((SameCycle.refl _ _).pow_right (n := j))
  have hF (j : ℕ) : F.facePerm.SameCycle r ((F.facePerm ^ j) r) := (SameCycle.refl _ _).pow_right
  have m (d : M.offFace η) : ¬ M.facePerm.SameCycle η d := M.mem_offFace.mp d.property
  have f (x : F.offFace r) : ¬ F.facePerm.SameCycle r x := F.mem_offFace.mp x.property
  have hmatch := boundary_pow_eq_iff hp
  cases hab <;> cases hac <;>
    grind [CombinatorialMap.α_α, Subtype.ext, Equiv.injective]

/-- When the marked face degrees agree, every prescribed pair consists of distinct darts.
This also applies when both degrees are zero. -/
theorem ne (hp : M.faceDegree η = F.faceDegree r) (h : GluingPair M η F r a b) : a ≠ b := by
  rintro rfl
  cases h with
  | host h => exact M.α_free _ h
  | filling h => exact F.α_free _ h
  | fold j k hj hk h =>
    have he := M.α.injective (hj.trans hk.symm)
    exact F.α_free _ (h.trans ((boundary_pow_eq_iff hp j k).mp he).symm)

end GluingPair

/-- A presentation of the gluing of `F` at its boundary dart `r` into the hole of `M` at `η`.
The marked faces are simple of the same positive degree, and every hole dart has its opposite
outside the hole. The injections of the surviving darts together exhaust the glued map.
The face permutations on the surviving darts are preserved, and all new edges are prescribed by
`GluingPair`. This includes the folded seam when the filling is the single edge. -/
@[mk_iff]
structure IsGluing (M : CombinatorialMap D) (η : D) (F : CombinatorialMap E) (r : E)
    {X : Type*} (G : CombinatorialMap X) (iM : M.offFace η → X) (iF : F.offFace r → X) : Prop where
  /-- The hole and the filling boundary are simple of the same degree. -/
  simple : ∃ p, M.IsSimpleFace η p ∧ F.IsSimpleFace r p
  /-- Each hole dart has its opposite dart outside the hole. -/
  genuine : ∀ d, M.facePerm.SameCycle η d → M.α d ∈ M.offFace η
  /-- The images of the two sets of surviving darts are disjoint and exhaust the gluing. -/
  bijective : Bijective (Sum.elim iM iF)
  /-- The face successor on each surviving host face is preserved. -/
  face_host : ∀ (d : M.offFace η), G.facePerm (iM d) =
    iM ⟨M.facePerm d, M.facePerm_mem_offFace_iff.mpr d.property⟩
  /-- The face successor on each surviving filling face is preserved. -/
  face_filling : ∀ (x : F.offFace r), G.facePerm (iF x) =
    iF ⟨F.facePerm x, F.facePerm_mem_offFace_iff.mpr x.property⟩
  /-- The edge involution realizes all prescribed pairs. -/
  edge : ∀ {a b}, GluingPair M η F r a b →
    G.α (Sum.elim iM iF a) = Sum.elim iM iF b

namespace IsGluing

variable {M : CombinatorialMap D} {F : CombinatorialMap E} {η : D} {r : E}
variable {X Y : Type*} {G : CombinatorialMap X} {G' : CombinatorialMap Y}
variable {iM : M.offFace η → X} {iF : F.offFace r → X}
variable {jM : M.offFace η → Y} {jF : F.offFace r → Y}

private theorem exists_pair_of_isGluing (h : IsGluing M η F r G iM iF)
    (a : M.offFace η ⊕ F.offFace r) :
    ∃ b, GluingPair M η F r a b := by
  obtain ⟨p, hM, hF⟩ := h.simple
  exact GluingPair.exists_pair (hM.faceDegree_eq.trans hF.faceDegree_eq.symm)
    hM.mem_periodicPts h.genuine a

/-- The images of two surviving darts are opposite exactly when they form a prescribed pair. -/
theorem edge_iff (h : IsGluing M η F r G iM iF) {a b : M.offFace η ⊕ F.offFace r} :
    G.α (Sum.elim iM iF a) = Sum.elim iM iF b ↔
      GluingPair M η F r a b := by
  refine ⟨fun hab ↦ ?_, h.edge⟩
  obtain ⟨c, hc⟩ := h.exists_pair_of_isGluing a
  exact h.bijective.injective ((h.edge hc).symm.trans hab) ▸ hc

/-- Two presentations of the same gluing are isomorphic by an equivalence carrying each
surviving dart of either piece to its image in the other presentation. -/
theorem exists_equiv (h : IsGluing M η F r G iM iF) (h' : IsGluing M η F r G' jM jF) :
    ∃ e : X ≃ Y, (∀ d, e (iM d) = jM d) ∧ (∀ x, e (iF x) = jF x) ∧
      ∀ z, e (G.σ z) = G'.σ (e z) ∧ e (G.α z) = G'.α (e z) := by
  let e := (Equiv.ofBijective _ h.bijective).symm.trans (Equiv.ofBijective _ h'.bijective)
  have he (a) : e (Sum.elim iM iF a) = Sum.elim jM jF a := by
    simp [e]
  have hφ (z) : e (G.facePerm z) = G'.facePerm (e z) := by
    obtain ⟨d | x, rfl⟩ := h.bijective.surjective z
    · have hleft (d) : e (iM d) = jM d := he (.inl d)
      simp only [Sum.elim_inl, h.face_host, hleft, h'.face_host]
    · have hright (x) : e (iF x) = jF x := he (.inr x)
      simp only [Sum.elim_inr, h.face_filling, hright, h'.face_filling]
  have hα (z) : e (G.α z) = G'.α (e z) := by
    obtain ⟨a, rfl⟩ := h.bijective.surjective z
    obtain ⟨b, hb⟩ := h.exists_pair_of_isGluing a
    simp only [h.edge hb, he, h'.edge hb]
  refine ⟨e, fun d ↦ he (.inl d), fun x ↦ he (.inr x), fun z ↦ ⟨?_, hα z⟩⟩
  simp only [← G.facePerm_mul_α, ← G'.facePerm_mul_α, Perm.mul_apply, hφ, hα]

end IsGluing

namespace LocallyFiniteMap

private theorem gluing_periodic (M : LocallyFiniteMap D) (η : D) (F : LocallyFiniteMap E)
    (r : E) (hη : η ∈ periodicPts M.facePerm) (hr : r ∈ periodicPts F.facePerm)
    (α : Perm (M.offFace η ⊕ F.offFace r))
    (he : ∀ {a b}, GluingPair M.toCombinatorialMap η F.toCombinatorialMap r a b → α a = b)
    (d : M.offFace η ⊕ F.offFace r) :
    d ∈ periodicPts
      (Perm.sumCongr (M.facePerm.subtypePerm fun _ ↦ M.facePerm_mem_offFace_iff (r := η))
        (F.facePerm.subtypePerm fun _ ↦ F.facePerm_mem_offFace_iff (r := r)) * α) := by
  let i : M.offFace η ⊕ F.offFace r ↪ D ⊕ E :=
    (Function.Embedding.subtype _).sumMap (Function.Embedding.subtype _)
  let σ := Perm.sumCongr M.σ F.σ
  have hσ : ∀ a, a ∈ periodicPts σ := by
    rintro (a | b)
    · rw [← minimalPeriod_pos_iff_mem_periodicPts, minimalPeriod_sumCongr_inl]
      exact minimalPeriod_pos_of_mem_periodicPts (M.σ_periodic a)
    · rw [← minimalPeriod_pos_iff_mem_periodicPts, minimalPeriod_sumCongr_inr]
      exact minimalPeriod_pos_of_mem_periodicPts (F.σ_periodic b)
  refine mem_periodicPts_of_finite_disagreement σ _ (Equiv.injective _) i
    (fun a ↦ isPreperiodicPt_of_mem_periodicPts (hσ (i a))) ?_ d
  -- Only darts opposite one of the removed faces can change rotation successor.
  let t : Set (D ⊕ E) :=
    (Sum.inl '' (M.α '' {a | M.facePerm.SameCycle η a})) ∪
      (Sum.inr '' (F.α '' {b | F.facePerm.SameCycle r b}))
  have ht : t.Finite :=
    (((finite_setOf_sameCycle_of_mem_periodicPts hη).image M.α).image Sum.inl).union
      (((finite_setOf_sameCycle_of_mem_periodicPts hr).image F.α).image Sum.inr)
  refine (ht.preimage_embedding i).subset ?_
  rintro (a | b) h
  · have ha : M.α a ∉ M.offFace η := fun ha ↦ h (by
      rw [Perm.mul_apply, he (.host (d' := ⟨_, ha⟩) rfl)]
      simp [i, σ, CombinatorialMap.facePerm_apply])
    exact Or.inl ⟨a, ⟨M.α a, not_not.mp (M.mem_offFace.not.mp ha), M.α_α a⟩, by simp [i]⟩
  · have hb : F.α b ∉ F.offFace r := fun hb ↦ h (by
      rw [Perm.mul_apply, he (.filling (x' := ⟨_, hb⟩) rfl)]
      simp [i, σ, CombinatorialMap.facePerm_apply])
    exact Or.inr ⟨b, ⟨F.α b, not_not.mp (F.mem_offFace.not.mp hb), F.α_α b⟩, by simp [i]⟩

/-- A genuine simple hole admits a gluing with any filling having a simple boundary of the same
degree. A filling can be disconnected, and its marked face can be the face of a single edge.
The resulting darts form the disjoint sum of the two sets of surviving darts, and the underlying
combinatorial maps satisfy `IsGluing`. -/
theorem exists_isGluing (M : LocallyFiniteMap D) (η : D) (F : LocallyFiniteMap E) (r : E)
    {p : ℕ} (hM : M.IsSimpleFace η p) (hF : F.IsSimpleFace r p)
    (hg : ∀ d, M.facePerm.SameCycle η d → M.α d ∈ M.offFace η) :
    ∃ G : LocallyFiniteMap (M.offFace η ⊕ F.offFace r),
      IsGluing M.toCombinatorialMap η F.toCombinatorialMap r G.toCombinatorialMap
        Sum.inl Sum.inr := by
  classical
  have hp := hM.faceDegree_eq.trans hF.faceDegree_eq.symm
  have htotal := GluingPair.exists_pair hp hM.mem_periodicPts hg
  choose edge hedge using htotal
  have hinv : Involutive edge := fun a ↦
    GluingPair.right_unique hp (hedge (edge a)) (hedge a).symm
  let α := hinv.toPerm edge
  have he {a b} (h : GluingPair M.toCombinatorialMap η F.toCombinatorialMap r a b) :
      α a = b := by rw [Involutive.coe_toPerm]; exact GluingPair.right_unique hp (hedge a) h
  let φ := Perm.sumCongr (M.facePerm.subtypePerm fun _ ↦ M.facePerm_mem_offFace_iff (r := η))
    (F.facePerm.subtypePerm fun _ ↦ F.facePerm_mem_offFace_iff (r := r))
  have hα : IsPerfectMatching α := by
    refine isPerfectMatching_iff.mpr ⟨hinv.toPerm_involutive, fun a ↦ ?_⟩
    rw [Involutive.coe_toPerm]
    exact (GluingPair.ne hp (hedge a)).symm
  let N := CombinatorialMap.ofFacePerm φ α hα
  have hN : ∀ d, d ∈ periodicPts N.σ := by
    rw [CombinatorialMap.ofFacePerm_σ]
    exact gluing_periodic M η F r hM.mem_periodicPts hF.mem_periodicPts α he
  refine ⟨⟨N, hN⟩, ⟨⟨p, hM, hF⟩, hg, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [Sum.elim_inl_inr] using bijective_id
  · intro d
    simp [N, φ]
  · intro x
    simp [N, φ]
  · intro a b hab
    simpa [N] using he hab

end LocallyFiniteMap

end TauCeti
