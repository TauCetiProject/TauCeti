/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Pullback.Basic

/-!
# The pullback of a fibre bundle to a product, and its slices

Let `E` be a fibre bundle over a manifold `B` and let `M` be a manifold. The pullback of `E` along
the projection `B × M → B` has total space `E × M`. This file gives the two maps between the total
spaces: the canonical map `TauCeti.ManifoldTotalSpace.pullbackFstLift` to `E`, and for each `t : M`
the inclusion `TauCeti.ManifoldTotalSpace.pullbackFstSlice` of `E` as the slice over `B × {t}`,
which is a section of the canonical map. Both are `C^n`. For `M = ℝ` these are the maps between a
bundle and its pullback to the cylinder `B × ℝ`, on which a path of connections becomes one
connection.

## Main definitions

* `TauCeti.ManifoldTotalSpace.pullbackFstLift`: the canonical map to the total space of `E`.
* `TauCeti.ManifoldTotalSpace.pullbackFstSlice`: the inclusion of the slice over `B × {t}`.

## Main results

* `TauCeti.ManifoldTotalSpace.pullbackFstLift_pullbackFstSlice`: the slice is a section of the
  canonical map.
* `TauCeti.ManifoldTotalSpace.proj_pullbackFstSlice`: the slice covers `b ↦ (b, t)`.
* `TauCeti.ManifoldTotalSpace.proj_pullbackFstLift`: the canonical map covers `B × M → B`.
* `TauCeti.ManifoldTotalSpace.contMDiff_pullbackFstLift`,
  `TauCeti.ManifoldTotalSpace.contMDiff_pullbackFstSlice`: both maps are `C^n`.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.ManifoldTotalSpace

variable {n : ℕ∞ω} {𝕜 B F M : Type*} {E : B → Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners 𝕜 EF HF}
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [TopologicalSpace (TotalSpace F E)]

/-- The canonical map to `E` from its pullback along the projection `B × M → B`. -/
def pullbackFstLift (z : ManifoldTotalSpace F
    ((ContMDiffMap.fst : C^n⟮IB.prod IM, B × M; IB, B⟯) *ᵖ E)) : ManifoldTotalSpace F E :=
  homeomorph F E (Pullback.lift (ContMDiffMap.fst : C^n⟮IB.prod IM, B × M; IB, B⟯)
    ((homeomorph F ((ContMDiffMap.fst : C^n⟮IB.prod IM, B × M; IB, B⟯) *ᵖ E)).symm z))

variable (n IB IM) in
/-- The inclusion of `E` into its pullback along the projection `B × M → B`, as the slice over
`B × {t}`. -/
def pullbackFstSlice (t : M) (x : ManifoldTotalSpace F E) :
    ManifoldTotalSpace F ((ContMDiffMap.fst : C^n⟮IB.prod IM, B × M; IB, B⟯) *ᵖ E) :=
  homeomorph F ((ContMDiffMap.fst : C^n⟮IB.prod IM, B × M; IB, B⟯) *ᵖ E)
    ⟨(proj F E x, t), ((homeomorph F E).symm x).snd⟩

/-- The canonical map is the generic map `Bundle.Pullback.lift` along the projection. -/
theorem pullbackFstLift_def : pullbackFstLift (F := F) (E := E) (n := n) (IB := IB) (IM := IM) =
    fun z ↦ homeomorph F E (Pullback.lift (ContMDiffMap.fst : C^n⟮IB.prod IM, B × M; IB, B⟯)
      ((homeomorph F ((ContMDiffMap.fst : C^n⟮IB.prod IM, B × M; IB, B⟯) *ᵖ E)).symm z)) := (rfl)

/-- The slice at `t` sends the point `p` of the fibre over `b` to `p`, over `(b, t)`. -/
@[simp]
theorem pullbackFstSlice_homeomorph (t : M) (b : B) (p : E b) :
    pullbackFstSlice n IB IM t (homeomorph F E ⟨b, p⟩) =
      homeomorph F ((ContMDiffMap.fst : C^n⟮IB.prod IM, B × M; IB, B⟯) *ᵖ E) ⟨(b, t), p⟩ :=
  congrArg (fun q : TotalSpace F E ↦ homeomorph F
    ((ContMDiffMap.fst : C^n⟮IB.prod IM, B × M; IB, B⟯) *ᵖ E) ⟨(q.proj, t), q.snd⟩)
    (Homeomorph.symm_apply_apply _ _)

/-- Every slice is a section of the canonical map. -/
@[simp]
theorem pullbackFstLift_pullbackFstSlice (t : M) (x : ManifoldTotalSpace F E) :
    pullbackFstLift (pullbackFstSlice n IB IM t x) = x := by
  rw [pullbackFstLift, pullbackFstSlice, Homeomorph.symm_apply_apply]
  exact (homeomorph F E).apply_symm_apply x

/-- The slice at `t` covers the inclusion `b ↦ (b, t)`. -/
@[simp]
theorem proj_pullbackFstSlice (t : M) (x : ManifoldTotalSpace F E) :
    proj F ((ContMDiffMap.fst : C^n⟮IB.prod IM, B × M; IB, B⟯) *ᵖ E)
      (pullbackFstSlice n IB IM t x) = (proj F E x, t) :=
  congrArg TotalSpace.proj (Homeomorph.symm_apply_apply _ _)

/-- The canonical map sends the point `p` of the fibre over `(b, t)` to `p`, over `b`. -/
@[simp]
theorem pullbackFstLift_homeomorph (b : B) (t : M) (p : E b) :
    pullbackFstLift (homeomorph F ((ContMDiffMap.fst : C^n⟮IB.prod IM, B × M; IB, B⟯) *ᵖ E)
      ⟨(b, t), p⟩) = homeomorph F E ⟨b, p⟩ :=
  congrArg (fun q ↦ homeomorph F E (Pullback.lift (ContMDiffMap.fst : C^n⟮IB.prod IM, B × M; IB, B⟯)
    q)) (Homeomorph.symm_apply_apply _ _)

/-- The canonical map covers the projection `B × M → B`. -/
@[simp]
theorem proj_pullbackFstLift
    (z : ManifoldTotalSpace F ((ContMDiffMap.fst : C^n⟮IB.prod IM, B × M; IB, B⟯) *ᵖ E)) :
    proj F E (pullbackFstLift z) =
      (proj F ((ContMDiffMap.fst : C^n⟮IB.prod IM, B × M; IB, B⟯) *ᵖ E) z).1 := by
  obtain ⟨⟨⟨b, t⟩, p⟩, rfl⟩ := (homeomorph F _).surjective z
  exact (congrArg (proj F E) (pullbackFstLift_homeomorph b t p)).trans <|
    (proj_homeomorph F b p).trans (congrArg Prod.fst (proj_homeomorph F (b, t) p)).symm

/-- The canonical map commutes with fibrewise scalar actions. -/
theorem pullbackFstLift_smul {α : Type*} [∀ b, SMul α (E b)] (a : α)
    (z : ManifoldTotalSpace F ((ContMDiffMap.fst : C^n⟮IB.prod IM, B × M; IB, B⟯) *ᵖ E)) :
    pullbackFstLift (a • z) = a • pullbackFstLift z :=
  pullbackLift_smul _ a z

variable [TopologicalSpace F] [ChartedSpace HF F] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [∀ b, Nonempty (E b)]

/-- The canonical map to `E` from its pullback to `B × M` is `C^n`. -/
theorem contMDiff_pullbackFstLift :
    ContMDiff ((IB.prod IM).prod IF) (IB.prod IF) n
      (pullbackFstLift (F := F) (E := E) (M := M) (n := n) (IB := IB) (IM := IM)) :=
  contMDiff_pullbackLift n IF _ ContMDiffMap.fst.contMDiff

/-- The inclusion of `E` into its pullback to `B × M` as the slice over `B × {t}` is `C^n`. -/
theorem contMDiff_pullbackFstSlice (t : M) :
    ContMDiff (IB.prod IF) ((IB.prod IM).prod IF) n
      (pullbackFstSlice (F := F) (E := E) n IB IM t) := by
  refine (contMDiff_pullback_iff (IF := IF) ContMDiffMap.fst ContMDiffMap.fst.contMDiff).2 ⟨?_, ?_⟩
  · exact (contMDiff_proj n F E IB IF).prodMk contMDiff_const
  · refine contMDiff_id.congr fun x ↦
      Eq.trans ?_ (pullbackFstLift_pullbackFstSlice (n := n) (IB := IB) (IM := IM) t x)
    rw [pullbackFstLift, pullbackFstSlice, Homeomorph.symm_apply_apply]

end TauCeti.ManifoldTotalSpace
