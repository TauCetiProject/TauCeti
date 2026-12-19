/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.Radial.Reflection
public import TauCeti.Geometry.Manifold.Gluing.PartialDiffeomorph
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Doubles of open balls

Two open balls of radius `L + ε` glue along the annulus `L - ε < ‖x‖ < L + ε`
by reflecting the radial coordinate about the sphere of radius `L`. The two inclusions are
open embeddings and local diffeomorphisms, and their ranges cover the double. The images of
the two closed cores also cover the double. It is compact when the model space is proper and
the collar width is positive. Within each ball,
`mem_doubleCore_iff` characterizes the core by the closed radius bound, and
`isCompact_doubleCore` gives compactness of each core.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 12.5.
* [LeanEval Poincaré submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Filter Function Metric Set TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.OpenBall

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The open truncation used for gluing at radius `L`, with collar half-width `ε`. -/
def doublePiece (V : Type*) [NormedAddCommGroup V] (L ε : ℝ) : Opens V :=
  ⟨ball 0 (L + ε), isOpen_ball⟩

omit [InnerProductSpace ℝ V] in
/-- Membership in the truncation is the strict radius bound. -/
@[simp]
theorem mem_doublePiece_iff (x : V) (L ε : ℝ) :
    x ∈ doublePiece V L ε ↔ ‖x‖ < L + ε :=
  mem_ball_zero_iff

private def doubleCollar (L ε : ℝ) : Set (doublePiece V L ε) :=
  {x | L - ε < ‖(x : V)‖}

variable {L ε : ℝ}

omit [InnerProductSpace ℝ V] in
private theorem norm_lt_piece_radius (x : doublePiece V L ε) : ‖(x : V)‖ < L + ε :=
  mem_ball_zero_iff.mp x.property

omit [InnerProductSpace ℝ V] in
private theorem norm_pos_of_mem_doubleCollar (hL : 0 ≤ L - ε)
    {x : doublePiece V L ε} (hx : x ∈ doubleCollar L ε) : 0 < ‖(x : V)‖ :=
  hL.trans_lt hx

private theorem radialReflect_mem_doublePiece {x : doublePiece V L ε}
    (hL : 0 ≤ L - ε) (hx : x ∈ doubleCollar L ε) :
    radialReflect L (x : V) ∈ doublePiece V L ε := by
  have hxlow : L - ε < ‖(x : V)‖ := hx
  have hxup := norm_lt_piece_radius x
  exact mem_ball_zero_iff.mpr <| (norm_radialReflect L (norm_pos_of_mem_doubleCollar hL hx)
    (by linarith)).trans_lt (by linarith)

private def doubleTransitionFun (hL : 0 ≤ L - ε) (x : doublePiece V L ε) :
    doublePiece V L ε := by
  classical
  exact if hx : x ∈ doubleCollar L ε then ⟨_, radialReflect_mem_doublePiece hL hx⟩ else x

private theorem coe_doubleTransitionFun (hL : 0 ≤ L - ε) {x : doublePiece V L ε}
    (hx : x ∈ doubleCollar L ε) :
    (doubleTransitionFun hL x : V) = radialReflect L (x : V) := by
  simp [doubleTransitionFun, hx]

private theorem mapsTo_doubleTransitionFun (hL : 0 ≤ L - ε) :
    MapsTo (doubleTransitionFun hL) (doubleCollar (V := V) L ε) (doubleCollar L ε) := by
  intro x hx
  have hxup := norm_lt_piece_radius x
  simp only [doubleCollar, mem_ofPred_eq]
  rw [coe_doubleTransitionFun hL hx, norm_radialReflect L (norm_pos_of_mem_doubleCollar hL hx)
    (by linarith)]
  linarith

private theorem doubleTransitionFun_involutive (hL : 0 ≤ L - ε)
    {x : doublePiece V L ε} (hx : x ∈ doubleCollar L ε) :
    doubleTransitionFun hL (doubleTransitionFun hL x) = x := by
  apply Subtype.ext
  rw [coe_doubleTransitionFun hL (mapsTo_doubleTransitionFun hL hx),
    coe_doubleTransitionFun hL hx]
  have hxup := norm_lt_piece_radius x
  exact radialReflect_radialReflect L (norm_pos_of_mem_doubleCollar hL hx) (by linarith)

private theorem contMDiffOn_doubleTransitionFun (hL : 0 ≤ L - ε) :
    ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (doubleTransitionFun (V := V) hL) (doubleCollar L ε) := by
  apply (TauCeti.ContMDiffOn.subtypeVal_comp_iff _ _ _).mp
  apply ContMDiffOn.congr (f := radialReflect L ∘ Subtype.val)
  · intro x hx
    have h := contDiffAt_radialReflect L
      (norm_ne_zero_iff.mp (norm_pos_of_mem_doubleCollar hL hx).ne')
    exact ((contMDiffAt_iff_contDiffAt.mpr h).comp x
      contMDiff_subtypeVal.contMDiffAt).contMDiffWithinAt
  · exact fun _ hx ↦ coe_doubleTransitionFun hL hx

/-- Reflect the open annular collar `L - ε < ‖x‖ < L + ε` about the sphere of radius `L`. -/
def doubleTransition (hL : 0 ≤ L - ε) :
    PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) (doublePiece V L ε) (doublePiece V L ε) ∞ where
  toFun := doubleTransitionFun hL
  invFun := doubleTransitionFun hL
  source := doubleCollar L ε
  target := doubleCollar L ε
  map_source' := mapsTo_doubleTransitionFun hL
  map_target' := mapsTo_doubleTransitionFun hL
  left_inv' := fun _ ↦ doubleTransitionFun_involutive hL
  right_inv' := fun _ ↦ doubleTransitionFun_involutive hL
  open_source := isOpen_lt continuous_const (continuous_norm.comp continuous_subtypeVal)
  open_target := isOpen_lt continuous_const (continuous_norm.comp continuous_subtypeVal)
  contMDiffOn_toFun := contMDiffOn_doubleTransitionFun hL
  contMDiffOn_invFun := contMDiffOn_doubleTransitionFun hL

/-- The reflected transition is its own inverse. -/
@[simp]
theorem doubleTransition_symm (hL : 0 ≤ L - ε) :
    (doubleTransition (V := V) hL).symm = doubleTransition hL := by
  -- Symmetry swaps identical forward and inverse maps and identical collar sets.
  unfold doubleTransition
  rfl

/-- Applying the transition twice at a collar point returns that point. -/
@[simp]
theorem doubleTransition_apply_doubleTransition (hL : 0 ≤ L - ε)
    {x : doublePiece V L ε} (hx : x ∈ (doubleTransition hL).source) :
    doubleTransition hL (doubleTransition hL x) = x := by
  have h : (doubleTransition hL).symm (doubleTransition hL x) = x :=
    (doubleTransition hL).left_inv hx
  rw [doubleTransition_symm] at h
  exact h

/-- The transition source consists of the truncation points outside the inner collar radius. -/
@[simp]
theorem mem_doubleTransition_source (hL : 0 ≤ L - ε) (x : doublePiece V L ε) :
    x ∈ (doubleTransition hL).source ↔ L - ε < ‖(x : V)‖ :=
  Iff.rfl

/-- The transition target consists of the truncation points outside the inner collar radius. -/
@[simp]
theorem mem_doubleTransition_target (hL : 0 ≤ L - ε) (x : doublePiece V L ε) :
    x ∈ (doubleTransition hL).target ↔ L - ε < ‖(x : V)‖ :=
  Iff.rfl

/-- On its source, the transition represents the radial reflection in the ambient space. -/
theorem coe_doubleTransition_eq_radialReflect (hL : 0 ≤ L - ε)
    {x : doublePiece V L ε} (hx : x ∈ (doubleTransition hL).source) :
    (doubleTransition hL x : V) = radialReflect L (x : V) :=
  coe_doubleTransitionFun hL hx

private theorem t2Space_doubleTransition (hL : 0 < L - ε) :
    T2Space
      (doubleTransition (V := V) hL.le).toOpenPartialHomeomorph.glueData.toGlueData.glued := by
  let F : Set (doublePiece V L ε) := {x | L - ε ≤ ‖(x : V)‖}
  refine OpenPartialHomeomorph.t2Space_glueData_of_continuousOn
    continuous_subtypeVal Subtype.val_injective
    (F := F) (c := radialReflect L ∘ Subtype.val) ?_ ?_ ?_ ?_ ?_
  · exact isClosed_le continuous_const (continuous_norm.comp continuous_subtypeVal)
  · intro x hx
    have h₀ : 0 < ‖(x : V)‖ := hL.trans_le hx
    exact ((contDiffAt_radialReflect L (norm_ne_zero_iff.mp h₀.ne')).continuousAt.comp
      continuous_subtypeVal.continuousAt).continuousWithinAt
  · intro x hx
    exact ((mem_doubleTransition_source hL.le x).mp hx).le
  · exact fun _ hx ↦ (coe_doubleTransition_eq_radialReflect hL.le hx).symm
  · rintro x hx ⟨y, hy⟩
    have hlow : L - ε ≤ ‖(x : V)‖ := hx.1
    have hupp : ¬ L - ε < ‖(x : V)‖ := fun h ↦
      hx.2 ((mem_doubleTransition_source hL.le x).mpr h)
    have hr : ‖(x : V)‖ = L - ε := le_antisymm (not_lt.mp hupp) hlow
    have hxup := norm_lt_piece_radius x
    have hn := norm_radialReflect L (hL.trans_le hlow) (by linarith [norm_nonneg (x : V)])
    have hy' := norm_lt_piece_radius y
    rw [hy, Function.comp_apply, hn, hr] at hy'
    linarith

/-- The double obtained by identifying the two truncations by radial reflection of the collar
`L - ε < ‖x‖ < L + ε` about the sphere of radius `L`. -/
abbrev Double (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L ε : ℝ} (hL : 0 < L - ε) :=
  (doubleTransition (V := V) hL.le).toOpenPartialHomeomorph.glueData.toGlueData.glued

instance (hL : 0 < L - ε) : T2Space (Double V hL) :=
  t2Space_doubleTransition hL

noncomputable instance (hL : 0 < L - ε) : ChartedSpace V (Double V hL) :=
  (doubleTransition (V := V) hL.le).toOpenPartialHomeomorph.glueData.chartedSpace V

instance (hL : 0 < L - ε) : IsManifold 𝓘(ℝ, V) ∞ (Double V hL) :=
  (doubleTransition hL.le).isManifold_glueData

/-- The closed radius-`L` core inside the open truncation of radius `L + ε`. -/
def doubleCore (V : Type*) [NormedAddCommGroup V] (L ε : ℝ) :
    Set (doublePiece V L ε) :=
  Subtype.val ⁻¹' closedBall (0 : V) L

omit [InnerProductSpace ℝ V] in
/-- Membership in a closed core is the radius bound for the ambient vector. -/
@[simp]
theorem mem_doubleCore_iff (x : doublePiece V L ε) :
    x ∈ doubleCore V L ε ↔ ‖(x : V)‖ ≤ L :=
  mem_closedBall_zero_iff

omit [InnerProductSpace ℝ V] in
/-- In a proper model space the closed core is compact in the truncation
when the collar half-width is positive. -/
theorem isCompact_doubleCore [ProperSpace V] (hε : 0 < ε) :
    IsCompact (doubleCore V L ε) := by
  apply Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall (0 : V) L)
  rw [Subtype.range_coe]
  exact closedBall_subset_ball (by linarith)

private theorem reflected_mem_doubleCore (hL : 0 < L - ε) {x : doublePiece V L ε}
    (hx : x ∉ doubleCore V L ε) :
    x ∈ (doubleTransition hL.le).source ∧ doubleTransition hL.le x ∈ doubleCore V L ε := by
  have hxL : L < ‖(x : V)‖ := lt_of_not_ge fun h ↦ hx ((mem_doubleCore_iff x).mpr h)
  have hxup := norm_lt_piece_radius x
  have hxlow : L - ε < ‖(x : V)‖ := by linarith
  have hxc := (mem_doubleTransition_source hL.le x).mpr hxlow
  refine ⟨hxc, (mem_doubleCore_iff _).mpr ?_⟩
  rw [coe_doubleTransition_eq_radialReflect _ hxc, norm_radialReflect L
    (hL.trans hxlow) (by linarith)]
  linarith

/-- The images of the two closed cores cover the double. -/
theorem image_glueInl_doubleCore_union_image_glueInr_doubleCore_eq_univ (hL : 0 < L - ε) :
    let e := (doubleTransition (V := V) hL.le).toOpenPartialHomeomorph
    e.glueInl '' doubleCore V L ε ∪ e.glueInr '' doubleCore V L ε = univ := by
  dsimp only
  let e := (doubleTransition (V := V) hL.le).toOpenPartialHomeomorph
  apply eq_univ_of_forall
  intro z
  have hz : z ∈ range e.glueInl ∪ range e.glueInr := by
    rw [e.range_glueInl_union_range_glueInr]
    exact mem_univ z
  rcases hz with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · by_cases hx : x ∈ doubleCore V L ε
    · exact Or.inl ⟨x, hx, rfl⟩
    · obtain ⟨hxc, hy⟩ := reflected_mem_doubleCore hL hx
      refine Or.inr ⟨_, hy, ?_⟩
      exact (e.glueInl_apply_eq_glueInr (e.map_source hxc)).symm.trans
        (congrArg e.glueInl (doubleTransition_apply_doubleTransition hL.le hxc))
  · by_cases hx : x ∈ doubleCore V L ε
    · exact Or.inr ⟨x, hx, rfl⟩
    · obtain ⟨hxc, hy⟩ := reflected_mem_doubleCore hL hx
      exact Or.inl ⟨_, hy, e.glueInl_apply_eq_glueInr hxc⟩

/-- If the model space is proper and the collar width is positive, the double is compact. -/
theorem compactSpace_double [ProperSpace V] (hL : 0 < L - ε) (hε : 0 < ε) :
    CompactSpace (Double V hL) := by
  refine ⟨?_⟩
  rw [← image_glueInl_doubleCore_union_image_glueInr_doubleCore_eq_univ (V := V) hL]
  let e := (doubleTransition (V := V) hL.le).toOpenPartialHomeomorph
  exact ((isCompact_doubleCore hε).image e.glueInl.continuous).union
    ((isCompact_doubleCore hε).image e.glueInr.continuous)

local notation "I" => 𝓘(ℝ, V)
local notation "X" => doublePiece V L ε

/-- In the ambient model fibres, the transition differentiates as radial reflection. -/
theorem mfderiv_doubleTransition_apply (hL : 0 ≤ L - ε) {x : X}
    (hx : x ∈ (doubleTransition hL).source) (v : V) :
    mfderiv I I (doubleTransition hL) x v =
      ((2 * L - ‖(x : V)‖) / ‖(x : V)‖) • v -
        (2 * L * ⟪(x : V), v⟫_ℝ / ‖(x : V)‖ ^ 3) • (x : V) := by
  let ι : X → V := Subtype.val
  have he : ι ∘ doubleTransition hL =ᶠ[𝓝 x] radialReflect L ∘ ι := by
    filter_upwards [(doubleTransition hL).open_source.mem_nhds hx] with y hy
    exact coe_doubleTransition_eq_radialReflect hL hy
  have h₁ : mfderiv I I (ι ∘ doubleTransition hL) x v =
      mfderiv I I (doubleTransition hL) x v := Manifold.mfderiv_subtype_val_comp_apply v
  have h₂ : mfderiv I I (ι ∘ doubleTransition hL) x =
      mfderiv I I (radialReflect L ∘ ι) x := he.mfderiv_eq
  have h₃ : mfderiv I I (radialReflect L ∘ ι) x v = mfderiv I I (radialReflect L) (x : V) v :=
    Manifold.mfderiv_comp_subtype_val_apply v
  have h₄ : mfderiv I I (radialReflect L) (x : V) v =
      fderiv ℝ (radialReflect L) (x : V) v := DFunLike.congr_fun mfderiv_eq_fderiv v
  have hx₀ := norm_ne_zero_iff.mp (hL.trans_lt ((mem_doubleTransition_source hL x).mp hx)).ne'
  exact h₁.symm.trans <| (DFunLike.congr_fun h₂ v).trans <|
    h₃.trans <| h₄.trans (fderiv_radialReflect_apply L hx₀ v)

end TauCeti.OpenBall
