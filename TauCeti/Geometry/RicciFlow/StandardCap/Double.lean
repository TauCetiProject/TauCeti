/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Gluing.RiemannianMetric
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.RicciFlow.StandardCap.Metric
import TauCeti.Analysis.InnerProductSpace.Radial.Reflection
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Doubles of standard caps

Two open truncations of a standard cap glue along a cylindrical collar by reflecting
the radial coordinate about the sphere of radius `L`. The double recovers the original metric
on its two open charts. It is compact when the model space is proper and the collar width
is positive.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 12.5.
* [LeanEval Poincaré submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle Filter Function Metric Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.StandardCap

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
    doubleTransition hL (doubleTransition hL x) = x :=
  doubleTransitionFun_involutive hL hx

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

/-- On the collar the transition keeps the ray and reflects the radius about `L`. -/
theorem coe_doubleTransition_apply (hL : 0 ≤ L - ε) {x : doublePiece V L ε}
    (hx : x ∈ (doubleTransition hL).source) :
    (doubleTransition hL x : V) = ((2 * L - ‖(x : V)‖) / ‖(x : V)‖) • (x : V) := by
  exact (coe_doubleTransitionFun hL hx).trans (radialReflect_apply L (x : V))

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
    have hx' : L - ε < ‖(x : V)‖ := hx
    exact hx'.le
  · exact fun _ hx ↦ (coe_doubleTransitionFun hL.le hx).symm
  · rintro x hx ⟨y, hy⟩
    have hlow : L - ε ≤ ‖(x : V)‖ := hx.1
    have hupp : ¬ L - ε < ‖(x : V)‖ := hx.2
    have hr : ‖(x : V)‖ = L - ε := le_antisymm (not_lt.mp hupp) hlow
    have hxup := norm_lt_piece_radius x
    have hn := norm_radialReflect L (hL.trans_le hlow) (by linarith [norm_nonneg (x : V)])
    have hy' := norm_lt_piece_radius y
    rw [hy, Function.comp_apply, hn, hr] at hy'
    linarith

/-- The double obtained by identifying the two truncations by the cylindrical reflection. -/
abbrev Double (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L ε : ℝ} (hL : 0 < L - ε) :=
  (doubleTransition (V := V) hL.le).toOpenPartialHomeomorph.glueData.toGlueData.glued

instance (hL : 0 < L - ε) : T2Space (Double V hL) :=
  t2Space_doubleTransition hL

noncomputable instance (hL : 0 < L - ε) : ChartedSpace V (Double V hL) :=
  (doubleTransition (V := V) hL.le).toOpenPartialHomeomorph.glueData.chartedSpace V

instance (hL : 0 < L - ε) : IsManifold 𝓘(ℝ, V) ∞ (Double V hL) :=
  (doubleTransition hL.le).isManifold_glueData

/-- The left truncation chart of the double. -/
def doubleInl (hL : 0 < L - ε) : C(doublePiece V L ε, Double V hL) :=
  (doubleTransition hL.le).toOpenPartialHomeomorph.glueInl

/-- The right truncation chart of the double. -/
def doubleInr (hL : 0 < L - ε) : C(doublePiece V L ε, Double V hL) :=
  (doubleTransition hL.le).toOpenPartialHomeomorph.glueInr

/-- The left truncation chart is the left inclusion for the reflected gluing. -/
theorem coe_doubleInl (hL : 0 < L - ε) :
    ⇑(doubleInl (V := V) hL) = (doubleTransition hL.le).toOpenPartialHomeomorph.glueInl := (rfl)

/-- The right truncation chart is the right inclusion for the reflected gluing. -/
theorem coe_doubleInr (hL : 0 < L - ε) :
    ⇑(doubleInr (V := V) hL) = (doubleTransition hL.le).toOpenPartialHomeomorph.glueInr := (rfl)

private def doubleCore (V : Type*) [NormedAddCommGroup V] (L ε : ℝ) :
    Set (doublePiece V L ε) :=
  Subtype.val ⁻¹' closedBall (0 : V) L

omit [InnerProductSpace ℝ V] in
private theorem isCompact_doubleCore [ProperSpace V] (hε : 0 < ε) :
    IsCompact (doubleCore V L ε) := by
  apply Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall (0 : V) L)
  rw [Subtype.range_coe]
  exact closedBall_subset_ball (by linarith)

private theorem reflected_mem_doubleCore (hL : 0 < L - ε) {x : doublePiece V L ε}
    (hx : x ∉ doubleCore V L ε) :
    x ∈ doubleCollar L ε ∧ doubleTransitionFun hL.le x ∈ doubleCore V L ε := by
  have hxL : L < ‖(x : V)‖ := lt_of_not_ge fun h ↦ hx (mem_closedBall_zero_iff.mpr h)
  have hxup := norm_lt_piece_radius x
  have hxc : x ∈ doubleCollar L ε := by
    simp only [doubleCollar, mem_ofPred_eq]
    linarith
  refine ⟨hxc, mem_closedBall_zero_iff.mpr ?_⟩
  rw [coe_doubleTransitionFun _ hxc, norm_radialReflect L
    (norm_pos_of_mem_doubleCollar hL.le hxc) (by linarith)]
  linarith

private theorem doubleCore_images_cover (hL : 0 < L - ε) :
    doubleInl hL '' doubleCore V L ε ∪ doubleInr hL '' doubleCore V L ε = univ := by
  let e := (doubleTransition (V := V) hL.le).toOpenPartialHomeomorph
  apply eq_univ_of_forall
  intro z
  rcases e.exists_glueInl_eq_or_exists_glueInr_eq z with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · by_cases hx : x ∈ doubleCore V L ε
    · exact Or.inl ⟨x, hx, rfl⟩
    · obtain ⟨hxc, hy⟩ := reflected_mem_doubleCore hL hx
      refine Or.inr ⟨_, hy, ?_⟩
      exact (e.glueInl_apply_eq_glueInr (mapsTo_doubleTransitionFun hL.le hxc)).symm.trans
        (congrArg e.glueInl (doubleTransitionFun_involutive hL.le hxc))
  · by_cases hx : x ∈ doubleCore V L ε
    · exact Or.inr ⟨x, hx, rfl⟩
    · obtain ⟨hxc, hy⟩ := reflected_mem_doubleCore hL hx
      exact Or.inl ⟨_, hy, e.glueInl_apply_eq_glueInr hxc⟩

/-- If the model space is proper and the collar width is positive, the double is compact. -/
theorem compactSpace_double [ProperSpace V] (hL : 0 < L - ε) (hε : 0 < ε) :
    CompactSpace (Double V hL) := by
  refine ⟨?_⟩
  rw [← doubleCore_images_cover (V := V) hL]
  exact ((isCompact_doubleCore hε).image (doubleInl hL).continuous).union
    ((isCompact_doubleCore hε).image (doubleInr hL).continuous)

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
    exact coe_doubleTransitionFun hL hy
  have h₁ : mfderiv I I (ι ∘ doubleTransition hL) x v =
      mfderiv I I (doubleTransition hL) x v := Manifold.mfderiv_subtype_val_comp_apply v
  have h₂ : mfderiv I I (ι ∘ doubleTransition hL) x =
      mfderiv I I (radialReflect L ∘ ι) x := he.mfderiv_eq
  have h₃ : mfderiv I I (radialReflect L ∘ ι) x v = mfderiv I I (radialReflect L) (x : V) v :=
    Manifold.mfderiv_comp_subtype_val_apply v
  have h₄ : mfderiv I I (radialReflect L) (x : V) v =
      fderiv ℝ (radialReflect L) (x : V) v := DFunLike.congr_fun mfderiv_eq_fderiv v
  have hx₀ := norm_ne_zero_iff.mp (norm_pos_of_mem_doubleCollar hL hx).ne'
  exact h₁.symm.trans <| (DFunLike.congr_fun h₂ v).trans <|
    h₃.trans <| h₄.trans (fderiv_radialReflect_apply L hx₀ v)

end TauCeti.StandardCap

namespace TauCeti.IsStandardCapProfile

open StandardCap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {L ε : ℝ}

local notation "I" => 𝓘(ℝ, V)
local notation "X" => doublePiece V L ε

private theorem radialReflect_preserves_capMetric {f : ℝ → ℝ} (hf : IsStandardCapProfile f)
    (hconst : ∀ r > L - ε, f r = Real.sqrt 2)
    (hL : 0 < L - ε) {x : X} (hx : x ∈ doubleCollar L ε) (v w : V) :
    let g := (hf.metric V).restrictOpenTangentSpace (doublePiece V L ε)
    g.inner (doubleTransition hL.le x) (mfderiv I I (doubleTransition hL.le) x v)
      (mfderiv I I (doubleTransition hL.le) x w) = g.inner x v w := by
  let y := doubleTransition hL.le x
  have hxlow : L - ε < ‖(x : V)‖ := hx
  have hxhigh := norm_lt_piece_radius x
  have hr : 0 < ‖(x : V)‖ := lt_trans hL hxlow
  have hy : (y : V) = radialReflect L (x : V) := coe_doubleTransitionFun hL.le hx
  have hry : ‖(y : V)‖ = 2 * L - ‖(x : V)‖ := by
    rw [hy, norm_radialReflect L hr (by linarith)]
  have hs : 0 < 2 * L - ‖(x : V)‖ := by linarith
  have hx₀ := norm_ne_zero_iff.mp hr.ne'
  have hy₀ := norm_ne_zero_iff.mp (hry.trans_ne hs.ne')
  have hfy := hconst ‖(y : V)‖ (by rw [hry]; linarith)
  have hfx := hconst ‖(x : V)‖ hxlow
  let A : V →L[ℝ] V := mfderiv I I (doubleTransition hL.le) x
  suffices ha : (hf.metric V).inner (y : V) (A v) (A w) = (hf.metric V).inner (x : V) v w from
    ((hf.metric V).restrictOpenTangentSpace_inner_eq_inner X y (A v) (A w)).trans
      (ha.trans ((hf.metric V).restrictOpenTangentSpace_inner_eq_inner X x v w).symm)
  have hA (u : V) : A u =
      ((2 * L - ‖(x : V)‖) / ‖(x : V)‖) • u -
        (2 * L * ⟪(x : V), u⟫_ℝ / ‖(x : V)‖ ^ 3) • (x : V) :=
    mfderiv_doubleTransition_apply hL.le hx u
  have hinner (z u₁ u₂ : V) (hz : z ≠ 0) :
      (hf.metric V).inner z u₁ u₂ = (f ‖z‖ / ‖z‖) ^ 2 * ⟪u₁, u₂⟫_ℝ +
        (1 - (f ‖z‖ / ‖z‖) ^ 2) / ‖z‖ ^ 2 * (⟪z, u₁⟫_ℝ * ⟪z, u₂⟫_ℝ) :=
    hf.metric_inner_of_ne_zero hz u₁ u₂
  refine (hinner (y : V) (A v) (A w) hy₀).trans (Eq.trans ?_ (hinner (x : V) v w hx₀).symm)
  rw [hA v, hA w, hfy, hfx, hry, hy, radialReflect_apply]
  simp only [inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm v (x : V)]
  field_simp [hr.ne', hs.ne']
  ring

/-- The metric on the double formed by reflecting a cylindrical collar of the cap. -/
def doubleMetric {f : ℝ → ℝ} (hf : IsStandardCapProfile f)
    (hconst : ∀ r > L - ε, f r = Real.sqrt 2) (hL : 0 < L - ε) :
    ContMDiffRiemannianMetric I ∞ V (fun z : Double V hL ↦ TangentSpace I z) :=
  let g := (hf.metric V).restrictOpenTangentSpace (doublePiece V L ε)
  (doubleTransition hL.le).gluedRiemannianMetric g g
    (fun x hx v w ↦ radialReflect_preserves_capMetric hf hconst hL (x := x) hx v w)

/-- The derivative of the left truncation chart pulls the double metric back to the cap metric. -/
theorem doubleMetric_inner_doubleInl {f : ℝ → ℝ} (hf : IsStandardCapProfile f)
    (hconst : ∀ r > L - ε, f r = Real.sqrt 2) (hL : 0 < L - ε)
    (x : doublePiece V L ε) (v w : TangentSpace I x) :
    (hf.doubleMetric hconst hL).inner (doubleInl hL x)
      (mfderiv I I (doubleInl hL) x v) (mfderiv I I (doubleInl hL) x w) =
        (hf.metric V).inner (x : V) (mfderiv I I Subtype.val x v)
          (mfderiv I I Subtype.val x w) := by
  let g := (hf.metric V).restrictOpenTangentSpace (doublePiece V L ε)
  have h := (doubleTransition hL.le).gluedRiemannianMetric_inner_glueInl g g
    (fun y hy a b ↦ radialReflect_preserves_capMetric hf hconst hL (x := y) hy a b) x v w
  exact h.trans ((hf.metric V).restrictOpenTangentSpace_inner_mfderiv_subtype_val _ x v w)

/-- The derivative of the right truncation chart pulls the double metric back to the cap metric. -/
theorem doubleMetric_inner_doubleInr {f : ℝ → ℝ} (hf : IsStandardCapProfile f)
    (hconst : ∀ r > L - ε, f r = Real.sqrt 2) (hL : 0 < L - ε)
    (x : doublePiece V L ε) (v w : TangentSpace I x) :
    (hf.doubleMetric hconst hL).inner (doubleInr hL x)
      (mfderiv I I (doubleInr hL) x v) (mfderiv I I (doubleInr hL) x w) =
        (hf.metric V).inner (x : V) (mfderiv I I Subtype.val x v)
          (mfderiv I I Subtype.val x w) := by
  let g := (hf.metric V).restrictOpenTangentSpace (doublePiece V L ε)
  have h := (doubleTransition hL.le).gluedRiemannianMetric_inner_glueInr g g
    (fun y hy a b ↦ radialReflect_preserves_capMetric hf hconst hL (x := y) hy a b) x v w
  exact h.trans ((hf.metric V).restrictOpenTangentSpace_inner_mfderiv_subtype_val _ x v w)

/-- For positive collar width, the doubled cap is complete for its Riemannian distance. -/
theorem completeSpace_doubleMetric [FiniteDimensional ℝ V]
    {f : ℝ → ℝ} (hf : IsStandardCapProfile f)
    (hconst : ∀ r > L - ε, f r = Real.sqrt 2) (hL : 0 < L - ε) (hε : 0 < ε) :
    letI : CompactSpace (Double V hL) := compactSpace_double hL hε
    letI : EMetricSpace (WithMetric (hf.doubleMetric (V := V) hconst hL)) :=
      .ofRiemannianMetric I (WithMetric (hf.doubleMetric (V := V) hconst hL))
    CompleteSpace (WithMetric (hf.doubleMetric (V := V) hconst hL)) := by
  let : CompactSpace (Double V hL) := compactSpace_double hL hε
  let : EMetricSpace (WithMetric (hf.doubleMetric (V := V) hconst hL)) :=
    .ofRiemannianMetric I (WithMetric (hf.doubleMetric (V := V) hconst hL))
  infer_instance

end TauCeti.IsStandardCapProfile
