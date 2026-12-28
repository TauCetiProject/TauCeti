/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.StandardCap.CylindricalEnd
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Analysis.SpecialFunctions.SmoothAbs
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Real
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Collapse of a round half-cylinder into a standard cap

At axial height `s` the collapse sends the unit sphere to radius `max (s - A) 0`
in the cap. It sends all heights at most `A` to the tip. In positive dimension, for `A > 0` it
is onto the whole cap, and for `A ≥ 0` it identifies the retained region diffeomorphically
with the punctured cap. Where the image profile is cylindrical, the differential preserves
squared tangent lengths.

The collapse is nonexpanding for the intrinsic extended distances, including at the
tip. It therefore does not increase the total variation of paths or the
Hausdorff measure of images at any nonnegative exponent. These bounds provide
the model length and area estimates for standard-cap comparison maps in surgery.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Clay Mathematics
  Monographs 3 (2007), Chapters 13–15.
* [LeanEval Poincaré submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle Metric Set TauCeti.Manifold
open Filter
open TauCeti.Manifold.Cone (radiusDomain coe_radiusDomain_pos mem_radiusDomain
  parametrization parametrization_def contMDiff_parametrization radialChange coe_radialChange
  contMDiffAt_radialChange mfderiv_radialChange_apply)
open scoped ContDiff ENNReal Manifold MeasureTheory Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V]
variable {n : ℕ}

local notation "PModel" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 n)
local notation "C" => radiusDomain × sphere (0 : V) 1

private theorem continuous_axial :
    Continuous (fun q : radiusDomain × sphere (0 : V) 1 ↦ (q.1 : ℝ)) :=
  continuous_subtypeVal.comp continuous_fst

namespace StandardCap

section Elementary

variable [NormedSpace ℝ V]

/-- Send a cylinder point of axial height `s` and direction `u` to
`max (s - A) 0 • u` in the cap. -/
def collapse (A : ℝ) (p : radiusDomain × sphere (0 : V) 1) : V :=
  max ((p.1 : ℝ) - A) 0 • (p.2 : V)

/-- The collapse scales the angular direction by the positive part of the shifted height. -/
theorem collapse_apply (A : ℝ) (p : radiusDomain × sphere (0 : V) 1) :
    collapse A p = max ((p.1 : ℝ) - A) 0 • (p.2 : V) :=
  (rfl)

/-- Above the cutoff, the collapse subtracts the cutoff from the axial radius. -/
theorem collapse_of_lt {A : ℝ} {p : radiusDomain × sphere (0 : V) 1}
    (hp : A < (p.1 : ℝ)) :
    collapse A p = ((p.1 : ℝ) - A) • (p.2 : V) :=
  congrArg (fun r : ℝ ↦ r • (p.2 : V)) (max_eq_left (sub_nonneg.mpr hp.le))

/-- The image radius is the positive part of the shifted axial coordinate. -/
@[simp]
theorem norm_collapse (A : ℝ) (p : radiusDomain × sphere (0 : V) 1) :
    ‖collapse A p‖ = max ((p.1 : ℝ) - A) 0 := by
  rw [collapse_apply, norm_smul, Real.norm_of_nonneg (le_max_right _ _),
    norm_eq_of_mem_sphere p.2, mul_one]

/-- The collapse is continuous at the cutoff as well as on the two open regions. -/
theorem continuous_collapse (A : ℝ) :
    Continuous (collapse (V := V) A) :=
  ((continuous_axial.sub continuous_const).max continuous_const).smul
    (continuous_subtypeVal.comp continuous_snd)

/-- The collapse has positive image radius exactly above the cutoff. -/
theorem collapse_ne_zero_iff {A : ℝ} {p : radiusDomain × sphere (0 : V) 1} :
    collapse A p ≠ 0 ↔ A < (p.1 : ℝ) := by
  rw [← norm_pos_iff, norm_collapse, lt_max_iff, lt_self_iff_false, or_false, sub_pos]

/-- The collapse sends precisely the points at or below the axial cutoff to the tip. -/
@[simp] theorem collapse_eq_zero_iff {A : ℝ} {p : radiusDomain × sphere (0 : V) 1} :
    collapse A p = 0 ↔ (p.1 : ℝ) ≤ A := by
  simpa only [not_ne_iff, not_lt] using not_congr (collapse_ne_zero_iff (A := A) (p := p))

/-- Heights at or below the cutoff are mapped to the tip. -/
theorem collapse_eq_zero_of_le {A : ℝ} {p : radiusDomain × sphere (0 : V) 1}
    (hp : (p.1 : ℝ) ≤ A) : collapse A p = 0 :=
  collapse_eq_zero_iff.mpr hp

/-- For a positive cutoff the collapse is onto any nontrivial real normed space. -/
theorem collapse_surjective [Nontrivial V] {A : ℝ} (hA : 0 < A) :
    Function.Surjective (collapse (V := V) A) := by
  intro x
  by_cases hx : x = 0
  · subst x
    obtain ⟨u⟩ : Nonempty (sphere (0 : V) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    exact ⟨(⟨A, mem_radiusDomain.mpr hA⟩, u), collapse_eq_zero_of_le le_rfl⟩
  · obtain ⟨p, hp, _⟩ := TauCeti.Manifold.Cone.exists_parametrization_coe_sphere_eq hx
    let q := radialChange (· + A) (fun _ hs ↦ add_pos_of_pos_of_nonneg hs hA.le) p.1
    have hq : A < (q : ℝ) := by
      dsimp only [q]
      rw [coe_radialChange]
      exact lt_add_of_pos_left _ (coe_radiusDomain_pos p.1)
    refine ⟨(q, p.2), ?_⟩
    rw [collapse_of_lt hq]
    simpa only [q, coe_radialChange, add_sub_cancel_right, parametrization_def] using hp

end Elementary

variable [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = n + 1)]

private theorem contMDiffAt_smul_shift (A : ℝ) (p : C) (k : ℕ∞ω) :
    ContMDiffAt PModel 𝓘(ℝ, V) k (fun q : C ↦ ((q.1 : ℝ) - A) • (q.2 : V)) p :=
  (((contMDiff_subtypeVal.comp contMDiff_fst).sub contMDiff_const).smul
    ((contMDiff_coe_sphere (E := V) (n := n)).comp contMDiff_snd)).contMDiffAt

/-- Away from the cutoff, the collapse is smooth. -/
theorem contMDiffAt_collapse {A : ℝ} {p : C} (hp : (p.1 : ℝ) ≠ A) (k : ℕ∞ω) :
    ContMDiffAt PModel 𝓘(ℝ, V) k (collapse A) p := by
  rcases lt_or_gt_of_ne hp with hp | hp
  · have hconst : ContMDiffAt PModel 𝓘(ℝ, V) k (fun _ : C ↦ (0 : V)) p :=
      contMDiffAt_const
    refine hconst.congr_of_eventuallyEq ?_
    filter_upwards [continuous_axial.continuousAt.eventually_lt continuousAt_const hp] with q hq
    exact collapse_eq_zero_of_le hq.le
  · refine (contMDiffAt_smul_shift A p k).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt continuous_axial.continuousAt hp] with q hq
    exact collapse_of_lt hq

/-- The inverse of the collapse on the uncollapsed region reads the polar coordinates of a
nonzero point and adds the cutoff to the radius. -/
private def collapseInverse {A : ℝ} (hA : 0 ≤ A) : puncturedSpace V → C :=
  Prod.map (radialChange (· + A) (fun _ hs ↦ add_pos_of_pos_of_nonneg hs hA)) id ∘
    (radialPolarDiffeomorph (n := n)).symm

/-- The inverse axial coordinate is the norm plus the cutoff. -/
@[simp]
private theorem coe_collapseInverse_fst {A : ℝ} (hA : 0 ≤ A) (x : puncturedSpace V) :
    ((collapseInverse (n := n) hA x).1 : ℝ) = ‖(x : V)‖ + A := by
  simp [collapseInverse]

/-- The inverse angular coordinate is the normalized cap direction. -/
@[simp]
private theorem coe_collapseInverse_snd {A : ℝ} (hA : 0 ≤ A) (x : puncturedSpace V) :
    ((collapseInverse (n := n) hA x).2 : V) = ‖(x : V)‖⁻¹ • (x : V) := by
  simp [collapseInverse]

/-- Every nonzero cap point is recovered by collapsing its translated polar coordinates. -/
@[simp]
private theorem collapse_collapseInverse {A : ℝ} (hA : 0 ≤ A) (x : puncturedSpace V) :
    collapse A (collapseInverse (n := n) hA x) = (x : V) := by
  have hx := norm_pos_iff.mpr (mem_puncturedSpace.mp x.property)
  have hcoord : A < ((collapseInverse (n := n) hA x).1 : ℝ) := by
    rw [coe_collapseInverse_fst]
    linarith
  rw [collapse_of_lt hcoord, coe_collapseInverse_fst, coe_collapseInverse_snd, add_sub_cancel_right,
    smul_smul, mul_inv_cancel₀ hx.ne', one_smul]

/-- Collapsing a point above the cutoff preserves enough coordinates to recover it. -/
private theorem collapseInverse_collapse {A : ℝ} (hA : 0 ≤ A) (p : C) (hp : A < (p.1 : ℝ)) :
    collapseInverse (n := n) hA
      ⟨collapse A p, mem_puncturedSpace.mpr (collapse_ne_zero_iff.mpr hp)⟩ = p := by
  apply Prod.ext <;> apply Subtype.ext
  · rw [coe_collapseInverse_fst, norm_collapse, max_eq_left (sub_nonneg.mpr hp.le),
      sub_add_cancel]
  · rw [coe_collapseInverse_snd]
    -- Remove the punctured-space coercion before rewriting the ambient vector.
    change ‖collapse A p‖⁻¹ • collapse A p = (p.2 : V)
    rw [norm_collapse, max_eq_left (sub_nonneg.mpr hp.le), collapse_of_lt hp, smul_smul,
      inv_mul_cancel₀ (sub_pos.mpr hp).ne', one_smul]

private theorem contMDiff_collapseInverse {A : ℝ} (hA : 0 ≤ A) :
    ContMDiff 𝓘(ℝ, V) PModel ∞ (collapseInverse (V := V) (n := n) hA) := by
  let F : radiusDomain → radiusDomain :=
    radialChange (· + A) (fun _ hs ↦ add_pos_of_pos_of_nonneg hs hA)
  have hF : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ F :=
    fun s ↦ contMDiffAt_radialChange _ s (contDiffAt_id.add contDiffAt_const)
  exact (hF.prodMap contMDiff_id).comp (radialPolarDiffeomorph (n := n)).symm.contMDiff

/-- For a nonnegative cutoff, the retained region is diffeomorphic to the punctured cap
via the collapse. -/
def collapseDiffeomorph {A : ℝ} (hA : 0 ≤ A) :
    radialCylinderEnd V A ≃ₘ⟮PModel, 𝓘(ℝ, V)⟯ puncturedSpace V where
  toFun p := ⟨collapse A p.val, mem_puncturedSpace.mpr
    (collapse_ne_zero_iff.mpr ((mem_radialCylinderEnd V p.val).mp p.property))⟩
  invFun x := ⟨collapseInverse (n := n) hA x, (mem_radialCylinderEnd V _).mpr (by
    rw [coe_collapseInverse_fst]
    linarith [norm_pos_iff.mpr (mem_puncturedSpace.mp x.property)])⟩
  left_inv p := Subtype.ext
    (collapseInverse_collapse hA p.val ((mem_radialCylinderEnd V p.val).mp p.property))
  right_inv x := Subtype.ext (collapse_collapseInverse hA x)
  contMDiff_toFun := by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff (puncturedSpace V) _).mp
    intro p
    have hp := (mem_radialCylinderEnd V p.val).mp p.property
    exact (contMDiffAt_collapse (n := n) hp.ne' ∞).comp p (contMDiff_subtypeVal p)
  contMDiff_invFun :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff (radialCylinderEnd V A) _).mp
      (contMDiff_collapseInverse hA)

/-- On the retained region the diffeomorphism is the collapse map in cap coordinates. -/
@[simp]
theorem coe_collapseDiffeomorph_apply {A : ℝ} (hA : 0 ≤ A) (p : radialCylinderEnd V A) :
    (collapseDiffeomorph (n := n) hA p : V) = collapse A p.val := by
  rfl

/-- The axial coordinate of the bundled inverse is the norm plus the cutoff. -/
@[simp]
theorem coe_collapseDiffeomorph_symm_apply_fst {A : ℝ} (hA : 0 ≤ A)
    (x : puncturedSpace V) :
    (((collapseDiffeomorph (n := n) hA).symm x).val.1 : ℝ) = ‖(x : V)‖ + A :=
  coe_collapseInverse_fst hA x

/-- The angular coordinate of the bundled inverse is the normalized cap direction. -/
@[simp]
theorem coe_collapseDiffeomorph_symm_apply_snd {A : ℝ} (hA : 0 ≤ A)
    (x : puncturedSpace V) :
    (((collapseDiffeomorph (n := n) hA).symm x).val.2 : V) = ‖(x : V)‖⁻¹ • (x : V) :=
  coe_collapseInverse_snd hA x

end StandardCap

namespace IsStandardCapProfile

open StandardCap (collapse collapse_apply collapse_of_lt)

variable [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = n + 1)]

section PositiveRadius

variable {f : ℝ → ℝ} (hf : IsStandardCapProfile f)

private def radialCapMap (g : ℝ → ℝ) (p : C) : V :=
  g p.1 • (p.2 : V)

private theorem contMDiff_radialCapMap {g : ℝ → ℝ} (hs : ContDiff ℝ 1 g) :
    ContMDiff PModel 𝓘(ℝ, V) 1 (radialCapMap (V := V) g) :=
  ((hs.contMDiff.comp contMDiff_subtypeVal).comp contMDiff_fst).smul
    ((contMDiff_coe_sphere (E := V) (n := n)).comp contMDiff_snd)

private theorem inner_mfderiv_radialCapMap {g : ℝ → ℝ}
    (hg : ∀ s > 0, 0 < g s) (p : C) (hs : ContDiffAt ℝ 1 g p.1)
    (v : TangentSpace PModel p) :
    (hf.metric V).inner (radialCapMap g p)
      (mfderiv PModel 𝓘(ℝ, V) (radialCapMap g) p v)
      (mfderiv PModel 𝓘(ℝ, V) (radialCapMap g) p v) =
      (deriv g p.1 * (show ℝ from (tangentSpaceProdEquiv p v).1)) ^ 2 +
        f (g p.1) ^ 2 * inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p v).2 := by
  let F : C → C := Prod.map (radialChange g hg) id
  have hF : ContMDiffAt PModel PModel 1 F p :=
    (contMDiffAt_radialChange hg p.1 hs).prodMap' contMDiffAt_id
  let P : C → V := parametrization ((↑) : sphere (0 : V) 1 → V)
  have hp : ContMDiff PModel 𝓘(ℝ, V) 1 P := contMDiff_parametrization contMDiff_coe_sphere
  have hv : tangentSpaceProdEquiv (F p) (mfderiv PModel PModel F p v) =
      (deriv g p.1 • (tangentSpaceProdEquiv p v).1, (tangentSpaceProdEquiv p v).2) := by
    rcases p with ⟨s, u⟩
    have h := mfderiv_prodMap_apply
      ((contMDiffAt_radialChange hg s hs).mdifferentiableAt one_ne_zero)
      (mdifferentiableAt_id (I := 𝓡 n) (x := u)) (tangentSpaceProdEquiv (s, u) v)
    rw [ContinuousLinearEquiv.symm_apply_apply, mfderiv_radialChange_apply hg s,
      mfderiv_id, ContinuousLinearMap.id_apply] at h
    rw [tangentSpaceProdEquiv_symm_apply] at h
    rw [tangentSpaceProdEquiv_apply]
    exact h
  have hPF : radialCapMap (V := V) g = P ∘ F := by
    funext q
    simp only [radialCapMap, P, F, parametrization_def, Function.comp_apply, Prod.map_apply',
      id_eq, coe_radialChange]
  rw [hPF, Function.comp_apply]
  rw [mfderiv_comp_apply p ((hp (F p)).mdifferentiableAt one_ne_zero)
    (hF.mdifferentiableAt one_ne_zero) v,
    hf.metric_inner_mfderiv_coneParametrization, hf.puncturedMetric_inner, hv,
    restrictOpenTangentSpace_real_inner_self]
  simp only [ContMDiffRiemannianMetric.ofLE_inner, sphereRoundMetric_inner,
    inner_tangentSpace_sphere, F, Prod.map_apply', coe_radialChange, id_eq]
  -- `rw [smul_eq_mul]` does not unfold the axial tangent-space instance. Apply the
  -- scalar identity after identifying the axial vector with its real model coordinate.
  have haxial (a b : ℝ) : (a • b) ^ 2 = (a * b) ^ 2 := by simp only [smul_eq_mul]
  exact congrArg (· + _) (haxial (deriv g p.1) ((tangentSpaceProdEquiv p v).1 : ℝ))

private theorem inner_mfderiv_radialCapMap_le {g : ℝ → ℝ}
    (hg : ∀ s > 0, 0 < g s) (hs : ContDiff ℝ 1 g) (p : C)
    (hbound : |deriv g p.1| ≤ 1) (v : TangentSpace PModel p) :
    (hf.metric V).inner (radialCapMap g p)
      (mfderiv PModel 𝓘(ℝ, V) (radialCapMap g) p v)
      (mfderiv PModel 𝓘(ℝ, V) (radialCapMap g) p v) ≤
        (standardCapCylinderMetric (V := V)).inner p v v := by
  rw [inner_mfderiv_radialCapMap hf hg p hs.contDiffAt, standardCapCylinderMetric_inner_self]
  apply add_le_add
  · have ha : deriv g p.1 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr hbound
    let a : ℝ := (tangentSpaceProdEquiv p v).1
    calc
      (deriv g p.1 * a) ^ 2 = deriv g p.1 ^ 2 * a ^ 2 := mul_pow _ _ _
      _ ≤ a ^ 2 := (mul_le_mul_of_nonneg_right ha (sq_nonneg a)).trans_eq (one_mul _)
  · apply mul_le_mul_of_nonneg_right _ real_inner_self_nonneg
    have hr := hg p.1 (coe_radiusDomain_pos p.1)
    rw [← Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    exact pow_le_pow_left₀ (hf.apply_pos hr).le (hf.apply_le_sqrt_two hr.le) 2

/-- Where the shifted radius has cylindrical profile value, the collapse preserves
the squared length of every tangent vector. -/
theorem metric_inner_mfderiv_collapse_self {A : ℝ} {p : C}
    (hprofile : f ((p.1 : ℝ) - A) = Real.sqrt 2)
    (v : TangentSpace PModel p) :
    (hf.metric V).inner (collapse A p) (mfderiv PModel 𝓘(ℝ, V) (collapse A) p v)
        (mfderiv PModel 𝓘(ℝ, V) (collapse A) p v) =
      (standardCapCylinderMetric (V := V)).inner p v v := by
  have hp : A < (p.1 : ℝ) := by
    by_contra! h
    have hneg := hf.apply_nonneg (neg_nonneg.mpr (sub_nonpos.mpr h))
    rw [hf.odd, hprofile] at hneg
    exact (not_le_of_gt (Real.sqrt_pos.2 two_pos)) (neg_nonneg.mp hneg)
  let B : ℝ := ((p.1 : ℝ) - A) / 2
  let g : ℝ → ℝ := fun s ↦ max (s - A) B
  have hB : 0 < B := by dsimp [B]; linarith
  have hg (s : ℝ) (_ : 0 < s) : 0 < g s := hB.trans_le (le_max_right _ _)
  have heq : g =ᶠ[𝓝 (p.1 : ℝ)] fun s ↦ s - A := by
    have hpB : B < (p.1 : ℝ) - A := by dsimp [B]; linarith
    filter_upwards [continuousAt_const.eventually_lt
      (continuous_id.sub continuous_const).continuousAt hpB] with s hs
    exact max_eq_left hs.le
  have heq' : collapse A =ᶠ[𝓝 p] radialCapMap g := by
    filter_upwards [continuous_axial.continuousAt.tendsto.eventually heq,
      continuousAt_const.eventually_lt continuous_axial.continuousAt hp] with q hq hq'
    rw [collapse_of_lt hq', radialCapMap, hq]
  have hs : ContDiffAt ℝ 1 g p.1 :=
    (contDiffAt_id.sub contDiffAt_const).congr_of_eventuallyEq heq
  have hderiv : deriv g p.1 = 1 :=
    heq.deriv_eq.trans (((hasDerivAt_id' _).sub_const A).deriv)
  have hd : (hf.metric V).inner (collapse A p) (mfderiv PModel 𝓘(ℝ, V) (collapse A) p v)
      (mfderiv PModel 𝓘(ℝ, V) (collapse A) p v) =
      (hf.metric V).inner (radialCapMap g p) (mfderiv PModel 𝓘(ℝ, V) (radialCapMap g) p v)
        (mfderiv PModel 𝓘(ℝ, V) (radialCapMap g) p v) := by
    have hpoint : collapse A p = radialCapMap g p := heq'.eq_of_nhds
    rw [heq'.mfderiv_eq, hpoint]
    -- The tangent-space cast over the rewritten base point is definitionally the identity.
    rfl
  rw [hd, inner_mfderiv_radialCapMap hf hg p hs, hderiv, one_mul,
    heq.eq_of_nhds, hprofile, Real.sq_sqrt two_pos.le, standardCapCylinderMetric_inner_self]

end PositiveRadius

section Approximation

variable {f : ℝ → ℝ} (hf : IsStandardCapProfile f)

local notation "sourceMetric" => standardCapCylinderMetric (V := V) (n := n)
local notation "targetMetric" => hf.metric V

private def withMetricRadialMap (g : ℝ → ℝ) (p : WithMetric sourceMetric) :
    WithMetric targetMetric :=
  WithMetric.toWithMetric targetMetric (radialCapMap g p.ofWithMetric)

private theorem contMDiff_withMetricRadialMap {g : ℝ → ℝ} (hs : ContDiff ℝ 1 g) :
    ContMDiff PModel 𝓘(ℝ, V) 1 (withMetricRadialMap (V := V) (n := n) hf g) :=
  WithMetric.contMDiff_toWithMetric.comp
    ((contMDiff_radialCapMap (V := V) (n := n) hs).comp WithMetric.contMDiff_ofWithMetric)

private theorem norm_mfderiv_withMetricRadialMap_le {g : ℝ → ℝ}
    (hg : ∀ s > 0, 0 < g s) (hs : ContDiff ℝ 1 g) (p : WithMetric sourceMetric)
    (hbound : |deriv g p.ofWithMetric.1| ≤ 1) (v : TangentSpace PModel p) :
    letI := Module.finite_of_finrank_eq_succ (Fact.out : Module.finrank ℝ V = n + 1)
    ‖mfderiv PModel 𝓘(ℝ, V) (withMetricRadialMap hf g) p v‖ ≤ ‖v‖ := by
  let : FiniteDimensional ℝ V :=
    Module.finite_of_finrank_eq_succ (Fact.out : Module.finrank ℝ V = n + 1)
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
  simp only [← real_inner_self_eq_norm_sq, WithMetric.inner_def,
    WithMetric.mfderiv_ofWithMetric_apply]
  have hd : withMetricRadialMap (V := V) (n := n) hf g =
      WithMetric.toWithMetric targetMetric ∘
        (radialCapMap (V := V) g ∘ WithMetric.ofWithMetric (g := sourceMetric)) := rfl
  rw [hd, WithMetric.mfderiv_toWithMetric_comp_ofWithMetric_apply targetMetric p]
  simp only [Function.comp_apply]
  exact inner_mfderiv_radialCapMap_le hf hg hs p.ofWithMetric hbound v

/-- The map between the round cylinder and cap equipped with their native metrics. -/
def collapseWithMetric (A : ℝ) (p : WithMetric sourceMetric) : WithMetric targetMetric :=
  WithMetric.toWithMetric targetMetric (collapse A p.ofWithMetric)

/-- The metric collapse has the same underlying point as the collapse in cap coordinates. -/
@[simp]
theorem ofWithMetric_collapseWithMetric (A : ℝ) (p : WithMetric sourceMetric) :
    (collapseWithMetric hf A p).ofWithMetric = collapse A p.ofWithMetric :=
  WithMetric.ofWithMetric_toWithMetric _ _

/-- The model collapse does not increase the Riemannian extended distance, including across
the tip. -/
theorem lipschitzWith_collapseWithMetric (A : ℝ) :
    letI := Module.finite_of_finrank_eq_succ (Fact.out : Module.finrank ℝ V = n + 1)
    letI : EMetricSpace (WithMetric sourceMetric) := .ofRiemannianMetric PModel _
    letI : EMetricSpace (WithMetric targetMetric) := .ofRiemannianMetric 𝓘(ℝ, V) _
    LipschitzWith 1 (collapseWithMetric (V := V) (n := n) hf A) := by
  let : FiniteDimensional ℝ V :=
    Module.finite_of_finrank_eq_succ (Fact.out : Module.finrank ℝ V = n + 1)
  let : EMetricSpace (WithMetric sourceMetric) := .ofRiemannianMetric PModel _
  let : EMetricSpace (WithMetric targetMetric) := .ofRiemannianMetric 𝓘(ℝ, V) _
  let F : ℝ → WithMetric sourceMetric → WithMetric targetMetric :=
    fun ε ↦ withMetricRadialMap hf (fun s ↦ smoothPosPart ε (s - A))
  have hcont : Continuous F := by
    refine continuous_pi (fun p ↦ WithMetric.continuous_toWithMetric.comp ?_)
    exact (continuous_smoothPosPart_left (p.ofWithMetric.1 - A)).smul continuous_const
  have hzero : F 0 = collapseWithMetric hf A := by
    funext p
    simp only [F, withMetricRadialMap, radialCapMap, smoothPosPart_zero_left, collapseWithMetric,
      collapse_apply]
  have hε : Ioi (0 : ℝ) ⊆ F ⁻¹' {G | LipschitzWith 1 G} := by
    intro ε hε
    have hεpos : 0 < ε := hε
    have hs : ContDiff ℝ 1 (fun s ↦ smoothPosPart ε (s - A)) :=
      (contDiff_smoothPosPart hεpos.ne').comp
        (contDiff_id.sub contDiff_const)
    refine IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le
      (contMDiff_withMetricRadialMap hf hs) one_ne_zero fun p v ↦ ?_
    have hderiv : |deriv (fun s ↦ smoothPosPart ε (s - A)) p.ofWithMetric.1| ≤ 1 := by
      rw [deriv_comp_sub_const]
      exact abs_deriv_smoothPosPart_le_one ε _
    simpa only [NNReal.coe_one, one_mul] using
      norm_mfderiv_withMetricRadialMap_le hf (fun s _ ↦ smoothPosPart_pos hεpos.ne' (s - A))
        hs p hderiv v
  rw [← hzero]
  have hclosed : IsClosed (F ⁻¹' {G | LipschitzWith 1 G}) :=
    (isClosed_setOfPred_lipschitzWith 1).preimage hcont
  apply hclosed.closure_subset_iff.mpr hε
  simp [closure_Ioi]

/-- The collapse does not increase the metric length of a path, measured by total variation. -/
theorem eVariationOn_collapseWithMetric_le (A : ℝ) {α : Type*}
    [LinearOrder α] (γ : α → WithMetric sourceMetric) (s : Set α) :
    letI := Module.finite_of_finrank_eq_succ (Fact.out : Module.finrank ℝ V = n + 1)
    letI : EMetricSpace (WithMetric sourceMetric) := .ofRiemannianMetric PModel _
    letI : EMetricSpace (WithMetric targetMetric) := .ofRiemannianMetric 𝓘(ℝ, V) _
    eVariationOn (collapseWithMetric hf A ∘ γ) s ≤ eVariationOn γ s := by
  let : FiniteDimensional ℝ V :=
    Module.finite_of_finrank_eq_succ (Fact.out : Module.finrank ℝ V = n + 1)
  let : EMetricSpace (WithMetric sourceMetric) := .ofRiemannianMetric PModel _
  let : EMetricSpace (WithMetric targetMetric) := .ofRiemannianMetric 𝓘(ℝ, V) _
  simpa only [ENNReal.coe_one, one_mul] using
    (lipschitzWith_collapseWithMetric (n := n) hf A).lipschitzOnWith.comp_eVariationOn_le
      (mapsTo_univ γ s)

/-- In the intrinsic extended metrics, the collapse does not increase Hausdorff measure of
images for any nonnegative exponent. -/
theorem hausdorffMeasure_collapseWithMetric_image_le (A : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (s : Set (WithMetric sourceMetric)) :
    letI := Module.finite_of_finrank_eq_succ (Fact.out : Module.finrank ℝ V = n + 1)
    letI : EMetricSpace (WithMetric sourceMetric) := .ofRiemannianMetric PModel _
    letI : EMetricSpace (WithMetric targetMetric) := .ofRiemannianMetric 𝓘(ℝ, V) _
    μH[d] (collapseWithMetric hf A '' s) ≤ μH[d] s := by
  let : FiniteDimensional ℝ V :=
    Module.finite_of_finrank_eq_succ (Fact.out : Module.finrank ℝ V = n + 1)
  let : EMetricSpace (WithMetric sourceMetric) := .ofRiemannianMetric PModel _
  let : EMetricSpace (WithMetric targetMetric) := .ofRiemannianMetric 𝓘(ℝ, V) _
  simpa only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] using
    (lipschitzWith_collapseWithMetric (n := n) hf A).hausdorffMeasure_image_le
      hd s

end Approximation

end IsStandardCapProfile

end TauCeti
