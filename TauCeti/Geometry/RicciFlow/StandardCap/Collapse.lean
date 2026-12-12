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
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Collapse of a round half-cylinder onto a standard cap

At axial height `s` the collapse sends the unit sphere to radius `max (s - A) 0`
in the cap. It collapses all heights at most `A` to the tip.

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
  parametrization parametrization_def contMDiff_parametrization)
open scoped ContDiff ENNReal Manifold MeasureTheory Topology

namespace TauCeti.StandardCap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Send a cylinder point of axial height `s` and direction `u` to
`max (s - A) 0 • u` in the cap. -/
def collapse (A : ℝ) (p : radiusDomain × sphere (0 : V) 1) : V :=
  max ((p.1 : ℝ) - A) 0 • (p.2 : V)

/-- The collapse moves positive radii by subtracting the cutoff. -/
theorem collapse_of_lt {A : ℝ} {p : radiusDomain × sphere (0 : V) 1}
    (hp : A < (p.1 : ℝ)) :
    collapse A p = ((p.1 : ℝ) - A) • (p.2 : V) :=
  congrArg (fun r : ℝ ↦ r • (p.2 : V)) (max_eq_left (sub_nonneg.mpr hp.le))

/-- Heights at or below the cutoff are mapped to the tip. -/
theorem collapse_of_le {A : ℝ} {p : radiusDomain × sphere (0 : V) 1}
    (hp : (p.1 : ℝ) ≤ A) : collapse A p = 0 := by
  simp [collapse, max_eq_right (sub_nonpos.mpr hp)]

/-- The image radius is the positive part of the shifted axial coordinate. -/
@[simp]
theorem norm_collapse (A : ℝ) (p : radiusDomain × sphere (0 : V) 1) :
    ‖collapse A p‖ = max ((p.1 : ℝ) - A) 0 := by
  rw [collapse, norm_smul, Real.norm_of_nonneg (le_max_right _ _),
    norm_eq_of_mem_sphere p.2, mul_one]

/-- The collapse is continuous at the cutoff as well as on the two open regions. -/
theorem continuous_collapse (A : ℝ) :
    Continuous (collapse (V := V) A) :=
  ((continuous_subtypeVal.comp continuous_fst).sub continuous_const |>.max continuous_const).smul
    (continuous_subtypeVal.comp continuous_snd)

/-- The collapse has positive image radius exactly above the cutoff. -/
theorem collapse_ne_zero_iff {A : ℝ} {p : radiusDomain × sphere (0 : V) 1} :
    collapse A p ≠ 0 ↔ A < (p.1 : ℝ) := by
  constructor
  · intro h
    exact lt_of_not_ge fun hp ↦ h (collapse_of_le hp)
  · intro h hz
    have hnorm := norm_collapse A p
    rw [hz, norm_zero, max_eq_left (sub_nonneg.mpr h.le)] at hnorm
    linarith

variable {n : ℕ} [Fact (Module.finrank ℝ V = n + 1)]

local notation "PModel" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 n)
local notation "C" => radiusDomain × sphere (0 : V) 1

private theorem contMDiffAt_smul_shift (A : ℝ) (p : C) (k : ℕ∞ω) :
    ContMDiffAt PModel 𝓘(ℝ, V) k (fun q : C ↦ ((q.1 : ℝ) - A) • (q.2 : V)) p :=
  (((contMDiff_subtypeVal.comp contMDiff_fst).sub contMDiff_const).smul
    ((contMDiff_coe_sphere (E := V) (n := n)).comp contMDiff_snd)).contMDiffAt

/-- Away from the cutoff, the collapse is smooth. -/
theorem contMDiffAt_collapse {A : ℝ} {p : C} (hp : (p.1 : ℝ) ≠ A) (k : ℕ∞ω) :
    ContMDiffAt PModel 𝓘(ℝ, V) k (collapse A) p := by
  have hc : Continuous (fun q : C ↦ (q.1 : ℝ)) :=
    continuous_subtypeVal.comp continuous_fst
  rcases lt_or_gt_of_ne hp with hp | hp
  · have hconst : ContMDiffAt PModel 𝓘(ℝ, V) k (fun _ : C ↦ (0 : V)) p :=
      contMDiffAt_const
    refine hconst.congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hp] with q hq
    exact collapse_of_le hq.le
  · refine (contMDiffAt_smul_shift A p k).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt hc.continuousAt hp] with q hq
    exact collapse_of_lt hq

/-- The inverse of the collapse on the uncollapsed region reads the polar coordinates of a
nonzero point and adds the cutoff to the radius. -/
def collapseInverse {A : ℝ} (hA : 0 ≤ A) (x : puncturedSpace V) : C :=
  let p := (radialPolarDiffeomorph (n := n)).symm x
  (⟨(p.1 : ℝ) + A, mem_radiusDomain.mpr (add_pos_of_pos_of_nonneg (coe_radiusDomain_pos p.1)
    hA)⟩, p.2)

/-- The inverse axial coordinate is the norm plus the cutoff. -/
@[simp]
theorem coe_collapseInverse_fst {A : ℝ} (hA : 0 ≤ A) (x : puncturedSpace V) :
    ((collapseInverse (n := n) hA x).1 : ℝ) = ‖(x : V)‖ + A := by
  simp [collapseInverse]

/-- The inverse angular coordinate is the normalized cap direction. -/
@[simp]
theorem coe_collapseInverse_snd {A : ℝ} (hA : 0 ≤ A) (x : puncturedSpace V) :
    ((collapseInverse (n := n) hA x).2 : V) = ‖(x : V)‖⁻¹ • (x : V) := by
  simp [collapseInverse]

/-- Every nonzero cap point is recovered by collapsing its translated polar coordinates. -/
@[simp]
theorem collapse_collapseInverse {A : ℝ} (hA : 0 ≤ A) (x : puncturedSpace V) :
    collapse A (collapseInverse (n := n) hA x) = (x : V) := by
  have hx := norm_pos_iff.mpr (mem_puncturedSpace.mp x.property)
  have hcoord : A < ((collapseInverse (n := n) hA x).1 : ℝ) := by
    rw [coe_collapseInverse_fst]
    linarith
  rw [collapse_of_lt hcoord, coe_collapseInverse_fst, coe_collapseInverse_snd, add_sub_cancel_right,
    smul_smul, mul_inv_cancel₀ hx.ne', one_smul]

/-- Collapsing a point above the cutoff preserves enough coordinates to recover it. -/
theorem collapseInverse_collapse {A : ℝ} (hA : 0 ≤ A) (p : C) (hp : A < (p.1 : ℝ)) :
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
  let F : radiusDomain → radiusDomain := fun s ↦
    ⟨(s : ℝ) + A, mem_radiusDomain.mpr (add_pos_of_pos_of_nonneg (coe_radiusDomain_pos s) hA)⟩
  have hF : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ F :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff radiusDomain F).mp
      (contMDiff_subtypeVal.add contMDiff_const)
  have hinv : collapseInverse (V := V) (n := n) hA =
      Prod.map F id ∘ (radialPolarDiffeomorph (V := V) (n := n)).symm := by
    funext x
    simp only [Function.comp_apply, Prod.map_apply', collapseInverse, F, id_eq]
  rw [hinv]
  exact (hF.prodMap contMDiff_id).comp (radialPolarDiffeomorph (n := n)).symm.contMDiff

/-- Above the cutoff the collapse is a diffeomorphism onto the punctured cap. -/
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

section PositiveRadius

variable {f : ℝ → ℝ} (hf : IsStandardCapProfile f)

private def radialChange (g : ℝ → ℝ) (hg : ∀ s > 0, 0 < g s) (s : radiusDomain) :
    radiusDomain :=
  ⟨g s, mem_radiusDomain.mpr (hg s (coe_radiusDomain_pos s))⟩

private theorem contMDiffAt_radialChange {g : ℝ → ℝ} (hg : ∀ s > 0, 0 < g s)
    (s : radiusDomain) (hs : ContDiffAt ℝ 1 g s) :
    ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 1 (radialChange g hg) s :=
  (TauCeti.ContMDiffAt.subtypeVal_comp_iff radiusDomain _ s).mp
    (hs.contMDiffAt.comp s (contMDiff_subtypeVal s))

private theorem mfderiv_radialChange_apply {g : ℝ → ℝ} (hg : ∀ s > 0, 0 < g s)
    (s : radiusDomain) (hs : ContDiffAt ℝ 1 g s) (v : TangentSpace 𝓘(ℝ) s) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (radialChange g hg) s v = deriv g s • v := by
  have hd := (contMDiffAt_radialChange hg s hs).mdifferentiableAt one_ne_zero
  have hval : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (Subtype.val : radiusDomain → ℝ) :=
    contMDiff_subtypeVal
  have hv := (hval s).mdifferentiableAt one_ne_zero
  have hcomp : mfderiv 𝓘(ℝ) 𝓘(ℝ)
      ((Subtype.val : radiusDomain → ℝ) ∘ radialChange g hg) s v =
      mfderiv 𝓘(ℝ) 𝓘(ℝ) (radialChange g hg) s v := by
    rw [mfderiv_comp s ((hval _).mdifferentiableAt one_ne_zero) hd,
      ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply]
  rw [← hcomp]
  -- Compute the axial differential using the underlying real-valued map.
  change mfderiv 𝓘(ℝ) 𝓘(ℝ) (g ∘ (Subtype.val : radiusDomain → ℝ)) s v = _
  have hdiff : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) g (s : ℝ) :=
    hs.contMDiffAt.mdifferentiableAt one_ne_zero
  rw [mfderiv_comp s hdiff hv, ContinuousLinearMap.comp_apply,
    mfderiv_subtype_val_apply, mfderiv_eq_fderiv]
  let a : ℝ := v
  change (fderiv ℝ g s : ℝ → ℝ) a = deriv g s * a
  exact fderiv_eq_deriv_mul

private def radialCapMap (g : ℝ → ℝ) (p : C) : V :=
  g p.1 • (p.2 : V)

private theorem contMDiff_radialCapMap {g : ℝ → ℝ} (hs : ContDiff ℝ 1 g) :
    ContMDiff PModel 𝓘(ℝ, V) 1 (radialCapMap (V := V) g) :=
  ((hs.contMDiff.comp contMDiff_subtypeVal).comp contMDiff_fst).smul
    ((contMDiff_coe_sphere (E := V) (n := n)).comp contMDiff_snd)

private theorem restrictedRealMetric_inner_self (s : radiusDomain)
    (v : TangentSpace 𝓘(ℝ) s) :
    (((riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top).restrictOpenTangentSpace
      radiusDomain).inner s v v = (show ℝ from v) ^ 2 := by
  rw [ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner,
    ContMDiffRiemannianMetric.ofLE_inner, riemannianMetricVectorSpace_inner, Real.inner_apply,
    pow_two]
  simp only [tangentSpaceOpenEquiv_apply]
  exact congrArg (fun x : ℝ ↦ x * x) (NormedSpace.fromTangentSpace_apply (x := (s : ℝ)) v)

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
    rw [ContinuousLinearEquiv.symm_apply_apply, mfderiv_radialChange_apply hg s hs,
      mfderiv_id, ContinuousLinearMap.id_apply] at h
    rw [tangentSpaceProdEquiv_symm_apply] at h
    rw [tangentSpaceProdEquiv_apply]
    exact h
  have hPF : radialCapMap (V := V) g = P ∘ F := by
    funext q
    simp only [radialCapMap, P, F, parametrization_def, Function.comp_apply, Prod.map_apply',
      id_eq, radialChange]
  rw [hPF, Function.comp_apply]
  rw [mfderiv_comp p ((hp (F p)).mdifferentiableAt one_ne_zero)
    (hF.mdifferentiableAt one_ne_zero), ContinuousLinearMap.comp_apply,
    hf.metric_inner_mfderiv_coneParametrization, hf.puncturedMetric_inner, hv,
    restrictedRealMetric_inner_self, ContMDiffRiemannianMetric.ofLE_inner,
    sphereRoundMetric_inner, inner_tangentSpace_sphere]
  simp only [F, Prod.map_apply', radialChange, id_eq]
  rfl

private theorem inner_mfderiv_radialCapMap_le {g : ℝ → ℝ}
    (hg : ∀ s > 0, 0 < g s) (hs : ContDiff ℝ 1 g) (p : C)
    (hbound : |deriv g p.1| ≤ 1) (v : TangentSpace PModel p) :
    (hf.metric V).inner (radialCapMap g p)
      (mfderiv PModel 𝓘(ℝ, V) (radialCapMap g) p v)
      (mfderiv PModel 𝓘(ℝ, V) (radialCapMap g) p v) ≤
        (standardCapCylinderMetric (V := V)).inner p v v := by
  rw [inner_mfderiv_radialCapMap hf hg p hs.contDiffAt, standardCapCylinderMetric_inner,
    restrictedRealMetric_inner_self]
  apply add_le_add
  · have ha : deriv g p.1 ^ 2 ≤ 1 := by
      rw [← sq_abs (deriv g p.1)]
      exact (pow_le_pow_left₀ (abs_nonneg _) hbound 2).trans_eq (one_pow 2)
    let a : ℝ := (tangentSpaceProdEquiv p v).1
    -- Both metric terms are scalar inequalities in the polar coordinates.
    change (deriv g p.1 * a) ^ 2 ≤ a ^ 2
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg a)]
  · apply mul_le_mul_of_nonneg_right _ real_inner_self_nonneg
    have hr := hg p.1 (coe_radiusDomain_pos p.1)
    change f (g p.1) ^ 2 ≤ 2
    rw [← Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    exact pow_le_pow_left₀ (hf.apply_pos hr).le (hf.apply_le_sqrt_two hr.le) 2

/-- At every retained point where the cap profile is cylindrical, the collapse preserves
the squared length of every tangent vector. -/
theorem inner_mfderiv_collapse_self {A : ℝ} {p : C}
    (hp : A < (p.1 : ℝ)) (hprofile : f ((p.1 : ℝ) - A) = Real.sqrt 2)
    (v : TangentSpace PModel p) :
    (hf.metric V).inner (collapse A p) (mfderiv PModel 𝓘(ℝ, V) (collapse A) p v)
        (mfderiv PModel 𝓘(ℝ, V) (collapse A) p v) =
      (standardCapCylinderMetric (V := V)).inner p v v := by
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
    have hrad : Continuous (fun q : C ↦ (q.1 : ℝ)) :=
      continuous_subtypeVal.comp continuous_fst
    filter_upwards [hrad.continuousAt.tendsto.eventually heq,
      continuousAt_const.eventually_lt hrad.continuousAt hp] with q hq hq'
    rw [collapse_of_lt hq', radialCapMap, hq]
  have hs : ContDiffAt ℝ 1 g p.1 :=
    (contDiffAt_id.sub contDiffAt_const).congr_of_eventuallyEq heq
  have hderiv : deriv g p.1 = 1 :=
    heq.deriv_eq.trans (((hasDerivAt_id' _).sub_const A).deriv)
  have hd : (hf.metric V).inner (collapse A p) (mfderiv PModel 𝓘(ℝ, V) (collapse A) p v)
      (mfderiv PModel 𝓘(ℝ, V) (collapse A) p v) =
      (hf.metric V).inner (radialCapMap g p) (mfderiv PModel 𝓘(ℝ, V) (radialCapMap g) p v)
        (mfderiv PModel 𝓘(ℝ, V) (radialCapMap g) p v) := by
    rw [heq'.mfderiv_eq, heq'.eq_of_nhds]
    rfl
  rw [hd, inner_mfderiv_radialCapMap hf hg p hs, hderiv, one_mul,
    heq.eq_of_nhds, hprofile, Real.sq_sqrt two_pos.le, standardCapCylinderMetric_inner,
    restrictedRealMetric_inner_self]

end PositiveRadius

section Approximation

private def smoothedRadius (A ε s : ℝ) : ℝ :=
  ((s - A) + Real.sqrt ((s - A) ^ 2 + ε ^ 2)) / 2

private theorem abs_sub_lt_sqrt {A ε s : ℝ} (hε : 0 < ε) :
    |s - A| < Real.sqrt ((s - A) ^ 2 + ε ^ 2) := by
  have hpos : 0 ≤ (s - A) ^ 2 + ε ^ 2 := by positivity
  apply (pow_lt_pow_iff_left₀ (abs_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).mp
  rw [sq_abs, Real.sq_sqrt hpos]
  nlinarith

private theorem smoothedRadius_pos (A : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    0 < smoothedRadius A ε s := by
  have hlt := abs_sub_lt_sqrt (A := A) (s := s) hε
  unfold smoothedRadius
  linarith [neg_abs_le (s - A)]

private theorem contDiff_smoothedRadius (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (smoothedRadius A ε) := by
  refine contDiff_iff_contDiffAt.mpr (fun s ↦ ?_)
  have hshift : ContDiffAt ℝ 1 (fun t : ℝ ↦ t - A) s :=
    contDiffAt_id.sub contDiffAt_const
  have hpoly : ContDiffAt ℝ 1 (fun t : ℝ ↦ (t - A) ^ 2 + ε ^ 2) s :=
    (hshift.pow 2).add contDiffAt_const
  exact (hshift.add (hpoly.sqrt (by positivity))).div_const 2

private theorem abs_deriv_smoothedRadius_le_one (A : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    |deriv (smoothedRadius A ε) s| ≤ 1 := by
  have hp : 0 < (s - A) ^ 2 + ε ^ 2 := by positivity
  have hsqrt : 0 < Real.sqrt ((s - A) ^ 2 + ε ^ 2) := Real.sqrt_pos.2 hp
  have hshift := (hasDerivAt_id s).sub_const A
  have hpoly : HasDerivAt (fun t : ℝ ↦ (t - A) ^ 2 + ε ^ 2) (2 * (s - A)) s := by
    convert (hshift.pow 2).add_const (ε ^ 2) using 1
    all_goals norm_num [Pi.pow_apply]
  have hd := ((hshift.add (hpoly.sqrt hp.ne')).div_const 2).deriv
  -- Read the derivative of the displayed expression as the derivative of the smoothing.
  change deriv (smoothedRadius A ε) s = _ at hd
  rw [hd]
  have hlo : -1 ≤ 2 * (s - A) / (2 * Real.sqrt ((s - A) ^ 2 + ε ^ 2)) :=
    (le_div_iff₀ (mul_pos two_pos hsqrt)).mpr (by
      linarith [neg_abs_le (s - A), abs_sub_lt_sqrt (A := A) (s := s) hε])
  have hhi : 2 * (s - A) / (2 * Real.sqrt ((s - A) ^ 2 + ε ^ 2)) ≤ 1 :=
    (div_le_iff₀ (mul_pos two_pos hsqrt)).mpr (by
      linarith [le_abs_self (s - A), abs_sub_lt_sqrt (A := A) (s := s) hε])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem smoothedRadius_zero (A s : ℝ) :
    smoothedRadius A 0 s = max (s - A) 0 := by
  rw [smoothedRadius, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  rcases le_total 0 (s - A) with hs | hs
  · rw [abs_of_nonneg hs, max_eq_left hs]
    ring
  · rw [abs_of_nonpos hs, max_eq_right hs]
    ring

private theorem continuous_smoothedRadius (A s : ℝ) :
    Continuous (fun ε ↦ smoothedRadius A ε s) := by
  unfold smoothedRadius
  fun_prop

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

private theorem norm_mfderiv_withMetricRadialMap_le [FiniteDimensional ℝ V] {g : ℝ → ℝ}
    (hg : ∀ s > 0, 0 < g s) (hs : ContDiff ℝ 1 g) (p : WithMetric sourceMetric)
    (hbound : |deriv g p.ofWithMetric.1| ≤ 1) (v : TangentSpace PModel p) :
    ‖mfderiv PModel 𝓘(ℝ, V) (withMetricRadialMap hf g) p v‖ ≤ ‖v‖ := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
  simp only [← real_inner_self_eq_norm_sq, WithMetric.inner_def,
    WithMetric.mfderiv_ofWithMetric_apply]
  have hraw : MDifferentiableAt PModel 𝓘(ℝ, V)
      (radialCapMap (V := V) g ∘ WithMetric.ofWithMetric (g := sourceMetric)) p :=
    (((contMDiff_radialCapMap (V := V) (n := n) hs).comp WithMetric.contMDiff_ofWithMetric) p)
      |>.mdifferentiableAt one_ne_zero
  have hd : withMetricRadialMap (V := V) (n := n) hf g =
      WithMetric.toWithMetric targetMetric ∘
        (radialCapMap (V := V) g ∘ WithMetric.ofWithMetric (g := sourceMetric)) := rfl
  rw [hd, mfderiv_comp p
    (WithMetric.hasMFDerivAt_toWithMetric (g := targetMetric) _).mdifferentiableAt hraw,
    ContinuousLinearMap.comp_apply, WithMetric.mfderiv_toWithMetric_apply,
    WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply,
    WithMetric.mfderiv_ofWithMetric_apply, Function.comp_apply,
    WithMetric.ofWithMetric_toWithMetric]
  exact inner_mfderiv_radialCapMap_le hf hg hs p.ofWithMetric hbound v

/-- The map between the round cylinder and cap equipped with their native metrics. -/
def collapseWithMetric (A : ℝ) (p : WithMetric sourceMetric) : WithMetric targetMetric :=
  WithMetric.toWithMetric targetMetric (collapse A p.ofWithMetric)

/-- The model collapse contracts the Riemannian extended distance, including across the tip. -/
theorem lipschitzWith_collapseWithMetric [FiniteDimensional ℝ V] (A : ℝ) :
    letI : EMetricSpace (WithMetric sourceMetric) := .ofRiemannianMetric PModel _
    letI : EMetricSpace (WithMetric targetMetric) := .ofRiemannianMetric 𝓘(ℝ, V) _
    LipschitzWith 1 (collapseWithMetric (V := V) (n := n) hf A) := by
  let : EMetricSpace (WithMetric sourceMetric) := .ofRiemannianMetric PModel _
  let : EMetricSpace (WithMetric targetMetric) := .ofRiemannianMetric 𝓘(ℝ, V) _
  let F : ℝ → WithMetric sourceMetric → WithMetric targetMetric :=
    fun ε ↦ withMetricRadialMap hf (smoothedRadius A ε)
  have hcont : Continuous F := by
    refine continuous_pi (fun p ↦ WithMetric.continuous_toWithMetric.comp ?_)
    exact (continuous_smoothedRadius A p.ofWithMetric.1).smul continuous_const
  have hzero : F 0 = collapseWithMetric hf A := by
    funext p
    simp only [F, withMetricRadialMap, radialCapMap, smoothedRadius_zero, collapseWithMetric,
      collapse]
  have hε : ∀ ε > 0, LipschitzWith 1 (F ε) := by
    intro ε hε
    have hs := contDiff_smoothedRadius A hε
    refine IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le
      (contMDiff_withMetricRadialMap hf hs) one_ne_zero fun p v ↦ ?_
    simpa only [NNReal.coe_one, one_mul] using
      norm_mfderiv_withMetricRadialMap_le hf (fun s _ ↦ smoothedRadius_pos A hε s) hs p
        (abs_deriv_smoothedRadius_le_one A hε p.ofWithMetric.1) v
  rw [← hzero]
  have hclosed : IsClosed (F ⁻¹' {G | LipschitzWith 1 G}) :=
    (isClosed_setOfPred_lipschitzWith 1).preimage hcont
  apply hclosed.closure_subset_iff.mpr (show Ioi (0 : ℝ) ⊆ _ from hε)
  simp [closure_Ioi]

/-- The collapse does not increase the metric length of a path, measured by total variation. -/
theorem eVariationOn_collapseWithMetric_le [FiniteDimensional ℝ V] (A : ℝ) {α : Type*}
    [LinearOrder α] (γ : α → WithMetric sourceMetric) (s : Set α) :
    letI : EMetricSpace (WithMetric sourceMetric) := .ofRiemannianMetric PModel _
    letI : EMetricSpace (WithMetric targetMetric) := .ofRiemannianMetric 𝓘(ℝ, V) _
    eVariationOn (collapseWithMetric hf A ∘ γ) s ≤ eVariationOn γ s := by
  let : EMetricSpace (WithMetric sourceMetric) := .ofRiemannianMetric PModel _
  let : EMetricSpace (WithMetric targetMetric) := .ofRiemannianMetric 𝓘(ℝ, V) _
  simpa only [ENNReal.coe_one, one_mul] using
    (lipschitzWith_collapseWithMetric (n := n) hf A).lipschitzOnWith.comp_eVariationOn_le
      (mapsTo_univ γ s)

/-- In the intrinsic extended metrics, the collapse does not increase two-dimensional Hausdorff
measure of images. -/
theorem hausdorffMeasure_collapseWithMetric_image_le [FiniteDimensional ℝ V] (A : ℝ)
    (s : Set (WithMetric sourceMetric)) :
    letI : EMetricSpace (WithMetric sourceMetric) := .ofRiemannianMetric PModel _
    letI : EMetricSpace (WithMetric targetMetric) := .ofRiemannianMetric 𝓘(ℝ, V) _
    μH[2] (collapseWithMetric hf A '' s) ≤ μH[2] s := by
  let : EMetricSpace (WithMetric sourceMetric) := .ofRiemannianMetric PModel _
  let : EMetricSpace (WithMetric targetMetric) := .ofRiemannianMetric 𝓘(ℝ, V) _
  simpa only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] using
    (lipschitzWith_collapseWithMetric (n := n) hf A).hausdorffMeasure_image_le
      (by norm_num : (0 : ℝ) ≤ 2) s

end Approximation

end TauCeti.StandardCap
