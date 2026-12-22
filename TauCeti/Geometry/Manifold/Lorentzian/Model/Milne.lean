/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Minkowski
public import TauCeti.Geometry.Manifold.Lorentzian.RobertsonWalker.Interval
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Extension
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# The Milne region

The *Milne region* is `(0, ∞) × ℝ` with the Lorentzian metric `-dt² + t² dx²`, the Robertson–Walker
spacetime with scale factor `t` on the times `t > 0`. The scale factor vanishes at `t = 0`, but the
spacetime extends smoothly beyond it: the map

`(t, x) ↦ (t cosh x, t sinh x)`

embeds it isometrically in the Minkowski plane `ℝ × ℝ` with metric `-dT² + dX²`, with image the
proper open subset `{|X| < T}`, the future of the origin. So the Milne region is extendible in
every class `C^l`.

The Minkowski plane appears here as the product `ℝ × ℝ` of two copies of the manifold `ℝ`, the
Robertson–Walker spacetime `minkowskiPlaneMetric` of scale factor `1`, because an extension has the
same model with corners as the original spacetime. By `minkowskiPlaneMetric_apply` it is given by
the Minkowski form, as `minkowskiMetric ℝ` is.

## Main definitions

* `TauCeti.Manifold.milneMetric` and `TauCeti.Manifold.milneTimeOrientation`: the Milne region.
* `TauCeti.Manifold.minkowskiPlaneMetric`: the metric `-dT² + dX²` on the product `ℝ × ℝ`.
* `TauCeti.Manifold.milneToMinkowski`: the map `(t, x) ↦ (t cosh x, t sinh x)`.

## Main results

* `TauCeti.Manifold.isExtension_milneToMinkowski`: the map is an extension.
* `TauCeti.Manifold.range_milneToMinkowski`: its image is `{|X| < T}`.
* `TauCeti.Manifold.not_isInextendible_milneMetric`: the Milne region is extendible.
-/

public section

noncomputable section

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {k : ℕ∞ω}

/-- The positive times. -/
@[expose]
def positiveTimes : Opens ℝ :=
  ⟨Ioi 0, isOpen_Ioi⟩

/-- A real number is a positive time exactly when it is positive. -/
@[simp]
theorem mem_positiveTimes {t : ℝ} : t ∈ positiveTimes ↔ 0 < t :=
  Iff.rfl

variable (k) in
/-- The **Milne region**: the Lorentzian metric `-dt² + t² dx²` on `(0, ∞) × ℝ`, of any class
`C^k`. -/
def milneMetric : LorentzianMetric (𝓘(ℝ).prod 𝓘(ℝ)) (positiveTimes × ℝ) k :=
  robertsonWalkerMetricOn (fun t ↦ (t : ℝ)) contMDiff_subtypeVal
    (fun t ↦ (mem_positiveTimes.mp t.property).ne') ((riemannianMetricVectorSpace ℝ).ofLE le_top)

/-- The metric of the Milne region is `-dt² + t² dx²`. -/
@[simp]
theorem milneMetric_apply (p : positiveTimes × ℝ) (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    milneMetric k p v w =
      -(NormedSpace.fromTangentSpace (p.1 : ℝ)
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.1 (tangentSpaceProdEquiv p v).1) *
          NormedSpace.fromTangentSpace (p.1 : ℝ)
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.1 (tangentSpaceProdEquiv p w).1)) +
        (p.1 : ℝ) ^ 2 * (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2 *
          NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p w).2) := by
  rw [milneMetric, robertsonWalkerMetricOn_apply, ContMDiffRiemannianMetric.ofLE_inner,
    riemannianMetricVectorSpace_inner, Real.inner_apply]

variable (k) in
/-- The time orientation `[∂_t]` of the Milne region. -/
def milneTimeOrientation : (milneMetric k).TimeOrientation :=
  robertsonWalkerTimeOrientationOn _ _ _

instance : Nonempty (milneMetric k).TimeOrientation :=
  ⟨milneTimeOrientation k⟩

variable (k) in
/-- The **Minkowski plane** as a product manifold: the Lorentzian metric `-dT² + dX²` on the
product of two copies of the manifold `ℝ`. -/
def minkowskiPlaneMetric : LorentzianMetric (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × ℝ) k :=
  robertsonWalkerMetric (fun _ ↦ 1) contDiff_const (fun _ ↦ one_ne_zero)
    ((riemannianMetricVectorSpace ℝ).ofLE le_top)

/-- The metric of the Minkowski plane is the Minkowski form. -/
theorem minkowskiPlaneMetric_apply (p : ℝ × ℝ) (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    minkowskiPlaneMetric k p v w =
      minkowskiForm ℝ
        (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1,
          NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2)
        (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p w).1,
          NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p w).2) := by
  rw [minkowskiPlaneMetric, robertsonWalkerMetric_apply, ContMDiffRiemannianMetric.ofLE_inner,
    riemannianMetricVectorSpace_inner, minkowskiForm_apply, one_pow, one_mul]

/-! ### The extension -/

/-- The map `(t, x) ↦ (t cosh x, t sinh x)` of the Milne region to the Minkowski plane. -/
@[expose]
def milneToMinkowski (p : positiveTimes × ℝ) : ℝ × ℝ :=
  (p.1 * Real.cosh p.2, p.1 * Real.sinh p.2)

/-- The map of the Milne region to the Minkowski plane is of every class. -/
theorem contMDiff_milneToMinkowski :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) k milneToMinkowski :=
  ((contMDiff_subtypeVal.comp contMDiff_fst).mul
    (Real.contDiff_cosh.contMDiff.comp contMDiff_snd)).prodMk
      ((contMDiff_subtypeVal.comp contMDiff_fst).mul
        (Real.contDiff_sinh.contMDiff.comp contMDiff_snd))

/-- The differential of `(t, x) ↦ t φ(x)`. -/
private theorem mvfderiv_time_mul {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {φ' : ℝ}
    {p : positiveTimes × ℝ} (hφ' : HasDerivAt φ φ' p.2) (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (fun q : positiveTimes × ℝ ↦ (q.1 : ℝ) * φ q.2) p v =
      φ p.2 * NormedSpace.fromTangentSpace (p.1 : ℝ)
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.1 (tangentSpaceProdEquiv p v).1) +
        p.1 * φ' * NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2 := by
  have hd : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ)
      (fun q : positiveTimes × ℝ ↦ (q.1 : ℝ) * φ q.2) p :=
    ((contMDiff_subtypeVal.comp contMDiff_fst).mul
      (hφ.contMDiff.comp contMDiff_snd)).mdifferentiable one_ne_zero p
  have h2 (c : ℝ) : fderiv ℝ (fun y ↦ (p.1 : ℝ) * φ y) p.2 c = p.1 * φ' * c := by
    rw [(hφ'.const_mul (p.1 : ℝ)).hasFDerivAt.fderiv]
    simp [mul_comm]
  have h0 (c : ℝ) : fderiv ℝ (fun r : ℝ ↦ r * φ p.2) (p.1 : ℝ) c = φ p.2 * c := by
    have h : HasDerivAt (fun r : ℝ ↦ r * φ p.2) (φ p.2) (p.1 : ℝ) := by
      simpa using (hasDerivAt_id (p.1 : ℝ)).mul_const (φ p.2)
    rw [h.hasFDerivAt.fderiv]
    simp [mul_comm]
  have h1 (u : TangentSpace 𝓘(ℝ) p.1) :
      mvfderiv 𝓘(ℝ) (fun y : positiveTimes ↦ (y : ℝ) * φ p.2) p.1 u =
        φ p.2 * NormedSpace.fromTangentSpace (p.1 : ℝ)
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.1 u) := by
    refine (DFunLike.congr_fun
      (mvfderiv_comp_subtype_val (J := 𝓘(ℝ)) (fun r : ℝ ↦ r * φ p.2) p.1) u).trans ?_
    refine (mvfderiv_eq_fderiv_apply _ _ _).trans ((h0 _).trans ?_)
    rw [tangentSpaceOpenEquiv_apply]
    rfl
  rw [hd.mvfderiv_prod_eq_add_apply v, tangentSpaceProdEquiv_apply]
  exact congrArg₂ (· + ·) (h1 _) ((mvfderiv_eq_fderiv_apply _ _ _).trans (h2 _))

/-- The time component of the differential of `milneToMinkowski`. -/
theorem fst_mfderiv_milneToMinkowski (p : positiveTimes × ℝ)
    (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    NormedSpace.fromTangentSpace (milneToMinkowski p).1 (tangentSpaceProdEquiv (milneToMinkowski p)
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) milneToMinkowski p v)).1 =
      Real.cosh p.2 * NormedSpace.fromTangentSpace (p.1 : ℝ)
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.1 (tangentSpaceProdEquiv p v).1) +
        p.1 * Real.sinh p.2 * NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2 := by
  have hd := (contMDiff_milneToMinkowski (k := 1)).mdifferentiable one_ne_zero p
  rw [← mvfderiv_time_mul Real.contDiff_cosh (Real.hasDerivAt_cosh p.2) v,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, tangentSpaceProdEquiv_apply]
  exact congrArg _ ((mfderiv_fst_apply (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) (milneToMinkowski p) _).symm.trans
    (mfderiv_comp_apply p mdifferentiableAt_fst hd v).symm)

/-- The space component of the differential of `milneToMinkowski`. -/
theorem snd_mfderiv_milneToMinkowski (p : positiveTimes × ℝ)
    (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    NormedSpace.fromTangentSpace (milneToMinkowski p).2 (tangentSpaceProdEquiv (milneToMinkowski p)
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) milneToMinkowski p v)).2 =
      Real.sinh p.2 * NormedSpace.fromTangentSpace (p.1 : ℝ)
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.1 (tangentSpaceProdEquiv p v).1) +
        p.1 * Real.cosh p.2 * NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2 := by
  have hd := (contMDiff_milneToMinkowski (k := 1)).mdifferentiable one_ne_zero p
  rw [← mvfderiv_time_mul Real.contDiff_sinh (Real.hasDerivAt_sinh p.2) v,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, tangentSpaceProdEquiv_apply]
  exact congrArg _ ((mfderiv_snd_apply (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) (milneToMinkowski p) _).symm.trans
    (mfderiv_comp_apply p mdifferentiableAt_snd hd v).symm)

/-- **The Milne region is isometrically immersed in the Minkowski plane**: `milneToMinkowski` pulls
the metric of the Minkowski plane back to the metric of the Milne region. -/
theorem minkowskiPlaneMetric_mfderiv_milneToMinkowski (p : positiveTimes × ℝ)
    (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    minkowskiPlaneMetric k (milneToMinkowski p)
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) milneToMinkowski p v)
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) milneToMinkowski p w) =
      milneMetric k p v w := by
  rw [minkowskiPlaneMetric_apply, fst_mfderiv_milneToMinkowski, fst_mfderiv_milneToMinkowski,
    snd_mfderiv_milneToMinkowski, snd_mfderiv_milneToMinkowski, minkowskiForm_apply,
    milneMetric_apply, Real.inner_apply]
  set a := NormedSpace.fromTangentSpace (p.1 : ℝ)
    (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.1 (tangentSpaceProdEquiv p v).1)
  set b := NormedSpace.fromTangentSpace (p.1 : ℝ)
    (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.1 (tangentSpaceProdEquiv p w).1)
  set c := NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2
  set d := NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p w).2
  linear_combination ((p.1 : ℝ) ^ 2 * (c * d) - a * b) * Real.cosh_sq p.2

/-- The map of the Milne region to the Minkowski plane is injective. -/
theorem injective_milneToMinkowski : Function.Injective milneToMinkowski := by
  rintro ⟨⟨s, hs⟩, x⟩ ⟨⟨t, ht⟩, y⟩ h
  rw [mem_positiveTimes] at hs ht
  have h1 : s * Real.cosh x = t * Real.cosh y := congrArg Prod.fst h
  have h2 : s * Real.sinh x = t * Real.sinh y := congrArg Prod.snd h
  have hst : s = t := by
    refine (pow_left_inj₀ hs.le ht.le two_ne_zero).mp ?_
    linear_combination (s * Real.cosh x + t * Real.cosh y) * h1 -
      (s * Real.sinh x + t * Real.sinh y) * h2 - s ^ 2 * Real.cosh_sq x + t ^ 2 * Real.cosh_sq y
  subst hst
  exact Prod.ext rfl (Real.sinh_injective (mul_left_cancel₀ hs.ne' h2))

/-- **The Milne region is the future of the origin**: the image of the Milne region in the
Minkowski plane is `{|X| < T}`. -/
theorem range_milneToMinkowski : range milneToMinkowski = {q : ℝ × ℝ | |q.2| < q.1} := by
  ext ⟨T, X⟩
  constructor
  · rintro ⟨⟨⟨t, ht⟩, x⟩, h⟩
    rw [mem_positiveTimes] at ht
    obtain rfl : t * Real.cosh x = T := congrArg Prod.fst h
    obtain rfl : t * Real.sinh x = X := congrArg Prod.snd h
    rw [mem_ofPred_eq, abs_mul, abs_of_pos ht, Real.abs_sinh]
    exact mul_lt_mul_of_pos_left ((Real.sinh_lt_cosh _).trans_eq (Real.cosh_abs x)) ht
  · intro (h : |X| < T)
    have hT : 0 < T := (abs_nonneg X).trans_lt h
    have hpos : 0 < T ^ 2 - X ^ 2 := sub_pos.mpr (sq_lt_sq.mpr (h.trans_eq (abs_of_pos hT).symm))
    have ht := Real.sqrt_pos.mpr hpos
    refine ⟨(⟨√(T ^ 2 - X ^ 2), mem_positiveTimes.mpr ht⟩, Real.arsinh (X / √(T ^ 2 - X ^ 2))),
      Prod.ext ?_ ?_⟩
    · have hc : 1 + (X / √(T ^ 2 - X ^ 2)) ^ 2 = (T / √(T ^ 2 - X ^ 2)) ^ 2 := by
        rw [div_pow, div_pow, Real.sq_sqrt hpos.le]
        field_simp
        ring
      simp only [milneToMinkowski, Real.cosh_arsinh, hc]
      rw [Real.sqrt_sq (div_pos hT ht).le, mul_div_cancel₀ _ ht.ne']
    · simp only [milneToMinkowski, Real.sinh_arsinh]
      rw [mul_div_cancel₀ _ ht.ne']

/-- **The Milne region extends to the Minkowski plane**: `milneToMinkowski` is an extension of the
Milne region of every class, although the scale factor of the Milne region tends to `0` at the
boundary `t = 0`. -/
theorem isExtension_milneToMinkowski {l : ℕ∞ω} :
    (milneMetric k).val.IsExtension (minkowskiPlaneMetric l).val milneToMinkowski where
  isSmoothEmbedding := by
    have himm : IsImmersion (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ milneToMinkowski := by
      refine contMDiff_milneToMinkowski.isImmersion_of_injective_mfderiv (by simp) fun p ↦ ?_
      refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
      refine (milneMetric ∞).val.nondegenerate p |>.1 v fun w ↦ ?_
      rw [ContinuousLinearMap.toBilinForm_apply, LorentzianMetric.val_apply,
        ← minkowskiPlaneMetric_mfderiv_milneToMinkowski, hv, map_zero, zero_apply]
    have hloc := himm.isLocalDiffeomorph rfl (by simp)
    exact ⟨himm, (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (contMDiff_milneToMinkowski (k := 0)).continuous injective_milneToMinkowski
      hloc.isOpenMap).isEmbedding⟩
  apply_mfderiv p v w := by
    rw [LorentzianMetric.val_apply, LorentzianMetric.val_apply]
    exact (minkowskiPlaneMetric_mfderiv_milneToMinkowski (k := l) p v w).trans
      ((milneMetric_apply p v w).trans (milneMetric_apply p v w).symm)
  range_ne_univ h := by
    have h0 : ((0, 0) : ℝ × ℝ) ∈ range milneToMinkowski := h ▸ mem_univ _
    rw [range_milneToMinkowski, mem_ofPred_eq, abs_zero] at h0
    exact lt_irrefl _ h0

/-- The Milne region is extendible in every class `C^l`. -/
theorem not_isInextendible_milneMetric (l : ℕ∞ω) : ¬ (milneMetric k).val.IsInextendible l :=
  isExtension_milneToMinkowski.not_isInextendible

end TauCeti.Manifold
