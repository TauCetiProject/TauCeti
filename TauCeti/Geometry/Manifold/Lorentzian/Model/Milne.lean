/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Cone
public import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski
public import TauCeti.Geometry.Manifold.Lorentzian.RobertsonWalker.Interval
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Extension
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph

/-!
# The Milne region

The *Milne region* is `(0, ∞) × ℝ` with the Lorentzian metric `-dt² + t² dx²`, the Robertson–Walker
spacetime with scale factor `t` on the times `t > 0`. The scale factor vanishes at `t = 0`, but the
spacetime extends smoothly beyond it: the map

`(t, x) ↦ (t cosh x, t sinh x)`

embeds it isometrically in the Minkowski plane `ℝ × ℝ` with metric `-dT² + dX²`, with image the
proper open subset `{|X| < T}`, the future of the origin. So the Milne region is extendible in
every class `C^l`.

The Minkowski plane appears here as the product `ℝ × ℝ` of two copies of the manifold `ℝ`, with the
metric `TauCeti.Manifold.minkowskiProdMetric`, because an extension has the same model with corners
as the original spacetime.

## Main definitions

* `TauCeti.Manifold.milneMetric` and `TauCeti.Manifold.milneTimeOrientation`: the Milne region.
* `TauCeti.Manifold.milneToMinkowski`: the map `(t, x) ↦ (t cosh x, t sinh x)`.

## Main results

* `TauCeti.Manifold.isExtension_milneToMinkowski`: the map is an extension.
* `TauCeti.Manifold.range_milneToMinkowski`: its image is `{|X| < T}`.
* `TauCeti.Manifold.not_isInextendible_milneMetric`: the Milne region is extendible.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 12, for Robertson–Walker spacetimes.
-/

public section

noncomputable section

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {k : ℕ∞ω}

variable (k) in
/-- The **Milne region**: the Lorentzian metric `-dt² + t² dx²` on `(0, ∞) × ℝ`, of any class
`C^k`. -/
@[expose]
def milneMetric : LorentzianMetric (𝓘(ℝ).prod 𝓘(ℝ)) (Cone.radiusDomain × ℝ) k :=
  robertsonWalkerMetricOn (fun t ↦ (t : ℝ)) contMDiff_subtypeVal
    (fun t ↦ (Cone.coe_radiusDomain_pos t).ne') ((riemannianMetricVectorSpace ℝ).ofLE le_top)

/-- The Milne region is the Robertson–Walker spacetime over the positive times with scale factor `t`
and fibre the line. -/
theorem milneMetric_eq :
    milneMetric k =
      robertsonWalkerMetricOn (fun t ↦ (t : ℝ)) contMDiff_subtypeVal
        (fun t ↦ (Cone.coe_radiusDomain_pos t).ne') ((riemannianMetricVectorSpace ℝ).ofLE le_top) :=
  (rfl)

/-- The metric of the Milne region is `-dt² + t² dx²`. -/
@[simp]
theorem milneMetric_apply (p : Cone.radiusDomain × ℝ) (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    milneMetric k p v w =
      -(NormedSpace.fromTangentSpace (p.1 : ℝ)
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.1 (tangentSpaceProdEquiv p v).1) *
          NormedSpace.fromTangentSpace (p.1 : ℝ)
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.1 (tangentSpaceProdEquiv p w).1)) +
        (p.1 : ℝ) ^ 2 * (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2 *
          NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p w).2) := by
  rw [milneMetric_eq, robertsonWalkerMetricOn_apply, ContMDiffRiemannianMetric.ofLE_inner,
    riemannianMetricVectorSpace_inner, Real.inner_apply]

/-- The Milne region has signature `(1, 1)`. -/
@[simp]
theorem signature_milneMetric (p : Cone.radiusDomain × ℝ) :
    (milneMetric k).val.signature p = (1, 1) := by
  rw [milneMetric_eq, signature_robertsonWalkerMetricOn, Module.finrank_self]

variable (k) in
/-- The time orientation `[∂_t]` of the Milne region. -/
def milneTimeOrientation : (milneMetric k).TimeOrientation :=
  robertsonWalkerTimeOrientationOn _ _ _

/-- The time orientation `[∂_t]` of the Milne region is that of the Robertson–Walker spacetime. -/
theorem milneTimeOrientation_eq :
    milneTimeOrientation k =
      robertsonWalkerTimeOrientationOn contMDiff_subtypeVal
        (fun t ↦ (Cone.coe_radiusDomain_pos t).ne') ((riemannianMetricVectorSpace ℝ).ofLE le_top) :=
  (rfl)

instance : Nonempty (milneMetric k).TimeOrientation :=
  ⟨milneTimeOrientation k⟩

/-- **Future-directed causal vectors of the Milne region.** A tangent vector is future-directed
causal for `[∂_t]` exactly when it is causal and its time component is positive. -/
theorem isFutureCausal_milneTimeOrientation_iff {p : Cone.radiusDomain × ℝ}
    {v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p} :
    (milneTimeOrientation k).IsFutureCausal v ↔
      (milneMetric k p).toBilinForm.IsCausal v ∧
        0 < NormedSpace.fromTangentSpace (p.1 : ℝ)
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.1 (tangentSpaceProdEquiv p v).1) :=
  isFutureCausal_robertsonWalkerTimeOrientationOn_iff _ _ _

/-- **Future-directed timelike vectors of the Milne region.** A tangent vector is future-directed
timelike for `[∂_t]` exactly when it is timelike and its time component is positive. -/
theorem isFutureTimelike_milneTimeOrientation_iff {p : Cone.radiusDomain × ℝ}
    {v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p} :
    (milneTimeOrientation k).IsFutureTimelike v ↔
      (milneMetric k p).toBilinForm.IsTimelike v ∧
        0 < NormedSpace.fromTangentSpace (p.1 : ℝ)
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.1 (tangentSpaceProdEquiv p v).1) :=
  isFutureTimelike_robertsonWalkerTimeOrientationOn_iff _ _ _

/-! ### The extension -/

/-- The map `(t, x) ↦ (t cosh x, t sinh x)` of the Milne region to the Minkowski plane. -/
def milneToMinkowski (p : Cone.radiusDomain × ℝ) : ℝ × ℝ :=
  (p.1 * Real.cosh p.2, p.1 * Real.sinh p.2)

/-- The map of the Milne region to the Minkowski plane is `(t, x) ↦ (t cosh x, t sinh x)`. -/
@[simp]
theorem milneToMinkowski_apply (p : Cone.radiusDomain × ℝ) :
    milneToMinkowski p = (p.1 * Real.cosh p.2, p.1 * Real.sinh p.2) :=
  (rfl)

/-- The components of `milneToMinkowski` are the cone parametrizations of `cosh` and `sinh`. -/
private theorem milneToMinkowski_eq_parametrization :
    milneToMinkowski =
      fun p ↦ (Cone.parametrization Real.cosh p, Cone.parametrization Real.sinh p) :=
  funext fun p ↦ Prod.ext (Cone.parametrization_def _ p).symm (Cone.parametrization_def _ p).symm

/-- The map of the Milne region to the Minkowski plane is of every class. -/
theorem contMDiff_milneToMinkowski :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) k milneToMinkowski := by
  rw [milneToMinkowski_eq_parametrization]
  exact (Cone.contMDiff_parametrization Real.contDiff_cosh.contMDiff).prodMk
    (Cone.contMDiff_parametrization Real.contDiff_sinh.contMDiff)

/-- The differential of `milneToMinkowski` is the pair of the differentials of its components. -/
private theorem tangentSpaceProdEquiv_mfderiv_milneToMinkowski (p : Cone.radiusDomain × ℝ)
    (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    tangentSpaceProdEquiv (milneToMinkowski p)
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) milneToMinkowski p v) =
      (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) (Cone.parametrization Real.cosh) p v,
        mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) (Cone.parametrization Real.sinh) p v) := by
  have hd {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) := Cone.mdifferentiableAt_parametrization
    (p := p) (mdifferentiableAt_iff_differentiableAt.mpr (hφ p.2))
  rw [tangentSpaceProdEquiv_apply, milneToMinkowski_eq_parametrization,
    mfderiv_prodMk (hd Real.differentiable_cosh) (hd Real.differentiable_sinh)]
  exact ContinuousLinearMap.prod_apply _ _ _

/-- The time component of the differential of `milneToMinkowski`. -/
theorem fst_mfderiv_milneToMinkowski (p : Cone.radiusDomain × ℝ)
    (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    NormedSpace.fromTangentSpace (milneToMinkowski p).1 (tangentSpaceProdEquiv (milneToMinkowski p)
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) milneToMinkowski p v)).1 =
      Real.cosh p.2 * NormedSpace.fromTangentSpace (p.1 : ℝ)
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.1 (tangentSpaceProdEquiv p v).1) +
        p.1 * Real.sinh p.2 * NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2 := by
  rw [tangentSpaceProdEquiv_mfderiv_milneToMinkowski]
  -- `mvfderiv` is `mfderiv` followed by the identification of the tangent spaces of `ℝ` with `ℝ`.
  refine (Cone.mvfderiv_parametrization_apply_of_hasDerivAt (Real.hasDerivAt_cosh p.2) v).trans ?_
  simp only [smul_eq_mul]
  ring

/-- The space component of the differential of `milneToMinkowski`. -/
theorem snd_mfderiv_milneToMinkowski (p : Cone.radiusDomain × ℝ)
    (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    NormedSpace.fromTangentSpace (milneToMinkowski p).2 (tangentSpaceProdEquiv (milneToMinkowski p)
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) milneToMinkowski p v)).2 =
      Real.sinh p.2 * NormedSpace.fromTangentSpace (p.1 : ℝ)
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.1 (tangentSpaceProdEquiv p v).1) +
        p.1 * Real.cosh p.2 * NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2 := by
  rw [tangentSpaceProdEquiv_mfderiv_milneToMinkowski]
  -- `mvfderiv` is `mfderiv` followed by the identification of the tangent spaces of `ℝ` with `ℝ`.
  refine (Cone.mvfderiv_parametrization_apply_of_hasDerivAt (Real.hasDerivAt_sinh p.2) v).trans ?_
  simp only [smul_eq_mul]
  ring

/-- **The Milne region is isometrically immersed in the Minkowski plane**: `milneToMinkowski` pulls
the metric of the Minkowski plane back to the metric of the Milne region. -/
theorem minkowskiProdMetric_mfderiv_milneToMinkowski {l : ℕ∞ω} (p : Cone.radiusDomain × ℝ)
    (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    minkowskiProdMetric ℝ l (milneToMinkowski p)
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) milneToMinkowski p v)
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) milneToMinkowski p w) =
      milneMetric k p v w := by
  rw [minkowskiProdMetric_apply, fst_mfderiv_milneToMinkowski, fst_mfderiv_milneToMinkowski,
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
theorem milneToMinkowski_injective : Function.Injective milneToMinkowski := by
  rintro ⟨⟨s, hs⟩, x⟩ ⟨⟨t, ht⟩, y⟩ h
  rw [Cone.mem_radiusDomain] at hs ht
  have h1 : s * Real.cosh x = t * Real.cosh y := congrArg Prod.fst h
  have h2 : s * Real.sinh x = t * Real.sinh y := congrArg Prod.snd h
  have hst : s = t := by
    refine (pow_left_inj₀ hs.le ht.le two_ne_zero).mp ?_
    linear_combination (s * Real.cosh x + t * Real.cosh y) * h1 -
      (s * Real.sinh x + t * Real.sinh y) * h2 - s ^ 2 * Real.cosh_sq x + t ^ 2 * Real.cosh_sq y
  subst hst
  exact Prod.ext rfl (Real.sinh_injective (mul_left_cancel₀ hs.ne' h2))

/-- **The Milne region is the future of the origin**: the image of the Milne region in the
Minkowski plane is the set `{|X| < T}` of timelike vectors with positive time component. -/
theorem range_milneToMinkowski :
    range milneToMinkowski = {q : ℝ × ℝ | (minkowskiForm ℝ).IsTimelike q ∧ 0 < q.1} := by
  ext ⟨T, X⟩
  refine Iff.trans ?_ (Prod.isTimelike_minkowskiForm_and_fst_pos_iff (T, X)).symm
  rw [Real.norm_eq_abs]
  constructor
  · rintro ⟨⟨⟨t, ht⟩, x⟩, h⟩
    rw [Cone.mem_radiusDomain] at ht
    obtain rfl : t * Real.cosh x = T := congrArg Prod.fst h
    obtain rfl : t * Real.sinh x = X := congrArg Prod.snd h
    rw [abs_mul, abs_of_pos ht, Real.abs_sinh]
    exact mul_lt_mul_of_pos_left ((Real.sinh_lt_cosh _).trans_eq (Real.cosh_abs x)) ht
  · intro (h : |X| < T)
    have hT : 0 < T := (abs_nonneg X).trans_lt h
    have hpos : 0 < T ^ 2 - X ^ 2 := sub_pos.mpr (sq_lt_sq.mpr (h.trans_eq (abs_of_pos hT).symm))
    have ht := Real.sqrt_pos.mpr hpos
    refine ⟨(⟨√(T ^ 2 - X ^ 2), Cone.mem_radiusDomain.mpr ht⟩, Real.arsinh (X / √(T ^ 2 - X ^ 2))),
      Prod.ext ?_ ?_⟩
    · have hc : 1 + (X / √(T ^ 2 - X ^ 2)) ^ 2 = (T / √(T ^ 2 - X ^ 2)) ^ 2 := by
        rw [div_pow, div_pow, Real.sq_sqrt hpos.le]
        field_simp
        ring
      simp only [milneToMinkowski_apply, Real.cosh_arsinh, hc]
      rw [Real.sqrt_sq (div_pos hT ht).le, mul_div_cancel₀ _ ht.ne']
    · simp only [milneToMinkowski_apply, Real.sinh_arsinh]
      rw [mul_div_cancel₀ _ ht.ne']

/-- **The Milne region extends to the Minkowski plane**: `milneToMinkowski` is an extension of the
Milne region of every class, although the scale factor of the Milne region tends to `0` at the
boundary `t = 0`. -/
theorem isExtension_milneToMinkowski {l : ℕ∞ω} :
    (milneMetric k).val.IsExtension (minkowskiProdMetric ℝ l).val milneToMinkowski where
  isSmoothEmbedding := by
    have himm : IsImmersion (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ milneToMinkowski := by
      exact contMDiff_milneToMinkowski.isImmersion_of_injective_mfderiv (by simp) fun p ↦
        ContMDiffNondegenerateMetric.injective_mfderiv_of_apply_mfderiv (g := (milneMetric ∞).val)
          (g' := (minkowskiProdMetric ℝ ∞).val) fun v w ↦ by
            rw [LorentzianMetric.val_apply, LorentzianMetric.val_apply,
              minkowskiProdMetric_mfderiv_milneToMinkowski]
    have hloc := himm.isLocalDiffeomorph rfl (by simp)
    exact ⟨himm, (hloc.isLocalHomeomorph.isOpenEmbedding_of_injective
      milneToMinkowski_injective).isEmbedding⟩
  apply_mfderiv p v w := by
    rw [LorentzianMetric.val_apply, LorentzianMetric.val_apply,
      minkowskiProdMetric_mfderiv_milneToMinkowski]
  range_ne_univ h := by
    have h0 : ((0, 0) : ℝ × ℝ) ∈ range milneToMinkowski := h ▸ mem_univ _
    rw [range_milneToMinkowski] at h0
    exact lt_irrefl _ h0.2

/-- The Milne region is extendible in every class `C^l`. -/
theorem not_isInextendible_milneMetric (l : ℕ∞ω) : ¬ (milneMetric k).val.IsInextendible l :=
  isExtension_milneToMinkowski.not_isInextendible

end TauCeti.Manifold
