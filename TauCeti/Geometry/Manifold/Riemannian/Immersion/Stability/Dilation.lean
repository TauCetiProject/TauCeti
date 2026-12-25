/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Stability.Ambient
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Immersion.SecondFundamentalForm.Rescale
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Stability.Euclidean

/-!
# Dilation invariance of ambient stability in Euclidean space

Let `f : M → F` be a map into a Euclidean space, `g` a metric on `M` and `t ≠ 0`. If `f` induces
`g`, then the dilate `t • f` induces `t² g`. Replacing a test function `ζ` by `ζ_t(X) = ζ(t X)`
multiplies each term of the stability inequality by the same power of `|t|`: with
`n = dim M`, the terms of `t • f` with test `ζ` are `|t|ⁿ⁻²` times those of `f` with test `ζ_t`,

* `∫ |B|² ζ²`, since `|B|²` is multiplied by `t⁻²`;
* `∫ |∇ζ|²`, since `|∇ζ|²` is multiplied by `t⁻²`;
* `∫ w⁻² ζ²`, if the weight satisfies `w (t X) = |t| w X` along `f`.

Hence `t • f` is stable exactly when `f` is, and for a weight homogeneous of degree one it is
strictly stable with a constant `κ` exactly when `f` is, with the same `κ`. The radial weight
`w X = |X|` is the main example.

The metrics `g` and `t² g` live on the copies `TauCeti.WithMetric` of `M`, each with its own
Riemannian volume. No hypothesis relates `g` to `f`.

## Main results

* `CovariantDerivative.isAmbientStable_const_smul_rescale_iff`: stability of dilates.
* `CovariantDerivative.isAmbientStrictlyStableWith_const_smul_rescale_iff`: strict stability of
  dilates, with the same constant.
* `CovariantDerivative.isAmbientStrictlyStable_const_smul_rescale_iff`: strict stability of
  dilates.

## References

* Leon Simon, *Stable minimal hypersurfaces in ℝ^(N+1+ℓ) with singular set an arbitrary closed
  K ⊂ {0} × ℝ^ℓ*, Annals of Mathematics 197 (2023), §1, inequality (1.2),
  [doi:10.4007/annals.2023.197.3.4](https://doi.org/10.4007/annals.2023.197.3.4).
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold MeasureTheory Module
open scoped ContDiff ENNReal Manifold NNReal

namespace TauCeti

open TauCeti.Manifold WithMetric

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [LindelofSpace M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {k : ℕ∞ω} {g : ContMDiffRiemannianMetric I k E (fun y : M ↦ TangentSpace I y)}
  {f : M → F} {t : ℝ}

local notation "∇₀" => leviCivitaConnection 𝓘(ℝ, F) F

/-- The metric `t² g`. -/
local notation "g[" g ", " ht "]" => ContMDiffRiemannianMetric.rescale g (fun _ ↦ _ ^ 2)
  contMDiff_const (fun _ ↦ sq_pos_of_ne_zero ht)

/-- The common factor `|t|ⁿ t⁻²` of the terms of the stability inequality under dilation by `t`,
with the volume factor `|t|ⁿ` written as `(t²)^(n/2)`. -/
private def dilationFactor (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (t : ℝ) : ℝ :=
  (t ^ 2) ^ ((finrank ℝ E : ℝ) / 2) * (t ^ 2)⁻¹

omit [FiniteDimensional ℝ E] in
private theorem dilationFactor_pos (ht : t ≠ 0) : 0 < dilationFactor E t := by
  unfold dilationFactor
  positivity

private theorem ofReal_dilationFactor_mul (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (a : ℝ) :
    ENNReal.ofReal (dilationFactor E t) * ENNReal.ofReal a =
      ENNReal.ofReal ((t ^ 2) ^ ((finrank ℝ E : ℝ) / 2)) * ENNReal.ofReal ((t ^ 2)⁻¹ * a) := by
  rw [dilationFactor, ENNReal.ofReal_mul (by positivity), mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]

omit [LindelofSpace M] [FiniteDimensional ℝ F] in
/-- The squared gradient of a test along the dilate `t • f`, for the metric `t² g`. -/
private theorem norm_sq_mgradient_dilation (ht : t ≠ 0) (ζ : F → ℝ) (x : M) :
    ‖mgradient I (ζ ∘ fun p : WithMetric (g[g, ht]) ↦ t • f p.ofWithMetric)
        (toWithMetric (g[g, ht]) x)‖ ^ 2 =
      (t ^ 2)⁻¹ * ‖mgradient I ((fun X ↦ ζ (t • X)) ∘ fun p : WithMetric g ↦ f p.ofWithMetric)
        (toWithMetric g x)‖ ^ 2 := by
  have h := inner_mgradient_rescale (I := I) (g := g) (hf := contMDiff_const)
    (hf_pos := fun _ ↦ sq_pos_of_ne_zero ht) (fun y ↦ ζ (t • f y)) (fun y ↦ ζ (t • f y)) x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact h

omit [FiniteDimensional ℝ F] in
/-- The Dirichlet energy of a test along a dilate. -/
private theorem integral_norm_sq_mgradient_dilation (ht : t ≠ 0) (ζ : F → ℝ) :
    ∫ p, ‖mgradient I (ζ ∘ fun p : WithMetric (g[g, ht]) ↦ t • f p.ofWithMetric) p‖ ^ 2
        ∂riemannianVolume I _ =
      dilationFactor E t *
        ∫ p, ‖mgradient I ((fun X ↦ ζ (t • X)) ∘ fun p : WithMetric g ↦ f p.ofWithMetric) p‖ ^ 2
          ∂riemannianVolume I _ := by
  have h := integral_riemannianVolume_rescale (g := g) (hf := contMDiff_const)
    (hf_pos := fun _ ↦ sq_pos_of_ne_zero ht) fun x ↦
      ‖mgradient I (ζ ∘ fun p : WithMetric (g[g, ht]) ↦ t • f p.ofWithMetric)
        (toWithMetric (g[g, ht]) x)‖ ^ 2
  simp only [norm_sq_mgradient_dilation ht] at h
  rw [← integral_const_mul]
  refine Eq.trans (integral_congr_ae (.of_forall fun p ↦ ?_)) (h.trans
    (integral_congr_ae (.of_forall fun p ↦ ?_)))
  · exact norm_sq_mgradient_dilation ht ζ p.ofWithMetric
  · simp only [smul_eq_mul, dilationFactor, mul_assoc]

/-- The curvature energy of a test along a dilate. -/
private theorem ambientTestSecondFundamentalEnergy_dilation (ht : t ≠ 0) (ζ : F → ℝ) :
    ambientTestSecondFundamentalEnergy (I := I) ∇₀
        (fun p : WithMetric (g[g, ht]) ↦ t • f p.ofWithMetric) (riemannianVolume I _) ζ =
      ENNReal.ofReal (dilationFactor E t) *
        ambientTestSecondFundamentalEnergy (I := I) ∇₀
          (fun p : WithMetric g ↦ f p.ofWithMetric) (riemannianVolume I _)
          (fun X ↦ ζ (t • X)) := by
  have h := lintegral_riemannianVolume_rescale (g := g) (hf := contMDiff_const)
    (hf_pos := fun _ ↦ sq_pos_of_ne_zero ht) fun x ↦ ENNReal.ofReal
      ((t ^ 2)⁻¹ * (immersionSecondFundamentalFormNormSq (I := I) ∇₀
        (fun p : WithMetric g ↦ f p.ofWithMetric) (toWithMetric g x) * ζ (t • f x) ^ 2))
  rw [ambientTestSecondFundamentalEnergy_def, ambientTestSecondFundamentalEnergy_def,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine Eq.trans (lintegral_congr fun p ↦ ?_) (h.trans (lintegral_congr fun p ↦ ?_))
  · have hB := immersionSecondFundamentalFormNormSq_const_smul_rescale (I := I) (g := g) ht f
      p.ofWithMetric
    rw [toWithMetric_ofWithMetric] at hB
    exact congrArg ENNReal.ofReal ((congrArg (· * _) hB).trans (mul_assoc _ _ _))
  · rw [ofReal_dilationFactor_mul, toWithMetric_ofWithMetric]

omit [FiniteDimensional ℝ F] in
/-- The weighted energy of a test along a dilate, for a weight homogeneous of degree one along
`f`. -/
private theorem ambientTestWeightedEnergy_dilation (ht : t ≠ 0) {w : C(F, ℝ≥0)}
    (hw : ∀ x, w (t • f x) = ‖t‖₊ * w (f x)) (ζ : F → ℝ) :
    ambientTestWeightedEnergy I (fun p : WithMetric (g[g, ht]) ↦ t • f p.ofWithMetric)
        (riemannianVolume I _) w ζ =
      ENNReal.ofReal (dilationFactor E t) *
        ambientTestWeightedEnergy I (fun p : WithMetric g ↦ f p.ofWithMetric)
          (riemannianVolume I _) w (fun X ↦ ζ (t • X)) := by
  have hsq : ENNReal.ofReal (t ^ 2)⁻¹ = ((‖t‖₊ : ℝ≥0∞)⁻¹) ^ 2 := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ← sq_abs, ENNReal.ofReal_pow (abs_nonneg t),
      ENNReal.inv_pow, ← Real.norm_eq_abs, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  have hinv (x : M) : ((w (t • f x) : ℝ≥0∞)⁻¹) ^ 2 =
      ENNReal.ofReal (t ^ 2)⁻¹ * ((w (f x) : ℝ≥0∞)⁻¹) ^ 2 := by
    rw [hw, ENNReal.coe_mul, ENNReal.mul_inv (Or.inl (by simpa using ht))
      (Or.inl ENNReal.coe_ne_top), mul_pow, hsq]
  have h := lintegral_riemannianVolume_rescale (g := g) (hf := contMDiff_const)
    (hf_pos := fun _ ↦ sq_pos_of_ne_zero ht) fun x ↦ ENNReal.ofReal (t ^ 2)⁻¹ * (ENNReal.ofReal
      (‖mgradient I ((fun X ↦ ζ (t • X)) ∘ fun p : WithMetric g ↦ f p.ofWithMetric)
        (toWithMetric g x)‖ ^ 2) +
        ((w (f x) : ℝ≥0∞)⁻¹) ^ 2 * ENNReal.ofReal (ζ (t • f x) ^ 2))
  rw [ambientTestWeightedEnergy_def, ambientTestWeightedEnergy_def,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine Eq.trans (lintegral_congr fun p ↦ ?_) (h.trans (lintegral_congr fun p ↦ ?_))
  · have hG := norm_sq_mgradient_dilation (I := I) (g := g) (f := f) ht ζ p.ofWithMetric
    rw [toWithMetric_ofWithMetric] at hG
    rw [hG, hinv, mul_add, ENNReal.ofReal_mul (by positivity), mul_assoc]
  · rw [dilationFactor, ENNReal.ofReal_mul (by positivity), mul_assoc, toWithMetric_ofWithMetric]

/-- Multiplying both sides of the stability inequality by a positive constant. -/
private theorem ofReal_mul_le_coe_mul_iff {c : ℝ} (hc : 0 < c) (a : ℝ≥0∞) (d : ℝ) :
    ((ENNReal.ofReal c * a : ℝ≥0∞) : EReal) ≤ ((c * d : ℝ) : EReal) ↔
      (a : EReal) ≤ (d : EReal) := by
  induction a with
  | top =>
    simp only [ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne', EReal.coe_ennreal_top, top_le_iff,
      EReal.coe_ne_top]
  | coe a =>
    lift c to ℝ≥0 using hc.le
    rw [ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_mul, EReal.coe_nnreal_eq_coe_real,
      EReal.coe_nnreal_eq_coe_real, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, NNReal.coe_mul]
    exact mul_le_mul_iff_right₀ hc

omit [FiniteDimensional ℝ F] in
/-- The substitution `ζ ↦ ζ (t ·)` permutes the smooth compactly supported functions. -/
private theorem forall_hasCompactSupport_dilation_iff (ht : t ≠ 0) {P : (F → ℝ) → Prop} :
    (∀ ζ : C^∞⟮𝓘(ℝ, F), F; ℝ⟯, HasCompactSupport ζ → P fun X ↦ ζ (t • X)) ↔
      ∀ ζ : C^∞⟮𝓘(ℝ, F), F; ℝ⟯, HasCompactSupport ζ → P ζ := by
  have hs (s : ℝ) : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ fun X : F ↦ s • X :=
    (contDiff_const_smul s).contMDiff
  refine ⟨fun h ζ hζ ↦ ?_, fun h ζ hζ ↦ h (ζ.comp ⟨_, hs t⟩) (hζ.comp_smul ht)⟩
  refine (congrArg P (funext fun X ↦ ?_)).mp
    (h (ζ.comp ⟨_, hs t⁻¹⟩) (hζ.comp_smul (inv_ne_zero ht)))
  exact congrArg ζ (inv_smul_smul₀ ht X)

end TauCeti

namespace CovariantDerivative

open TauCeti TauCeti.Manifold WithMetric

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [LindelofSpace M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {k : ℕ∞ω} {g : ContMDiffRiemannianMetric I k E (fun y : M ↦ TangentSpace I y)}
  {f : M → F} {t : ℝ}

local notation "∇₀" => leviCivitaConnection 𝓘(ℝ, F) F

/-- **Dilation invariance of ambient stability.** For `t ≠ 0`, the dilate `t • f` with the metric
`t² g` is stable exactly when `f` with the metric `g` is. -/
theorem isAmbientStable_const_smul_rescale_iff (ht : t ≠ 0) :
    IsAmbientStable (I := I) ∇₀
        (fun p : WithMetric (g.rescale (fun _ ↦ t ^ 2) contMDiff_const
          fun _ ↦ sq_pos_of_ne_zero ht) ↦ t • f p.ofWithMetric) (riemannianVolume I _) ↔
      IsAmbientStable (I := I) ∇₀ (fun p : WithMetric g ↦ f p.ofWithMetric)
        (riemannianVolume I _) := by
  rw [isAmbientStable_def, isAmbientStable_def, ← forall_hasCompactSupport_dilation_iff ht
    (P := fun ζ : F → ℝ ↦
      (ambientTestSecondFundamentalEnergy (I := I) ∇₀ (fun p : WithMetric g ↦ f p.ofWithMetric)
        (riemannianVolume I _) ζ : EReal) ≤
      (ambientTestDirichletSubRicci (I := I) ∇₀ (fun p : WithMetric g ↦ f p.ofWithMetric)
        (riemannianVolume I _) ζ : EReal))]
  refine forall_congr' fun ζ ↦ imp_congr_right fun _ ↦ ?_
  rw [ambientTestDirichletSubRicci_euclidean, ambientTestDirichletSubRicci_euclidean,
    ambientTestSecondFundamentalEnergy_dilation ht, integral_norm_sq_mgradient_dilation ht]
  exact ofReal_mul_le_coe_mul_iff (dilationFactor_pos ht) _ _

/-- **Dilation invariance of strict ambient stability, with the constant.** For `t ≠ 0` and a
weight with `w (t • f x) = |t| w (f x)` for all `x`, the dilate `t • f` with the metric `t² g` is
strictly stable with constant `κ` exactly when `f` with the metric `g` is. -/
theorem isAmbientStrictlyStableWith_const_smul_rescale_iff (ht : t ≠ 0) {w : C(F, ℝ≥0)}
    (hw : ∀ x, w (t • f x) = ‖t‖₊ * w (f x)) {κ : ℝ≥0} :
    IsAmbientStrictlyStableWith (I := I) ∇₀
        (fun p : WithMetric (g.rescale (fun _ ↦ t ^ 2) contMDiff_const
          fun _ ↦ sq_pos_of_ne_zero ht) ↦ t • f p.ofWithMetric) (riemannianVolume I _) w κ ↔
      IsAmbientStrictlyStableWith (I := I) ∇₀ (fun p : WithMetric g ↦ f p.ofWithMetric)
        (riemannianVolume I _) w κ := by
  rw [isAmbientStrictlyStableWith_def, isAmbientStrictlyStableWith_def,
    ← forall_hasCompactSupport_dilation_iff ht
      (P := fun ζ : F → ℝ ↦
        ((ambientTestSecondFundamentalEnergy (I := I) ∇₀ (fun p : WithMetric g ↦ f p.ofWithMetric)
            (riemannianVolume I _) ζ +
          (κ : ℝ≥0∞) * ambientTestWeightedEnergy I (fun p : WithMetric g ↦ f p.ofWithMetric)
            (riemannianVolume I _) w ζ : ℝ≥0∞) : EReal) ≤
        (ambientTestDirichletSubRicci (I := I) ∇₀ (fun p : WithMetric g ↦ f p.ofWithMetric)
          (riemannianVolume I _) ζ : EReal))]
  refine and_congr_right fun _ ↦ forall_congr' fun ζ ↦ imp_congr_right fun _ ↦ ?_
  rw [ambientTestDirichletSubRicci_euclidean, ambientTestDirichletSubRicci_euclidean,
    ambientTestSecondFundamentalEnergy_dilation ht, integral_norm_sq_mgradient_dilation ht,
    ambientTestWeightedEnergy_dilation ht hw, mul_left_comm, ← mul_add]
  exact ofReal_mul_le_coe_mul_iff (dilationFactor_pos ht) _ _

/-- **Dilation invariance of strict ambient stability.** For `t ≠ 0` and a weight with
`w (t • f x) = |t| w (f x)` for all `x`, the dilate `t • f` with the metric `t² g` is strictly
stable exactly when `f` with the metric `g` is. -/
theorem isAmbientStrictlyStable_const_smul_rescale_iff (ht : t ≠ 0) {w : C(F, ℝ≥0)}
    (hw : ∀ x, w (t • f x) = ‖t‖₊ * w (f x)) :
    IsAmbientStrictlyStable (I := I) ∇₀
        (fun p : WithMetric (g.rescale (fun _ ↦ t ^ 2) contMDiff_const
          fun _ ↦ sq_pos_of_ne_zero ht) ↦ t • f p.ofWithMetric) (riemannianVolume I _) w ↔
      IsAmbientStrictlyStable (I := I) ∇₀ (fun p : WithMetric g ↦ f p.ofWithMetric)
        (riemannianVolume I _) w := by
  rw [isAmbientStrictlyStable_def, isAmbientStrictlyStable_def]
  exact exists_congr fun _ ↦ isAmbientStrictlyStableWith_const_smul_rescale_iff ht hw

end CovariantDerivative
