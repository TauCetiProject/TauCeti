/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Norm.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Spectrum
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Curvature.Norm.Ricci

/-!
# The curvature scale of a Riemannian metric

Bamler and Kleiner measure the size of the curvature at a point of a Riemannian three-manifold by
the *curvature scale*
`ρ = min (R₊^(-1/2), (c₀ |Rm|)^(-1/2))`,
where `R₊ = max (R, 0)` is the positive part of the scalar curvature, `|Rm|` is the full norm of
the Riemann curvature tensor and `c₀ > 0` is a universal constant. It takes values in `(0, ∞]`
and is `∞` exactly at flat points. Points of small curvature scale are those where the curvature
is large, and the scale behaves like a length: multiplying the metric by `λ²` multiplies it by `λ`.

The constant `c₀` is chosen so that in dimension three every algebraic curvature tensor with
`R > 0` and all sectional curvatures at least `-R / 10` satisfies `c₀ |Rm| ≤ R`. We fix the
admissible explicit value `TauCeti.curvatureScaleConstant = 1 / 13`: by the eigenvalue description
of a three-dimensional curvature operator, sectional curvatures at least `-R` already force
`|Rm| ≤ 13 R`. At such points the curvature scale is `R^(-1/2)`.

The curvature scale is defined for metrics in every dimension. In dimension `n` it satisfies the
two-sided comparison `c₀ |Rm| ≤ ρ⁻² ≤ n² |Rm|` with the curvature norm, it is continuous as a
function to `ENNReal`, it is invariant under pullback along local diffeomorphisms, and it scales
like a length under constant rescaling of the metric.

## Main definitions

* `TauCeti.curvatureScaleConstant`: the constant `c₀ = 1 / 13`.
* `Bundle.ContMDiffRiemannianMetric.curvatureScale`: the curvature scale `ρ` of a smooth metric.

## Main statements

* `Bundle.ContMDiffRiemannianMetric.curvatureScaleConstant_mul_riemannCurvatureNorm_le_scalarCurvature`:
  in dimension three, sectional curvatures at least `-R` give `c₀ |Rm| ≤ R`.
* `Bundle.ContMDiffRiemannianMetric.curvatureScale_sq`: `ρ² = 1 / max (R, c₀ |Rm|)`.
* `Bundle.ContMDiffRiemannianMetric.curvatureScale_eq_top_iff`: `ρ = ∞` exactly at flat points.
* `Bundle.ContMDiffRiemannianMetric.ofReal_scalarCurvature_le_inv_curvatureScale_sq`:
  `R ≤ ρ⁻²`.
* `Bundle.ContMDiffRiemannianMetric.le_curvatureScale_iff` and
  `Bundle.ContMDiffRiemannianMetric.lt_curvatureScale_iff`: `r ≤ ρ` (resp. `r < ρ`) exactly when
  `R` and `c₀ |Rm|` are at most (resp. below) `r⁻²`.
* `Bundle.ContMDiffRiemannianMetric.ofReal_curvatureScaleConstant_mul_riemannCurvatureNorm_le_inv_curvatureScale_sq`
  and `Bundle.ContMDiffRiemannianMetric.inv_curvatureScale_sq_le`: the two-sided comparison
  `c₀ |Rm| ≤ ρ⁻² ≤ n² |Rm|`.
* `Bundle.ContMDiffRiemannianMetric.curvatureScale_eq_rpow_scalarCurvature`: in dimension three,
  `ρ = R^(-1/2)` where the sectional curvatures are at least `-R`.
* `Bundle.ContMDiffRiemannianMetric.curvatureScale_rescale_const`: `ρ(c g) = √c ρ(g)`.
* `Bundle.ContMDiffRiemannianMetric.curvatureScale_pullback_of_isInvertible`: invariance under
  pullback along local diffeomorphisms.
* `Bundle.ContMDiffRiemannianMetric.continuous_curvatureScale`: continuity.

## References

* R. H. Bamler and B. Kleiner, *Ricci flow and contractibility of spaces of metrics*,
  arXiv:1909.08710 (2019), arXiv v1 numbering: §3.4 (the constant `c₀`), Definition 3.18 (the
  curvature scale) and Lemma 3.20 (its comparison with `|Rm|`).
-/

public noncomputable section

open Bundle Module
open scoped ContDiff Manifold

namespace TauCeti

/-- The universal constant `c₀ = 1 / 13` in the curvature scale. In dimension three it has the
property `c₀ |Rm| ≤ R` at every point whose sectional curvatures are at least `-R`, see
`Bundle.ContMDiffRiemannianMetric.curvatureScaleConstant_mul_riemannCurvatureNorm_le_scalarCurvature`.
-/
def curvatureScaleConstant : ℝ := 13⁻¹

/-- The value of the curvature scale constant. -/
theorem curvatureScaleConstant_eq : curvatureScaleConstant = 13⁻¹ := (rfl)

/-- The curvature scale constant is positive. -/
theorem curvatureScaleConstant_pos : 0 < curvatureScaleConstant := by
  rw [curvatureScaleConstant_eq]
  norm_num

end TauCeti

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (x : M)

/-- **The defining property of `c₀`.** In dimension three, if every sectional curvature at `x` is
at least `-R`, with `R` the scalar curvature at `x`, then `c₀ |Rm| ≤ R`. In particular this holds
when `R > 0` and all sectional curvatures are at least `-R / 10`. -/
theorem curvatureScaleConstant_mul_riemannCurvatureNorm_le_scalarCurvature
    (hd : finrank ℝ E = 3)
    (hsec : ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -g.scalarCurvature x ≤
        letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
        (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x u v) :
    curvatureScaleConstant * g.riemannCurvatureNorm x ≤ g.scalarCurvature x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let cov := CovariantDerivative.leviCivitaConnection I M
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection I (M := M)
  have ht := CovariantDerivative.torsion_leviCivitaConnection_eq_zero I (M := M)
  have hR : g.scalarCurvature x = cov.scalarCurvature x :=
    g.scalarCurvature_eq_scalarCurvature_leviCivitaConnection rfl x
  have hmin := (cov.le_sectionalMin_curvatureFourTensor_iff hcov ht (by omega) x _).2 hsec
  rw [hR] at hmin
  have hbound := cov.riemannCurvatureNorm_le_of_sectionalMin_ge hcov ht x
    (by rw [TauCeti.finrank_tangentSpace, hd]) hmin le_rfl
  rw [g.riemannCurvatureNorm_def, hR, curvatureScaleConstant_eq]
  linarith

/-- The **curvature scale** `ρ = min (R₊^(-1/2), (c₀ |Rm|)^(-1/2))` of a smooth metric at `x`,
with `R₊` the positive part of the scalar curvature, `|Rm|` the full curvature norm and
`c₀ = TauCeti.curvatureScaleConstant`. It is valued in `ENNReal`, where `0⁻¹ = ∞`, so that it is
`∞` at flat points. -/
def curvatureScale : ENNReal :=
  min ((ENNReal.ofReal (g.scalarCurvature x))⁻¹ ^ (2⁻¹ : ℝ))
    ((ENNReal.ofReal (curvatureScaleConstant * g.riemannCurvatureNorm x))⁻¹ ^ (2⁻¹ : ℝ))

/-- The curvature scale as the minimum of the scalar and the full curvature scales. -/
theorem curvatureScale_def :
    g.curvatureScale x =
      min ((ENNReal.ofReal (g.scalarCurvature x))⁻¹ ^ (2⁻¹ : ℝ))
        ((ENNReal.ofReal (curvatureScaleConstant * g.riemannCurvatureNorm x))⁻¹ ^ (2⁻¹ : ℝ)) :=
  (rfl)

/-- The curvature scale is the inverse square root of `max (R, c₀ |Rm|)`. -/
theorem curvatureScale_eq :
    g.curvatureScale x =
      (ENNReal.ofReal (max (g.scalarCurvature x)
        (curvatureScaleConstant * g.riemannCurvatureNorm x)))⁻¹ ^ (2⁻¹ : ℝ) := by
  have hinv : Antitone fun a : ENNReal ↦ a⁻¹ := fun _ _ h ↦ ENNReal.inv_le_inv.2 h
  rw [curvatureScale_def, ENNReal.ofReal_mono.map_max, hinv.map_max,
    (ENNReal.monotone_rpow_of_nonneg (by norm_num)).map_min]

/-- The square of the curvature scale is the inverse of `max (R, c₀ |Rm|)`. -/
theorem curvatureScale_sq :
    g.curvatureScale x ^ 2 =
      (ENNReal.ofReal (max (g.scalarCurvature x)
        (curvatureScaleConstant * g.riemannCurvatureNorm x)))⁻¹ := by
  rw [curvatureScale_eq, ← ENNReal.rpow_two, ENNReal.rpow_inv_rpow two_ne_zero]

/-- The inverse square of the curvature scale is `max (R, c₀ |Rm|)`. -/
theorem inv_curvatureScale_sq :
    (g.curvatureScale x ^ 2)⁻¹ =
      ENNReal.ofReal (max (g.scalarCurvature x)
        (curvatureScaleConstant * g.riemannCurvatureNorm x)) := by
  rw [curvatureScale_sq, inv_inv]

/-- The curvature scale is positive. -/
theorem curvatureScale_pos : 0 < g.curvatureScale x := by
  rw [curvatureScale_eq]
  exact ENNReal.rpow_pos_of_nonneg (ENNReal.inv_pos.2 ENNReal.ofReal_ne_top) (by norm_num)

/-- The curvature scale is infinite exactly at flat points, where the full curvature norm
vanishes. -/
theorem curvatureScale_eq_top_iff : g.curvatureScale x = ⊤ ↔ g.riemannCurvatureNorm x = 0 := by
  have hR := g.abs_scalarCurvature_le_finrank_sq_mul_riemannCurvatureNorm x
  have hc := curvatureScaleConstant_pos
  have hRm := g.riemannCurvatureNorm_nonneg x
  rw [curvatureScale_eq, ENNReal.rpow_eq_top_iff_of_pos (by norm_num), ENNReal.inv_eq_top,
    ENNReal.ofReal_eq_zero, max_le_iff]
  constructor
  · rintro ⟨-, h⟩
    exact le_antisymm (nonpos_of_mul_nonpos_right h hc) hRm
  · intro h
    rw [h, mul_zero] at hR ⊢
    exact ⟨(le_abs_self _).trans hR, le_rfl⟩

/-- **Comparison with the scalar curvature.** `R ≤ ρ⁻²`, so `ρ ≥ r` forces `R ≤ r⁻²`. -/
theorem ofReal_scalarCurvature_le_inv_curvatureScale_sq :
    ENNReal.ofReal (g.scalarCurvature x) ≤ (g.curvatureScale x ^ 2)⁻¹ := by
  rw [inv_curvatureScale_sq]
  exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

/-- **Upper comparison with the curvature norm.** `c₀ |Rm| ≤ ρ⁻²`. -/
theorem ofReal_curvatureScaleConstant_mul_riemannCurvatureNorm_le_inv_curvatureScale_sq :
    ENNReal.ofReal (curvatureScaleConstant * g.riemannCurvatureNorm x) ≤
      (g.curvatureScale x ^ 2)⁻¹ := by
  rw [inv_curvatureScale_sq]
  exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- **Comparison with a scale.** The curvature scale is at least `r` exactly when both `R` and
`c₀ |Rm|` are at most `r⁻²`. -/
theorem le_curvatureScale_iff {r : ENNReal} :
    r ≤ g.curvatureScale x ↔
      ENNReal.ofReal (g.scalarCurvature x) ≤ (r ^ 2)⁻¹ ∧
        ENNReal.ofReal (curvatureScaleConstant * g.riemannCurvatureNorm x) ≤ (r ^ 2)⁻¹ := by
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, ← ENNReal.inv_le_inv, inv_curvatureScale_sq,
    ENNReal.ofReal_mono.map_max, max_le_iff]

/-- **Strict comparison with a scale.** The curvature scale exceeds `r` exactly when both `R` and
`c₀ |Rm|` are below `r⁻²`. -/
theorem lt_curvatureScale_iff {r : ENNReal} :
    r < g.curvatureScale x ↔
      ENNReal.ofReal (g.scalarCurvature x) < (r ^ 2)⁻¹ ∧
        ENNReal.ofReal (curvatureScaleConstant * g.riemannCurvatureNorm x) < (r ^ 2)⁻¹ := by
  rw [← ENNReal.pow_lt_pow_left_iff two_ne_zero, ← ENNReal.inv_lt_inv, inv_curvatureScale_sq,
    ENNReal.ofReal_mono.map_max, max_lt_iff]

/-- **Lower comparison with the curvature norm.** `ρ⁻² ≤ n² |Rm|` in dimension `n`. -/
theorem inv_curvatureScale_sq_le :
    (g.curvatureScale x ^ 2)⁻¹ ≤
      ENNReal.ofReal (finrank ℝ E ^ 2 * g.riemannCurvatureNorm x) := by
  have hR := g.abs_scalarCurvature_le_finrank_sq_mul_riemannCurvatureNorm x
  have hRm := g.riemannCurvatureNorm_nonneg x
  rw [inv_curvatureScale_sq]
  refine ENNReal.ofReal_le_ofReal (max_le ((le_abs_self _).trans hR) ?_)
  rcases (finrank ℝ E).eq_zero_or_pos with hn | hn
  · have hzero : g.riemannCurvatureNorm x = 0 :=
      g.riemannCurvatureNorm_eq_zero_of_finrank_le_one x (by omega)
    simp [hzero]
  · have hn' : (1 : ℝ) ≤ finrank ℝ E ^ 2 := one_le_pow₀ (by exact_mod_cast hn)
    have hc : curvatureScaleConstant ≤ 1 := by rw [curvatureScaleConstant_eq]; norm_num
    nlinarith

/-- Where `c₀ |Rm| ≤ R`, the curvature scale is the scalar curvature scale `R^(-1/2)`. -/
theorem curvatureScale_eq_rpow_scalarCurvature_of_le
    (h : curvatureScaleConstant * g.riemannCurvatureNorm x ≤ g.scalarCurvature x) :
    g.curvatureScale x = (ENNReal.ofReal (g.scalarCurvature x))⁻¹ ^ (2⁻¹ : ℝ) := by
  rw [curvatureScale_eq, max_eq_left h]

/-- In dimension three, at a point whose sectional curvatures are at least `-R`, the curvature
scale is the scalar curvature scale `R^(-1/2)`. -/
theorem curvatureScale_eq_rpow_scalarCurvature (hd : finrank ℝ E = 3)
    (hsec : ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -g.scalarCurvature x ≤
        letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
        (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x u v) :
    g.curvatureScale x = (ENNReal.ofReal (g.scalarCurvature x))⁻¹ ^ (2⁻¹ : ℝ) :=
  g.curvatureScale_eq_rpow_scalarCurvature_of_le x
    (g.curvatureScaleConstant_mul_riemannCurvatureNorm_le_scalarCurvature x hd hsec)

/-- **Scaling of the curvature scale.** Multiplying a metric by a constant `c > 0` multiplies its
curvature scale by `√c`; parabolic rescaling by `λ` multiplies `ρ` by `λ`. -/
@[simp]
theorem curvatureScale_rescale_const {c : ℝ} (hc : 0 < c) :
    (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).curvatureScale x =
      ENNReal.ofReal (Real.sqrt c) * g.curvatureScale x := by
  set m := max (g.scalarCurvature x) (curvatureScaleConstant * g.riemannCurvatureNorm x)
  have hmax : max ((g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).scalarCurvature x)
      (curvatureScaleConstant *
        (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).riemannCurvatureNorm x) =
      c⁻¹ * m := by
    rw [scalarCurvature_rescale_const, riemannCurvatureNorm_rescale_const, mul_left_comm,
      mul_max_of_nonneg _ _ (inv_nonneg.2 hc.le)]
  rw [curvatureScale_eq, curvatureScale_eq, hmax, ENNReal.ofReal_inv_mul_inv_rpow_inv_two hc]

/-- **Invariance of the curvature scale under local isometries.** For a smooth map `f` whose
differential is invertible at every point, the curvature scale of `f^* g` at `x` is the curvature
scale of `g` at `f x`. -/
theorem curvatureScale_pullback_of_isInvertible
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
    (g : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _)) {f : M → N}
    (hf : ContMDiff I J (∞ + 1) f) (hinv : ∀ x, (mfderiv I J f x).IsInvertible) (x : M) :
    (g.pullback f hf fun y ↦ (hinv y).injective).curvatureScale x =
      g.curvatureScale (f x) := by
  rw [curvatureScale_def, curvatureScale_def, scalarCurvature_pullback_of_isInvertible g hf hinv,
    riemannCurvatureNorm_pullback_of_isInvertible g hf hinv]

/-- The curvature scale of a smooth metric is continuous as a function to `ENNReal`. -/
theorem continuous_curvatureScale : Continuous g.curvatureScale := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hRm : g.riemannCurvatureNorm =
      (CovariantDerivative.leviCivitaConnection I M).riemannCurvatureNorm :=
    funext g.riemannCurvatureNorm_def
  have h : g.curvatureScale = fun x ↦ (ENNReal.ofReal (max (g.scalarCurvature x)
      (curvatureScaleConstant * g.riemannCurvatureNorm x)))⁻¹ ^ (2⁻¹ : ℝ) :=
    funext (g.curvatureScale_eq)
  rw [h, hRm]
  exact ENNReal.continuous_rpow_const.comp (continuous_inv.comp
    (ENNReal.continuous_ofReal.comp (g.continuous_scalarCurvature.max (continuous_const.mul
      (CovariantDerivative.leviCivitaConnection I M).continuous_riemannCurvatureNorm))))

end Bundle.ContMDiffRiemannianMetric
