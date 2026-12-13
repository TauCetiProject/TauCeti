/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Norm.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Scaling
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Distance

/-!
# Parabolic rescaling of a metric family

A positive factor `Q` multiplies the metric by `Q` and replaces the time parameter
`s` by `t₀ + s / Q`. The rescaled pairing is multiplied by `Q`, and terminal
distances by its square root. The Ricci tensor is unchanged, and scalar and
sectional curvatures are divided by `Q`.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 6–7.
* [frenzymath/lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions)
* [frenzymath/PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Manifold TauCeti.WithMetric
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}

/-- The rescaled metric family `g_Q(s) = Q g(t₀ + s / Q)`. -/
def parabolicRescale (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (t₀ : ℝ) {Q : ℝ} (hQ : 0 < Q) (s : ℝ) :
    ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
  (g (t₀ + s / Q)).rescale (fun _ ↦ Q) contMDiff_const (fun _ ↦ hQ)

/-- Each time slice of the parabolic rescaling is a constant rescaling of the
corresponding original slice. -/
theorem parabolicRescale_def (t₀ : ℝ) {Q : ℝ} (hQ : 0 < Q) (s : ℝ) :
    parabolicRescale g t₀ hQ s =
      (g (t₀ + s / Q)).rescale (fun _ ↦ Q) contMDiff_const (fun _ ↦ hQ) := by
  rw [parabolicRescale]

/-- The rescaled metric pairing is the original pairing at the corresponding time times `Q`. -/
@[simp] theorem parabolicRescale_inner (t₀ : ℝ) {Q : ℝ} (hQ : 0 < Q) (s : ℝ)
    (x : M) (v w : TangentSpace I x) :
    (parabolicRescale g t₀ hQ s).inner x v w = Q * (g (t₀ + s / Q)).inner x v w := by
  rw [parabolicRescale_def, ContMDiffRiemannianMetric.rescale_inner]

variable [FiniteDimensional ℝ E]

/-- At time zero, parabolic rescaling multiplies intrinsic distances at the original
terminal time by the square root of the rescaling factor. -/
theorem riemannianEDist_parabolicRescale_zero (t₀ : ℝ) {Q : ℝ} (hQ : 0 < Q) (x y : M) :
    riemannianEDist I (toWithMetric (parabolicRescale g t₀ hQ 0) x)
        (toWithMetric (parabolicRescale g t₀ hQ 0) y) =
      ENNReal.ofReal (Real.sqrt Q) *
        riemannianEDist I (toWithMetric (g t₀) x) (toWithMetric (g t₀) y) := by
  rw [parabolicRescale_def, zero_div, add_zero, ← (g t₀).rescale_const_sqrt_sq hQ,
    (g t₀).riemannianEDist_rescale_const_sq (Real.sqrt_pos.mpr hQ)]

variable [T2Space M]

/-- The Ricci tensor of the rescaled slice equals the Ricci tensor at the corresponding
original time. -/
theorem ricciTensor_leviCivitaConnection_parabolicRescale (t₀ : ℝ) {Q : ℝ}
    (hQ : 0 < Q) (s : ℝ) (x : M) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) :=
        ⟨(parabolicRescale g t₀ hQ s).toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x) =
    (letI : RiemannianBundle (TangentSpace I : M → Type _) :=
        ⟨(g (t₀ + s / Q)).toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x) := by
  refine (congrArg (fun m : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _) ↦
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨m.toRiemannianMetric⟩
    (CovariantDerivative.leviCivitaConnection I M).ricciTensor x)
    (parabolicRescale_def (g := g) t₀ hQ s)).trans ?_
  exact (g (t₀ + s / Q)).ricciTensor_leviCivitaConnection_rescale_const hQ x

/-- The sectional curvature of the rescaled slice is the sectional curvature at the
corresponding original time divided by `Q`. -/
theorem sectionalCurvature_leviCivitaConnection_parabolicRescale (t₀ : ℝ) {Q : ℝ}
    (hQ : 0 < Q) (s : ℝ) (x : M) (u v : TangentSpace I x) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) :=
        ⟨(parabolicRescale g t₀ hQ s).toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x u v) =
    Q⁻¹ * (letI : RiemannianBundle (TangentSpace I : M → Type _) :=
        ⟨(g (t₀ + s / Q)).toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x u v) := by
  refine (congrArg (fun m : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _) ↦
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨m.toRiemannianMetric⟩
    (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x u v)
    (parabolicRescale_def (g := g) t₀ hQ s)).trans ?_
  exact (g (t₀ + s / Q)).sectionalCurvature_leviCivitaConnection_rescale_const hQ x u v

/-- Scalar curvature of the rescaled family is divided by the scaling factor. -/
@[simp] theorem scalarCurvature_parabolicRescale (t₀ : ℝ) {Q : ℝ} (hQ : 0 < Q)
    (s : ℝ) (x : M) :
    (parabolicRescale g t₀ hQ s).scalarCurvature x =
      Q⁻¹ * (g (t₀ + s / Q)).scalarCurvature x := by
  rw [parabolicRescale_def, ContMDiffRiemannianMetric.scalarCurvature_rescale_const]

/-- The full curvature norm of the rescaled family is divided by the scaling factor. -/
@[simp] theorem riemannCurvatureNorm_parabolicRescale (t₀ : ℝ) {Q : ℝ} (hQ : 0 < Q)
    (s : ℝ) (x : M) :
    (parabolicRescale g t₀ hQ s).riemannCurvatureNorm x =
      Q⁻¹ * (g (t₀ + s / Q)).riemannCurvatureNorm x := by
  rw [parabolicRescale_def, ContMDiffRiemannianMetric.riemannCurvatureNorm_rescale_const _ hQ]

/-- A terminal scalar bound `C / d²` at a point of finite terminal distance `d ≥ R`
gives a rescaled curvature norm bound `C / b²` at rescaled terminal distance at least `b > 0`,
provided `√Q * R ≤ b` and the original curvature norm is bounded by the terminal scalar value. -/
theorem riemannCurvatureNorm_parabolicRescale_le_of_scalarCurvature_mul_sq_le
    {t₀ : ℝ} {p : M} {Q b C R s : ℝ} {x : M} (hQ : 0 < Q) (hb : 0 < b)
    (hscale : Real.sqrt Q * R ≤ b)
    (hdecay : R ≤
      (riemannianEDist I (toWithMetric (g t₀) p) (toWithMetric (g t₀) x)).toReal →
      (g t₀).scalarCurvature x *
        (riemannianEDist I (toWithMetric (g t₀) p) (toWithMetric (g t₀) x)).toReal ^ 2 ≤ C)
    (hbound : (g (t₀ + s / Q)).riemannCurvatureNorm x ≤ (g t₀).scalarCurvature x)
    (hx : b ≤ (riemannianEDist I (toWithMetric (parabolicRescale g t₀ hQ 0) p)
      (toWithMetric (parabolicRescale g t₀ hQ 0) x)).toReal) :
    (parabolicRescale g t₀ hQ s).riemannCurvatureNorm x ≤ C / b ^ 2 := by
  let d := (riemannianEDist I (toWithMetric (g t₀) p) (toWithMetric (g t₀) x)).toReal
  have hsqrt := Real.sqrt_pos.mpr hQ
  have hbd : b ≤ Real.sqrt Q * d := by
    simpa only [riemannianEDist_parabolicRescale_zero, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hsqrt.le, d] using hx
  have hRd : R ≤ d := le_of_mul_le_mul_left (hscale.trans hbd) hsqrt
  have hb2 : b ^ 2 ≤ Q * d ^ 2 := by
    simpa only [mul_pow, Real.sq_sqrt hQ.le] using pow_le_pow_left₀ hb.le hbd 2
  have hmul : (Q⁻¹ * (g t₀).scalarCurvature x) * b ^ 2 ≤ C := by
    have hscal : 0 ≤ (g t₀).scalarCurvature x :=
      ((g (t₀ + s / Q)).riemannCurvatureNorm_nonneg x).trans hbound
    calc
      _ ≤ (Q⁻¹ * (g t₀).scalarCurvature x) * (Q * d ^ 2) :=
        mul_le_mul_of_nonneg_left hb2 (mul_nonneg (inv_nonneg.mpr hQ.le) hscal)
      _ = (g t₀).scalarCurvature x * d ^ 2 := by field_simp
      _ ≤ C := hdecay hRd
  rw [riemannCurvatureNorm_parabolicRescale]
  exact (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hQ.le)).trans
    ((le_div_iff₀ (sq_pos_of_pos hb)).2 hmul)

end TauCeti.Manifold
