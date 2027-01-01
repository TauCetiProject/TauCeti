/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Norm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.MaximumPrinciple
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Bochner
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.HilbertSchmidt

/-!
# Kato's inequality for the rough Laplacian

For a smooth section `σ` and `ε > 0`, the smooth positive function
`r = sqrt (|σ|² + ε)` satisfies

`Δ r ≥ -⟪∇*∇σ, σ⟫ / r`.

This is the regularized form of Kato's inequality for the nonnegative rough Laplacian
`∇*∇ = -tr ∇²` and the scalar Laplace--Beltrami operator `Δ = div grad`.
The statement includes zeros of the section. In particular the regularized norm of a
rough-harmonic section is subharmonic. No differentiability of `|σ|` at its zeros is asserted.

The same inequality holds for a section `A` of `Hom(TM, V)`, measured by the pointwise
Hilbert–Schmidt pairing (`neg_hilbertSchmidtInner_roughLaplacian_div_sqrt_le`). It is stated
separately because the fibres of that bundle carry the operator norm, which is not smooth, so the
bundle is not a Riemannian bundle. For `V = TM` it applies to the skew endomorphism of a two-form
(`TauCeti.SmoothForm.neg_alternatingFormInner_roughLaplacian_div_sqrt_le`).

The norm-square Bochner identity also reads `⟪∇*∇σ, σ⟫ = -Δ |σ|² / 2 + |∇σ|²`, with the
Hilbert–Schmidt norm of `∇σ` (`CovariantDerivative.IsMetricCompatible.inner_roughLaplacian_self`).

The proof combines the native norm-square Bochner identity with the scalar Laplacian product
rule and the gradient estimate in `CovariantDerivative.IsMetricCompatible`.

## References

* P. Petersen, *Riemannian Geometry*, 3rd ed., Chapter 9.
* [frenzymath/PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
* [frenzymath/lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions).
-/

public section

open Bundle
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace CovariantDerivative.IsMetricCompatible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {σ : Π x : M, V x}

/-- **The rough Laplacian paired with the section.** For a metric connection `∇` and a smooth
section `σ`, `⟪∇*∇σ, σ⟫ = -Δ |σ|² / 2 + |∇σ|²`, where `|∇σ|²` is the Hilbert–Schmidt norm
`CovariantDerivative.innerCovariantDerivative`. -/
theorem inner_roughLaplacian_self (hcov : cov.IsMetricCompatible) (hσ : CMDiff ∞ (T% σ)) (x : M) :
    ⟪cov.roughLaplacian (leviCivitaConnection I M) σ x, σ x⟫ =
      -TauCeti.Manifold.laplaceBeltrami I (fun y ↦ ‖σ y‖ ^ 2) x / 2 +
        cov.innerCovariantDerivative σ σ x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [hcov.laplaceBeltrami_norm_sq hσ x b, cov.innerCovariantDerivative_eq_sum σ σ x b]
  simp only [real_inner_self_eq_norm_sq]
  ring

/-- The Laplacian of the positive regularization of the norm of a section, expressed through
the covariant derivative energy and its rough Laplacian. -/
theorem laplaceBeltrami_sqrt_norm_sq_add (hcov : cov.IsMetricCompatible)
    (hσ : CMDiff ∞ (T% σ)) {ε : ℝ} (hε : 0 < ε) (x : M) :
    TauCeti.Manifold.laplaceBeltrami I (fun y ↦ Real.sqrt (‖σ y‖ ^ 2 + ε)) x =
      (cov.innerCovariantDerivative σ σ x -
        ⟪cov.roughLaplacian (leviCivitaConnection I M) σ x, σ x⟫ -
          ‖TauCeti.Manifold.mgradient I (fun y ↦ Real.sqrt (‖σ y‖ ^ 2 + ε)) x‖ ^ 2) /
        Real.sqrt (‖σ x‖ ^ 2 + ε) := by
  let r := fun y ↦ Real.sqrt (‖σ y‖ ^ 2 + ε)
  have hq : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ ‖σ y‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using (hσ.inner_bundle hσ).of_le (by simp)
  have hqε : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ ‖σ y‖ ^ 2 + ε) := by
    simpa only [Pi.add_def] using hq.add (contMDiff_const (c := ε))
  have hr : ContMDiff I 𝓘(ℝ) 2 r := hqε.sqrt (fun y ↦ ne_of_gt (by positivity))
  have hsq : r * r = (fun y ↦ ‖σ y‖ ^ 2) + (fun _ ↦ ε) := by
    funext y
    exact Real.mul_self_sqrt (by positivity)
  have henergy : (∑ i, ‖cov σ x (stdOrthonormalBasis ℝ (TangentSpace I x) i)‖ ^ 2) =
      cov.innerCovariantDerivative σ σ x := by
    simpa only [real_inner_self_eq_norm_sq] using
      (cov.innerCovariantDerivative_eq_sum σ σ x (stdOrthonormalBasis ℝ _)).symm
  have hprod := TauCeti.Manifold.laplaceBeltrami_mul I hr hr x
  rw [hsq, TauCeti.Manifold.laplaceBeltrami_add I hq contMDiff_const,
    TauCeti.Manifold.laplaceBeltrami_const, add_zero,
    hcov.laplaceBeltrami_norm_sq hσ x (stdOrthonormalBasis ℝ _),
    henergy] at hprod
  rw [real_inner_self_eq_norm_sq] at hprod
  apply (eq_div_iff (ne_of_gt (Real.sqrt_pos.2 (by positivity)))).2
  -- Fold the local abbreviation `r` in both factors to match the product identity `hprod`.
  change TauCeti.Manifold.laplaceBeltrami I r x * r x = _
  linarith

/-- **Regularized Kato inequality.** The scalar Laplacian of `sqrt (|σ|² + ε)` is bounded below
by `-⟪∇*∇σ, σ⟫ / sqrt (|σ|² + ε)`, also at zeros of the section. -/
theorem neg_inner_roughLaplacian_div_sqrt_le (hcov : cov.IsMetricCompatible)
    (hσ : CMDiff ∞ (T% σ)) {ε : ℝ} (hε : 0 < ε) (x : M) :
    -⟪cov.roughLaplacian (leviCivitaConnection I M) σ x, σ x⟫ /
        Real.sqrt (‖σ x‖ ^ 2 + ε) ≤
      TauCeti.Manifold.laplaceBeltrami I (fun y ↦ Real.sqrt (‖σ y‖ ^ 2 + ε)) x := by
  rw [hcov.laplaceBeltrami_sqrt_norm_sq_add hσ hε]
  apply (div_le_div_iff_of_pos_right (Real.sqrt_pos.2 (by positivity))).2
  have hgrad := hcov.norm_sq_mgradient_sqrt_norm_sq_add_le
    (hσ.mdifferentiable (by simp) x) hε
  linarith

/-- The regularized norm of a rough-harmonic section is subharmonic. It suffices that the
rough Laplacian paired with the section is nonpositive at the point in question. -/
theorem laplaceBeltrami_sqrt_norm_sq_add_nonneg (hcov : cov.IsMetricCompatible)
    (hσ : CMDiff ∞ (T% σ)) {ε : ℝ} (hε : 0 < ε) (x : M)
    (h : ⟪cov.roughLaplacian (leviCivitaConnection I M) σ x, σ x⟫ ≤ 0) :
    0 ≤ TauCeti.Manifold.laplaceBeltrami I (fun y ↦ Real.sqrt (‖σ y‖ ^ 2 + ε)) x := by
  exact (div_nonneg (neg_nonneg.2 h) (Real.sqrt_nonneg _)).trans
    (hcov.neg_inner_roughLaplacian_div_sqrt_le hσ hε x)

/-! ### Sections of `Hom(TM, V)` with the Hilbert–Schmidt norm -/

section HilbertSchmidt

variable {A : Π x : M, TangentSpace I x →L[ℝ] V x}

omit [T2Space M] [ContMDiffCovariantDerivative cov ∞] in
/-- **The gradient of the regularized Hilbert–Schmidt norm.** For a smooth section `A` of
`Hom(TM, V)` and an orthonormal basis `eᵢ` of the tangent space at `x`,
`‖grad √(|A|² + ε)‖² ≤ ∑ᵢ |∇_{eᵢ} A|²` for the Hilbert–Schmidt norm. -/
theorem norm_sq_mgradient_sqrt_hilbertSchmidtInner_add_le (hcov : cov.IsMetricCompatible)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun z ↦ TangentSpace I z →L[ℝ] V z) y (A y)))
    {ε : ℝ} (hε : 0 < ε) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ‖TauCeti.Manifold.mgradient I
        (fun y ↦ √((A y).hilbertSchmidtInner (A y) + ε)) x‖ ^ 2 ≤
      ∑ i, ((leviCivitaConnection I M).hom cov A x (b i)).hilbertSchmidtInner
        ((leviCivitaConnection I M).hom cov A x (b i)) := by
  have hcovT := CovariantDerivative.isMetricCompatible_leviCivitaConnection I (M := M)
  have hA' := hA.mdifferentiableAt (n := ∞) (by simp) (x := x)
  have hN := (hA.hilbertSchmidtInner_bundle hA).mdifferentiableAt (by simp) (x := x)
  set D := (leviCivitaConnection I M).hom cov A x
  have hNpos : 0 < (A x).hilbertSchmidtInner (A x) + ε := by
    linarith [(A x).hilbertSchmidtInner_self_nonneg]
  have hNε : MDiffAt (fun y ↦ (A y).hilbertSchmidtInner (A y) + ε) x := by
    simpa only [Pi.add_def] using hN.add (mdifferentiableAt_const (c := ε))
  have hd (v : TangentSpace I x) :
      mvfderiv I (fun y ↦ √((A y).hilbertSchmidtInner (A y) + ε)) x v =
        (D v).hilbertSchmidtInner (A x) / √((A x).hilbertSchmidtInner (A x) + ε) := by
    -- The scalar chain rule takes a composition; this equation expands only `Function.comp`.
    rw [show (fun y ↦ √((A y).hilbertSchmidtInner (A y) + ε)) =
        Real.sqrt ∘ (fun y ↦ (A y).hilbertSchmidtInner (A y) + ε) from rfl,
      TauCeti.mvfderiv_scalar_comp hNε
        (Real.hasDerivAt_sqrt hNpos.ne').differentiableAt]
    simp only [smul_apply, smul_eq_mul, (Real.hasDerivAt_sqrt hNpos.ne').deriv,
      TauCeti.mvfderiv_add_const]
    rw [mvfderiv_hilbertSchmidtInner hcovT hcov hA' hA',
      ContinuousLinearMap.hilbertSchmidtInner_comm (A x) (D v)]
    field_simp
    ring
  rw [← b.sum_sq_inner_left]
  simp only [TauCeti.Manifold.inner_mgradient, hd]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [div_pow, Real.sq_sqrt hNpos.le, div_le_iff₀ hNpos]
  have h := (D (b i)).sq_hilbertSchmidtInner_le (A x)
  nlinarith [mul_nonneg (D (b i)).hilbertSchmidtInner_self_nonneg hε.le]

/-- **Regularized Kato inequality for the Hilbert–Schmidt norm.** For a metric connection `∇` on
`V`, a smooth section `A` of `Hom(TM, V)` and `ε > 0`,
`-⟪∇*∇A, A⟫ / √(|A|² + ε) ≤ Δ √(|A|² + ε)` for the Hilbert–Schmidt pairing, also at the zeros of
`A`. The rough Laplacian is that of the connection on `Hom(TM, V)` induced by the Levi-Civita
connection and `∇`. -/
theorem neg_hilbertSchmidtInner_roughLaplacian_div_sqrt_le (hcov : cov.IsMetricCompatible)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun z ↦ TangentSpace I z →L[ℝ] V z) y (A y)))
    {ε : ℝ} (hε : 0 < ε) (x : M) :
    -(((leviCivitaConnection I M).hom cov).roughLaplacian (leviCivitaConnection I M) A
        x).hilbertSchmidtInner (A x) / √((A x).hilbertSchmidtInner (A x) + ε) ≤
      TauCeti.Manifold.laplaceBeltrami I
        (fun y ↦ √((A y).hilbertSchmidtInner (A y) + ε)) x := by
  let r := fun y ↦ √((A y).hilbertSchmidtInner (A y) + ε)
  have hpos (y : M) : 0 < (A y).hilbertSchmidtInner (A y) + ε := by
    linarith [(A y).hilbertSchmidtInner_self_nonneg]
  have hq : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (A y).hilbertSchmidtInner (A y)) :=
    (hA.hilbertSchmidtInner_bundle hA).of_le (by simp)
  have hqε : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (A y).hilbertSchmidtInner (A y) + ε) := by
    simpa only [Pi.add_def] using hq.add (contMDiff_const (c := ε))
  have hr : ContMDiff I 𝓘(ℝ) 2 r := hqε.sqrt fun y ↦ (hpos y).ne'
  have hsq : r * r = (fun y ↦ (A y).hilbertSchmidtInner (A y)) + (fun _ ↦ ε) := by
    funext y
    exact Real.mul_self_sqrt (hpos y).le
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hgrad := hcov.norm_sq_mgradient_sqrt_hilbertSchmidtInner_add_le hA hε x b
  have hprod := TauCeti.Manifold.laplaceBeltrami_mul I hr hr x
  rw [hsq, TauCeti.Manifold.laplaceBeltrami_add I hq contMDiff_const,
    TauCeti.Manifold.laplaceBeltrami_const, add_zero,
    hcov.laplaceBeltrami_hilbertSchmidtInner_self hA x b, real_inner_self_eq_norm_sq] at hprod
  rw [div_le_iff₀ (Real.sqrt_pos.2 (hpos x))]
  -- Fold the local abbreviation `r` in both factors to match the product identity `hprod`.
  change _ ≤ TauCeti.Manifold.laplaceBeltrami I r x * r x
  linarith

end HilbertSchmidt

end CovariantDerivative.IsMetricCompatible
