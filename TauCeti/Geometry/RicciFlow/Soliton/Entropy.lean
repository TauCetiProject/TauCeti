/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.LaplacianEvolution
public import TauCeti.Geometry.RicciFlow.GradientEvolution
public import TauCeti.Geometry.RicciFlow.Soliton.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Bilinear
import TauCeti.Data.Matrix.EntrySum
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Family
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Family
import TauCeti.Geometry.RicciFlow.Scalar.Evolution

/-!
# Pointwise entropy and gradient Ricci solitons

Along Ricci flow with a smooth conjugate-heat potential, the entropy factor
`W = τ (2 Δf - |grad f|² + R) + f - dim M` satisfies a pointwise identity for
`∂ₜ W + Δ W - 2 dW(∇f)` at nonzero time. The identity gives twice `τ = -t`
times the sum of squared coefficients of `Ric + Hess f - g / (2τ)` in any
orthonormal basis at that time. Vanishing of the evolution expression on the slice yields
the gradient soliton equation, with a positive soliton constant when `t < 0`.
Local vanishing of the entropy factor in time at each point implies this criterion.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 9.32 and Lemma 9.33.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Perelman's entropy factor for the potential `f` and backward time `τ`. -/
def entropyFactor
    (r : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (τ : ℝ) (f : M → ℝ) (x : M) : ℝ :=
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨r.toRiemannianMetric⟩
  τ * (2 * laplaceBeltrami I f x - r.gradientNormSq f x + r.scalarCurvature x) +
    f x - (Module.finrank ℝ E : ℝ)

/-- The entropy factor is the backward-time weighted sum of the Laplacian, gradient energy
and scalar curvature terms, plus the potential minus the dimension. -/
theorem entropyFactor_def
    (r : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (τ : ℝ) (f : M → ℝ) (x : M) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨r.toRiemannianMetric⟩
    r.entropyFactor τ f x =
      τ * (2 * laplaceBeltrami I f x - r.gradientNormSq f x + r.scalarCurvature x) +
        f x - (Module.finrank ℝ E : ℝ) := by
  simp only [entropyFactor]

/-- A `C^(n+2)` potential has a `C^n` spatial entropy factor. -/
theorem contMDiff_entropyFactor {n : ℕ∞}
    (r : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (τ : ℝ) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ((n : ℕ∞ω) + 2) f) :
    ContMDiff I 𝓘(ℝ) n (r.entropyFactor τ f) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨r.toRiemannianMetric⟩
  have h₂ : (n : ℕ∞ω) + 2 ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : n + 2 ≤ ⊤)
  have h₁₂ : (n : ℕ∞ω) + 1 ≤ n + 2 :=
    add_le_add_right (by norm_num : (1 : ℕ∞ω) ≤ 2) _
  have h₁ : (n : ℕ∞ω) + 1 ≤ ∞ := h₁₂.trans h₂
  have hL := contMDiff_laplaceBeltrami (m := ∞) (k := ∞) h₂ h₁ hf
  have hN := r.contMDiff_gradientNormSq (n := n) (hf.of_le h₁₂)
  have hR : ContMDiff I 𝓘(ℝ) n r.scalarCurvature :=
    r.contMDiff_scalarCurvature.of_le (WithTop.coe_le_coe.mpr le_top)
  have hF := hf.of_le (le_add_of_nonneg_right (by norm_num : (0 : ℕ∞ω) ≤ 2))
  have heq : r.entropyFactor τ f = fun x ↦
      τ * (2 * laplaceBeltrami I f x - r.gradientNormSq f x + r.scalarCurvature x) +
        f x - (Module.finrank ℝ E : ℝ) := funext (r.entropyFactor_def τ f)
  rw [heq]
  exact ((contMDiff_const.mul (((contMDiff_const.mul hL).sub hN).add hR)).add hF).sub
    contMDiff_const

/-- Adding a constant to the potential increases the entropy factor by that constant. -/
@[simp]
theorem entropyFactor_add_const
    (r : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (τ : ℝ) (f : M → ℝ) (c : ℝ) (x : M) :
    r.entropyFactor τ (fun y ↦ f y + c) x = r.entropyFactor τ f x + c := by
  simp only [entropyFactor, ModelWithCorners.laplaceBeltrami_add_const, gradientNormSq_add_const]
  ring

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- The time derivative of the entropy factor at backward time `-t`, expressed in terms
of derivatives of its four scalar components. -/
theorem hasDerivAt_entropyFactor
    (r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {f : ℝ → M → ℝ} {t : ℝ} (x : M) {tₗ tₙ tᵣ t_f : ℝ}
    (hL : HasDerivAt (fun s ↦
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r s).toRiemannianMetric⟩
      laplaceBeltrami I (f s) x) tₗ t)
    (hN : HasDerivAt (fun s ↦ (r s).gradientNormSq (f s) x) tₙ t)
    (hR : HasDerivAt (fun s ↦ (r s).scalarCurvature x) tᵣ t)
    (hf : HasDerivAt (fun s ↦ f s x) t_f t) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
    HasDerivAt (fun s ↦ (r s).entropyFactor (-s) (f s) x)
      (-(2 * laplaceBeltrami I (f t) x - (r t).gradientNormSq (f t) x +
        (r t).scalarCurvature x) + -t * (2 * tₗ - tₙ + tᵣ) + t_f) t := by
  have hd := ((((hasDerivAt_id t).neg).mul (((hL.const_mul 2).sub hN).add hR)).add
    hf).sub_const (Module.finrank ℝ E : ℝ)
  refine (hd.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · rw [ContMDiffRiemannianMetric.entropyFactor_def]
    -- The function operations evaluate pointwise and both sides install the metric at `s`.
    rfl
  · simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, id_eq, neg_one_mul]

/-- The quantity `∂ₜ W + ΔW - 2 dW(∇f)` at `(t, x)`, where `W` is the entropy factor
of `r s` and `f s` at backward time `τ = -s`. The Laplacian and gradient use the metric
`r t`, and the drift uses the gradient of `f t`. -/
def entropyFactorEvolution
    (r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (f : ℝ → M → ℝ) (t : ℝ) (x : M) : ℝ :=
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
  deriv (fun s ↦ (r s).entropyFactor (-s) (f s) x) t +
    laplaceBeltrami I ((r t).entropyFactor (-t) (f t)) x -
    2 * mvfderiv I ((r t).entropyFactor (-t) (f t)) x (mgradient I (f t) x)

/-- The pointwise formula for the entropy factor evolution of a metric family. -/
theorem entropyFactorEvolution_def
    (r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (f : ℝ → M → ℝ) (t : ℝ) (x : M) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
    entropyFactorEvolution r f t x =
      deriv (fun s ↦ (r s).entropyFactor (-s) (f s) x) t +
        laplaceBeltrami I ((r t).entropyFactor (-t) (f t)) x -
        2 * mvfderiv I ((r t).entropyFactor (-t) (f t)) x (mgradient I (f t) x) := by
  simp only [entropyFactorEvolution]

end TauCeti.Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetricFamily I M 𝓘(ℝ) ℝ)
  {cov : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  [∀ s, CovariantDerivative.ContMDiffCovariantDerivative (cov s) ∞]
  (r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
  {f : ℝ → M → ℝ} {t : ℝ}

private theorem sum_ricciTensor_diag_eq_scalarCurvature
    (x : M) {ι : Type*} [Fintype ι]
    (b : let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
         OrthonormalBasis ι ℝ (TangentSpace I x))
    (hRic :
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
      (cov t).ricciTensor x = (leviCivitaConnection I M).ricciTensor x) :
    ∑ i, (cov t).ricciTensor x (b i) (b i) = (r t).scalarCurvature x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
  simp only [hRic]
  rw [← (leviCivitaConnection I M).scalarCurvature_eq_sum x b]
  exact ((r t).scalarCurvature_eq_scalarCurvature_leviCivitaConnection_of_apply_eq_inner
    ((r t).toNondegenerateMetric_apply) x).symm

private theorem entropyFactor_deriv_terms
    (hr : ∀ s, g.metric s = (r s).toNondegenerateMetric)
    (hcov : ∀ s, (g.metric s).IsLeviCivitaConnection (cov s))
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v) (-2 * (cov t).ricciTensor y u v) t)
    (x : M) (hf : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry f) (t, x))
    {ι : Type*} [Fintype ι]
    (b : let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
         OrthonormalBasis ι ℝ (TangentSpace I x)) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
    let a (y : M) := deriv (fun s ↦ f s y) t
    let v := mgradient I (f t) x
    let A : Matrix ι ι ℝ := fun i j ↦ (cov t).ricciTensor x (b i) (b j)
    let B : Matrix ι ι ℝ := fun i j ↦ hessian I (f t) x (b i) (b j)
    deriv (fun s ↦ (r s).entropyFactor (-s) (f s) x) t =
      -(2 * laplaceBeltrami I (f t) x - ‖v‖ ^ 2 + (r t).scalarCurvature x) +
        -t * (2 * (laplaceBeltrami I a x + 2 * ∑ i, ∑ j, A i j * B i j) -
          (2 * mvfderiv I a x v + 2 * (cov t).ricciTensor x v v) +
          (laplaceBeltrami I (r t).scalarCurvature x + 2 * ∑ i, ∑ j, A i j ^ 2)) + a x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
  have hg := g.apply_eq_inner_of_metric_eq (hr t)
  have hLt := g.hasDerivAt_laplaceBeltrami_of_ricciFlow (.of_forall hcov) hflow r (.of_forall hr) x
    (hf.of_le (by simp)) b
  have hNt := g.hasDerivAt_gradientNormSq_of_ricciFlow r x (.of_forall hr) (hflow x)
    (hf.of_le (by simp))
  have hRt := g.hasDerivAt_scalarCurvature_sum_of_ricciFlow r (.of_forall hr) (hcov t) hg hflow x b
  have h : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun s ↦ f s x) t :=
    hf.comp t (contMDiffAt_id.prodMk contMDiffAt_const)
  simpa only [ContMDiffRiemannianMetric.gradientNormSq_def] using
    (hasDerivAt_entropyFactor r x hLt hNt hRt
      (h.contDiffAt.differentiableAt (by simp)).hasDerivAt).deriv

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private theorem entropy_square_expansion
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {x : M} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (A B : Matrix ι ι ℝ) (c : ℝ) :
    ∑ i, ∑ j, (A i j + B i j - c * inner ℝ (b i) (b j)) ^ 2 =
      (∑ i, ∑ j, A i j ^ 2) + 2 * (∑ i, ∑ j, A i j * B i j) +
        (∑ i, ∑ j, B i j ^ 2) - 2 * c * ((∑ i, A i i) + ∑ i, B i i) +
        (Fintype.card ι : ℝ) * c ^ 2 := by
  classical
  simpa only [orthonormal_iff_ite.mp b.orthonormal, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using Matrix.sum_sq_add_sub_smul_one A B c

private theorem entropyFactor_components_contMDiff
    (hf : ∀ y, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry f) (t, y)) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
    ContMDiff I 𝓘(ℝ) ∞ (f t) ∧
      ContMDiff I 𝓘(ℝ) 2 (laplaceBeltrami I (f t)) ∧
      ContMDiff I 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I (f t) y‖ ^ 2) ∧
      ContMDiff I 𝓘(ℝ) 2 ((r t).scalarCurvature) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
  let _ : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  have hφ : ContMDiff I 𝓘(ℝ) ∞ (f t) := fun y ↦
    (hf y).comp y (contMDiffAt_const.prodMk contMDiffAt_id)
  have hL := contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) hφ
  have hN := contMDiff_norm_sq_mgradient (n := ∞) hφ
  exact ⟨hφ, hL.of_le (by simp), hN.of_le (by simp),
    (r t).contMDiff_scalarCurvature.of_le (by simp)⟩

private theorem entropyFactor_sum_smul (τ : ℝ) (a : M → ℝ) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
    (r t).entropyFactor τ a = fun y ↦
      ((2 * τ) • laplaceBeltrami I a + (-τ) • (fun z ↦ ‖mgradient I a z‖ ^ 2) +
        τ • (r t).scalarCurvature + a) y + -(Module.finrank ℝ E : ℝ) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
  funext y
  simp only [ContMDiffRiemannianMetric.entropyFactor_def,
    ContMDiffRiemannianMetric.gradientNormSq_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [T2Space M] in
private theorem entropyPotential_laplaceBeltrami_and_mvfderiv
    {a L N R : M → ℝ} (c : ℝ) (ha : ∀ y, a y = -L y + N y - R y + c)
    (hL : ContMDiff I 𝓘(ℝ) 2 L) (hN : ContMDiff I 𝓘(ℝ) 2 N)
    (hR : ContMDiff I 𝓘(ℝ) 2 R) (x : M) (v : TangentSpace I x) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
    laplaceBeltrami I a x =
        -laplaceBeltrami I L x + laplaceBeltrami I N x - laplaceBeltrami I R x ∧
      mvfderiv I a x v = -mvfderiv I L x v + mvfderiv I N x v - mvfderiv I R x v := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
  have heq : a = (fun y ↦ (-L + N - R) y + c) := by
    funext y
    simpa only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] using ha y
  have hL₁ := hL.mdifferentiableAt (x := x) (by simp)
  have hN₁ := hN.mdifferentiableAt (x := x) (by simp)
  have hR₁ := hR.mdifferentiableAt (x := x) (by simp)
  have hneg : ContMDiff I 𝓘(ℝ) 2 (-L) := hL.neg
  refine ⟨?_, ?_⟩
  · rw [heq, I.laplaceBeltrami_add_const, laplaceBeltrami_sub I (hneg.add hN) hR,
      laplaceBeltrami_add I hneg hN, laplaceBeltrami_neg I hL]
  · simp only [heq, mvfderiv_add_const, mvfderiv_sub (hL₁.neg.add hN₁) hR₁,
      mvfderiv_add hL₁.neg hN₁, mvfderiv_neg, sub_apply, add_apply, neg_apply]

private theorem entropyFactor_laplaceBeltrami_and_mvfderiv (τ : ℝ) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    (hL : let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
      ContMDiff I 𝓘(ℝ) 2 (laplaceBeltrami I φ))
    (hN : let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
      ContMDiff I 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I φ y‖ ^ 2))
    (hR : ContMDiff I 𝓘(ℝ) 2 (r t).scalarCurvature) (x : M) (v : TangentSpace I x) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
    let L := laplaceBeltrami I φ
    let N (y : M) := ‖mgradient I φ y‖ ^ 2
    let R := (r t).scalarCurvature
    let W := (r t).entropyFactor τ φ
    laplaceBeltrami I W x =
        2 * τ * laplaceBeltrami I L x - τ * laplaceBeltrami I N x +
          τ * laplaceBeltrami I R x + L x ∧
      mvfderiv I W x v =
        2 * τ * mvfderiv I L x v - τ * mvfderiv I N x v +
          τ * mvfderiv I R x v + mvfderiv I φ x v := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
  have hLs : ContMDiff I 𝓘(ℝ) 2 ((2 * τ) • laplaceBeltrami I φ) := contMDiff_const.mul hL
  have hNs : ContMDiff I 𝓘(ℝ) 2 ((-τ) • fun y ↦ ‖mgradient I φ y‖ ^ 2) := contMDiff_const.mul hN
  have hRs : ContMDiff I 𝓘(ℝ) 2 (τ • (r t).scalarCurvature) := contMDiff_const.mul hR
  have hLs' := hLs.mdifferentiableAt (x := x) (by simp)
  have hNs' := hNs.mdifferentiableAt (x := x) (by simp)
  have hRs' := hRs.mdifferentiableAt (x := x) (by simp)
  have hφ' := hφ.mdifferentiableAt (x := x) (by simp)
  dsimp only
  rw [entropyFactor_sum_smul r (t := t)]
  simp only [I.laplaceBeltrami_add_const, laplaceBeltrami_add I ((hLs.add hNs).add hRs) hφ,
    laplaceBeltrami_add I (hLs.add hNs) hRs, laplaceBeltrami_add I hLs hNs,
    laplaceBeltrami_smul I _ hL, laplaceBeltrami_smul I _ hN, laplaceBeltrami_smul I _ hR,
    mvfderiv_add_const, mvfderiv_add ((hLs'.add hNs').add hRs') hφ',
    mvfderiv_add (hLs'.add hNs') hRs', mvfderiv_add hLs' hNs',
    mvfderiv_const_smul_field, add_apply, smul_apply, smul_eq_mul, neg_mul, sub_eq_add_neg,
    and_self]

/-- Along Ricci flow with Levi-Civita connections, a smooth potential satisfying the conjugate-heat
potential equation at a nonzero time `t` has `∂ₜ W + ΔW - 2 dW(∇f)` equal to `2τ` times the
sum of squared coefficients of `Ric + Hess f - g / (2τ)` in any orthonormal basis, where
`τ = -t`. -/
theorem entropyFactorEvolution_eq_two_mul_neg_mul_sum_sq
    (hr : ∀ s, g.metric s = (r s).toNondegenerateMetric)
    (hcov : ∀ s, (g.metric s).IsLeviCivitaConnection (cov s))
    (ht : t ≠ 0)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v) (-2 * (cov t).ricciTensor y u v) t)
    (hf : ∀ y, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry f) (t, y))
    (hpde :
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
      ∀ y, deriv (fun s ↦ f s y) t =
        -laplaceBeltrami I (f t) y + ‖mgradient I (f t) y‖ ^ 2 - (r t).scalarCurvature y +
          (Module.finrank ℝ E : ℝ) / (2 * -t))
    (x : M) {ι : Type*} [Fintype ι]
    (b : let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
         OrthonormalBasis ι ℝ (TangentSpace I x)) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
    entropyFactorEvolution r f t x =
      2 * -t * ∑ i, ∑ j, ((cov t).ricciTensor x (b i) (b j) + hessian I (f t) x (b i) (b j) -
        (1 / (2 * -t)) * inner ℝ (b i) (b j)) ^ 2 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
  let τ := -t
  let n : ℝ := Module.finrank ℝ E
  let L := laplaceBeltrami I (f t)
  let N (y : M) := ‖mgradient I (f t) y‖ ^ 2
  let R := (r t).scalarCurvature
  let a (y : M) := deriv (fun s ↦ f s y) t
  let v := mgradient I (f t) x
  let A : Matrix ι ι ℝ := fun i j ↦ (cov t).ricciTensor x (b i) (b j)
  let B : Matrix ι ι ℝ := fun i j ↦ hessian I (f t) x (b i) (b j)
  have hRic := (hcov t).ricciTensor_eq_ricciTensor_leviCivitaConnection
    (g.metric_apply_eq_inner_of_apply_eq_inner (g.apply_eq_inner_of_metric_eq (hr t)))
  obtain ⟨hφ, hL, hN, hR⟩ := entropyFactor_components_contMDiff r hf
  -- Differentiate the potential equation and expand the entropy factor in the spatial variables.
  obtain ⟨hΔa, hda⟩ := entropyPotential_laplaceBeltrami_and_mvfderiv r (t := t)
    (n / (2 * τ)) hpde hL hN hR x v
  obtain ⟨hΔW, hdW⟩ :=
    entropyFactor_laplaceBeltrami_and_mvfderiv r (t := t) τ (hφ.of_le (by simp)) hL hN hR x v
  have hbochner : laplaceBeltrami I N x =
      2 * (∑ i, ∑ j, B i j ^ 2) + 2 * mvfderiv I L x v + 2 * (cov t).ricciTensor x v v := by
    rw [hRic]
    exact laplaceBeltrami_norm_sq_mgradient hφ x b
  have htime : deriv (fun s ↦ (r s).entropyFactor (-s) (f s) x) t =
      -(2 * L x - N x + R x) + τ * (2 * (laplaceBeltrami I a x + 2 * ∑ i, ∑ j, A i j * B i j) -
        (2 * mvfderiv I a x v + 2 * (cov t).ricciTensor x v v) +
        (laplaceBeltrami I R x + 2 * ∑ i, ∑ j, A i j ^ 2)) + a x :=
    g.entropyFactor_deriv_terms r hr hcov hflow x (hf x) b
  rw [entropyFactorEvolution_def]
  dsimp only
  rw [htime, hΔW, hdW]
  -- Contract the diagonal terms and combine the remaining terms as a tensor square.
  have hn : (Fintype.card ι : ℝ) = n := by
    dsimp only [n]
    exact_mod_cast b.toBasis.card_tangentSpace_eq_finrank_model
  have hv : mvfderiv I (f t) x (mgradient I (f t) x) = N x := by
    rw [← inner_mgradient, real_inner_self_eq_norm_sq]
  have hax : a x = -L x + N x - R x + n / (2 * τ) := hpde x
  rw [entropy_square_expansion b A B (1 / (2 * τ)),
    sum_ricciTensor_diag_eq_scalarCurvature r x b (hRic x),
    ← laplaceBeltrami_eq_sum_hessian I (f t) x b, hn, hΔa, hda, hbochner, hv, hax]
  have hτ : τ ≠ 0 := neg_ne_zero.mpr ht
  field_simp [hτ]
  ring

/-- At a nonzero time of a Ricci flow with a smooth conjugate-heat potential, vanishing of
`∂ₜ W + ΔW - 2 dW(∇f)` throughout the slice gives the gradient Ricci soliton equation with
constant `1 / (2τ)`, where `τ = -t`. -/
theorem satisfiesGradientRicciSolitonEquation_of_entropyFactorEvolution_eq_zero
    (hr : ∀ s, g.metric s = (r s).toNondegenerateMetric)
    (hcov : ∀ s, (g.metric s).IsLeviCivitaConnection (cov s))
    (ht : t ≠ 0)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v) (-2 * (cov t).ricciTensor y u v) t)
    (hf : ∀ y, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry f) (t, y))
    (hpde :
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
      ∀ y, deriv (fun s ↦ f s y) t =
        -laplaceBeltrami I (f t) y + ‖mgradient I (f t) y‖ ^ 2 - (r t).scalarCurvature y +
          (Module.finrank ℝ E : ℝ) / (2 * -t))
    (hzero : ∀ x, entropyFactorEvolution r f t x = 0) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
    SatisfiesGradientRicciSolitonEquation (I := I) (f t) (1 / (2 * -t)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
  apply satisfiesGradientRicciSolitonEquation_iff.mpr
  intro x u v
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have h := g.entropyFactorEvolution_eq_two_mul_neg_mul_sum_sq
    r hr hcov ht hflow hf hpde x b
  rw [hzero x] at h
  dsimp only at h
  have hsum := (mul_eq_zero.mp h.symm).resolve_left
    (mul_ne_zero (by norm_num) (neg_ne_zero.mpr ht))
  have hg := g.apply_eq_inner_of_metric_eq (hr t)
  have hRic := (hcov t).ricciTensor_eq_ricciTensor_leviCivitaConnection
    (g.metric_apply_eq_inner_of_apply_eq_inner hg) x
  let G : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := g.metric t x
  have hG (a d : TangentSpace I x) : G a d = inner ℝ a d :=
    g.metric_apply_eq_inner_of_apply_eq_inner hg x a d
  let D : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    ((cov t).ricciTensor x).toContinuousBilinearMap + I.hessianForm (f t) x -
      (1 / (2 * -t)) • G
  have hD (a d : TangentSpace I x) :
      D a d = (cov t).ricciTensor x a d + hessian I (f t) x a d -
        (1 / (2 * -t)) * inner ℝ a d := by
    simp only [D, sub_apply, add_apply, smul_apply, smul_eq_mul, hG,
      I.hessianForm_apply, LinearMap.toContinuousBilinearMap_apply]
  simp only [← hD] at hsum
  have hform : D = 0 := by
    apply (ContinuousLinearMap.bilinearHilbertSchmidtEnergy_eq_zero_iff D).mp
    simpa only [ContinuousLinearMap.bilinearHilbertSchmidtEnergy_eq_sum b b,
      Real.norm_eq_abs, sq_abs] using hsum
  have huv : D u v = 0 := by
    rw [hform, zero_apply, zero_apply]
  rw [hD, hRic] at huv
  exact sub_eq_zero.mp huv

/-- Local vanishing in time of the entropy factor at each point gives the gradient Ricci
soliton equation on the slice with constant `1 / (2τ)`, where `τ = -t`. -/
theorem satisfiesGradientRicciSolitonEquation_of_entropyFactor_eventually_eq_zero
    (hr : ∀ s, g.metric s = (r s).toNondegenerateMetric)
    (hcov : ∀ s, (g.metric s).IsLeviCivitaConnection (cov s))
    (ht : t ≠ 0)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v) (-2 * (cov t).ricciTensor y u v) t)
    (hf : ∀ y, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry f) (t, y))
    (hpde :
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
      ∀ y, deriv (fun s ↦ f s y) t =
        -laplaceBeltrami I (f t) y + ‖mgradient I (f t) y‖ ^ 2 - (r t).scalarCurvature y +
          (Module.finrank ℝ E : ℝ) / (2 * -t))
    (hzero : ∀ y, ∀ᶠ s in 𝓝 t, (r s).entropyFactor (-s) (f s) y = 0) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
    SatisfiesGradientRicciSolitonEquation (I := I) (f t) (1 / (2 * -t)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
  apply g.satisfiesGradientRicciSolitonEquation_of_entropyFactorEvolution_eq_zero
    r hr hcov ht hflow hf hpde
  intro x
  rw [entropyFactorEvolution_def]
  have htzero : (fun s ↦ (r s).entropyFactor (-s) (f s) x) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    hzero x
  have hspace : (r t).entropyFactor (-t) (f t) = fun _ ↦ 0 :=
    funext fun y ↦ (hzero y).self_of_nhds
  rw [htzero.deriv_eq, deriv_const, hspace, laplaceBeltrami_const, mvfderiv_const]
  simp only [zero_add, zero_apply, mul_zero, sub_zero]

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily
