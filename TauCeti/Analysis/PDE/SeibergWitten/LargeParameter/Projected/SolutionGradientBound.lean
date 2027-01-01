/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.TwoFormEquations
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeTwo
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Projected
import TauCeti.Analysis.InnerProductSpace.Comass
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.AntiSelfDual
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Divergence
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.GradientBound
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.RemainderDerivative
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.LeviCivita
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bound
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Bound
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism.Bound
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.DifferentialOperator
import TauCeti.LinearAlgebra.CliffordAlgebra.Hermitian.Basic

/-!
# Taubes's gradient bound for large-parameter solutions

Let `M` be a closed oriented Riemannian four-manifold with a coclosed self-dual two-form `ω₀` of
norm `√2`, such as the symplectic form for a compatible metric. Let `V` be a bundle of Clifford
modules over `M` with a metric Clifford connection `∇` and a parallel complex structure `J`, and let
`P` be the projection to the canonical line. Consider a positive spinor `χ` and a one-form `θ` with

`D' χ = 0`,   `dθ + ⋆dθ = (r / 4) (σ_χ - ω₀) + η`,

where `D'` is the Dirac operator of `∇' = ∇ + θ ⊗ J`, and write `φ = P χ` and `β = χ - P χ` for the
components of `χ`, and `∇ᴾ` for the connection which `∇'` induces on the image and the kernel of
`P`. Then

`|∇ᴾφ|² + r |∇ᴾβ|² ≤ C r w₊ + C`,   `w₊ = max (1 - |φ|²) 0`,

for `r` large, where `C` depends on the background and on bounds for `η`, `∇η` and `dd*η`, but not
on `r` or on the solution.

Where `|φ|` is close to `1`, the terms of size `r |∇ᴾφ|²` in the differentiated equations have a
sign, and `S = |∇ᴾφ|² + |∇ᴾβ|²` satisfies the coercive inequality `S ≤ (4 / r) Δ S + K (q / r)²`,
where `q ≥ 1` bounds `r |1 - |φ|²|`, `r |β|` and `|dθ|`. This is the inequality behind the
exponential decay of the gradient away from the zeros of `φ`.

The file `Projected/GradientBound.lean` proves these estimates for solutions of the vector equation
`∇'*∇'χ + (r / 4) (|χ|² - 1) χ + (r / 2) β + ϱ = 0`, given bounds on the background and on the
connection `∇'`. Since `∇'` depends on the solution, these have to be proved uniformly:

* `P` and its derivatives commute with `J`, so the derivatives of `P` for `∇'` are those for `∇`,
  and are bounded by compactness
  (`CovariantDerivative.exists_forall_norm_hom_addOneForm_smulRightOneForm_le`);
* the curvature of `∇'` is that of `∇` plus `dθ ⊗ J`, and `dθ` is of size `r`, by the curvature
  equation for its self-dual part and the coarse bound for its anti-self-dual part;
* the divergence of the curvature of `∇'` is that of `∇` up to `d*ζ` and `(r / 2) |χ| |∇'χ|`, for
  `ζ = η - (r / 4) ω₀`, by
  `TauCeti.SeibergWitten.norm_sum_derivCurvatureTensor_addOneForm_smulRightOneForm_le`, and
  `d*ζ = d*η` as `ω₀` is coclosed;
* the remainder `ϱ` satisfies `|ϱ| ≤ C |χ|` and `|∇'ϱ| ≤ C (|χ| + |∇'χ|)`, by
  `TauCeti.SeibergWitten.norm_covariantDerivative_le_of_eq_sum_sum`;
* `|χ|² ≤ 1 + C / r` and `|β|² ≤ (C / r) w₊ + C / r²`, by
  `TauCeti.SeibergWitten.exists_forall_coarse_bounds_of_diracOperator_eq_zero`.

## Main results

* The gradient bound, with constants independent of the solution:
`TauCeti.SeibergWitten.exists_forall_innerCovariantDerivative_add_mul_le_of_diracOperator_eq_zero`.
* `TauCeti.SeibergWitten.exists_forall_innerCovariantDerivative_add_le_mul_laplaceBeltrami_add`: the
  coercive inequality `S ≤ (4 / r) Δ S + K (q / r)²` for `S = |∇ᴾφ|² + |∇ᴾβ|²` near the vacuum.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module TauCeti.Manifold CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {J P : Π x : M, V x →L[ℝ] V x}
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]

local notation "∇ᵀ" => leviCivitaConnection I M

-- Compactness arguments need a continuous metric, which the smooth ones are.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-! ### First-order bounds at a solution -/

omit [CompactSpace M] in
/-- The codifferential of `ζ = η - (r / 4) ω₀` is at most `4 Λ`, if `ω₀` is coclosed and
`|∇η| ≤ Λ`. -/
private theorem abs_codifferential_sub_smul_le (oM : Manifold.Orientation I M (Fin (2 + 2)))
    {ω₀ η : SmoothForm I M ℝ 2}
    (hδ : SmoothForm.codifferential oM (show 1 + 1 + 2 = 2 + 2 from rfl) ω₀ = 0) (r : ℝ) {Λ : ℝ}
    {x : M} (hdη : ∀ u w v : TangentSpace I x, |(∇ᵀ).derivBilinearTensor
      (SmoothBundleForm.toBilinearSection η) x u w v| ≤ Λ * ‖u‖ * ‖w‖ * ‖v‖)
    (a : TangentSpace I x) :
    |(SmoothForm.codifferential oM (show 1 + 1 + 2 = 2 + 2 from rfl) (η - (r / 4) • ω₀)).val x
      ![a]| ≤ 4 * Λ * ‖a‖ := by
  have hdim : finrank ℝ (TangentSpace I x) = 4 := (oM.fact_finrank_tangentSpace x).out
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [map_sub, map_smul, hδ, smul_zero, sub_zero,
    SmoothForm.codifferential_apply_eq_neg_divergenceBilinearTensor oM _ η
      (fun y u w ↦ (SmoothBundleForm.toBilinearSection_apply_apply η y u w).symm),
    divergenceBilinearTensor_apply_eq_sum _ _ b, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
    hdη (b i) a (b i)).trans_eq ?_)
  simp only [b.orthonormal.1, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    hdim, nsmul_eq_mul]
  push_cast
  ring

omit [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The components of a spinor with `|χ|² ≤ 2` have norm at most `2`. -/
private theorem norm_le_two_and_norm_sub_le_two {x : M} (hPP : ∀ u, P x (P x u) = P x u)
    (hPadj : ∀ u w : V x, ⟪P x u, w⟫ = ⟪u, P x w⟫) {s : V x} (hs : ‖s‖ ^ 2 ≤ 2) :
    ‖P x s‖ ≤ 2 ∧ ‖s - P x s‖ ≤ 2 := by
  have hP := ContinuousLinearMap.isSymmetricProjection_of_apply hPP hPadj
  have hs' : ‖s‖ ≤ 2 := (abs_le_of_sq_le_sq' (by linarith) zero_le_two).2
  exact ⟨(hP.norm_apply_le s).trans hs', (hP.norm_sub_apply_le s).trans hs'⟩

omit [CompactSpace M] [IsContMDiffRiemannianBundle I ∞ F V] in
/-- In dimension four, the divergence of the curvature of `∇` is at most `4 C₁` if `|∇R| ≤ C₁`. -/
private theorem norm_sum_derivCurvatureTensor_le (oM : Manifold.Orientation I M (Fin (2 + 2)))
    {x : M} {C₁ : ℝ} (hdR : ∀ (v u w : TangentSpace I x) (s : V x),
      ‖cov.derivCurvatureTensor (∇ᵀ) x v u w s‖ ≤ C₁ * ‖v‖ * ‖u‖ * ‖w‖ * ‖s‖)
    (u : TangentSpace I x) (s : V x) :
    ‖∑ i, cov.derivCurvatureTensor (∇ᵀ) x (stdOrthonormalBasis ℝ (TangentSpace I x) i) u
      (stdOrthonormalBasis ℝ (TangentSpace I x) i) s‖ ≤ 4 * C₁ * ‖u‖ * ‖s‖ := by
  have hdim : finrank ℝ (TangentSpace I x) = 4 := (oM.fact_finrank_tangentSpace x).out
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hdR (b i) u (b i) s).trans_eq ?_)
  simp only [b.orthonormal.1, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    hdim, nsmul_eq_mul]
  push_cast
  ring

omit [CompactSpace M] [IsContMDiffRiemannianBundle I ∞ F V] in
/-- **The size of the divergence of the curvature at a solution.** Let `D` be bounded by the
divergence of the curvature `R` of the reference connection, a term `z ≤ 4 Λ |u|` and
`(r / 2) |χ| |∇'_u χ|`, as the divergence of the curvature of `∇' = ∇ + θ ⊗ J` is. If `|∇R| ≤ C₁`
and `χ = φ + β` is bounded, then `D ≤ (4 C₁ + 4 Λ + 3 (1 + 3 p)) r (|∇ᴾφ| + |∇ᴾβ| + 1)`, where
`|∇'P| ≤ p`. -/
private theorem divergence_le_mul (oM : Manifold.Orientation I M (Fin (2 + 2)))
    {φ β : Π y : M, V y} {x : M} {p r C₁ Λ d₁ d₂ D z : ℝ} (hp : 0 ≤ p)
    (hr : 1 ≤ r) (hC₁ : 0 ≤ C₁) (hΛ : 0 ≤ Λ) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hφ₂ : ‖φ x‖ ≤ 3 / 2) (hβ₂ : ‖β x‖ ≤ 3 / 2) (hχ₂ : ‖(φ + β) x‖ ≤ 3 / 2)
    (hdR : ∀ (v u w : TangentSpace I x) (s : V x),
      ‖cov.derivCurvatureTensor (∇ᵀ) x v u w s‖ ≤ C₁ * ‖v‖ * ‖u‖ * ‖w‖ * ‖s‖)
    {u : TangentSpace I x} {s : V x} {d : V x}
    (hd : ‖d‖ ≤ (1 + 3 * p) * (d₁ + d₂ + ‖φ x‖ + ‖β x‖) * ‖u‖) (hz : z ≤ 4 * Λ * ‖u‖)
    (hD : D ≤ ‖∑ i, cov.derivCurvatureTensor (∇ᵀ) x (stdOrthonormalBasis ℝ (TangentSpace I x) i) u
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) s‖ +
      (z + r / 2 * ‖(φ + β) x‖ * ‖d‖) * ‖s‖) :
    D ≤ (4 * C₁ + 4 * Λ + 3 * (1 + 3 * p)) * r * (d₁ + d₂ + 1) * ‖u‖ * ‖s‖ := by
  have h₁ := norm_sum_derivCurvatureTensor_le oM hdR u s
  have h₂ : r / 2 * ‖(φ + β) x‖ * ‖d‖ ≤ 3 * (1 + 3 * p) * r * (d₁ + d₂ + 1) * ‖u‖ := by
    calc _ ≤ r / 2 * (3 / 2) * ((1 + 3 * p) * (d₁ + d₂ + 3 / 2 + 3 / 2) * ‖u‖) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = 3 / 4 * (1 + 3 * p) * r * (d₁ + d₂ + 3) * ‖u‖ := by ring
      _ ≤ 3 / 4 * (1 + 3 * p) * r * (4 * (d₁ + d₂ + 1)) * ‖u‖ := by gcongr; linarith
      _ = _ := by ring
  have h₃ : (4 * C₁ + 4 * Λ) * ‖u‖ ≤ (4 * C₁ + 4 * Λ) * (r * (d₁ + d₂ + 1)) * ‖u‖ := by
    gcongr
    exact le_mul_of_one_le_right (by positivity) (by nlinarith)
  calc D ≤ 4 * C₁ * ‖u‖ * ‖s‖ +
          (4 * Λ * ‖u‖ + 3 * (1 + 3 * p) * r * (d₁ + d₂ + 1) * ‖u‖) * ‖s‖ :=
        hD.trans (by gcongr)
    _ = ((4 * C₁ + 4 * Λ) * ‖u‖ + 3 * (1 + 3 * p) * r * (d₁ + d₂ + 1) * ‖u‖) * ‖s‖ := by ring
    _ ≤ ((4 * C₁ + 4 * Λ) * (r * (d₁ + d₂ + 1)) * ‖u‖ +
          3 * (1 + 3 * p) * r * (d₁ + d₂ + 1) * ‖u‖) * ‖s‖ := by gcongr
    _ = _ := by ring

omit [CompactSpace M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The curvature of `∇' = ∇ + θ ⊗ J` is at most `(C_V + K) r`, if that of `∇` is at most `C_V` and
`|dθ| ≤ K r`, for `r ≥ 1`. -/
private theorem norm_curvatureTensor_addOneForm_smulRightOneForm_le
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
    {x : M} (hJp : cov.hom cov J x = 0) (hJn : ∀ s : V x, ‖J x s‖ = ‖s‖)
    (θ : SmoothForm I M ℝ 1) {C_V K r : ℝ} (hr : 1 ≤ r) (hC_V₀ : 0 ≤ C_V)
    {u w : TangentSpace I x} {s : V x}
    (hC_V : ‖cov.curvatureTensor x u w s‖ ≤ C_V * ‖u‖ * ‖w‖ * ‖s‖)
    (hK : |(mextDerivₗ I 1 θ).val x ![u, w]| ≤ K * r * ‖u‖ * ‖w‖) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    ‖(cov.addOneForm (smulRightOneForm θ J)).curvatureTensor x u w s‖ ≤
      (C_V + K) * r * ‖u‖ * ‖w‖ * ‖s‖ := by
  rw [curvatureTensor_addOneForm_smulRightOneForm_of_hom_eq_zero cov θ hJs x hJp,
    ← mextDerivₗ_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, hJn]
  calc _ ≤ C_V * r * ‖u‖ * ‖w‖ * ‖s‖ + K * r * ‖u‖ * ‖w‖ * ‖s‖ := by
        gcongr
        refine hC_V.trans ?_
        gcongr
        exact le_mul_of_one_le_right hC_V₀ hr
    _ = _ := by ring

/-- The constant of the gradient bound for the vector equation, in dimension `n`, for coarse bounds
with constant `C` and bounds `b` on the background. -/
private def gradientConst (n C b : ℝ) : ℝ :=
  150 * (1 + (100 * (n + 1) * (1 + C) * (1 + 6 * b) ^ 3 +
    4 * n ^ 2 * (1 + 100 * (n + 1) * (1 + C) * (1 + 6 * b) ^ 3) * (1 + (1 + C) ^ 2)) + C) ^ 5

/-- The constant in the bound on the derivative of the remainder. -/
private theorem remainder_const_le {A B q b m d v Y : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hv : 0 ≤ v)
    (hY : 0 ≤ Y) (hm : m ≤ Y) (hd : d ≤ q * Y * v) (hb : 8 * (A + B * q) ≤ b) :
    8 * (A * v * m + B * d) ≤ b * Y * v :=
  calc 8 * (A * v * m + B * d) ≤ 8 * (A * v * Y + B * (q * Y * v)) := by gcongr
    _ = 8 * (A + B * q) * Y * v := by ring
    _ ≤ b * Y * v := by gcongr

/-! ### The gradient bound -/

/-- **The bounds on the background**, by compactness: the derivatives of `P` for every connection
`∇ + θ ⊗ J` are at most `p`, the curvature of `∇` is at most `C_V` and its derivative at most `C₁`,
and the Riemann curvature is at most `C_T`. -/
private theorem exists_background_bounds
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
    (hJp : ∀ x, cov.hom cov J x = 0)
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x)))
    (hPJ : ∀ x, (P x).comp (J x) = (J x).comp (P x)) :
    ∃ p ≥ 0, ∃ C_V ≥ 0, ∃ C₁ ≥ 0, ∃ C_T ≥ 0,
      (∀ θ : SmoothForm I M ℝ 1,
        haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
          (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
        let cov' := cov.addOneForm (smulRightOneForm θ J)
        (∀ x, ‖cov'.hom cov' P x‖ ≤ p) ∧
        (∀ x u w, ‖(∇ᵀ).hom (cov'.hom cov') (cov'.hom cov' P) x u w‖ ≤ p * ‖u‖ * ‖w‖) ∧
        (∀ x, ‖(cov'.hom cov').roughLaplacian (∇ᵀ) P x‖ ≤ p) ∧
        ∀ x, ‖cov'.hom cov' ((cov'.hom cov').roughLaplacian (∇ᵀ) P) x‖ ≤ p) ∧
      (∀ x (u w : TangentSpace I x) (s : V x),
        ‖cov.curvatureTensor x u w s‖ ≤ C_V * ‖u‖ * ‖w‖ * ‖s‖) ∧
      (∀ x (v u w : TangentSpace I x) (s : V x),
        ‖cov.derivCurvatureTensor (∇ᵀ) x v u w s‖ ≤ C₁ * ‖v‖ * ‖u‖ * ‖w‖ * ‖s‖) ∧
      ∀ x (u v w : TangentSpace I x),
        ‖(∇ᵀ).curvatureTensor x u v w‖ ≤ C_T * ‖u‖ * ‖v‖ * ‖w‖ := by
  have : IsContinuousRiemannianBundle F V :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨p, hp, hp'⟩ := exists_forall_norm_hom_addOneForm_smulRightOneForm_le cov (∇ᵀ) hJs hJp
    hP hPJ
  obtain ⟨C_V, hC_V₀, hC_V⟩ := cov.exists_norm_curvatureTensor_le_of_isCompact isCompact_univ
  obtain ⟨C₁, hC₁₀, hC₁⟩ := cov.exists_norm_derivCurvatureTensor_le_of_isCompact (∇ᵀ) isCompact_univ
  obtain ⟨C_T, hC_T₀, hC_T⟩ := exists_norm_curvatureTensor_le_of_isCompact (F := E)
    (V := fun x : M ↦ TangentSpace I x) (∇ᵀ) isCompact_univ
  exact ⟨p, hp, C_V, hC_V₀, C₁, hC₁₀, C_T, hC_T₀, hp', fun x ↦ hC_V x (Set.mem_univ x),
    fun x ↦ hC₁ x (Set.mem_univ x), fun x ↦ hC_T x (Set.mem_univ x)⟩

section Solutions

attribute [local instance] finiteDimensional_of_finrank_four

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} (o : Orientation ℝ U (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  [I.Boundaryless]
  -- The reference connection, and the frames in which the Clifford module is read.
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  (oM : Manifold.Orientation I M (Fin (2 + 2))) (hcov : cov.IsMetricCompatible)
  (hcomp : ∀ x, cov.IsCliffordCompatibleAt (leviCivitaConnection I M) c x)
  (hcd : ∀ {x : M} {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
    MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
  (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
  (hJp : ∀ x, cov.hom cov J x = 0) {τ : Π x : M, TangentSpace I x ≃ₗᵢ[ℝ] U}
  (hτo : ∀ x, Orientation.map (Fin (2 + 2)) (τ x).toLinearEquiv (oM.orientationAt x) = o)
  {κ : Π x : M, V x ≃ₗᵢ[ℝ] W} (hκc : ∀ x v s, κ x (c x v s) = ρ (ι Q (τ x v)) (κ x s))
  (hκJ : ∀ x s, κ x (J x s) = Complex.I • κ x s)
  -- The projection to the canonical line.
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x)))
  (hPadj : ∀ x u v, ⟪P x u, v⟫_ℝ = ⟪u, P x v⟫_ℝ) (hPP : ∀ x s, P x (P x s) = P x s)
  (hPJ : ∀ x, (P x).comp (J x) = (J x).comp (P x))
  -- The symplectic form, a coclosed self-dual form of norm `√2`.
  {ω₀ : SmoothForm I M ℝ 2} {Ω : M → ⋀[ℝ]^2 U}
  (hδ : SmoothForm.codifferential oM (show 1 + 1 + 2 = 2 + 2 from rfl) ω₀ = 0)
  (hΩω : ∀ x u w, ⟪Ω x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x w]⟫_ℝ = ω₀.val x ![u, w])
  (hkl : 2 + 2 = finrank ℝ U) (hΩ : ∀ x, o.hodgeStar hkl (Ω x) = Ω x) (hΩ₂ : ∀ x, ‖Ω x‖ ^ 2 = 2)
  (hPκ : ∀ x (s : V x) (ψ : positiveHalfSpinors o ρ), κ x s = ψ →
    κ x (P x s) = cliffordProjection o ρ (Ω x) ψ)

include hQ hρ h₂ hcomp hcd hJs hJp hτo hκc hκJ hP hΩω hkl hPκ

omit [CompactSpace M] in
/-- **The remainder of the vector equation at a solution.** The section
`ϱ = -(∇'*∇'χ + (r / 4) (|χ|² - 1) χ + (r / 2) (χ - P χ))` is smooth, and its derivative is bounded
by `χ` and `∇'χ`, with constants from the bounds `C_V` on the curvature of the reference connection,
`C₁` on its derivative, and `Λ` on `η` and `∇η`. -/
private theorem norm_covariantDerivative_remainder_le {C_V C₁ Λ r : ℝ}
    (hC_V : ∀ x (u w : TangentSpace I x) (s : V x),
      ‖cov.curvatureTensor x u w s‖ ≤ C_V * ‖u‖ * ‖w‖ * ‖s‖)
    (hC₁ : ∀ x (v u w : TangentSpace I x) (s : V x),
      ‖cov.derivCurvatureTensor (∇ᵀ) x v u w s‖ ≤ C₁ * ‖v‖ * ‖u‖ * ‖w‖ * ‖s‖)
    {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2} {χ : Π y : M, V y} (hχ : CMDiff ∞ (T% χ))
    (hχ₀ : ∀ x, κ x (χ x) ∈ positiveHalfSpinors o ρ)
    (hD : ∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c χ x = 0)
    (hF : ∀ x (u w : TangentSpace I x),
      (mextDerivₗ I 1 θ + SmoothForm.hodgeStar oM rfl (mextDerivₗ I 1 θ)).val x ![u, w] =
        r / 4 * (cliffordTwoForm c J χ x u w - ω₀.val x ![u, w]) + η.val x ![u, w])
    (hη : ∀ x (u w : TangentSpace I x), |η.val x ![u, w]| ≤ Λ * ‖u‖ * ‖w‖)
    (hη₁ : ∀ x (u w v : TangentSpace I x), |(∇ᵀ).derivBilinearTensor
      (SmoothBundleForm.toBilinearSection η) x u w v| ≤ Λ * ‖u‖ * ‖w‖ * ‖v‖) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    let ϱ : Π x : M, V x := fun x ↦
      -((cov.addOneForm (smulRightOneForm θ J)).roughLaplacian (∇ᵀ) χ x +
        (r / 4 * (‖χ x‖ ^ 2 - 1)) • χ x + (r / 2) • (χ x - P x (χ x)))
    (∀ x, MDiffAt (T% ϱ) x) ∧ ∀ x (v : TangentSpace I x),
      ‖cov.addOneForm (smulRightOneForm θ J) ϱ x v‖ ≤ 8 * ((C₁ + Λ / 2) * ‖v‖ * ‖χ x‖ +
        (C_V + Λ / 2) * ‖cov.addOneForm (smulRightOneForm θ J) χ x v‖) := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  intro ϱ
  have hχn : ContMDiff I 𝓘(ℝ) ∞ fun y ↦ ‖χ y‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using hχ.inner_bundle hχ
  have hϱ : CMDiff ∞ (T% ϱ) :=
    (((contMDiff_roughLaplacian (cov.addOneForm (smulRightOneForm θ J)) (∇ᵀ) χ).add_section
      ((contMDiff_const.mul (hχn.sub contMDiff_const)).smul_section hχ)).add_section
        (contMDiff_const.smul_section (hχ.sub_section (hP.clm_bundle_apply hχ)))).neg_section
  have hϱ' x : MDiffAt (T% ϱ) x := (hϱ x).mdifferentiableAt (by simp)
  refine ⟨hϱ', fun x v ↦ ?_⟩
  have hdim : finrank ℝ (TangentSpace I x) = 4 := (oM.fact_finrank_tangentSpace x).out
  have hJn : ‖J x‖ ≤ 1 := (J x).opNorm_le_bound zero_le_one fun s ↦ by
    rw [one_mul, norm_apply_of_skew_of_sq_neg_id
      (inner_apply_eq_neg_inner_apply_of_isometry (κ x).toLinearIsometry (hκJ x))
      (apply_apply_eq_neg_of_isometry (κ x).toLinearIsometry (hκJ x))]
  have h := norm_covariantDerivative_le_of_eq_sum_sum (hcomp x) hcd hJs hJp
    (fun v s ↦ (norm_apply_apply_of_isometry hQ hρ (τ := (τ x).toLinearIsometry)
      (κ := (κ x).toLinearIsometry) (hκc x) v s).le) hJn
    (apply_apply_comm_of_isometry (κ := (κ x).toLinearIsometry) (hκc x) (hκJ x)) θ η
    ((hχ x).mdifferentiableAt (by simp)) (hϱ' x) (stdOrthonormalBasis ℝ (TangentSpace I x))
    (Filter.Eventually.of_forall fun y b ↦ neg_eq_of_add_eq_zero_right
      (roughLaplacian_add_smul_add_smul_add_sum_sum_eq_zero_of_diracOperator_eq_zero o hQ hρ h₂ oM
        (hcomp y) hcd hJs (hJp y) (hτo y) (hκc y) (hκJ y) (hΩω y) hkl (hPκ y) hχ (hχ₀ y)
        (Filter.Eventually.of_forall hD) (hF y) b))
    (hC_V x) (hC₁ x) (hη x) (hη₁ x) v
  rw [Fintype.card_fin, hdim] at h
  exact h.trans_eq (by norm_num)

include hPadj hPP in
omit [CompactSpace M] in
/-- **The vector equation, in terms of the components of `χ`.** `J` is skew-adjoint and isometric,
and `φ = P χ`, `β = χ - P χ` solve
`∇'*∇'(φ + β) + (r / 4) (|φ + β|² - 1) (φ + β) + (r / 2) β + ϱ = 0`. The remainder `ϱ` is
differentiable, `|ϱ| ≤ b |φ + β|`, and `|∇'ϱ| ≤ b (|∇ᴾφ| + |∇ᴾβ| + |φ| + |β|)`, if `b` dominates
the bounds on the reference connection, on `η`, on `∇'P` and on the remainder. -/
private theorem remainder_le_of_bounds {b p C_V C₁ L Λ r : ℝ} (hΛ : 0 ≤ Λ) (hC_V₀ : 0 ≤ C_V)
    (hC₁₀ : 0 ≤ C₁) (hp : 0 ≤ p) (hLb : L ≤ b)
    (hϱb : 8 * (C₁ + Λ / 2 + (C_V + Λ / 2) * (1 + 3 * p)) ≤ b)
    (hC_V : ∀ x (u w : TangentSpace I x) (s : V x),
      ‖cov.curvatureTensor x u w s‖ ≤ C_V * ‖u‖ * ‖w‖ * ‖s‖)
    (hC₁ : ∀ x (v u w : TangentSpace I x) (s : V x),
      ‖cov.derivCurvatureTensor (∇ᵀ) x v u w s‖ ≤ C₁ * ‖v‖ * ‖u‖ * ‖w‖ * ‖s‖)
    {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2} {χ : Π y : M, V y}
    (hp' : ∀ x, ‖(cov.addOneForm (smulRightOneForm θ J)).hom
      (cov.addOneForm (smulRightOneForm θ J)) P x‖ ≤ p) (hχ : CMDiff ∞ (T% χ))
    (hχ₀ : ∀ x, κ x (χ x) ∈ positiveHalfSpinors o ρ)
    (hD : ∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c χ x = 0)
    (hF : ∀ x (u w : TangentSpace I x),
      (mextDerivₗ I 1 θ + SmoothForm.hodgeStar oM rfl (mextDerivₗ I 1 θ)).val x ![u, w] =
        r / 4 * (cliffordTwoForm c J χ x u w - ω₀.val x ![u, w]) + η.val x ![u, w])
    (hη : ∀ x (u w : TangentSpace I x), |η.val x ![u, w]| ≤ Λ * ‖u‖ * ‖w‖)
    (hη₁ : ∀ x (u w v : TangentSpace I x), |(∇ᵀ).derivBilinearTensor
      (SmoothBundleForm.toBilinearSection η) x u w v| ≤ Λ * ‖u‖ * ‖w‖ * ‖v‖)
    (hL :
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
      ∀ x, ‖(cov.addOneForm (smulRightOneForm θ J)).roughLaplacian (∇ᵀ) χ x +
        (r / 4 * (‖χ x‖ ^ 2 - 1)) • χ x + (r / 2) • (χ x - P x (χ x))‖ ≤ L * ‖χ x‖) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    let cov' := cov.addOneForm (smulRightOneForm θ J)
    let φ : Π y : M, V y := fun y ↦ P y (χ y)
    let β : Π y : M, V y := fun y ↦ χ y - P y (χ y)
    let ϱ : Π x : M, V x := fun x ↦ -(cov'.roughLaplacian (∇ᵀ) χ x +
      (r / 4 * (‖χ x‖ ^ 2 - 1)) • χ x + (r / 2) • (χ x - P x (χ x)))
    (∀ x (u w : V x), ⟪J x u, w⟫ = -⟪u, J x w⟫) ∧ (∀ x (s : V x), ‖J x s‖ = ‖s‖) ∧
    (∀ x, cov'.roughLaplacian (∇ᵀ) (φ + β) x + (r / 4 * (‖φ x + β x‖ ^ 2 - 1)) • (φ x + β x) +
      (r / 2) • β x + ϱ x = 0) ∧ (∀ x, ‖ϱ x‖ ≤ b * ‖φ x + β x‖) ∧
    (∀ x, MDiffAt (T% ϱ) x) ∧ ∀ x, ‖cov' ϱ x‖ ≤
      b * (√((cov'.projected P).innerCovariantDerivative φ φ x) +
        √((cov'.projected P).innerCovariantDerivative β β x) + ‖φ x‖ + ‖β x‖) := by
  obtain ⟨hϱ, hdϱ⟩ := norm_covariantDerivative_remainder_le o hQ hρ h₂ oM hcomp hcd hJs hJp hτo hκc
    hκJ hP hΩω hkl hPκ hC_V hC₁ hχ hχ₀ hD hF hη hη₁
  intro cov' φ β ϱ
  have hJskew (x : M) := inner_apply_eq_neg_inner_apply_of_isometry (κ x).toLinearIsometry (hκJ x)
  have hφ : CMDiff ∞ (T% φ) := hP.clm_bundle_apply hχ
  have hβ : CMDiff ∞ (T% β) := hχ.sub_section hφ
  have hsum : φ + β = χ := funext fun y ↦ add_sub_cancel _ _
  have hb : 0 ≤ b := le_trans (by positivity) hϱb
  refine ⟨hJskew, fun x ↦ norm_apply_of_skew_of_sq_neg_id (hJskew x)
    (apply_apply_eq_neg_of_isometry (κ x).toLinearIsometry (hκJ x)), fun y ↦ ?_, fun y ↦ ?_, hϱ,
    fun y ↦ ?_⟩
  · rw [hsum, add_sub_cancel]
    exact add_neg_cancel _
  · rw [norm_neg, add_sub_cancel]
    exact (hL y).trans (by gcongr)
  have hd := cov'.norm_apply_add_le_sqrt_innerCovariantDerivative_projected_add (φ := φ) (β := β)
    (hPP y) (hPadj y) (hp' y) ((hφ y).mdifferentiableAt (by simp))
    ((hβ y).mdifferentiableAt (by simp))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ (hdϱ y v).trans
    (remainder_const_le (by positivity) (by positivity) (norm_nonneg v) (by positivity) ?_
      (by simpa only [hsum] using hd v) hϱb)
  exact (norm_le_norm_add_norm_sub' _ _).trans (by
    rw [add_assoc]; exact le_add_of_nonneg_left (by positivity))

include hcov hPadj hPP hPJ hδ hΩ hΩ₂

/-- **The curvature of a solution is of size `r`**: `|dθ(u, w)| ≤ K r |u| |w|`, with `K`
independent of the solution, by the bound on the anti-self-dual part and the curvature equation for
the self-dual part. -/
private theorem exists_forall_abs_mextDerivₗ_le [IsRiemannianManifold I M] {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K ≥ 0, ∃ r₀ > 0, ∀ r, r₀ ≤ r → 1 ≤ r →
      ∀ (θ : SmoothForm I M ℝ 1) (η : SmoothForm I M ℝ 2) (χ : Π y : M, V y),
      CMDiff ∞ (T% χ) → (∀ x, κ x (χ x) ∈ positiveHalfSpinors o ρ) →
      (∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c χ x = 0) →
      (∀ x (u w : TangentSpace I x),
        (mextDerivₗ I 1 θ + SmoothForm.hodgeStar oM rfl (mextDerivₗ I 1 θ)).val x ![u, w] =
          r / 4 * (cliffordTwoForm c J χ x u w - ω₀.val x ![u, w]) + η.val x ![u, w]) →
      (∀ x (u w : TangentSpace I x), |η.val x ![u, w]| ≤ Λ * ‖u‖ * ‖w‖) →
      (∀ x (u w : TangentSpace I x),
        |(mextDerivₗ I 1 (SmoothForm.codifferential oM rfl η)).val x ![u, w]| ≤ Λ * ‖u‖ * ‖w‖) →
      (∀ x, ‖χ x‖ ^ 2 ≤ 2) →
      ∀ x (u w : TangentSpace I x), |(mextDerivₗ I 1 θ).val x ![u, w]| ≤ K * r * ‖u‖ * ‖w‖ := by
  obtain ⟨C, hC, r₀, hr₀, h⟩ :=
    exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le_of_diracOperator_eq_zero o hQ hρ h₂
      oM hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hδ hΩω hΩ hΩ₂ hPκ hΛ
  refine ⟨√6 / 2 * (1 / 2 + (Λ + 1)) + (1 + C + C), by positivity, r₀, hr₀,
    fun r hr hr₁ θ η χ hχ hχ₀ hD hF hη hdη hχ₂ x u w ↦ ?_⟩
  have hG := sqrt_alternatingFormInner_self_le_add_antiSelfDualPart (c := c) (J := J)
    (fun x ↦ inner_apply_apply_eq_neg_inner_apply_apply_of_isometry hρ
      (κ := (κ x).toLinearIsometry) (hκc x))
    (fun x ↦ apply_apply_self_eq_neg_inner_smul_of_isometry hQ (τ := (τ x).toLinearIsometry)
      (κ := (κ x).toLinearIsometry) (hκc x))
    (fun x ↦ inner_apply_eq_neg_inner_apply_of_isometry (κ x).toLinearIsometry (hκJ x))
    (fun x ↦ apply_apply_eq_neg_of_isometry (κ x).toLinearIsometry (hκJ x))
    oM (by linarith) (fun y u w ↦ add_hodgeStar_apply_eq_add_sub_smul (hF y u w)) x
    (Z := (Λ + 1) * r)
    fun u w ↦ abs_sub_smul_apply_le (hΩω x) (hΩ₂ x) hr₁ (hη x u w)
  have hA := h r hr θ η χ hχ hχ₀ hD hF hη hdη x
  have hw : max (1 - ‖P x (χ x)‖ ^ 2) 0 ≤ 1 :=
    max_le (sub_le_self _ (sq_nonneg _)) zero_le_one
  have hq : r / (4 * √2) * (1 + C / √r) * max (1 - ‖P x (χ x)‖ ^ 2) 0 ≤ r * (1 + C) * 1 := by
    have h₂ : 1 ≤ 4 * √2 := by nlinarith [Real.one_le_sqrt.2 one_le_two]
    gcongr
    · exact div_le_self (by linarith) h₂
    · exact div_le_self hC.le (Real.one_le_sqrt.2 hr₁)
  have hn : ‖(mextDerivₗ I 1 θ).val x‖ ≤ (√6 / 2 * (1 / 2 + (Λ + 1)) + (1 + C + C)) * r := by
    refine (ContinuousAlternatingMap.norm_le_sqrt_alternatingFormInner_self _).trans (hG.trans ?_)
    have h₃ : √6 / 2 * (r / 4 * ‖χ x‖ ^ 2 + (Λ + 1) * r) ≤
        √6 / 2 * (r / 4 * 2 + (Λ + 1) * r) := by gcongr; exact hχ₂ x
    nlinarith
  rw [← Real.norm_eq_abs]
  refine ((ContinuousAlternatingMap.le_opNorm _ _).trans_eq ?_).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (norm_nonneg u)) (norm_nonneg w))
  simp [Fin.prod_univ_two, mul_assoc]

omit hPJ hΩ hΩ₂ in
/-- **The gradient bound at one solution.** Taubes's gradient bound for a solution with parameter
`r ≥ 1`, from bounds on the reference connection, on the projection `P` for `∇' = ∇ + θ ⊗ J`, on
the curvature `dθ`, and the coarse bounds on `χ`. The constant is that of
`innerCovariantDerivative_add_mul_le_of_roughLaplacian_add_eq_zero` for one `b` which dominates
all the bounds. -/
private theorem innerCovariantDerivative_add_mul_le_of_bounds {b C p r C_V C₁ L K Λ : ℝ}
    (hr : 1 ≤ r) (hΛ : 0 ≤ Λ) (hC_V₀ : 0 ≤ C_V) (hC₁₀ : 0 ≤ C₁) (hp : 0 ≤ p) (hpb : p ≤ b)
    (hLb : L ≤ b) (hVb : C_V + K ≤ b) (hϱb : 8 * (C₁ + Λ / 2 + (C_V + Λ / 2) * (1 + 3 * p)) ≤ b)
    (hDb : 4 * C₁ + 4 * Λ + 3 * (1 + 3 * p) ≤ b)
    (hC_V : ∀ x (u w : TangentSpace I x) (s : V x),
      ‖cov.curvatureTensor x u w s‖ ≤ C_V * ‖u‖ * ‖w‖ * ‖s‖)
    (hC₁ : ∀ x (v u w : TangentSpace I x) (s : V x),
      ‖cov.derivCurvatureTensor (∇ᵀ) x v u w s‖ ≤ C₁ * ‖v‖ * ‖u‖ * ‖w‖ * ‖s‖)
    (hRT : ∀ x (u v w : TangentSpace I x),
      ‖(∇ᵀ).curvatureTensor x u v w‖ ≤ b * ‖u‖ * ‖v‖ * ‖w‖)
    {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2} {χ : Π y : M, V y}
    (hp' :
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
      let cov' := cov.addOneForm (smulRightOneForm θ J)
      (∀ x, ‖cov'.hom cov' P x‖ ≤ p) ∧
      (∀ x u w, ‖(∇ᵀ).hom (cov'.hom cov') (cov'.hom cov' P) x u w‖ ≤ p * ‖u‖ * ‖w‖) ∧
      (∀ x, ‖(cov'.hom cov').roughLaplacian (∇ᵀ) P x‖ ≤ p) ∧
      ∀ x, ‖cov'.hom cov' ((cov'.hom cov').roughLaplacian (∇ᵀ) P) x‖ ≤ p)
    (hχ : CMDiff ∞ (T% χ)) (hχ₀ : ∀ x, κ x (χ x) ∈ positiveHalfSpinors o ρ)
    (hD : ∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c χ x = 0)
    (hF : ∀ x (u w : TangentSpace I x),
      (mextDerivₗ I 1 θ + SmoothForm.hodgeStar oM rfl (mextDerivₗ I 1 θ)).val x ![u, w] =
        r / 4 * (cliffordTwoForm c J χ x u w - ω₀.val x ![u, w]) + η.val x ![u, w])
    (hη : ∀ x (u w : TangentSpace I x), |η.val x ![u, w]| ≤ Λ * ‖u‖ * ‖w‖)
    (hη₁ : ∀ x (u w v : TangentSpace I x), |(∇ᵀ).derivBilinearTensor
      (SmoothBundleForm.toBilinearSection η) x u w v| ≤ Λ * ‖u‖ * ‖w‖ * ‖v‖)
    (hK : ∀ x (u w : TangentSpace I x), |(mextDerivₗ I 1 θ).val x ![u, w]| ≤ K * r * ‖u‖ * ‖w‖)
    (hχ₂ : ∀ x, ‖χ x‖ ^ 2 ≤ 2) (hs : ∀ x, ‖χ x‖ ^ 2 ≤ 1 + C / r)
    (ht : ∀ x, ‖χ x - P x (χ x)‖ ^ 2 ≤
      C / r * max (1 - ‖P x (χ x)‖ ^ 2) 0 + C / r ^ 2)
    (hL :
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
      ∀ x, ‖(cov.addOneForm (smulRightOneForm θ J)).roughLaplacian (∇ᵀ) χ x +
        (r / 4 * (‖χ x‖ ^ 2 - 1)) • χ x + (r / 2) • (χ x - P x (χ x))‖ ≤ L * ‖χ x‖) (x : M) :
    let cov' := (cov.addOneForm (smulRightOneForm θ J)).projected P
    cov'.innerCovariantDerivative (fun y ↦ P y (χ y)) (fun y ↦ P y (χ y)) x +
        r * cov'.innerCovariantDerivative (fun y ↦ χ y - P y (χ y)) (fun y ↦ χ y - P y (χ y)) x ≤
      gradientConst (finrank ℝ E) C b * r * max (1 - ‖P x (χ x)‖ ^ 2) 0 +
        gradientConst (finrank ℝ E) C b := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  obtain ⟨hJskew, hJn, heq, hϱ₀, hϱ, hdϱ⟩ := remainder_le_of_bounds o hQ hρ h₂ oM hcomp hcd hJs hJp
    hτo hκc hκJ hP hPadj hPP hΩω hkl hPκ hΛ hC_V₀ hC₁₀ hp hLb hϱb hC_V hC₁ hp'.1 hχ hχ₀ hD hF hη
    hη₁ hL
  have hφ : CMDiff ∞ (T% (fun y ↦ P y (χ y))) := hP.clm_bundle_apply hχ
  have hβ : CMDiff ∞ (T% (fun y ↦ χ y - P y (χ y))) := hχ.sub_section hφ
  have hsum : (fun y ↦ P y (χ y)) + (fun y ↦ χ y - P y (χ y)) = χ :=
    funext fun y ↦ add_sub_cancel _ _
  have hpyth (y : M) : ‖P y (χ y)‖ ^ 2 + ‖χ y - P y (χ y)‖ ^ 2 = ‖χ y‖ ^ 2 := by
    simpa using ((ContinuousLinearMap.isSymmetricProjection_of_apply (hPP y)
      (hPadj y)).norm_sq_eq_add_norm_sq (χ y)).symm
  have hdiv := norm_sum_derivCurvatureTensor_addOneForm_smulRightOneForm_le hcov hcomp hcd
    (fun x ↦ inner_apply_apply_eq_neg_inner_apply_apply_of_isometry hρ
      (κ := (κ x).toLinearIsometry) (hκc x))
    (fun x ↦ apply_apply_self_eq_neg_inner_smul_of_isometry hQ (τ := (τ x).toLinearIsometry)
      (κ := (κ x).toLinearIsometry) (hκc x)) hJskew
    (fun x ↦ apply_apply_comm_of_isometry (κ := (κ x).toLinearIsometry) (hκc x) (hκJ x))
    hJs hJp hχ θ hD oM fun y u w ↦ add_hodgeStar_apply_eq_add_sub_smul (hF y u w)
  have hd (y : M) := norm_apply_add_le_sqrt_innerCovariantDerivative_projected_add _ (hPP y)
    (hPadj y) (hp'.1 y) ((hφ y).mdifferentiableAt (by simp))
    ((hβ y).mdifferentiableAt (by simp))
  have hle {t : ℝ} {y : M} (h : t ^ 2 ≤ ‖χ y‖ ^ 2) : t ≤ 3 / 2 :=
    (abs_le_of_sq_le_sq' (by linarith [hχ₂ y]) (by norm_num)).2
  refine innerCovariantDerivative_add_mul_le_of_roughLaplacian_add_eq_zero
    (hcov.addOneForm_smulRightOneForm θ hJskew) hP hPP hPadj hφ hβ hϱ (fun y ↦ hPP y _)
    (fun y ↦ by rw [map_sub, hPP, sub_self]) heq hr (fun y ↦ (hp'.1 y).trans hpb)
    (fun y u w ↦ (hp'.2.1 y u w).trans (by gcongr)) (fun y ↦ (hp'.2.2.1 y).trans hpb)
    (fun y ↦ (hp'.2.2.2 y).trans hpb) hϱ₀ hdϱ (fun y u v s ↦ ?_) hRT
    (fun y u s ↦ ?_) (fun y ↦ (hpyth y).trans_le (hs y)) ht x
  · refine (norm_curvatureTensor_addOneForm_smulRightOneForm_le hJs (hJp y) (hJn y) θ hr hC_V₀
      (hC_V y u v s) (hK y u v)).trans (by gcongr)
  · refine (divergence_le_mul (p := p) oM hp hr hC₁₀ hΛ (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (hle (y := y) ?_) (hle (y := y) ?_) (by rw [hsum]; exact hle le_rfl)
      (hC₁ y) (hd y u) (abs_codifferential_sub_smul_le oM hδ r (hη₁ y) u)
      (by simpa only [hsum, hJn, abs_of_pos (one_pos.trans_le hr)] using
        hdiv y (stdOrthonormalBasis ℝ _) u s)).trans (by gcongr)
    · exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (hpyth y)
    · exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (hpyth y)

omit [CompactSpace M] hPJ hΩ hΩ₂ in
/-- **Coercivity at one solution.** The coercive inequality for a solution near the vacuum, from
bounds on the reference connection, on the projection `P` for `∇' = ∇ + θ ⊗ J` and on the curvature
`dθ`, with one constant `b` which dominates the bounds on the background. -/
private theorem innerCovariantDerivative_add_le_mul_laplaceBeltrami_add_of_bounds
    {b B p r C_V C₁ L K Λ : ℝ} (hΛ : 0 ≤ Λ) (hC_V₀ : 0 ≤ C_V) (hC₁₀ : 0 ≤ C₁) (hp : 0 ≤ p)
    (hpb : p ≤ b) (hLb : L ≤ b) (hϱb : 8 * (C₁ + Λ / 2 + (C_V + Λ / 2) * (1 + 3 * p)) ≤ b)
    (hDb : 4 * C₁ + 4 * Λ ≤ b)
    (hC_V : ∀ x (u w : TangentSpace I x) (s : V x),
      ‖cov.curvatureTensor x u w s‖ ≤ C_V * ‖u‖ * ‖w‖ * ‖s‖)
    (hC₁ : ∀ x (v u w : TangentSpace I x) (s : V x),
      ‖cov.derivCurvatureTensor (∇ᵀ) x v u w s‖ ≤ C₁ * ‖v‖ * ‖u‖ * ‖w‖ * ‖s‖)
    (hRT : ∀ x (u v w : TangentSpace I x),
      ‖(∇ᵀ).curvatureTensor x u v w‖ ≤ b * ‖u‖ * ‖v‖ * ‖w‖)
    (hB : 300 * (finrank ℝ E + 1) * (1 + 6 * b) ^ 3 ≤ B)
    (hK : 128 * ((1 + finrank ℝ E) ^ 2 * (1 + B) ^ 2) ^ 2 * B ^ 2 ≤ K)
    {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2} {χ : Π y : M, V y}
    (hp' :
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
      let cov' := cov.addOneForm (smulRightOneForm θ J)
      (∀ x, ‖cov'.hom cov' P x‖ ≤ p) ∧
      (∀ x u w, ‖(∇ᵀ).hom (cov'.hom cov') (cov'.hom cov' P) x u w‖ ≤ p * ‖u‖ * ‖w‖) ∧
      (∀ x, ‖(cov'.hom cov').roughLaplacian (∇ᵀ) P x‖ ≤ p) ∧
      ∀ x, ‖cov'.hom cov' ((cov'.hom cov').roughLaplacian (∇ᵀ) P) x‖ ≤ p)
    (hχ : CMDiff ∞ (T% χ)) (hχ₀ : ∀ x, κ x (χ x) ∈ positiveHalfSpinors o ρ)
    (hD : ∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c χ x = 0)
    (hF : ∀ x (u w : TangentSpace I x),
      (mextDerivₗ I 1 θ + SmoothForm.hodgeStar oM rfl (mextDerivₗ I 1 θ)).val x ![u, w] =
        r / 4 * (cliffordTwoForm c J χ x u w - ω₀.val x ![u, w]) + η.val x ![u, w])
    (hη : ∀ x (u w : TangentSpace I x), |η.val x ![u, w]| ≤ Λ * ‖u‖ * ‖w‖)
    (hη₁ : ∀ x (u w v : TangentSpace I x), |(∇ᵀ).derivBilinearTensor
      (SmoothBundleForm.toBilinearSection η) x u w v| ≤ Λ * ‖u‖ * ‖w‖ * ‖v‖)
    (hχ₂ : ∀ x, ‖χ x‖ ^ 2 ≤ 2)
    (hL :
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
      ∀ x, ‖(cov.addOneForm (smulRightOneForm θ J)).roughLaplacian (∇ᵀ) χ x +
        (r / 4 * (‖χ x‖ ^ 2 - 1)) • χ x + (r / 2) • (χ x - P x (χ x))‖ ≤ L * ‖χ x‖)
    {x : M} (hPJx : ∀ s, P x (J x s) = J x (P x s)) {q : ℝ} (hq : 1 ≤ q)
    (hKq : K * ((C_V + 1) * q) ≤ r) (hφ₁ : r * |1 - ‖P x (χ x)‖ ^ 2| ≤ q)
    (hβ₁ : r * ‖χ x - P x (χ x)‖ ≤ q)
    (hdθ : ∀ u w : TangentSpace I x, |(mextDerivₗ I 1 θ).val x ![u, w]| ≤ q * ‖u‖ * ‖w‖)
    (hline : let cov' := (cov.addOneForm (smulRightOneForm θ J)).projected P
      ∀ v, ⟪P x (χ x), cov' (fun y ↦ P y (χ y)) x v⟫ ^ 2 +
        ⟪J x (P x (χ x)), cov' (fun y ↦ P y (χ y)) x v⟫ ^ 2 =
          ‖P x (χ x)‖ ^ 2 * ‖cov' (fun y ↦ P y (χ y)) x v‖ ^ 2) :
    let cov' := (cov.addOneForm (smulRightOneForm θ J)).projected P
    let φ : Π y : M, V y := fun y ↦ P y (χ y)
    let β : Π y : M, V y := fun y ↦ χ y - P y (χ y)
    cov'.innerCovariantDerivative φ φ x + cov'.innerCovariantDerivative β β x ≤
      4 / r * laplaceBeltrami I
        (cov'.innerCovariantDerivative φ φ + cov'.innerCovariantDerivative β β) x +
          K * ((C_V + 1) * q / r) ^ 2 := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  intro cov' φ β
  have hφ : CMDiff ∞ (T% φ) := hP.clm_bundle_apply hχ
  have hβ : CMDiff ∞ (T% β) := hχ.sub_section hφ
  have hsum : φ + β = χ := funext fun y ↦ add_sub_cancel _ _
  have hq₁ : q ≤ (C_V + 1) * q := le_mul_of_one_le_left (by linarith) (by linarith)
  obtain ⟨hJskew, hJn, heq, hϱ₀, hϱ, hdϱ⟩ := remainder_le_of_bounds o hQ hρ h₂ oM hcomp hcd hJs hJp
    hτo hκc hκJ hP hPadj hPP hΩω hkl hPκ hΛ hC_V₀ hC₁₀ hp hLb hϱb hC_V hC₁ hp'.1 hχ hχ₀ hD hF hη
    hη₁ hL
  refine innerCovariantDerivative_add_le_mul_laplaceBeltrami_add_of_roughLaplacian_add_eq_zero
    (φ := φ) (β := β) (c := b) (b := B) (J := J) (hcov.addOneForm_smulRightOneForm θ hJskew)
    hP hPP hPadj hφ hβ hϱ (fun y ↦ hPP y _)
    (fun y ↦ (map_sub _ _ _).trans (sub_eq_zero.2 (hPP y _).symm))
    heq (fun y ↦ (hp'.1 y).trans hpb) (fun y u w ↦ (hp'.2.1 y u w).trans (by gcongr))
    (fun y ↦ (hp'.2.2.1 y).trans hpb) (fun y ↦ (hp'.2.2.2 y).trans hpb) hϱ₀ hdϱ
    (fun y ↦ ?_) (hRT x) (hJn x) hPJx hline (hq.trans hq₁) (hφ₁.trans hq₁) (hβ₁.trans hq₁)
    (fun u v s ↦ norm_curvatureTensor_addOneForm_smulRightOneForm_le hJs (hJp x) (hJn x) θ hq
      hC_V₀ (hC_V x u v s) (by simpa only [one_mul] using hdθ u v)) (fun u s ↦ ?_) hB hK hKq
  · exact norm_le_two_and_norm_sub_le_two (hPP y) (hPadj y) (hχ₂ y)
  · rw [hsum, sum_derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul hcov hcomp hcd
      (fun x ↦ inner_apply_apply_eq_neg_inner_apply_apply_of_isometry hρ
        (κ := (κ x).toLinearIsometry) (hκc x))
      (fun x ↦ apply_apply_self_eq_neg_inner_smul_of_isometry hQ (τ := (τ x).toLinearIsometry)
        (κ := (κ x).toLinearIsometry) (hκc x)) hJskew
      (fun x ↦ apply_apply_comm_of_isometry (κ := (κ x).toLinearIsometry) (hκc x) (hκJ x))
      hJs hJp hχ θ hD oM (fun y u w ↦ add_hodgeStar_apply_eq_add_sub_smul (hF y u w)) x _ u s,
      add_assoc, ← add_smul, sub_add_cancel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hJn, Real.norm_eq_abs]
    calc _ ≤ 4 * C₁ * ‖u‖ * ‖s‖ + 4 * Λ * ‖u‖ * ‖s‖ :=
          add_le_add (norm_sum_derivCurvatureTensor_le oM (hC₁ x) u s) (by
            gcongr; exact abs_codifferential_sub_smul_le oM hδ r (hη₁ x) u)
      _ = (4 * C₁ + 4 * Λ) * ‖u‖ * ‖s‖ := by ring
      _ ≤ b * ‖u‖ * ‖s‖ := by gcongr

/-- **Taubes's gradient bound for large-parameter solutions.** Let `M` be a closed oriented
Riemannian four-manifold with a coclosed self-dual two-form `ω₀` of norm `√2`, such as the
symplectic form for a compatible metric. Let `V` be a bundle of Clifford modules over `M` with a
smooth metric connection `∇` compatible with the Clifford multiplication and a parallel complex
structure `J`, and let `P` be a smooth field of orthogonal projections which on positive spinors is
the Clifford projection of `ω₀`, the projection to the canonical line. For every `Λ ≥ 0` there are
constants `C` and `r₀` such that for `r ≥ r₀` every smooth positive spinor `χ` and one-form `θ` with

`D' χ = 0`,   `dθ + ⋆dθ = (r / 4) (σ_χ - ω₀) + η`,
`|η| ≤ Λ`,   `|∇η| ≤ Λ`,   `|d d* η| ≤ Λ`,

where `D'` is the Dirac operator of `∇' = ∇ + θ ⊗ J`, satisfy

`|∇ᴾ(P χ)|² + r |∇ᴾ(χ - P χ)|² ≤ C r max (1 - |P χ|²) 0 + C` on all of `M`,

in the Hilbert–Schmidt norms, where `∇ᴾ` is the connection which `∇'` induces on the image and the
kernel of `P`. The constants do not depend on `r`, `θ`, `η` and `χ`. -/
theorem exists_forall_innerCovariantDerivative_add_mul_le_of_diracOperator_eq_zero
    [IsRiemannianManifold I M] {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r, r₀ ≤ r →
      ∀ (θ : SmoothForm I M ℝ 1) (η : SmoothForm I M ℝ 2) (χ : Π y : M, V y),
      CMDiff ∞ (T% χ) → (∀ x, κ x (χ x) ∈ positiveHalfSpinors o ρ) →
      (∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c χ x = 0) →
      (∀ x (u w : TangentSpace I x),
        (mextDerivₗ I 1 θ + SmoothForm.hodgeStar oM rfl (mextDerivₗ I 1 θ)).val x ![u, w] =
          r / 4 * (cliffordTwoForm c J χ x u w - ω₀.val x ![u, w]) + η.val x ![u, w]) →
      (∀ x (u w : TangentSpace I x), |η.val x ![u, w]| ≤ Λ * ‖u‖ * ‖w‖) →
      (∀ x (u w v : TangentSpace I x), |(leviCivitaConnection I M).derivBilinearTensor
        (SmoothBundleForm.toBilinearSection η) x u w v| ≤ Λ * ‖u‖ * ‖w‖ * ‖v‖) →
      (∀ x (u w : TangentSpace I x),
        |(mextDerivₗ I 1 (SmoothForm.codifferential oM rfl η)).val x ![u, w]| ≤ Λ * ‖u‖ * ‖w‖) →
      ∀ x, let cov' := (cov.addOneForm (smulRightOneForm θ J)).projected P
        cov'.innerCovariantDerivative (fun y ↦ P y (χ y)) (fun y ↦ P y (χ y)) x +
            r * cov'.innerCovariantDerivative (fun y ↦ χ y - P y (χ y))
              (fun y ↦ χ y - P y (χ y)) x ≤
          C * r * max (1 - ‖P x (χ x)‖ ^ 2) 0 + C := by
  -- The coarse bounds include an integral, for which `M` gets its Borel σ-algebra.
  borelize M
  -- The bounds on the background, by compactness, and on the curvature of a solution.
  obtain ⟨p, hp, C_V, hC_V₀, C₁, hC₁₀, C_T, hC_T₀, hp', hC_V, hC₁, hC_T⟩ :=
    exists_background_bounds hJs hJp hP hPJ
  obtain ⟨K, hK₀, r₁, hr₁, hK⟩ := exists_forall_abs_mextDerivₗ_le o hQ hρ h₂ oM hcov hcomp hcd hJs
    hJp hτo hκc hκJ hP hPadj hPP hPJ hδ hΩω hkl hΩ hΩ₂ hPκ hΛ
  obtain ⟨B, hB, D, hD₀, L, hL, r₂, hr₂, hcoarse⟩ :=
    exists_forall_coarse_bounds_of_diracOperator_eq_zero o hQ hρ h₂ oM hcov hcomp hcd hJs hJp hτo
      hκc hκJ hP hPadj hPP hPJ hδ hΩω hΩ hΩ₂ hPκ hΛ
  set q := 8 * (C₁ + Λ / 2 + (C_V + Λ / 2) * (1 + 3 * p))
  have hq : 0 ≤ q := by positivity
  set q' := 4 * C₁ + 4 * Λ + 3 * (1 + 3 * p)
  have : 0 ≤ q' := by positivity
  obtain ⟨b, hb⟩ : ∃ b, b = p + L + (C_V + K) + q + q' + C_T := ⟨_, rfl⟩
  have hTb : C_T ≤ b := by linarith
  refine ⟨gradientConst (finrank ℝ E) (B + D) b, by
      have : 0 ≤ b := hC_T₀.trans hTb
      unfold gradientConst
      positivity,
    max (max r₁ r₂) B, lt_max_of_lt_left (lt_max_of_lt_left hr₁),
    fun r hr θ η χ hχ hχ₀ hD hF hη hη₁ hdη x ↦ ?_⟩
  simp only [max_le_iff] at hr
  obtain ⟨⟨hr₁, hr₂'⟩, hrB⟩ := hr
  have hr1 : 1 ≤ r := hr₂.trans hr₂'
  have hr₀ : 0 < r := by linarith
  obtain ⟨hs, ht, hW, -⟩ := hcoarse r hr₂' θ η.val χ hχ hχ₀ hD hF hη
  have hχ₂ (x : M) : ‖χ x‖ ^ 2 ≤ 2 := by linarith [hs x, (div_le_one hr₀).2 hrB]
  exact innerCovariantDerivative_add_mul_le_of_bounds o hQ hρ h₂ oM hcov hcomp hcd hJs hJp hτo hκc
    hκJ hP hPadj hPP hδ hΩω hkl hPκ (b := b) (C := B + D) (p := p) (L := L) (K := K) hr1 hΛ hC_V₀
    hC₁₀ hp (by linarith) (by linarith) (by linarith) (show q ≤ b by linarith)
    (show q' ≤ b by linarith)
    hC_V hC₁ (fun x u v w ↦ (hC_T x u v w).trans (by gcongr)) (hp' θ) hχ hχ₀ hD
    hF hη hη₁ (hK r hr₁ hr1 θ η χ hχ hχ₀ hD hF hη hdη hχ₂) hχ₂
    (fun x ↦ (hs x).trans (by gcongr; exact le_add_of_nonneg_right hD₀))
    (fun x ↦ (ht x).trans (by gcongr <;> exact le_add_of_nonneg_left hB)) hW x

/-- **Coercivity of the gradient of a solution near the vacuum** (Taubes). In the setting of
`exists_forall_innerCovariantDerivative_add_mul_le_of_diracOperator_eq_zero`, for every `Λ ≥ 0`
there are constants `K` and `r₀` with the following property. Let `r ≥ r₀`, let `(χ, θ)` be a
solution of the Dirac and curvature equations with `|η| ≤ Λ` and `|∇η| ≤ Λ`, and write `φ = P χ`
and `β = χ - P χ`. Let `x` be a point at which `∇ᴾ_v φ` lies on the complex line of `φ`, and let
`q ≥ 1` with `K q ≤ r` bound `r |1 - |φ|²|`, `r |β|` and `|dθ|` at `x`. Then
`S = |∇ᴾφ|² + |∇ᴾβ|²` satisfies at `x`

`S ≤ (4 / r) Δ S + K (q / r)²`.

The constants do not depend on `r`, `θ`, `η`, `χ`, `x` and `q`. -/
theorem exists_forall_innerCovariantDerivative_add_le_mul_laplaceBeltrami_add
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K ≥ 1, ∃ r₀ > 0, ∀ r, r₀ ≤ r →
      ∀ (θ : SmoothForm I M ℝ 1) (η : SmoothForm I M ℝ 2) (χ : Π y : M, V y),
      CMDiff ∞ (T% χ) → (∀ x, κ x (χ x) ∈ positiveHalfSpinors o ρ) →
      (∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c χ x = 0) →
      (∀ x (u w : TangentSpace I x),
        (mextDerivₗ I 1 θ + SmoothForm.hodgeStar oM rfl (mextDerivₗ I 1 θ)).val x ![u, w] =
          r / 4 * (cliffordTwoForm c J χ x u w - ω₀.val x ![u, w]) + η.val x ![u, w]) →
      (∀ x (u w : TangentSpace I x), |η.val x ![u, w]| ≤ Λ * ‖u‖ * ‖w‖) →
      (∀ x (u w v : TangentSpace I x), |(leviCivitaConnection I M).derivBilinearTensor
        (SmoothBundleForm.toBilinearSection η) x u w v| ≤ Λ * ‖u‖ * ‖w‖ * ‖v‖) →
      let cov' := (cov.addOneForm (smulRightOneForm θ J)).projected P
      let φ : Π y : M, V y := fun y ↦ P y (χ y)
      let β : Π y : M, V y := fun y ↦ χ y - P y (χ y)
      ∀ x, (∀ v, ⟪φ x, cov' φ x v⟫_ℝ ^ 2 + ⟪J x (φ x), cov' φ x v⟫_ℝ ^ 2 =
          ‖φ x‖ ^ 2 * ‖cov' φ x v‖ ^ 2) →
        ∀ q, 1 ≤ q → K * q ≤ r → r * |1 - ‖φ x‖ ^ 2| ≤ q → r * ‖β x‖ ≤ q →
          (∀ u w : TangentSpace I x, |(mextDerivₗ I 1 θ).val x ![u, w]| ≤ q * ‖u‖ * ‖w‖) →
          cov'.innerCovariantDerivative φ φ x + cov'.innerCovariantDerivative β β x ≤
            4 / r * laplaceBeltrami I
              (cov'.innerCovariantDerivative φ φ + cov'.innerCovariantDerivative β β) x +
                K * (q / r) ^ 2 := by
  -- The coarse bounds include an integral, for which `M` gets its Borel σ-algebra.
  borelize M
  -- The bounds on the background, by compactness.
  obtain ⟨p, hp, C_V, hC_V₀, C₁, hC₁₀, C_T, hC_T₀, hp', hC_V, hC₁, hC_T⟩ :=
    exists_background_bounds hJs hJp hP hPJ
  obtain ⟨B₀, -, D, -, L, hL, r₁, hr₁, hcoarse⟩ :=
    exists_forall_coarse_bounds_of_diracOperator_eq_zero o hQ hρ h₂ oM hcov hcomp hcd hJs hJp hτo
      hκc hκJ hP hPadj hPP hPJ hδ hΩω hΩ hΩ₂ hPκ hΛ
  set e := 8 * (C₁ + Λ / 2 + (C_V + Λ / 2) * (1 + 3 * p))
  have he : 0 ≤ e := by positivity
  obtain ⟨b, hb⟩ : ∃ b, b = p + L + e + (4 * C₁ + 4 * Λ) + C_T := ⟨_, rfl⟩
  have hTb : C_T ≤ b := by linarith
  have hb₀ : 0 ≤ b := hC_T₀.trans hTb
  set B := 300 * (finrank ℝ E + 1) * (1 + 6 * b) ^ 3
  set K := 128 * ((1 + finrank ℝ E) ^ 2 * (1 + B) ^ 2) ^ 2 * B ^ 2
  have hK : 0 ≤ K := by positivity
  refine ⟨(K + 1) * (C_V + 1) ^ 2, one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_pow₀ (by linarith)), max r₁ B₀, lt_max_of_lt_left (by linarith),
    fun r hr θ η χ hχ hχ₀ hD hF hη hη₁ x hline q hq hKq hφ₁ hβ₁ hdθ ↦ ?_⟩
  obtain ⟨hr₁', hrB⟩ := max_le_iff.1 hr
  have hr₀ : 0 < r := by linarith
  obtain ⟨hs, -, hW, -⟩ := hcoarse r hr₁' θ η.val χ hχ hχ₀ hD hF hη
  have hKq' : (K + 1) * ((C_V + 1) * q) ≤ r := by
    refine le_trans ?_ hKq
    rw [← mul_assoc]
    gcongr
    exact le_self_pow₀ (by linarith) two_ne_zero
  refine (innerCovariantDerivative_add_le_mul_laplaceBeltrami_add_of_bounds o hQ hρ h₂ oM hcov
    hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hδ hΩω (Fact.out : finrank ℝ U = 4).symm hPκ
    (b := b) hΛ hC_V₀ hC₁₀ hp (by linarith) (by linarith) (show e ≤ b by linarith) (by linarith)
    hC_V hC₁ (fun x u v w ↦ (hC_T x u v w).trans (by gcongr)) le_rfl
    (le_add_of_nonneg_right zero_le_one) (hp' θ) hχ hχ₀ hD hF hη hη₁
    (fun x ↦ by linarith [hs x, (div_le_one hr₀).2 hrB]) hW
    (fun s ↦ congrArg (fun T : V x →L[ℝ] V x ↦ T s) (hPJ x)) hq hKq' hφ₁ hβ₁ hdθ hline).trans_eq ?_
  ring

end Solutions

end TauCeti.SeibergWitten
