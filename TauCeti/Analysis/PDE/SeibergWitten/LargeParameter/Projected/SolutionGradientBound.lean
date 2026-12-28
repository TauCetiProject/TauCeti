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
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.AntiSelfDual
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.GradientBound
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.RemainderDerivative
import TauCeti.Data.Fin.VecNotation
import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.LeviCivita
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bound
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Bound
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Codifferential
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.CliffordTwoForm.Codifferential
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism.ScalarOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.DifferentialOperator
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative.Hom
import TauCeti.LinearAlgebra.CliffordAlgebra.Hermitian.Basic
import TauCeti.Topology.VectorBundle.ContinuousSection
import TauCeti.Topology.VectorBundle.Riemannian.OperatorNorm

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

The file `Projected/GradientBound.lean` proves this estimate for solutions of the vector equation
`∇'*∇'χ + (r / 4) (|χ|² - 1) χ + (r / 2) β + ϱ = 0`, given bounds on the background and on the
connection `∇'`. Since `∇'` depends on the solution, these have to be proved uniformly:

* `P` and its derivatives commute with `J`, so the derivatives of `P` for `∇'` are those for `∇`,
  and are bounded by compactness;
* the curvature of `∇'` is that of `∇` plus `dθ ⊗ J`, and `dθ` is of size `r`, by the curvature
  equation for its self-dual part and the coarse bound for its anti-self-dual part;
* the divergence of the curvature of `∇'` is that of `∇` plus `d*dθ ⊗ J`. As `dθ` is closed and `ω₀`
  is coclosed, `d*dθ = d*((r / 4) σ_χ + η)`, and `(d*σ_χ)(a) = -2 ⟪J χ, ∇'_a χ⟫`, so it is at most
  `(r / 2) |χ| |∇'χ|` up to a constant;
* the remainder `ϱ` satisfies `|ϱ| ≤ C |χ|` and `|∇'ϱ| ≤ C (|χ| + |∇'χ|)`, by
  `TauCeti.SeibergWitten.norm_covariantDerivative_le_of_eq_sum_sum`;
* `|χ|² ≤ 1 + C / r` and `|β|² ≤ (C / r) w₊ + C / r²`, by
  `TauCeti.SeibergWitten.coarse_bounds_of_diracOperator_eq_zero`.

## Main results

* `TauCeti.SeibergWitten.exists_forall_gradient_bound_of_diracOperator_eq_zero`: the gradient bound,
  with constants independent of the solution.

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

/-! ### Bounds from compactness -/

omit [FiniteDimensional ℝ E] [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ F V] [ContMDiffCovariantDerivative cov ∞] in
/-- The derivative of a smooth field of endomorphisms commuting with `J` is the same for `∇` and for
`∇ + θ ⊗ J`. -/
private theorem hom_addOneForm_smulRightOneForm_eq (θ : SmoothForm I M ℝ 1)
    {A : Π x : M, V x →L[ℝ] V x} (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (A x)))
    (hAJ : ∀ x, (A x).comp (J x) = (J x).comp (A x)) :
    (cov.addOneForm (smulRightOneForm θ J)).hom (cov.addOneForm (smulRightOneForm θ J)) A =
      cov.hom cov A :=
  funext fun x ↦ hom_addOneForm_smulRightOneForm cov θ J ((hA x).mdifferentiableAt (by simp))
    (hAJ x)

/-- On a compact manifold the derivatives of a smooth field `P` of endomorphisms that enter the
gradient bound are bounded, with one constant for all the connections `∇ + θ ⊗ J`: since `P` and
its derivatives commute with the parallel field `J`, their derivatives do not depend on `θ`. -/
private theorem exists_forall_norm_hom_le
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
    (hJp : ∀ x, cov.hom cov J x = 0)
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x)))
    (hPJ : ∀ x, (P x).comp (J x) = (J x).comp (P x)) :
    ∃ p ≥ 0, (∀ x, ‖cov.hom cov P x‖ ≤ p) ∧
      (∀ x, ‖(cov.hom cov).roughLaplacian (∇ᵀ) P x‖ ≤ p) ∧ ∀ θ : SmoothForm I M ℝ 1,
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
      let cov' := cov.addOneForm (smulRightOneForm θ J)
      (∀ x, ‖cov'.hom cov' P x‖ ≤ p) ∧
      (∀ x u w, ‖(∇ᵀ).hom (cov'.hom cov') (cov'.hom cov' P) x u w‖ ≤ p * ‖u‖ * ‖w‖) ∧
      (∀ x, ‖(cov'.hom cov').roughLaplacian (∇ᵀ) P x‖ ≤ p) ∧
      ∀ x, ‖cov'.hom cov' ((cov'.hom cov').roughLaplacian (∇ᵀ) P) x‖ ≤ p := by
  have : IsContinuousRiemannianBundle F V :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  -- Cache the nested operator norms to bound instance search for the Hom-bundle evaluations.
  let _ : NormedAddCommGroup (F →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (F →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup (E →L[ℝ] F →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (E →L[ℝ] F →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
  let _ (x : M) : NormedAddCommGroup (V x →L[ℝ] V x) := ContinuousLinearMap.toNormedAddCommGroup
  let _ (x : M) : NormedSpace ℝ (V x →L[ℝ] V x) := ContinuousLinearMap.toNormedSpace
  let _ (x : M) : NormedAddCommGroup (TangentSpace I x →L[ℝ] V x →L[ℝ] V x) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ (x : M) : NormedSpace ℝ (TangentSpace I x →L[ℝ] V x →L[ℝ] V x) :=
    ContinuousLinearMap.toNormedSpace
  have hD₁ := (cov.hom cov).contMDiff_covariantDerivative (n := ∞) (by simpa using hP)
  have hD₂ := ((∇ᵀ).hom (cov.hom cov)).contMDiff_covariantDerivative (n := ∞) (by simpa using hD₁)
  have hD₃ := (cov.hom cov).contMDiff_roughLaplacian (∇ᵀ) P
  have hD₄ := (cov.hom cov).contMDiff_covariantDerivative (n := ∞) (by simpa using hD₃)
  obtain ⟨p₁, hp₁, h₁⟩ := ContinuousSection.exists_forall_norm_le hD₁.continuous
  obtain ⟨p₂, hp₂, h₂⟩ := ContinuousSection.exists_forall_norm_le (F := E →L[ℝ] E →L[ℝ] F →L[ℝ] F)
    (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] V x →L[ℝ] V x) hD₂.continuous
  obtain ⟨p₃, hp₃, h₃⟩ := ContinuousSection.exists_forall_norm_le hD₃.continuous
  obtain ⟨p₄, hp₄, h₄⟩ := ContinuousSection.exists_forall_norm_le hD₄.continuous
  refine ⟨p₁ + p₂ + p₃ + p₄, by positivity, fun x ↦ by linarith [h₁ x],
    fun x ↦ by linarith [h₃ x], fun θ ↦ ?_⟩
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  intro cov'
  have hΔ := roughLaplacian_hom_addOneForm_smulRightOneForm cov (∇ᵀ) θ hJs hJp hP hPJ
  refine ⟨fun x ↦ ?_, fun x u w ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hom_addOneForm_smulRightOneForm_eq θ hP hPJ]
    linarith [h₁ x]
  · rw [← secondCovariantDerivative_eq_hom_apply _ _ hP,
      secondCovariantDerivative_hom_addOneForm_smulRightOneForm cov (∇ᵀ) θ hJs hJp hP hPJ,
      secondCovariantDerivative_eq_hom_apply _ _ hP]
    refine (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right
      (((ContinuousLinearMap.le_opNorm _ u).trans (mul_le_mul_of_nonneg_right (h₂ x)
        (norm_nonneg u))).trans ?_) (norm_nonneg w))
    gcongr
    linarith
  · rw [hΔ]
    linarith [h₃ x]
  · rw [hΔ, hom_addOneForm_smulRightOneForm_eq θ hD₃
      (roughLaplacian_hom_comp_comm cov (∇ᵀ) hP hJs hJp hPJ)]
    linarith [h₄ x]

/-! ### First-order bounds at a solution -/

omit [CompactSpace M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ F V] [ContMDiffCovariantDerivative cov ∞] in
/-- The derivative of `χ = φ + β` is bounded by the projected derivatives of its components. -/
private theorem norm_add_apply_le_projected {x : M} (hPP : ∀ u, P x (P x u) = P x u)
    (hPadj : ∀ u w : V x, ⟪P x u, w⟫ = ⟪u, P x w⟫) {p : ℝ} (hp : ‖cov.hom cov P x‖ ≤ p)
    {φ β : Π y : M, V y} (hφ : MDiffAt (T% φ) x) (hβ : MDiffAt (T% β) x) (v : TangentSpace I x) :
    ‖cov (φ + β) x v‖ ≤ (1 + 3 * p) *
      (√((cov.projected P).innerCovariantDerivative φ φ x) +
        √((cov.projected P).innerCovariantDerivative β β x) + ‖φ x‖ + ‖β x‖) * ‖v‖ := by
  have hp₀ : 0 ≤ p := (ContinuousLinearMap.opNorm_nonneg _).trans hp
  have h (s : Π y : M, V y) : ‖cov s x v‖ ≤
      (√((cov.projected P).innerCovariantDerivative s s x) + 3 * p * ‖s x‖) * ‖v‖ :=
    (cov.norm_apply_le_sqrt_innerCovariantDerivative_projected_add hPP hPadj s v).trans
      (by gcongr)
  rw [cov.isCovariantDerivativeOnUniv.add hφ hβ, add_apply]
  refine (norm_add_le _ _).trans ((add_le_add (h φ) (h β)).trans ?_)
  rw [← add_mul]
  gcongr
  have := Real.sqrt_nonneg ((cov.projected P).innerCovariantDerivative φ φ x)
  have := Real.sqrt_nonneg ((cov.projected P).innerCovariantDerivative β β x)
  nlinarith [norm_nonneg (φ x), norm_nonneg (β x), mul_nonneg hp₀ (add_nonneg ‹0 ≤ √_› this)]

open SmoothForm in
omit [CompactSpace M] in
/-- **The codifferential of the curvature at a solution.** If `D' χ = 0` and
`dθ + ⋆dθ = (r / 4) (σ_χ - ω₀) + η` with `ω₀` coclosed and `|∇η| ≤ Λ`, then
`|(d*dθ)(a)| ≤ ((r / 2) |χ| |∇'_a χ| + 4 Λ |a|)`. -/
private theorem abs_codifferential_mextDerivₗ_le (hcov : cov.IsMetricCompatible)
    (hcomp : ∀ x, cov.IsCliffordCompatibleAt (∇ᵀ) c x)
    (hcd : ∀ {x : M} {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
      MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
    (hskew : ∀ x (v : TangentSpace I x) (s t : V x), ⟪c x v s, t⟫ = -⟪s, c x v t⟫)
    (hcl : ∀ x (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
    (hJskew : ∀ x (s t : V x), ⟪J x s, t⟫ = -⟪s, J x t⟫)
    (hJn : ∀ x (s : V x), ‖J x s‖ = ‖s‖)
    (hJc : ∀ x (v : TangentSpace I x) (s : V x), J x (c x v s) = c x v (J x s))
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
    (hJp : ∀ x, cov.hom cov J x = 0) (oM : Manifold.Orientation I M (Fin (2 + 2)))
    {ω₀ : SmoothForm I M ℝ 2}
    (hδ : SmoothForm.codifferential oM (show 1 + 1 + 2 = 2 + 2 from rfl) ω₀ = 0)
    {r Λ : ℝ} (hr : 0 < r) {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
    {χ : Π y : M, V y} (hχ : CMDiff ∞ (T% χ))
    (hD : ∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c χ x = 0)
    (hF : ∀ x (u w : TangentSpace I x),
      (mextDerivₗ I 1 θ + SmoothForm.hodgeStar oM rfl (mextDerivₗ I 1 θ)).val x ![u, w] =
        r / 4 * (cliffordTwoForm c J χ x u w - ω₀.val x ![u, w]) + η.val x ![u, w])
    (hdη : ∀ x (u w v : TangentSpace I x), |(∇ᵀ).derivBilinearTensor
      (SmoothBundleForm.toBilinearSection η) x u w v| ≤ Λ * ‖u‖ * ‖w‖ * ‖v‖)
    (x : M) (a : TangentSpace I x) :
    |(SmoothForm.codifferential oM (show 1 + 1 + 2 = 2 + 2 from rfl) (mextDerivₗ I 1 θ)).val x
        ![a]| ≤ r / 2 * ‖χ x‖ * ‖cov.addOneForm (smulRightOneForm θ J) χ x a‖ + 4 * Λ * ‖a‖ := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  set cov' := cov.addOneForm (smulRightOneForm θ J)
  set G := mextDerivₗ I 1 θ
  -- `S` is the Clifford two-form of `χ`, as a smooth form.
  let S : SmoothForm I M ℝ 2 := (4 / r) • (G + SmoothForm.hodgeStar oM rfl G - η) + ω₀
  have hS (y : M) (u w : TangentSpace I y) : S.val y ![u, w] = cliffordTwoForm c J χ y u w := by
    have h := hF y u w
    simp only [S, SetLike.val_smul, Submodule.coe_add, Submodule.coe_sub, Pi.smul_apply,
      Pi.add_apply, Pi.sub_apply, smul_apply, _root_.add_apply, _root_.sub_apply,
      smul_eq_mul] at h ⊢
    rw [h]
    field_simp
    ring
  have hsum : G + SmoothForm.hodgeStar oM rfl G = (r / 4) • S - (r / 4) • ω₀ + η := by
    simp only [S, smul_add, smul_smul]
    rw [show r / 4 * (4 / r) = 1 by field_simp, one_smul]
    abel
  have hJpar (y : M) : cov'.hom cov' J y = 0 := by
    rw [hom_addOneForm_smulRightOneForm cov θ J ((hJs y).mdifferentiableAt (by simp)) rfl, hJp y]
  have hdS := codifferential_cliffordTwoForm_apply_eq_neg_two_mul_phaseForm_of_diracOperator_eq_zero
    (hcov.addOneForm_smulRightOneForm θ hJskew)
    (fun y ↦ (isCliffordCompatibleAt_iff _ _ _).2 fun Y t hY ht v ↦
      addOneForm_smulRightOneForm_clifford_apply θ (hJc y)
        ((isCliffordCompatibleAt_iff _ _ _).1 (hcomp y) hY ht v)) hcd hskew hcl hJskew hJc hJs hJpar
    hχ hD oM (show 1 + 1 + 2 = 2 + 2 from rfl) hS x a
  have hdη' : |(SmoothForm.codifferential oM (show 1 + 1 + 2 = 2 + 2 from rfl) η).val x ![a]| ≤
      4 * Λ * ‖a‖ := by
    have hdim : finrank ℝ (TangentSpace I x) = 4 := (oM.fact_finrank_tangentSpace x).out
    set b := stdOrthonormalBasis ℝ (TangentSpace I x)
    rw [SmoothForm.codifferential_apply_eq_neg_divergenceBilinearTensor oM _ η
      (fun y u w ↦ (SmoothBundleForm.toBilinearSection_apply_apply η y u w).symm),
      divergenceBilinearTensor_apply_eq_sum _ _ b, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
      hdη x (b i) a (b i)).trans_eq ?_)
    simp only [b.orthonormal.1, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      hdim, nsmul_eq_mul]
    push_cast
    ring
  rw [SmoothForm.codifferential_eq_of_add_hodgeStar_eq oM rfl
    (LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 1) θ) hsum]
  simp only [map_add, map_sub, map_smul, hδ, smul_zero, sub_zero, Submodule.coe_add,
    SetLike.val_smul, Pi.add_apply, Pi.smul_apply, _root_.add_apply, smul_apply, smul_eq_mul]
  rw [hdS, phaseForm_apply]
  refine (abs_add_le _ _).trans (add_le_add ?_ hdη')
  have h := abs_real_inner_le_norm (J x (χ x)) (cov' χ x a)
  rw [hJn] at h
  rw [show r / 4 * (-2 * ⟪J x (χ x), cov' χ x a⟫) = -(r / 2 * ⟪J x (χ x), cov' χ x a⟫) by ring,
    abs_neg, abs_mul, abs_of_pos (half_pos hr), mul_assoc]
  gcongr

omit [CompactSpace M] [IsContMDiffRiemannianBundle I ∞ F V] in
/-- **The divergence of the curvature at a solution.** If `|∇R| ≤ C₁` for the curvature `R` of the
reference connection, `|χ|² ≤ 2` and `|(d*dθ)(a)| ≤ (r / 2) |χ| |∇'_a χ| + 4 Λ |a|`, then the
divergence of the curvature of `∇' = ∇ + θ ⊗ J` is at most
`(4 C₁ + 4 Λ + 3 (1 + 3 p)) r (|∇ᴾφ| + |∇ᴾβ| + 1)`, for `χ = φ + β` and `|∇'P| ≤ p`. -/
private theorem norm_sum_derivCurvatureTensor_le
    (hJn : ∀ x (s : V x), ‖J x s‖ = ‖s‖)
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
    (hJp : ∀ x, cov.hom cov J x = 0) (oM : Manifold.Orientation I M (Fin (2 + 2)))
    (θ : SmoothForm I M ℝ 1) {φ β : Π y : M, V y} {x : M} {p r C₁ Λ d₁ d₂ : ℝ} (hp : 0 ≤ p)
    (hr : 1 ≤ r) (hC₁ : 0 ≤ C₁) (hΛ : 0 ≤ Λ) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hφ₂ : ‖φ x‖ ≤ 3 / 2) (hβ₂ : ‖β x‖ ≤ 3 / 2) (hχ₂ : ‖(φ + β) x‖ ≤ 3 / 2)
    (hdR : ∀ (v u w : TangentSpace I x) (s : V x),
      ‖cov.derivCurvatureTensor (∇ᵀ) x v u w s‖ ≤ C₁ * ‖v‖ * ‖u‖ * ‖w‖ * ‖s‖)
    (hd : ∀ v, ‖cov.addOneForm (smulRightOneForm θ J) (φ + β) x v‖ ≤
      (1 + 3 * p) * (d₁ + d₂ + ‖φ x‖ + ‖β x‖) * ‖v‖)
    (hθ : ∀ a : TangentSpace I x,
      |(SmoothForm.codifferential oM (show 1 + 1 + 2 = 2 + 2 from rfl) (mextDerivₗ I 1 θ)).val x
        ![a]| ≤ r / 2 * ‖(φ + β) x‖ * ‖cov.addOneForm (smulRightOneForm θ J) (φ + β) x a‖ +
          4 * Λ * ‖a‖) (u : TangentSpace I x) (s : V x) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    ‖∑ i, (cov.addOneForm (smulRightOneForm θ J)).derivCurvatureTensor (∇ᵀ) x
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) u
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) s‖ ≤
      (4 * C₁ + 4 * Λ + 3 * (1 + 3 * p)) * r * (d₁ + d₂ + 1) * ‖u‖ * ‖s‖ := by
  have hdim : finrank ℝ (TangentSpace I x) = 4 := (oM.fact_finrank_tangentSpace x).out
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have h₁ : ‖∑ i, cov.derivCurvatureTensor (∇ᵀ) x (b i) u (b i) s‖ ≤ 4 * C₁ * ‖u‖ * ‖s‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hdR (b i) u (b i) s).trans_eq ?_)
    simp only [b.orthonormal.1, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      hdim, nsmul_eq_mul]
    push_cast
    ring
  have h₂ : r / 2 * ‖(φ + β) x‖ * ‖cov.addOneForm (smulRightOneForm θ J) (φ + β) x u‖ ≤
      3 * (1 + 3 * p) * r * (d₁ + d₂ + 1) * ‖u‖ := by
    calc _ ≤ r / 2 * (3 / 2) * ((1 + 3 * p) * (d₁ + d₂ + 3 / 2 + 3 / 2) * ‖u‖) := by
          gcongr
          refine (hd u).trans ?_
          gcongr
      _ = 3 / 4 * (1 + 3 * p) * r * (d₁ + d₂ + 3) * ‖u‖ := by ring
      _ ≤ 3 / 4 * (1 + 3 * p) * r * (4 * (d₁ + d₂ + 1)) * ‖u‖ := by gcongr; linarith
      _ = _ := by ring
  have h₃ : (4 * C₁ + 4 * Λ) * ‖u‖ ≤ (4 * C₁ + 4 * Λ) * (r * (d₁ + d₂ + 1)) * ‖u‖ := by
    gcongr
    exact le_mul_of_one_le_right (by positivity) (by nlinarith)
  rw [cov.sum_derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_codifferential_smul θ hJs hJp
    oM (show 1 + 1 + 2 = 2 + 2 from rfl) x b u s]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, hJn]
  calc _ ≤ 4 * C₁ * ‖u‖ * ‖s‖ +
          (3 * (1 + 3 * p) * r * (d₁ + d₂ + 1) * ‖u‖ + 4 * Λ * ‖u‖) * ‖s‖ := by
        gcongr
        exact (hθ u).trans (by gcongr)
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

section Solutions

attribute [local instance] finiteDimensional_of_finrank_four

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} (o : Orientation ℝ U (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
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

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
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
    rw [← (κ x).norm_map, hκJ, norm_smul, Complex.norm_I, (κ x).norm_map]
  have h := norm_covariantDerivative_le_of_eq_sum_sum hcomp hcd hJs hJp
    (fun v s ↦ (norm_apply_apply_of_isometry hQ hρ (τ := (τ x).toLinearIsometry)
      (κ := (κ x).toLinearIsometry) (hκc x) v s).le) hJn
    (apply_apply_comm_of_isometry (κ := (κ x).toLinearIsometry) (hκc x) (hκJ x)) θ η
    ((hχ x).mdifferentiableAt (by simp)) (hϱ' x) (stdOrthonormalBasis ℝ (TangentSpace I x))
    (Filter.Eventually.of_forall fun y b ↦ neg_eq_of_add_eq_zero_right
      (roughLaplacian_add_smul_add_smul_add_sum_sum_eq_zero_of_diracOperator_eq_zero o hQ hρ h₂ oM
        hcomp hcd hJs hJp (hτo y) (hκc y) (hκJ y) (hΩω y) hkl (hPκ y) hχ (hχ₀ y)
        (Filter.Eventually.of_forall hD) (hF y) b))
    (hC_V x) (hC₁ x) (hη x) (hη₁ x) v
  rw [Fintype.card_fin, hdim] at h
  exact h.trans_eq (by norm_num)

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
      oM hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hδ hΩω hkl hΩ hΩ₂ hPκ hΛ
  refine ⟨√6 / 2 * (1 / 2 + (Λ + 1)) + (1 + C + C), by positivity, r₀, hr₀,
    fun r hr hr₁ θ η χ hχ hχ₀ hD hF hη hdη hχ₂ x u w ↦ ?_⟩
  have hF' (y : M) (u w : TangentSpace I y) :
      (mextDerivₗ I 1 θ + SmoothForm.hodgeStar oM rfl (mextDerivₗ I 1 θ)).val y ![u, w] =
        r / 4 * cliffordTwoForm c J χ y u w + (η - (r / 4) • ω₀).val y ![u, w] := by
    rw [hF y u w]
    simp only [AddSubgroupClass.coe_sub, SetLike.val_smul, Pi.sub_apply, Pi.smul_apply, sub_apply,
      smul_apply, smul_eq_mul]
    ring
  have hG := sqrt_alternatingFormInner_self_le_add_antiSelfDualPart (c := c) (J := J)
    (fun x ↦ inner_apply_apply_eq_neg_inner_apply_apply_of_isometry hρ
      (κ := (κ x).toLinearIsometry) (hκc x))
    (fun x ↦ apply_apply_self_eq_neg_inner_smul_of_isometry hQ (τ := (τ x).toLinearIsometry)
      (κ := (κ x).toLinearIsometry) (hκc x))
    (fun x ↦ inner_apply_eq_neg_inner_apply_of_isometry (κ x).toLinearIsometry (hκJ x))
    (fun x ↦ apply_apply_eq_neg_of_isometry (κ x).toLinearIsometry (hκJ x))
    oM (by linarith) hF' x (Z := (Λ + 1) * r) (by positivity)
    fun u w ↦ abs_sub_smul_apply_le hΩω hΩ₂ hr₁ hΛ (hη x u w)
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

omit [MeasurableSpace M] [BorelSpace M] hPJ hΩ hΩ₂ in
/-- **The gradient bound at one solution.** Taubes's gradient bound for a solution with parameter
`r ≥ 1`, from bounds on the reference connection, on the projection `P` for `∇' = ∇ + θ ⊗ J`, on
the curvature `dθ`, and the coarse bounds on `χ`. The constant is that of
`gradient_bound_of_roughLaplacian_add_eq_zero` for one `b` which dominates all the bounds. -/
private theorem gradient_bound_of_bounds {b C p r C_V C₁ L K Λ : ℝ} (hr : 1 ≤ r) (hΛ : 0 ≤ Λ)
    (hC_V₀ : 0 ≤ C_V) (hC₁₀ : 0 ≤ C₁) (hp : 0 ≤ p) (hpb : p ≤ b) (hLb : L ≤ b)
    (hVb : C_V + K ≤ b) (hϱb : 8 * (C₁ + Λ / 2 + (C_V + Λ / 2) * (1 + 3 * p)) ≤ b)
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
  obtain ⟨hϱ, hdϱ⟩ := norm_covariantDerivative_remainder_le o hQ hρ h₂ oM hcomp hcd hJs hJp hτo hκc
    hκJ hP hΩω hkl hPκ hC_V hC₁ hχ hχ₀ hD hF hη hη₁
  have hJskew (x : M) := inner_apply_eq_neg_inner_apply_of_isometry (κ x).toLinearIsometry (hκJ x)
  have hJn (x : M) (s : V x) : ‖J x s‖ = ‖s‖ := by
    rw [← (κ x).norm_map, hκJ, norm_smul, Complex.norm_I, one_mul, (κ x).norm_map]
  have hφ : CMDiff ∞ (T% (fun y ↦ P y (χ y))) := hP.clm_bundle_apply hχ
  have hβ : CMDiff ∞ (T% (fun y ↦ χ y - P y (χ y))) := hχ.sub_section hφ
  have hsum : (fun y ↦ P y (χ y)) + (fun y ↦ χ y - P y (χ y)) = χ :=
    funext fun y ↦ add_sub_cancel _ _
  have hpyth (y : M) : ‖P y (χ y)‖ ^ 2 + ‖χ y - P y (χ y)‖ ^ 2 = ‖χ y‖ ^ 2 := by
    rw [(⟨LinearMap.ext (hPP y), hPadj y⟩ :
      (P y : V y →ₗ[ℝ] V y).IsSymmetricProjection).norm_sq_eq_add_norm_sq (χ y)]
    simp
  have hθ := abs_codifferential_mextDerivₗ_le hcov hcomp hcd
    (fun x ↦ inner_apply_apply_eq_neg_inner_apply_apply_of_isometry hρ
      (κ := (κ x).toLinearIsometry) (hκc x))
    (fun x ↦ apply_apply_self_eq_neg_inner_smul_of_isometry hQ (τ := (τ x).toLinearIsometry)
      (κ := (κ x).toLinearIsometry) (hκc x)) hJskew hJn
    (fun x ↦ apply_apply_comm_of_isometry (κ := (κ x).toLinearIsometry) (hκc x) (hκJ x))
    hJs hJp oM hδ (by linarith) hχ hD hF hη₁
  have hd (y : M) := norm_add_apply_le_projected (hPP y) (hPadj y) (hp'.1 y)
    ((hφ y).mdifferentiableAt (by simp)) ((hβ y).mdifferentiableAt (by simp))
  have hb : 0 ≤ b := hp.trans hpb
  have hle {t : ℝ} {y : M} (h : t ^ 2 ≤ ‖χ y‖ ^ 2) : t ≤ 3 / 2 :=
    (abs_le_of_sq_le_sq' (by linarith [hχ₂ y]) (by norm_num)).2
  refine gradient_bound_of_roughLaplacian_add_eq_zero
    (hcov.addOneForm_smulRightOneForm θ hJskew) hP hPP hPadj hφ hβ hϱ (fun y ↦ hPP y _)
    (fun y ↦ by rw [map_sub, hPP, sub_self]) (fun y ↦ ?_) hr (fun y ↦ (hp'.1 y).trans hpb)
    (fun y u w ↦ (hp'.2.1 y u w).trans (by gcongr)) (fun y ↦ (hp'.2.2.1 y).trans hpb)
    (fun y ↦ (hp'.2.2.2 y).trans hpb) (fun y ↦ ?_) (fun y ↦ ?_) (fun y u v s ↦ ?_) hRT
    (fun y u s ↦ ?_) (fun y ↦ (hpyth y).trans_le (hs y)) ht x
  · rw [hsum, add_sub_cancel]
    exact add_neg_cancel _
  · rw [norm_neg, add_sub_cancel]
    exact (hL y).trans (by gcongr)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ (hdϱ y v).trans
      (remainder_const_le (by positivity) (by positivity) (norm_nonneg v) (by positivity) ?_
        (by simpa only [hsum] using hd y v) hϱb)
    exact (norm_le_norm_add_norm_sub' _ _).trans (by
      rw [add_assoc]; exact le_add_of_nonneg_left (by positivity))
  · refine (norm_curvatureTensor_addOneForm_smulRightOneForm_le hJs (hJp y) (hJn y) θ hr hC_V₀
      (hC_V y u v s) (hK y u v)).trans (by gcongr)
  · refine (norm_sum_derivCurvatureTensor_le (p := p) hJn hJs hJp oM θ hp hr hC₁₀ hΛ
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (hle (y := y) ?_) (hle (y := y) ?_)
      (by rw [hsum]; exact hle le_rfl) (hC₁ y) (hd y) (by simpa only [hsum] using hθ y) u s).trans
      (by gcongr)
    · exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (hpyth y)
    · exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (hpyth y)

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
theorem exists_forall_gradient_bound_of_diracOperator_eq_zero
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
  have : IsContinuousRiemannianBundle F V :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  -- The bounds on the background, by compactness, and on the curvature of a solution.
  obtain ⟨p, hp, hP₁, hP₃, hp'⟩ := exists_forall_norm_hom_le (cov := cov) hJs hJp hP hPJ
  obtain ⟨C_V, hC_V₀, hC_V⟩ := cov.exists_norm_curvatureTensor_le_of_isCompact isCompact_univ
  obtain ⟨C₁, hC₁₀, hC₁⟩ := cov.exists_norm_derivCurvatureTensor_le (∇ᵀ)
  obtain ⟨C_T, hC_T₀, hC_T⟩ := exists_norm_curvatureTensor_le_of_isCompact (F := E)
    (V := fun x : M ↦ TangentSpace I x) (∇ᵀ) isCompact_univ
  obtain ⟨K, hK₀, r₁, hr₁, hK⟩ := exists_forall_abs_mextDerivₗ_le o hQ hρ h₂ oM hcov hcomp hcd hJs
    hJp hτo hκc hκJ hP hPadj hPP hPJ hδ hΩω hkl hΩ hΩ₂ hPκ hΛ
  set L := 8 * C_V + √2 / 2 * (√6 * Λ)
  have hL : 0 ≤ L := by positivity
  set A := 2 * finrank ℝ E * p + p + L
  have : 0 ≤ A := by positivity
  set A' := 64 * (A + 1) ^ 6 + (A ^ 2 + 8 * A)
  set q := 8 * (C₁ + Λ / 2 + (C_V + Λ / 2) * (1 + 3 * p))
  have hq : 0 ≤ q := by positivity
  set q' := 4 * C₁ + 4 * Λ + 3 * (1 + 3 * p)
  have : 0 ≤ q' := by positivity
  obtain ⟨b, hb⟩ : ∃ b, b = p + L + (C_V + K) + q + q' + C_T := ⟨_, rfl⟩
  have hTb : C_T ≤ b := by linarith
  refine ⟨gradientConst (finrank ℝ E) A' b, by
      have : 0 ≤ b := hC_T₀.trans hTb
      unfold gradientConst
      positivity,
    max (max r₁ 1) (max (32 * A) (A ^ 2 + 8 * A)), by positivity,
    fun r hr θ η χ hχ hχ₀ hD hF hη hη₁ hdη x ↦ ?_⟩
  simp only [max_le_iff] at hr
  obtain ⟨⟨hr₁, hr1⟩, hr32, hrA⟩ := hr
  obtain ⟨hs, ht, hW, -⟩ := coarse_bounds_of_diracOperator_eq_zero o hQ hρ h₂ oM hcov hcomp hcd
    hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hδ hΩω hkl hΩ hΩ₂ hPκ hP₁ hP₃
    (fun x ↦ hC_V x (Set.mem_univ x)) hΛ le_rfl hr1 hr32 hrA hχ hχ₀ hD hF hη
  have hr₀ : 0 < r := by linarith
  have hχ₂ (x : M) : ‖χ x‖ ^ 2 ≤ 2 := by linarith [hs x, (div_le_one hr₀).2 hrA]
  exact gradient_bound_of_bounds o hQ hρ h₂ oM hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP
    hδ hΩω hkl hPκ (b := b) (C := A') (p := p) (L := L) (K := K) hr1 hΛ hC_V₀ hC₁₀ hp
    (by linarith) (by linarith) (by linarith) (show q ≤ b by linarith) (show q' ≤ b by linarith)
    (fun x ↦ hC_V x (Set.mem_univ x)) hC₁
    (fun x u v w ↦ (hC_T x (Set.mem_univ x) u v w).trans (by gcongr)) (hp' θ) hχ hχ₀ hD
    hF hη hη₁ (hK r hr₁ hr1 θ η χ hχ hχ₀ hD hF hη hdη hχ₂) hχ₂
    (fun x ↦ (hs x).trans (by gcongr; exact le_add_of_nonneg_left (by positivity)))
    (fun x ↦ (ht x).trans (by gcongr <;> exact le_add_of_nonneg_right (by positivity))) hW x

end Solutions

end TauCeti.SeibergWitten
