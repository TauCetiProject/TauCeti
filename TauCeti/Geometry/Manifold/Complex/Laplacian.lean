/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric
import Mathlib.LinearAlgebra.Complex.Module
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic

/-!
# The complex Laplacian for a parallel complex structure

When the Levi-Civita connection preserves the complex structure, the connection corrections in
the two real Hessian directions of a complex line cancel. Tracing the resulting diagonal formula
compares the complex Laplacian with the Laplace–Beltrami operator.
-/

public noncomputable section

open Bundle FiberBundle Filter Complex
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

local notation "J" => SmoothAlmostComplexStructure.ofComplexManifold E M

private abbrev chartExtend (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    ∀ y : M, TangentSpace 𝓘(ℝ, E) y :=
  extend E (E := TangentSpace 𝓘(ℝ, E)) v

omit [FiniteDimensional ℂ E] in
private theorem extend_I_smul_eventuallyEq (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    (fun y ↦ J y (chartExtend x v y)) =ᶠ[𝓝 x] chartExtend x (J x v) := by
  filter_upwards [chart_source_mem_nhds E x] with y hy
  have hy' : y ∈ (extChartAt 𝓘(ℝ, E) x).source := by simpa only [extChartAt_source] using hy
  obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt hy'
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) y) :=
    he ▸ e.injective
  apply hinj
  have ha : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E x) y :=
    mdifferentiableAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hy
  have h := ha.mfderiv_ofComplexManifold_apply (chartExtend x v y)
  have hec : ⇑(extChartAt 𝓘(ℝ, E) x) = ⇑(chartAt E x) :=
    funext fun y ↦ extChartAt_model_apply_eq_chartAt_apply y
  have hr := Manifold.mfderiv_extChartAt_extend (I := 𝓘(ℝ, E)) (J x v) hy
  have hv := Manifold.mfderiv_extChartAt_extend (I := 𝓘(ℝ, E)) v hy
  rw [hec] at hr hv ⊢
  have h' := h.trans (SmoothAlmostComplexStructure.ofComplexManifold_apply (M := E) _ _)
  rw [hv] at h'
  have hJv := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := M) x (v : E)
  exact h'.trans (hJv.symm.trans hr.symm)

private theorem mlieBracket_extend_eq_zero (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    VectorField.mlieBracket 𝓘(ℝ, E) (chartExtend x u) (chartExtend x v) x = 0 := by
  have hconst (w : TangentSpace 𝓘(ℝ, E) x) :
      (fun y ↦ mvfderiv 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) y (chartExtend x w y)) =ᶠ[𝓝 x]
        fun _ ↦ (w : E) := by
    filter_upwards [chart_source_mem_nhds E x] with y hy
    rw [mvfderiv_apply_eq_mfderiv_apply, Manifold.mfderiv_extChartAt_extend w hy]
  let _ : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by simp)
  symm
  apply eq_mlieBracket_of_mvfderiv_extChartAt (mdifferentiableAt_extend 𝓘(ℝ, E) E u)
    (mdifferentiableAt_extend 𝓘(ℝ, E) E v)
  have hz (a : E) : mvfderiv 𝓘(ℝ, E) (fun _ : M ↦ a) x = 0 :=
    mvfderiv_const a
  rw [(hconst u).mvfderiv_eq, (hconst v).mvfderiv_eq, hz (v : E), hz (u : E)]
  simp only [map_zero, zero_apply, sub_zero]

section Metric

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

private theorem hessian_extend_eq (x : M) {f : M → ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x) (v : TangentSpace 𝓘(ℝ, E) x) :
    Manifold.hessian 𝓘(ℝ, E) f x v v =
      criticalHessian 𝓘(ℝ, E) f x v v - mvfderiv 𝓘(ℝ, E) f x (cov (chartExtend x v) x v) := by
  have h := Manifold.hessian_apply_eq_mvfderiv_sub x hf
    (chartExtend x v) (chartExtend x v) (mdifferentiableAt_extend 𝓘(ℝ, E) E v)
  have hcrit := mvfderiv_mvfderiv_extend_eq_criticalHessian hf
    BoundarylessManifold.isInteriorPoint v v
  simpa only [extend_apply_self, hcrit] using h

private theorem leviCivita_extend_I_smul (x : M)
    (hJ : (cov).hom cov (J).toEndomorphism x = 0) (v w : TangentSpace 𝓘(ℝ, E) x) :
    cov (chartExtend x (J x v)) x w = J x (cov (chartExtend x v) x w) := by
  have hd := mdifferentiableAt_extend 𝓘(ℝ, E) E (x := x) v
  have h := (cov).covariantDerivative_clm_apply cov
    ((J).toEndomorphism.contMDiff.mdifferentiableAt (by simp)) hd w
  have hc := (cov).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((J).mdifferentiableAt_apply hd) (mdifferentiableAt_extend 𝓘(ℝ, E) E (x := x) (J x v))
    Filter.univ_mem (extend_I_smul_eventuallyEq x v)
  rw [hc, hJ, zero_apply, zero_apply, zero_add] at h
  exact h

private theorem leviCivita_extend_swap (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    cov (chartExtend x w) x v = cov (chartExtend x v) x w := by
  have ht := (CovariantDerivative.torsion_eq_zero_iff cov).1
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, E))
    (mdifferentiableAt_extend 𝓘(ℝ, E) E (x := x) v)
    (mdifferentiableAt_extend 𝓘(ℝ, E) E (x := x) w)
  rw [mlieBracket_extend_eq_zero, extend_apply_self, extend_apply_self] at ht
  exact sub_eq_zero.mp ht

/-- For a parallel complex structure, four times the real Levi diagonal is the sum of the
Riemannian Hessian on the two real directions of a complex line. -/
theorem four_mul_re_manifoldLeviForm_eq_hessian_add_of_leviCivita_hom_eq_zero
    {f : M → ℝ} {x : M} (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x)
    (hJ : (cov).hom cov (J).toEndomorphism x = 0) (v : TangentSpace 𝓘(ℝ, E) x) :
    4 * (manifoldLeviForm E f x v v).re =
      Manifold.hessian 𝓘(ℝ, E) f x v v + Manifold.hessian 𝓘(ℝ, E) f x (J x v) (J x v) := by
  have hc : cov (chartExtend x (J x v)) x (J x v) =
      -cov (chartExtend x v) x v := by
    rw [leviCivita_extend_I_smul x hJ, leviCivita_extend_swap x (J x v) v,
      leviCivita_extend_I_smul x hJ, SmoothAlmostComplexStructure.apply_apply]
  have hlev : (manifoldLeviForm E f x (v : E) (v : E)).re =
      (criticalHessian 𝓘(ℝ, E) f x v v + criticalHessian 𝓘(ℝ, E) f x (J x v) (J x v)) / 4 := by
    refine (re_manifoldLeviForm_apply (E := E) (v : E) (v : E)).trans ?_
    exact congrArg (fun w : E ↦
      (criticalHessian 𝓘(ℝ, E) f x v v + criticalHessian 𝓘(ℝ, E) f x w w) / 4)
      (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := M) x (v : E)).symm
  rw [hlev, hessian_extend_eq x hf, hessian_extend_eq x hf, hc, map_neg]
  ring

omit [FiniteDimensional ℂ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
open Module in
private theorem exists_compatible_basis {κ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hκ : κ.Compatible J) (x : M) :
    ∃ b : Fin (finrank ℂ E) → E,
      ∀ i j, twoFormHermitianForm E κ.val x (b i) (b j) = if i = j then 1 else 0 := by
  have hs := hκ.invariant.isSymm_twoFormSesqForm x
  obtain ⟨μ, -, hμ⟩ := exists_isRelEigenvalueVector hs
    (fun _ ↦ hκ.re_twoFormSesqForm_apply_self_pos x) hs
  obtain ⟨b, hb⟩ := (isRelEigenvalueVector_def _ _ μ).1 hμ
  exact ⟨b, fun i j ↦ (twoFormSesqForm_apply _ _ _).symm.trans (hb i j).1⟩

open Module in
private def compatibleRealFamily (x : M) (b : Fin (finrank ℂ E) → E)
    (p : Fin (finrank ℂ E) × Fin 2) : TangentSpace 𝓘(ℝ, E) x := Complex.basisOneI p.2 • b p.1

open Module in
omit [FiniteDimensional ℂ E]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private theorem compatible_basis_real {κ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hκ : κ.Compatible J) (x : M)
    (hmetric : ∀ v w : TangentSpace 𝓘(ℝ, E) x, inner ℝ v w = κ.eval₂ x v (J x w))
    (b : Fin (finrank ℂ E) → E)
    (hb : ∀ i j, twoFormHermitianForm E κ.val x (b i) (b j) = if i = j then 1 else 0) :
    Orthonormal ℝ (compatibleRealFamily x b) := by
  rw [orthonormal_iff_ite]
  rintro ⟨i, a⟩ ⟨j, d⟩
  let H := twoFormSesqForm E κ.val x (hκ.invariant.apply_I_smul_I_smul x)
  have he (v w : E) : @inner ℝ (TangentSpace 𝓘(ℝ, E) x) _ v w = (H v w).re := by
    refine (hmetric v w).trans ((SmoothBundleForm.eval₂_apply κ x v (J x w)).trans ?_)
    simp only [H, twoFormSesqForm_apply, twoFormHermitianForm_def]
    exact congrArg (fun z : E ↦ κ.val x ![v, z])
      (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := M) x w)
  have hb' : H (b i) (b j) = if i = j then 1 else 0 :=
    (twoFormSesqForm_apply _ _ _).trans (hb i j)
  rw [compatibleRealFamily, compatibleRealFamily, he]
  simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, hb']
  by_cases hij : i = j
  · subst j
    fin_cases a <;> fin_cases d <;> simp [Complex.coe_basisOneI]
  · simp [hij]

/-- For a metric represented by a compatible form, twice the complex Laplacian equals the
Laplace–Beltrami operator at any point where the Levi-Civita derivative of the complex structure
vanishes. -/
theorem SmoothTwoForm.Compatible.two_mul_complexLaplacian_eq_laplaceBeltrami
    {κ : SmoothTwoForm 𝓘(ℝ, E) M} (hκ : κ.Compatible J) {f : M → ℝ} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x)
    (hmetric : ∀ v w : TangentSpace 𝓘(ℝ, E) x, inner ℝ v w = κ.eval₂ x v (J x w))
    (hJ : (cov).hom cov (J).toEndomorphism x = 0) :
    2 * complexLaplacian E κ f x = Manifold.laplaceBeltrami 𝓘(ℝ, E) f x := by
  obtain ⟨b, hb⟩ := exists_compatible_basis hκ x
  have hon := compatible_basis_real hκ x hmetric b hb
  have hcard : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) =
      Fintype.card (Fin (Module.finrank ℂ E) × Fin 2) := by
    rw [finrank_tangentSpace, finrank_real_of_complex]
    simp [Nat.mul_comm]
  obtain ⟨d, hd⟩ := Orthonormal.exists_orthonormalBasis_coe_eq hcard hon
  rw [hκ.complexLaplacian_eq_two_mul_sum hf b hb,
    Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) f x d]
  have h0 : Complex.basisOneI 0 = 1 := by simp
  have h1 : Complex.basisOneI 1 = I := by simp
  simp only [hd, compatibleRealFamily, Fintype.sum_prod_type, Fin.sum_univ_two, h0, h1, one_smul]
  have hfour : (2 * 2 : ℝ) = 4 := by norm_num
  rw [← mul_assoc, hfour, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := four_mul_re_manifoldLeviForm_eq_hessian_add_of_leviCivita_hom_eq_zero hf hJ (b i)
  have hJb := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := M) x (b i)
  exact h.trans (congrArg (fun w : E ↦ Manifold.hessian 𝓘(ℝ, E) f x (b i) (b i) +
    Manifold.hessian 𝓘(ℝ, E) f x w w) hJb)

end Metric

/-- Laplace–Beltrami comparison for the metric induced by a compatible form, under the pointwise
parallelism of the complex structure. -/
theorem SmoothTwoForm.Compatible.two_mul_complexLaplacian_eq_laplaceBeltrami_metric
    {κ : SmoothTwoForm 𝓘(ℝ, E) M} (hκ : κ.Compatible J) {f : M → ℝ} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x) :
    letI : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hκ.metric.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      Bundle.instIsContMDiffRiemannianBundle hκ.metric
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).hom
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M) (J).toEndomorphism x = 0 →
    2 * complexLaplacian E κ f x = Manifold.laplaceBeltrami 𝓘(ℝ, E) f x := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hκ.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hκ.metric
  exact hκ.two_mul_complexLaplacian_eq_laplaceBeltrami hf (hκ.inner_eq_eval₂ x)

end TauCeti
