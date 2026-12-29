/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.GaugeAction.Group
public import TauCeti.Geometry.Manifold.DeRham.CircleMapDecomposition
public import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.BesselPotential
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# The logarithmic derivative on the Sobolev gauge group is proper

Let `M` be a compact connected manifold, and let `G` be the group of circle-valued gauge
transformations `v e^{i f}` of class `H^(s + 1)` on `M`
(`TauCeti.SeibergWitten.SobolevGaugeGroup`). This file proves that the logarithmic derivative

`G → H^s(T*M)`,   `v e^{i f} ↦ λ_v + df`,   `λ_v = -i dlog v`,

is a proper map, for every real `s`, and that its kernel is the circle of constant maps. In terms of
sequences: if `dlog u_k` converges in `H^s`, then a subsequence of `u_k` converges in `H^(s + 1)`.

## The proof

Fix a Riemannian metric on `M`, a base point, and smooth circle-valued maps `u₁, …, u_b` whose
periods form the integral period basis. Every element of `G` is `∏ⱼ uⱼ^(nⱼ) e^{i (θ + m)}` with
`n ∈ ℤᵇ`, `θ ∈ [-π, π]` and `m ∈ H^(s + 1)` of mean zero, so that `G` is a continuous image of
`[-π, π] × ℤᵇ × H₀`. On this space the logarithmic derivative is `(θ, n, m) ↦ ∑ⱼ nⱼ λ_{uⱼ} + dm`. It
forgets the compact factor `[-π, π]`, and on `ℤᵇ × H₀` it is the restriction to a closed subset of
the linear map `ℝᵇ × H₀ → H^s(T*M)`. This linear map is a closed embedding:

* its range is closed, being the sum of the closed subspace `d H^(s + 1)` and a space of finite
  dimension;
* it is injective, since a relation `∑ⱼ cⱼ λ_{uⱼ} + df = 0` has a smooth `f` by elliptic regularity,
  and then becomes a relation between the classes `[λ_{uⱼ}]`, a basis of `H¹_dR(M)`.

Neither the metric nor the choice of the `uⱼ` enters the statements. The manifold lives in `Type`,
as in the classification of circle-valued maps by their periods, which uses singular homology.

## Main results

* `TauCeti.SeibergWitten.SobolevGaugeGroup.isProperMap_logDeriv`: the logarithmic derivative is
  proper.
* `TauCeti.SeibergWitten.SobolevGaugeGroup.logDeriv_eq_one_iff`: its kernel consists of the constant
  gauge transformations.

## References

* J. W. Morgan, *The Seiberg–Witten Equations and Applications to the Topology of Smooth
  Four-Manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
-/

public section

noncomputable section

open Bundle Module Set
open scoped Manifold ContDiff Real

namespace TauCeti.SeibergWitten

open BundleDistribution SquareChartPartition TauCeti.Manifold CovariantDerivative

/-! ### Properness of an affine lattice in a Banach space -/

/-- Let `D : X → Y` be a bounded operator of Banach spaces which is injective with closed range on a
closed subspace `K`, and `w` a finite family in `Y` which is linearly independent modulo `D K`. Then
`(n, x) ↦ ∑ⱼ nⱼ wⱼ + D x` is proper on `ℤ^b × K`, and so is its composition with the projection
from `P × ℤ^b × K`, for a compact space `P`. -/
private theorem isProperMap_sum_zsmul_add {b P X Y : Type*} [Fintype b] [TopologicalSpace P]
    [CompactSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (D : X →L[ℝ] Y)
    {K : Submodule ℝ X} (hK : IsClosed (K : Set X)) (hD : IsClosed (range (D ∘L K.subtypeL)))
    (w : b → Y) (hw : ∀ (c : b → ℝ), ∀ x ∈ K, ∑ j, c j • w j + D x = 0 → c = 0 ∧ x = 0) :
    IsProperMap fun q : P × (b → ℤ) × K ↦ ∑ j, q.2.1 j • w j + D q.2.2 := by
  have : CompleteSpace K := hK.completeSpace_coe
  let T : (b → ℝ) →L[ℝ] Y := (Fintype.linearCombination ℝ w).toContinuousLinearMap
  let L : (b → ℝ) × K →L[ℝ] Y := T.coprod (D ∘L K.subtypeL)
  have hL (q : (b → ℝ) × K) : L q = ∑ j, q.1 j • w j + D q.2 := by
    simp [L, T, Fintype.linearCombination_apply]
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun q hq ↦ by
    have h := hw q.1 q.2 q.2.property ((hL q).symm.trans hq)
    exact Prod.ext h.1 (Subtype.ext h.2)
  have hcl : IsClosed (range L) := by
    have h : (LinearMap.range L.toLinearMap : Set Y) =
        ((LinearMap.range (D ∘L K.subtypeL).toLinearMap ⊔ LinearMap.range T.toLinearMap :
          Submodule ℝ Y) : Set Y) := by
      rw [sup_comm]
      exact congrArg _ (LinearMap.range_coprod T.toLinearMap (D ∘L K.subtypeL).toLinearMap)
    refine (congrArg IsClosed h).mpr ?_
    exact Submodule.isClosed_sup_finiteDimensional _ _ hD
  obtain ⟨c, hc⟩ := L.antilipschitz_of_injective_of_isClosed_range hinj hcl
  have hZ : IsProperMap fun m : b → ℤ ↦ fun j ↦ (m j : ℝ) :=
    IsProperMap.pi_map fun _ ↦ Int.isClosedEmbedding_coe_real.isProperMap
  convert (hc.isClosedEmbedding L.uniformContinuous).isProperMap.comp
    ((hZ.prodMap isProperMap_id).comp (isProperMap_snd_of_compactSpace (X := P))) using 2 with q
  simp [hL, Int.cast_smul_eq_zsmul]

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (ℝ →L[ℝ] ℝ)
    fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x}
  {B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] Trivial M ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x} {s : ℝ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- The differential `d : H^(s + 1) → H^s(T*M)`. -/
local notation "dₛ" => CovariantDerivative.sobolevCovariantDerivativeCLM
  (CovariantDerivative.trivial (I := 𝓘(ℝ, CoordinateSpace n)) (M := M) ℝ) A B (le_refl (s + 1))

/-! ### The differential on Sobolev functions -/

section Metric

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]

local instance instIsContMDiffRiemannianBundleOneTangentSpaceGaugeProper :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- **Regularity of primitives.** A function of class `H^(s + 1)` whose differential is a smooth
one-form is smooth. -/
private theorem exists_smoothToSobolev_eq
    {η : Cₛ^∞⟮I₀; CoordinateSpace n →L[ℝ] ℝ, fun x : M ↦ TangentSpace I₀ x →L[ℝ] Trivial M ℝ x⟯}
    {f : A.sobolevSpace (s + 1)} (h : dₛ f = B.ofContMDiffSection s η) :
    ∃ g : C^∞⟮I₀, M; ℝ⟯, smoothToSobolev A (s + 1) g = f := by
  borelize M
  have hell := ((CovariantDerivative.trivial (I := I₀) (M := M)
    ℝ).isSectionLaplaceType_smoothRoughLaplacian (leviCivitaConnection I₀ M)).isSectionElliptic
  -- `Δ f = d* η` is smooth.
  have hΔ : sobolevLaplacian A (t := s - 1) (by linarith) f = A.ofContMDiffSection (s - 1)
      ((CovariantDerivative.trivial (I := I₀) (M := M) ℝ).smoothFormalAdjoint
        (leviCivitaConnection I₀ M) η) := by
    rw [← sobolevFormalAdjointCLM_sobolevCovariantDerivativeCLM (B := B) (sub_add_cancel s 1).le
      le_rfl f, h, sobolevFormalAdjointCLM_ofContMDiffSection]
  rw [sobolevLaplacian_def] at hΔ
  obtain ⟨v, hv, -⟩ := hell.exists_ofContMDiffSection_eq A A _ hΔ
  exact ⟨ContMDiffSection.trivialEquiv v, by
    rw [smoothToSobolev_apply, LinearEquiv.symm_apply_apply, hv]⟩

/-- A function of class `H^(s + 1)` is the sum of a constant and a function of mean zero. -/
private theorem exists_eq_const_add [PreconnectedSpace M] (f : A.sobolevSpace (s + 1)) :
    ∃ r : ℝ, ∃ m ∈ (A.sobolevIntegralL (s + 1)).ker,
      f = smoothToSobolev A (s + 1) (ContMDiffMap.const r) + m := by
  have h := isTopCompl_ker_sobolevLaplacian_ker_sobolevIntegralL (A := A) (t := s - 1)
    (r := s + 1) (by linarith)
  obtain ⟨k, hk, m, hm, rfl⟩ :=
    Submodule.mem_sup.1 (h.isCompl.sup_eq_top ▸ Submodule.mem_top (x := f))
  obtain ⟨v, rfl, hv⟩ := exists_ofContMDiffSection_eq_and_forall_eq_of_sobolevLaplacian_eq_zero _
    (LinearMap.mem_ker.1 hk)
  obtain hM | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty M
  · refine ⟨0, m, hm, congrArg (· + m) ?_⟩
    rw [smoothToSobolev_apply]
    exact congrArg _ (ContMDiffSection.ext isEmptyElim)
  · refine ⟨v x₀, m, hm, congrArg (· + m) ?_⟩
    rw [smoothToSobolev_apply]
    exact congrArg _ (ContMDiffSection.ext fun x ↦ by simpa using hv x x₀)

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] in
/-- Constants have differential zero. -/
private theorem d_const (r : ℝ) :
    dₛ (smoothToSobolev A (s + 1) (ContMDiffMap.const r)) = 0 := by
  have h : (ContMDiffMap.const r : C^∞⟮I₀, M; ℝ⟯).circleExp = ContMDiffMap.const (Circle.exp r) :=
    ContMDiffMap.ext fun x ↦ by simp
  rw [← sobolevCircleLogDeriv_circleExp, h, sobolevCircleLogDeriv_def,
    ContMDiffMap.circleLogDeriv_const, map_zero, map_zero]

/-- The differential is injective on the functions of mean zero. -/
private theorem eq_zero_of_d_eq_zero [PreconnectedSpace M] {m : A.sobolevSpace (s + 1)}
    (hm : m ∈ (A.sobolevIntegralL (s + 1)).ker) (h : dₛ m = 0) : m = 0 := by
  have hΔ : sobolevLaplacian A (t := s - 1) (by linarith) m = 0 := by
    rw [← sobolevFormalAdjointCLM_sobolevCovariantDerivativeCLM (B := B) (sub_add_cancel s 1).le
      le_rfl m, h, map_zero]
  exact Submodule.disjoint_def.1 (disjoint_ker_sobolevLaplacian_ker_sobolevIntegralL _) m hΔ hm

/-- The differentials of the functions of mean zero are closed in `H^s(T*M)`. -/
private theorem isClosed_range_d_comp_subtypeL [PreconnectedSpace M] :
    IsClosed (range (dₛ ∘L (A.sobolevIntegralL (s + 1)).ker.subtypeL)) := by
  have h : range (dₛ ∘L (A.sobolevIntegralL (s + 1)).ker.subtypeL) = (dₛ).range := by
    refine Subset.antisymm (range_subset_iff.2 fun m ↦ ⟨m, rfl⟩) ?_
    rintro _ ⟨f, rfl⟩
    obtain ⟨r, m, hm, rfl⟩ := exists_eq_const_add f
    refine ⟨⟨m, hm⟩, ?_⟩
    refine Eq.trans ?_ (map_add (dₛ) _ m).symm
    rw [d_const, zero_add]
    rfl
  rw [h]
  exact ((isMetricCompatible_trivial (I := I₀) (M := M)
    (F := ℝ)).isTopCompl_range_ker_sobolevCovariantDerivativeCLM A B s).isClosed

variable [PathConnectedSpace M] [AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1)]

/-- The logarithmic derivatives of the based generators are linearly independent modulo exact
one-forms. -/
private theorem eq_zero_of_sum_smul_add_d_eq_zero (x₀ : M)
    {c : Fin (finrank ℝ (deRhamCohomology I₀ M 1)) → ℝ} {f : A.sobolevSpace (s + 1)}
    (h : ∑ j, c j • sobolevCircleLogDeriv B s (basedCircleGenerator I₀ x₀ j) + dₛ f = 0) :
    c = 0 := by
  set u := basedCircleGenerator I₀ x₀
  have hsum : ∑ j, c j • sobolevCircleLogDeriv B s (u j) = B.ofContMDiffSection s
      (SmoothForm.degreeOneEquiv (∑ j, c j • (u j).circleLogDeriv)) := by
    simp only [sobolevCircleLogDeriv_def, map_sum, map_smul]
  obtain ⟨g, rfl⟩ := exists_smoothToSobolev_eq (f := f)
    (η := -SmoothForm.degreeOneEquiv (∑ j, c j • (u j).circleLogDeriv))
    (by rw [map_neg, ← hsum]; exact eq_neg_of_add_eq_zero_right h)
  -- The smooth closed form `∑ c_j λ_j + dg` vanishes, and so does its class.
  have hω : ∑ j, c j • (u j).circleLogDeriv + g.circleExp.circleLogDeriv = 0 := by
    rw [hsum, ← sobolevCircleLogDeriv_circleExp, sobolevCircleLogDeriv_def] at h
    refine SmoothForm.degreeOneEquiv.injective (B.ofContMDiffSection_injective s ?_)
    rw [map_add, map_add, h, map_zero, map_zero]
  have hcl : ∑ j, c j • (u j).circleLogDerivClass + g.circleExp.circleLogDerivClass = 0 := by
    simp only [ContMDiffMap.circleLogDerivClass_def, ← map_smul, ← map_sum, ← map_add]
    refine (congrArg _ (Subtype.ext ?_)).trans (map_zero (deRhamCohomology.mk I₀ 1))
    simpa using hω
  rw [ContMDiffMap.circleLogDerivClass_circleExp, add_zero] at hcl
  simp only [u, circleLogDerivClass_basedCircleGenerator] at hcl
  have hc := Fintype.linearIndependent_iff.1
    (deRhamCohomology.integralBasis I₀ M).linearIndependent (fun j ↦ c j * (2 * π)) (by
      simpa only [mul_smul] using hcl)
  exact funext fun j ↦ (mul_eq_zero.1 (hc j)).resolve_right Real.two_pi_pos.ne'

end Metric

/-! ### A parametrization of the gauge group -/

/-- The parametrization `(θ, n, m) ↦ ∏ⱼ uⱼ^(nⱼ) e^{i (θ + m)}` of the gauge group, with `θ` in
`[-π, π]`, `n` an integral vector and `m` a function of mean zero. -/
private def gaugeParam {b : Type*} [Fintype b] (u : b → C^∞⟮I₀, M; 𝓡 1, Circle⟯)
    (K : Submodule ℝ (A.sobolevSpace (s + 1))) (q : Icc (-π) π × (b → ℤ) × K) :
    SobolevGaugeGroup A s :=
  SobolevGaugeGroup.ofSmooth A s (∏ j, u j ^ q.2.1 j) *
    SobolevGaugeGroup.exp A s
      (.ofAdd (smoothToSobolev A (s + 1) (ContMDiffMap.const q.1.val) + q.2.2.val))

private theorem continuous_smoothToSobolev_const :
    Continuous fun r : ℝ ↦ smoothToSobolev A s (ContMDiffMap.const r) := by
  refine ((A.ofContMDiffSection s).comp (ContMDiffSection.trivialConst I₀ M ∞ (𝕜 := ℝ)
    (F := ℝ))).continuous_of_finiteDimensional.congr fun r ↦ ?_
  rw [smoothToSobolev_apply]
  exact congrArg _ (ContMDiffSection.ext fun x ↦ by simp)

private theorem continuous_gaugeParam {b : Type*} [Fintype b] (u : b → C^∞⟮I₀, M; 𝓡 1, Circle⟯)
    (K : Submodule ℝ (A.sobolevSpace (s + 1))) :
    Continuous (gaugeParam (s := s) u K) :=
  ((continuous_of_discreteTopology (f := fun m : b → ℤ ↦
    SobolevGaugeGroup.ofSmooth A s (∏ j, u j ^ m j))).comp continuous_snd.fst).mul
      (SobolevGaugeGroup.continuous_exp.comp (continuous_ofAdd.comp
        ((continuous_smoothToSobolev_const.comp (continuous_subtypeVal.comp continuous_fst)).add
          (continuous_subtypeVal.comp continuous_snd.snd))))

/-- The logarithmic derivative in the parametrization, `(θ, n, m) ↦ ∑ⱼ nⱼ λ_{uⱼ} + dm`. -/
private theorem toAdd_logDeriv_gaugeParam {b : Type*} [Fintype b]
    (u : b → C^∞⟮I₀, M; 𝓡 1, Circle⟯) (K : Submodule ℝ (A.sobolevSpace (s + 1)))
    (q : Icc (-π) π × (b → ℤ) × K) :
    (SobolevGaugeGroup.logDeriv B (gaugeParam u K q)).toAdd =
      ∑ j, q.2.1 j • sobolevCircleLogDeriv B s (u j) + dₛ q.2.2 := by
  simp only [gaugeParam, map_mul, map_prod, map_zpow, SobolevGaugeGroup.logDeriv_ofSmooth,
    SobolevGaugeGroup.logDeriv_exp, toAdd_mul, toAdd_prod, toAdd_zpow, toAdd_ofAdd, map_add,
    d_const, zero_add]

section Surjective

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [PathConnectedSpace M] [AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1)]

private theorem surjective_gaugeParam (x₀ : M) :
    Function.Surjective (gaugeParam (A := A) (s := s) (basedCircleGenerator I₀ x₀)
      (A.sobolevIntegralL (s + 1)).ker) := by
  intro g
  obtain ⟨v, f, rfl⟩ := SobolevGaugeGroup.exists_eq_ofSmooth_mul_exp g
  obtain ⟨⟨c, m, h⟩, rfl⟩ := (circleMapEquiv x₀ (basedCircleGenerator I₀ x₀)
    (basedCircleGenerator_apply_self x₀) (circlePeriodHom_basedCircleGenerator x₀)).surjective v
  set u := basedCircleGenerator I₀ x₀
  set h' : C^∞⟮I₀, M; ℝ⟯ := h.toAdd.val
  set c' : C^∞⟮I₀, M; ℝ⟯ := ContMDiffMap.const (Complex.arg c)
  have hv : circleMapEquiv x₀ u (basedCircleGenerator_apply_self x₀)
      (circlePeriodHom_basedCircleGenerator x₀) (c, m, h) =
        (∏ j, u j ^ m.toAdd j) * (c' + h').circleExp := by
    ext1 x
    simp only [circleMapEquiv_apply, ContMDiffMap.coe_mul, ContMDiffMap.coe_prod,
      ContMDiffMap.coe_zpow, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply,
      ContMDiffMap.circleExp_add, ContMDiffMap.circleExp_apply, c', ContMDiffMap.const_apply,
      Circle.exp_arg]
    ac_rfl
  -- The constant part of the exponent only matters modulo `2π`.
  obtain ⟨r, k, hk, hr⟩ := exists_eq_const_add (smoothToSobolev A (s + 1) (c' + h') + f)
  set θ := Complex.arg (Circle.exp r)
  have hθ : θ ∈ Icc (-π) π := Ioc_subset_Icc_self (Complex.arg_mem_Ioc _)
  have he : (ContMDiffMap.const θ : C^∞⟮I₀, M; ℝ⟯).circleExp =
      (ContMDiffMap.const r : C^∞⟮I₀, M; ℝ⟯).circleExp :=
    ContMDiffMap.ext fun x ↦ by
      simp only [ContMDiffMap.circleExp_apply, ContMDiffMap.const_apply]
      exact Circle.exp_arg _
  refine ⟨(⟨θ, hθ⟩, m.toAdd, ⟨k, hk⟩), ?_⟩
  rw [hv, map_mul, SobolevGaugeGroup.ofSmooth_circleExp, mul_assoc, ← map_mul, ← ofAdd_add, hr,
    ofAdd_add, map_mul, ← SobolevGaugeGroup.ofSmooth_circleExp, ← he, gaugeParam,
    SobolevGaugeGroup.ofSmooth_circleExp, ofAdd_add, map_mul]

private theorem isProperMap_toAdd_logDeriv_aux :
    IsProperMap fun g : SobolevGaugeGroup A s ↦ (SobolevGaugeGroup.logDeriv B g).toAdd := by
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  refine isProperMap_of_comp_of_surj (continuous_gaugeParam (basedCircleGenerator I₀ x₀)
    (A.sobolevIntegralL (s + 1)).ker) (continuous_toAdd.comp
      (SobolevGaugeGroup.continuous_logDeriv B)) ?_ (surjective_gaugeParam x₀)
  have h := isProperMap_sum_zsmul_add (P := Icc (-π) π) (dₛ)
    (A.sobolevIntegralL (s + 1)).isClosed_ker isClosed_range_d_comp_subtypeL
    (fun j ↦ sobolevCircleLogDeriv B s (basedCircleGenerator I₀ x₀ j)) fun c m hm h ↦ by
      have hc := eq_zero_of_sum_smul_add_d_eq_zero x₀ h
      exact ⟨hc, eq_zero_of_d_eq_zero (B := B) hm (by simpa [hc] using h)⟩
  exact (congrArg IsProperMap (funext fun q ↦ toAdd_logDeriv_gaugeParam _ _ q)).mpr h

/-- A gauge transformation with vanishing logarithmic derivative is constant. -/
private theorem exists_eq_ofSmooth_const_aux {g : SobolevGaugeGroup A s}
    (hg : SobolevGaugeGroup.logDeriv B g = 1) :
    ∃ z : Circle, g = SobolevGaugeGroup.ofSmooth A s (ContMDiffMap.const z) := by
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  obtain ⟨⟨θ, m, k⟩, rfl⟩ := surjective_gaugeParam x₀ g
  have h := (toAdd_logDeriv_gaugeParam (B := B) _ _ (θ, m, k)).symm.trans
    (congrArg Multiplicative.toAdd hg)
  simp only [toAdd_one] at h
  have hm := eq_zero_of_sum_smul_add_d_eq_zero x₀ (c := fun j ↦ (m j : ℝ)) (f := k.val) (by
    simpa only [Int.cast_smul_eq_zsmul] using h)
  have hm' : m = 0 := funext fun j ↦ Int.cast_eq_zero.1 (congrFun hm j)
  subst hm'
  have hk : k = 0 := Subtype.ext (eq_zero_of_d_eq_zero (B := B) k.property (by simpa using h))
  subst hk
  refine ⟨Circle.exp θ, ?_⟩
  simp only [gaugeParam, Pi.zero_apply, zpow_zero, Finset.prod_const_one, map_one, one_mul,
    ZeroMemClass.coe_zero, add_zero]
  rw [← SobolevGaugeGroup.ofSmooth_circleExp]
  exact congrArg _ (ContMDiffMap.ext fun x ↦ by simp)

end Surjective

/-! ### Properness -/

namespace SobolevGaugeGroup

/-- A compact manifold has a smooth Riemannian metric, and its first integral homology is finitely
generated: a statement which mentions neither holds if it holds in the presence of both. -/
private theorem of_metric {p : Prop}
    (h : ∀ [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
      [AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1)], p) : p := by
  have : AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1) :=
    addGroup_fg_singularHomology_of_isManifold 𝓘(ℝ, CoordinateSpace n) 1
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I₀) (n := ⊤) (F := CoordinateSpace n)
    (E := fun x : M ↦ TangentSpace I₀ x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace I₀ x) := ⟨g.toRiemannianMetric⟩
  exact h

variable [PathConnectedSpace M]

/-- **The logarithmic derivative is proper.** -/
theorem isProperMap_logDeriv : IsProperMap (logDeriv (A := A) (s := s) B) :=
  of_metric (M := M) (n := n) isProperMap_toAdd_logDeriv_aux

/-- **The kernel of the logarithmic derivative** consists of the constant gauge transformations. -/
theorem logDeriv_eq_one_iff {g : SobolevGaugeGroup A s} :
    logDeriv B g = 1 ↔ ∃ z : Circle, g = ofSmooth A s (ContMDiffMap.const z) := by
  refine ⟨fun hg ↦ of_metric (M := M) (n := n) (exists_eq_ofSmooth_const_aux hg), ?_⟩
  rintro ⟨z, rfl⟩
  rw [logDeriv_ofSmooth, sobolevCircleLogDeriv_def, ContMDiffMap.circleLogDeriv_const, map_zero,
    map_zero, ofAdd_zero]

end SobolevGaugeGroup

end TauCeti.SeibergWitten
