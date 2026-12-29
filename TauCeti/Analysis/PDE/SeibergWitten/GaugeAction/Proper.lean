/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.GaugeAction.Group
public import TauCeti.Geometry.Manifold.DeRham.CircleMapDecomposition
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Operator.ClosedRange.Lattice
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Differential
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

/-! ### The periods of the based generators -/

section Periods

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
  obtain ⟨g, rfl⟩ := exists_smoothToSobolev_eq_of_sobolevCovariantDerivativeCLM_eq A B
    (le_refl (s + 1)) (f := f) (η := -SmoothForm.degreeOneEquiv (∑ j, c j • (u j).circleLogDeriv))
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

end Periods

/-! ### A parametrization of the gauge group -/

/-- The parametrization `(θ, n, m) ↦ ∏ⱼ uⱼ^(nⱼ) e^{i (θ + m)}` of the gauge group, with `θ` in
`[-π, π]`, `n` an integral vector and `m` a function of mean zero. -/
private def gaugeParam {b : Type*} [Fintype b] (u : b → C^∞⟮I₀, M; 𝓡 1, Circle⟯)
    (K : Submodule ℝ (A.sobolevSpace (s + 1))) (q : Icc (-π) π × (b → ℤ) × K) :
    SobolevGaugeGroup A s :=
  SobolevGaugeGroup.ofSmooth A s (∏ j, u j ^ q.2.1 j) *
    SobolevGaugeGroup.exp A s
      (.ofAdd (A.ofContMDiffSection (s + 1) (ContMDiffSection.trivialConst I₀ M ∞ q.1.val) +
        q.2.2.val))

private theorem continuous_gaugeParam {b : Type*} [Fintype b] (u : b → C^∞⟮I₀, M; 𝓡 1, Circle⟯)
    (K : Submodule ℝ (A.sobolevSpace (s + 1))) :
    Continuous (gaugeParam (s := s) u K) :=
  ((continuous_of_discreteTopology (f := fun m : b → ℤ ↦
    SobolevGaugeGroup.ofSmooth A s (∏ j, u j ^ m j))).comp continuous_snd.fst).mul
      (SobolevGaugeGroup.continuous_exp.comp (continuous_ofAdd.comp
        ((((A.ofContMDiffSection (s + 1)).comp
          (ContMDiffSection.trivialConst I₀ M ∞)).continuous_of_finiteDimensional.comp
            (continuous_subtypeVal.comp continuous_fst)).add
            (continuous_subtypeVal.comp continuous_snd.snd))))

/-- The logarithmic derivative in the parametrization, `(θ, n, m) ↦ ∑ⱼ nⱼ λ_{uⱼ} + dm`. -/
private theorem toAdd_logDeriv_gaugeParam {b : Type*} [Fintype b]
    (u : b → C^∞⟮I₀, M; 𝓡 1, Circle⟯) (K : Submodule ℝ (A.sobolevSpace (s + 1)))
    (q : Icc (-π) π × (b → ℤ) × K) :
    (SobolevGaugeGroup.logDeriv B (gaugeParam u K q)).toAdd =
      ∑ j, q.2.1 j • sobolevCircleLogDeriv B s (u j) + dₛ q.2.2 := by
  simp only [gaugeParam, map_mul, map_prod, map_zpow, SobolevGaugeGroup.logDeriv_ofSmooth,
    SobolevGaugeGroup.logDeriv_exp, toAdd_mul, toAdd_prod, toAdd_zpow, toAdd_ofAdd, map_add,
    sobolevCovariantDerivativeCLM_ofContMDiffSection_trivialConst, zero_add]

/-- The gauge transformation `e^{i (g + k)}`, for smooth `g`, is `e^{i g} e^{i k}`. -/
private theorem exp_ofAdd_smoothToSobolev_add (g : C^∞⟮I₀, M; ℝ⟯) (k : A.sobolevSpace (s + 1)) :
    SobolevGaugeGroup.exp A s (.ofAdd (smoothToSobolev A (s + 1) g + k)) =
      SobolevGaugeGroup.ofSmooth A s g.circleExp * SobolevGaugeGroup.exp A s (.ofAdd k) := by
  rw [ofAdd_add, map_mul, SobolevGaugeGroup.ofSmooth_circleExp]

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
  obtain ⟨r, k, hk, hr⟩ :=
    exists_eq_ofContMDiffSection_trivialConst_add A (smoothToSobolev A (s + 1) (c' + h') + f)
  set θ := Complex.arg (Circle.exp r)
  have hθ : θ ∈ Icc (-π) π := Ioc_subset_Icc_self (Complex.arg_mem_Ioc _)
  have he : (ContMDiffMap.const θ : C^∞⟮I₀, M; ℝ⟯).circleExp =
      (ContMDiffMap.const r : C^∞⟮I₀, M; ℝ⟯).circleExp :=
    ContMDiffMap.ext fun x ↦ by
      simp only [ContMDiffMap.circleExp_apply, ContMDiffMap.const_apply]
      exact Circle.exp_arg _
  refine ⟨(⟨θ, hθ⟩, m.toAdd, ⟨k, hk⟩), ?_⟩
  rw [hv]
  calc gaugeParam u (A.sobolevIntegralL (s + 1)).ker (⟨θ, hθ⟩, m.toAdd, ⟨k, hk⟩)
      = SobolevGaugeGroup.ofSmooth A s (∏ j, u j ^ m.toAdd j) *
          (SobolevGaugeGroup.ofSmooth A s (ContMDiffMap.const θ).circleExp *
            SobolevGaugeGroup.exp A s (.ofAdd k)) :=
        by rw [gaugeParam, ← smoothToSobolev_const, exp_ofAdd_smoothToSobolev_add]
    _ = SobolevGaugeGroup.ofSmooth A s (∏ j, u j ^ m.toAdd j) *
          SobolevGaugeGroup.exp A s (.ofAdd (smoothToSobolev A (s + 1) (c' + h') + f)) := by
        rw [he, ← exp_ofAdd_smoothToSobolev_add, smoothToSobolev_const, ← hr]
    _ = SobolevGaugeGroup.ofSmooth A s ((∏ j, u j ^ m.toAdd j) * (c' + h').circleExp) *
          SobolevGaugeGroup.exp A s (.ofAdd f) := by
        simp only [ofAdd_add, map_mul, SobolevGaugeGroup.ofSmooth_circleExp, mul_assoc]

private theorem isProperMap_toAdd_logDeriv_aux :
    IsProperMap fun g : SobolevGaugeGroup A s ↦ (SobolevGaugeGroup.logDeriv B g).toAdd := by
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  refine isProperMap_of_comp_of_surj (continuous_gaugeParam (basedCircleGenerator I₀ x₀)
    (A.sobolevIntegralL (s + 1)).ker) (continuous_toAdd.comp
      (SobolevGaugeGroup.continuous_logDeriv B)) ?_ (surjective_gaugeParam x₀)
  -- The normed space of the functions of mean zero, with the norm of `H^(s + 1)`. Instance search
  -- does not find a `NormedSpace` structure compatible with the norm of the subtype.
  let : NormedAddCommGroup (A.sobolevIntegralL (s + 1)).ker := Submodule.normedAddCommGroup _
  let : NormedSpace ℝ (A.sobolevIntegralL (s + 1)).ker := Submodule.normedSpace _
  have : CompleteSpace (A.sobolevIntegralL (s + 1)).ker :=
    (A.sobolevIntegralL (s + 1)).isClosed_ker.completeSpace_coe
  have h := (dₛ ∘L (A.sobolevIntegralL (s + 1)).ker.subtypeL).isProperMap_sum_zsmul_add
    (isClosed_range_sobolevCovariantDerivativeCLM_comp_subtypeL A B s)
    (fun j ↦ sobolevCircleLogDeriv B s (basedCircleGenerator I₀ x₀ j)) fun c m h ↦ by
      have hc := eq_zero_of_sum_smul_add_d_eq_zero x₀ h
      exact ⟨hc, Subtype.ext (eq_zero_of_sobolevCovariantDerivativeCLM_eq_zero A B _ m.property
        (by simpa [hc] using h))⟩
  -- The logarithmic derivative forgets the compact factor `[-π, π]`.
  exact (congrArg IsProperMap (funext fun q ↦ toAdd_logDeriv_gaugeParam _ _ q)).mpr
    (h.comp (isProperMap_snd_of_compactSpace (X := Icc (-π) π)))

/-- A gauge transformation with vanishing logarithmic derivative is constant. -/
private theorem exists_eq_const_aux {g : SobolevGaugeGroup A s}
    (hg : SobolevGaugeGroup.logDeriv B g = 1) :
    ∃ z : Circle, g = SobolevGaugeGroup.const A s z := by
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  obtain ⟨⟨θ, m, k⟩, rfl⟩ := surjective_gaugeParam x₀ g
  have h := (toAdd_logDeriv_gaugeParam (B := B) _ _ (θ, m, k)).symm.trans
    (congrArg Multiplicative.toAdd hg)
  simp only [toAdd_one] at h
  have hm := eq_zero_of_sum_smul_add_d_eq_zero x₀ (c := fun j ↦ (m j : ℝ)) (f := k.val) (by
    simpa only [Int.cast_smul_eq_zsmul] using h)
  have hm' : m = 0 := funext fun j ↦ Int.cast_eq_zero.1 (congrFun hm j)
  subst hm'
  have hk : k = 0 := Subtype.ext
    (eq_zero_of_sobolevCovariantDerivativeCLM_eq_zero A B _ k.property (by simpa using h))
  subst hk
  refine ⟨Circle.exp θ, ?_⟩
  simp only [gaugeParam, Pi.zero_apply, zpow_zero, Finset.prod_const_one, map_one, one_mul,
    ZeroMemClass.coe_zero, add_zero]
  rw [← smoothToSobolev_const, ← SobolevGaugeGroup.ofSmooth_circleExp,
    SobolevGaugeGroup.const_apply]
  exact congrArg _ (ContMDiffMap.ext fun x ↦ by simp)

end Surjective

/-! ### Properness -/

namespace SobolevGaugeGroup

variable [PathConnectedSpace M]

/-- **The logarithmic derivative is proper.** -/
theorem isProperMap_logDeriv : IsProperMap (logDeriv (A := A) (s := s) B) :=
  have : AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1) :=
    addGroup_fg_singularHomology_of_isManifold 𝓘(ℝ, CoordinateSpace n) 1
  of_forall_riemannianBundle (I := I₀) (M := M) fun {_ _} ↦
    (congrArg IsProperMap (funext fun g ↦ by
      rw [Function.comp_apply, Homeomorph.ofAdd_apply, ofAdd_toAdd])).mp
      (Homeomorph.ofAdd.isProperMap.comp isProperMap_toAdd_logDeriv_aux)

/-- **The kernel of the logarithmic derivative** consists of the constant gauge transformations. -/
theorem logDeriv_eq_one_iff {g : SobolevGaugeGroup A s} :
    logDeriv B g = 1 ↔ ∃ z : Circle, g = const A s z := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · have : AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1) :=
      addGroup_fg_singularHomology_of_isManifold 𝓘(ℝ, CoordinateSpace n) 1
    exact of_forall_riemannianBundle (I := I₀) (M := M) fun {_ _} ↦
      exists_eq_const_aux hg
  rintro ⟨z, rfl⟩
  rw [const_apply, logDeriv_ofSmooth, sobolevCircleLogDeriv_def,
    ContMDiffMap.circleLogDeriv_const, map_zero, map_zero, ofAdd_zero]

end SobolevGaugeGroup

end TauCeti.SeibergWitten
