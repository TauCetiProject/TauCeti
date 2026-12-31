/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Basic
public import TauCeti.Analysis.InnerProductSpace.Complexification.Conj
public import TauCeti.Analysis.InnerProductSpace.Trace.Continuous
public import TauCeti.Analysis.Sobolev.VectorD1p.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Schwartz
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Connections in `\dot H^1` with divergence in `ℓ¹L²`

Let `E` be a Euclidean space, `V` a real inner product space, and
`a ∈ D^{1,p}(E; E →L[ℝ] V)`, a `V`-valued one-form with `a ∈ L^q` and `∇a ∈ Lᵖ`. Its divergence
`div a = ∑ᵢ ∂ᵢ a(eᵢ)` is the function `TauCeti.VectorD1p.divergenceL a ∈ Lᵖ(E; V)`. This file
defines the subspace `ℋ = TauCeti.DivBesovD1p V φ q p` of the `a` with

`∑ⱼ ‖Pⱼ (div a)‖_p < ∞`,

where `Pⱼ`, `j ∈ ℤ`, are the homogeneous Littlewood–Paley blocks, with the norm
`‖a‖_{D^{1,p}} + ∑ⱼ ‖Pⱼ (div a)‖_p`, and proves that it is a Banach space. For `p = 2` and `E` of
dimension four, `q = 4`, it is the space `{a ∈ \dot H^1 : ∂^ℓ a_ℓ ∈ ℓ¹L²}` of initial data for the
Yang–Mills heat flow in which the caloric connections form a submanifold.

The condition on `div a` says that its distribution lies in `\dot B^0_{p,1}`
(`TauCeti.DivBesovD1p.mem_range_toVectorD1pL_iff`), so it does not depend on the bump function `φ`
that defines the blocks (`TauCeti.DivBesovD1p.range_toVectorD1pL_eq`). The blocks act on
distributions with complex values, so they are applied to `div a` as a function with values in the
complexification `V_ℂ`.

## Main declarations

* `TauCeti.VectorD1p.divergenceL`: the divergence, a continuous linear map to `Lᵖ(E; V)`, and
  `TauCeti.VectorD1p.integral_smul_divergenceL`: it is the divergence in the sense of distributions.
* `TauCeti.DivBesovD1p`: the space `ℋ`, a Banach space.
* `TauCeti.DivBesovD1p.toVectorD1pL`: the injective inclusion into `D^{1,p}(E; E →L[ℝ] V)`.
* `TauCeti.DivBesovD1p.norm_eq`: the norm of `ℋ`.
* `TauCeti.DivBesovD1p.norm_eq_of_divergenceL_eq_zero`: on divergence-free one-forms it is the norm
  of `D^{1,p}`.
* `TauCeti.DivBesovD1p.ofTestFunctionₗ_mem_range_toVectorD1pL`: for `p = 2` the space contains the
  test functions.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599.
-/

public section

noncomputable section

open Module MeasureTheory TemperedDistribution TopologicalSpace WithLp
open scoped Distributions ENNReal InnerProductSpace SchwartzMap

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The divergence -/

namespace VectorD1p

variable {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [CompleteSpace V] {q p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ p)]

variable (μ V q p) in
/-- **The divergence** `div a = ∑ᵢ ∂ᵢ a(eᵢ)` of a one-form `a ∈ D^{1,p}(E; E →L[ℝ] V)`, in
`Lᵖ(E; V)`: the trace of the weak derivative. -/
def divergenceL : VectorD1p μ ⊤ (E →L[ℝ] V) q p →L[ℝ] Lp V p μ :=
  ((traceL : (E →L[ℝ] E →L[ℝ] V) →L[ℝ] V).compLpL p μ).comp (weakFDerivTopL μ (E →L[ℝ] V) q p)

theorem coeFn_divergenceL (a : VectorD1p μ ⊤ (E →L[ℝ] V) q p) :
    divergenceL μ V q p a =ᵐ[μ] fun x ↦ traceL (weakFDerivTopL μ (E →L[ℝ] V) q p a x) :=
  ContinuousLinearMap.coeFn_compLpL _ _

/-- **`divergenceL a` is the divergence of `a` in the sense of distributions**:
`∫ ψ div a = -∫ a(∇ψ)` for every test function `ψ`. -/
theorem integral_smul_divergenceL (a : VectorD1p μ ⊤ (E →L[ℝ] V) q p)
    (ψ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, ψ x • divergenceL μ V q p a x ∂μ =
      -∫ x, valueTopL μ (E →L[ℝ] V) q p a x (gradient (ψ : E → ℝ) x) ∂μ := by
  let b := stdOrthonormalBasis ℝ E
  set A := valueTopL μ (E →L[ℝ] V) q p a
  set D := weakFDerivTopL μ (E →L[ℝ] V) q p a
  have hψ : ContDiff ℝ 1 (ψ : E → ℝ) := ψ.contDiff.of_le (by simp)
  -- Integration by parts for the component `a(bᵢ)` in the direction `bᵢ`.
  have hi (i) : ∫ x, lineDeriv ℝ (ψ : E → ℝ) x (b i) • A x (b i) ∂μ =
      -∫ x, ψ x • D x (b i) (b i) ∂μ :=
    (hasWeakFDerivOn_iff.1 ((hasWeakFDerivOn_top a).clm_comp (.apply ℝ V (b i))) (b i))
      |>.integral_lineDeriv_smul_eq_neg_integral_smul ψ
  have hgrad (x) : A x (gradient (ψ : E → ℝ) x) =
      ∑ i, lineDeriv ℝ (ψ : E → ℝ) x (b i) • A x (b i) := by
    conv_lhs => rw [← b.sum_repr' (gradient (ψ : E → ℝ) x), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, inner_gradient_right, (hψ.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
    simp
  have htr : (fun x ↦ ψ x • divergenceL μ V q p a x) =ᵐ[μ]
      fun x ↦ ∑ i, ψ x • D x (b i) (b i) := by
    filter_upwards [coeFn_divergenceL a] with x hx
    rw [hx, ContinuousLinearMap.traceL_apply_eq_sum _ b, Finset.smul_sum]
  simp only [integral_congr_ae htr, hgrad]
  rw [integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [hi, neg_neg]
  · intro i _
    have hc : (fun x ↦ lineDeriv ℝ (ψ : E → ℝ) x (b i)) = fun x ↦ fderiv ℝ ψ x (b i) :=
      funext fun x ↦ (hψ.differentiable one_ne_zero x).lineDeriv_eq_fderiv
    refine (((ContinuousLinearMap.apply ℝ V (b i)).comp_memLp' (Lp.memLp A)).locallyIntegrable
      Fact.out).integrable_smul_left_of_hasCompactSupport ?_ ?_
    · rw [hc]
      exact (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    · rw [hc]
      exact ψ.hasCompactSupport.fderiv_apply ℝ (b i)
  · intro i _
    exact ((((ContinuousLinearMap.apply ℝ V (b i)).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] V) (b i))).comp_memLp' (Lp.memLp D)).locallyIntegrable
        Fact.out).integrable_smul_left_of_hasCompactSupport ψ.continuous ψ.hasCompactSupport

end VectorD1p

/-! ### The space `ℋ` -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {φ : ContDiffBump (0 : E)} {q p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ p)]

variable (V φ q p) in
/-- The distribution `Pⱼ (div a)`, continuous in `a`. -/
private def blockDivergenceL (j : ℤ) : VectorD1p (volume : Measure E) ⊤ (E →L[ℝ] V) q p →L[ℝ]
    𝓢'(E, WithLp 2 (Complexification V)) :=
  ((homogeneousLittlewoodPaleyBlock _ φ j ∘L
    Lp.toTemperedDistributionCLM _ volume p).restrictScalars ℝ).comp
      (((complexificationOfRealₗᵢ V).toContinuousLinearMap.compLpL p volume).comp
        (VectorD1p.divergenceL volume V q p))

private theorem blockDivergenceL_apply (j : ℤ)
    (a : VectorD1p (volume : Measure E) ⊤ (E →L[ℝ] V) q p) :
    blockDivergenceL V φ q p j a = homogeneousLittlewoodPaleyBlock _ φ j
      ((complexificationOfRealₗᵢ V).toContinuousLinearMap.compLp
        (VectorD1p.divergenceL volume V q p a) : 𝓢'(E, WithLp 2 (Complexification V))) :=
  rfl

variable (V φ p) in
/-- The `j`-th term of a sequence of `Lᵖ` functions, as a distribution. -/
private def termL (j : ℤ) :
    lp (fun _ : ℤ ↦ Lp (WithLp 2 (Complexification V)) p (volume : Measure E)) 1 →L[ℝ]
      𝓢'(E, WithLp 2 (Complexification V)) :=
  ((Lp.toTemperedDistributionCLM _ volume p).restrictScalars ℝ).comp (lp.evalCLM ℝ _ 1 j)

variable (V φ q p) in
/-- The closed subspace of `D^{1,p}(E; E →L[ℝ] V) × ℓ¹(ℤ, Lᵖ(E; V_ℂ))`, with norm the sum of the two
norms, of the pairs `(a, f)` with `fⱼ = Pⱼ (div a)` for every `j`. -/
def divBesovD1pSubmodule : ClosedSubmodule ℝ
    (WithLp 1 (VectorD1p (volume : Measure E) ⊤ (E →L[ℝ] V) q p ×
      lp (fun _ : ℤ ↦ Lp (WithLp 2 (Complexification V)) p (volume : Measure E)) 1)) where
  toSubmodule := ⨅ j, LinearMap.eqLocus
    ((termL V p j).comp (WithLp.sndL 1 ℝ _ _)).toLinearMap
    ((blockDivergenceL V φ q p j).comp (WithLp.fstL 1 ℝ _ _)).toLinearMap
  isClosed' := by
    have h := isClosed_iInter fun j ↦ isClosed_eq
      ((termL V p j).comp (WithLp.sndL 1 ℝ (VectorD1p (volume : Measure E) ⊤ (E →L[ℝ] V) q p)
        (lp (fun _ : ℤ ↦ Lp (WithLp 2 (Complexification V)) p (volume : Measure E)) 1))).continuous
      ((blockDivergenceL V φ q p j).comp (WithLp.fstL 1 ℝ _ _)).continuous
    convert h
    exact Submodule.coe_iInf _

/-- A pair `(a, f)` lies in `divBesovD1pSubmodule` exactly when `fⱼ = Pⱼ (div a)` for every `j`. -/
@[simp]
theorem mem_divBesovD1pSubmodule_iff
    {z : WithLp 1 (VectorD1p (volume : Measure E) ⊤ (E →L[ℝ] V) q p ×
      lp (fun _ : ℤ ↦ Lp (WithLp 2 (Complexification V)) p (volume : Measure E)) 1)} :
    z ∈ divBesovD1pSubmodule V φ q p ↔ ∀ j : ℤ,
      (z.snd j : 𝓢'(E, WithLp 2 (Complexification V))) = homogeneousLittlewoodPaleyBlock _ φ j
        ((complexificationOfRealₗᵢ V).toContinuousLinearMap.compLp
          (VectorD1p.divergenceL volume V q p z.fst) : 𝓢'(E, WithLp 2 (Complexification V))) :=
  Submodule.mem_iInf _

variable (V φ q p) in
/-- **The space `ℋ`** of the one-forms `a ∈ D^{1,p}(E; E →L[ℝ] V)` whose divergence satisfies
`∑ⱼ ‖Pⱼ (div a)‖_p < ∞`, with norm `‖a‖_{D^{1,p}} + ∑ⱼ ‖Pⱼ (div a)‖_p`. In dimension four, for
`q = 4` and `p = 2`, it is `{a ∈ \dot H^1 : ∂^ℓ a_ℓ ∈ ℓ¹L²}`. -/
def DivBesovD1p : Type _ := (divBesovD1pSubmodule V φ q p).toSubmodule

namespace DivBesovD1p

/-- The norm `‖a‖_{D^{1,p}} + ∑ⱼ ‖Pⱼ (div a)‖_p` of `ℋ` (`TauCeti.DivBesovD1p.norm_eq`). -/
instance instNormedAddCommGroup : NormedAddCommGroup (DivBesovD1p V φ q p) :=
  inferInstanceAs (NormedAddCommGroup (divBesovD1pSubmodule V φ q p).toSubmodule)

/-- `ℋ` is a real normed space. -/
instance instNormedSpace : NormedSpace ℝ (DivBesovD1p V φ q p) :=
  inferInstanceAs (NormedSpace ℝ (divBesovD1pSubmodule V φ q p).toSubmodule)

/-- **`ℋ` is a Banach space.** -/
instance instCompleteSpace : CompleteSpace (DivBesovD1p V φ q p) :=
  (divBesovD1pSubmodule V φ q p).isClosed.completeSpace_coe

variable (V φ q p) in
/-- The inclusion of `ℋ` into `D^{1,p}(E; E →L[ℝ] V)`. -/
def toVectorD1pL :
    DivBesovD1p V φ q p →L[ℝ] VectorD1p (volume : Measure E) ⊤ (E →L[ℝ] V) q p :=
  (WithLp.fstL 1 ℝ _ _).comp (divBesovD1pSubmodule V φ q p).toSubmodule.subtypeL

variable (V φ q p) in
/-- The blocks `Pⱼ (div a)`, `j ∈ ℤ`, of the divergence of `a ∈ ℋ`, a summable sequence in `Lᵖ`. -/
def divergenceBlocksL : DivBesovD1p V φ q p →L[ℝ]
    lp (fun _ : ℤ ↦ Lp (WithLp 2 (Complexification V)) p (volume : Measure E)) 1 :=
  (WithLp.sndL 1 ℝ _ _).comp (divBesovD1pSubmodule V φ q p).toSubmodule.subtypeL

private theorem toVectorD1pL_eq_fst (a : DivBesovD1p V φ q p) :
    toVectorD1pL V φ q p a = a.val.fst := (rfl)

private theorem divergenceBlocksL_eq_snd (a : DivBesovD1p V φ q p) :
    divergenceBlocksL V φ q p a = a.val.snd := (rfl)

/-- The `j`-th term of `divergenceBlocksL a` is the block `Pⱼ (div a)`. -/
theorem coe_divergenceBlocksL_apply (a : DivBesovD1p V φ q p) (j : ℤ) :
    (divergenceBlocksL V φ q p a j : 𝓢'(E, WithLp 2 (Complexification V))) =
      homogeneousLittlewoodPaleyBlock _ φ j
        ((complexificationOfRealₗᵢ V).toContinuousLinearMap.compLp
          (VectorD1p.divergenceL volume V q p (toVectorD1pL V φ q p a)) :
            𝓢'(E, WithLp 2 (Complexification V))) := by
  rw [toVectorD1pL_eq_fst, divergenceBlocksL_eq_snd]
  exact mem_divBesovD1pSubmodule_iff.1 a.property j

/-- An element of `ℋ` is determined by its one-form. -/
@[ext]
theorem ext {a b : DivBesovD1p V φ q p} (h : toVectorD1pL V φ q p a = toVectorD1pL V φ q p b) :
    a = b := by
  have hd : divergenceBlocksL V φ q p a = divergenceBlocksL V φ q p b :=
    lp.ext <| funext fun j ↦ Lp.toTemperedDistribution_injective <| by
      simp only [coe_divergenceBlocksL_apply, h]
  rw [toVectorD1pL_eq_fst, toVectorD1pL_eq_fst] at h
  rw [divergenceBlocksL_eq_snd, divergenceBlocksL_eq_snd] at hd
  exact Subtype.ext (WithLp.ofLp_injective 1 (Prod.ext h hd))

theorem toVectorD1pL_injective : Function.Injective (toVectorD1pL (E := E) V φ q p) :=
  fun _ _ ↦ ext

/-- **The norm of `ℋ`** is `‖a‖_{D^{1,p}} + ∑ⱼ ‖Pⱼ (div a)‖_p`. -/
theorem norm_eq (a : DivBesovD1p V φ q p) :
    ‖a‖ = ‖toVectorD1pL V φ q p a‖ + ∑' j : ℤ, ‖divergenceBlocksL V φ q p a j‖ := by
  have h : ‖divergenceBlocksL V φ q p a‖ = ∑' j : ℤ, ‖divergenceBlocksL V φ q p a j‖ := by
    simp [lp.norm_eq_tsum_rpow (p := 1) (by simp)]
  rw [← h, toVectorD1pL_eq_fst, divergenceBlocksL_eq_snd]
  exact WithLp.prod_norm_eq_of_L1 a.val

theorem norm_toVectorD1pL_le (a : DivBesovD1p V φ q p) : ‖toVectorD1pL V φ q p a‖ ≤ ‖a‖ := by
  rw [norm_eq]
  exact le_add_of_nonneg_right (tsum_nonneg fun _ ↦ norm_nonneg _)

/-- **On divergence-free one-forms the norm of `ℋ` is that of `D^{1,p}`.** -/
theorem norm_eq_of_divergenceL_eq_zero {a : DivBesovD1p V φ q p}
    (h : VectorD1p.divergenceL volume V q p (toVectorD1pL V φ q p a) = 0) :
    ‖a‖ = ‖toVectorD1pL V φ q p a‖ := by
  have h0 (j : ℤ) : divergenceBlocksL V φ q p a j = 0 := Lp.toTemperedDistribution_injective <| by
    simp [coe_divergenceBlocksL_apply, h]
  simp [norm_eq, h0]

/-- **A one-form belongs to `ℋ` exactly when its divergence belongs to `\dot B^0_{p,1}`.** -/
theorem mem_range_toVectorD1pL_iff {a : VectorD1p (volume : Measure E) ⊤ (E →L[ℝ] V) q p} :
    a ∈ Set.range (toVectorD1pL V φ q p) ↔
      ((complexificationOfRealₗᵢ V).toContinuousLinearMap.compLp
        (VectorD1p.divergenceL volume V q p a) :
          𝓢'(E, WithLp 2 (Complexification V))).MemHomogeneousBesov φ 0 p 1 := by
  constructor
  · rintro ⟨a, rfl⟩
    refine memHomogeneousBesov_iff.2 ⟨fun j ↦ divergenceBlocksL V φ q p a j,
      fun j ↦ (coe_divergenceBlocksL_apply a j).symm, ?_⟩
    simpa using (lp.memℓp (divergenceBlocksL V φ q p a)).norm
  · intro h
    obtain ⟨f, hf, hmem⟩ := memHomogeneousBesov_iff.1 h
    have hf' : Memℓp f 1 := by
      rw [memℓp_gen_iff (by simp)] at hmem ⊢
      simpa using hmem
    exact ⟨⟨WithLp.toLp 1 (a, ⟨f, hf'⟩), mem_divBesovD1pSubmodule_iff.2 fun j ↦ (hf j).symm⟩,
      toVectorD1pL_eq_fst _⟩

/-- **The one-forms in `ℋ` do not depend on the bump function** that defines the blocks. -/
theorem range_toVectorD1pL_eq (φ φ' : ContDiffBump (0 : E)) :
    Set.range (toVectorD1pL V φ q p) = Set.range (toVectorD1pL V φ' q p) :=
  Set.ext fun _ ↦ by
    simp only [mem_range_toVectorD1pL_iff]
    exact ⟨fun h ↦ h.of_bump φ', fun h ↦ h.of_bump φ⟩

/-- A one-form in `D^{1,p}` with divergence zero belongs to `ℋ`. -/
theorem mem_range_toVectorD1pL_of_divergenceL_eq_zero
    {a : VectorD1p (volume : Measure E) ⊤ (E →L[ℝ] V) q p}
    (h : VectorD1p.divergenceL volume V q p a = 0) : a ∈ Set.range (toVectorD1pL V φ q p) := by
  rw [mem_range_toVectorD1pL_iff, h, ContinuousLinearMap.compLp_zero,
    Lp.toTemperedDistribution_zero]
  exact .zero

/-- **The test functions belong to `ℋ`**, for `p = 2`. -/
theorem ofTestFunctionₗ_mem_range_toVectorD1pL
    (χ : 𝓓((⊤ : Opens E), E →L[ℝ] V)) :
    VectorD1p.ofTestFunctionₗ volume ⊤ (E →L[ℝ] V) q 2 χ ∈ Set.range (toVectorD1pL V φ q 2) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · refine mem_range_toVectorD1pL_of_divergenceL_eq_zero (Lp.ext ?_)
    filter_upwards [VectorD1p.coeFn_divergenceL (VectorD1p.ofTestFunctionₗ volume ⊤ (E →L[ℝ] V) q 2
      χ), Lp.coeFn_zero V 2 (volume : Measure E)] with x h₁ h₂
    rw [h₁, h₂, Subsingleton.elim (VectorD1p.weakFDerivTopL _ _ _ _ _ x) 0, map_zero, Pi.zero_apply]
  -- The divergence of `χ`, as a test function with values in `V_ℂ`.
  let δ : 𝓓((⊤ : Opens E), WithLp 2 (Complexification V)) :=
    TestFunction.postcompCLM ((complexificationOfRealₗᵢ V).toContinuousLinearMap.comp traceL)
      (TestFunction.fderivCLM ℝ ⊤ ⊤ χ)
  have hδ : (complexificationOfRealₗᵢ V).toContinuousLinearMap.compLp
      (VectorD1p.divergenceL volume V q 2 (VectorD1p.ofTestFunctionₗ volume ⊤ (E →L[ℝ] V) q 2 χ)) =
        (TestFunction.toSchwartzMapCLM ℝ δ).toLp 2 volume := by
    rw [← TestFunction.ambientToLp_eq_toLp_toSchwartzMapCLM (𝕜 := ℝ)]
    refine Lp.ext ?_
    filter_upwards [(complexificationOfRealₗᵢ V).toContinuousLinearMap.coeFn_compLp
        (VectorD1p.divergenceL volume V q 2
          (VectorD1p.ofTestFunctionₗ volume ⊤ (E →L[ℝ] V) q 2 χ)),
      VectorD1p.coeFn_divergenceL (VectorD1p.ofTestFunctionₗ volume ⊤ (E →L[ℝ] V) q 2 χ),
      TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := 2) (ν := (volume : Measure E))
        (TestFunction.fderivCLM ℝ ⊤ ⊤ χ),
      TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := 2) (ν := (volume : Measure E)) δ]
      with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₄, VectorD1p.weakFDerivTopL_ofTestFunctionₗ, h₃]
    simp [δ]
  rw [mem_range_toVectorD1pL_iff, hδ, Lp.toTemperedDistribution_toLp_eq]
  refine SchwartzMap.memHomogeneousBesov_two _ φ ?_ one_ne_zero
  have := Module.finrank_pos (R := ℝ) (M := E)
  simp [this]

end DivBesovD1p

end TauCeti
