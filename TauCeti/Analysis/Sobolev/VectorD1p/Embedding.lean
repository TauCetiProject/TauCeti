/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.D1p0.Range
public import TauCeti.Analysis.Sobolev.VectorD1p.Membership
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# The Sobolev embedding of the vector-valued homogeneous space `\dot W^{1,p}(E; V)`

Let `n` be the dimension of `E`, let `1/p⋆ + 1/n = 1/p` with `p⋆ ≠ ∞`, and let `V` be a real
finite-dimensional space. This file studies `D^{1,p}(E; V) = {u ∈ L^{p⋆} : ∇u ∈ Lᵖ}`
(`TauCeti.VectorD1p` on the whole space, for the exponents `p⋆` and `p`), which on `ℝ⁴` and for
`p = 2` is
`\dot H^1(ℝ⁴; V) = {u ∈ L⁴ : ∇u ∈ L²}`.

For `V = ℝ` it is the completion `D^{1,p}_0(E)` of the test functions in the gradient norm
(`TauCeti.VectorD1p.ofD1p0`), so a basis of `V` identifies it with a product of `dim V` copies of
`D^{1,p}_0(E)` (`Module.Basis.vectorD1pEquivD1p0`). It follows that the test functions are dense and
that `‖u‖_{p⋆} ≤ C ‖∇u‖_p`. The norm of `D^{1,p}(E; V)` is therefore equivalent to `‖∇u‖_p`.

## Main declarations

* `TauCeti.VectorD1p.ofD1p0`: `D^{1,p}_0(E) ≃L[ℝ] D^{1,p}(E; ℝ)`.
* `Module.Basis.vectorD1pEquivD1p0`: `D^{1,p}(E; V) ≃L[ℝ] (ι → D^{1,p}_0(E))`.
* `TauCeti.VectorD1p.denseRange_ofTestFunctionₗ`: density of `C_c^∞(E; V)`.
* `TauCeti.MemD1p.exists_seq_tendsto_eLpNorm_sub`: the same for functions, with convergence of the
  values in `L^{p⋆}` and of the derivatives in `Lᵖ`.
* `TauCeti.VectorD1p.norm_valueTopL_le_mul_norm_weakFDerivTopL`: the Sobolev inequality.

## References

* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics 14, AMS (2001),
  Sections 8.2 and 8.3, for the homogeneous space of functions vanishing at infinity with
  square-integrable gradient, and Sobolev's inequality on it.
-/

public section

noncomputable section

open Filter MeasureTheory Module Set TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ pstar)]

namespace VectorD1p

/-! ### The scalar space -/

variable (μ) in
/-- The map `D^{1,p}_0(E) → D^{1,p}(E; ℝ)` that sends a gradient field `∇u` to the function `u` with
its weak derivative. -/
private def ofD1p0Aux (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    D1p0 μ ⊤ p →L[ℝ] VectorD1p μ ⊤ ℝ pstar p :=
  LinearMap.mkContinuous
    { toFun u := mk (D1p0.sobolevEmbeddingL hexp u)
        ((innerSL ℝ : E →L⋆[ℝ] E →L[ℝ] ℝ).compLp (u : Lp E p (μ.restrict (⊤ : Opens E))))
        ((D1p0.hasWeakFDerivOn_sobolevEmbeddingL hpstar hexp u).congr_ae_deriv <|
          Filter.EventuallyEq.symm <| (innerSL ℝ : E →L⋆[ℝ] E →L[ℝ] ℝ).coeFn_compLp
            (u : Lp E p (μ.restrict (⊤ : Opens E))))
      map_add' u v := ext <| by simp only [valueL_mk, map_add]
      map_smul' c u := ext <| by simp only [valueL_mk, map_smul, RingHom.id_apply] }
    (SNormLESNormFDerivOfEqConst ℝ μ p.toReal + 1) fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, norm_eq, valueL_mk, weakFDerivL_mk, add_mul]
      gcongr
      · exact D1p0.norm_sobolevEmbeddingL_le hpstar hexp u
      · refine (ContinuousLinearMap.norm_compLp_le _ _).trans ?_
        rw [Submodule.norm_coe]
        gcongr
        exact norm_innerSL_le ℝ

private theorem valueL_ofD1p0Aux (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : D1p0 μ ⊤ p) :
    valueL μ ⊤ ℝ pstar p (ofD1p0Aux μ hpstar hexp u) = D1p0.sobolevEmbeddingL hexp u :=
  valueL_mk _ _ _

variable (μ) in
/-- **`D^{1,p}_0(E) = D^{1,p}(E; ℝ)`**: the completion of the test functions in the gradient norm is
the space of all `u ∈ L^{p⋆}` with weak gradient in `Lᵖ`, with equivalent norms. A gradient field
`∇u` is sent to `u`. -/
def ofD1p0 (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    D1p0 μ ⊤ p ≃L[ℝ] VectorD1p μ ⊤ ℝ pstar p :=
  ContinuousLinearEquiv.ofBijective (ofD1p0Aux μ hpstar hexp)
    (LinearMap.ker_eq_bot.2 fun u v h ↦ D1p0.sobolevEmbeddingL_injective hpstar hexp <| by
      rw [← valueL_ofD1p0Aux hpstar, ← valueL_ofD1p0Aux hpstar]
      exact congrArg _ h)
    (LinearMap.range_eq_top.2 fun v ↦ by
      have hv : valueL μ ⊤ ℝ pstar p v ∈ Set.range (D1p0.sobolevEmbeddingL (mu := μ) hexp) := by
        refine (D1p0.mem_range_sobolevEmbeddingL_iff hpstar hexp _).2
          ⟨fun x ↦ (InnerProductSpace.toDual ℝ E).symm (weakFDerivL μ ⊤ ℝ pstar p v x),
            ((Lp.memLp (weakFDerivL μ ⊤ ℝ pstar p v)).mono_measure
              (Measure.restrict_coe_opens_top μ).ge).of_le_mul (c := 1)
              ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_aestronglyMeasurable
                ((Lp.aestronglyMeasurable _).mono_measure
                  (Measure.restrict_coe_opens_top μ).ge))
              (.of_forall fun x ↦ by simp), ?_⟩
        refine (hasWeakFDerivOn v).congr_ae_deriv (.of_forall fun x ↦ ?_)
        ext y
        simp
      obtain ⟨u, hu⟩ := hv
      exact ⟨u, ext ((valueL_ofD1p0Aux hpstar hexp u).trans hu)⟩)

-- The next three lemmas are not `simp` lemmas: `TopologicalSpace.Opens.coe_top` rewrites the
-- measure `μ.restrict ↑⊤` in the types of their left-hand sides, which are therefore not in `simp`
-- normal form.
/-- The identification `D^{1,p}_0(E) = D^{1,p}(E; ℝ)` sends a gradient field to its Sobolev
realisation. -/
theorem valueL_ofD1p0 (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (u : D1p0 μ ⊤ p) :
    valueL μ ⊤ ℝ pstar p (ofD1p0 μ hpstar hexp u) = D1p0.sobolevEmbeddingL hexp u :=
  valueL_ofD1p0Aux hpstar hexp u

/-- The weak derivative of the function with gradient field `u` is `x ↦ ⟪u x, ·⟫`. -/
theorem weakFDerivL_ofD1p0 (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : D1p0 μ ⊤ p) :
    weakFDerivL μ ⊤ ℝ pstar p (ofD1p0 μ hpstar hexp u) =
      (innerSL ℝ : E →L⋆[ℝ] E →L[ℝ] ℝ).compLp
        (u : Lp E p (μ.restrict (⊤ : Opens E))) :=
  weakFDerivL_mk _ _ _

theorem sobolevEmbeddingL_ofD1p0_symm (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : VectorD1p μ ⊤ ℝ pstar p) :
    D1p0.sobolevEmbeddingL hexp ((ofD1p0 μ hpstar hexp).symm u) = valueL μ ⊤ ℝ pstar p u := by
  rw [← valueL_ofD1p0 hpstar, ContinuousLinearEquiv.apply_symm_apply]

/-- The identification `D^{1,p}_0(E) = D^{1,p}(E; ℝ)` is the identity on test functions. -/
theorem ofD1p0_ofTestFunctionₗ (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ofD1p0 μ hpstar hexp (D1p0.ofTestFunctionₗ μ ⊤ p φ) = ofTestFunctionₗ μ ⊤ ℝ pstar p φ := by
  refine ext (Lp.ext ?_)
  rw [valueL_ofD1p0, valueL_ofTestFunctionₗ, D1p0.sobolevEmbeddingL_ofTestFunctionₗ hpstar]
  exact Filter.EventuallyEq.trans (testFunctionLp_apply_ae pstar φ)
    (Filter.EventuallyEq.symm (TestFunction.coeFn_ambientToLp φ))

/-! ### Coordinates and test functions -/

variable [FiniteDimensional ℝ V]

/-- **Coordinates.** A basis of `V` identifies `D^{1,p}(E; V)` with the product of `dim V` copies of
the completion `D^{1,p}_0(E)` of the real test functions in the gradient norm. -/
def _root_.Module.Basis.vectorD1pEquivD1p0 {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V)
    (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    VectorD1p μ ⊤ V pstar p ≃L[ℝ] (ι → D1p0 μ ⊤ p) :=
  b.vectorD1pCoordinatesEquiv.trans
    (ContinuousLinearEquiv.piCongrRight fun _ ↦ (ofD1p0 μ hpstar hexp).symm)

@[simp]
theorem _root_.Module.Basis.vectorD1pEquivD1p0_apply {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ V) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : VectorD1p μ ⊤ V pstar p) (i : ι) :
    b.vectorD1pEquivD1p0 hpstar hexp u i = (ofD1p0 μ hpstar hexp).symm
      ((b.coord i).toContinuousLinearMap.compVectorD1pL μ ⊤ pstar p u) :=
  congrArg (ofD1p0 μ hpstar hexp).symm (b.vectorD1pCoordinatesEquiv_apply u i)

@[simp]
theorem _root_.Module.Basis.vectorD1pEquivD1p0_symm_apply {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ V) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : ι → D1p0 μ ⊤ p) :
    (b.vectorD1pEquivD1p0 hpstar hexp).symm u =
      ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (b i)).compVectorD1pL μ ⊤ pstar p
        (ofD1p0 μ hpstar hexp (u i)) :=
  b.vectorD1pCoordinatesEquiv_symm_apply fun i ↦ ofD1p0 μ hpstar hexp (u i)

/-- **The test functions `C_c^∞(E; V)` are dense in `D^{1,p}(E; V)`.** -/
theorem denseRange_ofTestFunctionₗ (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    DenseRange (ofTestFunctionₗ μ ⊤ V pstar p) := by
  have hreal : DenseRange (ofTestFunctionₗ μ ⊤ ℝ pstar p) := by
    have h := (ofD1p0 μ hpstar hexp).surjective.denseRange.comp
      (D1p0.denseRange_ofTestFunctionₗ (mu := μ) (Omega := ⊤) (p := p))
      (ofD1p0 μ hpstar hexp).continuous
    refine h.mono ?_
    rintro _ ⟨φ, rfl⟩
    exact ⟨φ, (ofD1p0_ofTestFunctionₗ hpstar hexp φ).symm⟩
  intro u
  rw [← LinearMap.coe_range, ← Submodule.topologicalClosure_coe, SetLike.mem_coe,
    ← (Module.finBasis ℝ V).sum_compVectorD1pL_toSpanSingleton_coord u]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, LinearMap.coe_range]
  refine map_mem_closure (ContinuousLinearMap.continuous _) (hreal _) ?_
  rintro _ ⟨φ, rfl⟩
  exact ⟨_, (ContinuousLinearMap.compVectorD1pL_ofTestFunctionₗ _ φ).symm⟩

/-- **Approximation by test functions.** Let `1/p⋆ + 1/n = 1/p` with `p⋆ ≠ ∞`. If `u ∈ L^{p⋆}` has
the weak derivative `D ∈ Lᵖ` on the whole space, then there are test functions `φⱼ` with `φⱼ → u` in
`L^{p⋆}` and `∇φⱼ → D` in `Lᵖ`. -/
theorem _root_.TauCeti.MemD1p.exists_seq_tendsto_eLpNorm_sub (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) {u : E → V} (hu : MemD1p pstar p ⊤ u μ)
    {D : E → E →L[ℝ] V} (hD : HasWeakFDerivOn μ ⊤ u D) :
    ∃ φ : ℕ → 𝓓(⊤, V), Tendsto (fun j ↦ eLpNorm (⇑(φ j) - u) pstar μ) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ eLpNorm (fderiv ℝ (φ j) - D) p μ) atTop (𝓝 0) := by
  obtain ⟨w, hw⟩ := exists_valueL_ae_eq_iff_memD1p.2 hu
  rw [← coeFn_valueTopL] at hw
  have hwD : weakFDerivTopL μ V pstar p w =ᵐ[μ] D := by
    have h := ((hasWeakFDerivOn_top w).congr_ae hw).ae_eq hD
    rwa [Measure.restrict_coe_opens_top] at h
  rw [Measure.restrict_coe_opens_top] at hw
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1
    (denseRange_ofTestFunctionₗ (μ := μ) (V := V) hpstar hexp w)
  choose φ hφ using hv
  refine ⟨φ, ?_, ?_⟩
  · refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
      (((valueTopL μ V pstar p).continuous.tendsto w).comp hlim)).congr fun j ↦
        eLpNorm_congr_ae ?_
    rw [Function.comp_apply, ← hφ j, valueTopL_ofTestFunctionₗ]
    exact (TestFunction.coeFn_ambientToLp (φ j)).sub hw
  · refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
      (((weakFDerivTopL μ V pstar p).continuous.tendsto w).comp hlim)).congr fun j ↦
        eLpNorm_congr_ae ?_
    rw [Function.comp_apply, ← hφ j, weakFDerivTopL_ofTestFunctionₗ]
    exact (TestFunction.coeFn_ambientToLp_fderivCLM (k := ⊤) le_top (φ j)).sub hwD

/-! ### The Sobolev inequality -/

/-- **The Gagliardo–Nirenberg–Sobolev inequality** `‖u‖_{p⋆} ≤ C ‖∇u‖_p` on `D^{1,p}(E; V)`, with
Mathlib's constant for `V`-valued functions. -/
theorem norm_valueTopL_le_mul_norm_weakFDerivTopL (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : VectorD1p μ ⊤ V pstar p) :
    ‖valueTopL μ V pstar p u‖ ≤
      SNormLESNormFDerivOfEqConst V μ p.toReal * ‖weakFDerivTopL μ V pstar p u‖ := by
  refine (denseRange_ofTestFunctionₗ hpstar hexp).induction_on u
    (isClosed_le (by fun_prop) (by fun_prop)) fun φ ↦ ?_
  have h := eLpNorm_le_eLpNorm_fderiv_of_inv_add_inv_eq_inv μ (φ.contDiff.of_le (by simp))
    φ.hasCompactSupport Fact.out hpstar hexp
  have hDφ := eLpNorm_congr_ae (p := p)
    (TestFunction.coeFn_ambientToLp_fderivCLM (p := p) (ν := μ) (k := ⊤) le_top φ)
  rw [valueTopL_ofTestFunctionₗ, weakFDerivTopL_ofTestFunctionₗ, TestFunction.norm_ambientToLp,
    Lp.norm_def, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _)) ?_
  rwa [hDφ]

/-- The norm of `D^{1,p}(E; V)` is at most a constant times `‖∇u‖_p`. With
`TauCeti.VectorD1p.norm_weakFDerivL_le` and `TauCeti.VectorD1p.norm_weakFDerivTopL`, the two are
equivalent norms. -/
theorem norm_le_mul_norm_weakFDerivTopL (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : VectorD1p μ ⊤ V pstar p) :
    ‖u‖ ≤ (SNormLESNormFDerivOfEqConst V μ p.toReal + 1) * ‖weakFDerivTopL μ V pstar p u‖ := by
  rw [norm_eq, ← norm_valueTopL, ← norm_weakFDerivTopL, add_mul, one_mul]
  gcongr
  exact norm_valueTopL_le_mul_norm_weakFDerivTopL hpstar hexp u

end VectorD1p

end TauCeti
