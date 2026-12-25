/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.D1p0.Range
public import TauCeti.Analysis.Sobolev.VectorD1p.Basic
public import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Analysis.Distribution.TestFunction.Postcomp
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# The Sobolev embedding of the vector-valued homogeneous space `\dot W^{1,p}(E; V)`

Let `n` be the dimension of `E`, let `1/p⋆ + 1/n = 1/p` with `p⋆ ≠ ∞`, and let `V` be a real
finite-dimensional space. This file studies `D^{1,p}(E; V) = {u ∈ L^{p⋆} : ∇u ∈ Lᵖ}`
(`TauCeti.VectorD1p` for the exponents `p⋆` and `p`), which on `ℝ⁴` and for `p = 2` is
`\dot H^1(ℝ⁴; V) = {u ∈ L⁴ : ∇u ∈ L²}`.

For `V = ℝ` it is the completion `D^{1,p}_0(E)` of the test functions in the gradient norm
(`TauCeti.VectorD1p.ofD1p0`), so a basis of `V` identifies it with a product of `dim V` copies of
`D^{1,p}_0(E)` (`Module.Basis.vectorD1pEquivD1p0`). It follows that the test functions are dense and
that `‖u‖_{p⋆} ≤ C ‖∇u‖_p`. The norm of `D^{1,p}(E; V)` is therefore equivalent to `‖∇u‖_p`.

## Main declarations

* `TauCeti.VectorD1p.ofD1p0`: `D^{1,p}_0(E) ≃L[ℝ] D^{1,p}(E; ℝ)`.
* `Module.Basis.vectorD1pEquivD1p0`: `D^{1,p}(E; V) ≃L[ℝ] (ι → D^{1,p}_0(E))`.
* `TauCeti.VectorD1p.denseRange_ofTestFunctionₗ`: density of `C_c^∞(E; V)`.
* `TauCeti.VectorD1p.norm_valueL_le_mul_norm_weakFDerivL`: the Sobolev inequality.

## References

* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics 14, AMS (2001),
  Sections 8.2 and 8.3, for the homogeneous space of functions vanishing at infinity with
  square-integrable gradient, and Sobolev's inequality on it.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped Distributions ENNReal NNReal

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
    D1p0 μ ⊤ p →L[ℝ] VectorD1p μ ℝ pstar p :=
  LinearMap.mkContinuous
    { toFun u := mk (D1p0.sobolevEmbeddingTopL hexp u)
        ((innerSL ℝ : E →L⋆[ℝ] E →L[ℝ] ℝ).compLp
          (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ) (u : Lp E p _)))
        ((D1p0.hasWeakFDerivOn_sobolevEmbeddingTopL hpstar hexp u).congr_ae_deriv <|
          ae_restrict_of_ae <| by
            filter_upwards [(innerSL ℝ : E →L⋆[ℝ] E →L[ℝ] ℝ).coeFn_compLp
              (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ) (u : Lp E p _))] with x hx
            rw [hx, coeFn_castLpₗᵢ])
      map_add' u v := ext <| by simp only [valueL_mk, map_add]
      map_smul' c u := ext <| by simp only [valueL_mk, map_smul, RingHom.id_apply] }
    (SNormLESNormFDerivOfEqConst ℝ μ p.toReal + 1) fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, norm_eq, valueL_mk, weakFDerivL_mk, add_mul]
      gcongr
      · exact D1p0.norm_sobolevEmbeddingTopL_le hpstar hexp u
      · refine (ContinuousLinearMap.norm_compLp_le _ _).trans ?_
        rw [LinearIsometryEquiv.norm_map, Submodule.norm_coe]
        gcongr
        exact norm_innerSL_le ℝ

private theorem valueL_ofD1p0Aux (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : D1p0 μ ⊤ p) :
    valueL μ ℝ pstar p (ofD1p0Aux μ hpstar hexp u) = D1p0.sobolevEmbeddingTopL hexp u :=
  valueL_mk _ _ _

variable (μ) in
/-- **`D^{1,p}_0(E) = D^{1,p}(E; ℝ)`**: the completion of the test functions in the gradient norm is
the space of all `u ∈ L^{p⋆}` with weak gradient in `Lᵖ`, with equivalent norms. A gradient field
`∇u` is sent to `u`. -/
def ofD1p0 (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    D1p0 μ ⊤ p ≃L[ℝ] VectorD1p μ ℝ pstar p :=
  ContinuousLinearEquiv.ofBijective (ofD1p0Aux μ hpstar hexp)
    (LinearMap.ker_eq_bot.2 fun u v h ↦ D1p0.sobolevEmbeddingTopL_injective hpstar hexp <| by
      rw [← valueL_ofD1p0Aux hpstar, ← valueL_ofD1p0Aux hpstar]
      exact congrArg _ h)
    (LinearMap.range_eq_top.2 fun v ↦ by
      have hv : valueL μ ℝ pstar p v ∈ Set.range (D1p0.sobolevEmbeddingTopL (mu := μ) hexp) := by
        refine (D1p0.mem_range_sobolevEmbeddingTopL_iff hpstar hexp _).2
          ⟨fun x ↦ (InnerProductSpace.toDual ℝ E).symm (weakFDerivL μ ℝ pstar p v x),
            (Lp.memLp (weakFDerivL μ ℝ pstar p v)).of_le_mul (c := 1)
              ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_aestronglyMeasurable
                (Lp.aestronglyMeasurable _)) (.of_forall fun x ↦ by simp), ?_⟩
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
    valueL μ ℝ pstar p (ofD1p0 μ hpstar hexp u) = D1p0.sobolevEmbeddingTopL hexp u :=
  valueL_ofD1p0Aux hpstar hexp u

/-- The weak derivative of the function with gradient field `u` is `x ↦ ⟪u x, ·⟫`. -/
theorem weakFDerivL_ofD1p0 (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : D1p0 μ ⊤ p) :
    weakFDerivL μ ℝ pstar p (ofD1p0 μ hpstar hexp u) =
      (innerSL ℝ : E →L⋆[ℝ] E →L[ℝ] ℝ).compLp
        (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ) (u : Lp E p _)) :=
  weakFDerivL_mk _ _ _

theorem sobolevEmbeddingTopL_ofD1p0_symm (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : VectorD1p μ ℝ pstar p) :
    D1p0.sobolevEmbeddingTopL hexp ((ofD1p0 μ hpstar hexp).symm u) = valueL μ ℝ pstar p u := by
  rw [← valueL_ofD1p0 hpstar, ContinuousLinearEquiv.apply_symm_apply]

/-- The identification `D^{1,p}_0(E) = D^{1,p}(E; ℝ)` is the identity on test functions. -/
theorem ofD1p0_ofTestFunctionₗ (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ofD1p0 μ hpstar hexp (D1p0.ofTestFunctionₗ μ ⊤ p φ) = ofTestFunctionₗ μ ℝ pstar p φ := by
  refine ext (Lp.ext ?_)
  rw [valueL_ofD1p0, valueL_ofTestFunctionₗ, D1p0.coeFn_sobolevEmbeddingTopL,
    D1p0.sobolevEmbeddingL_ofTestFunctionₗ hpstar]
  exact Filter.EventuallyEq.trans
    (Measure.ae_le_ae_restrict_coe_opens_top (testFunctionLp_apply_ae pstar φ))
    (Filter.EventuallyEq.symm (TestFunction.coeFn_ambientToLp φ))

/-! ### Coordinates and test functions -/

variable [FiniteDimensional ℝ V]

/-- **Coordinates.** A basis of `V` identifies `D^{1,p}(E; V)` with the product of `dim V` copies of
the completion `D^{1,p}_0(E)` of the real test functions in the gradient norm. -/
def _root_.Module.Basis.vectorD1pEquivD1p0 {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V)
    (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    VectorD1p μ V pstar p ≃L[ℝ] (ι → D1p0 μ ⊤ p) :=
  b.vectorD1pCoordinatesEquiv.trans
    (ContinuousLinearEquiv.piCongrRight fun _ ↦ (ofD1p0 μ hpstar hexp).symm)

@[simp]
theorem _root_.Module.Basis.vectorD1pEquivD1p0_apply {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ V) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : VectorD1p μ V pstar p) (i : ι) :
    b.vectorD1pEquivD1p0 hpstar hexp u i = (ofD1p0 μ hpstar hexp).symm
      ((b.coord i).toContinuousLinearMap.compVectorD1pL μ pstar p u) :=
  congrArg (ofD1p0 μ hpstar hexp).symm (b.vectorD1pCoordinatesEquiv_apply u i)

@[simp]
theorem _root_.Module.Basis.vectorD1pEquivD1p0_symm_apply {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ V) (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : ι → D1p0 μ ⊤ p) :
    (b.vectorD1pEquivD1p0 hpstar hexp).symm u =
      ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (b i)).compVectorD1pL μ pstar p
        (ofD1p0 μ hpstar hexp (u i)) :=
  b.vectorD1pCoordinatesEquiv_symm_apply fun i ↦ ofD1p0 μ hpstar hexp (u i)

/-- **The test functions `C_c^∞(E; V)` are dense in `D^{1,p}(E; V)`.** -/
theorem denseRange_ofTestFunctionₗ (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    DenseRange (ofTestFunctionₗ μ V pstar p) := by
  have hreal : DenseRange (ofTestFunctionₗ μ ℝ pstar p) := by
    have h := (ofD1p0 μ hpstar hexp).surjective.denseRange.comp
      (D1p0.denseRange_ofTestFunctionₗ (mu := μ) (Omega := ⊤) (p := p))
      (ofD1p0 μ hpstar hexp).continuous
    refine h.mono ?_
    rintro _ ⟨φ, rfl⟩
    exact ⟨φ, (ofD1p0_ofTestFunctionₗ hpstar hexp φ).symm⟩
  intro u
  rw [← LinearMap.coe_range, ← Submodule.topologicalClosure_coe, SetLike.mem_coe,
    ← sum_compVectorD1pL_toSpanSingleton_coord (Module.finBasis ℝ V) u]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, LinearMap.coe_range]
  refine map_mem_closure (ContinuousLinearMap.continuous _) (hreal _) ?_
  rintro _ ⟨φ, rfl⟩
  exact ⟨_, (compVectorD1pL_ofTestFunctionₗ _ φ).symm⟩

/-! ### The Sobolev inequality -/

/-- **The Gagliardo–Nirenberg–Sobolev inequality** `‖u‖_{p⋆} ≤ C ‖∇u‖_p` on `D^{1,p}(E; V)`, with
Mathlib's constant for `V`-valued functions. -/
theorem norm_valueL_le_mul_norm_weakFDerivL (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : VectorD1p μ V pstar p) :
    ‖valueL μ V pstar p u‖ ≤
      SNormLESNormFDerivOfEqConst V μ p.toReal * ‖weakFDerivL μ V pstar p u‖ := by
  refine (denseRange_ofTestFunctionₗ hpstar hexp).induction_on u
    (isClosed_le (by fun_prop) (by fun_prop)) fun φ ↦ ?_
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpne : p ≠ ∞ := ne_top_of_inv_add_inv_eq_inv hexp
  have : Nontrivial E := nontrivial_of_inv_add_inv_eq_inv hp0 hexp
  have hreal : ((pstar.toNNReal : ℝ))⁻¹ = ((p.toNNReal : ℝ))⁻¹ - ((finrank ℝ E : ℝ))⁻¹ := by
    rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.coe_toNNReal_eq_toReal, eq_sub_iff_add_eq]
    exact toReal_inv_add_inv_eq_inv hp0 hexp
  have hp1 : (1 : ℝ≥0) ≤ p.toNNReal := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_one, ENNReal.coe_toNNReal hpne]
    exact Fact.out
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq (F := V) μ (φ.contDiff.of_le (by simp))
    φ.hasCompactSupport hp1 finrank_pos hreal
  rw [ENNReal.coe_toNNReal hpstar, ENNReal.coe_toNNReal hpne,
    ENNReal.coe_toNNReal_eq_toReal] at h
  have hφ := eLpNorm_congr_ae (p := pstar)
    (TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := pstar) (ν := μ) φ)
  have hDφ := eLpNorm_congr_ae (p := p)
    (TestFunction.coeFn_ambientToLp_fderivCLM (p := p) (ν := μ) (k := ⊤) le_top φ)
  rw [valueL_ofTestFunctionₗ, weakFDerivL_ofTestFunctionₗ, Lp.norm_def, Lp.norm_def,
    ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _)) ?_
  rwa [hφ, hDφ]

/-- The norm of `D^{1,p}(E; V)` is at most a constant times `‖∇u‖_p`. With
`TauCeti.VectorD1p.norm_weakFDerivL_le`, the two are equivalent norms. -/
theorem norm_le_mul_norm_weakFDerivL (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : VectorD1p μ V pstar p) :
    ‖u‖ ≤ (SNormLESNormFDerivOfEqConst V μ p.toReal + 1) * ‖weakFDerivL μ V pstar p u‖ := by
  rw [norm_eq, add_mul, one_mul]
  gcongr
  exact norm_valueL_le_mul_norm_weakFDerivL hpstar hexp u

end VectorD1p

end TauCeti
