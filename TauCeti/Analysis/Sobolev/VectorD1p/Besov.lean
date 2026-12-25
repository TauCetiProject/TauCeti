/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Postcomp
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Product
public import TauCeti.Analysis.Sobolev.VectorD1p.Embedding
public import TauCeti.Data.ENNReal.Holder
public import TauCeti.Data.ENNReal.Inv
import TauCeti.Analysis.Sobolev.Homogeneous.H1.Besov
import TauCeti.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Products of vector-valued functions in the energy space `\dot H^1`

Let `E` be a Euclidean space of dimension `n > 2`, let `1/q + 1/n = 1/2`, and let `V` be a real
finite-dimensional space. The space `\dot H^1(E; V) = {u ∈ L^q : ∇u ∈ L²}` is
`TauCeti.VectorD1p volume V q 2`. This file maps it to the homogeneous Besov scale and proves that a
bilinear map `B : V₁ × V₂ → F` of the values gives a bounded product

`\dot H^1(E; V₁) × \dot H^1(E; V₂) → \dot B^{2-n/2}_{2,r}(E; F)`, `1 ≤ r ≤ ∞`,

`TauCeti.VectorD1p.productL`, which is the pointwise product `x ↦ B (u x) (v x)`
(`TauCeti.VectorD1p.toDistr_productL`). For `n = 4` and `r = 1` this is the estimate
`‖B(u, v)‖_{ℓ¹L²} ≤ C ‖∇u‖₂ ‖∇v‖₂` (`TauCeti.VectorD1p.exists_norm_productL_le_of_finrank_eq_four`),
which gains summability over the frequencies on the bound of `B(u, v)` in `L²` by Hölder's
inequality.

The Littlewood–Paley blocks are defined for functions with values in a complex Banach space, so the
values of `B` are taken in such a space `F`. A product with values in a real space `W` is covered
by composing it with an inclusion of `W` in a complex space. For a Lie algebra `𝔤` of complex
matrices, for instance, `B` is the bracket `𝔤 × 𝔤 → Mₙ(ℂ)`.

## Main declarations

* `TauCeti.VectorD1p.toHomogeneousBesovSpace`: for `T : V →L[ℝ] F`, the bounded map `u ↦ T ∘ u` from
  `\dot H^1(E; V)` to `\dot B^1_{2,2}(E; F)`.
* `TauCeti.VectorD1p.productL`, `TauCeti.VectorD1p.toDistr_productL`: the product, and its
  identification with the pointwise product.
* `TauCeti.VectorD1p.exists_norm_productL_le`: the bound by the norms of the weak derivatives.
* `TauCeti.VectorD1p.productBesovL`: the product `\dot H^1 × \dot B^{s₂}_{2,2} → \dot B^s_{2,r}`
  for `-1 < s₂ < n/2` and `s = s₂ + 1 - n/2`, with its expression in a basis
  (`TauCeti.VectorD1p.productBesovL_apply`), its identification with the pointwise product when the
  second factor is a function (`TauCeti.VectorD1p.toDistr_productBesovL`), and its bound
  (`TauCeti.VectorD1p.exists_norm_productBesovL_le`).

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.6
  (homogeneous paradifferential calculus).
* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604.
-/

public section

noncomputable section

open MeasureTheory Module TopologicalSpace
open scoped ENNReal SchwartzMap

namespace TauCeti.VectorD1p

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {V V₁ V₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [CompleteSpace V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  [CompleteSpace V₂]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  (φ : ContDiffBump (0 : E)) {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-! ### The map to the homogeneous Besov space -/

/-- The scalar case of `TauCeti.VectorD1p.toHomogeneousBesovSpace`: a real function in
`\dot H^1(E)`, read as a complex function in `\dot B^1_{2,2}(E)`. -/
private def scalarBesovL (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    VectorD1p (volume : Measure E) ℝ q 2 →L[ℝ] HomogeneousBesovSpace ℂ φ 1 2 2 :=
  (((HomogeneousSobolevSpace.toHomogeneousBesovSpaceTwo ℂ φ 1).comp
    (HomogeneousH1.equivHomogeneousSobolevSpace φ
      (two_lt_of_inv_add_inv_eq_inv_two hq hexp)).toContinuousLinearEquiv.toContinuousLinearMap
    ).restrictScalars ℝ).comp <|
  (WithLp.complexificationOfRealₗᵢ (D1p0 (volume : Measure E) ⊤ 2)).toContinuousLinearMap.comp
    (ofD1p0 volume hq hexp).symm.toContinuousLinearMap

private theorem toDistr_scalarBesovL (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (u : VectorD1p (volume : Measure E) ℝ q 2) :
    (scalarBesovL φ hq hexp u).toDistr =
      (Complex.ofRealCLM.compLp (valueL volume ℝ q 2 u) : 𝓢'(E, ℂ)) := by
  refine (HomogeneousSobolevSpace.toDistr_toHomogeneousBesovSpaceTwo _).trans <|
    (HomogeneousH1.toDistr_equivHomogeneousSobolevSpace φ hq hexp _).trans ?_
  congr 1
  refine Lp.ext ?_
  filter_upwards [HomogeneousH1.coeFn_sobolevEmbeddingL hexp
    (WithLp.complexificationOfRealₗᵢ _ ((ofD1p0 volume hq hexp).symm u)),
    Complex.ofRealCLM.coeFn_compLp (valueL volume ℝ q 2 u),
    Lp.coeFn_zero ℝ q ((volume : Measure E).restrict (⊤ : Opens E))
      |>.filter_mono Measure.ae_le_ae_restrict_coe_opens_top] with x h₁ h₂ h₃
  refine h₁.trans ?_
  rw [h₂, WithLp.complexificationOfRealₗᵢ_apply]
  simp only [Complexification.ofReal_re, Complexification.ofReal_im, map_zero, h₃,
    ← D1p0.coeFn_sobolevEmbeddingTopL, sobolevEmbeddingTopL_ofD1p0_symm, Pi.zero_apply,
    Complex.ofReal_zero, mul_zero, add_zero, Complex.ofRealCLM_apply]

/-- **The energy space in the homogeneous Besov scale.** For a real-linear map `T : V →L[ℝ] F` into
a complex Banach space, the bounded map `u ↦ T ∘ u` from `\dot H^1(E; V)` to
`\dot B^1_{2,2}(E; F)`. It is determined by `TauCeti.VectorD1p.toDistr_toHomogeneousBesovSpace`, so
it does not depend on the basis of `V` used to define it. -/
def toHomogeneousBesovSpace (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (T : V →L[ℝ] F) :
    VectorD1p (volume : Measure E) V q 2 →L[ℝ] HomogeneousBesovSpace F φ 1 2 2 :=
  ∑ i, ((HomogeneousBesovSpace.postcomp φ 1 2 2 (ContinuousLinearMap.toSpanSingleton ℂ
    (T (Module.finBasis ℝ V i)))).restrictScalars ℝ).comp
      ((scalarBesovL φ hq hexp).comp
        (((Module.finBasis ℝ V).coord i).toContinuousLinearMap.compVectorD1pL volume q 2))

/-- The image of `u` in `\dot B^1_{2,2}(E; F)` is the tempered distribution of the function
`T ∘ u ∈ L^q`. -/
@[simp]
theorem toDistr_toHomogeneousBesovSpace (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (T : V →L[ℝ] F)
    (u : VectorD1p (volume : Measure E) V q 2) :
    (toHomogeneousBesovSpace φ hq hexp T u).toDistr =
      (T.compLp (valueL volume V q 2 u) : 𝓢'(E, F)) := by
  set b := Module.finBasis ℝ V
  have hsum : T.compLp (valueL volume V q 2 u) = ∑ i,
      (ContinuousLinearMap.toSpanSingleton ℂ (T (b i))).compLp
        (Complex.ofRealCLM.compLp ((b.coord i).toContinuousLinearMap.compLp
          (valueL volume V q 2 u))) := by
    refine Lp.ext (.trans ?_ (Lp.coeFn_finsetSum _ _).symm)
    have h₁ := ae_all_iff.2 fun i ↦ (ContinuousLinearMap.toSpanSingleton ℂ (T (b i))).coeFn_compLp
      (Complex.ofRealCLM.compLp ((b.coord i).toContinuousLinearMap.compLp (valueL volume V q 2 u)))
    have h₂ := ae_all_iff.2 fun i ↦ Complex.ofRealCLM.coeFn_compLp
      ((b.coord i).toContinuousLinearMap.compLp (valueL volume V q 2 u))
    have h₃ := ae_all_iff.2 fun i ↦ (b.coord i).toContinuousLinearMap.coeFn_compLp
      (valueL volume V q 2 u)
    filter_upwards [h₁, h₂, h₃, T.coeFn_compLp (valueL volume V q 2 u)] with x h₁ h₂ h₃ h₄
    rw [h₄]
    simp only [Finset.sum_apply, h₁, h₂, h₃, ContinuousLinearMap.toSpanSingleton_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Complex.ofRealCLM_apply,
      Complex.coe_smul]
    conv_lhs => rw [← b.sum_repr (valueL volume V q 2 u x)]
    simp only [map_sum, map_smul]
  rw [hsum, ← HomogeneousBesovSpace.toDistrₗ_apply, toHomogeneousBesovSpace, sum_apply, map_sum,
    ← Lp.toTemperedDistributionCLM_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext ψ
  simp only [HomogeneousBesovSpace.toDistrₗ_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', HomogeneousBesovSpace.toDistr_postcomp_apply,
    toDistr_scalarBesovL, valueL_compVectorD1pL, Lp.toTemperedDistributionCLM_apply,
    Lp.toTemperedDistribution_compLp_apply, b]

/-- `T ↦ T ∘ u` is additive in `T`. -/
theorem toHomogeneousBesovSpace_add (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (S T : V →L[ℝ] F) :
    toHomogeneousBesovSpace φ hq hexp (S + T) =
      toHomogeneousBesovSpace φ hq hexp S + toHomogeneousBesovSpace φ hq hexp T := by
  refine ContinuousLinearMap.ext fun u ↦ HomogeneousBesovSpace.ext ?_
  rw [add_apply, HomogeneousBesovSpace.toDistr_add]
  simp only [toDistr_toHomogeneousBesovSpace, ContinuousLinearMap.add_compLp,
    Lp.toTemperedDistribution_add]

/-- `T ↦ T ∘ u` is homogeneous in `T`. -/
theorem toHomogeneousBesovSpace_smul (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (c : ℝ) (T : V →L[ℝ] F) :
    toHomogeneousBesovSpace φ hq hexp (c • T) = c • toHomogeneousBesovSpace φ hq hexp T := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [smul_apply, ← map_smul]
  refine HomogeneousBesovSpace.ext ?_
  rw [toDistr_toHomogeneousBesovSpace, toDistr_toHomogeneousBesovSpace, map_smul,
    ← T.compLpL_apply, map_smul, T.compLpL_apply, ContinuousLinearMap.smul_compLp]

/-! ### The product -/

omit [Fact (1 ≤ q)] in
/-- `\dot H^1 = \dot B^1_{2,2}` is below the critical order `n/2` when `n > 2`. -/
private theorem one_lt_natCast_div_two {n : ℕ} (hq : q ≠ ∞)
    (hexp : q⁻¹ + (n : ℝ≥0∞)⁻¹ = 2⁻¹) : (1 : ℝ) < (n : ℝ) / 2 := by
  have h : (2 : ℝ) < n := by exact_mod_cast two_lt_of_inv_add_inv_eq_inv_two hq hexp
  linarith

/-- The Sobolev conjugate of `2` is greater than one. -/
private theorem one_lt_of_inv_add_inv_eq_inv_two {n : ℕ} (hexp : q⁻¹ + (n : ℝ≥0∞)⁻¹ = 2⁻¹) :
    1 < q := by
  refine lt_of_le_of_ne Fact.out ?_
  rintro rfl
  exact absurd (hexp.symm ▸ le_self_add : (1 : ℝ≥0∞)⁻¹ ≤ 2⁻¹) (by norm_num)

section Product

variable {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W] {s s₂ : ℝ}

/-- The sum over a basis `b` of `V₁` of the products of the coordinates of `u` with `Tᵢ v`, the
common form of `TauCeti.VectorD1p.productL` and `TauCeti.VectorD1p.productBesovL`. -/
private def coordProductL (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (hs : 1 + s₂ = s + (finrank ℝ E : ℝ) / 2) (h₂ : s₂ < (finrank ℝ E : ℝ) / 2) (h₀ : 0 < 1 + s₂)
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (T : V₁ → W →L[ℝ] HomogeneousBesovSpace F φ s₂ 2 2) :
    VectorD1p (volume : Measure E) V₁ q 2 →L[ℝ] W →L[ℝ] HomogeneousBesovSpace F φ s 2 r :=
  ∑ i, ((HomogeneousBesovSpace.smulL (F := F) (φ := φ) hs (one_lt_natCast_div_two hq hexp)
    h₂ h₀ r).bilinearRestrictScalars ℝ ℝ).bilinearComp
      (toHomogeneousBesovSpace φ hq hexp (Complex.ofRealCLM.comp
        ((Module.finBasis ℝ V₁).coord i).toContinuousLinearMap))
      (T (Module.finBasis ℝ V₁ i))

private theorem coordProductL_apply (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (hs : 1 + s₂ = s + (finrank ℝ E : ℝ) / 2) (h₂ : s₂ < (finrank ℝ E : ℝ) / 2) (h₀ : 0 < 1 + s₂)
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (T : V₁ → W →L[ℝ] HomogeneousBesovSpace F φ s₂ 2 2)
    (u : VectorD1p (volume : Measure E) V₁ q 2) (w : W) :
    coordProductL φ hq hexp hs h₂ h₀ r T u w =
      ∑ i, HomogeneousBesovSpace.smulL hs (one_lt_natCast_div_two hq hexp) h₂ h₀ r
        (toHomogeneousBesovSpace φ hq hexp (Complex.ofRealCLM.comp
          ((Module.finBasis ℝ V₁).coord i).toContinuousLinearMap) u)
        (T (Module.finBasis ℝ V₁ i) w) := by
  simp only [coordProductL, sum_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.bilinearRestrictScalars_apply, ContinuousLinearMap.coe_restrictScalars']

/-- If each `T x w` is the function `B x ∘ g`, then `coordProductL` is the pointwise product. -/
private theorem toDistr_coordProductL (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (hs : 1 + s₂ = s + (finrank ℝ E : ℝ) / 2) (h₂ : s₂ < (finrank ℝ E : ℝ) / 2) (h₀ : 0 < 1 + s₂)
    (r : ℝ≥0∞) [Fact (1 ≤ r)] {T : V₁ → W →L[ℝ] HomogeneousBesovSpace F φ s₂ 2 2}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (B : V₁ →L[ℝ] X →L[ℝ] F)
    {p₂ m : ℝ≥0∞} [Fact (1 ≤ p₂)] [Fact (1 ≤ m)] [q.HolderTriple p₂ m]
    (hp₂ : p₂ ≠ ∞) {g : Lp X p₂ (volume : Measure E)} {w : W}
    (hT : ∀ x, (T x w).toDistr = ((B x).compLp g : 𝓢'(E, F)))
    (u : VectorD1p (volume : Measure E) V₁ q 2) :
    (coordProductL φ hq hexp hs h₂ h₀ r T u w).toDistr =
      (B.holder m (valueL volume V₁ q 2 u) g : 𝓢'(E, F)) := by
  set b := Module.finBasis ℝ V₁
  set f := valueL volume V₁ q 2 u
  have hq1 := one_lt_of_inv_add_inv_eq_inv_two hexp
  have hp₂' : 1 < p₂ := by
    -- `1/p₂ < 1/q + 1/p₂ = 1/m ≤ 1`.
    refine ENNReal.inv_lt_one.1 (lt_of_lt_of_le ?_ (ENNReal.inv_le_one.2 (Fact.out : 1 ≤ m)))
    rw [← ENNReal.HolderTriple.inv_add_inv_eq_inv q p₂ m, add_comm]
    exact ENNReal.lt_add_right (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le Fact.out).ne')
      (ENNReal.inv_ne_zero.2 hq)
  have hsum : B.holder m f g = ∑ i, ((((Complex.ofRealCLM.comp
      (b.coord i).toContinuousLinearMap).compLp f) • ((B (b i)).compLp g)) :
        Lp F m (volume : Measure E)) := by
    refine Lp.ext (Filter.EventuallyEq.trans ?_ (Lp.coeFn_finsetSum _ _).symm)
    have h₁ := ae_all_iff.2 fun i ↦ Lp.coeFn_lpSMul (r := m)
      ((Complex.ofRealCLM.comp (b.coord i).toContinuousLinearMap).compLp f) ((B (b i)).compLp g)
    have h₂ := ae_all_iff.2 fun i ↦
      (Complex.ofRealCLM.comp (b.coord i).toContinuousLinearMap).coeFn_compLp f
    have h₃ := ae_all_iff.2 fun i ↦ (B (b i)).coeFn_compLp g
    filter_upwards [h₁, h₂, h₃, B.coeFn_holder (r := m) f g] with x h₁ h₂ h₃ h₄
    rw [h₄]
    simp only [Finset.sum_apply, h₁, h₂, h₃, Pi.smul_apply', ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
      Complex.coe_smul]
    conv_lhs => rw [← b.sum_repr (f x)]
    simp only [map_sum, map_smul, sum_apply, smul_apply]
  rw [hsum, coordProductL_apply, ← HomogeneousBesovSpace.toDistrₗ_apply, map_sum,
    Lp.toTemperedDistribution_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [HomogeneousBesovSpace.toDistrₗ_apply]
  exact HomogeneousBesovSpace.toDistr_smulL_of_toDistr_eq _ _ _ _ r hq1 hq hp₂' hp₂
    (toDistr_toHomogeneousBesovSpace φ hq hexp _ u) (hT _)

/-- **The product `\dot H^1(E; V₁) × \dot H^1(E; V₂) → \dot B^s_{2,r}(E; F)`**, `s = 2 - n/2` and
`1 ≤ r ≤ ∞`, for a real-bilinear map `B : V₁ × V₂ → F` of the values. The product of `u` and `v` is
the function `x ↦ B (u x) (v x)` (`TauCeti.VectorD1p.toDistr_productL`). -/
def productL (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (hs : (1 : ℝ) + 1 = s + (finrank ℝ E : ℝ) / 2) (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (B : V₁ →L[ℝ] V₂ →L[ℝ] F) :
    VectorD1p (volume : Measure E) V₁ q 2 →L[ℝ] VectorD1p (volume : Measure E) V₂ q 2 →L[ℝ]
      HomogeneousBesovSpace F φ s 2 r :=
  coordProductL φ hq hexp hs (one_lt_natCast_div_two hq hexp) (by norm_num) r
    fun x ↦ toHomogeneousBesovSpace φ hq hexp (B x)

/-- **The product is the pointwise product**: the distribution of `productL B u v` is the function
`x ↦ B (u x) (v x)`, which lies in `L^m` for `1/m = 2/q` by Hölder's inequality. -/
theorem toDistr_productL (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (hs : (1 : ℝ) + 1 = s + (finrank ℝ E : ℝ) / 2) (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (B : V₁ →L[ℝ] V₂ →L[ℝ] F) {m : ℝ≥0∞} [Fact (1 ≤ m)] [q.HolderTriple q m]
    (u : VectorD1p (volume : Measure E) V₁ q 2) (v : VectorD1p (volume : Measure E) V₂ q 2) :
    (productL φ hq hexp hs r B u v).toDistr =
      (B.holder m (valueL volume V₁ q 2 u) (valueL volume V₂ q 2 v) : 𝓢'(E, F)) := by
  exact toDistr_coordProductL φ hq hexp hs _ _ r B hq
    (fun x ↦ toDistr_toHomogeneousBesovSpace φ hq hexp (B x) v) u

variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [CompleteSpace F₂]

/-- **The product `\dot H^1(E; V₁) × \dot B^{s₂}_{2,2}(E; F₂) → \dot B^s_{2,r}(E; F)`** for
`-1 < s₂ < n/2`, `s = s₂ + 1 - n/2` and `1 ≤ r ≤ ∞`, and a map `B : V₁ × F₂ → F` of the values,
real-linear in the first variable and complex-linear in the second. On `ℝ⁴`, with
`\dot H^σ = \dot B^σ_{2,2}` and `s₂ = σ + 1`, it is `\dot H^1 × \dot H^{σ+1} → \dot H^σ` for
`-2 < σ < 1`. The second factor need not be a function. In every basis `b` of `V₁` the product is
`∑ᵢ uᵢ • B(bᵢ, v)` (`TauCeti.VectorD1p.productBesovL_apply`); if `v` is a function, it is the
pointwise product (`TauCeti.VectorD1p.toDistr_productBesovL`). -/
def productBesovL (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (hs : 1 + s₂ = s + (finrank ℝ E : ℝ) / 2) (h₂ : s₂ < (finrank ℝ E : ℝ) / 2) (h₀ : 0 < 1 + s₂)
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (B : V₁ →L[ℝ] F₂ →L[ℂ] F) :
    VectorD1p (volume : Measure E) V₁ q 2 →L[ℝ] HomogeneousBesovSpace F₂ φ s₂ 2 2 →L[ℝ]
      HomogeneousBesovSpace F φ s 2 r :=
  coordProductL φ hq hexp hs h₂ h₀ r
    fun x ↦ (HomogeneousBesovSpace.postcomp φ s₂ 2 2 (B x)).restrictScalars ℝ

/-- **The product in coordinates**, for any basis `b` of `V₁`: `B(u, v) = ∑ᵢ uᵢ • B(bᵢ, v)`, where
`uᵢ` is the `i`-th coordinate of `u` and the products are those of
`TauCeti.HomogeneousBesovSpace.smulL`. -/
theorem productBesovL_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V₁) (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (hs : 1 + s₂ = s + (finrank ℝ E : ℝ) / 2)
    (h₁ : 1 < (finrank ℝ E : ℝ) / 2) (h₂ : s₂ < (finrank ℝ E : ℝ) / 2) (h₀ : 0 < 1 + s₂)
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (B : V₁ →L[ℝ] F₂ →L[ℂ] F)
    (u : VectorD1p (volume : Measure E) V₁ q 2) (v : HomogeneousBesovSpace F₂ φ s₂ 2 2) :
    productBesovL φ hq hexp hs h₂ h₀ r B u v =
      ∑ i, HomogeneousBesovSpace.smulL hs h₁ h₂ h₀ r
        (toHomogeneousBesovSpace φ hq hexp
          (Complex.ofRealCLM.comp (b.coord i).toContinuousLinearMap) u)
        (HomogeneousBesovSpace.postcomp φ s₂ 2 2 (B (b i)) v) := by
  set S := (HomogeneousBesovSpace.smulL (F := F) (φ := φ) hs h₁ h₂ h₀ r).bilinearRestrictScalars ℝ ℝ
  -- Both sides are the contraction of the bilinear map `(ℓ, x) ↦ (ℓ ∘ u) • B(x, v)`.
  let A : (V₁ →L[ℝ] ℝ) →ₗ[ℝ] HomogeneousBesovSpace ℂ φ 1 2 2 :=
    { toFun ℓ := toHomogeneousBesovSpace φ hq hexp (Complex.ofRealCLM.comp ℓ) u
      map_add' ℓ ℓ' := by
        rw [ContinuousLinearMap.comp_add, toHomogeneousBesovSpace_add, add_apply]
      map_smul' c ℓ := by
        rw [ContinuousLinearMap.comp_smul, toHomogeneousBesovSpace_smul, smul_apply,
          RingHom.id_apply] }
  let D : V₁ →ₗ[ℝ] HomogeneousBesovSpace F φ s₂ 2 2 :=
    { toFun x := HomogeneousBesovSpace.postcomp φ s₂ 2 2 (B x) v
      map_add' x y := by rw [map_add, HomogeneousBesovSpace.postcomp_add, add_apply]
      map_smul' c x := by
        rw [map_smul, ← Complex.coe_smul, HomogeneousBesovSpace.postcomp_smul, smul_apply,
          Complex.coe_smul, RingHom.id_apply] }
  set e := Module.finBasis ℝ V₁
  have hcoord (k : Fin (finrank ℝ V₁)) : (e.coord k).toContinuousLinearMap =
      ∑ i, e.coord k (b i) • (b.coord i).toContinuousLinearMap := by
    ext x
    calc e.coord k x = e.coord k (∑ i, b.repr x i • b i) := by rw [b.sum_repr]
      _ = _ := by
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
          LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, mul_comm]
  have hb (i : ι) : ∑ k, e.coord k (b i) • e k = b i := by simp
  calc productBesovL φ hq hexp hs h₂ h₀ r B u v
      = ∑ k, S (A (e.coord k).toContinuousLinearMap) (D (e k)) :=
        coordProductL_apply φ hq hexp hs h₂ h₀ r _ u v
    _ = ∑ i, S (A (b.coord i).toContinuousLinearMap) (D (b i)) := by
        simp_rw [hcoord, map_sum, map_smul, sum_apply, smul_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_rhs => rw [← hb i]
        simp only [map_sum, map_smul]
    _ = _ := rfl

/-- **The product with a function is the pointwise product**: if the distribution of `v` is the
function `g ∈ L^{p₂}`, `p₂ < ∞`, and `1/m = 1/q + 1/p₂ ≤ 1`, then `productBesovL B u v` is the
function `x ↦ B (u x) (g x)` in `L^m`. -/
theorem toDistr_productBesovL (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (hs : 1 + s₂ = s + (finrank ℝ E : ℝ) / 2) (h₂ : s₂ < (finrank ℝ E : ℝ) / 2) (h₀ : 0 < 1 + s₂)
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (B : V₁ →L[ℝ] F₂ →L[ℂ] F) {p₂ m : ℝ≥0∞} [Fact (1 ≤ p₂)]
    [Fact (1 ≤ m)] [q.HolderTriple p₂ m] (hp₂ : p₂ ≠ ∞)
    (u : VectorD1p (volume : Measure E) V₁ q 2) {v : HomogeneousBesovSpace F₂ φ s₂ 2 2}
    {g : Lp F₂ p₂ (volume : Measure E)} (hv : v.toDistr = g) :
    (productBesovL φ hq hexp hs h₂ h₀ r B u v).toDistr =
      ((B.bilinearRestrictScalars ℝ ℝ).holder m (valueL volume V₁ q 2 u) g : 𝓢'(E, F)) := by
  refine toDistr_coordProductL φ hq hexp hs h₂ h₀ r (B.bilinearRestrictScalars ℝ ℝ) hp₂
    (fun x ↦ ?_) u
  rw [ContinuousLinearMap.coe_restrictScalars', HomogeneousBesovSpace.toDistr_postcomp, hv]
  ext ψ
  rw [PointwiseConvergenceCLM.postcomp_apply_apply, ← Lp.toTemperedDistribution_compLp_apply]
  -- `(B x).compLp g` for the scalars `ℂ` and for the scalars `ℝ` are the same class.
  rfl

/-- The operator norm bound for a bilinear map on `\dot H^1(E; V₁) × Y`, in terms of the weak
derivative of the first factor. -/
private theorem exists_norm_le_of_bilinear {Y Z : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (P : VectorD1p (volume : Measure E) V₁ q 2 →L[ℝ] Y →L[ℝ] Z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u y, ‖P u y‖ ≤ C * ‖weakFDerivL volume V₁ q 2 u‖ * ‖y‖ := by
  refine ⟨‖P‖ * (SNormLESNormFDerivOfEqConst V₁ (volume : Measure E) (2 : ℝ≥0∞).toReal + 1),
    by positivity, fun u y ↦ (P.le_opNorm₂ u y).trans ?_⟩
  have := norm_le_mul_norm_weakFDerivL hq hexp u
  rw [mul_assoc ‖P‖ _ ‖weakFDerivL volume V₁ q 2 u‖]
  gcongr

/-- **The product estimate** `‖B(u, v)‖ ≤ C ‖∇u‖₂ ‖v‖` from `\dot H^1 × \dot B^{s₂}_{2,2}` to
`\dot B^{s₂+1-n/2}_{2,r}`, with a constant that does not depend on `u` and `v`. -/
theorem exists_norm_productBesovL_le (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (hs : 1 + s₂ = s + (finrank ℝ E : ℝ) / 2) (h₂ : s₂ < (finrank ℝ E : ℝ) / 2) (h₀ : 0 < 1 + s₂)
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (B : V₁ →L[ℝ] F₂ →L[ℂ] F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : VectorD1p (volume : Measure E) V₁ q 2)
      (v : HomogeneousBesovSpace F₂ φ s₂ 2 2),
        ‖productBesovL φ hq hexp hs h₂ h₀ r B u v‖ ≤
          C * ‖weakFDerivL volume V₁ q 2 u‖ * ‖v‖ :=
  exists_norm_le_of_bilinear hq hexp _

/-- **The product estimate** `‖B(u, v)‖ ≤ C ‖∇u‖₂ ‖∇v‖₂` in `\dot B^{2-n/2}_{2,r}`, with a constant
that does not depend on `u` and `v`. -/
theorem exists_norm_productL_le (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (hs : (1 : ℝ) + 1 = s + (finrank ℝ E : ℝ) / 2) (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (B : V₁ →L[ℝ] V₂ →L[ℝ] F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : VectorD1p (volume : Measure E) V₁ q 2)
      (v : VectorD1p (volume : Measure E) V₂ q 2),
        ‖productL φ hq hexp hs r B u v‖ ≤
          C * ‖weakFDerivL volume V₁ q 2 u‖ * ‖weakFDerivL volume V₂ q 2 v‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_le_of_bilinear hq hexp (productL φ hq hexp hs r B)
  refine ⟨C * (SNormLESNormFDerivOfEqConst V₂ (volume : Measure E) (2 : ℝ≥0∞).toReal + 1),
    by positivity, fun u v ↦ (h u v).trans ?_⟩
  have hv := norm_le_mul_norm_weakFDerivL hq hexp v
  refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq ?_
  ring

end Product

/-! ### Dimension four -/

/-- In dimension four the Sobolev conjugate of `2` is `4`. -/
private theorem four_inv_add_natCast_inv_eq_two_inv {n : ℕ} (hn : n = 4) :
    (4 : ℝ≥0∞)⁻¹ + (n : ℝ≥0∞)⁻¹ = 2⁻¹ := by
  rw [hn, Nat.cast_ofNat, ENNReal.HolderTriple.inv_add_inv_eq_inv 4 4 2]

/-- **The estimate `‖B(u, v)‖_{ℓ¹L²} ≤ C ‖∇u‖₂ ‖∇v‖₂` in dimension four**, where
`ℓ¹L² = \dot B^0_{2,1}`: for `u, v ∈ \dot H^1 = {u ∈ L⁴ : ∇u ∈ L²}` with values in `V₁` and `V₂`,
the function `x ↦ B (u x) (v x)`, which is in `L²`, belongs to `\dot B^0_{2,1}(E; F)`. For the
bracket of a Lie algebra it bounds the quadratic term `[A, A]` of the curvature of a connection. -/
theorem exists_norm_productL_le_of_finrank_eq_four (hE : finrank ℝ E = 4)
    (B : V₁ →L[ℝ] V₂ →L[ℝ] F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : VectorD1p (volume : Measure E) V₁ 4 2)
      (v : VectorD1p (volume : Measure E) V₂ 4 2), ∃ w : HomogeneousBesovSpace F φ 0 2 1,
        w.toDistr = (B.holder 2 (valueL volume V₁ 4 2 u) (valueL volume V₂ 4 2 v) : 𝓢'(E, F)) ∧
          ‖w‖ ≤ C * ‖weakFDerivL volume V₁ 4 2 u‖ * ‖weakFDerivL volume V₂ 4 2 v‖ := by
  have hexp := four_inv_add_natCast_inv_eq_two_inv hE
  have hs : (1 : ℝ) + 1 = 0 + (finrank ℝ E : ℝ) / 2 := by rw [hE]; norm_num
  obtain ⟨C, hC, h⟩ := exists_norm_productL_le φ ENNReal.ofNat_ne_top hexp hs 1 B
  exact ⟨C, hC, fun u v ↦ ⟨_, toDistr_productL φ ENNReal.ofNat_ne_top hexp hs 1 B u v, h u v⟩⟩

end TauCeti.VectorD1p
