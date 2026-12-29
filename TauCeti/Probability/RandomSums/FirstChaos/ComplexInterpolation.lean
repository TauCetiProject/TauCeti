/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Bochner.Basic
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Density
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
public import TauCeti.Data.ENNReal.InterpolatedExponent
public import TauCeti.Probability.RandomSums.Duality
public import TauCeti.Probability.RandomSums.FirstChaos.Truncation
import TauCeti.Probability.RandomSums.FirstChaos.Product.Truncation
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Range
import TauCeti.Topology.Algebra.Module.Equiv.Submodule

/-!
# Complex interpolation of closed spans of coefficient sums

Let `(X₀, X₁)` be a compatible couple of complex Banach spaces, let `0 < θ < 1`, and let
`1 / p = (1 - θ) / p₀ + θ / p₁` with `1 ≤ p₀, p₁ ≤ ∞` and `p < ∞`. For a family `a` of scalar
coordinates on a measure space, consider the closed span of the coefficient sums `∑ i, a i ⊗ x i` in
`L^{p₀}(μ; X₀)`, in `L^{p₁}(μ; X₁)` and in `Lᵖ(μ; [X₀, X₁]_θ)`. The first two form the couple
`TauCeti.CompatibleCouple.firstChaosCouple`, and this file compares its complex interpolation space
with the third span.

The interpolated inclusion of the closed spans into the Bochner spaces, followed by the
identification `[L^{p₀}(X₀), L^{p₁}(X₁)]_θ = Lᵖ([X₀, X₁]_θ)`, is an injective contraction
`TauCeti.CompatibleCouple.firstChaosComplexMethodToLp` that keeps the underlying function. It is
defined for two arbitrary families of coordinates, provided that the span in `L^{p₁}(μ; X₁)` lies in
the upper endpoint of the Bochner couple; see `TauCeti.firstChaos_le_bochnerUpperEndpoint`. When the
two families agree almost everywhere, this holds for every measure, because `p₀` and `p₁` are not
both infinite (`TauCeti.firstChaos_le_bochnerUpperEndpoint_of_ae_eq`). Now suppose that one family
of tests is biorthogonal to `a` at both exponents `p₀` and `p₁`.

* If arbitrarily large finite truncations are uniformly bounded on both closed spans, then this
  contraction takes values in the closed span in `Lᵖ(μ; [X₀, X₁]_θ)`
  (`TauCeti.CompatibleCouple.firstChaosComplexMethodToLp_mem_firstChaos`). If the members of `a` are
  products of independent integrable centered random variables, this holds for every couple of
  Banach spaces, without further geometric assumptions
  (`TauCeti.CompatibleCouple.firstChaosComplexMethodToLp_mem_firstChaos_of_ae_eq_finsetProd`).
  Products of independent random signs over distinct finite sets satisfy the assumptions, since they
  are their own tests at every exponent (`ProbabilityTheory.iIndepFun.biorthogonalAt_finsetProd`).
  A separate statement covers products of one coordinate from each of finitely many families of
  uniform phases
  (`TauCeti.CompatibleCouple.firstChaosComplexMethodToLp_mem_firstChaos_of_isUnitLaw`).
* If arbitrarily large finite truncations are bounded by `K₀` and `K₁` on the whole Bochner spaces
  `L^{p₀}(μ; X₀)` and `L^{p₁}(μ; X₁)`, then the contraction is an isomorphism onto the closed span,
  and its inverse has norm at most `K₀ ^ (1 - θ) * K₁ ^ θ`
  (`TauCeti.CompatibleCouple.firstChaosComplexMethodEquiv`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.4.15–7.4.17 and 7.5.16–7.5.17, pp. 118–121 and 141–142.
-/

public section

noncomputable section

open MeasureTheory ContinuousLinearMap Filter Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {Ω ι₀ ι₁ ι X₀ X₁ V : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T2Space V]
  (C : CompatibleCouple ℂ X₀ X₁ V) {μ : Measure Ω} {p₀ p₁ p : ℝ≥0∞}
  [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)] {θ : ℝ}

section Inclusion

variable (a₀ : ι₀ → Lp ℂ p₀ μ) (a₁ : ι₁ → Lp ℂ p₁ μ)
  (hS : firstChaos a₁ X₁ ≤ bochnerUpperEndpoint ℂ X₁ p₁ μ) (hθ : θ ∈ Ioo (0 : ℝ) 1)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)

/-- The canonical map from the complex interpolation space of the couple of closed spans of
coefficient sums into `Lᵖ(μ; [X₀, X₁]_θ)`: the interpolated inclusion of the spans into the Bochner
spaces, followed by `bochnerComplexMethodEquiv`. The span in `L^{p₁}(μ; X₁)` must lie in the upper
endpoint of the Bochner couple. This always holds for `p₁ < ∞` or a σ-finite measure
(`firstChaos_le_bochnerUpperEndpoint`). The map does not increase norms
(`norm_firstChaosComplexMethodToLp_le`), is injective (`firstChaosComplexMethodToLp_injective`) and
keeps the underlying function (`ofLp_toSum_compLp_firstChaosComplexMethodToLp`). -/
def firstChaosComplexMethodToLp :
    (C.firstChaosCouple a₀ a₁).ComplexMethodSpace θ →L[ℂ] Lp (C.ComplexMethodSpace θ) p μ :=
  (C.bochnerComplexMethodEquiv (μ := μ) hθ hp
      hp_top).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ComplexMethodSpace.map θ (firstChaos a₀ X₀).subtypeL (Submodule.inclusionL hS)
      (C.fstToSum_subtypeL_eq_sndToSum_inclusionL a₀ hS))

variable {a₀ a₁}

/-- The canonical map does not increase norms. -/
theorem norm_firstChaosComplexMethodToLp_le
    (u : (C.firstChaosCouple a₀ a₁).ComplexMethodSpace θ) :
    ‖C.firstChaosComplexMethodToLp a₀ a₁ hS hθ hp hp_top u‖ ≤ ‖u‖ := by
  rw [firstChaosComplexMethodToLp, comp_apply]
  refine ((C.bochnerComplexMethodEquiv hθ hp hp_top).norm_map _).trans_le ?_
  exact ComplexMethodSpace.norm_map_le_of_norm_le _ _ _ (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) u

/-- The canonical map keeps the underlying function: the image of `u`, with values taken in
`X₀ + X₁`, is the element of `L¹ + L^∞` that `u` represents. -/
@[simp]
theorem ofLp_toSum_compLp_firstChaosComplexMethodToLp
    (u : (C.firstChaosCouple a₀ a₁).ComplexMethodSpace θ) :
    L1AddLinfty.ofLp (ComplexMethodSpace.toSum.compLp
        (C.firstChaosComplexMethodToLp a₀ a₁ hS hθ hp hp_top u)) =
      (C.firstChaosCouple a₀ a₁).sumSpaceEmbed (ComplexMethodSpace.toSum u) := by
  rw [firstChaosComplexMethodToLp, comp_apply]
  refine (C.ofLp_toSum_compLp_bochnerComplexMethodEquiv hθ hp hp_top _).trans ?_
  exact ComplexMethodSpace.sumSpaceEmbed_toSum_map _ _ _ LinearMap.id (fun _ ↦ by simp)
    (fun _ ↦ by simp) u

/-- The canonical map is injective. -/
theorem firstChaosComplexMethodToLp_injective :
    Function.Injective (C.firstChaosComplexMethodToLp a₀ a₁ hS hθ hp hp_top) := fun u v huv ↦ by
  refine ComplexMethodSpace.toSum_injective
    ((C.firstChaosCouple a₀ a₁).sumSpaceEmbed_injective ?_)
  rw [← C.ofLp_toSum_compLp_firstChaosComplexMethodToLp hS hθ hp hp_top, huv,
    C.ofLp_toSum_compLp_firstChaosComplexMethodToLp hS hθ hp hp_top]

end Inclusion

section Matching

variable {a₀ : ι → Lp ℂ p₀ μ} {a₁ : ι → Lp ℂ p₁ μ} {a : ι → Lp ℂ p μ}
  (hS : firstChaos a₁ X₁ ≤ bochnerUpperEndpoint ℂ X₁ p₁ μ) (hθ : θ ∈ Ioo (0 : ℝ) 1)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)

/-- When the three coordinates agree almost everywhere at `i`, the canonical map sends `a i ⊗ w`,
for `w ∈ X₀ ∩ X₁`, to `a i ⊗ w` with `w` regarded as an element of `[X₀, X₁]_θ`. -/
theorem firstChaosComplexMethodToLp_ofInter_chaosTermInter (i : ι)
    (h₀₁ : a₀ i =ᵐ[μ] a₁ i) (ha : a i =ᵐ[μ] a₀ i) (w : C.inter) :
    C.firstChaosComplexMethodToLp a₀ a₁ hS hθ hp hp_top
        (ComplexMethodSpace.ofInter θ (C.chaosTermInter i h₀₁ w)) =
      (toSpanSingleton ℂ (ComplexMethodSpace.ofInter θ w)).compLp (a i) := by
  have hθ' := Ioo_subset_Icc_self hθ
  refine ComplexMethodSpace.toSum.compLp_injective ComplexMethodSpace.toSum_injective
    (L1AddLinfty.ofLp_injective (𝕜 := ℂ) ?_)
  -- In `X₀ + X₁`, both sides are the tensor of the coordinate with the image of `w`.
  simp only [ofLp_toSum_compLp_firstChaosComplexMethodToLp, ComplexMethodSpace.toSum_ofInter hθ',
    sumSpaceEmbed_fstToSum, firstChaosCouple_embed₀_apply, interFst_apply, coe_chaosTermInter_fst,
    coe_chaosTerm, compLp_compLp, comp_toSpanSingleton]
  rw [L1AddLinfty.ofLp_eq_ofLp_iff]
  filter_upwards [ha, coeFn_compLp (toSpanSingleton ℂ (C.fstToSum w.val.1)) (a₀ i),
    coeFn_compLp (toSpanSingleton ℂ (C.fstToSum w.val.1)) (a i)] with ω h h₁ h₂
  rw [h₁, h₂, h]

end Matching

section Truncation

variable {α β : ι → Ω → ℂ} (h₀ : BiorthogonalAt α β p₀ μ) (h₁ : BiorthogonalAt α β p₁ μ)
  {a : ι → Lp ℂ p μ} (ha : ∀ i, a i =ᵐ[μ] h₀.coord i) (hθ : θ ∈ Ioo (0 : ℝ) 1)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)

include ha in
/-- **Interpolating closed spans of coefficient sums.** Suppose arbitrarily large truncations are
bounded by `M₀` on the closed span in `L^{p₀}(μ; X₀)` and by `M₁` on the closed span in
`L^{p₁}(μ; X₁)`. Then the canonical map takes its values in the closed span of the coefficient sums
`∑ i, a i ⊗ x i` with `x i ∈ [X₀, X₁]_θ`. -/
theorem firstChaosComplexMethodToLp_mem_firstChaos {M₀ M₁ : ℝ}
    (hM : ∃ᶠ t in atTop,
      (∀ f : firstChaos h₀.coord X₀, ‖h₀.truncation X₀ t (f : Lp X₀ p₀ μ)‖ ≤ M₀ * ‖f‖) ∧
      ∀ g : firstChaos h₁.coord X₁, ‖h₁.truncation X₁ t (g : Lp X₁ p₁ μ)‖ ≤ M₁ * ‖g‖)
    (u : (C.firstChaosCouple h₀.coord h₁.coord).ComplexMethodSpace θ) :
    C.firstChaosComplexMethodToLp h₀.coord h₁.coord
        (firstChaos_le_bochnerUpperEndpoint_of_ae_eq (h₀.coord_ae_eq_coord h₁)
          (mt (eq_top_iff_of_inv_eq hθ hp).2 hp_top)) hθ hp hp_top u ∈
      firstChaos a (C.ComplexMethodSpace θ) :=
  C.mem_firstChaos_of_apply_chaosTermInter h₀ h₁ (ComplexMethodSpace.denseRange_ofInter θ) hM
    (fun i ↦ C.firstChaosComplexMethodToLp_ofInter_chaosTermInter _ hθ hp hp_top i
      (h₀.coord_ae_eq_coord h₁ i) (ha i)) u

variable {K₀ K₁ : ℝ}
  (hK : ∃ᶠ t in atTop, ‖h₀.truncation X₀ t‖ ≤ K₀ ∧ ‖h₁.truncation X₁ t‖ ≤ K₁)

include hK in
/-- **The inverse estimate.** If arbitrarily large truncations are bounded by `K₀` on
`L^{p₀}(μ; X₀)` and by `K₁` on `L^{p₁}(μ; X₁)`, then the canonical map `T` satisfies
`‖u‖ ≤ K₀ ^ (1 - θ) * K₁ ^ θ * ‖T u‖`. -/
theorem norm_le_rpow_mul_rpow_mul_norm_firstChaosComplexMethodToLp
    (u : (C.firstChaosCouple h₀.coord h₁.coord).ComplexMethodSpace θ) :
    ‖u‖ ≤ K₀ ^ (1 - θ) * K₁ ^ θ *
      ‖C.firstChaosComplexMethodToLp h₀.coord h₁.coord
        (firstChaos_le_bochnerUpperEndpoint_of_ae_eq (h₀.coord_ae_eq_coord h₁)
          (mt (eq_top_iff_of_inv_eq hθ hp).2 hp_top)) hθ hp hp_top u‖ := by
  set T := C.firstChaosComplexMethodToLp h₀.coord h₁.coord
    (firstChaos_le_bochnerUpperEndpoint_of_ae_eq (h₀.coord_ae_eq_coord h₁)
      (mt (eq_top_iff_of_inv_eq hθ hp).2 hp_top)) hθ hp hp_top
  have hS := firstChaos_le_bochnerUpperEndpoint_of_ae_eq (X := X₁) (h₀.coord_ae_eq_coord h₁)
    (mt (eq_top_iff_of_inv_eq hθ hp).2 hp_top)
  have hcl : IsClosed {u | ‖u‖ ≤ K₀ ^ (1 - θ) * K₁ ^ θ * ‖T u‖} :=
    isClosed_le continuous_norm (continuous_const.mul T.continuous.norm)
  refine hcl.closure_subset_iff.2 ?_ ((ComplexMethodSpace.denseRange_ofInter θ).dense_image
    (ComplexMethodSpace.ofInter θ).continuous
    (C.dense_setOf_exists_bochnerCouple_projection h₀ h₁ hK) u)
  rintro _ ⟨x, ⟨P₀, P₁, hP, hP₀, hP₁, hx⟩, rfl⟩
  let y := (C.firstChaosCouple h₀.coord h₁.coord).interMap _ _
    (C.fstToSum_subtypeL_eq_sndToSum_inclusionL h₀.coord hS) x
  have hxy : ComplexMethodSpace.map θ P₀ P₁ hP (ComplexMethodSpace.ofInter θ y) =
      ComplexMethodSpace.ofInter θ x :=
    ComplexMethodSpace.map_ofInter _ _ hP (by simpa [y] using hx.symm)
  have hTx : ‖T (ComplexMethodSpace.ofInter θ x)‖ = ‖ComplexMethodSpace.ofInter θ y‖ := by
    rw [← ComplexMethodSpace.map_ofInter _ _
      (C.fstToSum_subtypeL_eq_sndToSum_inclusionL h₀.coord hS) (x := x) (y := y)
      (by simp [y])]
    exact (C.bochnerComplexMethodEquiv hθ hp hp_top).norm_map _
  rw [Set.mem_ofPred_eq, hTx, ← hxy]
  exact ComplexMethodSpace.norm_map_le _ _ hP hP₀ hP₁ _

include ha hK in
/-- If arbitrarily large truncations are bounded by `K₀` on `L^{p₀}(μ; X₀)` and by `K₁` on
`L^{p₁}(μ; X₁)`, then the canonical map is onto the closed span of the coefficient sums
`∑ i, a i ⊗ x i` with `x i ∈ [X₀, X₁]_θ`. -/
theorem range_firstChaosComplexMethodToLp :
    (C.firstChaosComplexMethodToLp h₀.coord h₁.coord
        (firstChaos_le_bochnerUpperEndpoint_of_ae_eq (h₀.coord_ae_eq_coord h₁)
          (mt (eq_top_iff_of_inv_eq hθ hp).2 hp_top)) hθ hp hp_top).range =
      firstChaos a (C.ComplexMethodSpace θ) :=
  C.range_eq_firstChaos_of_apply_chaosTermInter h₀ h₁ (ComplexMethodSpace.denseRange_ofInter θ)
    (hK.mono fun _ ht ↦ ⟨fun f ↦ le_of_opNorm_le _ ht.1 (f : Lp X₀ p₀ μ),
      fun g ↦ le_of_opNorm_le _ ht.2 (g : Lp X₁ p₁ μ)⟩)
    (fun i ↦ C.firstChaosComplexMethodToLp_ofInter_chaosTermInter _ hθ hp hp_top i
      (h₀.coord_ae_eq_coord h₁ i) (ha i)) (ComplexMethodSpace.denseRange_ofInter θ)
    (C.norm_le_rpow_mul_rpow_mul_norm_firstChaosComplexMethodToLp h₀ h₁ hθ hp hp_top hK)

/-- **Complex interpolation commutes with forming closed spans of coefficient sums**, if arbitrarily
large truncations are bounded by `K₀` and `K₁` on the Bochner spaces `L^{p₀}(μ; X₀)` and
`L^{p₁}(μ; X₁)`. The isomorphism is the canonical map `firstChaosComplexMethodToLp`. It has norm at
most one (`norm_firstChaosComplexMethodEquiv_le`), and its inverse has norm at most
`K₀ ^ (1 - θ) * K₁ ^ θ` (`norm_firstChaosComplexMethodEquiv_symm_le`). -/
def firstChaosComplexMethodEquiv :
    (C.firstChaosCouple h₀.coord h₁.coord).ComplexMethodSpace θ ≃L[ℂ]
      firstChaos a (C.ComplexMethodSpace θ) :=
  have hR := C.range_firstChaosComplexMethodToLp h₀ h₁ ha hθ hp hp_top hK
  (equivRange (C.firstChaosComplexMethodToLp_injective _ hθ hp hp_top)
    (isClosed_range_of_range_eq hR)).trans (.ofEq _ _ hR)

@[simp]
theorem coe_firstChaosComplexMethodEquiv
    (u : (C.firstChaosCouple h₀.coord h₁.coord).ComplexMethodSpace θ) :
    (C.firstChaosComplexMethodEquiv h₀ h₁ ha hθ hp hp_top hK u : Lp (C.ComplexMethodSpace θ) p μ) =
      C.firstChaosComplexMethodToLp h₀.coord h₁.coord
        (firstChaos_le_bochnerUpperEndpoint_of_ae_eq (h₀.coord_ae_eq_coord h₁)
          (mt (eq_top_iff_of_inv_eq hθ hp).2 hp_top)) hθ hp hp_top u := by
  simp only [firstChaosComplexMethodEquiv, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.coe_ofEq_apply, coe_equivRange, coe_codRestrict_apply]

/-- Applying the canonical map to the inverse equivalence recovers the underlying `Lᵖ` class. -/
@[simp]
theorem firstChaosComplexMethodToLp_firstChaosComplexMethodEquiv_symm
    (f : firstChaos a (C.ComplexMethodSpace θ)) :
    C.firstChaosComplexMethodToLp h₀.coord h₁.coord
        (firstChaos_le_bochnerUpperEndpoint_of_ae_eq (h₀.coord_ae_eq_coord h₁)
          (mt (eq_top_iff_of_inv_eq hθ hp).2 hp_top)) hθ hp hp_top
        ((C.firstChaosComplexMethodEquiv h₀ h₁ ha hθ hp hp_top hK).symm f) =
      (f : Lp (C.ComplexMethodSpace θ) p μ) := by
  rw [← C.coe_firstChaosComplexMethodEquiv h₀ h₁ ha hθ hp hp_top hK,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The equivalence does not increase norms. -/
theorem norm_firstChaosComplexMethodEquiv_le
    (u : (C.firstChaosCouple h₀.coord h₁.coord).ComplexMethodSpace θ) :
    ‖C.firstChaosComplexMethodEquiv h₀ h₁ ha hθ hp hp_top hK u‖ ≤ ‖u‖ := by
  rw [← Submodule.norm_coe, coe_firstChaosComplexMethodEquiv]
  exact C.norm_firstChaosComplexMethodToLp_le _ hθ hp hp_top u

/-- The inverse of the equivalence has norm at most `K₀ ^ (1 - θ) * K₁ ^ θ`. -/
theorem norm_firstChaosComplexMethodEquiv_symm_le (f : firstChaos a (C.ComplexMethodSpace θ)) :
    ‖(C.firstChaosComplexMethodEquiv h₀ h₁ ha hθ hp hp_top hK).symm f‖ ≤
      K₀ ^ (1 - θ) * K₁ ^ θ * ‖f‖ := by
  refine (C.norm_le_rpow_mul_rpow_mul_norm_firstChaosComplexMethodToLp h₀ h₁ hθ hp hp_top hK
    _).trans_eq ?_
  rw [firstChaosComplexMethodToLp_firstChaosComplexMethodEquiv_symm, Submodule.norm_coe]

end Truncation

section Product

variable {κ : Type*} {z : κ → Ω → ℂ} {A : ι → Finset κ} {α β : ι → Ω → ℂ}

/-- Let the coordinates `α i` have common biorthogonal tests `β i` at both exponents, and let them
be products of independent integrable centered random variables over finite sets `A i` of indices.
Then the canonical map takes its values in the closed span of the coefficient sums `∑ i, a i ⊗ x i`
with `x i ∈ [X₀, X₁]_θ`. The endpoints `X₀` and `X₁` are arbitrary Banach spaces; no geometric
assumption on them is needed. -/
theorem firstChaosComplexMethodToLp_mem_firstChaos_of_ae_eq_finsetProd
    (h₀ : BiorthogonalAt α β p₀ μ) (h₁ : BiorthogonalAt α β p₁ μ)
    (hi : ProbabilityTheory.iIndepFun z μ) (hz : ∀ i, ∀ q ∈ A i, Integrable (z q) μ)
    (h0 : ∀ i, ∀ q ∈ A i, ∫ ω, z q ω ∂μ = 0) (hα : ∀ i, α i =ᵐ[μ] fun ω ↦ ∏ q ∈ A i, z q ω)
    {a : ι → Lp ℂ p μ} (ha : ∀ i, a i =ᵐ[μ] h₀.coord i) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (u : (C.firstChaosCouple h₀.coord h₁.coord).ComplexMethodSpace θ) :
    C.firstChaosComplexMethodToLp h₀.coord h₁.coord
        (firstChaos_le_bochnerUpperEndpoint_of_ae_eq (h₀.coord_ae_eq_coord h₁)
          (mt (eq_top_iff_of_inv_eq hθ hp).2 hp_top)) hθ hp hp_top u ∈
      firstChaos a (C.ComplexMethodSpace θ) :=
  C.firstChaosComplexMethodToLp_mem_firstChaos (M₀ := 1) (M₁ := 1) h₀ h₁ ha hθ hp hp_top
    (by simpa only [one_mul] using
      h₀.frequently_norm_truncation_le_of_ae_eq_finsetProd h₁ hi hz h0 hα) u

/-- **Interpolating random sums over products of unit coordinates.** Let `z (j, i)` be independent
with a common unit law, for `j` in a finite type. Then the canonical map takes the complex
interpolation space of the closed spans of the sums `∑ i, (∏ j, z (j, i j)) ⊗ x i` in
`L^{p₀}(μ; X₀)` and `L^{p₁}(μ; X₁)` into the closed span of the same sums in
`Lᵖ(μ; [X₀, X₁]_θ)`. -/
theorem firstChaosComplexMethodToLp_mem_firstChaos_of_isUnitLaw [Fintype κ] {z : κ × ι → Ω → ℂ}
    {ν : Measure ℂ} (hν : ν.IsUnitLaw) (hi : ProbabilityTheory.iIndepFun z μ)
    (hz : ∀ q, ProbabilityTheory.HasLaw (z q) ν μ) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (u : (C.firstChaosCouple (hν.biorthogonalAt_prod_apply hi hz p₀).coord
      (hν.biorthogonalAt_prod_apply hi hz p₁).coord).ComplexMethodSpace θ) :
    C.firstChaosComplexMethodToLp _ _
        (firstChaos_le_bochnerUpperEndpoint_of_ae_eq
          ((hν.biorthogonalAt_prod_apply hi hz p₀).coord_ae_eq_coord
            (hν.biorthogonalAt_prod_apply hi hz p₁))
          (mt (eq_top_iff_of_inv_eq hθ hp).2 hp_top)) hθ hp hp_top u ∈
      firstChaos (hν.biorthogonalAt_prod_apply hi hz p).coord (C.ComplexMethodSpace θ) :=
  C.firstChaosComplexMethodToLp_mem_firstChaos (M₀ := 1) (M₁ := 1) _ _
    (fun i ↦ (hν.biorthogonalAt_prod_apply hi hz p).coord_ae_eq_coord _ i) hθ hp hp_top
    (by simpa only [one_mul] using hν.frequently_norm_truncation_le hi hz) u

end Product

end TauCeti.CompatibleCouple
