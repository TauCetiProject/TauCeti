/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import TauCeti.Analysis.InnerProductSpace.Trace.Composition
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Symmetry
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.HilbertSchmidt

/-!
# The gradient energy of a vector field: divergence and antisymmetric part

Let `u : E → E` be a vector field in `H¹`, that is, `u ∈ L²(E; E)` with a weak derivative
`U = ∇u ∈ L²`, on a finite-dimensional real inner product space `E` carrying an additive Haar
measure `μ`. All integrals below are over the whole space against `μ`. Let `v` be a second such
field, with weak derivative `V = ∇v`. In an orthonormal basis,
`tr (U ∘ V) = ∑ᵢⱼ ∂ⱼuᵢ ∂ᵢvⱼ` and `tr U tr V = ∑ᵢⱼ ∂ᵢuᵢ ∂ⱼvⱼ`. Integrating by parts twice
exchanges the two derivatives in each term, so the two integrals agree:

`∫ tr (∇u ∘ ∇v) dμ = ∫ (div u) (div v) dμ`.

This bilinear identity also holds for `u ∈ W^{1,p}` and `v ∈ W^{1,q}` with Hölder conjugate
exponents and `q < ∞`. For `v = u` it reads `∫ tr ((∇u)²) dμ = ∫ (div u)² dμ`. Since
`‖A - A†‖_HS² = 2 ‖A‖_HS² - 2 tr (A²)` for every endomorphism `A` of a finite-dimensional real
inner product space, the gradient energy splits into the energy of the antisymmetric part
`∇u - (∇u)†` (the vorticity) and of the divergence:

`‖∇u‖²_{L²(μ)} = ½ ‖∇u - (∇u)†‖²_{L²(μ)} + ‖div u‖²_{L²(μ)}`,

with pointwise Hilbert–Schmidt norms on the matrix fields. For a solenoidal field the last term
vanishes, so the gradient energy of a divergence-free `H¹` field is controlled by its vorticity
alone. Both terms are needed in general: a gradient field `u = ∇φ` has symmetric derivative, so its
gradient energy is all divergence.

## Main statements

* `TauCeti.HasWeakFDerivOn.integral_trace_comp_eq_integral_trace_mul_trace`:
  `∫ tr (∇u ∘ ∇v) dμ = ∫ (tr ∇u) (tr ∇v) dμ`.
* `TauCeti.HasWeakFDerivOn.integral_sq_hilbertSchmidtNorm_eq_sub_adjoint_div_two_add_trace_sq`:
  `∫ ‖∇u‖_HS² dμ = ½ ∫ ‖∇u - (∇u)†‖_HS² dμ + ∫ (tr ∇u)² dμ`.
* `TauCeti.IsSolenoidalOn.integral_sq_hilbertSchmidtNorm_eq_sub_adjoint_div_two`: for a solenoidal
  field, `∫ ‖∇u‖_HS² dμ = ½ ∫ ‖∇u - (∇u)†‖_HS² dμ`.
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {u v : E → E} {U V : E → E →L[ℝ] E}

/-- **Components of a Sobolev field are Sobolev functions.** If `u ∈ Lᵖ(E; E)` has a weak
derivative `U ∈ Lᵖ` on the whole space, the component `⟪a, u⟫` is represented by a `W^{1,p}`
function whose weak gradient pairs with `w` to `⟪a, U w⟫`. -/
private theorem exists_w1p_inner_gradient_ae_eq {p : ENNReal} [Fact (1 ≤ p)]
    (hu : HasWeakFDerivOn μ ⊤ u U) (hup : MemLp u p μ) (hUp : MemLp U p μ) (a : E) :
    ∃ f : W1p μ ⊤ p, ∀ w, (fun x ↦ ⟪W1p.gradient f x, w⟫_ℝ) =ᵐ[μ] fun x ↦ ⟪a, U x w⟫_ℝ := by
  have hc : MemLp (fun x ↦ innerSL ℝ a (u x)) p μ := (innerSL ℝ a).comp_memLp' hup
  have hD : MemLp (fun x ↦ (innerSL ℝ a).comp (U x)) p μ := by
    have h := (compL ℝ E E ℝ (innerSL ℝ a)).comp_memLp' hUp
    simp only [Function.comp_def, compL_apply] at h
    exact h
  obtain ⟨f, -, hf⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn (mu := μ)
    (Omega := ⊤) (by simpa only [Opens.coe_top, Measure.restrict_univ] using hc)
    (by simpa only [Opens.coe_top, Measure.restrict_univ] using hD)
    (hu.clm_comp (innerSL ℝ a))
  refine ⟨f, fun w ↦ ?_⟩
  simp only [Opens.coe_top, Measure.restrict_univ] at hf
  filter_upwards [hf] with x hx
  rw [hx, InnerProductSpace.toDual_symm_apply, comp_apply, innerSL_apply_apply]

/-- **Weak first derivatives of Sobolev fields pair symmetrically.** For `u ∈ Lᵖ(E; E)` and
`v ∈ L^q(E; E)` with weak derivatives `U ∈ Lᵖ` and `V ∈ L^q` on the whole space, Hölder conjugate
exponents, `q < ∞`, and vectors `a`, `b`, `∫ ∂_b u_a ∂_a v_b dμ = ∫ ∂_a u_a ∂_b v_b dμ`, where
`u_a = ⟪a, u⟫` and `v_b = ⟪b, v⟫`. -/
private theorem integral_inner_mul_inner_comm {p q : ENNReal} [p.HolderConjugate q] (hq : q ≠ ⊤)
    (hu : HasWeakFDerivOn μ ⊤ u U) (hup : MemLp u p μ) (hUp : MemLp U p μ)
    (hv : HasWeakFDerivOn μ ⊤ v V) (hvq : MemLp v q μ) (hVq : MemLp V q μ) (a b : E) :
    ∫ x, ⟪a, U x b⟫_ℝ * ⟪b, V x a⟫_ℝ ∂μ = ∫ x, ⟪a, U x a⟫_ℝ * ⟪b, V x b⟫_ℝ ∂μ := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  obtain ⟨f, hf⟩ := exists_w1p_inner_gradient_ae_eq hu hup hUp a
  obtain ⟨g, hg⟩ := exists_w1p_inner_gradient_ae_eq hv hvq hVq b
  have h := W1p.setIntegral_inner_gradient_mul_inner_gradient_comm f
    (W1p.mem_w1p0Submodule_top hq g) b a
  simp only [Opens.coe_top, Measure.restrict_univ] at h
  calc ∫ x, ⟪a, U x b⟫_ℝ * ⟪b, V x a⟫_ℝ ∂μ
      = ∫ x, ⟪W1p.gradient f x, b⟫_ℝ * ⟪W1p.gradient g x, a⟫_ℝ ∂μ :=
        integral_congr_ae <| by filter_upwards [hf b, hg a] with x h₁ h₂; rw [h₁, h₂]
    _ = ∫ x, ⟪W1p.gradient f x, a⟫_ℝ * ⟪W1p.gradient g x, b⟫_ℝ ∂μ := h
    _ = ∫ x, ⟪a, U x a⟫_ℝ * ⟪b, V x b⟫_ℝ ∂μ :=
        integral_congr_ae <| by filter_upwards [hf a, hg b] with x h₁ h₂; rw [h₁, h₂]

/-- **The trace of a product of weak gradients integrates to the product of the divergences.** Let
`p` and `q` be Hölder conjugate with `q < ∞`, let `u ∈ Lᵖ(E; E)` and `v ∈ L^q(E; E)` have weak
derivatives `U ∈ Lᵖ` and `V ∈ L^q` on the whole space, and let `μ` be an additive Haar measure.
Then `∫ tr (U ∘ V) dμ = ∫ tr U tr V dμ`. In an orthonormal basis this is
`∑ᵢ ∑ⱼ ∫ ∂ⱼuᵢ ∂ᵢvⱼ dμ = ∫ (div u) (div v) dμ`. -/
theorem HasWeakFDerivOn.integral_trace_comp_eq_integral_trace_mul_trace {p q : ENNReal}
    [p.HolderConjugate q] (hq : q ≠ ⊤) (hu : HasWeakFDerivOn μ ⊤ u U) (hup : MemLp u p μ)
    (hUp : MemLp U p μ) (hv : HasWeakFDerivOn μ ⊤ v V) (hvq : MemLp v q μ)
    (hVq : MemLp V q μ) :
    ∫ x, LinearMap.trace ℝ E (U x ∘L V x).toLinearMap ∂μ =
      ∫ x, LinearMap.trace ℝ E (U x).toLinearMap * LinearMap.trace ℝ E (V x).toLinearMap ∂μ := by
  set b := stdOrthonormalBasis ℝ E
  have hcomp (A B : E →L[ℝ] E) : LinearMap.trace ℝ E (A ∘L B).toLinearMap =
      ∑ i, ∑ j, ⟪b i, A (b j)⟫_ℝ * ⟪b j, B (b i)⟫_ℝ := by
    rw [toLinearMap_comp, LinearMap.trace_comp_eq_sum_sum_inner_mul_inner _ _ b b]
    simp only [coe_coe, mul_comm]
  have hmul (A B : E →L[ℝ] E) :
      LinearMap.trace ℝ E A.toLinearMap * LinearMap.trace ℝ E B.toLinearMap =
        ∑ i, ∑ j, ⟪b i, A (b i)⟫_ℝ * ⟪b j, B (b j)⟫_ℝ := by
    simp only [LinearMap.trace_eq_sum_inner _ b, Finset.sum_mul_sum, coe_coe]
  have hint (i j k l) := hUp.integrable_inner_apply_mul_inner_apply hVq (b i) (b j) (b k) (b l)
  simp only [hcomp, hmul]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint _ _ _ _,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint _ _ _ _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint _ _ _ _, integral_finsetSum _ fun j _ ↦ hint _ _ _ _]
  exact Finset.sum_congr rfl fun j _ ↦
    integral_inner_mul_inner_comm hq hu hup hUp hv hvq hVq (b i) (b j)

/-- **The gradient energy splits into vorticity and divergence.** For `u ∈ L²(E; E)` with a weak
derivative `U ∈ L²` on the whole space and an additive Haar measure `μ`,
`∫ ‖U‖_HS² dμ = ½ ∫ ‖U - U†‖_HS² dμ + ∫ (tr U)² dμ`, that is,
`‖∇u‖²_{L²(μ)} = ½ ‖∇u - (∇u)†‖²_{L²(μ)} + ‖div u‖²_{L²(μ)}` with pointwise Hilbert–Schmidt
norms. -/
theorem HasWeakFDerivOn.integral_sq_hilbertSchmidtNorm_eq_sub_adjoint_div_two_add_trace_sq
    (hu : HasWeakFDerivOn μ ⊤ u U)
    (hu₂ : MemLp u 2 μ) (hU₂ : MemLp U 2 μ) :
    ∫ x, (U x).hilbertSchmidtNorm ^ 2 ∂μ =
      (∫ x, (U x - adjoint (U x)).hilbertSchmidtNorm ^ 2 ∂μ) / 2 +
        ∫ x, LinearMap.trace ℝ E (U x).toLinearMap ^ 2 ∂μ := by
  -- `x ↦ tr (U x ∘ U x)` is the trace of a product of two `L²` fields, hence integrable.
  have hint : Integrable (fun x ↦ LinearMap.trace ℝ E (U x ∘L U x).toLinearMap) μ := by
    have h := (traceCLM ℝ E).comp_memLp' (hU₂.clm_comp 1 hU₂)
    simp only [Function.comp_def, traceCLM_apply] at h
    exact memLp_one_iff_integrable.1 h
  simp only [sq_hilbertSchmidtNorm_sub_adjoint, RCLike.re_to_real]
  rw [integral_sub (hU₂.hilbertSchmidtNorm.integrable_sq.const_mul 2) (hint.const_mul 2),
    integral_const_mul, integral_const_mul,
    hu.integral_trace_comp_eq_integral_trace_mul_trace ENNReal.ofNat_ne_top hu₂ hU₂ hu hu₂ hU₂]
  simp only [← sq]
  ring

/-- **The gradient energy of a solenoidal field is the energy of its vorticity.** For a
solenoidal `u ∈ L²(E; E)` with a weak derivative `U ∈ L²` on the whole space and an additive Haar
measure `μ`, `∫ ‖U‖_HS² dμ = ½ ∫ ‖U - U†‖_HS² dμ`, that is,
`‖∇u‖²_{L²(μ)} = ½ ‖∇u - (∇u)†‖²_{L²(μ)}` with pointwise Hilbert–Schmidt norms. -/
theorem IsSolenoidalOn.integral_sq_hilbertSchmidtNorm_eq_sub_adjoint_div_two
    (hdiv : IsSolenoidalOn μ ⊤ u) (hu : HasWeakFDerivOn μ ⊤ u U) (hu₂ : MemLp u 2 μ)
    (hU₂ : MemLp U 2 μ) :
    ∫ x, (U x).hilbertSchmidtNorm ^ 2 ∂μ =
      (∫ x, (U x - adjoint (U x)).hilbertSchmidtNorm ^ 2 ∂μ) / 2 := by
  have htr : (fun x ↦ LinearMap.trace ℝ E (U x).toLinearMap) =ᵐ[μ] 0 := by
    simpa using hu.hasWeakDivergenceOn.ae_eq (isSolenoidalOn_iff_hasWeakDivergenceOn.1 hdiv)
  have h0 : ∫ x, LinearMap.trace ℝ E (U x).toLinearMap ^ 2 ∂μ = 0 :=
    integral_eq_zero_of_ae <| by filter_upwards [htr] with x hx; simp [hx]
  rw [hu.integral_sq_hilbertSchmidtNorm_eq_sub_adjoint_div_two_add_trace_sq hu₂ hU₂, h0, add_zero]

end TauCeti
