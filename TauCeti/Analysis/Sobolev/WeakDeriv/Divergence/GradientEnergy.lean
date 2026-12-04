/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import TauCeti.Analysis.InnerProductSpace.Trace.Composition
import TauCeti.Analysis.Sobolev.GraphStep.ScalarProjection
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Symmetry
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.HilbertSchmidt

/-!
# The gradient energy of a vector field: divergence and vorticity

Let `u : E → E` be a vector field in `H¹`, that is, `u ∈ L²(E; E)` with a weak derivative
`U = ∇u ∈ L²`, on a finite-dimensional real inner product space `E` carrying an additive Haar
measure `μ`. All integrals below are over the whole space against `μ`. Let `v` be a second such
field, with weak derivative `V = ∇v`. In an orthonormal basis,
`tr (U ∘ V) = ∑ᵢⱼ ∂ⱼuᵢ ∂ᵢvⱼ` and `tr U tr V = ∑ᵢⱼ ∂ᵢuᵢ ∂ⱼvⱼ`. Integrating by parts twice
exchanges the two derivatives in each term, so the two integrals agree:

`∫ tr (∇u ∘ ∇v) dμ = ∫ (div u) (div v) dμ`.

This bilinear identity also holds for `u ∈ W^{1,p}` and `v ∈ W^{1,q}` with Hölder conjugate
exponents, including `{p, q} = {1, ∞}`. For `v = u` it reads
`∫ tr ((∇u)²) dμ = ∫ (div u)² dμ`. Since `‖A - A†‖_HS² = 2 ‖A‖_HS² - 2 tr (A²)` for every
endomorphism `A` of a finite-dimensional real inner product space, the gradient energy is half the
squared `L²` norm of the vorticity tensor `∇u - (∇u)†` plus the squared `L²` norm of the
divergence:

`‖∇u‖²_{L²(μ)} = ½ ‖∇u - (∇u)†‖²_{L²(μ)} + ‖div u‖²_{L²(μ)}`,

with pointwise Hilbert–Schmidt norms on the matrix fields. For a solenoidal field the last term
vanishes, so the gradient energy of a divergence-free `H¹` field is half the squared `L²` norm of
its vorticity tensor. Both terms are needed in general: a gradient field `u = ∇φ` has symmetric
derivative, so its gradient energy is all divergence.

## Main statements

* `TauCeti.HasWeakFDerivOn.integral_trace_comp_eq_integral_trace_mul_trace`:
  `∫ tr (∇u ∘ ∇v) dμ = ∫ (tr ∇u) (tr ∇v) dμ`.
* `TauCeti.HasWeakFDerivOn.integral_sq_hilbertSchmidtNorm_eq_sub_adjoint_div_two_add_trace_sq`:
  `∫ ‖∇u‖_HS² dμ = ½ ∫ ‖∇u - (∇u)†‖_HS² dμ + ∫ (tr ∇u)² dμ`.
* `TauCeti.HasWeakFDerivOn.integral_sq_hilbertSchmidtNorm_eq_integral_trace_sq_of_ae_adjoint_eq`:
  for a field with self-adjoint derivative, such as a gradient, `∫ ‖∇u‖_HS² dμ = ∫ (tr ∇u)² dμ`.
* `TauCeti.IsSolenoidalOn.integral_sq_hilbertSchmidtNorm_eq_sub_adjoint_div_two`: for a solenoidal
  field, `∫ ‖∇u‖_HS² dμ = ½ ∫ ‖∇u - (∇u)†‖_HS² dμ`.
* `TauCeti.IsSolenoidalOn.lpNorm_two_le_mul_lpNorm_sub_adjoint`: for a solenoidal field, the `L²`
  norm of `∇u` is at most `√(d / 2)` times that of `∇u - (∇u)†`, in operator norm and dimension
  `d`.
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {u v : E → E} {U V : E → E →L[ℝ] E}

/-- **Weak first derivatives of Sobolev fields pair symmetrically.** For `u ∈ Lᵖ(E; E)` and
`v ∈ L^q(E; E)` with weak derivatives `U ∈ Lᵖ` and `V ∈ L^q` on the whole space, Hölder conjugate
exponents, and vectors `a`, `b`, `∫ ∂_b u_a ∂_a v_b dμ = ∫ ∂_a u_a ∂_b v_b dμ`, where
`u_a = ⟪a, u⟫` and `v_b = ⟪b, v⟫`. -/
private theorem integral_inner_mul_inner_comm {p q : ENNReal} [p.HolderConjugate q]
    (hu : HasWeakFDerivOn μ ⊤ u U) (hup : MemLp u p μ) (hUp : MemLp U p μ)
    (hv : HasWeakFDerivOn μ ⊤ v V) (hvq : MemLp v q μ) (hVq : MemLp V q μ) (a b : E) :
    ∫ x, ⟪a, U x b⟫_ℝ * ⟪b, V x a⟫_ℝ ∂μ = ∫ x, ⟪a, U x a⟫_ℝ * ⟪b, V x b⟫_ℝ ∂μ := by
  -- Test functions are dense in `W^{1,q}` only for `q < ∞`. Conjugate exponents are not both
  -- infinite, so for `q = ∞` the two fields are exchanged.
  wlog hq : q ≠ ⊤ generalizing p q u v U V a b
  · have hp : p ≠ ⊤ := (ENNReal.HolderConjugate.ne_top_iff_ne_one p q).2 <| by
      rw [not_not.1 hq]
      exact ENNReal.top_ne_one
    simpa only [mul_comm] using this hv hvq hVq hu hup hUp b a hp
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  obtain ⟨f, -, hf⟩ := W1p.exists_value_inner_gradient_ae_eq_clm_of_hasWeakFDerivOn
    (Omega := ⊤) (by simpa using hup) (by simpa using hUp) hu (innerSL ℝ a)
  obtain ⟨g, -, hg⟩ := W1p.exists_value_inner_gradient_ae_eq_clm_of_hasWeakFDerivOn
    (Omega := ⊤) (by simpa using hvq) (by simpa using hVq) hv (innerSL ℝ b)
  have h := W1p.setIntegral_inner_gradient_mul_inner_gradient_comm f
    (W1p.mem_w1p0Submodule_top hq g) b a
  simp only [Opens.coe_top, Measure.restrict_univ, innerSL_apply_apply] at h hf hg
  calc ∫ x, ⟪a, U x b⟫_ℝ * ⟪b, V x a⟫_ℝ ∂μ
      = ∫ x, ⟪W1p.gradient f x, b⟫_ℝ * ⟪W1p.gradient g x, a⟫_ℝ ∂μ :=
        integral_congr_ae <| by filter_upwards [hf, hg] with x h₁ h₂; rw [h₁, h₂]
    _ = ∫ x, ⟪W1p.gradient f x, a⟫_ℝ * ⟪W1p.gradient g x, b⟫_ℝ ∂μ := h
    _ = ∫ x, ⟪a, U x a⟫_ℝ * ⟪b, V x b⟫_ℝ ∂μ :=
        integral_congr_ae <| by filter_upwards [hf, hg] with x h₁ h₂; rw [h₁, h₂]

/-- **The trace of a product of weak gradients integrates to the product of the divergences.** Let
`p` and `q` be Hölder conjugate, let `u ∈ Lᵖ(E; E)` and `v ∈ L^q(E; E)` have weak
derivatives `U ∈ Lᵖ` and `V ∈ L^q` on the whole space, and let `μ` be an additive Haar measure.
Then `∫ tr (U ∘ V) dμ = ∫ tr U tr V dμ`. In an orthonormal basis this is
`∑ᵢ ∑ⱼ ∫ ∂ⱼuᵢ ∂ᵢvⱼ dμ = ∫ (div u) (div v) dμ`. -/
theorem HasWeakFDerivOn.integral_trace_comp_eq_integral_trace_mul_trace {p q : ENNReal}
    [p.HolderConjugate q] (hu : HasWeakFDerivOn μ ⊤ u U) (hup : MemLp u p μ)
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
    integral_inner_mul_inner_comm hu hup hUp hv hvq hVq (b i) (b j)

/-- **The gradient energy splits into vorticity and divergence.** The gradient energy is half the
squared `L²` norm of the vorticity tensor `U - U†` plus the squared `L²` norm of the divergence. For
`u ∈ L²(E; E)` with a weak derivative `U ∈ L²` on the whole space and an additive Haar measure `μ`,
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
    hu.integral_trace_comp_eq_integral_trace_mul_trace hu₂ hU₂ hu hu₂ hU₂]
  simp only [← sq]
  ring

/-- **The gradient energy of a curl-free field is the energy of its divergence.** For
`u ∈ L²(E; E)` with a weak derivative `U ∈ L²` on the whole space that is self-adjoint almost
everywhere, and an additive Haar measure `μ`, `∫ ‖U‖_HS² dμ = ∫ (tr U)² dμ`. This is the case of a
gradient field `u = ∇φ`, whose derivative is the Hessian of `φ`. -/
theorem HasWeakFDerivOn.integral_sq_hilbertSchmidtNorm_eq_integral_trace_sq_of_ae_adjoint_eq
    (hu : HasWeakFDerivOn μ ⊤ u U) (hu₂ : MemLp u 2 μ) (hU₂ : MemLp U 2 μ)
    (hsymm : ∀ᵐ x ∂μ, adjoint (U x) = U x) :
    ∫ x, (U x).hilbertSchmidtNorm ^ 2 ∂μ = ∫ x, LinearMap.trace ℝ E (U x).toLinearMap ^ 2 ∂μ := by
  have h0 : ∫ x, (U x - adjoint (U x)).hilbertSchmidtNorm ^ 2 ∂μ = 0 :=
    integral_eq_zero_of_ae <| by filter_upwards [hsymm] with x hx; simp [hx]
  rw [hu.integral_sq_hilbertSchmidtNorm_eq_sub_adjoint_div_two_add_trace_sq hu₂ hU₂, h0, zero_div,
    zero_add]

/-- **The gradient energy of a solenoidal field is half the squared `L²` norm of its vorticity
tensor `U - U†`.** For a solenoidal `u ∈ L²(E; E)` with a weak derivative `U ∈ L²` on the whole
space and an additive Haar measure `μ`, `∫ ‖U‖_HS² dμ = ½ ∫ ‖U - U†‖_HS² dμ`, that is,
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

/-- **The vorticity tensor controls the gradient of a solenoidal field in `L²`.** For a solenoidal
`u ∈ L²(E; E)` with a weak derivative `U ∈ L²` on the whole space of dimension `d`, and an additive
Haar measure `μ`, `‖U‖_{L²(μ)} ≤ √(d / 2) ‖U - U†‖_{L²(μ)}`, with pointwise operator norms. -/
theorem IsSolenoidalOn.lpNorm_two_le_mul_lpNorm_sub_adjoint (hdiv : IsSolenoidalOn μ ⊤ u)
    (hU : HasWeakFDerivOn μ ⊤ u U) (hu₂ : MemLp u 2 μ) (hU₂ : MemLp U 2 μ) :
    lpNorm U 2 μ ≤ √(Module.finrank ℝ E / 2) * lpNorm (fun x ↦ U x - adjoint (U x)) 2 μ := by
  have hΩ : MemLp (fun x ↦ U x - adjoint (U x)) 2 μ :=
    hU₂.sub (adjoint.lipschitzWith.comp_memLp (map_zero _) hU₂)
  have hopHS (A : E →L[ℝ] E) : ‖A‖ ≤ A.hilbertSchmidtNorm :=
    A.norm_le_hilbertSchmidtNorm (stdOrthonormalBasis ℝ E).toHilbertBasis
      (A.hilbertSchmidtEnergy_ne_top _)
  have hHSop (A : E →L[ℝ] E) : A.hilbertSchmidtNorm ^ 2 ≤ Module.finrank ℝ E * ‖A‖ ^ 2 := by
    have h := A.hilbertSchmidtNorm_comp_le_left_of_finiteDimensional (ContinuousLinearMap.id ℝ E)
    rw [A.comp_id, hilbertSchmidtNorm_id] at h
    refine (pow_le_pow_left₀ A.hilbertSchmidtNorm_nonneg h 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Lp.norm_eq_lpNorm_of_ae_eq hU₂.coeFn_toLp,
    ← Lp.norm_eq_lpNorm_of_ae_eq hΩ.coeFn_toLp, hU₂.norm_toLp_sq, hΩ.norm_toLp_sq]
  calc ∫ x, ‖U x‖ ^ 2 ∂μ ≤ ∫ x, (U x).hilbertSchmidtNorm ^ 2 ∂μ :=
        integral_mono hU₂.norm.integrable_sq hU₂.hilbertSchmidtNorm.integrable_sq fun x ↦
          pow_le_pow_left₀ (norm_nonneg _) (hopHS _) 2
    _ = (∫ x, (U x - adjoint (U x)).hilbertSchmidtNorm ^ 2 ∂μ) / 2 :=
        hdiv.integral_sq_hilbertSchmidtNorm_eq_sub_adjoint_div_two hU hu₂ hU₂
    _ ≤ (∫ x, Module.finrank ℝ E * ‖U x - adjoint (U x)‖ ^ 2 ∂μ) / 2 := by
        gcongr ?_ / 2
        exact integral_mono hΩ.hilbertSchmidtNorm.integrable_sq
          (hΩ.norm.integrable_sq.const_mul _) fun x ↦ hHSop _
    _ = Module.finrank ℝ E / 2 * ∫ x, ‖U x - adjoint (U x)‖ ^ 2 ∂μ := by
        rw [integral_const_mul]
        ring

end TauCeti
