/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Support

/-!
# Tempered distributions with spectrum at the origin are the polynomials

On a finite-dimensional real inner product space `E`, a scalar tempered distribution `u` has its
Fourier transform supported in `{0}` if and only if `u` is a polynomial function. This is the
sense in which the homogeneous Littlewood–Paley decomposition `u = ∑_{j ∈ ℤ} Pⱼ u` holds modulo
polynomials, and in which the homogeneous Besov spaces `\dot B^s_{p,q}` are spaces of
distributions modulo polynomials: the homogeneous blocks `Pⱼ` see `u` only modulo distributions
whose Fourier transform vanishes on `E \ {0}`
(`TemperedDistribution.homogeneousLittlewoodPaleyBlock_eq_of_isVanishingOn_fourier_sub`), and the
reconstruction `TemperedDistribution.exists_tendsto_sum_homogeneousLittlewoodPaleyBlock_add`
recovers `u` modulo the same class.

The polynomial functions are the submodule `TemperedDistribution.polynomialFunctions E` of
`𝓢'(E, ℂ)` spanned by the products `x ↦ ⟪x, m₀⟫ ⋯ ⟪x, mₙ₋₁⟫` of linear forms; in the coordinates
of any basis `b` of `E` they are exactly the functions `x ↦ P(b.repr x)` for complex polynomials
`P` (`TemperedDistribution.mem_polynomialFunctions_iff_exists_mvPolynomial`). A function `g` of
temperate growth acts as the tempered distribution `smulLeftCLM ℂ g 1`, `f ↦ ∫ g f`, where `1` is
the constant function, the tempered distribution `volume.toTemperedDistribution`.

## The argument

The inverse Fourier transform of a derivative of the Dirac distribution at the origin is a
monomial:

`𝓕⁻ (∂_{m₀} ⋯ ∂_{mₙ₋₁} δ₀) = (-2πi)ⁿ ⟪x, m₀⟫ ⋯ ⟪x, mₙ₋₁⟫`

(`TemperedDistribution.fourierInv_iteratedLineDerivOp_delta_zero`), by induction on `n` from
`𝓕⁻ δ₀ = 1` and `𝓕⁻ (∂_m T) = -2πi ⟪x, m⟫ 𝓕⁻ T`. So `𝓕⁻` maps the span of the derivatives `∂^m δ₀`
onto the polynomial functions (`TemperedDistribution.polynomialFunctions_eq_map_fourierInv`). A
scalar tempered distribution is supported in `{0}` exactly when it lies in that span
(`Distribution.TemperedDistribution.dsupport_subset_singleton_iff_mem_span`), and `𝓕` is a linear
equivalence, which gives the characterization
(`TemperedDistribution.isVanishingOn_fourier_compl_zero_iff_mem_polynomialFunctions`).

## Main declarations

* `TemperedDistribution.polynomialFunctions`: the polynomial functions on `E` as a submodule of
  `𝓢'(E, ℂ)`, with `polynomialFunctions_eq_span`, the constants
  `toTemperedDistribution_volume_mem_polynomialFunctions`, the monomials
  `smulLeftCLM_prod_inner_mem_polynomialFunctions`, and the closure under multiplication by
  linear forms `smulLeftCLM_inner_mem_polynomialFunctions`.
* `TemperedDistribution.mem_polynomialFunctions_iff_exists_mvPolynomial`: the polynomial
  functions are the functions `x ↦ P(b.repr x)` for `P : MvPolynomial ι ℂ`, for any basis `b`.
* `TemperedDistribution.fourierInv_iteratedLineDerivOp_delta_zero`: the inverse Fourier
  transform of `∂^m δ₀`.
* `TemperedDistribution.isVanishingOn_fourier_compl_zero_iff_mem_polynomialFunctions` and
  `TemperedDistribution.dsupport_fourier_subset_singleton_zero_iff_mem_polynomialFunctions`: a
  scalar tempered distribution has spectrum in `{0}` if and only if it is a polynomial function.
* `Function.HasTemperateGrowth.mvPolynomial_eval`: a polynomial expression in functions of
  temperate growth has temperate growth.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249,
  Springer, 2014, Section 2.4 (distributions supported at a point, and tempered distributions
  whose Fourier transform is supported at the origin).
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Chapter 2
  (homogeneous Besov spaces as spaces of distributions modulo polynomials).
-/

public section

open MeasureTheory Set Submodule
open FourierTransform Distribution Real
open scoped SchwartzMap LineDeriv RealInnerProductSpace

/-- **Polynomials in functions of temperate growth have temperate growth.** If each `f i` has
temperate growth, so does `x ↦ P(f₁ x, …, fₙ x)` for every polynomial `P` with coefficients in the
target algebra. -/
theorem Function.HasTemperateGrowth.mvPolynomial_eval {E ι R : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedCommRing R] [NormedAlgebra ℝ R] {f : ι → E → R}
    (hf : ∀ i, (f i).HasTemperateGrowth) (P : MvPolynomial ι R) :
    (fun x ↦ MvPolynomial.eval (fun i ↦ f i x) P).HasTemperateGrowth := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact Function.HasTemperateGrowth.const a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.fun_mul (hf i)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TemperedDistribution

variable (E) in
/-- The **polynomial functions** on `E` as tempered distributions: the complex span of the
products `x ↦ ⟪x, m₀⟫ ⋯ ⟪x, mₙ₋₁⟫` of linear forms, each acting on Schwartz functions by
integration, `f ↦ ∫ ⟪x, m₀⟫ ⋯ ⟪x, mₙ₋₁⟫ f(x) dx`. The empty product is the constant function
`1`, the tempered distribution `volume.toTemperedDistribution`. In the coordinates of a basis
these are the functions `x ↦ P(x₁, …, xₙ)` for complex polynomials `P`
(`TemperedDistribution.mem_polynomialFunctions_iff_exists_mvPolynomial`). -/
noncomputable def polynomialFunctions : Submodule ℂ 𝓢'(E, ℂ) :=
  span ℂ (⋃ n : ℕ, range fun m : Fin n → E ↦
    smulLeftCLM ℂ (fun x : E ↦ ∏ i, (⟪x, m i⟫ : ℂ)) (volume : Measure E).toTemperedDistribution)

/-- The polynomial functions are the span of the products of linear forms. -/
theorem polynomialFunctions_eq_span : polynomialFunctions E =
    span ℂ (⋃ n : ℕ, range fun m : Fin n → E ↦
      smulLeftCLM ℂ (fun x : E ↦ ∏ i, (⟪x, m i⟫ : ℂ))
        (volume : Measure E).toTemperedDistribution) :=
  (rfl)

/-- A product `x ↦ ⟪x, m₀⟫ ⋯ ⟪x, mₙ₋₁⟫` of linear forms is a polynomial function. -/
@[simp]
theorem smulLeftCLM_prod_inner_mem_polynomialFunctions {n : ℕ} (m : Fin n → E) :
    smulLeftCLM ℂ (fun x : E ↦ ∏ i, (⟪x, m i⟫ : ℂ)) (volume : Measure E).toTemperedDistribution ∈
      polynomialFunctions E :=
  subset_span (mem_iUnion.2 ⟨n, m, rfl⟩)

/-- The constant function `1` is a polynomial function. -/
@[simp]
theorem toTemperedDistribution_volume_mem_polynomialFunctions :
    (volume : Measure E).toTemperedDistribution ∈ polynomialFunctions E := by
  simpa using smulLeftCLM_prod_inner_mem_polynomialFunctions (E := E) Fin.elim0

/-- The product of a polynomial function with a linear form `x ↦ ⟪x, w⟫` is a polynomial
function. -/
theorem smulLeftCLM_inner_mem_polynomialFunctions {u : 𝓢'(E, ℂ)}
    (hu : u ∈ polynomialFunctions E) (w : E) :
    smulLeftCLM ℂ (fun x : E ↦ (⟪x, w⟫ : ℂ)) u ∈ polynomialFunctions E := by
  refine (span_le (p := (polynomialFunctions E).comap _).2 ?_) hu
  rintro _ ⟨_, ⟨n, rfl⟩, m, rfl⟩
  have hprod : (fun x : E ↦ ∏ i, (⟪x, m i⟫ : ℂ)).HasTemperateGrowth :=
    Function.HasTemperateGrowth.prod _ fun i _ ↦ by fun_prop
  rw [SetLike.mem_coe, mem_comap, ContinuousLinearMap.coe_coe,
    smulLeftCLM_smulLeftCLM_apply hprod (by fun_prop)]
  convert smulLeftCLM_prod_inner_mem_polynomialFunctions (Fin.cons w m) using 3
  funext x
  simp [Fin.prod_univ_succ, mul_comm]

/-- **The inverse Fourier transform of a derivative of `δ₀` is a monomial.** For directions
`m₀, …, mₙ₋₁`, `𝓕⁻ (∂_{m₀} ⋯ ∂_{mₙ₋₁} δ₀)` is the function `x ↦ (-2πi)ⁿ ⟪x, m₀⟫ ⋯ ⟪x, mₙ₋₁⟫`. -/
theorem fourierInv_iteratedLineDerivOp_delta_zero {n : ℕ} (m : Fin n → E) :
    𝓕⁻ (∂^{m} (delta (0 : E))) = (-(2 * π * Complex.I)) ^ n •
      smulLeftCLM ℂ (fun x : E ↦ ∏ i, (⟪x, m i⟫ : ℂ))
        (volume : Measure E).toTemperedDistribution := by
  induction n with
  | zero => simp [fourierInv_delta_zero]
  | succ n ih =>
    have hprod : (fun x : E ↦ ∏ i, (⟪x, Fin.tail m i⟫ : ℂ)).HasTemperateGrowth :=
      Function.HasTemperateGrowth.prod _ fun i _ ↦ by fun_prop
    rw [LineDeriv.iteratedLineDerivOp_succ_left, fourierInv_lineDerivOp_eq, ih, map_smul,
      smulLeftCLM_smulLeftCLM_apply hprod (by fun_prop), smul_smul, pow_succ']
    congr 3
    funext x
    simp [Fin.prod_univ_succ, Fin.tail, mul_comm]

/-- **The polynomial functions are the inverse Fourier transforms of the distributions supported
at the origin**: the image under `𝓕⁻` of the span of the derivatives `∂^m δ₀`. -/
theorem polynomialFunctions_eq_map_fourierInv :
    polynomialFunctions E =
      (span ℂ (⋃ n : ℕ, range fun m : Fin n → E ↦ ∂^{m} (delta (0 : E)))).map
        ((fourierEquiv ℂ 𝓢'(E, ℂ)).symm : 𝓢'(E, ℂ) →ₗ[ℂ] 𝓢'(E, ℂ)) := by
  have hc (n : ℕ) : (-(2 * π * Complex.I)) ^ n ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.2 (mul_ne_zero (by simp [pi_ne_zero]) Complex.I_ne_zero))
  rw [map_span]
  refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
  · rintro _ ⟨_, ⟨n, rfl⟩, m, rfl⟩
    have h := fourierInv_iteratedLineDerivOp_delta_zero m
    rw [← inv_smul_eq_iff₀ (hc n)] at h
    simp only [← h]
    exact smul_mem _ _ (subset_span ⟨_, ⟨_, ⟨n, rfl⟩, m, rfl⟩, rfl⟩)
  · rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, m, rfl⟩, rfl⟩
    rw [LinearEquiv.coe_toLinearMap, fourierEquiv_symm_apply,
      fourierInv_iteratedLineDerivOp_delta_zero]
    exact smul_mem _ _ (smulLeftCLM_prod_inner_mem_polynomialFunctions m)

/-- **Tempered distributions with spectrum at the origin are the polynomials.** The Fourier
transform of a scalar tempered distribution `u` vanishes on `E \ {0}` if and only if `u` is a
polynomial function. -/
theorem isVanishingOn_fourier_compl_zero_iff_mem_polynomialFunctions {u : 𝓢'(E, ℂ)} :
    IsVanishingOn (𝓕 u : 𝓢'(E, ℂ)) {0}ᶜ ↔ u ∈ polynomialFunctions E := by
  rw [polynomialFunctions_eq_map_fourierInv, mem_map_equiv, LinearEquiv.symm_symm,
    fourierEquiv_apply, ← Distribution.TemperedDistribution.dsupport_subset_singleton_iff_mem_span,
    Distribution.TemperedDistribution.isVanishingOn_iff_disjoint_dsupport _ isOpen_compl_singleton,
    disjoint_compl_left_iff_subset]

/-- **Tempered distributions with spectrum at the origin are the polynomials**, stated with the
support: the Fourier transform of a scalar tempered distribution `u` is supported in `{0}` if and
only if `u` is a polynomial function. -/
theorem dsupport_fourier_subset_singleton_zero_iff_mem_polynomialFunctions {u : 𝓢'(E, ℂ)} :
    dsupport (𝓕 u : 𝓢'(E, ℂ)) ⊆ {0} ↔ u ∈ polynomialFunctions E := by
  rw [← isVanishingOn_fourier_compl_zero_iff_mem_polynomialFunctions,
    Distribution.TemperedDistribution.isVanishingOn_iff_disjoint_dsupport _ isOpen_compl_singleton,
    disjoint_compl_left_iff_subset]

section Coordinates

variable {ι : Type*} (b : Module.Basis ι ℝ E)

omit [MeasurableSpace E] [BorelSpace E] in
/-- A polynomial in the coordinates of `b` has temperate growth. -/
private theorem hasTemperateGrowth_eval_repr (P : MvPolynomial ι ℂ) :
    (fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) P).HasTemperateGrowth :=
  have : Finite ι := Module.Finite.finite_basis b
  Function.HasTemperateGrowth.mvPolynomial_eval
    (fun i ↦ (RCLike.ofRealCLM (K := ℂ)).hasTemperateGrowth.comp
      (Function.HasTemperateGrowth.id.basis_repr b i)) P

/-- Polynomials in the coordinates of `b` act additively as tempered distributions. -/
private theorem smulLeftCLM_eval_repr_add (P Q : MvPolynomial ι ℂ) :
    smulLeftCLM ℂ (fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) (P + Q))
        (volume : Measure E).toTemperedDistribution =
      smulLeftCLM ℂ (fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) P)
          (volume : Measure E).toTemperedDistribution +
        smulLeftCLM ℂ (fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) Q)
          (volume : Measure E).toTemperedDistribution := by
  have h : (fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) (P + Q)) =
      (fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) P) +
        fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) Q := by
    ext x
    simp
  rw [h, smulLeftCLM_add (hasTemperateGrowth_eval_repr b P) (hasTemperateGrowth_eval_repr b Q),
    add_apply]

/-- A polynomial in the coordinates of `b` is a polynomial function. -/
private theorem smulLeftCLM_eval_repr_mem_polynomialFunctions (P : MvPolynomial ι ℂ) :
    smulLeftCLM ℂ (fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) P)
      (volume : Measure E).toTemperedDistribution ∈ polynomialFunctions E := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, smulLeftCLM_const]
    exact smul_mem _ _ toTemperedDistribution_volume_mem_polynomialFunctions
  | add p q hp hq =>
    rw [smulLeftCLM_eval_repr_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    -- The coordinate `xᵢ` is the linear form `⟪·, w⟫` of the Riesz representative `w` of
    -- `b.coord i`.
    have : Finite ι := Module.Finite.finite_basis b
    set w := (InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap (b.coord i))
    have h : (fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) (p * MvPolynomial.X i)) =
        (fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) p) * fun x ↦ (⟪x, w⟫ : ℂ) := by
      ext x
      simp only [Pi.mul_apply, map_mul, MvPolynomial.eval_X, w]
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
      simp
    rw [h, ← smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_eval_repr b p) (by fun_prop)]
    exact smulLeftCLM_inner_mem_polynomialFunctions hp w

/-- **Polynomial functions in coordinates.** For a basis `b` of `E`, the polynomial functions are
the functions `x ↦ P(b.repr x)` for complex polynomials `P` in the coordinates of `b`. -/
theorem mem_polynomialFunctions_iff_exists_mvPolynomial {u : 𝓢'(E, ℂ)} :
    u ∈ polynomialFunctions E ↔ ∃ P : MvPolynomial ι ℂ,
      u = smulLeftCLM ℂ (fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) P)
        (volume : Measure E).toTemperedDistribution := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · have : Finite ι := Module.Finite.finite_basis b
    have : Fintype ι := Fintype.ofFinite ι
    induction hu using Submodule.span_induction with
    | mem v hv =>
      -- Expanding `x` in the basis `b`, `⟪x, m⟫ = ∑ₖ ⟪b k, m⟫ xₖ` is linear in the coordinates.
      obtain ⟨n, m, rfl⟩ := mem_iUnion.1 hv
      refine ⟨∏ j, ∑ k, MvPolynomial.C (⟪b k, m j⟫ : ℂ) * MvPolynomial.X k, ?_⟩
      dsimp only
      congr 2
      funext x
      simp only [map_prod, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have h : ⟪x, m j⟫ = ∑ k, ⟪b k, m j⟫ * b.repr x k := by
        conv_lhs => rw [← b.sum_repr x]
        simp_rw [sum_inner, real_inner_smul_left, mul_comm]
      exact_mod_cast h
    | zero => exact ⟨0, by simp only [map_zero, smulLeftCLM_const]; exact (zero_smul ℂ _).symm⟩
    | add v v' _ _ hv hv' =>
      obtain ⟨P, rfl⟩ := hv
      obtain ⟨Q, rfl⟩ := hv'
      exact ⟨P + Q, (smulLeftCLM_eval_repr_add b P Q).symm⟩
    | smul c v _ hv =>
      obtain ⟨P, rfl⟩ := hv
      refine ⟨c • P, ?_⟩
      have h : (fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) (c • P)) =
          c • fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) P := by
        ext x
        simp
      rw [h, smulLeftCLM_smul (hasTemperateGrowth_eval_repr b P), smul_apply]
  · rintro ⟨P, rfl⟩
    exact smulLeftCLM_eval_repr_mem_polynomialFunctions b P

end Coordinates

end TemperedDistribution
