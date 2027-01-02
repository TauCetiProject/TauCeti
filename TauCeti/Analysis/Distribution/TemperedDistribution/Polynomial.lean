/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.MulLeft
import TauCeti.Analysis.Distribution.TemperedDistribution.Support
import TauCeti.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

/-!
# Tempered distributions with spectrum at the origin are the polynomials

On a finite-dimensional real inner product space `E`, a tempered distribution `u` with values in
a normed space `F` has its Fourier transform supported in `{0}` if and only if `u` is a polynomial
function with coefficients in `F`. This is the sense in which the homogeneous Littlewood–Paley
decomposition `u = ∑_{j ∈ ℤ} Pⱼ u` holds modulo polynomials, and in which the homogeneous Besov
spaces `\dot B^s_{p,q}` are spaces of distributions modulo polynomials: the homogeneous blocks
`Pⱼ` see `u` only modulo distributions whose Fourier transform vanishes on `E \ {0}`
(`TemperedDistribution.homogeneousLittlewoodPaleyBlock_eq_of_isVanishingOn_fourier_sub`), and the
reconstruction `TauCeti.IsHomogeneousDyadicPartition.exists_hasSum_fourierMultiplierCLM_add`
recovers `u` modulo the same class. Both hold for distributions with values in any normed space
`F`, and so does the characterization here.

The polynomial functions are the submodule `TemperedDistribution.polynomialFunctions E F` of
`𝓢'(E, F)` spanned by the functions `x ↦ ⟪x, m₀⟫ ⋯ ⟪x, mₙ₋₁⟫ c` with `c ∈ F`. A scalar function
`g` of temperate growth acts as the tempered distribution `smulLeftCLM ℂ g 1`, `f ↦ ∫ g f`, where
`1` is the constant function, the tempered distribution `volume.toTemperedDistribution`; the
function `g c` acts as `f ↦ (∫ g f) c`, the post-composition of `smulLeftCLM ℂ g 1` with
`z ↦ z • c`. Only scalar integrals occur, so `F` need not be complete. For `F = ℂ` the polynomial
functions are spanned by the products of linear forms
(`TemperedDistribution.polynomialFunctions_complex_eq_span`); in the coordinates of any basis `b`
of `E` they are exactly the functions `x ↦ P(b.repr x)` for complex polynomials `P`
(`TemperedDistribution.mem_polynomialFunctions_iff_exists_mvPolynomial`).

## The argument

The inverse Fourier transform of a derivative of the Dirac distribution at the origin is a
monomial:

`𝓕⁻ (∂_{m₀} ⋯ ∂_{mₙ₋₁} δ₀) = (-2πi)ⁿ ⟪x, m₀⟫ ⋯ ⟪x, mₙ₋₁⟫`

(`TemperedDistribution.fourierInv_iteratedLineDerivOp_delta_zero`), by induction on `n` from
`𝓕⁻ δ₀ = 1` and `𝓕⁻ (∂_m T) = -2πi ⟪x, m⟫ 𝓕⁻ T`, and with coefficients `c ∈ F` the same holds
after post-composition with `z ↦ z • c`
(`TemperedDistribution.fourierInv_postcomp_toSpanSingleton_iteratedLineDerivOp_delta_zero`). So
`𝓕⁻` maps the span of the distributions `f ↦ (∂^m δ₀) f • c` onto the polynomial functions
(`TemperedDistribution.polynomialFunctions_eq_map_fourierInv`). A tempered distribution with
values in `F` is supported in `{0}` exactly when it lies in that span
(`Distribution.TemperedDistribution.dsupport_subset_singleton_iff_mem_span`), and `𝓕` is a linear
equivalence, which gives the characterization
(`TemperedDistribution.isVanishingOn_fourier_compl_zero_iff_mem_polynomialFunctions`).

## Main declarations

* `TemperedDistribution.polynomialFunctions`: the polynomial functions on `E` with values in `F`
  as a submodule of `𝓢'(E, F)`, with `polynomialFunctions_eq_span`, the monomials
  `postcomp_toSpanSingleton_smulLeftCLM_prod_inner_mem_polynomialFunctions`, the constants
  `postcomp_toSpanSingleton_toTemperedDistribution_volume_mem_polynomialFunctions`, and the
  closure under multiplication by linear forms `smulLeftCLM_inner_mem_polynomialFunctions`.
* `TemperedDistribution.polynomialFunctions_complex_eq_span`: the scalar polynomial functions are
  spanned by the products of linear forms, with the scalar monomials
  `smulLeftCLM_prod_inner_mem_polynomialFunctions` and the constant
  `toTemperedDistribution_volume_mem_polynomialFunctions`.
* `TemperedDistribution.mem_polynomialFunctions_iff_exists_mvPolynomial`: the scalar polynomial
  functions are the functions `x ↦ P(b.repr x)` for `P : MvPolynomial ι ℂ`, for any basis `b`.
* `TemperedDistribution.fourierInv_iteratedLineDerivOp_delta_zero` and
  `TemperedDistribution.fourierInv_postcomp_toSpanSingleton_iteratedLineDerivOp_delta_zero`: the
  inverse Fourier transform of `∂^m δ₀`, and of `f ↦ (∂^m δ₀) f • c`.
* `TemperedDistribution.isVanishingOn_fourier_compl_zero_iff_mem_polynomialFunctions` and
  `TemperedDistribution.dsupport_fourier_subset_singleton_zero_iff_mem_polynomialFunctions`: a
  tempered distribution with values in `F` has spectrum in `{0}` if and only if it is a
  polynomial function with coefficients in `F`.
* `TemperedDistribution.isClosed_polynomialFunctions`: the polynomial functions are closed in
  `𝓢'(E, F)`, so the quotient by them is a Hausdorff space.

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

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace TemperedDistribution

variable (E F) in
/-- The **polynomial functions** on `E` with values in `F`, as tempered distributions: the complex
span of the functions `x ↦ ⟪x, m₀⟫ ⋯ ⟪x, mₙ₋₁⟫ c` with `c ∈ F`. Such a function acts on Schwartz
functions by `f ↦ (∫ ⟪x, m₀⟫ ⋯ ⟪x, mₙ₋₁⟫ f(x) dx) c`, the scalar product
`smulLeftCLM ℂ (∏ ⟪·, mᵢ⟫) 1` of the constant `1 = volume.toTemperedDistribution` with
the values sent along `z ↦ z • c`; only scalar integrals occur, so `F` need not be complete. The
empty product gives the constant functions `c`. For `F = ℂ` these are spanned by the products of
linear forms alone (`TemperedDistribution.polynomialFunctions_complex_eq_span`); in the
coordinates of a basis they are the functions `x ↦ P(x₁, …, xₙ)` for complex polynomials `P`
(`TemperedDistribution.mem_polynomialFunctions_iff_exists_mvPolynomial`). -/
noncomputable def polynomialFunctions : Submodule ℂ 𝓢'(E, F) :=
  span ℂ (⋃ n : ℕ, range fun p : (Fin n → E) × F ↦
    PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) (ContinuousLinearMap.toSpanSingleton ℂ p.2)
      (smulLeftCLM ℂ (fun x : E ↦ ∏ i, (⟪x, p.1 i⟫ : ℂ))
        (volume : Measure E).toTemperedDistribution))

/-- The polynomial functions are the span of the products of linear forms times vectors. -/
theorem polynomialFunctions_eq_span : polynomialFunctions E F =
    span ℂ (⋃ n : ℕ, range fun p : (Fin n → E) × F ↦
      PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) (ContinuousLinearMap.toSpanSingleton ℂ p.2)
        (smulLeftCLM ℂ (fun x : E ↦ ∏ i, (⟪x, p.1 i⟫ : ℂ))
          (volume : Measure E).toTemperedDistribution)) :=
  (rfl)

/-- A product `x ↦ ⟪x, m₀⟫ ⋯ ⟪x, mₙ₋₁⟫ c` of linear forms and a vector is a polynomial function. -/
theorem postcomp_toSpanSingleton_smulLeftCLM_prod_inner_mem_polynomialFunctions {n : ℕ}
    (m : Fin n → E) (c : F) :
    PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) (ContinuousLinearMap.toSpanSingleton ℂ c)
        (smulLeftCLM ℂ (fun x : E ↦ ∏ i, (⟪x, m i⟫ : ℂ))
          (volume : Measure E).toTemperedDistribution) ∈ polynomialFunctions E F :=
  subset_span (mem_iUnion.2 ⟨n, (m, c), rfl⟩)

/-- A product `x ↦ ⟪x, m₀⟫ ⋯ ⟪x, mₙ₋₁⟫` of linear forms is a scalar polynomial function. -/
@[simp]
theorem smulLeftCLM_prod_inner_mem_polynomialFunctions {n : ℕ} (m : Fin n → E) :
    smulLeftCLM ℂ (fun x : E ↦ ∏ i, (⟪x, m i⟫ : ℂ)) (volume : Measure E).toTemperedDistribution ∈
      polynomialFunctions E ℂ := by
  have h := postcomp_toSpanSingleton_smulLeftCLM_prod_inner_mem_polynomialFunctions m (1 : ℂ)
  rwa [PointwiseConvergenceCLM.postcomp_toSpanSingleton_eq_smul, one_smul] at h

/-- **Scalar polynomial functions.** The scalar polynomial functions are the span of the products
`x ↦ ⟪x, m₀⟫ ⋯ ⟪x, mₙ₋₁⟫` of linear forms, the empty product being the constant function `1`, the
tempered distribution `volume.toTemperedDistribution`. -/
theorem polynomialFunctions_complex_eq_span : polynomialFunctions E ℂ =
    span ℂ (⋃ n : ℕ, range fun m : Fin n → E ↦
      smulLeftCLM ℂ (fun x : E ↦ ∏ i, (⟪x, m i⟫ : ℂ))
        (volume : Measure E).toTemperedDistribution) := by
  refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
  · rintro _ ⟨_, ⟨n, rfl⟩, p, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, PointwiseConvergenceCLM.postcomp_toSpanSingleton_eq_smul]
    exact smul_mem _ _ (subset_span (mem_iUnion.2 ⟨n, p.1, rfl⟩))
  · rintro _ ⟨_, ⟨n, rfl⟩, m, rfl⟩
    exact smulLeftCLM_prod_inner_mem_polynomialFunctions m

/-- A constant function `c` is a polynomial function. -/
theorem postcomp_toSpanSingleton_toTemperedDistribution_volume_mem_polynomialFunctions (c : F) :
    PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) (ContinuousLinearMap.toSpanSingleton ℂ c)
      (volume : Measure E).toTemperedDistribution ∈ polynomialFunctions E F := by
  simpa using postcomp_toSpanSingleton_smulLeftCLM_prod_inner_mem_polynomialFunctions
    (E := E) Fin.elim0 c

/-- The constant function `1` is a scalar polynomial function. -/
@[simp]
theorem toTemperedDistribution_volume_mem_polynomialFunctions :
    (volume : Measure E).toTemperedDistribution ∈ polynomialFunctions E ℂ := by
  simpa using smulLeftCLM_prod_inner_mem_polynomialFunctions (E := E) Fin.elim0

/-- The product of a polynomial function with a linear form `x ↦ ⟪x, w⟫` is a polynomial
function. -/
theorem smulLeftCLM_inner_mem_polynomialFunctions {u : 𝓢'(E, F)}
    (hu : u ∈ polynomialFunctions E F) (w : E) :
    smulLeftCLM F (fun x : E ↦ (⟪x, w⟫ : ℂ)) u ∈ polynomialFunctions E F := by
  refine (span_le (p := (polynomialFunctions E F).comap _).2 ?_) hu
  rintro _ ⟨_, ⟨n, rfl⟩, p, rfl⟩
  have hprod : (fun x : E ↦ ∏ i, (⟪x, p.1 i⟫ : ℂ)).HasTemperateGrowth :=
    Function.HasTemperateGrowth.prod _ fun i _ ↦ by fun_prop
  rw [SetLike.mem_coe, mem_comap, ContinuousLinearMap.coe_coe, ← postcomp_smulLeftCLM,
    smulLeftCLM_smulLeftCLM_apply hprod (by fun_prop)]
  convert postcomp_toSpanSingleton_smulLeftCLM_prod_inner_mem_polynomialFunctions
    (Fin.cons w p.1) p.2 using 4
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

/-- **The inverse Fourier transform of a derivative of `δ₀` with values in `F`.** For directions
`m₀, …, mₙ₋₁` and `c ∈ F`, the inverse Fourier transform of `f ↦ (∂_{m₀} ⋯ ∂_{mₙ₋₁} δ₀) f • c` is
the function `x ↦ (-2πi)ⁿ ⟪x, m₀⟫ ⋯ ⟪x, mₙ₋₁⟫ c`. -/
theorem fourierInv_postcomp_toSpanSingleton_iteratedLineDerivOp_delta_zero {n : ℕ}
    (m : Fin n → E) (c : F) :
    𝓕⁻ (PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) (ContinuousLinearMap.toSpanSingleton ℂ c)
        (∂^{m} (delta (0 : E)))) = (-(2 * π * Complex.I)) ^ n •
      PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) (ContinuousLinearMap.toSpanSingleton ℂ c)
        (smulLeftCLM ℂ (fun x : E ↦ ∏ i, (⟪x, m i⟫ : ℂ))
          (volume : Measure E).toTemperedDistribution) := by
  rw [fourierInv_postcomp, fourierInv_iteratedLineDerivOp_delta_zero, map_smul]

/-- **The polynomial functions are the inverse Fourier transforms of the distributions supported
at the origin**: the image under `𝓕⁻` of the span of the distributions
`f ↦ (∂^m δ₀) f • c`, `c ∈ F`. -/
theorem polynomialFunctions_eq_map_fourierInv :
    polynomialFunctions E F =
      (span ℂ (⋃ n : ℕ, range fun p : (Fin n → E) × F ↦
        PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) (ContinuousLinearMap.toSpanSingleton ℂ p.2)
          (∂^{p.1} (delta (0 : E))))).map
        ((fourierEquiv ℂ 𝓢'(E, F)).symm : 𝓢'(E, F) →ₗ[ℂ] 𝓢'(E, F)) := by
  have hc (n : ℕ) : (-(2 * π * Complex.I)) ^ n ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.2 (mul_ne_zero (by simp [pi_ne_zero]) Complex.I_ne_zero))
  rw [map_span]
  refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
  · rintro _ ⟨_, ⟨n, rfl⟩, p, rfl⟩
    have h := fourierInv_postcomp_toSpanSingleton_iteratedLineDerivOp_delta_zero p.1 p.2
    rw [← inv_smul_eq_iff₀ (hc n)] at h
    simp only [← h]
    exact smul_mem _ _ (subset_span ⟨_, ⟨_, ⟨n, rfl⟩, p, rfl⟩, rfl⟩)
  · rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, p, rfl⟩, rfl⟩
    rw [LinearEquiv.coe_toLinearMap, fourierEquiv_symm_apply,
      fourierInv_postcomp_toSpanSingleton_iteratedLineDerivOp_delta_zero]
    exact smul_mem _ _
      (postcomp_toSpanSingleton_smulLeftCLM_prod_inner_mem_polynomialFunctions p.1 p.2)

/-- **Tempered distributions with spectrum at the origin are the polynomials.** The Fourier
transform of a tempered distribution `u` with values in `F` vanishes on `E \ {0}` if and only if
`u` is a polynomial function with coefficients in `F`. -/
theorem isVanishingOn_fourier_compl_zero_iff_mem_polynomialFunctions {u : 𝓢'(E, F)} :
    IsVanishingOn (𝓕 u : 𝓢'(E, F)) {0}ᶜ ↔ u ∈ polynomialFunctions E F := by
  rw [polynomialFunctions_eq_map_fourierInv, mem_map_equiv, LinearEquiv.symm_symm,
    fourierEquiv_apply, ← Distribution.TemperedDistribution.dsupport_subset_singleton_iff_mem_span,
    Distribution.TemperedDistribution.isVanishingOn_iff_disjoint_dsupport _ isOpen_compl_singleton,
    disjoint_compl_left_iff_subset]

/-- **Tempered distributions with spectrum at the origin are the polynomials**, stated with the
support: the Fourier transform of a tempered distribution `u` with values in `F` is supported in
`{0}` if and only if `u` is a polynomial function with coefficients in `F`. -/
theorem dsupport_fourier_subset_singleton_zero_iff_mem_polynomialFunctions {u : 𝓢'(E, F)} :
    dsupport (𝓕 u : 𝓢'(E, F)) ⊆ {0} ↔ u ∈ polynomialFunctions E F := by
  rw [← isVanishingOn_fourier_compl_zero_iff_mem_polynomialFunctions,
    Distribution.TemperedDistribution.isVanishingOn_iff_disjoint_dsupport _ isOpen_compl_singleton,
    disjoint_compl_left_iff_subset]

/-- **The polynomial functions are closed in the tempered distributions**: they are the
distributions `u` with `𝓕 u ψ = 0` for every Schwartz function `ψ` whose support does not contain
the origin. So the quotient `𝓢'(E, F) ⧸ polynomialFunctions E F` of tempered distributions modulo
polynomials is a Hausdorff space. -/
instance isClosed_polynomialFunctions : IsClosed (polynomialFunctions E F : Set 𝓢'(E, F)) := by
  have h : (polynomialFunctions E F : Set 𝓢'(E, F)) =
      ⋂ (ψ : 𝓢(E, ℂ)) (_ : tsupport ψ ⊆ {0}ᶜ), {u | (𝓕 u : 𝓢'(E, F)) ψ = 0} := by
    ext u
    simp only [SetLike.mem_coe, mem_iInter, mem_ofPred_eq,
      ← isVanishingOn_fourier_compl_zero_iff_mem_polynomialFunctions, IsVanishingOn]
  rw [h]
  exact isClosed_iInter fun ψ ↦ isClosed_iInter fun _ ↦ isClosed_eq
    ((PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) F ψ).comp
      (fourierCLM ℂ 𝓢'(E, F))).continuous continuous_const

section Coordinates

variable {ι : Type*} (b : Module.Basis ι ℝ E)

omit [MeasurableSpace E] [BorelSpace E] in
/-- `Function.HasTemperateGrowth.mvPolynomial_eval_basis_repr` for complex polynomials, stated
with the coercion `Complex.ofReal` of this file's statements so that it can be rewritten with. -/
private theorem hasTemperateGrowth_eval_repr (P : MvPolynomial ι ℂ) :
    (fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) P).HasTemperateGrowth :=
  have : Finite ι := Module.Finite.finite_basis b
  Function.HasTemperateGrowth.mvPolynomial_eval_basis_repr b P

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
      (volume : Measure E).toTemperedDistribution ∈ polynomialFunctions E ℂ := by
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
    u ∈ polynomialFunctions E ℂ ↔ ∃ P : MvPolynomial ι ℂ,
      u = smulLeftCLM ℂ (fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) P)
        (volume : Measure E).toTemperedDistribution := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · have : Finite ι := Module.Finite.finite_basis b
    have : Fintype ι := Fintype.ofFinite ι
    rw [polynomialFunctions_complex_eq_span] at hu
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
