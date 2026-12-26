/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
public import TauCeti.MeasureTheory.Function.Lp.Basic
public import TauCeti.MeasureTheory.Function.Lp.PiLp
public import TauCeti.MeasureTheory.Function.Lp.DenseSpan
import Mathlib.LinearAlgebra.DFinsupp

import Mathlib.Analysis.Convolution
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Integral.Bochner.Star
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Circle.AddCircle

/-!
# The continuous characters of the circle are the Fourier monomials

Mathlib's `fourier n : C(AddCircle T, ℂ)` is developed as a family of `L²` monomials: the lemmas
about it record how it behaves in the *index* `n` (`fourier_add`, `fourier_neg`) and what it
contributes to the Fourier basis. Read the other way, as a family of *characters* of the group
`AddCircle T` indexed by `n`, the two facts a representation-theoretic consumer needs are that the
family is **faithful** (distinct indices give distinct characters, so the corresponding
one-dimensional representations are pairwise inequivalent) and that it is **exhaustive** (there are
no other continuous characters). This file proves both, and packages them as an isomorphism of
groups between `Multiplicative ℤ` and the Pontryagin dual of the circle group.

Both halves need the period to be nondegenerate, and they need it to differing extents.
Faithfulness holds as soon as `T ≠ 0`, and that hypothesis is carried explicitly. Exhaustiveness
rests on Mathlib's Fourier analysis on `AddCircle T`, which is set up under `[Fact (0 < T)]`, so
that instance is assumed for the classification results and for the isomorphism of groups.

Faithfulness is elementary: two monomials already differ at the point `T / 2 / (m - n)`.
Exhaustiveness is where analysis enters. A continuous character `χ` is in particular a nonzero
continuous function, so some Fourier coefficient `fourierCoeff χ n` is nonzero — that is Mathlib's
`fourierBasis`, a Hilbert basis of `L²`, together with the injectivity of the map
`C(AddCircle T, ℂ) → L²`. Translating that coefficient by `y` and using that both `fourier (-n)`
and `χ` turn a sum into a product rewrites `fourierCoeff χ n` as
`fourier (-n) y * χ y * fourierCoeff χ n`, whence `fourier (-n) y * χ y = 1`, and therefore
`χ y = fourier n y`.

Nothing here assumes that `χ` takes values in the unit circle: on a compact group that is
automatic, and here it comes out as a corollary, since a continuous character *is* a Fourier
monomial.

`TauCeti/RepresentationTheory/Compact/Circle.lean` reads this classification for the circle group
`Multiplicative (AddCircle T)` with `[Fact (0 < T)]`, where the group is compact and the statement
becomes that the continuous representations of the circle on `ℂ` are exactly the Fourier ones.

## Main definitions

* `TauCeti.fourierAddChar`: the `n`-th Fourier monomial as a bundled additive character
  `AddChar (AddCircle T) ℂ`.
* `TauCeti.fourierPairing`: the pairing `(n, x) ↦ fourier n x` of `ℤ` with the circle group, as a
  homomorphism in both variables.
* `TauCeti.fourierPontryaginDual`: the `n`-th Fourier monomial as an element of the Pontryagin dual
  `PontryaginDual (Multiplicative (AddCircle T))` of the circle group, i.e. as a continuous
  homomorphism to the unit circle.
* `TauCeti.fourierPontryaginDualEquiv`: the resulting isomorphism of groups between
  `Multiplicative ℤ` and that Pontryagin dual.

## Main statements

* `TauCeti.fourier_injective`: `n ↦ fourier n` is injective, so distinct indices give distinct
  characters.
* `TauCeti.linearIndependent_fourier`: the Fourier monomials are linearly independent functions
  on `AddCircle T`.
* `TauCeti.injective_exp_intCast_mul_mul_I`: the same at period `2π`, read on the real line:
  `ℓ ↦ (θ ↦ e^{iℓθ})` is injective.
* `TauCeti.fourier_apply_ne_zero`, `TauCeti.fourier_neg_mul_fourier`: the monomials vanish
  nowhere, and `fourier (-n)` is the pointwise inverse of `fourier n`.
* `TauCeti.star_fourier_mul_fourier`: `fourier n` is unitary in `C(AddCircle T, ℂ)`.
* `TauCeti.fourier_coe_apply_eq_cos_add_sin`, `TauCeti.fourier_neg_coe_apply_eq_cos_sub_sin`: the
  harmonics `fourier (±n)` evaluated at a real point, in terms of the cosine and sine of
  `2π n t / T`.
* `TauCeti.fourier_apply_eq_coe_toCircle_zpow`: `fourier n` is the `n`-th power of the point of
  the unit circle, and `TauCeti.coe_toCircle_coe_eq_circleMap` identifies that point with
  `circleMap 0 1 θ` for the period `2π`.
* `TauCeti.mem_span_fourier_iff_exists_polynomial`: the trigonometric polynomials on
  `AddCircle T` are exactly the functions `x ↦ fourier (-N) x * P.eval (fourier 1 x)`.
* `ContinuousMap.eNorm_sub_sum_fourierCoeff_smul_fourier_le_tsum_compl`: the uniform error
  of a finite Fourier sum is bounded by the sum of the extended norms of the omitted coefficients.
* `ContinuousMap.eq_zero_iff_forall_fourierCoeff_eq_zero`: a continuous function on the circle is
  the zero function exactly when all of its Fourier coefficients vanish.
* `AddChar.exists_fourierAddChar_eq`: **every continuous additive character of the circle is a
  Fourier monomial.**
* `AddChar.norm_apply_eq_one_of_continuous`: consequently a continuous additive character of the
  circle takes values of modulus one.
* `ContinuousMonoidHom.existsUnique_circle_eq_zpow`: every continuous character of the
  multiplicative unit circle is a unique integer power.
* `ContinuousMonoidHom.exists_eq_comp_id_pow_iff`: a character of the circle factors through
  `z ↦ zⁿ` exactly when its exponent is divisible by `n`.
* `TauCeti.fourierModeLp`, `TauCeti.coeFn_fourierModeLp`, `TauCeti.norm_fourierModeLp`: the
  vector-valued Fourier modes, with the norm of their amplitude.
* `TauCeti.fourierCoeffCLM`: Fourier coefficients as bounded maps on Bochner `Lᵖ` with
  Banach fibre.
* `TauCeti.dense_span_fourierModeLp`: vector-valued Fourier polynomials are dense for
  `1 ≤ p < ∞`, even without completeness of the fibre.
* `ContinuousLinearMap.norm_le_iff_fourierModeLp`: polynomial tests determine the norm
  of any bounded operator from circle `Lᵖ`, for `1 ≤ p < ∞`.
* `TauCeti.norm_fourierLp`, `TauCeti.fourierLp_smul_fourierLp`, `TauCeti.star_fourierLp`: norm,
  multiplication, and conjugation of `Lᵖ` Fourier monomials.
* `TauCeti.inner_fourierBasis_left`, `TauCeti.innerSL_fourierBasis_apply`: taking the inner product
  with the `n`-th Fourier basis vector in the first slot gives the `n`-th Fourier coefficient.
* `TauCeti.fourierCoeff_fourierBasis_projection`, `TauCeti.fourierBasis_projection_fourierLp`:
  projection onto a set of Fourier modes restricts the coefficients and modes to that set.
* `TauCeti.fourierCoeff_smul_fourierBasis`: multiplying the `L²` Fourier mode `e_m` by an
  essentially bounded function `a` shifts the Fourier coefficients of `a` by `m`.
* `TauCeti.fourierCoeff_fourierLp_smul`: multiplying an `Lᵖ` function by the monomial `e_n`
  shifts its Fourier coefficients by `n`.
* `TauCeti.fourierCoeff_star`, `MeasureTheory.Lp.fourierCoeff_star`: in a complex normed star
  module, the Fourier coefficients of `star f` are `star` of the reflected coefficients of `f`.
* `TauCeti.fourierCoeff_fourierLp`: the Fourier coefficients of the `Lᵖ` monomial `e_n` are `1`
  at `n` and `0` elsewhere.
* `TauCeti.fourierCoeff_sub`: the Fourier coefficients of a difference of integrable functions.
* `TauCeti.fourierCoeff_eq_zero_of_not_integrable`, `TauCeti.eNorm_fourierCoeff_le_eLpNorm_one`,
  `TauCeti.eLpNorm_fourierCoeff_top_le`: the Fourier coefficients of a non-integrable function
  vanish, and each coefficient is bounded by the `L¹` norm, so `‖f̂‖_{ℓ^∞} ≤ ‖f‖_{L¹}`.
* `TauCeti.continuous_sum_fourier_smul`, `TauCeti.fourierCoeff_sum_fourier_smul`,
  `TauCeti.eLpNorm_sum_fourier_smul_top_le`: a trigonometric polynomial `∑_{n ∈ s} c n e_n` is
  continuous, with Fourier coefficients `c` on `s` and `0` elsewhere, and its `L^∞` norm is at
  most the `ℓ¹` norm of `c`.
* `Finset.eLpNorm_sum_fourier_add_smul`: modulation preserves the `Lᵖ` seminorm of a
  vector-valued trigonometric polynomial. Uniform symmetric partial-sum bounds also bound its
  nonpositive-frequency projection
  (`TauCeti.eLpNorm_sum_fourier_nonpos_smul_le_of_symmetric_bound`).
* `MeasureTheory.MemLp.eLpNorm_fourierCoeff_two_eq`: **Parseval's identity**
  `‖f̂‖_{ℓ²(ℤ)} = ‖f‖_{L²}` for the counting measure on `ℤ`.
* `TauCeti.fourierCoeff_fourier_mul_conj`: twisting by `fourier k` and conjugating sends the
  `n`-th Fourier coefficient to the conjugate of the `(k - n)`-th one.
* `TauCeti.fourierCoeff_comp_neg`: circle reflection reverses Fourier indices, including
  the native `Lᵖ` pullback form `MeasureTheory.Lp.fourierCoeff_compMeasurePreserving_neg`.
* `TauCeti.fourierCoeff_comp_add_right`: translation by `θ` multiplies the `n`-th Fourier
  coefficient by `fourier n θ`; at the half period `fourier n (T / 2) = (-1) ^ n`
  (`TauCeti.fourier_coe_half_period`).
* `AddCircle.compMeasurePreserving_add_right_fourierLp`: translating the `Lᵖ` mode `e_n` by `a`
  multiplies it by `fourier n a`.
* `ContinuousLinearMap.fourierCoeff_comp`, `ContinuousLinearMap.fourierCoeff_compLpL`: Fourier
  coefficients commute with continuous linear maps on integrable and `Lᵖ` functions.
* `MeasureTheory.Integrable.fourierCoeff_piLp_apply`, `MeasureTheory.Lp.fourierCoeff_piLp_apply`:
  the `i`-th coordinate of the `n`-th Fourier coefficient of an integrable or `Lᵖ` `PiLp`-valued
  circle function is the `n`-th Fourier coefficient of its `i`-th coordinate.
* `Function.Periodic.intervalIntegrable_fourier_smul_lift`,
  `ContinuousLinearMap.integral_smul_sub_haarAddCircle_comp`,
  `TauCeti.integral_fourier_smul_sub_eq`, `Continuous.exists_continuousMap_integral_smul_sub_lt`,
  `Continuous.exists_mem_span_fourier_integral_smul_sub_lt`: periodic lift integrability,
  convolution commutation with CLMs, and uniform approximation on `AddCircle T`.

## Tags

Fourier, additive circle, character, Pontryagin dual
-/

public section

open MeasureTheory AddCircle
open scoped ENNReal NNReal InnerProductSpace

variable {T : ℝ}

namespace TauCeti

/-- **Distinct indices give distinct Fourier monomials.** At the point `T / 2 / (m - n)` the two
monomials `fourier m` and `fourier n` differ by `Complex.exp (π * I) = -1`, so they are already
different there. Only `T ≠ 0` is needed. For `T = 0` the circle `AddCircle 0` is a copy of `ℝ`,
but `AddCircle.toCircle` rescales by `2π / T`, which is `0` there, so every monomial is the
constant `1`. -/
theorem fourier_injective (hT : T ≠ 0) : Function.Injective (AddCircle.fourier (T := T)) := by
  intro m n hmn
  by_contra hne
  have hd : ((m : ℂ) - n) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  set y : ℝ := T / 2 / ((m : ℝ) - n) with hy
  have hx : AddCircle.fourier m (y : AddCircle T) =
      AddCircle.fourier n (y : AddCircle T) := by rw [hmn]
  rw [AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply] at hx
  have he : 2 * (Real.pi : ℂ) * Complex.I * m * y / T
      - 2 * (Real.pi : ℂ) * Complex.I * n * y / T = (Real.pi : ℂ) * Complex.I := by
    rw [hy]
    push_cast
    field_simp
  have hcontra : (-1 : ℂ) = 1 := by
    calc (-1 : ℂ) = Complex.exp ((Real.pi : ℂ) * Complex.I) := Complex.exp_pi_mul_I.symm
      _ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * m * y / T)
            / Complex.exp (2 * (Real.pi : ℂ) * Complex.I * n * y / T) := by
          rw [← Complex.exp_sub, he]
      _ = 1 := by rw [hx, div_self (Complex.exp_ne_zero _)]
  norm_num at hcontra

/-- The characters `θ ↦ e^{iℓθ}` of the rotation group are distinct for distinct `ℓ`. -/
theorem injective_exp_intCast_mul_mul_I :
    Function.Injective fun (ℓ : ℤ) (θ : ℝ) ↦ Complex.exp (ℓ * θ * Complex.I) := by
  intro ℓ ℓ' h
  -- On the circle `ℝ / 2πℤ` the Fourier monomial `fourier n` is `θ ↦ e^{inθ}`.
  have key (n : ℤ) (x : ℝ) :
      2 * (Real.pi : ℂ) * Complex.I * n * x / ((2 * Real.pi : ℝ) : ℂ) = n * x * Complex.I := by
    push_cast
    field_simp
  refine fourier_injective (T := 2 * Real.pi) Real.two_pi_pos.ne' (ContinuousMap.ext fun x ↦ ?_)
  induction x using QuotientAddGroup.induction_on with
  | H x => rw [AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply, key,
      key]; exact congrFun h x

/-- The Fourier monomial of frequency `n` in terms of the cosine and sine of `2π n t / T`. -/
theorem fourier_coe_apply_eq_cos_add_sin (n : ℤ) (t : ℝ) :
    AddCircle.fourier n (t : AddCircle T) =
      Real.cos (2 * Real.pi * n * t / T) + Real.sin (2 * Real.pi * n * t / T) * Complex.I := by
  have : 2 * Real.pi * Complex.I * n * t / (T : ℂ) =
      ((2 * Real.pi * n * t / T : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [AddCircle.fourier_coe_apply, this, Complex.exp_mul_I]
  simp

/-- The Fourier monomial of frequency `-n` in terms of the cosine and sine of `2π n t / T`. -/
theorem fourier_neg_coe_apply_eq_cos_sub_sin (n : ℤ) (t : ℝ) :
    AddCircle.fourier (-n) (t : AddCircle T) =
      Real.cos (2 * Real.pi * n * t / T) - Real.sin (2 * Real.pi * n * t / T) * Complex.I := by
  have : 2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * t / (T : ℂ) =
      ((-(2 * Real.pi * n * t / T)) : ℝ) * Complex.I := by
    push_cast
    ring
  rw [AddCircle.fourier_coe_apply, this, Complex.exp_mul_I]
  simp [sub_eq_add_neg]

/-- At the half period `T / 2` the Fourier monomial of frequency `n` is `(-1) ^ n`. -/
theorem fourier_coe_half_period (hT : T ≠ 0) (n : ℤ) :
    AddCircle.fourier n ((T / 2 : ℝ) : AddCircle T) = (-1) ^ n := by
  rw [AddCircle.fourier_apply, toCircle_zsmul, toCircle_half_period hT, Circle.coe_zpow,
      Circle.coe_neg,
    Circle.coe_one]

/-- At a half-integer, the real Fourier character of integer frequency `n` equals `(-1)^n`. -/
theorem fourierChar_halfInteger (n : ℤ) {x : ℝ}
    (hx : ∃ k : ℤ, x = (k : ℝ) + 1 / 2) :
    (Real.fourierChar ((n : ℝ) * x) : ℂ) = (-1 : ℂ) ^ n := by
  obtain ⟨k, rfl⟩ := hx
  have hk : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    have hkReal : (k : ℝ) = k • (1 : ℝ) := by simp
    rw [hkReal, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero]
  have hcoe : (((k : ℝ) + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_add, hk, zero_add]
  calc
    _ = AddCircle.fourier n (((k : ℝ) + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [Real.fourierChar_apply, AddCircle.fourier_coe_apply]
      push_cast
      congr 1
      ring
    _ = _ := hcoe ▸ (fourier_coe_half_period (T := (1 : ℝ)) one_ne_zero n)

/-- The Fourier monomials take values in the unit circle, so they vanish nowhere. -/
theorem fourier_apply_ne_zero (n : ℤ) (x : AddCircle T) : AddCircle.fourier n x ≠ 0 := by
  rw [AddCircle.fourier_apply]
  exact Circle.coe_ne_zero _

/-- Scaling by a value of a Fourier monomial preserves the extended norm, since the monomials take
values in the unit circle. -/
theorem eNorm_fourier_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E] (n : ℤ)
    (x : AddCircle T) (v : E) : ‖AddCircle.fourier n x • v‖ₑ = ‖v‖ₑ := by
  rw [AddCircle.fourier_apply, ← Circle.smul_def, Circle.eNorm_smul]

/-- The monomial `fourier (-n)` is the pointwise inverse of `fourier n`. -/
theorem fourier_neg_mul_fourier (n : ℤ) (x : AddCircle T) : AddCircle.fourier (-n) x *
    AddCircle.fourier n x = 1 := by
  rw [← AddCircle.fourier_add, neg_add_cancel, AddCircle.fourier_zero]

/-- The Fourier monomials are unitary elements of `C(AddCircle T, ℂ)`. -/
theorem star_fourier_mul_fourier (n : ℤ) : star (AddCircle.fourier (T := T) n) *
    AddCircle.fourier n = 1 := by
  ext x
  rw [star_fourier, mul_apply, fourier_neg_mul_fourier, one_apply]

/-- The Fourier monomial `fourier n` is the `n`-th power of the point `toCircle x` of the unit
circle. -/
theorem fourier_apply_eq_coe_toCircle_zpow (n : ℤ) (x : AddCircle T) :
    AddCircle.fourier n x = (toCircle x : ℂ) ^ n := by
  rw [AddCircle.fourier_apply, toCircle_zsmul, Circle.coe_zpow]

/-- For the period `2π`, the point `toCircle θ` of the unit circle is `e^{iθ} = circleMap 0 1 θ`. -/
theorem coe_toCircle_coe_eq_circleMap (θ : ℝ) :
    (toCircle (θ : AddCircle (2 * Real.pi)) : ℂ) = circleMap 0 1 θ := by
  rw [toCircle_apply_mk, Circle.coe_exp, circleMap, div_self Real.two_pi_pos.ne']
  simp

/-- **The `n`-th Fourier monomial as a bundled additive character of the circle.** It is Mathlib's
`AddCircle.toCircle_addChar` precomposed with multiplication by `n` and postcomposed with the
inclusion of the unit circle into `ℂ`; `TauCeti.fourierAddChar_apply` identifies its value with
`fourier n`. -/
noncomputable def fourierAddChar (n : ℤ) : AddChar (AddCircle T) ℂ :=
  Circle.coeHom.compAddChar (toCircle_addChar.compAddMonoidHom (zsmulAddGroupHom n))

@[simp]
theorem fourierAddChar_apply (n : ℤ) (x : AddCircle T) :
    fourierAddChar n x = AddCircle.fourier n x := by
  rw [fourierAddChar, MonoidHom.coe_compAddChar, Function.comp_apply,
    AddChar.compAddMonoidHom_apply, toCircle_addChar, AddChar.coe_mk, AddCircle.fourier_apply]
  rfl

theorem continuous_fourierAddChar (n : ℤ) : Continuous (fourierAddChar (T := T) n) :=
  (AddCircle.fourier n).continuous.congr fun x => (fourierAddChar_apply n x).symm

/-- The pairing `(n, x) ↦ fourier n x` of `ℤ` with the circle group, as a homomorphism in both
variables. -/
noncomputable def fourierPairing :
    Multiplicative ℤ →* Multiplicative (AddCircle T) →* ℂ :=
  (MonoidHom.compHom Circle.coeHom).comp
    (zpowersHom (Multiplicative (AddCircle T) →* Circle) AddCircle.toCircle_addChar.toMonoidHom)

@[simp]
theorem fourierPairing_apply (n : Multiplicative ℤ) (x : Multiplicative (AddCircle T)) :
    fourierPairing n x = AddCircle.fourier n.toAdd x.toAdd := by
  -- These two maps have the stated values by definition.
  have h : AddCircle.toCircle_addChar.toMonoidHom x = AddCircle.toCircle x.toAdd := rfl
  have hcoe (z : Circle) : Circle.coeHom z = z := rfl
  simp only [fourierPairing, MonoidHom.comp_apply, zpowersHom_apply, MonoidHom.compHom_apply_apply,
    pow_apply, h, hcoe, Circle.coe_zpow, fourier_apply_eq_coe_toCircle_zpow]

/-- **The `n`-th Fourier monomial as an element of the Pontryagin dual of the circle group.** The
circle group is `Multiplicative (AddCircle T)`, and this character sends `x` to
`AddCircle.toCircle (n • x)`, the value of `fourier n` read in the unit circle rather than in `ℂ`;
`TauCeti.coe_fourierPontryaginDual` identifies its value with `fourier n`. -/
noncomputable def fourierPontryaginDual (n : ℤ) :
    PontryaginDual (Multiplicative (AddCircle T)) where
  toFun x := toCircle (n • Multiplicative.toAdd x)
  map_one' := by simp
  map_mul' x y := by rw [toAdd_mul, smul_add, toCircle_add]
  continuous_toFun := (continuous_toCircle.comp (continuous_zsmul n) :
    Continuous fun x : AddCircle T => toCircle (n • x))

@[simp]
theorem coe_fourierPontryaginDual (n : ℤ) (x : Multiplicative (AddCircle T)) :
    (fourierPontryaginDual n x : ℂ) = AddCircle.fourier n (Multiplicative.toAdd x) := by
  rw [AddCircle.fourier_apply]
  rfl

/-- Distinct indices give distinct elements of the Pontryagin dual: `TauCeti.fourier_injective`
again. -/
theorem fourierPontryaginDual_injective (hT : T ≠ 0) :
    Function.Injective (fourierPontryaginDual (T := T)) := fun _ _ h =>
  fourier_injective hT (ContinuousMap.ext fun x => by
    simpa using congrArg
      (fun ψ : PontryaginDual (Multiplicative (AddCircle T)) => (ψ (.ofAdd x) : ℂ)) h)

/-- Distinct indices give distinct additive characters: `TauCeti.fourier_injective` again. -/
theorem fourierAddChar_injective (hT : T ≠ 0) :
    Function.Injective (fourierAddChar (T := T)) := fun _ _ h =>
  fourier_injective hT (ContinuousMap.ext fun x => DFunLike.congr_fun h x)

/-- The Fourier pairing separates the indices: distinct integers give distinct characters. -/
theorem fourierPairing_injective (hT : T ≠ 0) :
    Function.Injective (fourierPairing (T := T)) := fun n m h ↦
  Multiplicative.toAdd.injective <| fourier_injective hT <| DFunLike.ext _ _ fun x ↦ by
    simpa using DFunLike.congr_fun h (Multiplicative.ofAdd x)

/-- **The Fourier monomials are linearly independent** as functions on `AddCircle T`. -/
theorem linearIndependent_fourier (hT : T ≠ 0) :
    LinearIndependent ℂ fun n : ℤ => ⇑(AddCircle.fourier (T := T) n) := by
  -- The monomials are pairwise distinct characters, so this is Dedekind's lemma.
  have h : LinearIndependent ℂ (M := AddCircle T → ℂ)
      fun n : ℤ => ⇑(AddChar.toMonoidHomEquiv (fourierAddChar (T := T) n)) :=
    (linearIndependent_monoidHom (Multiplicative (AddCircle T)) ℂ).comp _
      (AddChar.toMonoidHomEquiv.injective.comp (fourierAddChar_injective hT))
  have he : (fun n : ℤ => ⇑(AddCircle.fourier (T := T) n)) =
      fun n => ⇑(AddChar.toMonoidHomEquiv (fourierAddChar (T := T) n)) := by
    funext n x
    exact (fourierAddChar_apply n x).symm
  rwa [he]

/-- The trigonometric polynomials on `AddCircle T` are exactly the functions of the form
`x ↦ fourier (-N) x * P.eval (fourier 1 x)` for some `N : ℕ` and `P : Polynomial ℂ`. -/
theorem mem_span_fourier_iff_exists_polynomial {q : C(AddCircle T, ℂ)} :
    q ∈ Submodule.span ℂ (Set.range (AddCircle.fourier (T := T))) ↔
      ∃ (N : ℕ) (P : Polynomial ℂ), ∀ x,
        q x = AddCircle.fourier (-N) x * P.eval (AddCircle.fourier 1 x) := by
  constructor
  · intro hq
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hq
    obtain ⟨c, rfl⟩ := hq
    let N : ℕ := c.support.sup fun k => (-k).toNat
    let P : Polynomial ℂ := ∑ k ∈ c.support, Polynomial.C (c k) * Polynomial.X ^ (k + N).toNat
    have heval (z : ℂ) : P.eval z = ∑ k ∈ c.support, c k * z ^ (k + N).toNat := by
      simp [P, Polynomial.eval_finsetSum]
    refine ⟨N, P, fun x => ?_⟩
    rw [Finsupp.sum, FunLike.coe_sum, Finset.sum_apply, heval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [smul_apply, smul_eq_mul]
    have hkN : 0 ≤ k + (N : ℤ) := by
      have hle : (-k).toNat ≤ N := Finset.le_sup (f := fun k : ℤ => (-k).toNat) hk
      omega
    rw [fourier_one_pow_apply, Int.toNat_of_nonneg hkN,
      mul_left_comm (AddCircle.fourier (T := T) (-↑N) x), ← AddCircle.fourier_add]
    have hsub : -(N : ℤ) + (k + N) = k := by omega
    rw [hsub]
  · rintro ⟨N, P, hP⟩
    -- `fourier (-N) * P (fourier 1)` is the combination `∑ₖ P.coeff k • fourier (k - N)`.
    have hq : q = ∑ k ∈ P.support, P.coeff k • AddCircle.fourier ((k : ℤ) - N) := by
      ext x
      rw [hP, Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum, FunLike.coe_sum,
        Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_apply, smul_eq_mul, fourier_one_pow_apply, mul_left_comm,
        ← AddCircle.fourier_add, neg_add_eq_sub]
    rw [hq]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

/-- A trigonometric polynomial is continuous. -/
theorem continuous_sum_fourier_smul {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] [SMul ℂ E] [ContinuousSMul ℂ E] (s : Finset ℤ) (c : ℤ → E) :
    Continuous fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n := by
  fun_prop

end TauCeti

namespace Finset

open TauCeti

/-- Modulating a vector-valued trigonometric polynomial preserves every `Lᵖ` seminorm. -/
theorem eLpNorm_sum_fourier_add_smul {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] {μ : Measure (AddCircle T)} (s : Finset ℤ) (c : ℤ → E) (k : ℤ) (p : ℝ≥0∞) :
    eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier (n + k) x • c n)
        p μ =
      eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n)
        p μ := by
  apply eLpNorm_congr_eNorm_ae (by fun_prop) (continuous_sum_fourier_smul s c).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  have he : (∑ n ∈ s, AddCircle.fourier (n + k) x • c n) =
      AddCircle.fourier k x • ∑ n ∈ s, AddCircle.fourier n x • c n := by
    simp only [AddCircle.fourier_add, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [mul_comm]
  rw [he, eNorm_fourier_smul]

end Finset

namespace TauCeti

/-- A uniform bound for symmetric Fourier partial sums also bounds projection onto the
nonpositive frequencies of every vector-valued trigonometric polynomial. -/
theorem eLpNorm_sum_fourier_nonpos_smul_le_of_symmetric_bound
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {μ : Measure (AddCircle T)} {p : ℝ≥0∞} {C : ℝ≥0}
    (h : ∀ (N : ℕ) (s : Finset ℤ) (c : ℤ → E),
      eLpNorm (fun x : AddCircle T ↦
        ∑ n ∈ s.filter (fun n ↦ -(N : ℤ) ≤ n ∧ n ≤ N), AddCircle.fourier n x • c n)
          p μ ≤
        C * eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n)
          p μ)
    (s : Finset ℤ) (c : ℤ → E) :
    eLpNorm (fun x : AddCircle T ↦
      ∑ n ∈ s, AddCircle.fourier n x • (if n ≤ 0 then c n else 0)) p μ ≤
      C * eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n)
        p μ := by
  let N := s.sup fun n ↦ (-n).toNat
  have hN (n : ℤ) (hn : n ∈ s) : -(N : ℤ) ≤ n := by
    have hb : (-n).toNat ≤ N := Finset.le_sup (f := fun n : ℤ ↦ (-n).toNat) hn
    have hc := Int.self_le_toNat (-n)
    omega
  have hb := h N (s.image (fun n ↦ n + N)) (fun n ↦ c (n - N))
  simp only [Finset.sum_filter, Finset.sum_image
    (fun _ _ _ _ hab ↦ add_right_cancel hab), add_sub_cancel_right] at hb
  have he (x : AddCircle T) :
      (∑ n ∈ s, if -(N : ℤ) ≤ n + N ∧ n + N ≤ N then
        AddCircle.fourier (n + N) x • c n else 0) =
      ∑ n ∈ s, AddCircle.fourier (n + N) x • (if n ≤ 0 then c n else 0) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' := hN n hn
    have hi : (-(N : ℤ) ≤ n + N ∧ n + N ≤ N) ↔ n ≤ 0 := by omega
    simp only [hi, smul_ite, smul_zero]
  simp only [he, Finset.eLpNorm_sum_fourier_add_smul] at hb
  exact hb

end TauCeti

open TauCeti

variable [Fact (0 < T)]

namespace ContinuousMap

/-- **A continuous function on the circle is zero exactly when its Fourier coefficients vanish.**
The separation statement for the Fourier coefficients of a continuous function, at the level of
`C(AddCircle T, ℂ)` rather than of `L²`; it is what makes a nonzero continuous function have a
nonzero Fourier coefficient. -/
theorem eq_zero_iff_forall_fourierCoeff_eq_zero (F : C(AddCircle T, ℂ)) :
    F = 0 ↔ ∀ n : ℤ, AddCircle.fourierCoeff (⇑F) n = 0 := by
  refine ⟨fun h n => by simp [h, AddCircle.fourierCoeff], fun h => ?_⟩
  refine ContinuousMap.toLp_injective (𝕜 := ℂ) (p := 2) haarAddCircle ?_
  refine AddCircle.fourierBasis.repr.injective ?_
  rw [map_zero, map_zero]
  ext n
  rw [AddCircle.fourierBasis_repr, AddCircle.fourierCoeff_toLp, h n]
  rfl

/-- **A partial sum of a Fourier series misses at most the remaining coefficients.** For a
continuous function `u` on the circle and a finite set `s` of frequencies,
`‖u - ∑_{k ∈ s} û_k e_k‖ ≤ ∑_{k ∉ s} |û_k|` in the continuous-map norm. No summability is assumed:
the right side may be infinite. -/
theorem eNorm_sub_sum_fourierCoeff_smul_fourier_le_tsum_compl (u : C(AddCircle T, ℂ))
    (s : Finset ℤ) :
    ‖u - ∑ k ∈ s, AddCircle.fourierCoeff u k • AddCircle.fourier k‖ₑ ≤
      ∑' k : {k : ℤ // k ∉ s}, ‖AddCircle.fourierCoeff u k‖ₑ := by
  by_cases htop : ∑' k : {k : ℤ // k ∉ s}, ‖AddCircle.fourierCoeff u k‖ₑ = ∞
  · rw [htop]
    exact le_top
  have hs := tsum_eNorm_ne_top_iff_summable_norm.mp htop
  rw [ContinuousMap.eNorm_eq_iSup_eNorm]
  refine iSup_le fun x ↦ ?_
  simp only [_root_.sub_apply, _root_.sum_apply, _root_.smul_apply]
  have hsum : HasSum (fun k : ℤ ↦ AddCircle.fourierCoeff u k • AddCircle.fourier k x) (u x) :=
    AddCircle.hasSum_fourier_series_apply_of_summable
      (((Finset.summable_compl_iff (f := fun k : ℤ ↦ ‖AddCircle.fourierCoeff u k‖) s).1
        hs).of_norm) x
  have htail : HasSum
      (fun k : {k : ℤ // k ∉ s} ↦ AddCircle.fourierCoeff u k • AddCircle.fourier k x)
      (u x - ∑ k ∈ s, AddCircle.fourierCoeff u k • AddCircle.fourier k x) :=
    (Finset.hasSum_compl_iff (f := fun k : ℤ ↦ AddCircle.fourierCoeff u k •
      AddCircle.fourier k x) s).2 (by rwa [sub_add_cancel])
  have hnorm (k : ℤ) :
      ‖AddCircle.fourierCoeff u k • AddCircle.fourier k x‖ = ‖AddCircle.fourierCoeff u k‖ := by
    simp only [norm_smul, TauCeti.norm_fourier_apply, mul_one]
  rw [← htail.tsum_eq]
  simpa only [← ofReal_norm, hnorm] using
    (eNorm_tsum_le_tsum_eNorm (f := fun k : {k : ℤ // k ∉ s} ↦
      AddCircle.fourierCoeff u k • AddCircle.fourier k x))

end ContinuousMap

namespace TauCeti

/-- The inner product with the `n`-th Fourier basis vector in the first slot is the `n`-th
Fourier coefficient. -/
theorem inner_fourierBasis_left (f : Lp ℂ 2 (haarAddCircle (T := T))) (n : ℤ) :
    ⟪AddCircle.fourierBasis (T := T) n, f⟫_ℂ = AddCircle.fourierCoeff f n := by
  rw [← HilbertBasis.repr_apply_apply, AddCircle.fourierBasis_repr]

/-- The continuous linear functional given by the `n`-th Fourier basis vector extracts the
`n`-th Fourier coefficient. -/
theorem innerSL_fourierBasis_apply (f : Lp ℂ 2 (haarAddCircle (T := T))) (n : ℤ) :
    innerSL ℂ (AddCircle.fourierBasis (T := T) n) f = AddCircle.fourierCoeff f n := by
  rw [innerSL_apply_apply, inner_fourierBasis_left]

/-- Fourier coefficients of the projection onto a set of modes are restricted to that set. -/
@[simp↓]
theorem fourierCoeff_fourierBasis_projection (s : Set ℤ) (f : Lp ℂ 2 (haarAddCircle (T := T)))
    (n : ℤ) : AddCircle.fourierCoeff ((AddCircle.fourierBasis (T := T)).projection s f) n =
      s.indicator (AddCircle.fourierCoeff f) n := by
  rw [← AddCircle.fourierBasis_repr, HilbertBasis.repr_projection]
  exact congrArg (fun g : ℤ → ℂ ↦ s.indicator g n) (funext (AddCircle.fourierBasis_repr f))

/-- The Fourier projection fixes the modes in the given set and kills those outside it. -/
@[simp]
theorem fourierBasis_projection_fourierLp (s : Set ℤ) (n : ℤ) :
    (AddCircle.fourierBasis (T := T)).projection s (AddCircle.fourierLp (T := T) 2 n) =
      s.indicator (AddCircle.fourierLp (T := T) 2) n := by
  rw [← AddCircle.coe_fourierBasis, HilbertBasis.projection_apply_self]

/-- **Parseval's identity** for the `L²` seminorms: the Fourier coefficients of a square
integrable function on the circle have `‖f̂‖_{ℓ²(ℤ)} = ‖f‖_{L²}`, where `ℓ²(ℤ)` carries the
counting measure. -/
theorem _root_.MeasureTheory.MemLp.eLpNorm_fourierCoeff_two_eq {f : AddCircle T → ℂ}
    (hf : MemLp f 2 haarAddCircle) :
    eLpNorm (AddCircle.fourierCoeff f) 2 Measure.count = eLpNorm f 2 haarAddCircle := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  rw [← AddCircle.fourierCoeff_congr_ae hf.coeFn_toLp, ← eLpNorm_congr_ae hf.coeFn_toLp]
  have hrepr : ⇑(AddCircle.fourierBasis.repr (hf.toLp f)) = AddCircle.fourierCoeff (hf.toLp f) :=
    funext (AddCircle.fourierBasis_repr _)
  rw [← hrepr, lp.eLpNorm_count, LinearIsometryEquiv.eNorm_map, Lp.eNorm_def]

/-- The zero-frequency Fourier coefficient is the integral against normalized Haar measure. -/
theorem fourierCoeff_zero_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : AddCircle T → E) :
    AddCircle.fourierCoeff f 0 = ∫ x, f x ∂haarAddCircle := by
  simp only [AddCircle.fourierCoeff, neg_zero, AddCircle.fourier_zero, one_smul]

/-- Reflection of a circle function reverses its Fourier indices. -/
theorem fourierCoeff_comp_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : AddCircle T → E) (n : ℤ) :
    AddCircle.fourierCoeff (fun x ↦ f (-x)) n = AddCircle.fourierCoeff f (-n) := by
  rw [AddCircle.fourierCoeff, AddCircle.fourierCoeff, ← integral_neg_eq_self]
  congr 1
  funext x
  simp only [AddCircle.fourier_apply, smul_neg, neg_smul, neg_neg]

/-- Translating a circle function by `θ` multiplies its `n`-th Fourier coefficient by
`fourier n θ`. -/
theorem fourierCoeff_comp_add_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : AddCircle T → E) (θ : AddCircle T) (n : ℤ) :
    AddCircle.fourierCoeff (fun x ↦ f (x + θ)) n =
        AddCircle.fourier n θ • AddCircle.fourierCoeff f n := by
  rw [AddCircle.fourierCoeff, AddCircle.fourierCoeff, ← integral_smul,
    ← integral_add_right_eq_self (fun x ↦ AddCircle.fourier n θ • AddCircle.fourier (-n) x • f x) θ]
  congr 1
  funext x
  rw [fourier_apply_add, smul_smul]
  congr 1
  linear_combination -AddCircle.fourier (-n) x * fourier_neg_mul_fourier n θ

/-- The Fourier mode `eₙ = fourierLp p n` is an eigenfunction of the rotation `x ↦ x + a` of the
circle, with eigenvalue `eₙ(a)`: `eₙ(x + a) = eₙ(a) eₙ(x)`. -/
@[simp]
theorem _root_.AddCircle.compMeasurePreserving_add_right_fourierLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : AddCircle T) (n : ℤ) :
    Lp.compMeasurePreserving (· + a) (measurePreserving_add_right haarAddCircle a)
      (AddCircle.fourierLp p n) = AddCircle.fourier n a • AddCircle.fourierLp p n := by
  refine Lp.ext_iff.2 ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving (AddCircle.fourierLp p n)
      (measurePreserving_add_right haarAddCircle a),
    (measurePreserving_add_right haarAddCircle a).quasiMeasurePreserving.ae_eq_comp
      (AddCircle.coeFn_fourierLp p n),
    Lp.coeFn_smul (AddCircle.fourier n a : ℂ) (AddCircle.fourierLp p n),
    AddCircle.coeFn_fourierLp (T := T) p n] with
    x h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₁ h₂
  rw [h₁, h₂, h₃, Pi.smul_apply, h₄, smul_eq_mul, fourier_apply_add, mul_comm]

/-- The Fourier coefficients of a difference of integrable functions. -/
theorem fourierCoeff_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : AddCircle T → E} (hf : Integrable f haarAddCircle) (hg : Integrable g haarAddCircle)
    (n : ℤ) :
    AddCircle.fourierCoeff (fun x ↦ f x - g x) n =
        AddCircle.fourierCoeff f n - AddCircle.fourierCoeff g n := by
  have hfg : (fun x ↦ f x - g x) = f + (-1 : ℂ) • g := by
    ext
    simp [sub_eq_add_neg]
  rw [hfg, AddCircle.fourierCoeff_add hf (hg.smul (-1 : ℂ)), Pi.add_apply,
      AddCircle.fourierCoeff_const_smul]
  simp [sub_eq_add_neg]

/-- The Fourier coefficients of a function that is not integrable on the circle all vanish. -/
theorem fourierCoeff_eq_zero_of_not_integrable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : AddCircle T → E} (hf : ¬Integrable f haarAddCircle) :
    AddCircle.fourierCoeff f = 0 := by
  ext n
  refine integral_undef fun h ↦ hf ?_
  refine (h.fourier_smul n).congr (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [smul_smul, ← AddCircle.fourier_add, add_neg_cancel, AddCircle.fourier_zero, one_smul]

/-- Every Fourier coefficient of a function on the circle is bounded by its `L¹` norm. -/
theorem eNorm_fourierCoeff_le_eLpNorm_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : AddCircle T → E) (n : ℤ) : ‖AddCircle.fourierCoeff f n‖ₑ ≤ eLpNorm f 1 haarAddCircle := by
  by_cases hf : Integrable f haarAddCircle
  swap
  · simp [fourierCoeff_eq_zero_of_not_integrable hf]
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun t ↦ ?_)
  rw [eNorm_fourier_smul]

/-- Each Fourier mode reconstructed from a coefficient is bounded in `Lᵖ` by the
original function, for `1 ≤ p`, with respect to normalized Haar measure. -/
theorem eLpNorm_fourier_smul_fourierCoeff_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {p : ℝ≥0∞} (hp : 1 ≤ p) (f : AddCircle T → E) (n : ℤ) :
    eLpNorm (fun x : AddCircle T ↦ AddCircle.fourier n x • AddCircle.fourierCoeff f n)
        p haarAddCircle ≤ eLpNorm f p haarAddCircle := by
  have hc := (eNorm_fourierCoeff_le_eLpNorm_one f n).trans
    (eLpNorm_le_eLpNorm_of_exponent_le hp)
  simpa only [Pi.smul_def, measure_univ, ENNReal.one_rpow,
    ENNReal.smul_def, smul_eq_mul, mul_one] using
    eLpNorm_le_of_ae_eNorm_bound (p := p) (μ := (haarAddCircle : Measure (AddCircle T)))
      (f := fun x : AddCircle T ↦ AddCircle.fourier n x • AddCircle.fourierCoeff f n)
      ((AddCircle.fourier n).continuous.smul continuous_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ (eNorm_fourier_smul n x _).le.trans hc)

/-- **The `ℓ^∞` bound for Fourier coefficients**: `‖f̂‖_{ℓ^∞} ≤ ‖f‖_{L¹}` on the circle. -/
theorem eLpNorm_fourierCoeff_top_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : AddCircle T → E) :
    eLpNorm (AddCircle.fourierCoeff f) ∞ Measure.count ≤ eLpNorm f 1 haarAddCircle := by
  rw [eLpNorm_count_top]
  exact iSup_le (eNorm_fourierCoeff_le_eLpNorm_one f)

/-- The Fourier coefficients of the trigonometric polynomial `∑_{n ∈ s} c n e_n` are `c n` for
`n ∈ s` and `0` elsewhere: the finite form of `fourierCoeff_tsum_fourier_smul`. -/
theorem fourierCoeff_sum_fourier_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (s : Finset ℤ) (c : ℤ → E) :
    AddCircle.fourierCoeff (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) =
      (s : Set ℤ).indicator c := by
  have hsum : Summable fun n ↦ ‖(s : Set ℤ).indicator c n‖ :=
    summable_of_ne_finset_zero (s := s) fun n hn ↦ by simp [hn]
  rw [← AddCircle.fourierCoeff_tsum_fourier_smul (T := T) hsum]
  congr 1
  ext x
  rw [tsum_eq_sum (s := s) fun n hn ↦ by simp [hn]]
  exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]

/-- A trigonometric polynomial is bounded by the `ℓ¹` norm of its coefficients:
`‖∑_{n ∈ s} c n e_n‖_{L^∞} ≤ ‖c‖_{ℓ¹}`. -/
theorem eLpNorm_sum_fourier_smul_top_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ℤ) (c : ℤ → E) :
    eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) ∞ haarAddCircle ≤
      eLpNorm c 1 Measure.count := by
  rw [eLpNorm_exponent_top (continuous_sum_fourier_smul s c).aestronglyMeasurable,
    eLpNorm_count_eq_tsum one_ne_zero ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, div_one]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ ?_)
  refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ ?_).trans (sum_le_tsum s))
  rw [eNorm_fourier_smul]

/-- Twisting by the monomial `fourier k` and conjugating reflects the Fourier coefficients about
`k / 2`: the `n`-th coefficient of `fourier k x * conj (g x)` is the conjugate of the `(k - n)`-th
coefficient of `g`. -/
theorem fourierCoeff_fourier_mul_conj (g : AddCircle T → ℂ) (k n : ℤ) :
    AddCircle.fourierCoeff (fun x ↦ AddCircle.fourier k x * starRingEnd ℂ (g x)) n =
      starRingEnd ℂ (AddCircle.fourierCoeff g (k - n)) := by
  rw [AddCircle.fourierCoeff, AddCircle.fourierCoeff, ← integral_conj]
  congr 1
  funext x
  rw [smul_eq_mul, smul_eq_mul, map_mul, ← AddCircle.fourier_neg, ← mul_assoc,
      ← AddCircle.fourier_add, neg_neg,
    neg_add_eq_sub]

/-- Fourier coefficients commute with continuous linear maps: the coefficients of `x ↦ φ (f x)`
are the images under `φ` of those of an integrable `f`. -/
theorem _root_.ContinuousLinearMap.fourierCoeff_comp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (φ : E →L[ℂ] F) {f : AddCircle T → E} (hf : Integrable f haarAddCircle)
    (n : ℤ) :
    AddCircle.fourierCoeff (fun x ↦ φ (f x)) n = φ (AddCircle.fourierCoeff f n) := by
  simp only [AddCircle.fourierCoeff, ← φ.integral_comp_comm (hf.fourier_smul (-n)), map_smul]

/-- Fourier coefficients commute with `ContinuousLinearMap.compLpL` on `Lᵖ` (`1 ≤ p ≤ ∞`). -/
theorem _root_.ContinuousLinearMap.fourierCoeff_compLpL {p : ℝ≥0∞} [Fact (1 ≤ p)] {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] (φ : E →L[ℂ] F) (f : Lp E p (haarAddCircle (T := T)))
    (n : ℤ) : AddCircle.fourierCoeff (φ.compLpL p (haarAddCircle (T := T)) f) n =
        φ (AddCircle.fourierCoeff f n) := by
  rw [AddCircle.fourierCoeff_congr_ae (φ.coeFn_compLpL f),
    φ.fourierCoeff_comp ((Lp.memLp f).integrable Fact.out) n]

/-- The `i`-th coordinate of the `n`-th Fourier coefficient of an integrable `PiLp`-valued function
on `AddCircle T` is the `n`-th Fourier coefficient of its `i`-th coordinate. -/
theorem _root_.MeasureTheory.Integrable.fourierCoeff_piLp_apply {ι : Type*} [Fintype ι] {q : ℝ≥0∞}
    [Fact (1 ≤ q)] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)] {f : AddCircle T → PiLp q E}
    (hf : Integrable f (haarAddCircle (T := T))) (n : ℤ) (i : ι) :
    AddCircle.fourierCoeff f n i = AddCircle.fourierCoeff (fun x ↦ f x i) n := by
  simpa only [PiLp.proj_apply] using ((PiLp.proj (𝕜 := ℂ) q E i).fourierCoeff_comp hf n).symm

/-- The `i`-th coordinate of the `n`-th Fourier coefficient of a `PiLp`-valued `Lᵖ` function on
`AddCircle T` (`1 ≤ p ≤ ∞`) is the `n`-th Fourier coefficient of its `i`-th coordinate under
`MeasureTheory.Lp.piLpEquiv`. -/
theorem _root_.MeasureTheory.Lp.fourierCoeff_piLp_apply {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)] (f : Lp (PiLp p E) p (haarAddCircle (T := T))) (n : ℤ) (i : ι) :
    AddCircle.fourierCoeff f n i =
        AddCircle.fourierCoeff (Lp.piLpEquiv p ℂ E (haarAddCircle (T := T)) f i) n := by
  rw [Lp.piLpEquiv_apply_eq_compLpL, (PiLp.proj (𝕜 := ℂ) p E i).fourierCoeff_compLpL f n,
    PiLp.proj_apply]

/-- Pulling back an `Lᵖ` function by circle reflection reverses its Fourier indices. -/
theorem _root_.MeasureTheory.Lp.fourierCoeff_compMeasurePreserving_neg {p : ℝ≥0∞}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : Lp E p (haarAddCircle (T := T))) (n : ℤ) :
    AddCircle.fourierCoeff (Lp.compMeasurePreserving (fun x ↦ -x)
      (Measure.measurePreserving_neg haarAddCircle) f) n = AddCircle.fourierCoeff f (-n) := by
  rw [AddCircle.fourierCoeff_congr_ae (Lp.coeFn_compMeasurePreserving f _)]
  exact fourierCoeff_comp_neg f n

/-- Convolving a continuous map `f : AddCircle T → E` against a continuous `R : AddCircle T → 𝕜`
gives an integrable integrand with respect to `haarAddCircle`. -/
theorem _root_.Continuous.integrable_smul_sub_haarAddCircle {𝕜 E : Type*} [TopologicalSpace 𝕜]
    [NormedAddCommGroup E] [SMul 𝕜 E] [ContinuousSMul 𝕜 E] {R : AddCircle T → 𝕜}
    (hR : Continuous R) {f : AddCircle T → E} (hf : Continuous f) (x : AddCircle T) :
    Integrable (fun u : AddCircle T ↦ R u • f (x - u)) haarAddCircle :=
  (hR.smul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    (.of_compactSpace _)

omit [Fact (0 < T)] in
/-- For continuous `T`-periodic `p`, `y ↦ fourier m y • hp.lift y` is interval integrable. -/
theorem _root_.Function.Periodic.intervalIntegrable_fourier_smul_lift {E : Type*}
    [NormedAddCommGroup E] [SMul ℂ E] [ContinuousSMul ℂ E] {p : ℝ → E}
    (hp : Function.Periodic p T) (hp_cont : Continuous p) (m : ℤ)
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] (a b : ℝ) :
    IntervalIntegrable (fun y : ℝ ↦ @AddCircle.fourier T m y • hp.lift y) μ a b :=
  have hl : Continuous hp.lift := continuous_coinduced_dom.2 hp_cont
  (((@AddCircle.fourier T m).continuous.comp continuous_quotient_mk').smul
    (hl.comp continuous_quotient_mk')).intervalIntegrable a b

/-- Convolving `x ↦ L (f x)` against a continuous kernel `R` commutes with `L`. -/
theorem _root_.ContinuousLinearMap.integral_smul_sub_haarAddCircle_comp {𝕜 E F : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[𝕜] F) {R : AddCircle T → 𝕜} (hR : Continuous R) {f : AddCircle T → E}
    (hf : Continuous f) (x : AddCircle T) :
    ∫ u : AddCircle T, R u • L (f (x - u)) ∂haarAddCircle =
      L (∫ u : AddCircle T, R u • f (x - u) ∂haarAddCircle) := by
  simpa only [map_smul] using L.integral_comp_comm (hR.integrable_smul_sub_haarAddCircle hf x)

/-- Convolving `f : AddCircle T → E` against `fourier m` yields `fourier m x • fourierCoeff f m`. -/
theorem integral_fourier_smul_sub_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℤ) (f : AddCircle T → E) (x : AddCircle T) :
    ∫ u : AddCircle T, AddCircle.fourier m u • f (x - u) ∂haarAddCircle =
      AddCircle.fourier m x • AddCircle.fourierCoeff f m := by
  rw [← integral_sub_left_eq_self (fun u ↦ AddCircle.fourier m u • f (x - u)) haarAddCircle x,
      AddCircle.fourierCoeff]
  simp_rw [sub_sub_cancel, fourier_apply_sub, mul_smul, integral_smul]

/-- **Uniform convolution approximation by continuous kernels.** Every continuous Banach-valued map
`f : AddCircle T → E` is uniformly approximated by convolving against `K : C(AddCircle T, ℂ)`. -/
theorem _root_.Continuous.exists_continuousMap_integral_smul_sub_lt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : AddCircle T → E}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) : ∃ K : C(AddCircle T, ℂ),
      ∀ x : AddCircle T, ‖(∫ u : AddCircle T, K u • f (x - u) ∂haarAddCircle) - f x‖ < ε := by
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hf) (ε / 2) (half_pos hε)
  let tent : AddCircle T → ℝ := fun u ↦ max 0 (1 - ‖u‖ / η)
  have htent : Continuous tent := by fun_prop
  let c : ℝ := ∫ u, tent u ∂haarAddCircle
  have hc : 0 < c := integral_pos_of_integrable_nonneg_ne_zero htent
    (htent.integrable_of_hasCompactSupport (.of_compactSpace _)) (fun _ ↦ le_max_left _ _)
    (by simp [tent] : tent 0 ≠ 0)
  let k : AddCircle T → ℝ := fun u ↦ c⁻¹ * tent u
  have hsupp : Function.support k ⊆ Metric.ball 0 η := fun u hu ↦ by
    rw [Metric.mem_ball, dist_zero_right]; by_contra h
    exact hu (by simp [k, tent, max_eq_left (sub_nonpos.2 ((one_le_div hη).2 (not_lt.1 h)))])
  refine ⟨⟨fun u ↦ (k u : ℂ), by fun_prop⟩, fun x ↦ ?_⟩
  have hconv := MeasureTheory.dist_convolution_le (μ := haarAddCircle) (x₀ := x) (z₀ := f x)
    (half_pos hε).le hsupp (fun _ ↦ mul_nonneg (inv_nonneg.2 hc.le) (le_max_left _ _))
    (by rw [integral_const_mul, inv_mul_cancel₀ hc.ne']) hf.aestronglyMeasurable
    fun y hy ↦ (huc (Metric.mem_ball.1 hy)).le
  rw [MeasureTheory.convolution_def, dist_eq_norm] at hconv
  simpa [Complex.coe_smul] using hconv.trans_lt (half_lt_self hε)

/-- **Uniform convolution approximation by scalar trigonometric polynomials.** Every continuous
Banach-valued map `f : AddCircle T → E` is uniformly approximated by convolving against
`Q ∈ Submodule.span ℂ (Set.range fourier)`. -/
theorem _root_.Continuous.exists_mem_span_fourier_integral_smul_sub_lt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : AddCircle T → E}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q ∈ Submodule.span ℂ (Set.range (AddCircle.fourier (T := T))),
      ∀ x : AddCircle T, ‖(∫ u : AddCircle T, Q u • f (x - u) ∂haarAddCircle) - f x‖ < ε := by
  obtain ⟨K, hconvK⟩ := hf.exists_continuousMap_integral_smul_sub_lt (half_pos hε)
  obtain ⟨M, hM, hfb⟩ := (isCompact_univ.image hf).isBounded.exists_pos_norm_le
  have hdense : K ∈ (Submodule.span ℂ
      (Set.range (AddCircle.fourier (T := T)))).topologicalClosure := by
    rw [AddCircle.span_fourier_closure_eq_top]; trivial
  obtain ⟨Q, hQmem, hQK⟩ :=
    Metric.mem_closure_iff.1 hdense (ε / (2 * M)) (div_pos hε (by positivity))
  rw [dist_comm, dist_eq_norm] at hQK
  refine ⟨Q, hQmem, fun x ↦ (norm_sub_le_norm_sub_add_norm_sub _
    (∫ u, K u • f (x - u) ∂haarAddCircle) _).trans_lt ?_⟩
  rw [← integral_sub (Q.continuous.integrable_smul_sub_haarAddCircle hf x)
    (K.continuous.integrable_smul_sub_haarAddCircle hf x)]
  have hdiff : ‖∫ u, (Q u • f (x - u) - K u • f (x - u)) ∂haarAddCircle‖ < ε / 2 :=
    (norm_integral_le_of_norm_le_const (.of_forall fun u ↦ by
      rw [← sub_smul, norm_smul]
      exact mul_le_mul ((Q - K).norm_coe_le_norm u)
        (hfb _ (Set.mem_image_of_mem _ (Set.mem_univ _))) (norm_nonneg _) (norm_nonneg _))).trans_lt
      (by rw [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one]
          exact (mul_lt_mul_of_pos_right hQK hM).trans_eq (by field_simp))
  linarith [hconvK x]

/-- The `Lp` class of a Fourier monomial has modulus one almost everywhere. -/
theorem ae_norm_fourierLp_eq_one (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℤ) :
    ∀ᵐ x ∂haarAddCircle (T := T), ‖AddCircle.fourierLp (T := T) p n x‖ = 1 := by
  filter_upwards [AddCircle.coeFn_fourierLp (T := T) p n] with x hx
  rw [hx]
  exact Circle.norm_coe _

/-- Every `Lp` Fourier monomial on `AddCircle T` (`1 ≤ p`) has `Lp` norm `1` with respect to
normalized Haar measure. -/
@[simp]
theorem norm_fourierLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℤ) :
    ‖AddCircle.fourierLp (T := T) p n‖ = 1 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hae : (fun x => ‖AddCircle.fourierLp (T := T) p n x‖) =ᵐ[haarAddCircle (T := T)]
      fun x => ‖Lp.const p (haarAddCircle (T := T)) (1 : ℂ) x‖ := by
    filter_upwards [ae_norm_fourierLp_eq_one (T := T) p n,
      Lp.coeFn_const p (haarAddCircle (T := T)) (1 : ℂ)] with x hx h1
    rw [hx, h1, Function.const_apply, norm_one]
  rw [Lp.norm_def,
    eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) hae,
    ← Lp.norm_def, Lp.norm_const p (haarAddCircle (T := T)) (1 : ℂ) hp0]
  simp

/-- Multiplying an `Lᵖ` function by the bounded Fourier monomial `e_n` multiplies it pointwise
by `fourier n`, almost everywhere. -/
theorem coeFn_fourierLp_smul {p : ℝ≥0∞} (n : ℤ)
    (f : Lp ℂ p (haarAddCircle (T := T))) :
    ⇑(AddCircle.fourierLp (T := T) ∞ n • f : Lp ℂ p (haarAddCircle (T := T))) =ᵐ[haarAddCircle]
      fun x ↦ AddCircle.fourier n x * f x := by
  filter_upwards [Lp.coeFn_lpSMul (r := p) (AddCircle.fourierLp (T := T) ∞ n) f,
    AddCircle.coeFn_fourierLp (T := T) ∞ n] with x h hn
  rw [h, Pi.smul_apply', hn, smul_eq_mul]

/-- Multiplying the `Lᵖ` Fourier monomial `fourierLp p n` by the bounded monomial `fourierLp ∞ m`
gives `fourierLp p (m + n)`. -/
theorem fourierLp_smul_fourierLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (m n : ℤ) :
    (AddCircle.fourierLp (T := T) ∞ m • AddCircle.fourierLp (T := T) p n : Lp ℂ p
        (haarAddCircle (T := T))) =
      AddCircle.fourierLp (T := T) p (m + n) := by
  apply Lp.ext
  filter_upwards [coeFn_fourierLp_smul m (AddCircle.fourierLp (T := T) p n),
    AddCircle.coeFn_fourierLp (T := T) p n,
        AddCircle.coeFn_fourierLp (T := T) p (m + n)] with x hx hn hmn
  rw [hx, hn, hmn, AddCircle.fourier_add]

/-- Multiplying the `L²` Fourier mode `e_n` by the bounded monomial `e_m` gives `e_(m+n)`. -/
theorem fourierLp_smul_fourierBasis (m n : ℤ) :
    (AddCircle.fourierLp (T := T) ∞ m • AddCircle.fourierBasis (T := T) n : Lp ℂ 2
        (haarAddCircle (T := T))) =
      AddCircle.fourierBasis (T := T) (m + n) := by
  apply Lp.ext
  filter_upwards [coeFn_fourierLp_smul m (AddCircle.fourierBasis (T := T) n),
    AddCircle.coeFn_fourierLp (T := T) 2 n,
        AddCircle.coeFn_fourierLp (T := T) 2 (m + n)] with x hx hn hmn
  rw [hx, AddCircle.coe_fourierBasis, hn, hmn, AddCircle.fourier_add]

/-- Multiplying an `Lᵖ` function successively by the Fourier monomials `e_n` and `e_m` is
multiplying it by `e_(m + n)`. -/
theorem fourierLp_smul_fourierLp_smul {p : ℝ≥0∞} (m n : ℤ)
    (f : Lp ℂ p (haarAddCircle (T := T))) :
    (AddCircle.fourierLp (T := T) ∞ m • (AddCircle.fourierLp (T := T) ∞ n • f) :
        Lp ℂ p (haarAddCircle (T := T))) = AddCircle.fourierLp (T := T) ∞ (m + n) • f := by
  apply Lp.ext
  filter_upwards [coeFn_fourierLp_smul m (AddCircle.fourierLp (T := T) ∞ n • f),
    coeFn_fourierLp_smul n f, coeFn_fourierLp_smul (m + n) f] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, AddCircle.fourier_add, mul_assoc]

/-- Multiplying an `Lᵖ` function by the bounded Fourier monomial `e_0 = 1` leaves it unchanged. -/
@[simp]
theorem fourierLp_zero_smul {p : ℝ≥0∞} (f : Lp ℂ p (haarAddCircle (T := T))) :
    (AddCircle.fourierLp (T := T) ∞ 0 • f : Lp ℂ p (haarAddCircle (T := T))) = f := by
  apply Lp.ext
  filter_upwards [coeFn_fourierLp_smul 0 f] with x hx
  rw [hx, AddCircle.fourier_zero, one_mul]

/-- The complex conjugate of the `Lᵖ` Fourier monomial `e_n` is `e_(-n)`. -/
@[simp]
theorem star_fourierLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℤ) :
    star (AddCircle.fourierLp (T := T) p n) = AddCircle.fourierLp (T := T) p (-n) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (AddCircle.fourierLp (T := T) p n),
      AddCircle.coeFn_fourierLp (T := T) p n,
    AddCircle.coeFn_fourierLp (T := T) p (-n)] with x h hn hneg
  rw [h, Pi.star_apply, hn, hneg, AddCircle.fourier_neg, RCLike.star_def]

/-- Multiplying an `Lᵖ` function by the bounded Fourier monomial `e_n` shifts its Fourier
coefficients by `n`.

Not a `simp` lemma: `simp` tries `SetLike.val_smul` on the product, whose search for an `SMul`
of `L^∞` on almost-everywhere-equal functions times out in large environments. -/
theorem fourierCoeff_fourierLp_smul {p : ℝ≥0∞} (n : ℤ) (f : Lp ℂ p (haarAddCircle (T := T)))
    (m : ℤ) :
    AddCircle.fourierCoeff (AddCircle.fourierLp (T := T) ∞ n • f : Lp ℂ p
        (haarAddCircle (T := T))) m =
      AddCircle.fourierCoeff f (m - n) := by
  rw [AddCircle.fourierCoeff_congr_ae (coeFn_fourierLp_smul n f), AddCircle.fourierCoeff,
      AddCircle.fourierCoeff]
  congr 1
  funext x
  rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← AddCircle.fourier_add]
  congr 3
  ring

/-- Multiplying an `L²` Fourier mode `e_m` by an essentially bounded function `a` shifts the
Fourier coefficients of `a` by `m`. -/
theorem fourierCoeff_smul_fourierBasis (a : Lp ℂ ∞ (haarAddCircle (T := T))) (m n : ℤ) :
    AddCircle.fourierCoeff (a • AddCircle.fourierBasis (T := T) m : Lp ℂ 2
        (haarAddCircle (T := T))) n =
      AddCircle.fourierCoeff a (n - m) := by
  have hae : (a • AddCircle.fourierBasis (T := T) m : Lp ℂ 2 (haarAddCircle (T := T)))
      =ᵐ[haarAddCircle]
      (AddCircle.fourierLp (T := T) ∞ m • a : Lp ℂ ∞ (haarAddCircle (T := T))) := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) a (AddCircle.fourierBasis (T := T) m),
      AddCircle.coeFn_fourierLp (T := T) 2 m, coeFn_fourierLp_smul m a] with x hx hm hma
    rw [hx, Pi.smul_apply', AddCircle.coe_fourierBasis, hm, hma, smul_eq_mul, mul_comm]
  rw [AddCircle.fourierCoeff_congr_ae hae, fourierCoeff_fourierLp_smul]

/-- Pairing an absolutely convergent Fourier series with an integrable function equals
its coefficient pairing with the reflected Fourier coefficients of that function. -/
theorem _root_.Summable.integral_tsum_fourier_mul {b : ℤ → ℂ}
    (hb : Summable (fun n ↦ ‖b n‖)) {g : AddCircle T → ℂ}
    (hg : Integrable g haarAddCircle) :
    (∫ x : AddCircle T, (∑' n, b n * AddCircle.fourier n x) * g x ∂haarAddCircle) =
      ∑' n, b n * AddCircle.fourierCoeff g (-n) := by
  have hF (n : ℤ) : Integrable
      (fun x : AddCircle T ↦ (b n * AddCircle.fourier n x) * g x) haarAddCircle := by
    simpa only [mul_comm] using hg.mul_continuous_of_compactSpace
      (show Continuous (fun x : AddCircle T ↦ b n * AddCircle.fourier n x) by fun_prop)
  have hnorm : Summable (fun n : ℤ ↦ ∫ x : AddCircle T,
      ‖(b n * AddCircle.fourier n x) * g x‖ ∂haarAddCircle) := by
    simpa only [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one,
      integral_const_mul] using hb.mul_right (∫ x, ‖g x‖ ∂haarAddCircle)
  simp_rw [← tsum_mul_right]
  rw [← integral_tsum_of_summable_integral_norm hF hnorm]
  apply tsum_congr
  intro n
  rw [AddCircle.fourierCoeff, neg_neg, ← integral_const_mul]
  congr 1
  funext x
  simp only [smul_eq_mul, mul_assoc]

/-- In a complex normed star module with continuous `star`, the Fourier coefficients of
`x ↦ star (f x)` are `star` of the reflected Fourier coefficients of `f`. -/
theorem fourierCoeff_star {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [StarAddMonoid E] [ContinuousStar E] [StarModule ℂ E] (f : AddCircle T → E) (n : ℤ) :
    AddCircle.fourierCoeff (fun x ↦ star (f x)) n = star (AddCircle.fourierCoeff f (-n)) := by
  rw [AddCircle.fourierCoeff, AddCircle.fourierCoeff, ← integral_star]
  congr 1; funext x
  rw [neg_neg, star_smul, AddCircle.fourier_neg, RCLike.star_def]

/-- In a normed complex star module, the Fourier coefficients of `star f` are `star` of the
reflected Fourier coefficients of `f`. -/
@[simp]
theorem _root_.MeasureTheory.Lp.fourierCoeff_star {p : ℝ≥0∞} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [StarAddMonoid E] [NormedStarGroup E]
    [StarModule ℂ E] (f : Lp E p (haarAddCircle (T := T))) (n : ℤ) :
    AddCircle.fourierCoeff (star f : Lp E p (haarAddCircle (T := T))) n =
      star (AddCircle.fourierCoeff f (-n)) :=
  (congrFun (AddCircle.fourierCoeff_congr_ae (Lp.coeFn_star f)) n).trans
      (TauCeti.fourierCoeff_star f n)

/-- The Fourier coefficients of the `Lᵖ` monomial `e_n` are those of the continuous monomial
`e_n`: `1` at `n` and `0` elsewhere. -/
theorem fourierCoeff_fourierLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (n k : ℤ) :
    AddCircle.fourierCoeff (AddCircle.fourierLp (T := T) p n) k = if k = n then 1 else 0 := by
  rw [AddCircle.fourierCoeff_congr_ae (AddCircle.coeFn_fourierLp p n),
      AddCircle.fourierCoeff_fourier, Pi.single_apply]

noncomputable section VectorLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The `n`-th vector-valued Fourier mode, as a bounded map from the fibre to `Lᵖ`. -/
def fourierModeLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℤ) :
    E →L[ℂ] Lp E p (haarAddCircle (T := T)) :=
  ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] E →L[ℂ] E).flip.compLpL₂
    p haarAddCircle).flip (AddCircle.fourierLp p n)

/-- A vector-valued Fourier mode is the scalar mode tensored with its amplitude. -/
theorem fourierModeLp_apply (n : ℤ) (x : E) :
    fourierModeLp (T := T) p n x =
      (ContinuousLinearMap.toSpanSingleton ℂ x).compLp (AddCircle.fourierLp p n) := by
  rw [fourierModeLp, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compLpL₂_apply_apply, ContinuousLinearMap.lsmul_flip_apply]

/-- The representative of a vector-valued Fourier mode. -/
theorem coeFn_fourierModeLp (n : ℤ) (x : E) :
    (fourierModeLp p n x : AddCircle T → E) =ᵐ[haarAddCircle]
      fun t ↦ AddCircle.fourier n t • x := by
  rw [fourierModeLp_apply]
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ x).coeFn_compLp
    (AddCircle.fourierLp (T := T) p n), AddCircle.coeFn_fourierLp (T := T) p n]
    with t ht hn
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, hn] using ht

/-- The scalar Fourier mode of amplitude `c` is the multiple `c • e_n` of the `Lᵖ` monomial. -/
theorem fourierModeLp_eq_smul_fourierLp (n : ℤ) (c : ℂ) :
    fourierModeLp (T := T) p n c = c • AddCircle.fourierLp p n := by
  simpa only [fourierModeLp_apply, ContinuousLinearMap.id_compLpL,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.compLpL_apply] using
    ContinuousLinearMap.compLpL_toSpanSingleton (ContinuousLinearMap.id ℂ ℂ) c
      (AddCircle.fourierLp (T := T) p n)

/-- The representative of a finite sum of vector-valued Fourier modes, indexed by any type and
possibly with repeated frequencies. -/
theorem coeFn_sum_fourierModeLp {ι : Type*} (s : Finset ι) (n : ι → ℤ) (c : ι → E) :
    (∑ b ∈ s, fourierModeLp p (n b) (c b) : Lp E p (haarAddCircle (T := T))) =ᵐ[haarAddCircle]
      fun t ↦ ∑ b ∈ s, AddCircle.fourier (n b) t • c b := by
  filter_upwards [Lp.coeFn_finsetSum s (fun b ↦ fourierModeLp p (n b) (c b)),
    s.eventually_all.mpr fun b _ ↦ coeFn_fourierModeLp (p := p) (n b) (c b)] with t ht hm
  rw [ht, Finset.sum_apply]
  exact Finset.sum_congr rfl hm

/-- A Fourier mode has the norm of its amplitude, at every exponent at least one. -/
@[simp]
theorem norm_fourierModeLp (n : ℤ) (x : E) :
    ‖fourierModeLp (T := T) p n x‖ = ‖x‖ := by
  rw [fourierModeLp_apply, Lp.norm_toSpanSingleton_compLp, norm_fourierLp, one_mul]

/-- Vector-valued Fourier modes span a dense subspace of Bochner `Lᵖ` for finite `p`. -/
theorem dense_span_fourierModeLp (hp : p ≠ ∞) :
    Dense (↑(Submodule.span ℂ {f : Lp E p (haarAddCircle (T := T)) |
      ∃ (n : ℤ) (x : E), fourierModeLp p n x = f}) :
        Set (Lp E p (haarAddCircle (T := T)))) := by
  let S := Submodule.span ℂ {f : Lp E p (haarAddCircle (T := T)) |
    ∃ (n : ℤ) (x : E), fourierModeLp p n x = f}
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  apply top_unique
  rw [← Lp.topologicalClosure_span_compLp_toSpanSingleton_eq_top
    (𝕜 := ℂ) (E := E) (μ := haarAddCircle (T := T)) hp]
  apply Submodule.topologicalClosure_minimal
  · refine Submodule.span_le.mpr ?_
    rintro f ⟨φ, x, rfl⟩
    let J := (ContinuousLinearMap.toSpanSingleton ℂ x).compLpL p (haarAddCircle (T := T))
    have hd := Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (AddCircle.span_fourierLp_closure_eq_top (T := T) hp)
    have hmem : ∀ ψ, J ψ ∈ S.topologicalClosure := by
      refine hd.induction ?_ (S.isClosed_topologicalClosure.preimage J.continuous)
      intro ψ hψ
      exact (Submodule.image_span_subset J.toLinearMap _ S.topologicalClosure).2
        (by
          rintro ψ ⟨n, rfl⟩
          refine S.le_topologicalClosure (Submodule.subset_span ⟨n, x, ?_⟩)
          simpa only [J, ContinuousLinearMap.coe_coe, ContinuousLinearMap.compLpL_apply] using
            (fourierModeLp_apply (T := T) (p := p) n x)) ⟨ψ, hψ, rfl⟩
    exact hmem φ
  · exact S.isClosed_topologicalClosure

/-- The span of vector-valued Fourier modes is the supremum of the individual mode ranges. -/
theorem span_fourierModeLp_eq_iSup_range :
    Submodule.span ℂ {f : Lp E p (haarAddCircle (T := T)) |
      ∃ (n : ℤ) (x : E), fourierModeLp p n x = f} =
      ⨆ n, LinearMap.range (fourierModeLp (T := T) (E := E) p n).toLinearMap := by
  rw [Submodule.iSup_eq_span]
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, SetLike.mem_coe, LinearMap.mem_range,
    ContinuousLinearMap.coe_coe]

/-- A vector-valued Fourier polynomial is a finite sum with one amplitude per frequency. -/
theorem _root_.MeasureTheory.Lp.mem_span_fourierModeLp_iff (f : Lp E p (haarAddCircle (T := T))) :
    f ∈ Submodule.span ℂ {g : Lp E p (haarAddCircle (T := T)) |
      ∃ (n : ℤ) (x : E), fourierModeLp p n x = g} ↔
      ∃ (s : Finset ℤ) (c : ℤ → E), ∑ n ∈ s, fourierModeLp p n (c n) = f := by
  classical
  rw [span_fourierModeLp_eq_iSup_range]
  constructor
  · intro hf
    obtain ⟨c, hc, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ f).mp hf
    choose a ha using hc
    refine ⟨c.support, a, ?_⟩
    simpa only [Finsupp.sum, ← ha, ContinuousLinearMap.coe_coe] using hsum
  · rintro ⟨s, c, rfl⟩
    exact Submodule.sum_mem _ fun n _ ↦ Submodule.mem_iSup_of_mem n ⟨c n, rfl⟩

/-- For `1 ≤ p < ∞`, the norm of any bounded operator from circle `Lᵖ` is determined by
vector-valued Fourier polynomials, with the same bound and no completeness assumption. -/
theorem _root_.ContinuousLinearMap.norm_le_iff_fourierModeLp
    {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    (A : Lp E p (haarAddCircle (T := T)) →L[ℂ] F) (hp : p ≠ ∞) (C : ℝ≥0) :
    ‖A‖ ≤ C ↔ ∀ (s : Finset ℤ) (c : ℤ → E),
      ‖A (∑ n ∈ s, fourierModeLp p n (c n))‖ ≤
        C * ‖∑ n ∈ s, fourierModeLp (T := T) p n (c n)‖ := by
  constructor
  · intro h s c
    exact A.le_of_opNorm_le h _
  · intro h
    refine A.opNorm_le_bound C.coe_nonneg ?_
    refine (dense_span_fourierModeLp hp).induction ?_
      (isClosed_le (by fun_prop) (by fun_prop))
    intro f hf
    obtain ⟨s, c, rfl⟩ := (Lp.mem_span_fourierModeLp_iff f).mp hf
    exact h s c

variable [CompleteSpace E]

/-- The Bochner Fourier coefficient map on `Lᵖ` of the circle, with Banach fibre. -/
def fourierCoeffCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℤ) :
    Lp E p (haarAddCircle (T := T)) →L[ℂ] E :=
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] E →L[ℂ] E).flip.lpPairing
    haarAddCircle p p.conjExponent).flip (AddCircle.fourierLp p.conjExponent (-n))

@[simp]
theorem fourierCoeffCLM_apply (n : ℤ) (f : Lp E p (haarAddCircle (T := T))) :
    fourierCoeffCLM p n f = AddCircle.fourierCoeff f n := by
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  rw [fourierCoeffCLM, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lpPairing_eq_integral]
  exact integral_congr_ae ((AddCircle.coeFn_fourierLp p.conjExponent (-n)).mono
    fun t ht ↦ by simp only [ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.lsmul_apply, ht])

/-- Fourier coefficient maps have norm at most one for Haar probability measure. -/
theorem norm_fourierCoeffCLM_le (n : ℤ) :
    ‖fourierCoeffCLM (T := T) (E := E) p n‖ ≤ 1 :=
  (fourierCoeffCLM (T := T) (E := E) p n).opNorm_le_bound zero_le_one fun f ↦ by
    rw [fourierCoeffCLM_apply, one_mul, ← ENNReal.ofReal_le_ofReal_iff (norm_nonneg f),
      ofReal_norm, ofReal_norm, Lp.eNorm_def]
    exact (eNorm_fourierCoeff_le_eLpNorm_one f n).trans
      (eLpNorm_le_eLpNorm_of_exponent_le Fact.out)

/-- Fourier coefficients of a single vector-valued mode. -/
@[simp]
theorem fourierCoeff_fourierModeLp (k n : ℤ) (x : E) :
    AddCircle.fourierCoeff (fourierModeLp (T := T) p n x) k = if k = n then x else 0 := by
  rw [fourierModeLp_apply, ← ContinuousLinearMap.compLpL_apply,
    ContinuousLinearMap.fourierCoeff_compLpL, fourierCoeff_fourierLp]
  split <;> simp_all

end VectorLp

end TauCeti

namespace AddChar

/-- **Every continuous additive character of the circle is a Fourier monomial.** Continuity is the
only hypothesis: no unitarity is assumed, and none is needed. Together with
`TauCeti.fourierAddChar_injective` this identifies the continuous characters of `AddCircle T` with
`ℤ`, which is the content of `TauCeti.fourierPontryaginDualEquiv`. -/
theorem exists_fourierAddChar_eq (χ : AddChar (AddCircle T) ℂ) (hχ : Continuous χ) :
    ∃ n : ℤ, fourierAddChar n = χ := by
  have hFne : (⟨χ, hχ⟩ : C(AddCircle T, ℂ)) ≠ 0 := fun h => by
    simpa using DFunLike.congr_fun h (0 : AddCircle T)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∫ x : AddCircle T,
      AddCircle.fourier (-n) x * χ x ∂haarAddCircle ≠ 0 := by
    by_contra! hcon
    refine hFne ((ContinuousMap.eq_zero_iff_forall_fourierCoeff_eq_zero _).2 fun n => ?_)
    simpa only [AddCircle.fourierCoeff, ContinuousMap.coe_mk, smul_eq_mul] using hcon n
  refine ⟨n, AddChar.ext _ _ fun y => ?_⟩
  have hfactor : (∫ x : AddCircle T, AddCircle.fourier (-n) x * χ x ∂haarAddCircle)
      = (AddCircle.fourier (-n) y * χ y) * ∫ x : AddCircle T,
          AddCircle.fourier (-n) x * χ x ∂haarAddCircle :=
    calc (∫ x : AddCircle T, AddCircle.fourier (-n) x * χ x ∂haarAddCircle)
        = ∫ x : AddCircle T, AddCircle.fourier (-n) (x + y) * χ (x + y) ∂haarAddCircle :=
          (integral_add_right_eq_self _ y).symm
      _ = ∫ x : AddCircle T,
          (AddCircle.fourier (-n) y * χ y) * (AddCircle.fourier (-n) x * χ x) ∂haarAddCircle :=
          integral_congr_ae (Filter.Eventually.of_forall fun x => by
            simp only [← fourierAddChar_apply, AddChar.map_add_eq_mul]; ring)
      _ = (AddCircle.fourier (-n) y * χ y) * ∫ x : AddCircle T,
          AddCircle.fourier (-n) x * χ x ∂haarAddCircle :=
          integral_const_mul _ _
  have hone : AddCircle.fourier (-n) y * χ y = 1 :=
    mul_right_cancel₀ hn (by rw [one_mul]; exact hfactor.symm)
  exact mul_left_cancel₀ (fourier_apply_ne_zero (-n) y)
    ((fourier_neg_mul_fourier n y).trans hone.symm)

/-- The Fourier index of a continuous additive character of the circle is unique. -/
theorem existsUnique_fourierAddChar_eq (χ : AddChar (AddCircle T) ℂ) (hχ : Continuous χ) :
    ∃! n : ℤ, fourierAddChar n = χ := by
  obtain ⟨n, hn⟩ := exists_fourierAddChar_eq χ hχ
  exact ⟨n, hn, fun m hm =>
    fourierAddChar_injective (Fact.out (p := (0 < T))).ne' (hm.trans hn.symm)⟩

/-- **A continuous additive character of the circle takes values of modulus one.** No unitarity
hypothesis is needed anywhere above: continuity alone forces the character to be a Fourier
monomial, and `fourier n` is valued in the unit circle. -/
theorem norm_apply_eq_one_of_continuous (χ : AddChar (AddCircle T) ℂ) (hχ : Continuous χ)
    (x : AddCircle T) : ‖χ x‖ = 1 := by
  obtain ⟨n, rfl⟩ := exists_fourierAddChar_eq χ hχ
  rw [fourierAddChar_apply, AddCircle.fourier_apply]
  exact Circle.norm_coe _

end AddChar

namespace ContinuousMonoidHom

/-- A continuous character of the circle is a unique integer power. -/
theorem existsUnique_circle_eq_zpow (χ : Circle →ₜ* Circle) :
    ∃! n : ℤ, ∀ z : Circle, χ z = z ^ n := by
  let ψ : AddChar (AddCircle (1 : ℝ)) ℂ :=
    { toFun := fun x ↦ (χ (AddCircle.toCircle x) : ℂ)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y ↦ by simp [AddCircle.toCircle_add] }
  have hψ : Continuous ψ :=
    (continuous_induced_dom (f := ((↑) : Circle → ℂ))).comp
      (χ.continuous.comp AddCircle.continuous_toCircle)
  obtain ⟨n, hn⟩ := AddChar.exists_fourierAddChar_eq ψ hψ
  have hn' (z : Circle) : χ z = z ^ n := by
    obtain ⟨x, rfl⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective z
    apply Circle.ext
    simpa only [AddCircle.homeomorphCircle_apply, TauCeti.fourierAddChar_apply,
      AddCircle.fourier_apply, AddCircle.toCircle_zsmul, ψ, AddChar.coe_mk] using
      (DFunLike.congr_fun hn x).symm
  refine ⟨n, hn', fun m hm ↦ ?_⟩
  apply TauCeti.fourier_injective (T := (1 : ℝ)) one_ne_zero
  ext x
  simp only [AddCircle.fourier_apply, AddCircle.toCircle_zsmul]
  exact congrArg (fun z : Circle ↦ (z : ℂ)) ((hm _).symm.trans (hn' _))

/-- **Characters through a power map of the circle.** A continuous character `χ` of the circle
factors through the power map `z ↦ zⁿ` exactly when it is `z ↦ z^(n k)` for some integer `k`:
the characters of the target circle pull back to the characters whose exponent is divisible by
`n`. -/
theorem exists_eq_comp_id_pow_iff (χ : Circle →ₜ* Circle) (n : ℤ) :
    (∃ ψ : Circle →ₜ* Circle, χ = ψ.comp (ContinuousMonoidHom.id Circle ^ n)) ↔
      ∃ k : ℤ, ∀ z : Circle, χ z = z ^ (n * k) := by
  constructor
  · rintro ⟨ψ, rfl⟩
    obtain ⟨k, hk, -⟩ := existsUnique_circle_eq_zpow ψ
    exact ⟨k, fun z ↦ by simp [hk, zpow_mul]⟩
  · rintro ⟨k, hk⟩
    exact ⟨ContinuousMonoidHom.id Circle ^ k, ext fun z ↦ by simp [hk, zpow_mul]⟩

end ContinuousMonoidHom

namespace TauCeti

/-- **The Fourier monomials are the Pontryagin dual of the circle.** The map
`n ↦ fourierPontryaginDual n` is an isomorphism of groups from `Multiplicative ℤ` onto
`PontryaginDual (Multiplicative (AddCircle T))`, the group of continuous characters of the circle
group: it is a homomorphism because `fourier (m + n) = fourier m * fourier n`, injective by
`TauCeti.fourierPontryaginDual_injective`, and surjective by `AddChar.exists_fourierAddChar_eq`.

The multiplicative type tags are what make this a statement about groups: the dual multiplies
characters pointwise, and that multiplication corresponds to addition of Fourier indices. -/
noncomputable def fourierPontryaginDualEquiv :
    Multiplicative ℤ ≃* PontryaginDual (Multiplicative (AddCircle T)) :=
  MulEquiv.ofBijective
    ({ toFun := fun n => fourierPontryaginDual (Multiplicative.toAdd n)
       map_one' := PontryaginDual.ext fun _ => Circle.ext (by simp)
       map_mul' := fun m n => PontryaginDual.ext fun x => Circle.ext <| by
         -- the dual multiplies characters pointwise by definition, so this `change` only
         -- spells the right-hand side out; `fourier_add` then closes the goal through `simp`
         change ((fourierPontryaginDual (Multiplicative.toAdd (m * n)) x : Circle) : ℂ) =
           (fourierPontryaginDual (Multiplicative.toAdd m) x : ℂ) *
             (fourierPontryaginDual (Multiplicative.toAdd n) x : ℂ)
         simp } :
      Multiplicative ℤ →* PontryaginDual (Multiplicative (AddCircle T)))
    ⟨fun _ _ h => Multiplicative.toAdd.injective
        (fourierPontryaginDual_injective (Fact.out (p := (0 < T))).ne' h),
      fun ψ => by
        have hcoe : Continuous ((↑) : Circle → ℂ) := continuous_induced_dom
        have hcont : Continuous fun x : AddCircle T => (ψ (Multiplicative.ofAdd x) : ℂ) :=
          hcoe.comp (map_continuous ψ)
        obtain ⟨n, hn⟩ := AddChar.exists_fourierAddChar_eq
          { toFun := fun x : AddCircle T => (ψ (Multiplicative.ofAdd x) : ℂ)
            map_zero_eq_one' := by simp
            map_add_eq_mul' := fun x y => by rw [ofAdd_add, map_mul, Circle.coe_mul] } hcont
        exact ⟨Multiplicative.ofAdd n, PontryaginDual.ext fun x => Circle.ext (by
          simpa using DFunLike.congr_fun hn (Multiplicative.toAdd x))⟩⟩

@[simp]
theorem fourierPontryaginDualEquiv_apply (n : Multiplicative ℤ) :
    fourierPontryaginDualEquiv (T := T) n = fourierPontryaginDual (Multiplicative.toAdd n) := (rfl)

/-- The inverse of `TauCeti.fourierPontryaginDualEquiv` returns the Fourier index of a continuous
character: the monomial at that index is the character one started from. -/
@[simp]
theorem fourierPontryaginDualEquiv_apply_symm_apply
    (ψ : PontryaginDual (Multiplicative (AddCircle T))) :
    fourierPontryaginDual (Multiplicative.toAdd (fourierPontryaginDualEquiv.symm ψ)) = ψ :=
  fourierPontryaginDualEquiv.apply_symm_apply ψ

end TauCeti
