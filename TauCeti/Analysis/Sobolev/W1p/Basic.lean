/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Normed.Lp.ProdLp
public import TauCeti.MeasureTheory.Function.Lp.Exponent
import TauCeti.MeasureTheory.Function.Lp.Norm
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Sobolev.GraphStep.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# First-order weak Sobolev spaces

This file constructs the first-order, real-valued Sobolev space `W^{1,p}(Ω)` on an open subset
of a finite-dimensional real inner product space `E`. An element is an `Lᵖ` value-gradient jet
`(u, ∇u)` satisfying the distributional integration-by-parts pairing against test functions, and
this closed-subspace definition is identified with the weak Fréchet derivative predicate
`TauCeti.HasWeakFDerivOn`. The definitions do not assume finite dimension, but on an
infinite-dimensional `E` every compactly supported continuous function vanishes
(`HasCompactSupport.eq_zero_or_finiteDimensional`), so every test function is zero and every jet
is a member.

The quotient issue is handled at the definition boundary.  Both components of a jet are `Lp`
classes for `μ.restrict Ω`, and the weak relation is the one of the generic closed
weak-derivative graph `TauCeti.weakDerivStepSubmodule` over `Lᵖ(Ω)` with the identity base:
`TauCeti.w1pSubmodule` is its preimage under the continuous linear map that keeps the value and
reads the gradient as the field of functionals `⟪·, ∇u x⟫`.

Consequently the admissible jets form an intersection of kernels of continuous linear
functionals.  This makes `TauCeti.W1p` a closed subspace of the ambient Bochner `Lᵖ` space, and
hence complete when `E` is complete.
The theorem `TauCeti.mem_w1pSubmodule_iff_hasWeakFDerivOn` identifies this closed subspace
definition with the weak-derivative predicate, so the construction does not replace the
distributional condition by a merely formal closedness assumption.

The pointwise jet uses the Euclidean product norm on `ℝ × E`.  Thus at `p = 2` the inherited norm
is the usual Hilbert norm

`(‖u‖²₂ + ‖∇u‖²₂)¹⁄²`,

which is the space needed for energy methods in PDE.  No boundedness or
boundary regularity of `Ω` is used.

The ambient jet projections and component norm estimates only require `E` to be a real normed
space. The inner product is needed to interpret the gradient as a weak derivative.

## Main declarations

* `TauCeti.Sobolev1Jet`: the value-gradient fibre `ℝ × E` with its Euclidean product norm.
* `TauCeti.w1pSubmodule`: the closed subspace of jets annihilating every weak-derivative test.
* `TauCeti.W1p`: the corresponding normed space (complete when `E` is complete).
* `TauCeti.mem_w1pSubmodule_iff_hasWeakFDerivOn`: membership is exactly weak
  differentiability of the value component with the recorded gradient.
* `TauCeti.W1p.valueL` and `TauCeti.W1p.gradientL`: the two components as continuous linear
  projections from the Sobolev space, with `TauCeti.W1p.value_coe` and
  `TauCeti.W1p.gradient_coe` identifying them with the components of the ambient jet.
* `TauCeti.W1p.directionalGradientL`: the directional weak derivative `⟪v, ∇u⟫` as a continuous
  linear map to `Lᵖ`.
* `TauCeti.W1p.coe_ae_eq_toLp_value_gradient`: the ambient jet of a Sobolev function is almost
  everywhere its value-gradient pair.
* `TauCeti.W1p.inner_eq_inner_value_add_inner_gradient`: at `p = 2` the inner product is
  `⟪u, v⟫_{L²(Ω)} + ⟪∇u, ∇v⟫_{L²(Ω; E)}`.
* `TauCeti.W1p.mul_norm_sq_le_of_gradient_sub_value_bound`: a Poincaré inequality turns a
  gradient-minus-value lower bound `A ‖∇u‖² - B ‖u‖² ≤ q` (`0 ≤ A + B`) into an `H¹`-norm lower
  bound `(A - B P²)/(P² + 1) · ‖u‖² ≤ q`.
* `TauCeti.W1p.eLpNorm_two_eq_ofReal_sqrt_setIntegral`: on `s ⊆ Ω`, the `L²(s)` seminorm of the
  value of `w ∈ W^{1,2}(Ω)` is `√(∫_s w²)`, which is at most `‖w‖`
  (`TauCeti.W1p.sqrt_setIntegral_value_sq_le_norm`).
* `TauCeti.W1p.inner_value_eq_setIntegral` and
  `TauCeti.W1p.setIntegral_mul_eq_inner_value_of_ae_eq`: the `L²(Ω)` pairing with the value of a
  Sobolev function as an integral over `Ω`.
* `TauCeti.W1p.locallyIntegrableOn_gradient`: the weak gradient is locally integrable on `Ω`.
* `TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero`: the weak gradient vanishes wherever
  the value vanishes on an open subset, and with it the whole jet
  (`TauCeti.W1p.coe_ae_eq_zero_of_value_ae_eq_zero`), and likewise off a closed set
  (`TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed`).
* `TauCeti.W1p.const`: on a domain of finite measure, a constant function is an element of
  `W^{1,p}(Ω)` with weak gradient `0`, and nonzero value on a nonempty domain
  (`TauCeti.W1p.value_const_ne_zero`).
* `TauCeti.W1p.integralL`: the integral `∫_Ω u` as a continuous linear functional on
  `W^{1,p}(Ω)`, for `Ω` of finite measure.
* `TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn`: an `Lᵖ` function with an `Lᵖ`
  weak derivative is an element of `W^{1,p}(Ω)` whose weak gradient is dual to that derivative.
* `TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn`: a `C¹` function on `Ω` with `u` and
  `∇u` in `Lᵖ(Ω)` is an element of `W^{1,p}(Ω)`.
* `TauCeti.W1p.gradient_ae_eq_of_contDiffOn`: conversely, the weak gradient of an element of
  `W^{1,p}(Ω)` with a `C¹` representative is the classical gradient of the representative;
  `TauCeti.W1p.memLp_fderiv_of_contDiffOn`: in particular its derivative lies in `Lᵖ(Ω)`.
* `TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact`: a function of class
  `C¹` on an open set `U` is an element of `W^{1,p}(Ω)` for every `Ω` inside a compact subset
  of `U`.
* `TauCeti.W1p.exists_value_gradient_ae_eq_of_hasFDerivAt_of_continuousOn_closure`: on `Ω` with
  compact closure, a function differentiable on `Ω` whose value and derivative are continuous on
  the closure is an element of `W^{1,p}(Ω)`.
* `TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap`: on a bounded `Ω`, a continuous
  linear functional is an element of `W^{1,p}(Ω)` whose weak gradient is its dual vector.
* `TauCeti.W1p.exists_value_gradient_ae_eq_apply`: on a bounded `Ω` in Euclidean space, the
  coordinate `x ↦ xᵢ` is an element of `W^{1,p}(Ω)` with weak gradient `eᵢ`.
* `TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport`: a compactly supported `C¹`
  function is an element of `W^{1,p}(E)`, with the `Lᵖ` norms of the function and its gradient.
* `TauCeti.W1p.ofExponentLE`: on a domain of finite measure, `W^{1,q}(Ω) ⊆ W^{1,p}(Ω)` for
  `p ≤ q`.
* `TauCeti.W1p.ofExponentLEL`: the same inclusion as a continuous linear map, with norm at most
  `μ(Ω) ^ (1/p - 1/q)` (`TauCeti.W1p.opNorm_ofExponentLEL_le`).

## References

The graph-space construction and completeness argument follow L. C. Evans, *Partial Differential
Equations*, Chapter 5, §5.2.  The continuous annihilator presentation is the quotient-respecting
version of the standard proof that weak differentiation is a closed operator on `Lᵖ`.
-/

public section

noncomputable section

namespace TauCeti

open _root_.MeasureTheory TopologicalSpace
open scoped Distributions InnerProductSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
variable {mu : Measure E} {Omega : Opens E} {p : ENNReal}

/-! ### Bochner `Lᵖ` Sobolev jets -/

/-- The fibre of a first-order scalar Sobolev jet: a value and its gradient, with the Euclidean
product norm. -/
abbrev Sobolev1Jet (E : Type*) :=
  WithLp 2 (ℝ × E)

/-- The ambient Bochner `Lᵖ` space of value-gradient jets on `Ω`. -/
abbrev Sobolev1JetLp (mu : Measure E) (Omega : Opens E) (p : ENNReal) :=
  Lp (Sobolev1Jet E) p (mu.restrict Omega)

private theorem memLp_assembleSobolev1Jet (u : Lp ℝ p (mu.restrict Omega))
    (g : Lp E p (mu.restrict Omega)) :
    MemLp (fun x => WithLp.toLp 2 (u x, g x)) p (mu.restrict Omega) := by
  apply MemLp.of_fst_of_snd_prodLp
  exact ⟨by simpa only [WithLp.toLp_fst] using Lp.memLp u,
    by simpa only [WithLp.toLp_snd] using Lp.memLp g⟩

private def assembleSobolev1JetLp (u : Lp ℝ p (mu.restrict Omega))
    (g : Lp E p (mu.restrict Omega)) : Sobolev1JetLp mu Omega p :=
  (memLp_assembleSobolev1Jet u g).toLp fun x => WithLp.toLp 2 (u x, g x)

private theorem assembleSobolev1JetLp_apply_ae (u : Lp ℝ p (mu.restrict Omega))
    (g : Lp E p (mu.restrict Omega)) :
    ∀ᵐ x ∂mu.restrict Omega,
      assembleSobolev1JetLp u g x = WithLp.toLp 2 (u x, g x) := by
  exact (memLp_assembleSobolev1Jet u g).coeFn_toLp

section NormedSpace

variable [NormedSpace ℝ E] [Fact (1 <= p)]

/-- The continuous linear projection from an `Lᵖ` Sobolev jet to its value component. -/
def Sobolev1JetLp.valueL :
    Sobolev1JetLp mu Omega p →L[ℝ] Lp ℝ p (mu.restrict Omega) :=
  (WithLp.fstL 2 ℝ ℝ E).compLpL p (mu.restrict Omega)

/-- The value component of an `Lᵖ` Sobolev jet. -/
def Sobolev1JetLp.value (J : Sobolev1JetLp mu Omega p) : Lp ℝ p (mu.restrict Omega) :=
  Sobolev1JetLp.valueL J

/-- Applying the bundled value projection gives the value component of a Sobolev jet. -/
@[simp]
theorem Sobolev1JetLp.valueL_apply (J : Sobolev1JetLp mu Omega p) :
    Sobolev1JetLp.valueL J = Sobolev1JetLp.value J := (rfl)

/-- The bundled value projection is postcomposition with the first projection of the fibre. -/
theorem Sobolev1JetLp.valueL_eq_compLpL :
    Sobolev1JetLp.valueL (mu := mu) (Omega := Omega) (p := p) =
      (WithLp.fstL 2 ℝ ℝ E).compLpL p (mu.restrict Omega) := (rfl)

/-- The continuous linear projection from an `Lᵖ` Sobolev jet to its gradient component. -/
def Sobolev1JetLp.gradientL :
    Sobolev1JetLp mu Omega p →L[ℝ] Lp E p (mu.restrict Omega) :=
  (WithLp.sndL 2 ℝ ℝ E).compLpL p (mu.restrict Omega)

/-- The gradient component of an `Lᵖ` Sobolev jet. -/
def Sobolev1JetLp.gradient (J : Sobolev1JetLp mu Omega p) : Lp E p (mu.restrict Omega) :=
  Sobolev1JetLp.gradientL J

/-- Applying the bundled gradient projection gives the gradient component of a Sobolev jet. -/
@[simp]
theorem Sobolev1JetLp.gradientL_apply (J : Sobolev1JetLp mu Omega p) :
    Sobolev1JetLp.gradientL J = Sobolev1JetLp.gradient J := (rfl)

/-- The bundled gradient projection is postcomposition with the second projection of the fibre. -/
theorem Sobolev1JetLp.gradientL_eq_compLpL :
    Sobolev1JetLp.gradientL (mu := mu) (Omega := Omega) (p := p) =
      (WithLp.sndL 2 ℝ ℝ E).compLpL p (mu.restrict Omega) := (rfl)

/-- The value component of a Sobolev jet is, almost everywhere on `Ω`, the first coordinate of the
jet. -/
@[simp]
theorem Sobolev1JetLp.value_apply_ae (J : Sobolev1JetLp mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      Sobolev1JetLp.value J x = WithLp.fst (J x) := by
  rw [← Sobolev1JetLp.valueL_apply, Sobolev1JetLp.valueL_eq_compLpL]
  filter_upwards [(WithLp.fstL 2 ℝ ℝ E).coeFn_compLpL J] with x hx
  simpa only [WithLp.fstL_apply] using hx

/-- The gradient component of a Sobolev jet is, almost everywhere on `Ω`, the second coordinate of
the jet. -/
@[simp]
theorem Sobolev1JetLp.gradient_apply_ae (J : Sobolev1JetLp mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      Sobolev1JetLp.gradient J x = WithLp.snd (J x) := by
  rw [← Sobolev1JetLp.gradientL_apply, Sobolev1JetLp.gradientL_eq_compLpL]
  filter_upwards [(WithLp.sndL 2 ℝ ℝ E).coeFn_compLpL J] with x hx
  simpa only [WithLp.sndL_apply] using hx

-- `Sobolev1JetLp` abbreviates an `Lp` space, and Mathlib's `MeasureTheory.Lp.ext` is `@[ext high]`;
-- the priority puts this lemma before it.
/-- Two Sobolev jets are equal when their value and gradient components are equal. -/
@[ext high + 1]
theorem Sobolev1JetLp.ext {J K : Sobolev1JetLp mu Omega p}
    (hvalue : Sobolev1JetLp.value J = Sobolev1JetLp.value K)
    (hgradient : Sobolev1JetLp.gradient J = Sobolev1JetLp.gradient K) : J = K := by
  apply Lp.ext
  have hvalue_ae : Sobolev1JetLp.value J =ᵐ[mu.restrict Omega]
      Sobolev1JetLp.value K := by
    rwa [← Lp.ext_iff]
  have hgradient_ae : Sobolev1JetLp.gradient J =ᵐ[mu.restrict Omega]
      Sobolev1JetLp.gradient K := by
    rwa [← Lp.ext_iff]
  filter_upwards [Sobolev1JetLp.value_apply_ae J, Sobolev1JetLp.value_apply_ae K,
    Sobolev1JetLp.gradient_apply_ae J, Sobolev1JetLp.gradient_apply_ae K,
    hvalue_ae, hgradient_ae] with x hJvalue hKvalue hJgradient hKgradient hvalue hgradient
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).injective
  apply Prod.ext
  · simpa only [WithLp.prodContinuousLinearEquiv_apply, WithLp.fst, hJvalue, hKvalue] using hvalue
  · simpa only [WithLp.prodContinuousLinearEquiv_apply, WithLp.snd, hJgradient, hKgradient]
      using hgradient

/-- The norm of the value component of a Sobolev jet is at most the norm of the jet. -/
theorem Sobolev1JetLp.norm_value_le (J : Sobolev1JetLp mu Omega p) :
    ‖Sobolev1JetLp.value J‖ ≤ ‖J‖ :=
  Lp.norm_le_norm_of_ae_le <| (Sobolev1JetLp.value_apply_ae J).mono fun x hx ↦ by
    rw [hx]
    exact WithLp.norm_fst_le ℝ (J x)

/-- The norm of the gradient component of a Sobolev jet is at most the norm of the jet. -/
theorem Sobolev1JetLp.norm_gradient_le (J : Sobolev1JetLp mu Omega p) :
    ‖Sobolev1JetLp.gradient J‖ ≤ ‖J‖ :=
  Lp.norm_le_norm_of_ae_le <| (Sobolev1JetLp.gradient_apply_ae J).mono fun x hx ↦ by
    rw [hx]
    exact WithLp.norm_snd_le ℝ (J x)

/-- The norm of a Sobolev jet is at most the sum of the norms of its value and gradient
components. -/
theorem Sobolev1JetLp.norm_le_norm_value_add_norm_gradient (J : Sobolev1JetLp mu Omega p) :
    ‖J‖ ≤ ‖Sobolev1JetLp.value J‖ + ‖Sobolev1JetLp.gradient J‖ := by
  have hle : ∀ᵐ x ∂mu.restrict Omega,
      ‖J x‖ ≤ 1 * ‖Sobolev1JetLp.value J x‖ + 1 * ‖Sobolev1JetLp.gradient J x‖ := by
    filter_upwards [Sobolev1JetLp.value_apply_ae J, Sobolev1JetLp.gradient_apply_ae J]
      with x hv hg
    rw [one_mul, one_mul, hv, hg]
    exact WithLp.prod_norm_le_norm_fst_add_norm_snd (J x)
  simpa using Lp.norm_le_add_of_ae_norm_le zero_le_one zero_le_one hle

/-- At exponent two, the squared Sobolev jet norm is the sum of the squared component norms. -/
theorem Sobolev1JetLp.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
    (J : Sobolev1JetLp mu Omega 2) :
    ‖J‖ ^ 2 = ‖Sobolev1JetLp.value J‖ ^ 2 + ‖Sobolev1JetLp.gradient J‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq J,
    ← Lp.integral_norm_sq_eq_norm_sq (Sobolev1JetLp.value J),
    ← Lp.integral_norm_sq_eq_norm_sq (Sobolev1JetLp.gradient J),
    ← integral_add (Lp.memLp (Sobolev1JetLp.value J)).norm.integrable_sq
      (Lp.memLp (Sobolev1JetLp.gradient J)).norm.integrable_sq]
  apply integral_congr_ae
  filter_upwards [Sobolev1JetLp.value_apply_ae J,
    Sobolev1JetLp.gradient_apply_ae J] with x hvalue hgradient
  rw [hvalue, hgradient]
  exact WithLp.prod_norm_sq_eq_of_L2 _

@[simp]
private theorem value_assembleSobolev1JetLp (u : Lp ℝ p (mu.restrict Omega))
    (g : Lp E p (mu.restrict Omega)) :
    Sobolev1JetLp.value (assembleSobolev1JetLp u g) = u := by
  apply Lp.ext
  filter_upwards [Sobolev1JetLp.value_apply_ae (assembleSobolev1JetLp u g),
    assembleSobolev1JetLp_apply_ae u g] with x hvalue hassemble
  simpa only [hassemble, WithLp.toLp_fst] using hvalue

@[simp]
private theorem gradient_assembleSobolev1JetLp (u : Lp ℝ p (mu.restrict Omega))
    (g : Lp E p (mu.restrict Omega)) :
    Sobolev1JetLp.gradient (assembleSobolev1JetLp u g) = g := by
  apply Lp.ext
  filter_upwards [Sobolev1JetLp.gradient_apply_ae (assembleSobolev1JetLp u g),
    assembleSobolev1JetLp_apply_ae u g] with x hgradient hassemble
  simpa only [hassemble, WithLp.toLp_snd] using hgradient

section Exponent

variable {q : ENNReal} [Fact (1 <= q)] [IsFiniteMeasure (mu.restrict (Omega : Set E))]

/-- Lowering the exponent of a Sobolev jet lowers the exponent of its value component. -/
@[simp]
theorem Sobolev1JetLp.value_ofExponentLEL (hpq : p ≤ q) (J : Sobolev1JetLp mu Omega q) :
    Sobolev1JetLp.value (Lp.ofExponentLEL ℝ (Sobolev1Jet E) hpq J) =
      Lp.ofExponentLEL ℝ ℝ hpq (Sobolev1JetLp.value J) := by
  rw [← Sobolev1JetLp.valueL_apply, ← Sobolev1JetLp.valueL_apply,
    Sobolev1JetLp.valueL_eq_compLpL, Sobolev1JetLp.valueL_eq_compLpL]
  exact (WithLp.fstL 2 ℝ ℝ E).compLpL_ofExponentLEL hpq J

/-- Lowering the exponent of a Sobolev jet lowers the exponent of its gradient component. -/
@[simp]
theorem Sobolev1JetLp.gradient_ofExponentLEL (hpq : p ≤ q) (J : Sobolev1JetLp mu Omega q) :
    Sobolev1JetLp.gradient (Lp.ofExponentLEL ℝ (Sobolev1Jet E) hpq J) =
      Lp.ofExponentLEL ℝ E hpq (Sobolev1JetLp.gradient J) := by
  rw [← Sobolev1JetLp.gradientL_apply, ← Sobolev1JetLp.gradientL_apply,
    Sobolev1JetLp.gradientL_eq_compLpL, Sobolev1JetLp.gradientL_eq_compLpL]
  exact (WithLp.sndL 2 ℝ ℝ E).compLpL_ofExponentLEL hpq J

end Exponent

end NormedSpace

variable [InnerProductSpace ℝ E] [Fact (1 <= p)]

/-- The candidate weak Fréchet derivative recorded by the gradient component of a Sobolev jet. -/
def Sobolev1JetLp.candidateWeakFDeriv (J : Sobolev1JetLp mu Omega p) : E → E →L[ℝ] ℝ :=
  fun x => innerSL ℝ (Sobolev1JetLp.gradient J x)

/-- The defining formula of the candidate weak Fréchet derivative. It is not a simp lemma: simp
evaluates the candidate at a vector with `Sobolev1JetLp.candidateWeakFDeriv_apply`. -/
theorem Sobolev1JetLp.candidateWeakFDeriv_def (J : Sobolev1JetLp mu Omega p) (x : E) :
    Sobolev1JetLp.candidateWeakFDeriv J x = innerSL ℝ (Sobolev1JetLp.gradient J x) := (rfl)

@[simp]
theorem Sobolev1JetLp.candidateWeakFDeriv_apply (J : Sobolev1JetLp mu Omega p) (x v : E) :
    Sobolev1JetLp.candidateWeakFDeriv J x v = ⟪v, Sobolev1JetLp.gradient J x⟫_ℝ := by
  rw [Sobolev1JetLp.candidateWeakFDeriv, innerSL_apply_apply, real_inner_comm]

/-! ### The weak Sobolev space `W^{1,p}(Ω)` -/

variable [OpensMeasurableSpace E] [mu.IsAddHaarMeasure]

/-- A value-gradient jet as a jet of `TauCeti.weakDerivStepSubmodule` over `Lᵖ(Ω)`: the value is
kept, and the `E`-valued gradient becomes the field of continuous linear functionals
`x ↦ ⟪·, ∇u x⟫`. -/
private def toWeakDerivStepJet :
    Sobolev1JetLp mu Omega p →L[ℝ]
      WeakDerivStepJetLp mu Omega p (Lp ℝ p (mu.restrict Omega)) ℝ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (Sobolev1JetLp.valueL.prod
      (((innerSL ℝ (E := E)).compLpL p (mu.restrict Omega)).comp Sobolev1JetLp.gradientL))

omit [OpensMeasurableSpace E] [mu.IsAddHaarMeasure] in
/-- The first component of `toWeakDerivStepJet J` is the value of `J`. -/
private theorem fst_toWeakDerivStepJet (J : Sobolev1JetLp mu Omega p) :
    WithLp.fst (toWeakDerivStepJet J) = Sobolev1JetLp.value J := by
  simp only [toWeakDerivStepJet, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.prod_apply,
    WithLp.toLp_fst, Sobolev1JetLp.valueL_apply]

omit [OpensMeasurableSpace E] [mu.IsAddHaarMeasure] in
/-- The second component of `toWeakDerivStepJet J` is the gradient of `J`, read as the field of
functionals `x ↦ ⟪·, ∇u x⟫`. -/
private theorem snd_toWeakDerivStepJet (J : Sobolev1JetLp mu Omega p) :
    WithLp.snd (toWeakDerivStepJet J) =
      (innerSL ℝ (E := E)).compLpL p (mu.restrict Omega) (Sobolev1JetLp.gradient J) := by
  simp only [toWeakDerivStepJet, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.prod_apply,
    WithLp.toLp_snd, Sobolev1JetLp.gradientL_apply]

/-- The first-order weak Sobolev subspace: the preimage of the closed weak-derivative graph
`TauCeti.weakDerivStepSubmodule` over `Lᵖ(Ω)`, with the identity base, under the map reading the
gradient of a jet as a field of functionals.  Its members are the `Lᵖ` value-gradient jets
satisfying the weak integration-by-parts identity against every test function
(`TauCeti.mem_w1pSubmodule_iff`). -/
def w1pSubmodule (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ENNReal)
    [Fact (1 <= p)] : ClosedSubmodule ℝ (Sobolev1JetLp mu Omega p) :=
  (weakDerivStepSubmodule mu Omega p
    (ContinuousLinearMap.id ℝ (Lp ℝ p (mu.restrict Omega)))).comap toWeakDerivStepJet

/-- Membership in `w1pSubmodule` is the family of weak integration-by-parts identities. -/
theorem mem_w1pSubmodule_iff (J : Sobolev1JetLp mu Omega p) :
    J ∈ w1pSubmodule mu Omega p ↔
      ∀ (phi : 𝓓(Omega, ℝ)) (v : E),
        ∫ x in Omega, (lineDeriv ℝ (phi : E → ℝ) x v * Sobolev1JetLp.value J x +
          phi x * Sobolev1JetLp.candidateWeakFDeriv J x v) ∂mu = 0 := by
  rw [w1pSubmodule, ClosedSubmodule.mem_comap, mem_weakDerivStepSubmodule_iff]
  refine forall₂_congr fun phi v => ?_
  symm
  let _ : (ENNReal.conjExponent p).HolderConjugate p := ENNReal.HolderConjugate.symm
  have hd : MemLp (fun x => lineDeriv ℝ (phi : E → ℝ) x v) (ENNReal.conjExponent p)
      (mu.restrict Omega) := by
    have hmem := memLp_testFunction (mu := mu) (ENNReal.conjExponent p)
      (TestFunction.lineDerivCLM ℝ v phi)
    rwa [show ((TestFunction.lineDerivCLM ℝ v phi : 𝓓(Omega, ℝ)) : E → ℝ) =
      fun x => lineDeriv ℝ (phi : E → ℝ) x v from
        funext fun _ => TestFunction.lineDerivCLM_apply_of_le le_top] at hmem
  have hcand : MemLp (fun x => Sobolev1JetLp.candidateWeakFDeriv J x v) p
      (mu.restrict Omega) := by
    simp only [Sobolev1JetLp.candidateWeakFDeriv_apply]
    exact (Lp.memLp (Sobolev1JetLp.gradient J)).const_inner v
  have h1 : Integrable (fun x => lineDeriv ℝ (phi : E → ℝ) x v * Sobolev1JetLp.value J x)
      (mu.restrict Omega) := hd.integrable_mul (Lp.memLp _)
  have h2 : Integrable (fun x => phi x * Sobolev1JetLp.candidateWeakFDeriv J x v)
      (mu.restrict Omega) :=
    (memLp_testFunction (mu := mu) (ENNReal.conjExponent p) phi).integrable_mul hcand
  have hsnd : (fun x => phi x • (WithLp.snd (toWeakDerivStepJet J) :
      Lp (E →L[ℝ] ℝ) p (mu.restrict Omega)) x v) =ᵐ[mu.restrict Omega]
      fun x => phi x * Sobolev1JetLp.candidateWeakFDeriv J x v := by
    rw [snd_toWeakDerivStepJet]
    filter_upwards [(innerSL ℝ (E := E)).coeFn_compLpL (μ := mu.restrict Omega) (p := p)
      (Sobolev1JetLp.gradient J)] with x hx
    rw [hx, smul_eq_mul, Sobolev1JetLp.candidateWeakFDeriv]
  rw [integral_add h1 h2, ← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
    ← setIntegral_smul_eq_integral_smul, integral_congr_ae hsnd, fst_toWeakDerivStepJet,
    ContinuousLinearMap.id_apply]
  simp only [smul_eq_mul]

/-- The first-order, real-valued weak Sobolev space `W^{1,p}(Ω)`, represented by its value and
weak gradient. -/
abbrev W1p (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ENNReal)
    [Fact (1 <= p)] := (w1pSubmodule mu Omega p).toSubmodule

/-- `W^{1,p}(Ω)` is complete in its value-gradient graph norm. -/
instance [CompleteSpace E] : CompleteSpace (W1p mu Omega p) :=
  (w1pSubmodule mu Omega p).isClosed.completeSpace_coe

/-- The continuous linear projection from `W1p` to its `Lᵖ` value component. -/
def W1p.valueL : W1p mu Omega p →L[ℝ] Lp ℝ p (mu.restrict Omega) :=
  Sobolev1JetLp.valueL.comp (w1pSubmodule mu Omega p).toSubmodule.subtypeL

/-- The `Lᵖ` value component of a Sobolev function. -/
def W1p.value (u : W1p mu Omega p) : Lp ℝ p (mu.restrict Omega) :=
  W1p.valueL u

@[simp]
theorem W1p.valueL_apply (u : W1p mu Omega p) : W1p.valueL u = W1p.value u := (rfl)

/-- The continuous linear projection from `W1p` to its `Lᵖ` weak-gradient component. -/
def W1p.gradientL : W1p mu Omega p →L[ℝ] Lp E p (mu.restrict Omega) :=
  Sobolev1JetLp.gradientL.comp (w1pSubmodule mu Omega p).toSubmodule.subtypeL

/-- The `Lᵖ` weak-gradient component of a Sobolev function. -/
def W1p.gradient (u : W1p mu Omega p) : Lp E p (mu.restrict Omega) :=
  W1p.gradientL u

@[simp]
theorem W1p.gradientL_apply (u : W1p mu Omega p) : W1p.gradientL u = W1p.gradient u := (rfl)

/-- The weak gradient of a sum is the sum of the weak gradients. -/
@[simp]
theorem W1p.gradient_add (u v : W1p mu Omega p) :
    W1p.gradient (u + v) = W1p.gradient u + W1p.gradient v :=
  map_add W1p.gradientL u v

/-- The weak gradient of a negation is the negation of the weak gradient. -/
@[simp]
theorem W1p.gradient_neg (u : W1p mu Omega p) : W1p.gradient (-u) = -W1p.gradient u :=
  map_neg W1p.gradientL u

/-- The weak gradient of a difference is the difference of the weak gradients. -/
@[simp]
theorem W1p.gradient_sub (u v : W1p mu Omega p) :
    W1p.gradient (u - v) = W1p.gradient u - W1p.gradient v :=
  map_sub W1p.gradientL u v

/-- The weak gradient of zero is zero. -/
@[simp]
theorem W1p.gradient_zero : W1p.gradient (0 : W1p mu Omega p) = 0 :=
  map_zero W1p.gradientL

/-- The weak gradient of a scalar multiple is the scalar multiple of the weak gradient. -/
@[simp]
theorem W1p.gradient_smul {S : Type*} [SMul S (W1p mu Omega p)]
    [SMul S (Lp E p (mu.restrict Omega))]
    [LinearMap.CompatibleSMul (W1p mu Omega p) (Lp E p (mu.restrict Omega)) S ℝ]
    (c : S) (u : W1p mu Omega p) :
    W1p.gradient (c • u) = c • W1p.gradient u :=
  W1p.gradientL.map_smul_of_tower c u

/-- The weak gradient of a finite sum is the sum of the weak gradients. -/
@[simp]
theorem W1p.gradient_sum {ι : Type*} (s : Finset ι) (u : ι → W1p mu Omega p) :
    W1p.gradient (∑ j ∈ s, u j) = ∑ j ∈ s, W1p.gradient (u j) :=
  map_sum W1p.gradientL u s

/-- The value component of zero is zero. -/
@[simp]
theorem W1p.value_zero : W1p.value (0 : W1p mu Omega p) = 0 :=
  map_zero W1p.valueL

/-- The value component of a sum is the sum of the value components. -/
@[simp]
theorem W1p.value_add (u v : W1p mu Omega p) :
    W1p.value (u + v) = W1p.value u + W1p.value v :=
  map_add W1p.valueL u v

/-- The value component of a negation is the negation of the value component. -/
@[simp]
theorem W1p.value_neg (u : W1p mu Omega p) : W1p.value (-u) = -W1p.value u :=
  map_neg W1p.valueL u

/-- The value component of a difference is the difference of the value components. -/
@[simp]
theorem W1p.value_sub (u v : W1p mu Omega p) :
    W1p.value (u - v) = W1p.value u - W1p.value v :=
  map_sub W1p.valueL u v

/-- The value component of a scalar multiple is the scalar multiple of the value component. -/
@[simp]
theorem W1p.value_smul {S : Type*} [SMul S (W1p mu Omega p)]
    [SMul S (Lp ℝ p (mu.restrict Omega))]
    [LinearMap.CompatibleSMul (W1p mu Omega p) (Lp ℝ p (mu.restrict Omega)) S ℝ]
    (c : S) (u : W1p mu Omega p) :
    W1p.value (c • u) = c • W1p.value u :=
  W1p.valueL.map_smul_of_tower c u

/-- The value component of a finite sum is the sum of the value components. -/
@[simp]
theorem W1p.value_sum {ι : Type*} (s : Finset ι) (u : ι → W1p mu Omega p) :
    W1p.value (∑ j ∈ s, u j) = ∑ j ∈ s, W1p.value (u j) :=
  map_sum W1p.valueL u s

/-- `W1p.valueL` is the ambient jet projection precomposed with the inclusion, so the Sobolev
value component *is* the value component of the underlying ambient jet. -/
theorem W1p.value_coe (u : W1p mu Omega p) :
    W1p.value u = Sobolev1JetLp.value (u : Sobolev1JetLp mu Omega p) := (rfl)

/-- The Sobolev value component agrees almost everywhere with the first component of its
ambient value-gradient jet. -/
theorem W1p.value_apply_ae (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      W1p.value u x = WithLp.fst ((u : Sobolev1JetLp mu Omega p) x) := by
  rw [W1p.value_coe]
  exact Sobolev1JetLp.value_apply_ae (u : Sobolev1JetLp mu Omega p)

/-- On the whole space, the value of a Sobolev function is in `Lᵖ(μ)`. -/
theorem W1p.memLp_value (u : W1p mu ⊤ p) : MemLp (W1p.value u : E → ℝ) p mu := by
  simpa using Lp.memLp (W1p.value u)

/-- On the whole space, the value of a `W^{1,1}` function is integrable. -/
theorem W1p.integrable_value (u : W1p mu ⊤ 1) : Integrable (W1p.value u : E → ℝ) mu :=
  memLp_one_iff_integrable.1 (W1p.memLp_value u)

/-- The value of a finite sum of Sobolev functions is almost everywhere the sum of their values. -/
theorem W1p.value_finsetSum_ae {ι : Type*} (s : Finset ι) (u : ι → W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega, W1p.value (∑ j ∈ s, u j) x = ∑ j ∈ s, W1p.value (u j) x := by
  filter_upwards [Lp.coeFn_fun_finsetSum s fun j => W1p.value (u j)] with x hx
  rw [W1p.value_sum, hx]

/-- The value of the zero Sobolev function is zero almost everywhere. -/
theorem W1p.value_zero_ae : ⇑(W1p.value (0 : W1p mu Omega p)) =ᵐ[mu.restrict Omega] 0 := by
  rw [W1p.value_zero]
  exact Lp.coeFn_zero ℝ p _

/-- The value of the negation of a Sobolev function is almost everywhere the negation of its
value. -/
theorem W1p.value_neg_ae (u : W1p mu Omega p) :
    ⇑(W1p.value (-u)) =ᵐ[mu.restrict Omega] -⇑(W1p.value u) := by
  simpa only [← W1p.valueL_apply, map_neg] using Lp.coeFn_neg (W1p.value u)

/-- On a set `s ⊆ Ω`, a Sobolev function is bounded by `B` in absolute value almost everywhere
exactly when both it and its negation are bounded above by `B` almost everywhere. -/
theorem W1p.ae_abs_value_le_iff {u : W1p mu Omega p} {s : Set E} (hs : s ⊆ Omega) {B : ℝ} :
    (∀ᵐ x ∂mu.restrict s, |W1p.value u x| ≤ B) ↔
      (∀ᵐ x ∂mu.restrict s, W1p.value u x ≤ B) ∧ ∀ᵐ x ∂mu.restrict s, W1p.value (-u) x ≤ B := by
  rw [← Filter.eventually_and]
  refine Filter.eventually_congr ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs (W1p.value_neg_ae u)] with x hx
  rw [hx, Pi.neg_apply, abs_le, neg_le, and_comm]

/-- The value of a sum of two Sobolev functions is almost everywhere the sum of their values. -/
theorem W1p.value_add_ae (u v : W1p mu Omega p) :
    ⇑(W1p.value (u + v)) =ᵐ[mu.restrict Omega] ⇑(W1p.value u) + ⇑(W1p.value v) := by
  simpa only [← W1p.valueL_apply, map_add] using Lp.coeFn_add (W1p.value u) (W1p.value v)

/-- The value of a difference of two Sobolev functions is almost everywhere the difference of
their values. -/
theorem W1p.value_sub_ae (u v : W1p mu Omega p) :
    ⇑(W1p.value (u - v)) =ᵐ[mu.restrict Omega] ⇑(W1p.value u) - ⇑(W1p.value v) := by
  simpa only [← W1p.valueL_apply, map_sub] using Lp.coeFn_sub (W1p.value u) (W1p.value v)

/-- The weak gradient of the negation of a Sobolev function is almost everywhere the negation of
its weak gradient. -/
theorem W1p.gradient_neg_ae (u : W1p mu Omega p) :
    ⇑(W1p.gradient (-u)) =ᵐ[mu.restrict Omega] -⇑(W1p.gradient u) := by
  simpa only [← W1p.gradientL_apply, map_neg] using Lp.coeFn_neg (W1p.gradient u)

/-- The weak gradient of a sum of two Sobolev functions is almost everywhere the sum of their weak
gradients. -/
theorem W1p.gradient_add_ae (u v : W1p mu Omega p) :
    ⇑(W1p.gradient (u + v)) =ᵐ[mu.restrict Omega] ⇑(W1p.gradient u) + ⇑(W1p.gradient v) := by
  simpa only [← W1p.gradientL_apply, map_add] using
    Lp.coeFn_add (W1p.gradient u) (W1p.gradient v)

/-- The weak gradient of a difference of two Sobolev functions is almost everywhere the difference
of their weak gradients. -/
theorem W1p.gradient_sub_ae (u v : W1p mu Omega p) :
    ⇑(W1p.gradient (u - v)) =ᵐ[mu.restrict Omega] ⇑(W1p.gradient u) - ⇑(W1p.gradient v) := by
  simpa only [← W1p.gradientL_apply, map_sub] using
    Lp.coeFn_sub (W1p.gradient u) (W1p.gradient v)

/-- The value of a scalar multiple of a Sobolev function is almost everywhere the scalar multiple
of its value. -/
theorem W1p.value_smul_ae (c : ℝ) (u : W1p mu Omega p) :
    ⇑(W1p.value (c • u)) =ᵐ[mu.restrict Omega] c • ⇑(W1p.value u) := by
  simpa only [← W1p.valueL_apply, map_smul] using Lp.coeFn_smul c (W1p.value u)

/-- The weak gradient of a scalar multiple of a Sobolev function is almost everywhere the scalar
multiple of its weak gradient. -/
theorem W1p.gradient_smul_ae (c : ℝ) (u : W1p mu Omega p) :
    ⇑(W1p.gradient (c • u)) =ᵐ[mu.restrict Omega] c • ⇑(W1p.gradient u) := by
  simpa only [← W1p.gradientL_apply, map_smul] using Lp.coeFn_smul c (W1p.gradient u)

/-- The value of the midpoint of two Sobolev functions is almost everywhere the average of their
values. -/
theorem W1p.value_midpoint_ae (u v : W1p mu Omega p) :
    ⇑(W1p.value (midpoint ℝ u v)) =ᵐ[mu.restrict Omega]
      fun x => (W1p.value u x + W1p.value v x) / 2 := by
  filter_upwards [W1p.value_smul_ae (⅟2 : ℝ) (u + v), W1p.value_add_ae u v] with x hs ha
  rw [midpoint_eq_smul_add, hs, Pi.smul_apply, ha, Pi.add_apply, smul_eq_mul, invOf_eq_inv]
  ring

/-- The weak gradient of the midpoint of two Sobolev functions is the midpoint of their weak
gradients. -/
@[simp]
theorem W1p.gradient_midpoint (u v : W1p mu Omega p) :
    W1p.gradient (midpoint ℝ u v) = midpoint ℝ (W1p.gradient u) (W1p.gradient v) :=
  (W1p.gradientL (mu := mu) (Omega := Omega) (p := p)).toLinearMap.toAffineMap.map_midpoint u v

/-- As for `TauCeti.W1p.value_coe`: the Sobolev gradient component is the gradient component of
the underlying ambient jet. -/
theorem W1p.gradient_coe (u : W1p mu Omega p) :
    W1p.gradient u = Sobolev1JetLp.gradient (u : Sobolev1JetLp mu Omega p) := (rfl)

/-- The Sobolev gradient component agrees almost everywhere with the second component of its
ambient value-gradient jet. -/
theorem W1p.gradient_apply_ae (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      W1p.gradient u x = WithLp.snd ((u : Sobolev1JetLp mu Omega p) x) := by
  rw [W1p.gradient_coe]
  exact Sobolev1JetLp.gradient_apply_ae (u : Sobolev1JetLp mu Omega p)

/-- The directional weak derivative `x ↦ ⟪v, ∇u x⟫` as a continuous linear map from `W1p` to
real `Lᵖ`. -/
def W1p.directionalGradientL (v : E) : W1p mu Omega p →L[ℝ] Lp ℝ p (mu.restrict Omega) :=
  ((innerSL ℝ v).compLpL p (mu.restrict Omega)).comp W1p.gradientL

/-- The directional weak derivative is almost everywhere the inner product of the direction with
the weak gradient. -/
theorem W1p.coeFn_directionalGradientL (v : E) (u : W1p mu Omega p) :
    W1p.directionalGradientL v u =ᵐ[mu.restrict Omega] fun x ↦ ⟪v, W1p.gradient u x⟫_ℝ := by
  simpa only [W1p.directionalGradientL, ContinuousLinearMap.comp_apply, W1p.gradientL_apply,
    innerSL_apply_apply] using (innerSL ℝ v).coeFn_compLpL (W1p.gradient u)

/-- On the whole space, the weak gradient of a Sobolev function is in `Lᵖ(μ)`. -/
theorem W1p.memLp_gradient (u : W1p mu ⊤ p) : MemLp (W1p.gradient u : E → E) p mu :=
  Lp.memLp_of_restrict_coe_opens_top (W1p.gradient u)

/-- On the whole space, the weak gradient of a `W^{1,1}` function is integrable. -/
theorem W1p.integrable_gradient (u : W1p mu ⊤ 1) : Integrable (W1p.gradient u : E → E) mu :=
  memLp_one_iff_integrable.1 (W1p.memLp_gradient u)

/-- Two Sobolev functions are equal when their value and weak-gradient components are equal. -/
@[ext]
theorem W1p.ext {u v : W1p mu Omega p}
    (hvalue : W1p.value u = W1p.value v)
    (hgradient : W1p.gradient u = W1p.gradient v) : u = v :=
  Subtype.ext (Sobolev1JetLp.ext hvalue hgradient)

/-- The norm of a Sobolev function controls the norm of its value component. -/
theorem W1p.norm_value_le (u : W1p mu Omega p) : ‖W1p.value u‖ ≤ ‖u‖ :=
  Sobolev1JetLp.norm_value_le u.val

/-- The value projection `W1p.valueL` has operator norm at most one. -/
theorem W1p.norm_valueL_le :
    ‖(W1p.valueL : W1p mu Omega p →L[ℝ] Lp ℝ p (mu.restrict Omega))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul, W1p.valueL_apply]
    exact W1p.norm_value_le u

/-- The extended norm of a Sobolev function controls the extended norm of its value component. -/
theorem W1p.enorm_value_le (u : W1p mu Omega p) : ‖W1p.value u‖ₑ ≤ ‖u‖ₑ :=
  eNorm_le_iff_norm_le.2 (W1p.norm_value_le u)

/-- The norm of a Sobolev function controls the norm of its weak gradient. -/
theorem W1p.norm_gradient_le (u : W1p mu Omega p) : ‖W1p.gradient u‖ ≤ ‖u‖ :=
  Sobolev1JetLp.norm_gradient_le u.val

/-- The extended norm of a Sobolev function controls the extended norm of its weak gradient. -/
theorem W1p.enorm_gradient_le (u : W1p mu Omega p) : ‖W1p.gradient u‖ₑ ≤ ‖u‖ₑ :=
  eNorm_le_iff_norm_le.2 (W1p.norm_gradient_le u)

/-- Almost everywhere on `Ω`, the difference of the weak gradients is bounded by the
`W^{1,∞}` distance. -/
theorem W1p.ae_norm_gradient_sub_le_dist (u v : W1p mu Omega ⊤) :
    ∀ᵐ x ∂mu.restrict Omega, ‖W1p.gradient u x - W1p.gradient v x‖ ≤ dist u v := by
  filter_upwards [Lp.ae_norm_le_norm_top (W1p.gradient (u - v)), W1p.gradient_sub_ae u v]
    with x hx hcoe
  have hn : ‖W1p.gradient (u - v)‖ ≤ dist u v := by
    simpa only [dist_eq_norm] using W1p.norm_gradient_le (u - v)
  simpa only [hcoe, Pi.sub_apply] using hx.trans hn

/-- On a set `s ⊆ Ω`, the `L²` seminorm of a function `f` that agrees almost everywhere on `Ω`
with the value of `w ∈ W^{1,2}(Ω)` is the square root of `∫_s w²`. -/
theorem W1p.eLpNorm_two_eq_ofReal_sqrt_setIntegral {w : W1p mu Omega 2} {f : E → ℝ}
    (hwf : W1p.value w =ᵐ[mu.restrict Omega] f) {s : Set E} (hs : s ⊆ (Omega : Set E)) :
    eLpNorm f 2 (mu.restrict s) = ENNReal.ofReal √(∫ x in s, W1p.value w x ^ 2 ∂mu) := by
  rw [← eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hs hwf),
    ((Lp.memLp (W1p.value w)).mono_measure
      (Measure.restrict_mono hs le_rfl)).eLpNorm_two_eq_ofReal_sqrt_integral]
  simp only [Real.norm_eq_abs, sq_abs]

/-- The `Lᵖ` norm of a Sobolev function on a subset of `Ω` is at most the norm of its value. -/
theorem W1p.toReal_eLpNorm_value_le_norm (u : W1p mu Omega p) {s : Set E}
    (hs : s ⊆ (Omega : Set E)) :
    (eLpNorm (W1p.value u) p (mu.restrict s)).toReal ≤ ‖W1p.value u‖ :=
  (ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
    (eLpNorm_mono_measure _ (Measure.restrict_mono hs le_rfl))).trans_eq (Lp.norm_def _).symm

/-- The `Lᵖ` norm of the weak gradient on a subset of `Ω` is at most the norm of the weak
gradient. -/
theorem W1p.toReal_eLpNorm_gradient_le_norm (u : W1p mu Omega p) {s : Set E}
    (hs : s ⊆ (Omega : Set E)) :
    (eLpNorm (W1p.gradient u) p (mu.restrict s)).toReal ≤ ‖W1p.gradient u‖ :=
  (ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
    (eLpNorm_mono_measure _ (Measure.restrict_mono hs le_rfl))).trans_eq (Lp.norm_def _).symm

/-- A Sobolev inequality `‖u‖_{Lˢ} ≤ S ‖∇u‖_{Lᵖ}`, `s ≠ 0`, puts the value of `u` in `Lˢ`. -/
theorem W1p.memLp_value_of_eLpNorm_le {u : W1p mu Omega p} {s : ENNReal} {S : NNReal} (hs : s ≠ 0)
    (hS : eLpNorm (W1p.value u) s (mu.restrict Omega) ≤ S * ‖W1p.gradient u‖ₑ) :
    MemLp (W1p.value u) s (mu.restrict Omega) :=
  (memLp_iff_eLpNorm_of_ne_zero hs).2
    (hS.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top))

/-- A Sobolev inequality `‖u‖_{Lˢ} ≤ S ‖∇u‖_{Lᵖ}` in real form. -/
theorem W1p.toReal_eLpNorm_value_le_mul_norm_gradient {u : W1p mu Omega p} {s : ENNReal}
    {S : NNReal} (hS : eLpNorm (W1p.value u) s (mu.restrict Omega) ≤ S * ‖W1p.gradient u‖ₑ) :
    (eLpNorm (W1p.value u) s (mu.restrict Omega)).toReal ≤ S * ‖W1p.gradient u‖ := by
  have := ENNReal.toReal_mono (by finiteness) hS
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] at this

/-- The norm of a Sobolev function is at most the sum of the norms of its value and its weak
gradient. -/
theorem W1p.norm_le_norm_value_add_norm_gradient (u : W1p mu Omega p) :
    ‖u‖ ≤ ‖W1p.value u‖ + ‖W1p.gradient u‖ :=
  Sobolev1JetLp.norm_le_norm_value_add_norm_gradient u.val

/-- The extended norm of a Sobolev function is at most the sum of the extended norms of its value
and its weak gradient. -/
theorem W1p.enorm_le_enorm_value_add_enorm_gradient (u : W1p mu Omega p) :
    ‖u‖ₑ ≤ ‖W1p.value u‖ₑ + ‖W1p.gradient u‖ₑ := by
  simpa only [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm] using
    ENNReal.ofReal_le_ofReal (W1p.norm_le_norm_value_add_norm_gradient u)

/-- Almost everywhere on `Ω`, the squared norm of the jet of a Sobolev function is the sum of the
squared norms of its value and its weak gradient. -/
theorem W1p.norm_apply_sq_ae (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      ‖(u : Sobolev1JetLp mu Omega p) x‖ ^ 2 = ‖W1p.value u x‖ ^ 2 + ‖W1p.gradient u x‖ ^ 2 := by
  filter_upwards [W1p.value_apply_ae u, W1p.gradient_apply_ae u] with x hv hg
  rw [hv, hg]
  exact WithLp.prod_norm_sq_eq_of_L2 _

/-- The ambient jet of a Sobolev function is almost everywhere its value-gradient pair. -/
theorem W1p.coe_ae_eq_toLp_value_gradient (u : W1p mu Omega p) :
    (u : Sobolev1JetLp mu Omega p) =ᵐ[mu.restrict Omega]
      fun x => WithLp.toLp 2 (W1p.value u x, W1p.gradient u x) := by
  filter_upwards [W1p.value_apply_ae u, W1p.gradient_apply_ae u] with x hv hg
  rw [hv, hg]
  simp only [WithLp.fst, WithLp.snd, Prod.mk.eta, WithLp.toLp_ofLp]

/-- At exponent two, the norm on `W1p` is the Hilbert graph norm. -/
theorem W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u : W1p mu Omega 2) :
    ‖u‖ ^ 2 = ‖W1p.value u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2 :=
  Sobolev1JetLp.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.val

/-- **The inner product of `H¹(Ω)`** is the sum of the `L²` inner products of the values and of the
weak gradients: `⟪u, v⟫ = ⟪u, v⟫_{L²(Ω)} + ⟪∇u, ∇v⟫_{L²(Ω; E)}`, the polarization of
`TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq`. -/
theorem W1p.inner_eq_inner_value_add_inner_gradient (u v : W1p mu Omega 2) :
    ⟪u, v⟫_ℝ = ⟪W1p.value u, W1p.value v⟫_ℝ + ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by
  have h (w : W1p mu Omega 2) := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w
  simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← sq, h, W1p.value_add, W1p.gradient_add]
  ring

/-- Under a Poincaré-type bound `‖u‖₂ ≤ P ‖∇u‖₂`, the `W^{1,2}` norm is controlled by the
gradient: `‖u‖² ≤ (P² + 1) ‖∇u‖₂²`. -/
theorem W1p.norm_sq_le_mul_norm_gradient_sq_of_norm_value_le {u : W1p mu Omega 2} {P : ℝ}
    (hP : ‖W1p.value u‖ ≤ P * ‖W1p.gradient u‖) :
    ‖u‖ ^ 2 ≤ (P ^ 2 + 1) * ‖W1p.gradient u‖ ^ 2 := by
  have hP2 : ‖W1p.value u‖ ^ 2 ≤ P ^ 2 * ‖W1p.gradient u‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hP 2
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  linarith

/-- **From a gradient-minus-value lower bound to an `H¹`-norm lower bound.** If
`A ‖∇u‖²_{L²} - B ‖u‖²_{L²} ≤ q` with `0 ≤ A + B` and `u` satisfies the Poincaré inequality
`‖u‖_{L²} ≤ P ‖∇u‖_{L²}`, then

`(A - B P²)/(P² + 1) · ‖u‖²_{H¹} ≤ q`.

This turns a gradient-minus-value lower bound into an `H¹`-norm lower bound via
`TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq`. -/
theorem W1p.mul_norm_sq_le_of_gradient_sub_value_bound {A B P q : ℝ}
    {u : W1p mu Omega 2} (hAB : 0 ≤ A + B)
    (hlower : A * ‖W1p.gradient u‖ ^ 2 - B * ‖W1p.value u‖ ^ 2 ≤ q)
    (hu : ‖W1p.value u‖ ≤ P * ‖W1p.gradient u‖) :
    (A - B * P ^ 2) / (P ^ 2 + 1) * ‖u‖ ^ 2 ≤ q := by
  have hP : 0 < P ^ 2 + 1 := by positivity
  have hnorm := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
  have hsq : ‖W1p.value u‖ ^ 2 ≤ P ^ 2 * ‖W1p.gradient u‖ ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg (W1p.value u)) hu
    nlinarith [this]
  refine le_trans ?_ hlower
  rw [div_mul_eq_mul_div, div_le_iff₀ hP, hnorm]
  nlinarith [mul_nonneg hAB (sub_nonneg.2 hsq)]

/-- The integral of the squared Sobolev gradient is its squared `L²` norm. -/
theorem W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (u : W1p mu Omega 2) :
    ∫ x in Omega, ‖W1p.gradient u x‖ ^ 2 ∂mu = ‖W1p.gradient u‖ ^ 2 :=
  Lp.integral_norm_sq_eq_norm_sq (W1p.gradient u)

/-- The integral of the squared Sobolev value is its squared `L²` norm. -/
theorem W1p.integral_value_sq_eq_norm_value_sq (u : W1p mu Omega 2) :
    ∫ x in Omega, (W1p.value u x) ^ 2 ∂mu = ‖W1p.value u‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.value u)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp [Real.norm_eq_abs, sq_abs])

/-- On the whole space, the integral of the squared Sobolev value is its squared `L²` norm. -/
theorem W1p.integral_value_sq_eq_norm_value_sq_top (u : W1p mu ⊤ 2) :
    ∫ x, (W1p.value u x) ^ 2 ∂mu = ‖W1p.value u‖ ^ 2 := by
  simpa using W1p.integral_value_sq_eq_norm_value_sq u

/-- The `L²` norm of the value of `u ∈ W^{1,2}(Ω)` on a subset of `Ω` is at most the norm of
`u`. -/
theorem W1p.sqrt_setIntegral_value_sq_le_norm (u : W1p mu Omega 2) {s : Set E}
    (hs : s ⊆ (Omega : Set E)) :
    √(∫ x in s, W1p.value u x ^ 2 ∂mu) ≤ ‖u‖ := by
  have hint : Integrable (fun x => W1p.value u x ^ 2) (mu.restrict Omega) :=
    (Lp.memLp (W1p.value u)).integrable_sq
  calc √(∫ x in s, W1p.value u x ^ 2 ∂mu)
      ≤ √(∫ x in Omega, W1p.value u x ^ 2 ∂mu) :=
        Real.sqrt_le_sqrt (setIntegral_mono_set hint (ae_of_all _ fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall hs))
    _ = ‖W1p.value u‖ := by
      rw [W1p.integral_value_sq_eq_norm_value_sq, Real.sqrt_sq (norm_nonneg _)]
    _ ≤ ‖u‖ := W1p.norm_value_le u

/-- The `L²` pairing of the value components of two Sobolev functions, as an integral over `Ω`. -/
theorem W1p.inner_value_eq_setIntegral (u v : W1p mu Omega 2) :
    ⟪W1p.value u, W1p.value v⟫_ℝ = ∫ x in Omega, W1p.value u x * W1p.value v x ∂mu := by
  rw [L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp [RCLike.inner_apply, mul_comm])

/-- The integral of `f ∈ L²(Ω)` against a function `F` is the `L²(Ω)` pairing of `f` with any
Sobolev function whose value is `F`. -/
theorem W1p.setIntegral_mul_eq_inner_value_of_ae_eq {u : W1p mu Omega 2} {F : E → ℝ}
    (hu : W1p.value u =ᵐ[mu.restrict Omega] F) (f : Lp ℝ 2 (mu.restrict Omega)) :
    ∫ x in Omega, f x * F x ∂mu = ⟪f, W1p.value u⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu] with x hx
  simp [hx, mul_comm]

/-- Convergence in the first-order Sobolev norm is equivalent to convergence of both the
value and the weak gradient in `Lᵖ`. -/
theorem W1p.tendsto_iff_value_gradient {I : Type*} {l : Filter I}
    {v : I → W1p mu Omega p} {u : W1p mu Omega p} :
    Filter.Tendsto v l (nhds u) ↔
      Filter.Tendsto (fun i => W1p.value (v i)) l (nhds (W1p.value u)) ∧
      Filter.Tendsto (fun i => W1p.gradient (v i)) l (nhds (W1p.gradient u)) := by
  refine ⟨fun h => ⟨(W1p.valueL.continuous.tendsto u).comp h,
    (W1p.gradientL.continuous.tendsto u).comp h⟩, fun ⟨hv, hg⟩ => ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hv hg ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) (by simpa using hv.add hg)
  simpa only [← W1p.valueL_apply, ← W1p.gradientL_apply, map_sub] using
    W1p.norm_le_norm_value_add_norm_gradient (v i - u)

/-! ### Identification with weak Fréchet derivatives -/

section WeakDerivIdentification

variable [FiniteDimensional ℝ E]

/-- A jet belongs to `w1pSubmodule` exactly when its value component has the recorded gradient as
its weak Fréchet derivative. -/
theorem mem_w1pSubmodule_iff_hasWeakFDerivOn (J : Sobolev1JetLp mu Omega p) :
    J ∈ w1pSubmodule mu Omega p ↔
      HasWeakFDerivOn mu Omega (Sobolev1JetLp.value J)
        (Sobolev1JetLp.candidateWeakFDeriv J) := by
  rw [w1pSubmodule, ClosedSubmodule.mem_comap,
    mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn, fst_toWeakDerivStepJet,
    ContinuousLinearMap.id_apply]
  have hderiv : (WithLp.snd (toWeakDerivStepJet J) :
      Lp (E →L[ℝ] ℝ) p (mu.restrict Omega)) =ᵐ[mu.restrict Omega]
      Sobolev1JetLp.candidateWeakFDeriv J := by
    rw [snd_toWeakDerivStepJet]
    exact (innerSL ℝ (E := E)).coeFn_compLpL (Sobolev1JetLp.gradient J)
  exact ⟨fun h => h.congr_ae_deriv hderiv, fun h => h.congr_ae_deriv hderiv.symm⟩

/-- Construct a Sobolev function from its `Lᵖ` value and weak-gradient components. -/
def W1p.mk (u : Lp ℝ p (mu.restrict Omega)) (g : Lp E p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega u (fun x => innerSL ℝ (g x))) : W1p mu Omega p :=
  ⟨assembleSobolev1JetLp u g, (mem_w1pSubmodule_iff_hasWeakFDerivOn _).mpr (by
    rw [value_assembleSobolev1JetLp]
    convert h using 1
    funext x
    rw [Sobolev1JetLp.candidateWeakFDeriv, gradient_assembleSobolev1JetLp])⟩

/-- The value component of `W1p.mk u g h` is `u`. -/
@[simp]
theorem W1p.value_mk (u : Lp ℝ p (mu.restrict Omega)) (g : Lp E p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega u (fun x => innerSL ℝ (g x))) :
    W1p.value (W1p.mk u g h) = u :=
  value_assembleSobolev1JetLp u g

/-- The gradient component of `W1p.mk u g h` is `g`. -/
@[simp]
theorem W1p.gradient_mk (u : Lp ℝ p (mu.restrict Omega)) (g : Lp E p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega u (fun x => innerSL ℝ (g x))) :
    W1p.gradient (W1p.mk u g h) = g :=
  gradient_assembleSobolev1JetLp u g

/-- The value-gradient pair represented by an element of `W1p` satisfies the weak derivative
identity. -/
theorem W1p.hasWeakFDerivOn (u : W1p mu Omega p) :
    HasWeakFDerivOn mu Omega (W1p.value u)
      (fun x => innerSL ℝ (W1p.gradient u x)) :=
  (mem_w1pSubmodule_iff_hasWeakFDerivOn u.val).mp u.property

/-- The weak gradient of a Sobolev function is locally integrable on the domain, as its value
component is. -/
theorem W1p.locallyIntegrableOn_gradient (u : W1p mu Omega p) :
    LocallyIntegrableOn (W1p.gradient u : E → E) (Omega : Set E) mu :=
  Lp.locallyIntegrableOn (W1p.gradient u) Fact.out

/-- **An `Lᵖ` function with an `Lᵖ` weak derivative is a Sobolev function.** If `u` and a weak
derivative `D` of `u` on `Ω` both lie in `Lᵖ(Ω)`, then `u` is represented by an element of
`W^{1,p}(Ω)` whose weak gradient is the field of vectors dual to `D`. -/
theorem W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn {u : E → ℝ} {D : E → E →L[ℝ] ℝ}
    (hu : MemLp u p (mu.restrict Omega)) (hD : MemLp D p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega u D) :
    ∃ v : W1p mu Omega p, W1p.value v =ᵐ[mu.restrict Omega] u ∧
      W1p.gradient v =ᵐ[mu.restrict Omega]
        fun x => (InnerProductSpace.toDual ℝ E).symm (D x) := by
  have hg : MemLp (fun x => (InnerProductSpace.toDual ℝ E).symm (D x)) p (mu.restrict Omega) :=
    hD.of_le ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_aestronglyMeasurable
      hD.aestronglyMeasurable) (ae_of_all _ fun x => by simp)
  refine ⟨W1p.mk (hu.toLp u) (hg.toLp _)
    ((h.congr_ae hu.coeFn_toLp.symm).congr_ae_deriv ?_), ?_, ?_⟩
  · filter_upwards [hg.coeFn_toLp] with x hx
    ext w
    rw [hx, innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]
  · rw [W1p.value_mk]
    exact hu.coeFn_toLp
  · rw [W1p.gradient_mk]
    exact hg.coeFn_toLp

/-- The extended norm of a Sobolev function is at most `‖u‖_{Lᵖ} + ‖D‖_{Lᵖ}` whenever its value
agrees almost everywhere with `u` and its weak gradient with the dual of `D`. -/
theorem W1p.enorm_le_eLpNorm_add_eLpNorm_of_ae_eq {v : W1p mu Omega p} {u : E → ℝ}
    {D : E → E →L[ℝ] ℝ} (hv : W1p.value v =ᵐ[mu.restrict Omega] u)
    (hg : W1p.gradient v =ᵐ[mu.restrict Omega]
      fun x => (InnerProductSpace.toDual ℝ E).symm (D x)) :
    ‖v‖ₑ ≤ eLpNorm u p (mu.restrict Omega) + eLpNorm D p (mu.restrict Omega) := by
  have hDm : AEStronglyMeasurable D (mu.restrict Omega) := by
    simpa using (InnerProductSpace.toDual ℝ E).continuous.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (W1p.gradient v)).congr hg)
  refine (W1p.enorm_le_enorm_value_add_enorm_gradient v).trans_eq ?_
  rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae hv]
  exact congrArg _ (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) hDm
    (hg.mono fun x hx => by rw [hx, LinearIsometryEquiv.norm_map]))

/-- A Sobolev function is integrable near every point of its (open) domain. -/
theorem W1p.integrableAtFilter_value_of_mem (u : W1p mu Omega p) {x : E}
    (hx : x ∈ (Omega : Set E)) : IntegrableAtFilter (W1p.value u) (nhds x) mu := by
  simpa [nhdsWithin_eq_nhds.2 (Omega.isOpen.mem_nhds hx)] using
    (W1p.hasWeakFDerivOn u).locallyIntegrableOn x hx

section
variable [BorelSpace E]

/-- **A Sobolev function vanishing on an open subset has vanishing weak gradient there.** The
weak gradient is determined almost everywhere by the function on every open set
(`TauCeti.HasWeakFDerivOn.ae_eq`), and the zero function has zero weak gradient. -/
theorem W1p.gradient_ae_eq_zero_of_value_ae_eq_zero {V : Opens E} (hV : V ≤ Omega)
    {u : W1p mu Omega p} (hu : ∀ᵐ x ∂mu.restrict (V : Set E), W1p.value u x = 0) :
    ∀ᵐ x ∂mu.restrict (V : Set E), W1p.gradient u x = 0 := by
  have hzero : HasWeakFDerivOn mu V (W1p.value u) 0 :=
    hasWeakFDerivOn_zero.congr_ae (by filter_upwards [hu] with x hx; exact hx.symm)
  filter_upwards [((W1p.hasWeakFDerivOn u).mono hV).ae_eq hzero] with x hx
  have h0 : innerSL ℝ (W1p.gradient u x) = innerSL ℝ (0 : E) := by
    rw [map_zero]
    simpa using hx
  exact innerSL_inj.1 h0

/-- **A Sobolev function vanishing on an open subset has vanishing jet there.** Both the value
and, by `TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero`, the weak gradient vanish. -/
theorem W1p.coe_ae_eq_zero_of_value_ae_eq_zero {V : Opens E} (hV : V ≤ Omega)
    {u : W1p mu Omega p} (hu : ∀ᵐ x ∂mu.restrict (V : Set E), W1p.value u x = 0) :
    ∀ᵐ x ∂mu.restrict (V : Set E), (u : Sobolev1JetLp mu Omega p) x = 0 := by
  have hgrad := W1p.gradient_ae_eq_zero_of_value_ae_eq_zero hV hu
  have hvalApply := (ae_restrict_iff' Omega.isOpen.measurableSet).1 (W1p.value_apply_ae u)
  have hgradApply := (ae_restrict_iff' Omega.isOpen.measurableSet).1 (W1p.gradient_apply_ae u)
  rw [ae_restrict_iff' V.isOpen.measurableSet] at hu hgrad ⊢
  filter_upwards [hu, hgrad, hvalApply, hgradApply] with x hv hg hv' hg' hxV
  exact (WithLp.ext_iff _).2 (Prod.ext ((hv' (hV hxV)).symm.trans (hv hxV))
    ((hg' (hV hxV)).symm.trans (hg hxV)))

/-- **The jet of a Sobolev function vanishes off the support of any representative of its value.**
If the value of `u` agrees almost everywhere on `Ω` with `f`, then outside `tsupport f` the value
vanishes on the open set `Ω ∖ tsupport f`, hence so does the whole jet
(`TauCeti.W1p.coe_ae_eq_zero_of_value_ae_eq_zero`). -/
theorem W1p.coe_ae_eq_zero_of_not_mem_tsupport {u : W1p mu Omega p} {f : E → ℝ}
    (hu : W1p.value u =ᵐ[mu.restrict (Omega : Set E)] f) :
    ∀ᵐ x ∂mu.restrict (Omega : Set E),
      x ∉ tsupport f → (u : Sobolev1JetLp mu Omega p) x = 0 := by
  let V : Opens E := ⟨(tsupport f)ᶜ ∩ (Omega : Set E),
    (isClosed_tsupport f).isOpen_compl.inter Omega.isOpen⟩
  have hV : ∀ᵐ x ∂mu.restrict (V : Set E), W1p.value u x = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.inter_subset_right :
        (V : Set E) ⊆ Omega) hu, ae_restrict_mem V.isOpen.measurableSet] with x hx hxV
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport hxV.1
  have hjet := W1p.coe_ae_eq_zero_of_value_ae_eq_zero
    (Set.inter_subset_right : (V : Set E) ⊆ Omega) hV
  rw [ae_restrict_iff' V.isOpen.measurableSet] at hjet
  rw [ae_restrict_iff' Omega.isOpen.measurableSet]
  filter_upwards [hjet] with x hx hxΩ hxt
  exact hx ⟨hxt, hxΩ⟩

/-- **The weak gradient of a Sobolev function vanishing off a closed set vanishes off it.**  If
`u ∈ W^{1,p}(Ω)` vanishes almost everywhere outside a closed set `K`, then so does its weak
gradient, because `u` vanishes on the open set `Ω \ K`. -/
theorem W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed {K : Set E}
    {u : W1p mu Omega p} (hK : IsClosed K)
    (hu : ∀ᵐ x ∂mu.restrict (Omega : Set E), x ∉ K → W1p.value u x = 0) :
    ∀ᵐ x ∂mu.restrict (Omega : Set E), x ∉ K → W1p.gradient u x = 0 := by
  have hmeas : MeasurableSet (Omega : Set E) := Omega.isOpen.measurableSet
  have humu : ∀ᵐ x ∂mu, x ∈ (Omega : Set E) → x ∉ K → W1p.value u x = 0 :=
    (ae_restrict_iff' hmeas).1 hu
  set V : Opens E := ⟨(Omega : Set E) \ K, Omega.isOpen.sdiff hK⟩
  have hVmeas : MeasurableSet (V : Set E) := V.isOpen.measurableSet
  have hvalV : ∀ᵐ x ∂mu.restrict (V : Set E), W1p.value u x = 0 := by
    rw [ae_restrict_iff' hVmeas]
    filter_upwards [humu] with x hx hxV
    exact hx hxV.1 hxV.2
  have hgradV := (ae_restrict_iff' hVmeas).1
    (W1p.gradient_ae_eq_zero_of_value_ae_eq_zero (V := V) Set.sdiff_subset hvalV)
  rw [ae_restrict_iff' hmeas]
  filter_upwards [hgradV] with x hx hxO hxK
  exact hx ⟨hxO, hxK⟩

/-- Two Sobolev functions are equal when their `Lᵖ` value components are equal.  Uniqueness of
weak derivatives determines the gradient component. -/
@[ext]
theorem W1p.ext_value {u v : W1p mu Omega p} (hvalue : W1p.value u = W1p.value v) : u = v := by
  apply W1p.ext hvalue
  apply Lp.ext
  have hderiv :
      (fun x => innerSL ℝ (W1p.gradient u x)) =ᵐ[mu.restrict Omega]
        fun x => innerSL ℝ (W1p.gradient v x) := by
    apply (W1p.hasWeakFDerivOn u).ae_eq
    simpa only [hvalue] using W1p.hasWeakFDerivOn v
  filter_upwards [hderiv] with x hx
  exact innerSL_inj.mp hx

/-- On the whole space, two Sobolev functions are equal when their values agree almost everywhere
for the ambient measure. -/
theorem W1p.ext_value_ae_top {u v : W1p mu (⊤ : Opens E) p}
    (hvalue : W1p.value u =ᵐ[mu] W1p.value v) : u = v :=
  W1p.ext_value (Lp.ext (by rwa [Measure.ae_restrict_coe_opens_top]))

/-- The `Lᵖ` value projection of `W^{1,p}(Ω)` is injective. -/
theorem W1p.valueL_injective :
    Function.Injective (W1p.valueL (mu := mu) (Omega := Omega) (p := p)) :=
  fun _ _ h => W1p.ext_value (by simpa only [W1p.valueL_apply] using h)

section Const

variable [IsFiniteMeasure (mu.restrict (Omega : Set E))]

/-- On a domain of finite measure, the constant function `c` as an element of `W^{1,p}(Ω)`. Its
weak gradient is `0`. -/
def W1p.const (c : ℝ) : W1p mu Omega p :=
  W1p.mk (Lp.const p (mu.restrict Omega) c) 0 <| by
    have hconst : HasWeakFDerivOn mu Omega (fun _ : E => c) 0 :=
      hasWeakFDerivOn_iff.2 fun _ => hasWeakLineDerivOn_const c
    refine (hconst.congr_ae (Lp.coeFn_const p _ c).symm).congr_ae_deriv ?_
    filter_upwards [Lp.coeFn_zero E p (mu.restrict Omega)] with x hx
    rw [hx, Pi.zero_apply, Pi.zero_apply, map_zero]

/-- The value component of the constant Sobolev function `c` is the constant `c` in `Lᵖ`. -/
@[simp]
theorem W1p.value_const (c : ℝ) :
    W1p.value (W1p.const c : W1p mu Omega p) = Lp.const p (mu.restrict Omega) c :=
  W1p.value_mk _ _ _

/-- The value of the constant Sobolev function `c` is `c` almost everywhere. -/
theorem W1p.value_const_ae (c : ℝ) :
    W1p.value (W1p.const c : W1p mu Omega p) =ᵐ[mu.restrict Omega] fun _ => c := by
  rw [W1p.value_const]
  exact Lp.coeFn_const p _ c

/-- On a nonempty open set, the value of the constant Sobolev function `c ≠ 0` is nonzero in
`Lᵖ(Ω)`. -/
theorem W1p.value_const_ne_zero (hΩ : (Omega : Set E).Nonempty) {c : ℝ} (hc : c ≠ 0) :
    W1p.value (W1p.const c : W1p mu Omega p) ≠ 0 := by
  intro h0
  have : (ae (mu.restrict (Omega : Set E))).NeBot :=
    ae_restrict_neBot.2 (Omega.isOpen.measure_ne_zero mu hΩ)
  have h : ∀ᵐ _ ∂mu.restrict (Omega : Set E), c = 0 := by
    filter_upwards [W1p.value_const_ae (mu := mu) (Omega := Omega) (p := p) c,
      Lp.coeFn_zero ℝ p (mu.restrict (Omega : Set E))] with _ hx hx0
    rw [← hx, h0, hx0, Pi.zero_apply]
  obtain ⟨-, h⟩ := h.exists
  exact hc h

/-- The weak gradient of a constant Sobolev function is `0`. -/
@[simp]
theorem W1p.gradient_const (c : ℝ) : W1p.gradient (W1p.const c : W1p mu Omega p) = 0 :=
  W1p.gradient_mk _ _ _

/-- Adding a constant `c` to a Sobolev function adds `c` to its value almost everywhere. -/
theorem W1p.value_add_const_ae (u : W1p mu Omega p) (c : ℝ) :
    ∀ᵐ x ∂mu.restrict Omega, W1p.value (u + W1p.const c) x = W1p.value u x + c := by
  rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
  filter_upwards [Lp.coeFn_add (W1p.value u) (W1p.value (W1p.const c : W1p mu Omega p)),
    W1p.value_const_ae (mu := mu) (Omega := Omega) (p := p) c] with x h1 h2
  rw [h1, Pi.add_apply, h2]

/-- Adding a constant to a Sobolev function does not change its weak gradient. -/
theorem W1p.gradient_add_const (u : W1p mu Omega p) (c : ℝ) :
    W1p.gradient (u + W1p.const c) = W1p.gradient u := by
  rw [W1p.gradient_add, W1p.gradient_const, add_zero]

/-- The integral `∫_Ω u` as a continuous linear functional on `W^{1,p}(Ω)`, for `Ω` of finite
measure. -/
def W1p.integralL : W1p mu Omega p →L[ℝ] ℝ :=
  (Set.setIntegralLp (μ := mu.restrict (Omega : Set E)) (𝕜 := ℝ) Set.univ
    (measure_lt_top _ _)).comp W1p.valueL

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- `TauCeti.W1p.integralL` is the integral of the value over `Ω`. -/
@[simp]
theorem W1p.integralL_apply (u : W1p mu Omega p) :
    W1p.integralL u = ∫ x in Omega, W1p.value u x ∂mu := by
  rw [W1p.integralL, ContinuousLinearMap.comp_apply, Set.setIntegralLp_apply,
    Measure.restrict_univ, W1p.valueL_apply]

/-- The integral of a constant `c` over `Ω` is `|Ω| c`. -/
theorem W1p.integralL_const (c : ℝ) :
    W1p.integralL (W1p.const c : W1p mu Omega p) = mu.real Omega * c := by
  rw [W1p.integralL_apply, ← smul_eq_mul, ← setIntegral_const]
  exact integral_congr_ae (W1p.value_const_ae c)

/-- The `L²(Ω)` pairing of the constant Sobolev function `c` with `f` is `c ∫_Ω f`. -/
theorem W1p.inner_value_const (c : ℝ) (f : Lp ℝ 2 (mu.restrict Omega)) :
    ⟪W1p.value (W1p.const c : W1p mu Omega 2), f⟫_ℝ = c * ∫ x in Omega, f x ∂mu := by
  simp [mul_comm]

end Const

open scoped Gradient in
/-- **A `C¹` function with integrable gradient is a Sobolev function.** If `u` is `C¹` on the open
set `Ω` and both `u` and its classical gradient `∇u` lie in `Lᵖ(Ω)`, then `u` is represented by an
element of `W^{1,p}(Ω)` whose weak gradient is `∇u`. Nothing is assumed about `u` at the boundary
of `Ω`. -/
theorem W1p.exists_value_gradient_ae_eq_of_contDiffOn {u : E → ℝ} (hu : ContDiffOn ℝ 1 u Omega)
    (hv : MemLp u p (mu.restrict Omega)) (hg : MemLp (∇ u) p (mu.restrict Omega)) :
    ∃ U : W1p mu Omega p, W1p.value U =ᵐ[mu.restrict Omega] u ∧
      W1p.gradient U =ᵐ[mu.restrict Omega] ∇ u := by
  refine ⟨W1p.mk (hv.toLp u) (hg.toLp _)
    (((hasWeakFDerivOn_gradient_of_contDiffOn hu).congr_ae hv.coeFn_toLp.symm).congr_ae_deriv ?_),
    ?_, ?_⟩
  · filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
  · rw [W1p.value_mk]
    exact hv.coeFn_toLp
  · rw [W1p.gradient_mk]
    exact hg.coeFn_toLp

open scoped Gradient in
/-- **The weak gradient of a `C¹` representative is its classical gradient.** If the value of
`u ∈ W^{1,p}(Ω)` agrees almost everywhere on `Ω` with a function `v` that is `C¹` on `Ω`, then the
weak gradient of `u` is `∇v` almost everywhere on `Ω`. In particular `∇v ∈ Lᵖ(Ω)`. -/
theorem W1p.gradient_ae_eq_of_contDiffOn (u : W1p mu Omega p) {v : E → ℝ}
    (hv : ContDiffOn ℝ 1 v Omega) (huv : W1p.value u =ᵐ[mu.restrict Omega] v) :
    W1p.gradient u =ᵐ[mu.restrict Omega] ∇ v := by
  have h := ((W1p.hasWeakFDerivOn u).congr_ae huv).ae_eq
    (hasWeakFDerivOn_gradient_of_contDiffOn hv)
  filter_upwards [h] with x hx
  exact innerSL_inj.mp hx

open scoped Gradient in
/-- **A `C¹` representative has an `Lᵖ` derivative.** If the value of `u ∈ W^{1,p}(Ω)` agrees
almost everywhere on `Ω` with a function `v` that is `C¹` on `Ω`, then `Dv ∈ Lᵖ(Ω)`. -/
theorem W1p.memLp_fderiv_of_contDiffOn (u : W1p mu Omega p) {v : E → ℝ}
    (hv : ContDiffOn ℝ 1 v Omega) (huv : W1p.value u =ᵐ[mu.restrict Omega] v) :
    MemLp (fderiv ℝ v) p (mu.restrict Omega) :=
  ((InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
    ((Lp.memLp (W1p.gradient u)).ae_eq (W1p.gradient_ae_eq_of_contDiffOn u hv huv))).ae_eq
    (ae_of_all _ fun _ ↦ toDual_gradient)

open scoped Gradient in
/-- **A `C¹` function is a Sobolev function on compactly contained subdomains.** If `u` is `C¹`
on an open set `U` and `Ω` lies in a compact subset `K` of `U`, then `u` is represented by an
element of `W^{1,p}(Ω)` whose weak gradient is the classical gradient `∇u`. -/
theorem W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact {u : E → ℝ} {U K : Set E}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) (hK : IsCompact K) (hΩK : (Omega : Set E) ⊆ K)
    (hKU : K ⊆ U) :
    ∃ v : W1p mu Omega p, W1p.value v =ᵐ[mu.restrict Omega] u ∧
      W1p.gradient v =ᵐ[mu.restrict Omega] ∇ u := by
  have hgrad : ContinuousOn (∇ u) U :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hu.continuousOn_fderiv_of_isOpen hU le_rfl)
  exact W1p.exists_value_gradient_ae_eq_of_contDiffOn (hu.mono (hΩK.trans hKU))
    ((hu.continuousOn.mono hKU).memLp_restrict_of_subset_isCompact hK Omega.isOpen.measurableSet
      hΩK p)
    ((hgrad.mono hKU).memLp_restrict_of_subset_isCompact hK Omega.isOpen.measurableSet hΩK p)

open scoped Gradient in
/-- **A function `C¹` up to the boundary is a Sobolev function.** If `Ω` has compact closure, `u`
has derivative `du x` at every point of `Ω`, and `u` and `du` are continuous on the closure of `Ω`,
then `u` is represented by an element of `W^{1,p}(Ω)` whose weak gradient is the classical
gradient `∇u`. -/
theorem W1p.exists_value_gradient_ae_eq_of_hasFDerivAt_of_continuousOn_closure {u : E → ℝ}
    {du : E → E →L[ℝ] ℝ} (hΩ : IsCompact (closure (Omega : Set E)))
    (hu : ContinuousOn u (closure Omega)) (hdu : ContinuousOn du (closure Omega))
    (hder : ∀ x ∈ Omega, HasFDerivAt u (du x) x) :
    ∃ v : W1p mu Omega p, W1p.value v =ᵐ[mu.restrict Omega] u ∧
      W1p.gradient v =ᵐ[mu.restrict Omega] ∇ u := by
  have hC : ContDiffOn ℝ 1 u Omega := by
    rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_fderiv_of_isOpen Omega.isOpen]
    refine ⟨fun x hx ↦ (hder x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact (hdu.mono subset_closure).congr fun x hx ↦ (hder x hx).fderiv
  have hG : ContinuousOn (fun x ↦ (InnerProductSpace.toDual ℝ E).symm (du x)) (closure Omega) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn hdu
  have hgrad : MemLp (∇ u) p (mu.restrict Omega) := by
    refine (hG.memLp_restrict_of_subset_isCompact hΩ Omega.isOpen.measurableSet subset_closure
      p).ae_eq ?_
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [toDual_gradient, LinearIsometryEquiv.apply_symm_apply]
    exact (hder x hx).fderiv.symm
  exact W1p.exists_value_gradient_ae_eq_of_contDiffOn hC
    (hu.memLp_restrict_of_subset_isCompact hΩ Omega.isOpen.measurableSet subset_closure p) hgrad

open scoped Gradient in
/-- **A continuous linear functional is a Sobolev function on a bounded domain.** If `Ω` is
bounded, then `ℓ : E →L[ℝ] ℝ` is represented by an element of `W^{1,p}(Ω)` whose weak gradient is
the constant vector `(InnerProductSpace.toDual ℝ E).symm ℓ` dual to `ℓ`. -/
theorem W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (hΩ : Bornology.IsBounded (Omega : Set E)) (ℓ : StrongDual ℝ E) :
    ∃ v : W1p mu Omega p, W1p.value v =ᵐ[mu.restrict Omega] ℓ ∧
      W1p.gradient v =ᵐ[mu.restrict Omega] fun _ => (InnerProductSpace.toDual ℝ E).symm ℓ := by
  have hgrad : ∇ (ℓ : E → ℝ) = fun _ => (InnerProductSpace.toDual ℝ E).symm ℓ :=
    gradient_eq fun _ => hasGradientAt_iff_hasFDerivAt.2 (by simpa using ℓ.hasFDerivAt)
  simpa only [hgrad] using W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact isOpen_univ
    ℓ.contDiff.contDiffOn hΩ.isCompact_closure subset_closure (Set.subset_univ _)

open scoped Gradient in
/-- **A compactly supported `C¹` function is a Sobolev function on the whole space.** It is
represented by an element of `W^{1,p}(E)` whose weak gradient is the classical gradient `∇u`, and
whose value and gradient components have the `Lᵖ` norms of `u` and of `∇u`. -/
theorem W1p.exists_value_gradient_ae_eq_of_hasCompactSupport {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (hus : HasCompactSupport u) :
    ∃ v : W1p mu ⊤ p, W1p.value v =ᵐ[mu] u ∧ W1p.gradient v =ᵐ[mu] ∇ u ∧
      ‖W1p.value v‖ = (eLpNorm u p mu).toReal ∧ ‖W1p.gradient v‖ = (eLpNorm (∇ u) p mu).toReal := by
  have hμ : mu.restrict ((⊤ : Opens E) : Set E) = mu := by simp
  obtain ⟨v, hv, hg⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn (p := p) hu.contDiffOn
    (by rw [hμ]; exact hu.continuous.memLp_of_hasCompactSupport hus)
    (by rw [hμ]; exact hus.memLp_gradient hu)
  refine ⟨v, by simpa only [hμ] using hv, by simpa only [hμ] using hg, ?_, ?_⟩
  · rw [Lp.norm_def, eLpNorm_congr_ae hv, hμ]
  · rw [Lp.norm_def, eLpNorm_congr_ae hg, hμ]

end

end WeakDerivIdentification

section Coordinate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}

/-- **A coordinate function is a Sobolev function on a bounded domain.** If `Ω` is a bounded
subset of `EuclideanSpace ℝ ι`, then the coordinate `x ↦ xᵢ` is represented by an element of
`W^{1,p}(Ω)` whose weak gradient is the constant basis vector `eᵢ`. -/
theorem W1p.exists_value_gradient_ae_eq_apply
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (i : ι) :
    ∃ v : W1p mu Omega p, W1p.value v =ᵐ[mu.restrict Omega] (fun x => x i) ∧
      W1p.gradient v =ᵐ[mu.restrict Omega] fun _ => EuclideanSpace.single i 1 := by
  simpa using W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := mu) (p := p) hΩ
    (EuclideanSpace.proj i)

end Coordinate

section Exponent

variable {q : ENNReal} [Fact (1 <= q)] [IsFiniteMeasure (mu.restrict (Omega : Set E))]

/-- On a domain of finite measure, `W^{1,q}(Ω) ⊆ W^{1,p}(Ω)` for `p ≤ q`: the value and the
weak gradient of `u ∈ W^{1,q}(Ω)` are also in `Lᵖ(Ω)`, and are still related by the weak
derivative identity. -/
def W1p.ofExponentLE (hpq : p ≤ q) (u : W1p mu Omega q) : W1p mu Omega p :=
  ⟨⟨(u : Sobolev1JetLp mu Omega q).val, Lp.antitone hpq (u : Sobolev1JetLp mu Omega q).property⟩,
    (mem_w1pSubmodule_iff _).2 <| by
      -- the lowered jet has the value and the gradient of `u`, as functions, so the weak
      -- derivative identity transfers
      rw [← Lp.ofExponentLEL_apply (𝕜 := ℝ) hpq]
      simpa only [Sobolev1JetLp.candidateWeakFDeriv_def, Sobolev1JetLp.value_ofExponentLEL,
        Sobolev1JetLp.gradient_ofExponentLEL, Lp.coeFn_ofExponentLEL] using
        (mem_w1pSubmodule_iff (u : Sobolev1JetLp mu Omega q)).1 u.property⟩

/-- The underlying ambient `Lᵖ` jet of `W1p.ofExponentLE` is the exponent-lowered copy
`Lp.ofExponentLEL` of the underlying `L^q` jet. -/
@[simp]
theorem W1p.coe_ofExponentLE (hpq : p ≤ q) (u : W1p mu Omega q) :
    (W1p.ofExponentLE hpq u : Sobolev1JetLp mu Omega p) =
      Lp.ofExponentLEL ℝ (Sobolev1Jet E) hpq (u : Sobolev1JetLp mu Omega q) :=
  (Lp.ofExponentLEL_apply hpq _).symm

/-- Lowering the exponent sends zero to zero. -/
@[simp]
theorem W1p.ofExponentLE_zero (hpq : p ≤ q) :
    W1p.ofExponentLE hpq (0 : W1p mu Omega q) = 0 :=
  Subtype.ext (Subtype.ext rfl)

/-- Lowering the exponent preserves addition. -/
@[simp]
theorem W1p.ofExponentLE_add (hpq : p ≤ q) (u v : W1p mu Omega q) :
    W1p.ofExponentLE hpq (u + v) = W1p.ofExponentLE hpq u + W1p.ofExponentLE hpq v :=
  Subtype.ext (Subtype.ext rfl)

/-- Lowering the exponent preserves real scalar multiplication. -/
@[simp]
theorem W1p.ofExponentLE_smul (hpq : p ≤ q) (c : ℝ) (u : W1p mu Omega q) :
    W1p.ofExponentLE hpq (c • u) = c • W1p.ofExponentLE hpq u :=
  Subtype.ext (Subtype.ext rfl)

/-- Lowering the exponent from `p` to itself is the identity. -/
@[simp]
theorem W1p.ofExponentLE_self (u : W1p mu Omega p) :
    W1p.ofExponentLE (le_refl p) u = u :=
  Subtype.ext (Subtype.ext rfl)

/-- Exponent inclusions compose transitively. -/
@[simp]
theorem W1p.ofExponentLE_ofExponentLE {r : ENNReal} [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hqr : q ≤ r) (u : W1p mu Omega r) :
    W1p.ofExponentLE hpq (W1p.ofExponentLE hqr u) =
      W1p.ofExponentLE (hpq.trans hqr) u :=
  Subtype.ext (Subtype.ext rfl)

/-- On a domain of finite measure, the continuous inclusion `W^{1,q}(Ω) → W^{1,p}(Ω)` for
`p ≤ q`, with norm at most `μ(Ω) ^ (1/p - 1/q)`; it does not change the value or the weak gradient
(`TauCeti.W1p.ofExponentLE`). -/
def W1p.ofExponentLEL (hpq : p ≤ q) : W1p mu Omega q →L[ℝ] W1p mu Omega p :=
  LinearMap.mkContinuous
    { toFun := W1p.ofExponentLE hpq
      map_add' := W1p.ofExponentLE_add hpq
      map_smul' := W1p.ofExponentLE_smul hpq }
    (mu Omega ^ (1 / p.toReal - 1 / q.toReal)).toReal fun u => by
      rw [LinearMap.coe_mk, AddHom.coe_mk, ← Submodule.norm_coe, ← Submodule.norm_coe u,
        W1p.coe_ofExponentLE, ← Measure.restrict_apply_univ]
      exact Lp.norm_ofExponentLEL_apply_le hpq _

/-- The continuous inclusion `TauCeti.W1p.ofExponentLEL` applies `TauCeti.W1p.ofExponentLE`. -/
theorem W1p.ofExponentLEL_apply (hpq : p ≤ q) (u : W1p mu Omega q) :
    W1p.ofExponentLEL hpq u = W1p.ofExponentLE hpq u :=
  (rfl)

/-- The value of the image of a Sobolev function is the `Lᵖ` copy of its value. -/
@[simp]
theorem W1p.value_ofExponentLEL (hpq : p ≤ q) (u : W1p mu Omega q) :
    W1p.value (W1p.ofExponentLEL hpq u) = Lp.ofExponentLEL ℝ ℝ hpq (W1p.value u) := by
  rw [W1p.ofExponentLEL_apply, W1p.value_coe, W1p.value_coe, W1p.coe_ofExponentLE,
    Sobolev1JetLp.value_ofExponentLEL]

/-- The weak gradient of the image of a Sobolev function is the `Lᵖ` copy of its weak gradient. -/
@[simp]
theorem W1p.gradient_ofExponentLEL (hpq : p ≤ q) (u : W1p mu Omega q) :
    W1p.gradient (W1p.ofExponentLEL hpq u) = Lp.ofExponentLEL ℝ E hpq (W1p.gradient u) := by
  rw [W1p.ofExponentLEL_apply, W1p.gradient_coe, W1p.gradient_coe, W1p.coe_ofExponentLE,
    Sobolev1JetLp.gradient_ofExponentLEL]

/-- Lowering the exponent does not change the value of a Sobolev function, as a function. -/
@[simp]
theorem W1p.coeFn_value_ofExponentLE (hpq : p ≤ q) (u : W1p mu Omega q) :
    ⇑(W1p.value (W1p.ofExponentLE hpq u)) = ⇑(W1p.value u) := by
  rw [← W1p.ofExponentLEL_apply, W1p.value_ofExponentLEL, Lp.coeFn_ofExponentLEL]

/-- Lowering the exponent does not change the weak gradient of a Sobolev function, as a
function. -/
@[simp]
theorem W1p.coeFn_gradient_ofExponentLE (hpq : p ≤ q) (u : W1p mu Omega q) :
    ⇑(W1p.gradient (W1p.ofExponentLE hpq u)) = ⇑(W1p.gradient u) := by
  rw [← W1p.ofExponentLEL_apply, W1p.gradient_ofExponentLEL, Lp.coeFn_ofExponentLEL]

/-- Lowering the exponent is injective. -/
theorem W1p.ofExponentLEL_injective (hpq : p ≤ q) :
    Function.Injective (W1p.ofExponentLEL (mu := mu) (Omega := Omega) hpq) := fun u v h =>
  Subtype.ext <| Lp.ofExponentLEL_injective (𝕜 := ℝ) hpq <| by
    rw [← W1p.coe_ofExponentLE hpq, ← W1p.coe_ofExponentLE hpq, ← W1p.ofExponentLEL_apply hpq,
      ← W1p.ofExponentLEL_apply hpq, h]

/-- The operator norm of `W^{1,q}(Ω) → W^{1,p}(Ω)` is at most `μ(Ω) ^ (1/p - 1/q)`. -/
theorem W1p.opNorm_ofExponentLEL_le (hpq : p ≤ q) :
    ‖W1p.ofExponentLEL (mu := mu) (Omega := Omega) hpq‖ ≤
      (mu Omega ^ (1 / p.toReal - 1 / q.toReal)).toReal := by
  rw [W1p.ofExponentLEL]
  exact LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

/-- Lowering the exponent multiplies the `W^{1,p}` norm by at most `μ(Ω) ^ (1/p - 1/q)`. -/
theorem W1p.norm_ofExponentLEL_apply_le (hpq : p ≤ q) (u : W1p mu Omega q) :
    ‖W1p.ofExponentLEL hpq u‖ ≤ (mu Omega ^ (1 / p.toReal - 1 / q.toReal)).toReal * ‖u‖ :=
  (W1p.ofExponentLEL (mu := mu) (Omega := Omega) hpq).le_of_opNorm_le
    (W1p.opNorm_ofExponentLEL_le hpq) u

/-- **Logarithmic convexity of the `W^{1,p}` norms.** If `p, q ≤ r` and
`1 / q = (1 - θ) / p + θ / r` with `0 ≤ θ ≤ 1`, then the `W^{1,q}` norm of `u ∈ W^{1,r}(Ω)` is at
most its `W^{1,p}` norm to the power `1 - θ` times its `W^{1,r}` norm to the power `θ`. -/
theorem W1p.norm_ofExponentLEL_le_norm_rpow_mul_norm_rpow {r : ENNReal} [Fact (1 ≤ r)]
    (hpr : p ≤ r) (hqr : q ≤ r) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * p⁻¹ + ENNReal.ofReal θ * r⁻¹) (u : W1p mu Omega r) :
    ‖W1p.ofExponentLEL hqr u‖ ≤ ‖W1p.ofExponentLEL hpr u‖ ^ (1 - θ) * ‖u‖ ^ θ := by
  rw [← Submodule.norm_coe (W1p.ofExponentLEL hqr u),
    ← Submodule.norm_coe (W1p.ofExponentLEL hpr u), ← Submodule.norm_coe u,
    W1p.ofExponentLEL_apply, W1p.ofExponentLEL_apply,
    W1p.coe_ofExponentLE, W1p.coe_ofExponentLE]
  exact Lp.norm_ofExponentLEL_le_norm_rpow_mul_norm_rpow hpr hqr hθ hq _

end Exponent

section Real

variable {mu : Measure ℝ} [mu.IsAddHaarMeasure] {Omega : Opens ℝ}

/-- On a domain in `ℝ`, the weak gradient of a Sobolev class is its weak derivative in the
direction `1`. -/
theorem W1p.hasWeakLineDerivOn_one (u : W1p mu Omega p) :
    HasWeakLineDerivOn mu Omega (W1p.value u) (W1p.gradient u) 1 := by
  simpa using (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (1 : ℝ)

/-- On a domain in `ℝ`, the Dirichlet form `∫_Ω u' v'` is the `L²` inner product of the weak
gradients. -/
theorem W1p.setIntegral_gradient_mul_gradient_eq_inner (u v : W1p mu Omega 2) :
    ∫ x in Omega, W1p.gradient u x * W1p.gradient v x ∂mu =
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by
  rw [L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [mul_comm])

/-- On a domain in `ℝ`, the Dirichlet form `∫_Ω u' v'` is additive in its left argument up to
subtraction. -/
theorem W1p.setIntegral_gradient_sub_mul_gradient (u u' v : W1p mu Omega 2) :
    ∫ x in Omega, W1p.gradient (u - u') x * W1p.gradient v x ∂mu =
      (∫ x in Omega, W1p.gradient u x * W1p.gradient v x ∂mu) -
        ∫ x in Omega, W1p.gradient u' x * W1p.gradient v x ∂mu := by
  rw [W1p.setIntegral_gradient_mul_gradient_eq_inner,
    W1p.setIntegral_gradient_mul_gradient_eq_inner, W1p.setIntegral_gradient_mul_gradient_eq_inner,
    W1p.gradient_sub, inner_sub_left]

end Real

end TauCeti
