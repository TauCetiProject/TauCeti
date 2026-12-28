/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Index
public import TauCeti.Analysis.PDE.Vortex.Kernel.Projection
public import TauCeti.Analysis.PDE.Vortex.ParameterDerivative.ExpWeight
public import TauCeti.Analysis.PDE.Vortex.RightInverse
public import TauCeti.Analysis.PDE.Vortex.WindowEstimate
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.PDE.Vortex.DerivativeDecay
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Exp
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.MeasureTheory.Function.LpSeminorm.Restrict
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Weighted estimates for the parameter derivatives of the vortex splitting

At a plane vortex `x` with `L∞` class `a`, the realization `L_a : H¹(ℂ)⁴ → L²(ℂ; ℝ⁴)` of the
gauge-fixed operator (`sobolevGaugeFixedOperator`) is Fredholm and onto. Its kernel projection `π`
along the `L²`-orthogonal complement (`ContinuousLinearMap.orthogonalKerProjection`) and its
right inverse `Q` with values in that complement (`ContinuousLinearMap.orthogonalRightInverse`)
split every `y ∈ H¹` as `y = π y + Q (L_a y)`. Along a family of coefficients `a(p)`, such as the
vortices of a family of divisors, `π` and `Q` depend smoothly on `p`. Gluing plane vortices into
solutions of the four-dimensional equations uses these operators and their derivatives in `p` on
errors that decay exponentially away from the vortex cores, measured with the weight
`exp(c ρ)`, `ρ(z) = √(1 + |z|²)`, `|c| < 1/2`. This file proves the weighted `L²` estimates for
`π`, `Q` and their first and second derivatives in `p`, and the weighted Sobolev estimates for
the first derivatives, with constants that depend only on the degree `m`, a radius `R₀`
containing the zeros, and `c` (and, for the Sobolev estimates, the order and a bound on the
derivatives of the vortex). They hold uniformly over a window of divisors, collisions included,
and their size is proportional to the size of the derivatives of the coefficient. Here `‖g‖_c`
denotes the weighted norm `‖exp(c ρ) g‖₂` of the values of `g`.

* **The splitting.** The kernel of `L_a` is the weak `L²` kernel (`sobolevGaugeFixedKernelEquiv`),
  whose elements decay at every rate below `1/2` uniformly over the window
  (`exists_forall_eLpNorm_exp_mul_smul_le_of_mem_weakGaugeFixedKernel_of_forall_mem_norm_le`), so
  `‖k‖_c ≤ K ‖k‖₂` on the kernel of `L_a`
  (`exists_forall_eLpNorm_exp_mul_smul_le_of_mem_ker_of_forall_mem_norm_le`). The values of
  `Q f` are the weak solution of `L_x y = f` orthogonal to that kernel, so the weighted estimate
  for the weak right inverse (`exists_forall_eLpNorm_exp_mul_smul_le_of_forall_mem_norm_le`)
  applies to them. This gives
  `‖Q f‖_c ≤ K ‖f‖_c`
  (`exists_forall_eLpNorm_exp_mul_smul_orthogonalRightInverse_le_of_forall_mem_norm_le`)
  and `‖π e‖_c ≤ K ‖e‖_c`
  (`exists_forall_eLpNorm_exp_mul_smul_orthogonalKerProjection_le_of_forall_mem_norm_le`).
* **The derivatives.** Write `π'`, `Q'` for the derivatives of `π`, `Q` along `v` and `b` for the
  derivative of the coefficient. The derivative of `L_a` is the zeroth-order operator
  `T' y = Z(b, y)` (`fderiv_sobolevGaugeFixedOperator_comp_apply`), so `‖T' y‖_c ≤ ‖Z‖ ‖b‖∞ ‖y‖_c`.
  The components of `π' e` and `Q' f` orthogonal to the kernel are `-Q T' π e` and `-Q T' Q f`,
  and their kernel components are determined by the pairings with the kernel
  `⟪π' e, k⟫ = -⟪e - π e, Q T' k⟫` and `⟪Q' f, k⟫ = ⟪Q f, Q T' k⟫`
  (`ContinuousLinearMap.IsFredholm.sub_orthogonalKerProjection_fderiv_orthogonalRightInverse_apply`,
  `ContinuousLinearMap.IsFredholm.inner_fderiv_orthogonalRightInverse_apply` and their analogues
  for `π`). For a kernel element `k` the weight costs a bounded factor at both rates `±c`, so
  moving the weight across the pairing
  (`TauCeti.eLpNorm_exp_mul_smul_le_of_sq_le_abs_inner`) bounds the kernel components. This gives
  `‖Q' f‖_c ≤ K ‖b‖∞ ‖f‖_c`
  (`exists_forall_eLpNorm_exp_mul_smul_fderiv_orthogonalRightInverse_le_of_forall_mem_norm_le`)
  and `‖π' e‖_c ≤ K ‖b‖∞ ‖e‖_c`
  (`exists_forall_eLpNorm_exp_mul_smul_fderiv_orthogonalKerProjection_le_of_forall_mem_norm_le`).
* **The adjoints.** Read through the values of the fields, `Q` is an operator on `L²(ℂ; ℝ⁴)`
  with Hilbert space adjoint `Q†`, formally `(L_a L_a*)⁻¹ L_a`. The derivative of `p ↦ Q†` is
  `(Q')†` (`fderiv_adjoint_orthogonalRightInverse_apply`, from `fderiv_clm_adjoint`). Both rates
  `±c` are allowed above, so the estimates for `Q` and `Q'` at the rate `-c` pass to their adjoints
  by duality
  (`ContinuousLinearMap.eLpNorm_exp_mul_smul_adjoint_apply_le`). This gives `‖Q† g‖_c ≤ K ‖g‖_c`
  (`exists_forall_eLpNorm_exp_mul_smul_adjoint_orthogonalRightInverse_le_of_forall_mem_norm_le`)
  and `‖(Q†)' g‖_c ≤ K ‖b‖∞ ‖g‖_c` (the same name with `fderiv_adjoint` in place of `adjoint`).
* **Weighted Sobolev estimates for the derivatives.** Suppose the derivative of the coefficient is
  the class of a smooth field `β` whose coordinates have derivatives bounded by `M` through order
  `k`. Differentiating `L Q = 1` and `L π = 0` gives `L_x (Q' f) = -Z(b, Q f)` and
  `L_x (π' e) = -Z(b, π e)`
  (`ContinuousLinearMap.IsFredholm.apply_fderiv_orthogonalRightInverse_apply`,
  `ContinuousLinearMap.IsFredholm.apply_fderiv_orthogonalKerProjection_apply`). The weighted
  elliptic estimate with a constant uniform in the field
  (`exists_forall_exists_inclusionLp_ae_eq_and_norm_le_add_eLpNorm_exp_mul_smul`), applied to
  `Q f`, to the kernel element `π e` and then to the derivatives, together with multiplication by
  `β` on `H^k` and the weighted `L²` bounds above, gives
  `‖exp(c ρ) Q f‖_(H^(k+1)) ≤ K ‖exp(c ρ) f‖_(H^k)`
  (`exists_forall_norm_exp_mul_smul_orthogonalRightInverse_le_of_forall_mem_norm_le`),
  `‖exp(c ρ) Q' f‖_(H^(k+1)) ≤ K M ‖exp(c ρ) f‖_(H^k)`
  (`exists_forall_norm_exp_mul_smul_fderiv_orthogonalRightInverse_le_of_forall_mem_norm_le`) and
  `‖exp(c ρ) π' e‖_(H^(k+1)) ≤ K M ‖e‖_c`
  (`exists_forall_norm_exp_mul_smul_fderiv_orthogonalKerProjection_le_of_forall_mem_norm_le`),
  with `K` depending only on `m`, `R₀`, `c`, `k` and a bound on the derivatives of the vortex
  through order `k`. Sobolev norms are those of the coordinates in Mathlib's Bessel-potential
  spaces `H^s(ℂ)`. The step from the weighted `L²` bound on a solution of
  `L_a y = -∑ⱼ Z(bⱼ, eⱼ)` to its weighted Sobolev bound holds for any weight satisfying the
  weighted elliptic estimate
  (`exists_inclusionLp_ae_eq_of_sobolevGaugeFixedOperator_eq_neg_sum`, with the three terms of the
  second derivatives in `exists_inclusionLp_ae_eq_of_sobolevGaugeFixedOperator_eq_neg_add_add`),
  and so does the step from weighted `L²` bounds on `Q f` and `π e` to their weighted Sobolev bounds
  (`exists_inclusionLp_ae_eq_orthogonalRightInverse_and_norm_le`,
  `exists_inclusionLp_ae_eq_orthogonalKerProjection_and_norm_le`).
* **Weighted Sobolev estimates for the adjoints** are in
  `TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.Sobolev`.

* **Second derivatives.** For a family `a` that is `C²` at `p₀`, write `Q''` and `π''` for the
  derivatives along `w` of `p ↦ DQ(p) v` and `p ↦ Dπ(p) v`, and `a''` for that of `p ↦ Da(p) v`.
  Differentiating the identities `L Q = 1`, `L π = 0` and the orthogonality relations twice gives
  the components of `Q'' f` and `π'' e` orthogonal to the kernel, `-Q (Z(a'', g₀) + Z(Da v, g₁) +
  Z(Da w, g₂))` with `gᵢ` among `Q f`, `Q' f`, `π e`, `π' e`, and the pairings of their kernel
  components with a kernel element `k` as sums of three pairings involving `Q (Z(·, k))` and `π' k`
  (`IsFredholm.sub_orthogonalKerProjection_fderiv_fun_fderiv_orthogonalRightInverse_apply`,
  `ContinuousLinearMap.IsFredholm.inner_fderiv_fun_fderiv_orthogonalRightInverse_apply` and their
  analogues for `π`). Moving the weight across each pairing
  (`TauCeti.eLpNorm_exp_mul_smul_le_of_sq_le_sum_abs_inner`), with the first-derivative estimates
  at both rates `±c`, gives
  `‖exp(c ρ) Q'' f‖₂ ≤ K (‖a''‖∞ + ‖Da v‖∞ ‖Da w‖∞) ‖exp(c ρ) f‖₂`
  (`exists_forall_eLpNorm_exp_mul_smul_fderiv_fun_fderiv_orthogonalRightInverse_le`) and
  `‖exp(c ρ) π'' e‖₂ ≤ K (‖a''‖∞ + ‖Da v‖∞ ‖Da w‖∞) ‖exp(c ρ) e‖₂`
  (`exists_forall_eLpNorm_exp_mul_smul_fderiv_fun_fderiv_orthogonalKerProjection_le`), with `K`
  depending only on `m`, `R₀` and `c`.

* **The second derivative of the adjoints.** The derivative `(Q†)''` along `w` of
  `p ↦ D(Q†)(p) v` is the adjoint of `Q''`, and its weighted `L²` and Sobolev estimates are in
  `TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.Second`.

The weighted Sobolev versions of the second derivative estimates for `Q` and `π` are in
`TauCeti.Analysis.PDE.Vortex.SecondParameterDerivative`. The weighted `L²` estimates for the
derivatives of every order along curves are in
`TauCeti.Analysis.PDE.Vortex.ParameterDerivative.IteratedDeriv`
(`exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le` and
`exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le`), with their
weighted Sobolev versions. Those for the adjoints are in
`TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.IteratedDeriv`.

The weighted `L²` estimates for the first and second derivatives are proved for an arbitrary
exponential weight in `TauCeti.Analysis.PDE.Vortex.ParameterDerivative.ExpWeight`, from the
estimates for the kernel and for `Q` at both rates; this file supplies those inputs for the radial
weight. Their counterparts with the weight centred on the zeros, uniform over the whole moduli
space, are in `TauCeti.Analysis.PDE.Vortex.ParameterDerivative.ZeroCentred`.

## References

* C. H. Taubes, *Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex MeasureTheory Filter TopologicalSpace ContinuousLinearMap BesselPotentialSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace ContDiff BesselPotentialSpace

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

/-! ### The splitting at a vortex of a window -/

/-- **Exponential decay of the kernel of the realization, uniformly over a window of divisors.**
For every degree `m`, radius `R₀` and rate `c < 1/2` there is a constant `K` with the following
property, where `ρ(z) = √(1 + |z|²)`. Let `x` be a smooth plane vortex with the degree-`m` end
framing whose zeros lie in the closed disc of radius `R₀` and whose coordinates have bounded
derivatives of every order, and let `a` be its `L∞` class. Then the values of every element `k` of
the kernel of the realization `L_a : H¹(ℂ)⁴ → L²(ℂ; ℝ⁴)` satisfy `‖exp(c ρ) k‖₂ ≤ K ‖k‖₂`. -/
theorem exists_forall_eLpNorm_exp_mul_smul_le_of_mem_ker_of_forall_mem_norm_le
    (m : ℕ) (R₀ : ℝ) {c : ℝ} (hc : c < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤, a =ᵐ[μ⊤] x →
      ∀ k ∈ (sobolevGaugeFixedOperator a).ker,
        eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues k z) 2 volume ≤
          K * eLpNorm (sobolevFieldValues k) 2 volume := by
  obtain ⟨K, hK⟩ :=
    exists_forall_eLpNorm_exp_mul_smul_le_of_mem_weakGaugeFixedKernel_of_forall_mem_norm_le m R₀
      hc
  exact ⟨K, fun x D hx hbound hsol hframe hD hD₀ a hax k hk ↦
    eLpNorm_exp_mul_smul_sobolevFieldValues_le_of_mem_ker hx.continuous hax
      (hK x D hx hbound hsol hframe hD hD₀) hk⟩

/-- **The weighted estimate for the orthogonal right inverse, uniformly over a window of
divisors.** For every degree `m`, radius `R₀` and rate `|c| < 1/2` there is a constant `K` with the
following property, where `ρ(z) = √(1 + |z|²)`. Let `x` be a smooth plane vortex with the
degree-`m` end framing whose zeros lie in the closed disc of radius `R₀`, let `a` be its `L∞`
class, and let `Q` be the right inverse of the realization `L_a : H¹(ℂ)⁴ → L²(ℂ; ℝ⁴)` with values
`L²`-orthogonal to its kernel. Then `‖exp(c ρ) Q f‖₂ ≤ K ‖exp(c ρ) f‖₂` for every `f ∈ L²`, where
either side may be infinite. -/
theorem exists_forall_eLpNorm_exp_mul_smul_orthogonalRightInverse_le_of_forall_mem_norm_le
    (m : ℕ) (R₀ : ℝ) {c : ℝ} (hc : |c| < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤, a =ᵐ[μ⊤] x →
      ∀ f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤,
        eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues
          (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator a) f) z) 2 volume ≤
            K * eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) 2 volume := by
  have : (μ⊤).IsAddHaarMeasure := by
    rw [Measure.restrict_coe_opens_top]
    infer_instance
  obtain ⟨K, hK⟩ := exists_forall_eLpNorm_exp_mul_smul_le_of_forall_mem_norm_le (μ := μ⊤) m R₀ hc
  exact ⟨K, fun x D hx hsol hframe hD hD₀ a hax ↦
    eLpNorm_exp_mul_smul_orthogonalRightInverse_le_of_integral_inner_gaugeFixedAdjoint_eq hx hsol
      hframe hax (hK x D hx hsol hframe hD hD₀)⟩

/-- The weighted estimates for the kernel of the realization and for its orthogonal right inverse,
at the rates `c` and `-c`, with constants common to a window of divisors, in the volume restricted
to the plane. -/
theorem exists_forall_ker_and_orthogonalRightInverse_le (m : ℕ) (R₀ : ℝ) {c : ℝ}
    (hc : |c| < 1 / 2) :
    ∃ kc kn qc qn : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤, a =ᵐ[μ⊤] x →
      (∀ k ∈ (sobolevGaugeFixedOperator a).ker, eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) •
        sobolevFieldValues k z) 2 μ⊤ ≤ kc * eLpNorm (sobolevFieldValues k) 2 μ⊤) ∧
      (∀ k ∈ (sobolevGaugeFixedOperator a).ker, eLpNorm (fun z ↦ Real.exp (-c * √(1 + ‖z‖ ^ 2)) •
        sobolevFieldValues k z) 2 μ⊤ ≤ kn * eLpNorm (sobolevFieldValues k) 2 μ⊤) ∧
      (∀ g, eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues
        (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator a) g) z) 2 μ⊤ ≤
          qc * eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • g z) 2 μ⊤) ∧
      (∀ g, eLpNorm (fun z ↦ Real.exp (-c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues
        (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator a) g) z) 2 μ⊤ ≤
          qn * eLpNorm (fun z ↦ Real.exp (-c * √(1 + ‖z‖ ^ 2)) • g z) 2 μ⊤) := by
  obtain ⟨kc, hkc⟩ :=
    exists_forall_eLpNorm_exp_mul_smul_le_of_mem_ker_of_forall_mem_norm_le m R₀
      ((le_abs_self c).trans_lt hc)
  obtain ⟨kn, hkn⟩ :=
    exists_forall_eLpNorm_exp_mul_smul_le_of_mem_ker_of_forall_mem_norm_le m R₀
      ((neg_le_abs c).trans_lt hc)
  obtain ⟨qc, hqc⟩ :=
    exists_forall_eLpNorm_exp_mul_smul_orthogonalRightInverse_le_of_forall_mem_norm_le m R₀ hc
  obtain ⟨qn, hqn⟩ :=
    exists_forall_eLpNorm_exp_mul_smul_orthogonalRightInverse_le_of_forall_mem_norm_le m R₀
      (c := -c) (by rwa [abs_neg])
  refine ⟨kc, kn, qc, qn, fun x D hx hbound hsol hframe hD hD₀ a hax ↦
    ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun g ↦ ?_, fun g ↦ ?_⟩⟩ <;>
    simp only [eLpNorm_restrict_coe_opens_top]
  exacts [hkc x D hx hbound hsol hframe hD hD₀ a hax k hk,
    hkn x D hx hbound hsol hframe hD hD₀ a hax k hk, hqc x D hx hsol hframe hD hD₀ a hax g,
    hqn x D hx hsol hframe hD hD₀ a hax g]

/-- **The weighted estimate for the orthogonal kernel projection, uniformly over a window of
divisors.** For every degree `m`, radius `R₀` and rate `|c| < 1/2` there is a constant `K` with the
following property, where `ρ(z) = √(1 + |z|²)`. Let `x` be a smooth plane vortex with the
degree-`m` end framing whose zeros lie in the closed disc of radius `R₀` and whose coordinates have
bounded derivatives of every order, let `a` be its `L∞` class, and let `π` be the projection of
`H¹(ℂ)⁴` onto the kernel of the realization `L_a` along its `L²`-orthogonal complement. Then every
`e ∈ H¹(ℂ)⁴` satisfies `‖exp(c ρ) π e‖₂ ≤ K ‖exp(c ρ) e‖₂`, where either side may be infinite. -/
theorem exists_forall_eLpNorm_exp_mul_smul_orthogonalKerProjection_le_of_forall_mem_norm_le
    (m : ℕ) (R₀ : ℝ) {c : ℝ} (hc : |c| < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤, a =ᵐ[μ⊤] x →
      ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
        eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues
          (orthogonalKerProjection sobolevFieldValues (sobolevGaugeFixedOperator a) e) z) 2 volume ≤
            K * eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues e z) 2
              volume := by
  obtain ⟨kc, kn, _, _, hest⟩ := exists_forall_ker_and_orthogonalRightInverse_le m R₀ hc
  refine ⟨kc * kn, fun x D hx hbound hsol hframe hD hD₀ a hax e ↦ ?_⟩
  obtain ⟨hkc, hkn, -, -⟩ := hest x D hx hbound hsol hframe hD hD₀ a hax
  simp only [← eLpNorm_restrict_coe_opens_top (volume : Measure ℂ)]
  exact eLpNorm_exp_mul_smul_orthogonalKerProjection_le hx hsol hframe hax hkc hkn e

/-- **The weighted estimate for the parameter derivative of the orthogonal right inverses,
uniformly over a window of divisors.** For every degree `m`, radius `R₀` and rate `|c| < 1/2`
there is a constant `K` with the following property, where `ρ(z) = √(1 + |z|²)`. Let `x` be a
smooth plane vortex with the degree-`m` end framing whose zeros lie in the closed disc of radius
`R₀` and whose coordinates have bounded derivatives of every order. Let `a` be a family of `L∞`
coefficients, differentiable at `p₀`, with `a p₀` the class of `x`, and let `Q p` be the right
inverse of the realization `L_(a p)` with values `L²`-orthogonal to its kernel. Then the
derivative `Q'` of `Q` at `p₀` in the direction `v` satisfies

`‖exp(c ρ) Q' f‖₂ ≤ K ‖Da(p₀) v‖∞ ‖exp(c ρ) f‖₂`

for every `f ∈ L²`, where either side may be infinite. -/
theorem exists_forall_eLpNorm_exp_mul_smul_fderiv_orthogonalRightInverse_le_of_forall_mem_norm_le
    (m : ℕ) (R₀ : ℝ) {c : ℝ} (hc : |c| < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
        {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X}, a p₀ =ᵐ[μ⊤] x →
        DifferentiableAt ℝ a p₀ → ∀ (v : X) (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤),
        eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues
          (fderiv ℝ (fun p ↦ orthogonalRightInverse sobolevFieldValues
            (sobolevGaugeFixedOperator (a p))) p₀ v f) z) 2 volume ≤
          K * ‖fderiv ℝ a p₀ v‖₊ * eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) 2
            volume := by
  obtain ⟨kc, kn, qc, qn, hest⟩ := exists_forall_ker_and_orthogonalRightInverse_le m R₀ hc
  refine ⟨kc * (qn * ‖gaugeFixedZerothOrder‖₊ * kn) * qc + qc * ‖gaugeFixedZerothOrder‖₊ * qc,
    fun x D hx hbound hsol hframe hD hD₀ X _ _ a p₀ hax ha v f ↦ ?_⟩
  obtain ⟨hkc, hkn, hqc, hqn⟩ := hest x D hx hbound hsol hframe hD hD₀ (a p₀) hax
  simp only [← eLpNorm_restrict_coe_opens_top (volume : Measure ℂ)]
  exact eLpNorm_exp_mul_smul_fderiv_orthogonalRightInverse_le (by fun_prop) hx hsol hframe hax ha
    hkc hkn hqc hqn v f

/-- **The weighted estimate for the parameter derivative of the orthogonal kernel projections,
uniformly over a window of divisors.** For every degree `m`, radius `R₀` and rate `|c| < 1/2`
there is a constant `K` with the following property, where `ρ(z) = √(1 + |z|²)`. Let `x` be a
smooth plane vortex with the degree-`m` end framing whose zeros lie in the closed disc of radius
`R₀` and whose coordinates have bounded derivatives of every order. Let `a` be a family of `L∞`
coefficients, differentiable at `p₀`, with `a p₀` the class of `x`, and let `π p` be the projection
of `H¹(ℂ)⁴` onto the kernel of the realization `L_(a p)` along its `L²`-orthogonal complement. Then
the derivative `π'` of `π` at `p₀` in the direction `v` satisfies

`‖exp(c ρ) π' e‖₂ ≤ K ‖Da(p₀) v‖∞ ‖exp(c ρ) e‖₂`

for every `e ∈ H¹(ℂ)⁴`, where either side may be infinite. -/
theorem exists_forall_eLpNorm_exp_mul_smul_fderiv_orthogonalKerProjection_le_of_forall_mem_norm_le
    (m : ℕ) (R₀ : ℝ) {c : ℝ} (hc : |c| < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
        {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X}, a p₀ =ᵐ[μ⊤] x →
        DifferentiableAt ℝ a p₀ → ∀ (v : X) (e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2),
        eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues
          (fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
            (sobolevGaugeFixedOperator (a p))) p₀ v e) z) 2 volume ≤
          K * ‖fderiv ℝ a p₀ v‖₊ *
            eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues e z) 2 volume := by
  obtain ⟨kc, kn, qc, qn, hest⟩ := exists_forall_ker_and_orthogonalRightInverse_le m R₀ hc
  obtain ⟨kπ, hkπ⟩ :=
    exists_forall_eLpNorm_exp_mul_smul_orthogonalKerProjection_le_of_forall_mem_norm_le
      m R₀ hc
  refine ⟨kc * (qn * ‖gaugeFixedZerothOrder‖₊ * kn) * (1 + kπ) + qc * ‖gaugeFixedZerothOrder‖₊ * kπ,
    fun x D hx hbound hsol hframe hD hD₀ X _ _ a p₀ hax ha v e ↦ ?_⟩
  obtain ⟨hkc, hkn, hqc, hqn⟩ := hest x D hx hbound hsol hframe hD hD₀ (a p₀) hax
  have hkπ' := hkπ x D hx hbound hsol hframe hD hD₀ (a p₀) hax
  simp only [← eLpNorm_restrict_coe_opens_top (volume : Measure ℂ)] at hkπ' ⊢
  exact eLpNorm_exp_mul_smul_fderiv_orthogonalKerProjection_le (by fun_prop) hx hsol hframe hax ha
    hkc hkn hqc hqn hkπ' v e

/-! ### The weighted estimates for the second parameter derivatives -/

/-- **The weighted estimate for the second parameter derivative of the orthogonal right inverses,
uniformly over a window of divisors.** For every degree `m`, radius `R₀` and rate `|c| < 1/2`
there is a constant `K` with the following property, where `ρ(z) = √(1 + |z|²)`. Let `x` be a
smooth plane vortex with the degree-`m` end framing whose zeros lie in the closed disc of radius
`R₀` and whose coordinates have bounded derivatives of every order. Let `a` be a family of `L∞`
coefficients, `C²` at `p₀`, with `a p₀` the class of `x`, and let `Q p` be the right inverse of
the realization `L_(a p)` with values `L²`-orthogonal to its kernel. Write `Q''` for the derivative
at `p₀` along `w` of `p ↦ DQ(p) v` and `a''` for that of `p ↦ Da(p) v`. Then

`‖exp(c ρ) Q'' f‖₂ ≤ K (‖a''‖∞ + ‖Da(p₀) v‖∞ ‖Da(p₀) w‖∞) ‖exp(c ρ) f‖₂`

for every `f ∈ L²`, where either side may be infinite. -/
theorem exists_forall_eLpNorm_exp_mul_smul_fderiv_fun_fderiv_orthogonalRightInverse_le
    (m : ℕ) (R₀ : ℝ) {c : ℝ} (hc : |c| < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
        {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X}, a p₀ =ᵐ[μ⊤] x →
        ContDiffAt ℝ 2 a p₀ → ∀ (v w : X) (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤),
        eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues
          (fderiv ℝ (fun p ↦ fderiv ℝ (fun p ↦ orthogonalRightInverse sobolevFieldValues
            (sobolevGaugeFixedOperator (a p))) p v f) p₀ w) z) 2 volume ≤
          K * (‖fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w‖₊ +
            ‖fderiv ℝ a p₀ v‖₊ * ‖fderiv ℝ a p₀ w‖₊) *
            eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) 2 volume := by
  obtain ⟨kc, kn, qc, qn, hest⟩ := exists_forall_ker_and_orthogonalRightInverse_le m R₀ hc
  obtain ⟨KQ, hKQ⟩ :=
    exists_forall_eLpNorm_exp_mul_smul_fderiv_orthogonalRightInverse_le_of_forall_mem_norm_le
      m R₀ hc
  obtain ⟨Kπ, hKπ⟩ :=
    exists_forall_eLpNorm_exp_mul_smul_fderiv_orthogonalKerProjection_le_of_forall_mem_norm_le
      m R₀ (c := -c) (by rwa [abs_neg])
  set Z := ‖gaugeFixedZerothOrder‖₊
  refine ⟨kc * qn * Z * kn * qc + qc * Z * qc +
    2 * (kc * qn * Z * Kπ * kn * qc + kc * Kπ * kn * KQ + qc * Z * KQ),
    fun x D hx hbound hsol hframe hD hD₀ X _ _ a p₀ hax ha v w f ↦ ?_⟩
  obtain ⟨hkc, hkn, hqc, hqn⟩ := hest x D hx hbound hsol hframe hD hD₀ (a p₀) hax
  have hd : DifferentiableAt ℝ a p₀ := ha.differentiableAt (by simp)
  have hQ' := hKQ x D hx hbound hsol hframe hD hD₀ hax hd
  have hπ' := hKπ x D hx hbound hsol hframe hD hD₀ hax hd
  simp only [← eLpNorm_restrict_coe_opens_top (volume : Measure ℂ)] at hQ' hπ' ⊢
  exact eLpNorm_exp_mul_smul_fderiv_fun_fderiv_orthogonalRightInverse_le (by fun_prop) hx hsol
    hframe hax ha hkc hkn hqc hqn hQ' hπ' v w f

/-- **The weighted estimate for the second parameter derivative of the orthogonal kernel
projections, uniformly over a window of divisors.** For every degree `m`, radius `R₀` and rate
`|c| < 1/2` there is a constant `K` with the following property, where `ρ(z) = √(1 + |z|²)`. Let
`x` be a smooth plane vortex with the degree-`m` end framing whose zeros lie in the closed disc of
radius `R₀` and whose coordinates have bounded derivatives of every order. Let `a` be a family of
`L∞` coefficients, `C²` at `p₀`, with `a p₀` the class of `x`, and let `π p` be the projection of
`H¹(ℂ)⁴` onto the kernel of the realization `L_(a p)` along its `L²`-orthogonal complement. Write
`π''` for the derivative at `p₀` along `w` of `p ↦ Dπ(p) v` and `a''` for that of `p ↦ Da(p) v`.
Then

`‖exp(c ρ) π'' e‖₂ ≤ K (‖a''‖∞ + ‖Da(p₀) v‖∞ ‖Da(p₀) w‖∞) ‖exp(c ρ) e‖₂`

for every `e ∈ H¹(ℂ)⁴`, where either side may be infinite. -/
theorem exists_forall_eLpNorm_exp_mul_smul_fderiv_fun_fderiv_orthogonalKerProjection_le
    (m : ℕ) (R₀ : ℝ) {c : ℝ} (hc : |c| < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
        {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X}, a p₀ =ᵐ[μ⊤] x →
        ContDiffAt ℝ 2 a p₀ → ∀ (v w : X) (e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2),
        eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues
          (fderiv ℝ (fun p ↦ fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
            (sobolevGaugeFixedOperator (a p))) p v e) p₀ w) z) 2 volume ≤
          K * (‖fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w‖₊ +
            ‖fderiv ℝ a p₀ v‖₊ * ‖fderiv ℝ a p₀ w‖₊) *
            eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues e z) 2 volume := by
  obtain ⟨kc, kn, qc, qn, hest⟩ := exists_forall_ker_and_orthogonalRightInverse_le m R₀ hc
  obtain ⟨kπ, hkπ⟩ :=
    exists_forall_eLpNorm_exp_mul_smul_orthogonalKerProjection_le_of_forall_mem_norm_le m R₀ hc
  obtain ⟨Kc, hKc⟩ :=
    exists_forall_eLpNorm_exp_mul_smul_fderiv_orthogonalKerProjection_le_of_forall_mem_norm_le
      m R₀ hc
  obtain ⟨Kn, hKn⟩ :=
    exists_forall_eLpNorm_exp_mul_smul_fderiv_orthogonalKerProjection_le_of_forall_mem_norm_le
      m R₀ (c := -c) (by rwa [abs_neg])
  set Z := ‖gaugeFixedZerothOrder‖₊
  refine ⟨kc * qn * Z * kn * (1 + kπ) + qc * Z * kπ +
    2 * (kc * qn * Z * Kn * kn * (1 + kπ) + kc * Kn * kn * Kc + qc * Z * Kc),
    fun x D hx hbound hsol hframe hD hD₀ X _ _ a p₀ hax ha v w e ↦ ?_⟩
  obtain ⟨hkc, hkn, hqc, hqn⟩ := hest x D hx hbound hsol hframe hD hD₀ (a p₀) hax
  have hd : DifferentiableAt ℝ a p₀ := ha.differentiableAt (by simp)
  have hπe := hkπ x D hx hbound hsol hframe hD hD₀ (a p₀) hax
  have hπ'c := hKc x D hx hbound hsol hframe hD hD₀ hax hd
  have hπ'n := hKn x D hx hbound hsol hframe hD hD₀ hax hd
  simp only [← eLpNorm_restrict_coe_opens_top (volume : Measure ℂ)] at hπe hπ'c hπ'n ⊢
  exact eLpNorm_exp_mul_smul_fderiv_fun_fderiv_orthogonalKerProjection_le (by fun_prop) hx hsol
    hframe hax ha hkc hkn hqc hqn hπe hπ'c hπ'n v w e

/-! ### The weighted Sobolev estimate for the parameter derivative -/

/-- **The `L∞` norm of a coefficient with bounded derivatives.** If `b` is the class of a field
`β` whose coordinates have derivatives bounded by `M` through order `k`, as in the hypotheses of
the weighted Sobolev estimates below, then `0 ≤ M` and `‖b‖∞ ≤ 2 M`. Only the order-zero bound
is used; the general coordinatewise bound is
`MeasureTheory.Lp.norm_le_sqrt_card_mul_of_ae_norm_apply_le`. -/
theorem nonneg_and_norm_le_two_mul_of_ae_eq_of_forall_norm_iteratedFDeriv_le {k : ℕ}
    {b : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {β : ℂ → EuclideanSpace ℝ (Fin 4)} {M : ℝ}
    (hb : b =ᵐ[μ⊤] β) (hβb : ∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β z i) z‖ ≤ M) :
    0 ≤ M ∧ ‖b‖ ≤ 2 * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hβb 0 0 (Nat.zero_le k) 0)
  refine ⟨hM, (Lp.norm_le_sqrt_card_mul_of_ae_norm_apply_le hM (hb.mono fun z hz i ↦ hz ▸ by
    simpa only [norm_iteratedFDeriv_zero] using hβb i 0 (Nat.zero_le k) z)).trans_eq ?_⟩
  norm_num [Real.sqrt_eq_iff_mul_self_eq_of_pos]

/-- **The coordinates of the zeroth-order term.** For every order `k` there is a constant `C` with
the following property. If `β` is a smooth field whose coordinates have derivatives bounded by `M`
through order `k`, and `u : Fin 4 → H^(k+1)(ℂ)` are coordinates of a field `Y`, then
`-Z(β, Y)` has coordinates `W : Fin 4 → H^k(ℂ)` with `‖W‖ ≤ C M ‖u‖`. -/
theorem exists_forall_exists_inclusionLp_ae_eq_neg_gaugeFixedZerothOrder (k : ℕ) :
    ∃ C ≥ 0, ∀ β : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ β → ∀ M : ℝ,
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β z i) z‖ ≤ M) →
      ∀ (Y : ℂ → EuclideanSpace ℝ (Fin 4)) (u : Fin 4 → H^{(k : ℝ) + 1}(ℂ)),
      (∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume] fun z ↦ (Y z a : ℂ)) →
      ∃ W : Fin 4 → H^{(k : ℝ)}(ℂ),
        (∀ a, ⇑(inclusionLp (Nat.cast_nonneg k) (W a)) =ᵐ[volume]
          fun z ↦ ((-gaugeFixedZerothOrder (β z) (Y z)) a : ℂ)) ∧ ‖W‖ ≤ C * M * ‖u‖ := by
  obtain ⟨C, hC, hCb⟩ := exists_forall_exists_inclusionLp_ae_eq_add_mulVec (le_refl k)
  refine ⟨C, hC, fun β hβ M hβb Y u hu ↦ ?_⟩
  have hZ (i j : Fin 4) :=
    contDiff_and_norm_iteratedFDeriv_gaugeFixedZerothOrderMatrix_le hβ hβb i j
  have hk : (k : ℝ) ≤ k + 1 := by linarith
  -- `-Z(β, Y)` is `0 + A Y` for the matrix `A = -gaugeFixedZerothOrderMatrix β`.
  obtain ⟨W, hW, hWn⟩ := hCb (fun i j z ↦ -gaugeFixedZerothOrderMatrix (β z) i j)
    (fun i j ↦ (hZ i j).1.neg) M
    (fun i j n hn z ↦ (norm_iteratedFDeriv_fun_neg _ n z).trans_le ((hZ i j).2 n hn z)) Y 0
    (fun a ↦ inclusion hk (u a)) 0 (fun a ↦ by rw [inclusionLp_inclusion]; exact hu a)
    (fun a ↦ by simpa [Pi.zero_def] using Lp.coeFn_zero ℂ 2 volume)
  refine ⟨W, fun a ↦ (hW a).trans (.of_forall fun z ↦ ?_), hWn.trans ?_⟩
  · simp [gaugeFixedZerothOrder_apply, Finset.sum_neg_distrib]
  · rw [norm_zero, zero_add]
    have hM : 0 ≤ M := (norm_nonneg _).trans (hβb 0 0 (Nat.zero_le k) 0)
    gcongr
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun a ↦
      (norm_inclusion_apply_le hk _).trans (norm_le_pi_norm u a)

/-- **The coordinates of the zeroth-order term.** For every order `k` there is a constant `C` with
the following property. Let `b` be the `L∞` class of a smooth field `β` whose coordinates have
derivatives bounded by `M` through order `k`, let `φ : ℂ → ℝ` be any weight, such as
`ρ(z) = √(1 + |z|²)`, and let `u : Fin 4 → H^(k+1)(ℂ)` be coordinates of `exp(c φ) y` for some
`y ∈ L²`. Then `exp(c φ) Z(b, y)` has coordinates `W : Fin 4 → H^k(ℂ)` with `‖W‖ ≤ C M ‖u‖`. -/
theorem exists_forall_exists_inclusionLp_ae_eq_holderL (k : ℕ) :
    ∃ C ≥ 0, ∀ (b : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) (β : ℂ → EuclideanSpace ℝ (Fin 4))
      (M c : ℝ) {φ : ℂ → ℝ}, b =ᵐ[μ⊤] β → ContDiff ℝ ∞ β →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β z i) z‖ ≤ M) →
      ∀ (y : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (u : Fin 4 → H^{(k : ℝ) + 1}(ℂ)),
      (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • y z) i : ℂ)) →
      ∃ W : Fin 4 → H^{(k : ℝ)}(ℂ),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (W i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 b y z) i : ℂ)) ∧
        ‖W‖ ≤ C * M * ‖u‖ := by
  obtain ⟨C, hC, hCb⟩ := exists_forall_exists_inclusionLp_ae_eq_neg_gaugeFixedZerothOrder k
  refine ⟨C, hC, fun b β M c φ hb hβ hβb y u hu ↦ ?_⟩
  -- `exp(c φ) Z(β, y)` is minus `-Z(β, exp(c φ) y)`.
  obtain ⟨W, hW, hWn⟩ := hCb β hβ M hβb _ u hu
  refine ⟨-W, fun i ↦ ?_, by rwa [norm_neg]⟩
  rw [Pi.neg_apply]
  filter_upwards [coeFn_inclusionLp_neg_ae_eq _ (hW i),
    (coeFn_holder (r := 2) gaugeFixedZerothOrder b y).filter_mono
      (ae_mono (Measure.restrict_coe_opens_top _).ge),
    hb.filter_mono (ae_mono (Measure.restrict_coe_opens_top _).ge)] with z h₁ h₂ h₃
  rw [h₁, holderL_apply_apply, h₂, h₃, map_smul, PiLp.neg_apply, ofReal_neg, neg_neg]

/-- **The weighted Sobolev estimate for a solution of `L_a y = -∑ⱼ Z(bⱼ, eⱼ)`, for any weight.**
Let `x` be a continuous field with `L∞` class `a`, let `φ` be a real function and `c` a rate, and
suppose that `x` and the weight `exp(c φ)` satisfy the weighted elliptic estimate with constant
`K₁`: every square-integrable weak solution `y` of `L_x y = f` with `exp(c φ) y` square
integrable and coordinates `v` of `exp(c φ) f` in `H^k` has coordinates `u` of `exp(c φ) y` in
`H^(k+1)` with `‖u‖ ≤ K₁ (‖v‖ + ‖exp(c φ) y‖₂)`. Let `C` be a constant for multiplication by the
zeroth-order term, as given by `exists_forall_exists_inclusionLp_ae_eq_neg_gaugeFixedZerothOrder`.
For `j < l` let `bⱼ` be the class of a smooth field `βⱼ` whose coordinates have derivatives bounded
by `Mⱼ` through order `k`. Let `eⱼ, y ∈ H¹(ℂ)⁴` with `L_a y = -∑ⱼ Z(bⱼ, eⱼ)`, where the
coordinates of `exp(c φ) eⱼ` are given by `u₀ⱼ : Fin 4 → H^(k+1)(ℂ)` and `‖exp(c φ) y‖₂ ≤ N`.
Then the coordinates of `exp(c φ) y` are given by some `u : Fin 4 → H^(k+1)(ℂ)` with
`‖u‖ ≤ K₁ (C + 1) (∑ⱼ Mⱼ ‖u₀ⱼ‖ + N)`. This is the step shared by the weighted Sobolev estimates
for the parameter derivatives of the right inverse and of the kernel projection, which differ in
the weight and in where `K₁` comes from. -/
theorem exists_inclusionLp_ae_eq_of_sobolevGaugeFixedOperator_eq_neg_sum {k l : ℕ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : Continuous x) {φ : ℂ → ℝ} {c K₁ C : ℝ}
    (hK₁ : 0 ≤ K₁)
    (hK₁b : ∀ f y : ℂ → EuclideanSpace ℝ (Fin 4), MemLp f 2 volume → MemLp y 2 volume →
      (∀ η, ContDiff ℝ 2 η → HasCompactSupport η →
        ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ = ∫ z, ⟪f z, η z⟫) →
      MemLp (fun z ↦ Real.exp (c * φ z) • y z) 2 volume →
      ∀ v : Fin 4 → H^{(k : ℝ)}(ℂ),
      (∀ a, ⇑(inclusionLp (Nat.cast_nonneg k) (v a)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • f z) a : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • y z) a : ℂ)) ∧
        ‖u‖ ≤ K₁ * (‖v‖ + (eLpNorm (fun z ↦ Real.exp (c * φ z) • y z) 2 volume).toReal))
    (hC : 0 ≤ C) (hCb : ∀ β : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ β → ∀ M : ℝ,
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β z i) z‖ ≤ M) →
      ∀ (Y : ℂ → EuclideanSpace ℝ (Fin 4)) (u : Fin 4 → H^{(k : ℝ) + 1}(ℂ)),
      (∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume] fun z ↦ (Y z a : ℂ)) →
      ∃ W : Fin 4 → H^{(k : ℝ)}(ℂ),
        (∀ a, ⇑(inclusionLp (Nat.cast_nonneg k) (W a)) =ᵐ[volume]
          fun z ↦ ((-gaugeFixedZerothOrder (β z) (Y z)) a : ℂ)) ∧ ‖W‖ ≤ C * M * ‖u‖)
    {a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} (hax : a =ᵐ[μ⊤] x)
    {b : Fin l → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤}
    {β : Fin l → ℂ → EuclideanSpace ℝ (Fin 4)} {M : Fin l → ℝ}
    (hb : ∀ j, b j =ᵐ[μ⊤] β j) (hβ : ∀ j, ContDiff ℝ ∞ (β j))
    (hβb : ∀ j i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β j z i) z‖ ≤ M j)
    {e : Fin l → Fin 4 → W1p (volume : Measure ℂ) ⊤ 2} {y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2}
    {u₀ : Fin l → Fin 4 → H^{(k : ℝ) + 1}(ℂ)}
    (hu₀ : ∀ j i, ⇑(inclusionLp (by positivity) (u₀ j i)) =ᵐ[volume]
      fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues (e j) z) i : ℂ))
    (hTy : sobolevGaugeFixedOperator a y =
      -∑ j, gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (b j) (sobolevFieldValues (e j)))
    {N : ℝ} (hym : MemLp (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues y z) 2 volume)
    (hyn : (eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues y z) 2 volume).toReal ≤ N) :
    ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
      (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues y z) i : ℂ)) ∧
      ‖u‖ ≤ K₁ * (C + 1) * (∑ j, M j * ‖u₀ j‖ + N) := by
  have hM (j : Fin l) : 0 ≤ M j := (norm_nonneg _).trans (hβb j 0 0 (Nat.zero_le k) 0)
  have hN : 0 ≤ N := ENNReal.toReal_nonneg.trans hyn
  set G := -∑ j, gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (b j) (sobolevFieldValues (e j)) with hG
  -- The coordinates of each `-Z(βⱼ, exp(c φ) eⱼ)`, and their sum, those of `exp(c φ) G`.
  choose W hW hWn using fun j ↦ hCb (β j) (hβ j) (M j) (hβb j) _ (u₀ j) (hu₀ j)
  have hGz : ∀ᵐ z ∂volume,
      G z = -∑ j, gaugeFixedZerothOrder (β j z) (sobolevFieldValues (e j) z) := by
    have hae := (((Lp.coeFn_neg _).trans (Lp.coeFn_finsetSum Finset.univ fun j ↦
      gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (b j) (sobolevFieldValues (e j))).neg).filter_mono
        (ae_mono (Measure.restrict_coe_opens_top _).ge))
    filter_upwards [hae, ae_all_iff.2 fun j ↦ (gaugeFixedZerothOrder.coeFn_holder (r := 2) (b j)
      (sobolevFieldValues (e j))).filter_mono (ae_mono (Measure.restrict_coe_opens_top _).ge),
      ae_all_iff.2 fun j ↦ (hb j).filter_mono (ae_mono (Measure.restrict_coe_opens_top _).ge)]
      with z h₁ h₂ h₃
    rw [hG, h₁, Pi.neg_apply, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [holderL_apply_apply, h₂ j, h₃ j]
  have hWG : ∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) ((∑ j, W j) i)) =ᵐ[volume]
      fun z ↦ ((Real.exp (c * φ z) • G z) i : ℂ) := fun i ↦ by
    rw [Finset.sum_apply, map_sum]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun j ↦ inclusionLp (Nat.cast_nonneg k) (W j i),
      ae_all_iff.2 fun j ↦ hW j i, hGz] with z h₁ h₂ h₃
    rw [h₁, Finset.sum_apply, h₃, smul_neg, Finset.smul_sum]
    simp only [h₂, PiLp.neg_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, map_smul,
      Complex.ofReal_neg, Complex.ofReal_sum, Finset.sum_neg_distrib]
  -- `y` solves `L_x y = G` weakly, and the weighted elliptic estimate concludes.
  obtain ⟨u, hu, hun⟩ := hK₁b G _
    ((Lp.memLp G).mono_measure (Measure.restrict_coe_opens_top _).ge)
    ((Lp.memLp _).mono_measure (Measure.restrict_coe_opens_top _).ge) (fun η hη hηc ↦ by
      rw [integral_inner_sobolevFieldValues_gaugeFixedAdjoint hx hax y hη hηc, hTy])
    hym (∑ j, W j) hWG
  have hWs : ‖∑ j, W j‖ ≤ C * ∑ j, M j * ‖u₀ j‖ :=
    (norm_sum_le _ _).trans <| by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ (hWn j).trans_eq (mul_assoc _ _ _)
  have hS : 0 ≤ ∑ j, M j * ‖u₀ j‖ := Finset.sum_nonneg fun j _ ↦ by have := hM j; positivity
  refine ⟨u, hu, hun.trans ?_⟩
  calc K₁ * (‖∑ j, W j‖ + _) ≤ K₁ * (C * ∑ j, M j * ‖u₀ j‖ + N) := by gcongr
    _ ≤ K₁ * ((C + 1) * (∑ j, M j * ‖u₀ j‖ + N)) := by gcongr; nlinarith
    _ = K₁ * (C + 1) * (∑ j, M j * ‖u₀ j‖ + N) := by ring

/-- **The weighted Sobolev estimate for a solution of the twice differentiated equation, for any
weight.** Let `x` be a continuous field with `L∞` class `a p₀`, let `φ` be a real function and `c`
a rate, and suppose that `x` and the weight `exp(c φ)` satisfy the weighted elliptic estimate with
constant `K₁`, and that `C` is a constant for multiplication by the zeroth-order term, as in
`exists_inclusionLp_ae_eq_of_sobolevGaugeFixedOperator_eq_neg_sum`. Let `Da(p₀) v`, `Da(p₀) w` and
the derivative `a''` along `w` of `p ↦ Da(p) v` be the classes of smooth fields whose coordinates
have derivatives bounded through order `k` by `Mv`, `Mw` and `M₂`. Let `y` solve
`L_(a p₀) y = -(Z(a'', e₁) + Z(Da v, e₂) + Z(Da w, e₃))`, where the coordinates of `exp(c φ) eⱼ`
are given by `uⱼ : Fin 4 → H^(k+1)(ℂ)` with `‖u₁‖ ≤ A N`, `‖u₂‖ ≤ S Mw N` and `‖u₃‖ ≤ S Mv N`,
and let `‖exp(c φ) y‖₂ ≤ K₂ (‖a''‖∞ + ‖Da v‖∞ ‖Da w‖∞) ‖g‖₂` with `‖g‖₂ ≤ G N`. Then the
coordinates of `exp(c φ) y` are given by some `u : Fin 4 → H^(k+1)(ℂ)` with
`‖u‖ ≤ 4 K₁ (C + 1) (A + S + K₂ G) (M₂ + Mv Mw) N`. This is the step shared by the weighted
Sobolev estimates for the second derivatives of the right inverse and of the kernel projection,
with the weight centred at the origin in `TauCeti.Analysis.PDE.Vortex.SecondParameterDerivative`
and centred on the zeros in `TauCeti.Analysis.PDE.Vortex.ParameterDerivative.ZeroCentred.Second`.
-/
theorem exists_inclusionLp_ae_eq_of_sobolevGaugeFixedOperator_eq_neg_add_add {k : ℕ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : Continuous x) {φ : ℂ → ℝ} {c K₁ C : ℝ}
    (hK₁ : 0 ≤ K₁)
    (hK₁b : ∀ f y : ℂ → EuclideanSpace ℝ (Fin 4), MemLp f 2 volume → MemLp y 2 volume →
      (∀ η, ContDiff ℝ 2 η → HasCompactSupport η →
        ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ = ∫ z, ⟪f z, η z⟫) →
      MemLp (fun z ↦ Real.exp (c * φ z) • y z) 2 volume →
      ∀ v : Fin 4 → H^{(k : ℝ)}(ℂ),
      (∀ a, ⇑(inclusionLp (Nat.cast_nonneg k) (v a)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • f z) a : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • y z) a : ℂ)) ∧
        ‖u‖ ≤ K₁ * (‖v‖ + (eLpNorm (fun z ↦ Real.exp (c * φ z) • y z) 2 volume).toReal))
    (hC : 0 ≤ C) (hCb : ∀ β : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ β → ∀ M : ℝ,
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β z i) z‖ ≤ M) →
      ∀ (Y : ℂ → EuclideanSpace ℝ (Fin 4)) (u : Fin 4 → H^{(k : ℝ) + 1}(ℂ)),
      (∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume] fun z ↦ (Y z a : ℂ)) →
      ∃ W : Fin 4 → H^{(k : ℝ)}(ℂ),
        (∀ a, ⇑(inclusionLp (Nat.cast_nonneg k) (W a)) =ᵐ[volume]
          fun z ↦ ((-gaugeFixedZerothOrder (β z) (Y z)) a : ℂ)) ∧ ‖W‖ ≤ C * M * ‖u‖)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X} (hax : a p₀ =ᵐ[μ⊤] x) {v w : X}
    {βv βw β₂ : ℂ → EuclideanSpace ℝ (Fin 4)} {Mv Mw M₂ : ℝ}
    (hbv : fderiv ℝ a p₀ v =ᵐ[μ⊤] βv) (hbw : fderiv ℝ a p₀ w =ᵐ[μ⊤] βw)
    (hb₂ : fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w =ᵐ[μ⊤] β₂)
    (hβv : ContDiff ℝ ∞ βv) (hβw : ContDiff ℝ ∞ βw) (hβ₂ : ContDiff ℝ ∞ β₂)
    (hβvb : ∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ βv z i) z‖ ≤ Mv)
    (hβwb : ∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ βw z i) z‖ ≤ Mw)
    (hβ₂b : ∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β₂ z i) z‖ ≤ M₂)
    {e₁ e₂ e₃ y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2} {u₁ u₂ u₃ : Fin 4 → H^{(k : ℝ) + 1}(ℂ)}
    (hu₁ : ∀ i, ⇑(inclusionLp (by positivity) (u₁ i)) =ᵐ[volume]
      fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues e₁ z) i : ℂ))
    (hu₂ : ∀ i, ⇑(inclusionLp (by positivity) (u₂ i)) =ᵐ[volume]
      fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues e₂ z) i : ℂ))
    (hu₃ : ∀ i, ⇑(inclusionLp (by positivity) (u₃ i)) =ᵐ[volume]
      fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues e₃ z) i : ℂ))
    (hTy : sobolevGaugeFixedOperator (a p₀) y =
      -(gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w)
          (sobolevFieldValues e₁) +
        gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (fderiv ℝ a p₀ v) (sobolevFieldValues e₂) +
        gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (fderiv ℝ a p₀ w) (sobolevFieldValues e₃)))
    {A S G N : ℝ} (hA : 0 ≤ A) (hS : 0 ≤ S) (hG : 0 ≤ G) (hN : 0 ≤ N) (hu₁n : ‖u₁‖ ≤ A * N)
    (hu₂n : ‖u₂‖ ≤ S * Mw * N) (hu₃n : ‖u₃‖ ≤ S * Mv * N) {K₂ : ℝ≥0}
    {g : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hy : eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues y z) 2 volume ≤
      K₂ * (‖fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w‖₊ +
        ‖fderiv ℝ a p₀ v‖₊ * ‖fderiv ℝ a p₀ w‖₊) * eLpNorm g 2 volume)
    (hg : eLpNorm g 2 volume ≤ ENNReal.ofReal (G * N)) :
    ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
      (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues y z) i : ℂ)) ∧
      ‖u‖ ≤ 4 * (K₁ * (C + 1)) * (A + S + K₂ * G) * (M₂ + Mv * Mw) * N := by
  -- Each `L∞` norm is at most twice the bound on the coordinates of its field.
  obtain ⟨hMv, hbv2⟩ :=
    nonneg_and_norm_le_two_mul_of_ae_eq_of_forall_norm_iteratedFDeriv_le hbv hβvb
  obtain ⟨hMw, hbw2⟩ :=
    nonneg_and_norm_le_two_mul_of_ae_eq_of_forall_norm_iteratedFDeriv_le hbw hβwb
  obtain ⟨hM₂, hb₂2⟩ :=
    nonneg_and_norm_le_two_mul_of_ae_eq_of_forall_norm_iteratedFDeriv_le hb₂ hβ₂b
  obtain ⟨hym, hyn⟩ := memLp_and_toReal_eLpNorm_le_of_eLpNorm_le_mul
    (K := K₂ * (‖fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w‖₊ +
      ‖fderiv ℝ a p₀ v‖₊ * ‖fderiv ℝ a p₀ w‖₊)) (by positivity)
    (by simpa only [ENNReal.coe_mul, ENNReal.coe_add] using hy) hg
  -- The three terms as a sum over `Fin 3`.
  obtain ⟨u, hu, hun⟩ := exists_inclusionLp_ae_eq_of_sobolevGaugeFixedOperator_eq_neg_sum hx hK₁
    hK₁b hC hCb hax
    (b := ![fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w, fderiv ℝ a p₀ v, fderiv ℝ a p₀ w])
    (β := ![β₂, βv, βw]) (M := ![M₂, Mv, Mw]) (fun j ↦ by fin_cases j; exacts [hb₂, hbv, hbw])
    (fun j ↦ by fin_cases j; exacts [hβ₂, hβv, hβw])
    (fun j ↦ by fin_cases j; exacts [hβ₂b, hβvb, hβwb]) (e := ![e₁, e₂, e₃]) (u₀ := ![u₁, u₂, u₃])
    (fun j ↦ by fin_cases j; exacts [hu₁, hu₂, hu₃]) (by
      rw [hTy, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]) hym hyn
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hun
  have hK₃ : 0 ≤ K₁ * (C + 1) := by positivity
  refine ⟨u, hu, hun.trans ?_⟩
  push_cast
  calc K₁ * (C + 1) * (M₂ * ‖u₁‖ + Mv * ‖u₂‖ + Mw * ‖u₃‖ +
        K₂ * (‖fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w‖ +
          ‖fderiv ℝ a p₀ v‖ * ‖fderiv ℝ a p₀ w‖) * (G * N)) ≤
        K₁ * (C + 1) * (M₂ * (A * N) + Mv * (S * Mw * N) + Mw * (S * Mv * N) +
          K₂ * (2 * M₂ + 2 * Mv * (2 * Mw)) * (G * N)) := by
        gcongr
    _ ≤ _ := by
        have hK₂G : 0 ≤ (K₂ : ℝ) * G := by positivity
        nlinarith [mul_nonneg (mul_nonneg hK₃ hN) (mul_nonneg hA hM₂),
          mul_nonneg (mul_nonneg hK₃ hN) (mul_nonneg hA (mul_nonneg hMv hMw)),
          mul_nonneg (mul_nonneg hK₃ hN) (mul_nonneg hS hM₂),
          mul_nonneg (mul_nonneg hK₃ hN) (mul_nonneg hS (mul_nonneg hMv hMw)),
          mul_nonneg (mul_nonneg hK₃ hN) (mul_nonneg hK₂G hM₂)]

/-- **The weighted Sobolev estimate for a solution of `L_a y = -∑ⱼ Z(bⱼ, eⱼ)`.** For every order
`k`, number `l` of terms, bound `B` and rate `c` there is a constant `K` with the following
property, where `ρ(z) = √(1 + |z|²)`. Let `x` be a smooth field with `L∞` class `a` whose
coordinates have derivatives bounded by `B` through order `k`, and for `j < l` let `bⱼ` be the
class of a smooth field `βⱼ` whose coordinates have derivatives bounded by `Mⱼ` through order `k`.
Let `eⱼ, y ∈ H¹(ℂ)⁴` with `L_a y = -∑ⱼ Z(bⱼ, eⱼ)`, where the coordinates of `exp(c ρ) eⱼ` are
given by `u₀ⱼ : Fin 4 → H^(k+1)(ℂ)` and `‖exp(c ρ) y‖₂ ≤ N`. Then the coordinates of `exp(c ρ) y`
are given by some `u : Fin 4 → H^(k+1)(ℂ)` with `‖u‖ ≤ K (∑ⱼ Mⱼ ‖u₀ⱼ‖ + N)`. The first
derivatives of the right inverse and of the kernel projection have one term, with `e₀` equal to
`Q f` or `π e`, and the second derivatives three. For any weight this is
`exists_inclusionLp_ae_eq_of_sobolevGaugeFixedOperator_eq_neg_sum`. -/
theorem exists_forall_exists_inclusionLp_ae_eq_of_sobolevGaugeFixedOperator_eq_neg_sum
    (k l : ℕ) (B c : ℝ) :
    ∃ K ≥ 0, ∀ x : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ x →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      ∀ a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤, a =ᵐ[μ⊤] x →
      ∀ (b : Fin l → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤)
        (β : Fin l → ℂ → EuclideanSpace ℝ (Fin 4)) (M : Fin l → ℝ),
      (∀ j, b j =ᵐ[μ⊤] β j) → (∀ j, ContDiff ℝ ∞ (β j)) →
      (∀ j i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β j z i) z‖ ≤ M j) →
      ∀ (e : Fin l → Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)
        (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) (u₀ : Fin l → Fin 4 → H^{(k : ℝ) + 1}(ℂ)),
      (∀ j i, ⇑(inclusionLp (by positivity) (u₀ j i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues (e j) z) i : ℂ)) →
      sobolevGaugeFixedOperator a y =
        -∑ j, gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (b j) (sobolevFieldValues (e j)) →
      ∀ N : ℝ, MemLp (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues y z) 2 volume →
      (eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues y z) 2
        volume).toReal ≤ N →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues y z) i : ℂ)) ∧
        ‖u‖ ≤ K * (∑ j, M j * ‖u₀ j‖ + N) := by
  obtain ⟨K₁, hK₁, hK₁b⟩ :=
    exists_forall_exists_inclusionLp_ae_eq_and_norm_le_add_eLpNorm_exp_mul_smul k B c
  obtain ⟨C, hC, hCb⟩ := exists_forall_exists_inclusionLp_ae_eq_neg_gaugeFixedZerothOrder k
  exact ⟨K₁ * (C + 1), by positivity, fun x hx hxb a hax b β M hb hβ hβb e y u₀ hu₀ hTy N hym hyn ↦
    exists_inclusionLp_ae_eq_of_sobolevGaugeFixedOperator_eq_neg_sum hx.continuous hK₁
      (hK₁b x hx hxb) hC hCb hax hb hβ hβb hu₀ hTy hym hyn⟩

/-- **The weighted Sobolev estimate for the orthogonal right inverse, for any weight.** Let `x` be a
smooth plane vortex with the degree-`m` end framing and `L∞` class `a`, let `φ` be a real function
and `c` a rate, and suppose that `x` and the weight `exp(c φ)` satisfy the weighted elliptic
estimate with constant `K₁ ≥ 0`, as in
`exists_inclusionLp_ae_eq_of_sobolevGaugeFixedOperator_eq_neg_sum`. Let `Q` be the right inverse of
the realization `L_a` with values `L²`-orthogonal to its kernel, and suppose
`‖exp(c φ) Q f‖₂ ≤ L ‖exp(c φ) f‖₂`. If the coordinates of `exp(c φ) f` are given by
`w : Fin 4 → H^k(ℂ)`, then those of `exp(c φ) Q f` are given by some `u : Fin 4 → H^(k+1)(ℂ)` with
`‖u‖ ≤ K₁ (1 + 4 L) ‖w‖`: the values of `Q f` solve `L_x Y = f` weakly. -/
theorem exists_inclusionLp_ae_eq_orthogonalRightInverse_and_norm_le {k m : ℕ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {φ : ℂ → ℝ} {c K₁ : ℝ} (hK₁ : 0 ≤ K₁)
    (hK₁b : ∀ f y : ℂ → EuclideanSpace ℝ (Fin 4), MemLp f 2 volume → MemLp y 2 volume →
      (∀ η, ContDiff ℝ 2 η → HasCompactSupport η →
        ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ = ∫ z, ⟪f z, η z⟫) →
      MemLp (fun z ↦ Real.exp (c * φ z) • y z) 2 volume →
      ∀ v : Fin 4 → H^{(k : ℝ)}(ℂ),
      (∀ a, ⇑(inclusionLp (Nat.cast_nonneg k) (v a)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • f z) a : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • y z) a : ℂ)) ∧
        ‖u‖ ≤ K₁ * (‖v‖ + (eLpNorm (fun z ↦ Real.exp (c * φ z) • y z) 2 volume).toReal))
    {a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} (hax : a =ᵐ[μ⊤] x) {L : ℝ≥0}
    {f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤}
    (hQ : eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
      (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator a) f) z) 2 volume ≤
        L * eLpNorm (fun z ↦ Real.exp (c * φ z) • f z) 2 volume)
    {w : Fin 4 → H^{(k : ℝ)}(ℂ)}
    (hw : ∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
      fun z ↦ ((Real.exp (c * φ z) • f z) i : ℂ)) :
    ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
      (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues
          (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator a) f) z) i : ℂ)) ∧
      ‖u‖ ≤ K₁ * (1 + 4 * L) * ‖w‖ := by
  obtain ⟨hT, hsurj⟩ := isFredholm_and_surjective_sobolevGaugeFixedOperator hx hsol hframe hax
  have hQ' := hT.isOrthogonalRightInverse_orthogonalRightInverse sobolevFieldValues_injective hsurj
  -- The values of `Q f` solve `L_x Y = f` weakly, with weighted `L²` norm at most `4 L ‖w‖`, and
  -- the weighted elliptic estimate applies.
  obtain ⟨hQm, hQn⟩ := memLp_and_toReal_eLpNorm_le_of_eLpNorm_le_mul (by positivity) hQ
    (eLpNorm_le_of_forall_inclusionLp_ae_eq (Nat.cast_nonneg k) hw)
  obtain ⟨u, hu, hun⟩ := hK₁b f _
    ((Lp.memLp f).mono_measure (Measure.restrict_coe_opens_top _).ge)
    ((Lp.memLp _).mono_measure (Measure.restrict_coe_opens_top _).ge) (fun η hη hηc ↦ by
      rw [integral_inner_sobolevFieldValues_gaugeFixedAdjoint hx.continuous hax _ hη hηc,
        hQ'.rightInverse f]) hQm w hw
  refine ⟨u, hu, hun.trans ?_⟩
  calc K₁ * (‖w‖ + _) ≤ K₁ * (‖w‖ + L * (4 * ‖w‖)) := by gcongr
    _ = K₁ * (1 + 4 * L) * ‖w‖ := by ring

/-- **The weighted Sobolev estimate for the orthogonal kernel projection, for any weight.** Let `x`
be a smooth plane vortex with the degree-`m` end framing and `L∞` class `a`, let `φ` be a real
function and `c` a rate, and suppose that `x` and the weight `exp(c φ)` satisfy the weighted
elliptic estimate with constant `K₁ ≥ 0`, as in
`exists_inclusionLp_ae_eq_of_sobolevGaugeFixedOperator_eq_neg_sum`. Let `π` be the projection onto
the kernel of `L_a` along its `L²`-orthogonal complement, and suppose
`‖exp(c φ) π e‖₂ ≤ L ‖exp(c φ) e‖₂` with `exp(c φ) e` square integrable. Then the coordinates of
`exp(c φ) π e` are given by some `u : Fin 4 → H^(k+1)(ℂ)` with `‖u‖ ≤ K₁ L ‖exp(c φ) e‖₂`: the
values of `π e` solve `L_x Y = 0` weakly. -/
theorem exists_inclusionLp_ae_eq_orthogonalKerProjection_and_norm_le {k m : ℕ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {φ : ℂ → ℝ} {c K₁ : ℝ} (hK₁ : 0 ≤ K₁)
    (hK₁b : ∀ f y : ℂ → EuclideanSpace ℝ (Fin 4), MemLp f 2 volume → MemLp y 2 volume →
      (∀ η, ContDiff ℝ 2 η → HasCompactSupport η →
        ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ = ∫ z, ⟪f z, η z⟫) →
      MemLp (fun z ↦ Real.exp (c * φ z) • y z) 2 volume →
      ∀ v : Fin 4 → H^{(k : ℝ)}(ℂ),
      (∀ a, ⇑(inclusionLp (Nat.cast_nonneg k) (v a)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • f z) a : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • y z) a : ℂ)) ∧
        ‖u‖ ≤ K₁ * (‖v‖ + (eLpNorm (fun z ↦ Real.exp (c * φ z) • y z) 2 volume).toReal))
    {a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} (hax : a =ᵐ[μ⊤] x) {L : ℝ≥0}
    {e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2}
    (he : MemLp (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 volume)
    (hπ : eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
      (orthogonalKerProjection sobolevFieldValues (sobolevGaugeFixedOperator a) e) z) 2 volume ≤
        L * eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 volume) :
    ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
      (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues
          (orthogonalKerProjection sobolevFieldValues (sobolevGaugeFixedOperator a) e) z) i :
            ℂ)) ∧
      ‖u‖ ≤ K₁ * L * (eLpNorm (fun z ↦ Real.exp (c * φ z) •
        sobolevFieldValues e z) 2 volume).toReal := by
  obtain ⟨hT, -⟩ := isFredholm_and_surjective_sobolevGaugeFixedOperator hx hsol hframe hax
  have := hT.finite_ker
  have hπ0 : sobolevGaugeFixedOperator a (orthogonalKerProjection sobolevFieldValues
      (sobolevGaugeFixedOperator a) e) = 0 :=
    (isOrthogonalKerProjection_orthogonalKerProjection sobolevFieldValues_injective _).mem_ker e
  -- `π e` is a weak solution of `L_x Y = 0` with weighted `L²` norm at most `L ‖exp(c φ) e‖₂`.
  obtain ⟨hπm, hπn⟩ := memLp_and_toReal_eLpNorm_le_of_eLpNorm_le_mul ENNReal.toReal_nonneg hπ
    (ENNReal.ofReal_toReal he.eLpNorm_lt_top.ne).ge
  obtain ⟨u, hu, hun⟩ := hK₁b (0 : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) _
    ((Lp.memLp _).mono_measure (Measure.restrict_coe_opens_top _).ge)
    ((Lp.memLp _).mono_measure (Measure.restrict_coe_opens_top _).ge) (fun η hη hηc ↦ by
      rw [integral_inner_sobolevFieldValues_gaugeFixedAdjoint hx.continuous hax _ hη hηc,
        hπ0]) hπm 0 fun i ↦ .of_forall fun z ↦ by simp
  rw [norm_zero, zero_add] at hun
  exact ⟨u, hu, hun.trans (by rw [mul_assoc]; gcongr)⟩

/-- **The weighted Sobolev estimate for the orthogonal right inverse, uniformly over a window of
divisors.** For every degree `m`, radius `R₀`, bound `B`, rate `|c| < 1/2` and order `k` there is
a constant `K` with the following property, where `ρ(z) = √(1 + |z|²)`. Let `x` be a smooth plane
vortex with the degree-`m` end framing whose zeros lie in the closed disc of radius `R₀`, with
coordinates whose derivatives through order `k` are bounded by `B`, let `a` be its `L∞` class and
`Q` the right inverse of the realization `L_a` with values `L²`-orthogonal to its kernel. If the
coordinates of `exp(c ρ) f` are given by `w : Fin 4 → H^k(ℂ)`, then those of `exp(c ρ) Q f` are
given by some `u : Fin 4 → H^(k+1)(ℂ)` with `‖u‖ ≤ K ‖w‖`. That is,

`‖exp(c ρ) Q f‖_(H^(k+1)) ≤ K ‖exp(c ρ) f‖_(H^k)`,

with `K` depending only on `m`, `R₀`, `B`, `c` and `k`. The weighted `L²` estimate is
`exists_forall_eLpNorm_exp_mul_smul_orthogonalRightInverse_le_of_forall_mem_norm_le`. -/
theorem exists_forall_norm_exp_mul_smul_orthogonalRightInverse_le_of_forall_mem_norm_le
    (m : ℕ) (R₀ B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤, a =ᵐ[μ⊤] x →
      ∀ (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) i : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues
            (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator a) f) z) i : ℂ)) ∧
        ‖u‖ ≤ K * ‖w‖ := by
  obtain ⟨qc, hqc⟩ :=
    exists_forall_eLpNorm_exp_mul_smul_orthogonalRightInverse_le_of_forall_mem_norm_le m R₀ hc
  obtain ⟨K₁, hK₁, hK₁b⟩ :=
    exists_forall_exists_inclusionLp_ae_eq_and_norm_le_add_eLpNorm_exp_mul_smul k B c
  exact ⟨K₁ * (1 + 4 * qc), by positivity, fun x D hx hxb hsol hframe hD hD₀ a hax f w hw ↦
    exists_inclusionLp_ae_eq_orthogonalRightInverse_and_norm_le hx hsol hframe hK₁
      (hK₁b x hx hxb) hax (hqc x D hx hsol hframe hD hD₀ a hax f) hw⟩

/-- **The weighted Sobolev estimate for the orthogonal kernel projection, uniformly over a window
of divisors.** For every degree `m`, radius `R₀`, bound `B`, rate `|c| < 1/2` and order `k` there
is a constant `K` with the following property, where `ρ(z) = √(1 + |z|²)`. Let `x` be a smooth
plane vortex with the degree-`m` end framing whose zeros lie in the closed disc of radius `R₀` and
whose coordinates have bounded derivatives of every order, bounded by `B` through order `k`, let
`a` be its `L∞` class and `π` the projection onto the kernel of `L_a` along its `L²`-orthogonal
complement. If `exp(c ρ) e` is square integrable, then the coordinates of `exp(c ρ) π e` are given
by some `u : Fin 4 → H^(k+1)(ℂ)` with `‖u‖ ≤ K ‖exp(c ρ) e‖₂`. That is,

`‖exp(c ρ) π e‖_(H^(k+1)) ≤ K ‖exp(c ρ) e‖₂`,

with `K` depending only on `m`, `R₀`, `B`, `c` and `k`. The weighted `L²` estimate is
`exists_forall_eLpNorm_exp_mul_smul_orthogonalKerProjection_le_of_forall_mem_norm_le`. -/
theorem exists_forall_norm_exp_mul_smul_orthogonalKerProjection_le_of_forall_mem_norm_le
    (m : ℕ) (R₀ B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤, a =ᵐ[μ⊤] x →
      ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
      MemLp (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues e z) 2 volume →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues
            (orthogonalKerProjection sobolevFieldValues (sobolevGaugeFixedOperator a) e) z) i :
              ℂ)) ∧
        ‖u‖ ≤ K * (eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) •
          sobolevFieldValues e z) 2 volume).toReal := by
  obtain ⟨kπ, hkπ⟩ :=
    exists_forall_eLpNorm_exp_mul_smul_orthogonalKerProjection_le_of_forall_mem_norm_le m R₀ hc
  obtain ⟨K₁, hK₁, hK₁b⟩ :=
    exists_forall_exists_inclusionLp_ae_eq_and_norm_le_add_eLpNorm_exp_mul_smul k B c
  exact ⟨K₁ * kπ, by positivity, fun x D hx hbound hxb hsol hframe hD hD₀ a hax e he ↦
    exists_inclusionLp_ae_eq_orthogonalKerProjection_and_norm_le hx hsol hframe hK₁
      (hK₁b x hx hxb) hax he (hkπ x D hx hbound hsol hframe hD hD₀ a hax e)⟩

/-- **The weighted Sobolev estimate for the parameter derivative of the orthogonal right
inverses, uniformly over a window of divisors.** For every degree `m`, radius `R₀`, bound `B`,
rate `|c| < 1/2` and order `k` there is a constant `K` with the following property, where
`ρ(z) = √(1 + |z|²)`. Let `x` be a smooth plane vortex with the degree-`m` end framing whose zeros
lie in the closed disc of radius `R₀` and whose coordinates have bounded derivatives of every
order, bounded by `B` through order `k`. Let `a` be a family of `L∞` coefficients, differentiable
at `p₀`, with `a p₀` the class of `x`, and let `Q p` be the right inverse of the realization
`L_(a p)` with values `L²`-orthogonal to its kernel. Suppose the derivative `Da(p₀) v` of the
coefficient is the class of a smooth field `β` whose coordinates have derivatives bounded by `M`
through order `k`. If the coordinates of `exp(c ρ) f` are given by `w : Fin 4 → H^k(ℂ)`, then
those of `exp(c ρ) Q' f`, for the derivative `Q'` of `Q` at `p₀` in the direction `v`, are given
by some `u : Fin 4 → H^(k+1)(ℂ)` with `‖u‖ ≤ K M ‖w‖`. That is,

`‖exp(c ρ) Q' f‖_(H^(k+1)) ≤ K M ‖exp(c ρ) f‖_(H^k)`,

with `K` depending only on `m`, `R₀`, `B`, `c` and `k`. The weighted `L²` estimate is
`exists_forall_eLpNorm_exp_mul_smul_fderiv_orthogonalRightInverse_le_of_forall_mem_norm_le`. -/
theorem exists_forall_norm_exp_mul_smul_fderiv_orthogonalRightInverse_le_of_forall_mem_norm_le
    (m : ℕ) (R₀ B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
        {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X}, a p₀ =ᵐ[μ⊤] x →
        DifferentiableAt ℝ a p₀ → ∀ (v : X) (β : ℂ → EuclideanSpace ℝ (Fin 4)) (M : ℝ),
        fderiv ℝ a p₀ v =ᵐ[μ⊤] β → ContDiff ℝ ∞ β →
        (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β z i) z‖ ≤ M) →
        ∀ (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) i : ℂ)) →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues
              (fderiv ℝ (fun p ↦ orthogonalRightInverse sobolevFieldValues
                (sobolevGaugeFixedOperator (a p))) p₀ v f) z) i : ℂ)) ∧
          ‖u‖ ≤ K * M * ‖w‖ := by
  obtain ⟨KQ, hKQ, hKQb⟩ :=
    exists_forall_norm_exp_mul_smul_orthogonalRightInverse_le_of_forall_mem_norm_le m R₀ B hc k
  obtain ⟨K₂, hK₂⟩ :=
    exists_forall_eLpNorm_exp_mul_smul_fderiv_orthogonalRightInverse_le_of_forall_mem_norm_le m R₀
      hc
  obtain ⟨K₃, hK₃, hK₃b⟩ :=
    exists_forall_exists_inclusionLp_ae_eq_of_sobolevGaugeFixedOperator_eq_neg_sum k 1 B c
  refine ⟨K₃ * (KQ + 8 * K₂), by positivity, ?_⟩
  intro x D hx hbound hxb hsol hframe hD hD₀ X _ _ a p₀ hax ha v β M hb hβ hβb f w hw
  obtain ⟨hT, hsurj, hd, -⟩ :=
    isFredholm_and_differentiableAt_sobolevGaugeFixedOperator hx hsol hframe hax ha
  set Q := orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p₀))
  obtain ⟨hM, hb2⟩ := nonneg_and_norm_le_two_mul_of_ae_eq_of_forall_norm_iteratedFDeriv_le hb hβb
  have hf := eLpNorm_le_of_forall_inclusionLp_ae_eq (Nat.cast_nonneg k) hw
  -- `exp(c ρ) Q f` has coordinates `u₀` in `H^(k+1)`.
  obtain ⟨u₀, hu₀, hu₀n⟩ := hKQb x D hx hxb hsol hframe hD hD₀ (a p₀) hax f w hw
  -- The derivative `y = Q' f` solves `L_x y = -Z(b, Q f)`, with weighted `L²` norm at most
  -- `4 K₂ ‖b‖∞ ‖w‖`, where `‖b‖∞ ≤ 2 M`.
  obtain ⟨hym, hyn⟩ := memLp_and_toReal_eLpNorm_le_of_eLpNorm_le_mul
    (K := K₂ * ‖fderiv ℝ a p₀ v‖₊) (by positivity)
    (by simpa only [ENNReal.coe_mul] using hK₂ x D hx hbound hsol hframe hD hD₀ hax ha v f) hf
  obtain ⟨u, hu, hun⟩ := hK₃b x hx hxb (a p₀) hax ![fderiv ℝ a p₀ v] ![β] ![M]
    (Fin.forall_fin_one.2 hb) (Fin.forall_fin_one.2 hβ) (Fin.forall_fin_one.2 hβb) ![Q f] _ ![u₀]
    (Fin.forall_fin_one.2 hu₀) (by
      rw [Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_zero,
        hT.apply_fderiv_orthogonalRightInverse_apply (T := fun p ↦ sobolevGaugeFixedOperator (a p))
          sobolevFieldValues_injective hsurj hd, fderiv_sobolevGaugeFixedOperator_comp_apply ha v])
    _ hym hyn
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hun
  refine ⟨u, hu, hun.trans ?_⟩
  push_cast
  calc K₃ * (M * ‖u₀‖ + K₂ * ‖fderiv ℝ a p₀ v‖ * (4 * ‖w‖)) ≤
        K₃ * (M * (KQ * ‖w‖) + K₂ * (2 * M) * (4 * ‖w‖)) := by
        gcongr
    _ = K₃ * (KQ + 8 * K₂) * M * ‖w‖ := by ring

/-- **The weighted Sobolev estimate for the parameter derivative of the orthogonal kernel
projections, uniformly over a window of divisors.** For every degree `m`, radius `R₀`, bound `B`,
rate `|c| < 1/2` and order `k` there is a constant `K` with the following property, where
`ρ(z) = √(1 + |z|²)`. Let `x` be a smooth plane vortex with the degree-`m` end framing whose zeros
lie in the closed disc of radius `R₀` and whose coordinates have bounded derivatives of every
order, bounded by `B` through order `k`. Let `a` be a family of `L∞` coefficients, differentiable
at `p₀`, with `a p₀` the class of `x`, and let `π p` be the projection of `H¹(ℂ)⁴` onto the kernel
of the realization `L_(a p)` along its `L²`-orthogonal complement. Suppose the derivative
`Da(p₀) v` of the coefficient is the class of a smooth field `β` whose coordinates have derivatives
bounded by `M` through order `k`. If `exp(c ρ) e` is square integrable, then the coordinates of
`exp(c ρ) π' e`, for the derivative `π'` of `π` at `p₀` in the direction `v`, are given by some
`u : Fin 4 → H^(k+1)(ℂ)` with `‖u‖ ≤ K M ‖exp(c ρ) e‖₂`. That is,

`‖exp(c ρ) π' e‖_(H^(k+1)) ≤ K M ‖exp(c ρ) e‖₂`,

with `K` depending only on `m`, `R₀`, `B`, `c` and `k`. The weighted `L²` estimate is
`exists_forall_eLpNorm_exp_mul_smul_fderiv_orthogonalKerProjection_le_of_forall_mem_norm_le`. -/
theorem exists_forall_norm_exp_mul_smul_fderiv_orthogonalKerProjection_le_of_forall_mem_norm_le
    (m : ℕ) (R₀ B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
        {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X}, a p₀ =ᵐ[μ⊤] x →
        DifferentiableAt ℝ a p₀ → ∀ (v : X) (β : ℂ → EuclideanSpace ℝ (Fin 4)) (M : ℝ),
        fderiv ℝ a p₀ v =ᵐ[μ⊤] β → ContDiff ℝ ∞ β →
        (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β z i) z‖ ≤ M) →
        ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
        MemLp (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues e z) 2 volume →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues
              (fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
                (sobolevGaugeFixedOperator (a p))) p₀ v e) z) i : ℂ)) ∧
          ‖u‖ ≤ K * M * (eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) •
            sobolevFieldValues e z) 2 volume).toReal := by
  obtain ⟨K₀, hK₀, hK₀b⟩ :=
    exists_forall_norm_exp_mul_smul_orthogonalKerProjection_le_of_forall_mem_norm_le m R₀ B hc k
  obtain ⟨K₂, hK₂⟩ :=
    exists_forall_eLpNorm_exp_mul_smul_fderiv_orthogonalKerProjection_le_of_forall_mem_norm_le m R₀
      hc
  obtain ⟨K₃, hK₃, hK₃b⟩ :=
    exists_forall_exists_inclusionLp_ae_eq_of_sobolevGaugeFixedOperator_eq_neg_sum k 1 B c
  refine ⟨K₃ * (K₀ + 2 * K₂), by positivity, ?_⟩
  intro x D hx hbound hxb hsol hframe hD hD₀ X _ _ a p₀ hax ha v β M hb hβ hβb e he
  obtain ⟨hT, hsurj, hd, -⟩ :=
    isFredholm_and_differentiableAt_sobolevGaugeFixedOperator hx hsol hframe hax ha
  set π := orthogonalKerProjection sobolevFieldValues (sobolevGaugeFixedOperator (a p₀))
  set N := (eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues e z) 2
    volume).toReal
  obtain ⟨hM, hb2⟩ := nonneg_and_norm_le_two_mul_of_ae_eq_of_forall_norm_iteratedFDeriv_le hb hβb
  have he' := (ENNReal.ofReal_toReal he.eLpNorm_lt_top.ne).ge
  -- `exp(c ρ) π e` has coordinates `u₀` in `H^(k+1)` with `‖u₀‖ ≤ K₀ N`.
  obtain ⟨u₀, hu₀, hu₀n⟩ := hK₀b x D hx hbound hxb hsol hframe hD hD₀ (a p₀) hax e he
  -- The derivative `y = π' e` solves `L_x y = -Z(b, π e)`, with weighted `L²` norm at most
  -- `K₂ ‖b‖∞ N`, where `‖b‖∞ ≤ 2 M`.
  obtain ⟨hym, hyn⟩ := memLp_and_toReal_eLpNorm_le_of_eLpNorm_le_mul
    (K := K₂ * ‖fderiv ℝ a p₀ v‖₊) (by positivity)
    (by simpa only [ENNReal.coe_mul] using hK₂ x D hx hbound hsol hframe hD hD₀ hax ha v e) he'
  obtain ⟨u, hu, hun⟩ := hK₃b x hx hxb (a p₀) hax ![fderiv ℝ a p₀ v] ![β] ![M]
    (Fin.forall_fin_one.2 hb) (Fin.forall_fin_one.2 hβ) (Fin.forall_fin_one.2 hβb) ![π e] _ ![u₀]
    (Fin.forall_fin_one.2 hu₀) (by
      rw [Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_zero,
        hT.apply_fderiv_orthogonalKerProjection_apply (T := fun p ↦ sobolevGaugeFixedOperator (a p))
          sobolevFieldValues_injective hsurj hd, fderiv_sobolevGaugeFixedOperator_comp_apply ha v])
    _ hym hyn
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hun
  refine ⟨u, hu, hun.trans ?_⟩
  push_cast
  calc K₃ * (M * ‖u₀‖ + K₂ * ‖fderiv ℝ a p₀ v‖ * N) ≤
        K₃ * (M * (K₀ * N) + K₂ * (2 * M) * N) := by gcongr
    _ = K₃ * (K₀ + 2 * K₂) * M * N := by ring

/-! ### The adjoints of the right inverses -/

/-- **The weighted estimate for the adjoint of the orthogonal right inverse, uniformly over a
window of divisors.** For every degree `m`, radius `R₀` and rate `|c| < 1/2` there is a constant
`K` with the following property, where `ρ(z) = √(1 + |z|²)`. Let `x` be a smooth plane vortex with
the degree-`m` end framing whose zeros lie in the closed disc of radius `R₀`, let `a` be its `L∞`
class, and let `Q` be the right inverse of the realization `L_a : H¹(ℂ)⁴ → L²(ℂ; ℝ⁴)` with values
`L²`-orthogonal to its kernel, read as an operator on `L²(ℂ; ℝ⁴)` through the values of the
fields. Then its Hilbert space adjoint satisfies `‖exp(c ρ) Q† g‖₂ ≤ K ‖exp(c ρ) g‖₂` for every
`g ∈ L²`, where either side may be infinite. -/
theorem exists_forall_eLpNorm_exp_mul_smul_adjoint_orthogonalRightInverse_le_of_forall_mem_norm_le
    (m : ℕ) (R₀ : ℝ) {c : ℝ} (hc : |c| < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤, a =ᵐ[μ⊤] x →
      ∀ g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤,
        eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • ContinuousLinearMap.adjoint
          (sobolevFieldValues ∘L orthogonalRightInverse sobolevFieldValues
            (sobolevGaugeFixedOperator a)) g z) 2 volume ≤
          K * eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • g z) 2 volume := by
  obtain ⟨K, hK⟩ :=
    exists_forall_eLpNorm_exp_mul_smul_orthogonalRightInverse_le_of_forall_mem_norm_le
      m R₀ (c := -c) (by rwa [abs_neg])
  refine ⟨K, fun x D hx hsol hframe hD hD₀ a hax g ↦ ?_⟩
  refine ContinuousLinearMap.eLpNorm_exp_mul_smul_adjoint_apply_le_restrict_coe_opens_top _
    (fun f ↦ ?_) g
  have h := hK x D hx hsol hframe hD hD₀ a hax f
  simpa only [ContinuousLinearMap.comp_apply] using h

/-- The derivative along `u` of the adjoints `(ι ∘ Q p)†` of the orthogonal right inverses, read as
operators on `L²(ℂ; ℝ⁴)` through the values `ι` of the fields, is the adjoint `(ι ∘ Q'_u)†` of the
derivative of the right inverses. -/
theorem fderiv_adjoint_orthogonalRightInverse_apply {m : ℕ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X} (hax : a p₀ =ᵐ[μ⊤] x)
    (ha : DifferentiableAt ℝ a p₀) (u : X) (h : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :
    fderiv ℝ (fun p ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
      orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p)))) p₀ u h =
      ContinuousLinearMap.adjoint (sobolevFieldValues ∘L fderiv ℝ (fun p ↦
        orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p))) p₀ u) h := by
  obtain ⟨hT, hsurj, hd, -⟩ :=
    isFredholm_and_differentiableAt_sobolevGaugeFixedOperator hx hsol hframe hax ha
  have hQd : DifferentiableAt ℝ (fun p ↦ orthogonalRightInverse sobolevFieldValues
      (sobolevGaugeFixedOperator (a p))) p₀ :=
    ((hT.contDiffAt_orthogonalRightInverse (n := 1) sobolevFieldValues_injective
      hsurj).differentiableAt one_ne_zero).comp p₀ hd
  rw [((hasFDerivAt_const sobolevFieldValues p₀).clm_comp hQd.hasFDerivAt).clm_adjoint.fderiv]
  simp only [ContinuousLinearMap.comp_zero, add_zero, ContinuousLinearMap.comp_apply,
    adjointRealCLM_apply, compL_apply]

/-- **The weighted estimate for the parameter derivative of the adjoints of the orthogonal right
inverses, uniformly over a window of divisors.** For every degree `m`, radius `R₀` and rate
`|c| < 1/2` there is a constant `K` with the following property, where `ρ(z) = √(1 + |z|²)`. Let
`x` be a smooth plane vortex with the degree-`m` end framing whose zeros lie in the closed disc of
radius `R₀` and whose coordinates have bounded derivatives of every order. Let `a` be a family of
`L∞` coefficients, differentiable at `p₀`, with `a p₀` the class of `x`, and let `Q p` be the right
inverse of the realization `L_(a p)` with values `L²`-orthogonal to its kernel, read as an operator
on `L²(ℂ; ℝ⁴)` through the values of the fields. Then the derivative `(Q†)'` of the adjoints at
`p₀` in the direction `v` satisfies

`‖exp(c ρ) (Q†)' g‖₂ ≤ K ‖Da(p₀) v‖∞ ‖exp(c ρ) g‖₂`

for every `g ∈ L²`, where either side may be infinite. -/
theorem
  exists_forall_eLpNorm_exp_mul_smul_fderiv_adjoint_orthogonalRightInverse_le_of_forall_mem_norm_le
    (m : ℕ) (R₀ : ℝ) {c : ℝ} (hc : |c| < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
        {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X}, a p₀ =ᵐ[μ⊤] x →
        DifferentiableAt ℝ a p₀ → ∀ (v : X) (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤),
        eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) •
          fderiv ℝ (fun p ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
            orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p)))) p₀ v g z)
            2 volume ≤
          K * ‖fderiv ℝ a p₀ v‖₊ * eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • g z) 2
            volume := by
  obtain ⟨K, hK⟩ :=
    exists_forall_eLpNorm_exp_mul_smul_fderiv_orthogonalRightInverse_le_of_forall_mem_norm_le
      m R₀ (c := -c) (by rwa [abs_neg])
  refine ⟨K, fun x D hx hbound hsol hframe hD hD₀ X _ _ a p₀ hax ha v g ↦ ?_⟩
  -- The derivative of `p ↦ (ι ∘ Q p)†` is `(ι ∘ Q')†`, and `ι ∘ Q'` is estimated at the rate `-c`.
  rw [fderiv_adjoint_orthogonalRightInverse_apply hx hsol hframe hax ha]
  refine ContinuousLinearMap.eLpNorm_exp_mul_smul_adjoint_apply_le_restrict_coe_opens_top _
    (fun f ↦ ?_) g
  have h := hK x D hx hbound hsol hframe hD hD₀ hax ha v f
  simpa only [ContinuousLinearMap.comp_apply] using h

/-- Along a family of coefficients `Cⁿ` at `p₀`, whose value at `p₀` is the class of a smooth plane
vortex with the degree-`m` end framing, the orthogonal right inverses `Q p` and their adjoints
`(ι ∘ Q p)†`, read as operators on `L²(ℂ; ℝ⁴)`, are `Cⁿ` at `p₀`. -/
theorem contDiffAt_adjoint_orthogonalRightInverse {m : ℕ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X} (hax : a p₀ =ᵐ[μ⊤] x)
    {n : WithTop ℕ∞} (ha : ContDiffAt ℝ n a p₀) :
    ContDiffAt ℝ n (fun p ↦ orthogonalRightInverse sobolevFieldValues
        (sobolevGaugeFixedOperator (a p))) p₀ ∧
      ContDiffAt ℝ n (fun p ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
        orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p)))) p₀ := by
  obtain ⟨hT, hsurj⟩ := isFredholm_and_surjective_sobolevGaugeFixedOperator hx hsol hframe hax
  have hQ2 := (hT.contDiffAt_orthogonalRightInverse sobolevFieldValues_injective hsurj).comp p₀
    (contDiff_sobolevGaugeFixedOperator.contDiffAt.comp p₀ ha)
  -- The adjoints are the image of `Q` under the real-linear map `R ↦ (ι ∘ R)†`.
  refine ⟨hQ2, ?_⟩
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, compL_apply,
    adjointRealCLM_apply] using
    (adjointRealCLM.comp (compL ℝ _ _ _ sobolevFieldValues)).contDiff.contDiffAt.comp p₀ hQ2

end TauCeti.Vortex
