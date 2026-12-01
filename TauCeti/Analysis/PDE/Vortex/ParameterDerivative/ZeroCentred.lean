/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.ParameterDerivative
import TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.Sobolev
import TauCeti.Analysis.PDE.Vortex.ParameterDerivative.IteratedDeriv
import TauCeti.MeasureTheory.Function.Lp.Adjoint
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Weighted estimates centred on the zeros for the parameter derivatives of the vortex splitting

At a smooth plane vortex `x` with `L∞` class `a`, the realization `L_a : H¹(ℂ)⁴ → L²(ℂ; ℝ⁴)` of the
gauge-fixed operator is Fredholm and onto, with kernel projection `π` along the `L²`-orthogonal
complement and right inverse `Q` with values in that complement. Along a family of coefficients
`a(p)`, such as the vortices of a family of divisors, write `Q'`, `π'` for the derivatives of `Q`,
`π` at `p₀` along `v`, and `Q''`, `π''` for the derivatives along `w` of `p ↦ DQ(p) v` and
`p ↦ Dπ(p) v`. Gluing plane vortices into solutions of the four-dimensional equations uses these
operators on errors that decay exponentially away from the vortex cores.

The estimates of `TauCeti.Analysis.PDE.Vortex.ParameterDerivative` measure that decay with the
weight `exp(c ρ)`, `ρ(z) = √(1 + |z|²)`, centred at the origin, so their constants are uniform only
over windows of divisors whose zeros lie in a fixed disc. This file centres the weight on the zeros
instead. Let `D` be the zero divisor of `x` and `d_D(z)` the distance from `z` to its zeros. For
`|c| < 1/2` there is a constant `K`, depending only on the degree `m` and on `c`, with

* `‖exp(c d_D) Q' f‖₂ ≤ K ‖Da(p₀) v‖∞ ‖exp(c d_D) f‖₂`
  (`exists_forall_eLpNorm_exp_mul_infDist_smul_fderiv_orthogonalRightInverse_le`),
* `‖exp(c d_D) π' e‖₂ ≤ K ‖Da(p₀) v‖∞ ‖exp(c d_D) e‖₂`
  (`exists_forall_eLpNorm_exp_mul_infDist_smul_fderiv_orthogonalKerProjection_le`),
* `‖exp(c d_D) Q'' f‖₂ ≤ K (‖a''‖∞ + ‖Da(p₀) v‖∞ ‖Da(p₀) w‖∞) ‖exp(c d_D) f‖₂` and the same for
  `π''` (`exists_forall_eLpNorm_exp_mul_infDist_smul_fderiv_fun_fderiv_orthogonalRightInverse_le`,
  `exists_forall_eLpNorm_exp_mul_infDist_smul_fderiv_fun_fderiv_orthogonalKerProjection_le`), where
  `a''` is the derivative along `w` of `p ↦ Da(p) v`,
* `‖exp(c d_D) (Q†)' g‖₂ ≤ K ‖Da(p₀) v‖∞ ‖exp(c d_D) g‖₂` for the derivative of the adjoints
  `Q†` of `Q`, read as operators on `L²(ℂ; ℝ⁴)`
  (`exists_forall_eLpNorm_exp_mul_infDist_smul_fderiv_adjoint_orthogonalRightInverse_le`),
* and, along a curve of coefficients `t ↦ a(t)` with `j`-th derivatives `aⱼ` at `t₀` bounded by
  `‖aⱼ‖∞ ≤ Mʲ` for `1 ≤ j ≤ n`, the estimates for the `n`-th derivatives `Qₙ`, `πₙ` and `(Q†)ₙ` at
  `t₀`, `‖exp(c d_D) Qₙ f‖₂ ≤ K Mⁿ ‖exp(c d_D) f‖₂` and the same for `πₙ` and `(Q†)ₙ`, with `K`
  depending only on `m`, `c` and `n`
  (`exists_forall_eLpNorm_exp_mul_infDist_smul_iteratedDeriv_orthogonalRightInverse_le`,
  `exists_forall_eLpNorm_exp_mul_infDist_smul_iteratedDeriv_orthogonalKerProjection_le`,
  `exists_forall_eLpNorm_exp_mul_infDist_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le`).

These hold uniformly over the whole noncompact moduli space, including clusters of zeros that
collide, separate or move off to infinity.

The inputs are the zero-centred decay of the weak kernel of `L_x`
(`exists_forall_eLpNorm_exp_mul_infDist_smul_le_of_mem_weakGaugeFixedKernel`) and the zero-centred
estimate for the weak solutions of `L_x y = f` orthogonal to it
(`exists_forall_eLpNorm_exp_mul_infDist_smul_le_of_integral_inner_gaugeFixedAdjoint_eq`).
They give the zero-centred estimates for the kernel of the realization, for `Q`, for `π` and for
`Q†` at `p₀`, at both rates `c` and `-c`. From these the derivative estimates follow by the
arguments of `TauCeti.Analysis.PDE.Vortex.ParameterDerivative.ExpWeight` and, for the derivatives
of every order, of `TauCeti.Analysis.PDE.Vortex.ParameterDerivative.IteratedDeriv`
(`exists_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_and_orthogonalKerProjection_le`),
which hold for every exponential weight.

## References

* C. H. Taubes, *Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex MeasureTheory Filter TopologicalSpace ContinuousLinearMap Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace ContDiff

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

/-! ### The splitting at a vortex -/

/-- **Exponential decay of the kernel of the realization away from the zeros, uniformly over the
moduli space.** For every degree `m` and rate `c < 1/2` there is a constant `K` with the following
property, where `d_D(z)` is the distance from `z` to the zeros. Let `x` be a smooth plane vortex
with the degree-`m` end framing and zero divisor `D` whose coordinates have bounded derivatives of
every order, and let `a` be its `L∞` class. Then the values of every element `k` of the kernel of
the realization `L_a : H¹(ℂ)⁴ → L²(ℂ; ℝ⁴)` satisfy `‖exp(c d_D) k‖₂ ≤ K ‖k‖₂`. -/
theorem exists_forall_eLpNorm_exp_mul_infDist_smul_le_of_mem_ker (m : ℕ) {c : ℝ}
    (hc : c < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤, a =ᵐ[μ⊤] x →
      ∀ k ∈ (sobolevGaugeFixedOperator a).ker,
        eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) • sobolevFieldValues k z) 2
          volume ≤ K * eLpNorm (sobolevFieldValues k) 2 volume := by
  obtain ⟨K, hK⟩ := exists_forall_eLpNorm_exp_mul_infDist_smul_le_of_mem_weakGaugeFixedKernel m hc
  exact ⟨K, fun x D hx hbound hsol hframe hD a hax k hk ↦
    eLpNorm_exp_mul_smul_sobolevFieldValues_le_of_mem_ker hx.continuous hax
      (hK x D hx hbound hsol hframe hD) hk⟩

/-- **The weighted estimate centred on the zeros for the orthogonal right inverse, uniformly over
the moduli space.** For every degree `m` and rate `|c| < 1/2` there is a constant `K` with the
following property, where `d_D(z)` is the distance from `z` to the zeros. Let `x` be a smooth plane
vortex with the degree-`m` end framing and zero divisor `D`, let `a` be its `L∞` class, and let `Q`
be the right inverse of the realization `L_a : H¹(ℂ)⁴ → L²(ℂ; ℝ⁴)` with values `L²`-orthogonal to
its kernel. Then `‖exp(c d_D) Q f‖₂ ≤ K ‖exp(c d_D) f‖₂` for every `f ∈ L²`, where either side may
be infinite. -/
theorem exists_forall_eLpNorm_exp_mul_infDist_smul_orthogonalRightInverse_le (m : ℕ) {c : ℝ}
    (hc : |c| < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤, a =ᵐ[μ⊤] x →
      ∀ f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤,
        eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) • sobolevFieldValues
          (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator a) f) z) 2 volume ≤
            K * eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) • f z) 2 volume := by
  have : (μ⊤).IsAddHaarMeasure := by
    rw [Measure.restrict_coe_opens_top]
    infer_instance
  obtain ⟨K, hK⟩ :=
    exists_forall_eLpNorm_exp_mul_infDist_smul_le_of_integral_inner_gaugeFixedAdjoint_eq (μ := μ⊤)
      m hc
  exact ⟨K, fun x D hx hsol hframe hD a hax ↦
    eLpNorm_exp_mul_smul_orthogonalRightInverse_le_of_integral_inner_gaugeFixedAdjoint_eq hx hsol
      hframe hax (hK x D hx hsol hframe hD)⟩

/-- The weighted estimates centred on the zeros for the kernel of the realization and for its
orthogonal right inverse, at the rates `c` and `-c`, with constants common to the whole moduli
space, in the volume restricted to the plane. -/
theorem exists_forall_ker_and_orthogonalRightInverse_infDist_le (m : ℕ) {c : ℝ}
    (hc : |c| < 1 / 2) :
    ∃ kc kn qc qn : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤, a =ᵐ[μ⊤] x →
      (∀ k ∈ (sobolevGaugeFixedOperator a).ker,
        eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) • sobolevFieldValues k z) 2
          μ⊤ ≤ kc * eLpNorm (sobolevFieldValues k) 2 μ⊤) ∧
      (∀ k ∈ (sobolevGaugeFixedOperator a).ker,
        eLpNorm (fun z ↦ Real.exp (-c * infDist z (D.toFinset : Set ℂ)) • sobolevFieldValues k z)
          2 μ⊤ ≤ kn * eLpNorm (sobolevFieldValues k) 2 μ⊤) ∧
      (∀ g, eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) • sobolevFieldValues
        (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator a) g) z) 2 μ⊤ ≤
          qc * eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) • g z) 2 μ⊤) ∧
      (∀ g, eLpNorm (fun z ↦ Real.exp (-c * infDist z (D.toFinset : Set ℂ)) • sobolevFieldValues
        (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator a) g) z) 2 μ⊤ ≤
          qn * eLpNorm (fun z ↦ Real.exp (-c * infDist z (D.toFinset : Set ℂ)) • g z) 2 μ⊤) := by
  obtain ⟨kc, hkc⟩ :=
    exists_forall_eLpNorm_exp_mul_infDist_smul_le_of_mem_ker m ((le_abs_self c).trans_lt hc)
  obtain ⟨kn, hkn⟩ :=
    exists_forall_eLpNorm_exp_mul_infDist_smul_le_of_mem_ker m ((neg_le_abs c).trans_lt hc)
  obtain ⟨qc, hqc⟩ := exists_forall_eLpNorm_exp_mul_infDist_smul_orthogonalRightInverse_le m hc
  obtain ⟨qn, hqn⟩ := exists_forall_eLpNorm_exp_mul_infDist_smul_orthogonalRightInverse_le m
    (c := -c) (by rwa [abs_neg])
  refine ⟨kc, kn, qc, qn, fun x D hx hbound hsol hframe hD a hax ↦
    ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun g ↦ ?_, fun g ↦ ?_⟩⟩ <;>
    simp only [eLpNorm_restrict_coe_opens_top]
  exacts [hkc x D hx hbound hsol hframe hD a hax k hk, hkn x D hx hbound hsol hframe hD a hax k hk,
    hqc x D hx hsol hframe hD a hax g, hqn x D hx hsol hframe hD a hax g]

/-- **The weighted estimate centred on the zeros for the orthogonal kernel projection, uniformly
over the moduli space.** For every degree `m` and rate `|c| < 1/2` there is a constant `K` with the
following property, where `d_D(z)` is the distance from `z` to the zeros. Let `x` be a smooth plane
vortex with the degree-`m` end framing and zero divisor `D` whose coordinates have bounded
derivatives of every order, let `a` be its `L∞` class, and let `π` be the projection of `H¹(ℂ)⁴`
onto the kernel of the realization `L_a` along its `L²`-orthogonal complement. Then every
`e ∈ H¹(ℂ)⁴` satisfies `‖exp(c d_D) π e‖₂ ≤ K ‖exp(c d_D) e‖₂`, where either side may be
infinite. -/
theorem exists_forall_eLpNorm_exp_mul_infDist_smul_orthogonalKerProjection_le (m : ℕ) {c : ℝ}
    (hc : |c| < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤, a =ᵐ[μ⊤] x →
      ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
        eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) • sobolevFieldValues
          (orthogonalKerProjection sobolevFieldValues (sobolevGaugeFixedOperator a) e) z) 2 volume ≤
            K * eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) •
              sobolevFieldValues e z) 2 volume := by
  obtain ⟨kc, kn, _, _, hest⟩ := exists_forall_ker_and_orthogonalRightInverse_infDist_le m hc
  refine ⟨kc * kn, fun x D hx hbound hsol hframe hD a hax e ↦ ?_⟩
  obtain ⟨hkc, hkn, -, -⟩ := hest x D hx hbound hsol hframe hD a hax
  simp only [← eLpNorm_restrict_coe_opens_top (volume : Measure ℂ)]
  exact eLpNorm_exp_mul_smul_orthogonalKerProjection_le hx hsol hframe hax hkc hkn e

/-! ### The first parameter derivatives -/

/-- **The weighted estimate centred on the zeros for the parameter derivative of the orthogonal
right inverses, uniformly over the moduli space.** For every degree `m` and rate `|c| < 1/2` there
is a constant `K` with the following property, where `d_D(z)` is the distance from `z` to the
zeros. Let `x` be a smooth plane vortex with the degree-`m` end framing and zero divisor `D` whose
coordinates have bounded derivatives of every order. Let `a` be a family of `L∞` coefficients,
differentiable at `p₀`, with `a p₀` the class of `x`, and let `Q p` be the right inverse of the
realization `L_(a p)` with values `L²`-orthogonal to its kernel. Then the derivative `Q'` of `Q` at
`p₀` in the direction `v` satisfies

`‖exp(c d_D) Q' f‖₂ ≤ K ‖Da(p₀) v‖∞ ‖exp(c d_D) f‖₂`

for every `f ∈ L²`, where either side may be infinite. -/
theorem exists_forall_eLpNorm_exp_mul_infDist_smul_fderiv_orthogonalRightInverse_le (m : ℕ)
    {c : ℝ} (hc : |c| < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
        {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X}, a p₀ =ᵐ[μ⊤] x →
        DifferentiableAt ℝ a p₀ → ∀ (v : X) (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤),
        eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) • sobolevFieldValues
          (fderiv ℝ (fun p ↦ orthogonalRightInverse sobolevFieldValues
            (sobolevGaugeFixedOperator (a p))) p₀ v f) z) 2 volume ≤
          K * ‖fderiv ℝ a p₀ v‖₊ *
            eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) • f z) 2 volume := by
  obtain ⟨kc, kn, qc, qn, hest⟩ := exists_forall_ker_and_orthogonalRightInverse_infDist_le m hc
  refine ⟨kc * (qn * ‖gaugeFixedZerothOrder‖₊ * kn) * qc + qc * ‖gaugeFixedZerothOrder‖₊ * qc,
    fun x D hx hbound hsol hframe hD X _ _ a p₀ hax ha v f ↦ ?_⟩
  obtain ⟨hkc, hkn, hqc, hqn⟩ := hest x D hx hbound hsol hframe hD (a p₀) hax
  simp only [← eLpNorm_restrict_coe_opens_top (volume : Measure ℂ)]
  exact eLpNorm_exp_mul_smul_fderiv_orthogonalRightInverse_le (by fun_prop) hx hsol hframe hax ha
    hkc hkn hqc hqn v f

/-- **The weighted estimate centred on the zeros for the parameter derivative of the orthogonal
kernel projections, uniformly over the moduli space.** For every degree `m` and rate `|c| < 1/2`
there is a constant `K` with the following property, where `d_D(z)` is the distance from `z` to the
zeros. Let `x` be a smooth plane vortex with the degree-`m` end framing and zero divisor `D` whose
coordinates have bounded derivatives of every order. Let `a` be a family of `L∞` coefficients,
differentiable at `p₀`, with `a p₀` the class of `x`, and let `π p` be the projection of `H¹(ℂ)⁴`
onto the kernel of the realization `L_(a p)` along its `L²`-orthogonal complement. Then the
derivative `π'` of `π` at `p₀` in the direction `v` satisfies

`‖exp(c d_D) π' e‖₂ ≤ K ‖Da(p₀) v‖∞ ‖exp(c d_D) e‖₂`

for every `e ∈ H¹(ℂ)⁴`, where either side may be infinite. -/
theorem exists_forall_eLpNorm_exp_mul_infDist_smul_fderiv_orthogonalKerProjection_le (m : ℕ)
    {c : ℝ} (hc : |c| < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
        {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X}, a p₀ =ᵐ[μ⊤] x →
        DifferentiableAt ℝ a p₀ → ∀ (v : X) (e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2),
        eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) • sobolevFieldValues
          (fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
            (sobolevGaugeFixedOperator (a p))) p₀ v e) z) 2 volume ≤
          K * ‖fderiv ℝ a p₀ v‖₊ * eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) •
            sobolevFieldValues e z) 2 volume := by
  obtain ⟨kc, kn, qc, qn, hest⟩ := exists_forall_ker_and_orthogonalRightInverse_infDist_le m hc
  obtain ⟨kπ, hkπ⟩ := exists_forall_eLpNorm_exp_mul_infDist_smul_orthogonalKerProjection_le m hc
  refine ⟨kc * (qn * ‖gaugeFixedZerothOrder‖₊ * kn) * (1 + kπ) + qc * ‖gaugeFixedZerothOrder‖₊ * kπ,
    fun x D hx hbound hsol hframe hD X _ _ a p₀ hax ha v e ↦ ?_⟩
  obtain ⟨hkc, hkn, hqc, hqn⟩ := hest x D hx hbound hsol hframe hD (a p₀) hax
  have hkπ' := hkπ x D hx hbound hsol hframe hD (a p₀) hax
  simp only [← eLpNorm_restrict_coe_opens_top (volume : Measure ℂ)] at hkπ' ⊢
  exact eLpNorm_exp_mul_smul_fderiv_orthogonalKerProjection_le (by fun_prop) hx hsol hframe hax ha
    hkc hkn hqc hqn hkπ' v e

/-! ### The second parameter derivatives -/

/-- **The weighted estimate centred on the zeros for the second parameter derivative of the
orthogonal right inverses, uniformly over the moduli space.** For every degree `m` and rate
`|c| < 1/2` there is a constant `K` with the following property, where `d_D(z)` is the distance
from `z` to the zeros. Let `x` be a smooth plane vortex with the degree-`m` end framing and zero
divisor `D` whose coordinates have bounded derivatives of every order. Let `a` be a family of `L∞`
coefficients, `C²` at `p₀`, with `a p₀` the class of `x`, and let `Q p` be the right inverse of the
realization `L_(a p)` with values `L²`-orthogonal to its kernel. Write `Q''` for the derivative at
`p₀` along `w` of `p ↦ DQ(p) v` and `a''` for that of `p ↦ Da(p) v`. Then

`‖exp(c d_D) Q'' f‖₂ ≤ K (‖a''‖∞ + ‖Da(p₀) v‖∞ ‖Da(p₀) w‖∞) ‖exp(c d_D) f‖₂`

for every `f ∈ L²`, where either side may be infinite. -/
theorem exists_forall_eLpNorm_exp_mul_infDist_smul_fderiv_fun_fderiv_orthogonalRightInverse_le
    (m : ℕ) {c : ℝ} (hc : |c| < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
        {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X}, a p₀ =ᵐ[μ⊤] x →
        ContDiffAt ℝ 2 a p₀ → ∀ (v w : X) (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤),
        eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) • sobolevFieldValues
          (fderiv ℝ (fun p ↦ fderiv ℝ (fun p ↦ orthogonalRightInverse sobolevFieldValues
            (sobolevGaugeFixedOperator (a p))) p v f) p₀ w) z) 2 volume ≤
          K * (‖fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w‖₊ +
            ‖fderiv ℝ a p₀ v‖₊ * ‖fderiv ℝ a p₀ w‖₊) *
            eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) • f z) 2 volume := by
  obtain ⟨kc, kn, qc, qn, hest⟩ := exists_forall_ker_and_orthogonalRightInverse_infDist_le m hc
  obtain ⟨KQ, hKQ⟩ :=
    exists_forall_eLpNorm_exp_mul_infDist_smul_fderiv_orthogonalRightInverse_le m hc
  obtain ⟨Kπ, hKπ⟩ := exists_forall_eLpNorm_exp_mul_infDist_smul_fderiv_orthogonalKerProjection_le m
    (c := -c) (by rwa [abs_neg])
  set Z := ‖gaugeFixedZerothOrder‖₊
  refine ⟨kc * qn * Z * kn * qc + qc * Z * qc +
    2 * (kc * qn * Z * Kπ * kn * qc + kc * Kπ * kn * KQ + qc * Z * KQ),
    fun x D hx hbound hsol hframe hD X _ _ a p₀ hax ha v w f ↦ ?_⟩
  obtain ⟨hkc, hkn, hqc, hqn⟩ := hest x D hx hbound hsol hframe hD (a p₀) hax
  have hd : DifferentiableAt ℝ a p₀ := ha.differentiableAt (by simp)
  have hQ' := hKQ x D hx hbound hsol hframe hD hax hd
  have hπ' := hKπ x D hx hbound hsol hframe hD hax hd
  simp only [← eLpNorm_restrict_coe_opens_top (volume : Measure ℂ)] at hQ' hπ' ⊢
  exact eLpNorm_exp_mul_smul_fderiv_fun_fderiv_orthogonalRightInverse_le (by fun_prop) hx hsol
    hframe hax ha hkc hkn hqc hqn hQ' hπ' v w f

/-- **The weighted estimate centred on the zeros for the second parameter derivative of the
orthogonal kernel projections, uniformly over the moduli space.** For every degree `m` and rate
`|c| < 1/2` there is a constant `K` with the following property, where `d_D(z)` is the distance
from `z` to the zeros. Let `x` be a smooth plane vortex with the degree-`m` end framing and zero
divisor `D` whose coordinates have bounded derivatives of every order. Let `a` be a family of `L∞`
coefficients, `C²` at `p₀`, with `a p₀` the class of `x`, and let `π p` be the projection of
`H¹(ℂ)⁴` onto the kernel of the realization `L_(a p)` along its `L²`-orthogonal complement. Write
`π''` for the derivative at `p₀` along `w` of `p ↦ Dπ(p) v` and `a''` for that of `p ↦ Da(p) v`.
Then

`‖exp(c d_D) π'' e‖₂ ≤ K (‖a''‖∞ + ‖Da(p₀) v‖∞ ‖Da(p₀) w‖∞) ‖exp(c d_D) e‖₂`

for every `e ∈ H¹(ℂ)⁴`, where either side may be infinite. -/
theorem exists_forall_eLpNorm_exp_mul_infDist_smul_fderiv_fun_fderiv_orthogonalKerProjection_le
    (m : ℕ) {c : ℝ} (hc : |c| < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
        {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X}, a p₀ =ᵐ[μ⊤] x →
        ContDiffAt ℝ 2 a p₀ → ∀ (v w : X) (e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2),
        eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) • sobolevFieldValues
          (fderiv ℝ (fun p ↦ fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
            (sobolevGaugeFixedOperator (a p))) p v e) p₀ w) z) 2 volume ≤
          K * (‖fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w‖₊ +
            ‖fderiv ℝ a p₀ v‖₊ * ‖fderiv ℝ a p₀ w‖₊) *
            eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) •
              sobolevFieldValues e z) 2 volume := by
  obtain ⟨kc, kn, qc, qn, hest⟩ := exists_forall_ker_and_orthogonalRightInverse_infDist_le m hc
  obtain ⟨kπ, hkπ⟩ := exists_forall_eLpNorm_exp_mul_infDist_smul_orthogonalKerProjection_le m hc
  obtain ⟨Kc, hKc⟩ :=
    exists_forall_eLpNorm_exp_mul_infDist_smul_fderiv_orthogonalKerProjection_le m hc
  obtain ⟨Kn, hKn⟩ := exists_forall_eLpNorm_exp_mul_infDist_smul_fderiv_orthogonalKerProjection_le m
    (c := -c) (by rwa [abs_neg])
  set Z := ‖gaugeFixedZerothOrder‖₊
  refine ⟨kc * qn * Z * kn * (1 + kπ) + qc * Z * kπ +
    2 * (kc * qn * Z * Kn * kn * (1 + kπ) + kc * Kn * kn * Kc + qc * Z * Kc),
    fun x D hx hbound hsol hframe hD X _ _ a p₀ hax ha v w e ↦ ?_⟩
  obtain ⟨hkc, hkn, hqc, hqn⟩ := hest x D hx hbound hsol hframe hD (a p₀) hax
  have hd : DifferentiableAt ℝ a p₀ := ha.differentiableAt (by simp)
  have hπe := hkπ x D hx hbound hsol hframe hD (a p₀) hax
  have hπ'c := hKc x D hx hbound hsol hframe hD hax hd
  have hπ'n := hKn x D hx hbound hsol hframe hD hax hd
  simp only [← eLpNorm_restrict_coe_opens_top (volume : Measure ℂ)] at hπe hπ'c hπ'n ⊢
  exact eLpNorm_exp_mul_smul_fderiv_fun_fderiv_orthogonalKerProjection_le (by fun_prop) hx hsol
    hframe hax ha hkc hkn hqc hqn hπe hπ'c hπ'n v w e

/-! ### The adjoints of the right inverses -/

/-- **The weighted estimate centred on the zeros for the adjoint of the orthogonal right inverse,
uniformly over the moduli space.** For every degree `m` and rate `|c| < 1/2` there is a constant
`K` with the following property, where `d_D(z)` is the distance from `z` to the zeros. Let `x` be a
smooth plane vortex with the degree-`m` end framing and zero divisor `D`, let `a` be its `L∞`
class, and let `Q` be the right inverse of the realization `L_a : H¹(ℂ)⁴ → L²(ℂ; ℝ⁴)` with values
`L²`-orthogonal to its kernel, read as an operator on `L²(ℂ; ℝ⁴)` through the values of the fields.
Then its Hilbert space adjoint satisfies `‖exp(c d_D) Q† g‖₂ ≤ K ‖exp(c d_D) g‖₂` for every
`g ∈ L²`, where either side may be infinite. -/
theorem exists_forall_eLpNorm_exp_mul_infDist_smul_adjoint_orthogonalRightInverse_le (m : ℕ)
    {c : ℝ} (hc : |c| < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤, a =ᵐ[μ⊤] x →
      ∀ g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤,
        eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) •
          ContinuousLinearMap.adjoint (sobolevFieldValues ∘L orthogonalRightInverse
            sobolevFieldValues (sobolevGaugeFixedOperator a)) g z) 2 volume ≤
          K * eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) • g z) 2 volume := by
  obtain ⟨K, hK⟩ := exists_forall_eLpNorm_exp_mul_infDist_smul_orthogonalRightInverse_le m
    (c := -c) (by rwa [abs_neg])
  refine ⟨K, fun x D hx hsol hframe hD a hax g ↦ ?_⟩
  simp only [← eLpNorm_restrict_coe_opens_top (volume : Measure ℂ)]
  -- The adjoint is estimated at the rate `c` by duality from `Q` at the rate `-c`.
  refine ContinuousLinearMap.eLpNorm_exp_mul_smul_adjoint_apply_le_of_aestronglyMeasurable
    (by fun_prop) _ (fun f ↦ ?_) g
  have h := hK x D hx hsol hframe hD a hax f
  simp only [← eLpNorm_restrict_coe_opens_top (volume : Measure ℂ)] at h
  simpa only [ContinuousLinearMap.comp_apply] using h

/-- **The weighted estimate centred on the zeros for the parameter derivative of the adjoints of
the orthogonal right inverses, uniformly over the moduli space.** For every degree `m` and rate
`|c| < 1/2` there is a constant `K` with the following property, where `d_D(z)` is the distance
from `z` to the zeros. Let `x` be a smooth plane vortex with the degree-`m` end framing and zero
divisor `D` whose coordinates have bounded derivatives of every order. Let `a` be a family of `L∞`
coefficients, differentiable at `p₀`, with `a p₀` the class of `x`, and let `Q p` be the right
inverse of the realization `L_(a p)` with values `L²`-orthogonal to its kernel, read as an operator
on `L²(ℂ; ℝ⁴)` through the values of the fields. Then the derivative `(Q†)'` of the adjoints at `p₀`
in the direction `v` satisfies

`‖exp(c d_D) (Q†)' g‖₂ ≤ K ‖Da(p₀) v‖∞ ‖exp(c d_D) g‖₂`

for every `g ∈ L²`, where either side may be infinite. -/
theorem exists_forall_eLpNorm_exp_mul_infDist_smul_fderiv_adjoint_orthogonalRightInverse_le
    (m : ℕ) {c : ℝ} (hc : |c| < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
        {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X}, a p₀ =ᵐ[μ⊤] x →
        DifferentiableAt ℝ a p₀ → ∀ (v : X) (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤),
        eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) •
          fderiv ℝ (fun p ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
            orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p)))) p₀ v g z)
            2 volume ≤
          K * ‖fderiv ℝ a p₀ v‖₊ *
            eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) • g z) 2 volume := by
  obtain ⟨K, hK⟩ := exists_forall_eLpNorm_exp_mul_infDist_smul_fderiv_orthogonalRightInverse_le m
    (c := -c) (by rwa [abs_neg])
  refine ⟨K, fun x D hx hbound hsol hframe hD X _ _ a p₀ hax ha v g ↦ ?_⟩
  -- The derivative of `p ↦ (ι ∘ Q p)†` is `(ι ∘ Q')†`, and `ι ∘ Q'` is estimated at the rate `-c`.
  rw [fderiv_adjoint_orthogonalRightInverse_apply hx hsol hframe hax ha]
  simp only [← eLpNorm_restrict_coe_opens_top (volume : Measure ℂ)]
  refine ContinuousLinearMap.eLpNorm_exp_mul_smul_adjoint_apply_le_of_aestronglyMeasurable
    (by fun_prop) _ (fun f ↦ ?_) g
  have h := hK x D hx hbound hsol hframe hD hax ha v f
  simp only [← eLpNorm_restrict_coe_opens_top (volume : Measure ℂ)] at h
  simpa only [ContinuousLinearMap.comp_apply] using h

/-! ### The parameter derivatives of every order -/

/-- **The weighted estimate centred on the zeros for the derivatives of every order of the
orthogonal right inverses, uniformly over the moduli space.** For every degree `m`, rate
`|c| < 1/2` and order `n` there is a constant `K` with the following property, where `d_D(z)` is
the distance from `z` to the zeros. Let `x` be a smooth plane vortex with the degree-`m` end
framing and zero divisor `D` whose coordinates have bounded derivatives of every order. Let `a` be
a curve of `L∞` coefficients, `Cⁿ` at `t₀`, with `a t₀` the class of `x` and `‖aⱼ‖∞ ≤ Mʲ` for
`1 ≤ j ≤ n`, where `aⱼ` is the `j`-th derivative of `a` at `t₀`, and let `Q t` be the right inverse
of the realization `L_(a t)` with values `L²`-orthogonal to its kernel. Then the `n`-th derivative
`Qₙ` of `Q` at `t₀` satisfies

`‖exp(c d_D) Qₙ f‖₂ ≤ K Mⁿ ‖exp(c d_D) f‖₂`

for every `f ∈ L²`, where either side may be infinite. -/
theorem exists_forall_eLpNorm_exp_mul_infDist_smul_iteratedDeriv_orthogonalRightInverse_le
    (m : ℕ) {c : ℝ} (hc : |c| < 1 / 2) (n : ℕ) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ (a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) (t₀ : ℝ), a t₀ =ᵐ[μ⊤] x →
      ContDiffAt ℝ n a t₀ → ∀ M : ℝ≥0, (∀ j ∈ Finset.Icc 1 n, ‖iteratedDeriv j a t₀‖₊ ≤ M ^ j) →
      ∀ f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤,
        eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) • sobolevFieldValues
          (iteratedDeriv n (fun t ↦ orthogonalRightInverse sobolevFieldValues
            (sobolevGaugeFixedOperator (a t))) t₀ f) z) 2 volume ≤
          K * M ^ n * eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) • f z) 2
            volume := by
  obtain ⟨kc, kn, qc, qn, hest⟩ := exists_forall_ker_and_orthogonalRightInverse_infDist_le m hc
  obtain ⟨K, hK⟩ :=
    exists_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_and_orthogonalKerProjection_le
      n kc kn qc qn
  refine ⟨K, fun x D hx hbound hsol hframe hD a t₀ hax ha M hb f ↦ ?_⟩
  obtain ⟨hkc, hkn, hqc, hqn⟩ := hest x D hx hbound hsol hframe hD (a t₀) hax
  simp only [← eLpNorm_restrict_coe_opens_top (volume : Measure ℂ)]
  exact (hK (by fun_prop) hx hsol hframe hax ha hb hkc hkn hqc hqn).1 f

/-- **The weighted estimate centred on the zeros for the derivatives of every order of the
orthogonal kernel projections, uniformly over the moduli space.** For every degree `m`, rate
`|c| < 1/2` and order `n` there is a constant `K` with the following property, where `d_D(z)` is
the distance from `z` to the zeros. Let `x` be a smooth plane vortex with the degree-`m` end
framing and zero divisor `D` whose coordinates have bounded derivatives of every order. Let `a` be
a curve of `L∞` coefficients, `Cⁿ` at `t₀`, with `a t₀` the class of `x` and `‖aⱼ‖∞ ≤ Mʲ` for
`1 ≤ j ≤ n`, where `aⱼ` is the `j`-th derivative of `a` at `t₀`, and let `π t` be the projection of
`H¹(ℂ)⁴` onto the kernel of the realization `L_(a t)` along its `L²`-orthogonal complement. Then
the `n`-th derivative `πₙ` of `π` at `t₀` satisfies

`‖exp(c d_D) πₙ e‖₂ ≤ K Mⁿ ‖exp(c d_D) e‖₂`

for every `e ∈ H¹(ℂ)⁴`, where either side may be infinite. -/
theorem exists_forall_eLpNorm_exp_mul_infDist_smul_iteratedDeriv_orthogonalKerProjection_le
    (m : ℕ) {c : ℝ} (hc : |c| < 1 / 2) (n : ℕ) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ (a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) (t₀ : ℝ), a t₀ =ᵐ[μ⊤] x →
      ContDiffAt ℝ n a t₀ → ∀ M : ℝ≥0, (∀ j ∈ Finset.Icc 1 n, ‖iteratedDeriv j a t₀‖₊ ≤ M ^ j) →
      ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
        eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) • sobolevFieldValues
          (iteratedDeriv n (fun t ↦ orthogonalKerProjection sobolevFieldValues
            (sobolevGaugeFixedOperator (a t))) t₀ e) z) 2 volume ≤
          K * M ^ n * eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) •
            sobolevFieldValues e z) 2 volume := by
  obtain ⟨kc, kn, qc, qn, hest⟩ := exists_forall_ker_and_orthogonalRightInverse_infDist_le m hc
  obtain ⟨K, hK⟩ :=
    exists_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_and_orthogonalKerProjection_le
      n kc kn qc qn
  refine ⟨K, fun x D hx hbound hsol hframe hD a t₀ hax ha M hb e ↦ ?_⟩
  obtain ⟨hkc, hkn, hqc, hqn⟩ := hest x D hx hbound hsol hframe hD (a t₀) hax
  simp only [← eLpNorm_restrict_coe_opens_top (volume : Measure ℂ)]
  exact (hK (by fun_prop) hx hsol hframe hax ha hb hkc hkn hqc hqn).2 e

/-- **The weighted estimate centred on the zeros for the derivatives of every order of the adjoints
of the orthogonal right inverses, uniformly over the moduli space.** For every degree `m`, rate
`|c| < 1/2` and order `n` there is a constant `K` with the following property, where `d_D(z)` is
the distance from `z` to the zeros. Let `x` be a smooth plane vortex with the degree-`m` end
framing and zero divisor `D` whose coordinates have bounded derivatives of every order. Let `a` be
a curve of `L∞` coefficients, `Cⁿ` at `t₀`, with `a t₀` the class of `x` and `‖aⱼ‖∞ ≤ Mʲ` for
`1 ≤ j ≤ n`, where `aⱼ` is the `j`-th derivative of `a` at `t₀`, and let `Q t` be the right inverse
of the realization `L_(a t)` with values `L²`-orthogonal to its kernel, read as an operator on
`L²(ℂ; ℝ⁴)` through the values of the fields. Then the `n`-th derivative `(Q†)ₙ` of the adjoints at
`t₀` satisfies

`‖exp(c d_D) (Q†)ₙ g‖₂ ≤ K Mⁿ ‖exp(c d_D) g‖₂`

for every `g ∈ L²`, where either side may be infinite. -/
theorem exists_forall_eLpNorm_exp_mul_infDist_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le
    (m : ℕ) {c : ℝ} (hc : |c| < 1 / 2) (n : ℕ) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ (a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) (t₀ : ℝ), a t₀ =ᵐ[μ⊤] x →
      ContDiffAt ℝ n a t₀ → ∀ M : ℝ≥0, (∀ j ∈ Finset.Icc 1 n, ‖iteratedDeriv j a t₀‖₊ ≤ M ^ j) →
      ∀ g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤,
        eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) •
          iteratedDeriv n (fun t ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
            orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a t)))) t₀ g z)
            2 volume ≤
          K * M ^ n * eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) • g z) 2
            volume := by
  obtain ⟨K, hK⟩ :=
    exists_forall_eLpNorm_exp_mul_infDist_smul_iteratedDeriv_orthogonalRightInverse_le m
      (c := -c) (by rwa [abs_neg]) n
  refine ⟨K, fun x D hx hbound hsol hframe hD a t₀ hax ha M hb g ↦ ?_⟩
  -- `(Q†)ₙ = (ι ∘ Qₙ)†`, and `ι ∘ Qₙ` is estimated at the rate `-c`.
  rw [iteratedDeriv_adjoint_orthogonalRightInverse hx hsol hframe hax ha]
  simp only [← eLpNorm_restrict_coe_opens_top (volume : Measure ℂ)]
  refine ContinuousLinearMap.eLpNorm_exp_mul_smul_adjoint_apply_le_of_aestronglyMeasurable
    (by fun_prop) _ (fun f ↦ ?_) g
  have h := hK x D hx hbound hsol hframe hD a t₀ hax ha M hb f
  simp only [← eLpNorm_restrict_coe_opens_top (volume : Measure ℂ)] at h
  simpa only [ContinuousLinearMap.comp_apply, ENNReal.coe_mul, ENNReal.coe_pow] using h

end TauCeti.Vortex
