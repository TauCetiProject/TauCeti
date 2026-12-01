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

**Weighted Sobolev estimates.** With the smooth weight `exp(c Φ_D)`, where
`Φ_D = softMinDist 1 D.toFinset` is the soft minimum of the regularized distances to the zeros,
within `1 + log m` of `d_D`, the estimates for `Q`, `π` and their first derivatives gain one
derivative. If the coordinates of `x` have derivatives bounded by `B` through order `k`, and
`Da(p₀) v` is the class of a smooth field whose coordinates have derivatives bounded by `M` through
order `k`, then

* `‖exp(c Φ_D) Q f‖_(H^(k+1)) ≤ K ‖exp(c Φ_D) f‖_(H^k)`
  (`exists_forall_norm_exp_mul_softMinDist_smul_orthogonalRightInverse_le`),
* `‖exp(c Φ_D) π e‖_(H^(k+1)) ≤ K ‖exp(c Φ_D) e‖₂`
  (`exists_forall_norm_exp_mul_softMinDist_smul_orthogonalKerProjection_le`),
* `‖exp(c Φ_D) Q' f‖_(H^(k+1)) ≤ K M ‖exp(c Φ_D) f‖_(H^k)`
  (`exists_forall_norm_exp_mul_softMinDist_smul_fderiv_orthogonalRightInverse_le`),
* `‖exp(c Φ_D) π' e‖_(H^(k+1)) ≤ K M ‖exp(c Φ_D) e‖₂`
  (`exists_forall_norm_exp_mul_softMinDist_smul_fderiv_orthogonalKerProjection_le`),

with `K` depending only on `m`, `B`, `c` and `k`. Along a curve of coefficients whose `j`-th
derivatives `aⱼ`, `1 ≤ j ≤ n`, are the classes of smooth fields with coordinates whose derivatives
are bounded by `Mʲ` through order `k`, the same holds for the derivatives of every order:

* `‖exp(c Φ_D) Qₙ f‖_(H^(k+1)) ≤ K Mⁿ ‖exp(c Φ_D) f‖_(H^k)`
  (`exists_forall_norm_exp_mul_softMinDist_smul_iteratedDeriv_orthogonalRightInverse_le`),
* `‖exp(c Φ_D) πₙ e‖_(H^(k+1)) ≤ K Mⁿ ‖exp(c Φ_D) e‖₂`
  (`exists_forall_norm_exp_mul_softMinDist_smul_iteratedDeriv_orthogonalKerProjection_le`),

with `K` depending only on `m`, `B`, `c`, `k` and `n`. The derivatives solve
`L_x (Q' f) = -Z(b, Q f)` and `L_x (π' e) = -Z(b, π e)`, where `Z` is the zeroth-order part of the
operator and `b = Da(p₀) v`. The commutator of `L_x` with `exp(c Φ_D)` has coefficients whose
derivatives are bounded independently of the zeros, so the weighted elliptic estimate holds with
one constant over the moduli space
(`exists_forall_exists_inclusionLp_ae_eq_and_norm_le_add_eLpNorm_exp_mul_softMinDist_smul`). With
the weighted `L²` estimates above, moved to the comparable weight
(`TauCeti.eLpNorm_exp_mul_softMinDist_smul_le`), it gives these bounds through the step shared with
the window estimates (`exists_inclusionLp_ae_eq_of_sobolevGaugeFixedOperator_eq_neg_sum`). For the
derivatives of every order, the induction of
`TauCeti.Analysis.PDE.Vortex.ParameterDerivative.IteratedDeriv`, which holds for every weight
(`exists_norm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_and_orthogonalKerProjection_le`),
takes this elliptic estimate and the zero-centred weighted `L²` estimates of every order, moved to
the weight `exp(c Φ_D)`.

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

open Complex MeasureTheory Filter TopologicalSpace ContinuousLinearMap Metric BesselPotentialSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace ContDiff BesselPotentialSpace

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

/-! ### Weighted Sobolev estimates

The weight `exp(c d_D)` is not smooth, so the elliptic estimates use the comparable smooth weight
`exp(c Φ_D)`, where `Φ_D = softMinDist 1 D.toFinset` is the soft minimum of the regularized
distances to the zeros, within `1 + log m` of `d_D` (`TauCeti.eLpNorm_exp_mul_softMinDist_smul_le`).
-/

/-- **The weighted Sobolev estimate centred on the zeros for the orthogonal right inverse,
uniformly over the moduli space.** For every degree `m`, bound `B`, rate `|c| < 1/2` and order `k`
there is a constant `K` with the following property. Let `x` be a smooth plane vortex with the
degree-`m` end framing and zero divisor `D` whose coordinates have derivatives bounded by `B`
through order `k`, let `Φ_D = softMinDist 1 D.toFinset`, let `a` be the `L∞` class of `x` and `Q`
the right inverse of the realization `L_a` with values `L²`-orthogonal to its kernel. If the
coordinates of `exp(c Φ_D) f` are given by `w : Fin 4 → H^k(ℂ)`, then those of `exp(c Φ_D) Q f`
are given by some `u : Fin 4 → H^(k+1)(ℂ)` with `‖u‖ ≤ K ‖w‖`. That is,

`‖exp(c Φ_D) Q f‖_(H^(k+1)) ≤ K ‖exp(c Φ_D) f‖_(H^k)`,

with `K` depending only on `m`, `B`, `c` and `k`, not on the position of the zeros. Over a window
of divisors with the weight centred at the origin this is
`exists_forall_norm_exp_mul_smul_orthogonalRightInverse_le_of_forall_mem_norm_le`. -/
theorem exists_forall_norm_exp_mul_softMinDist_smul_orthogonalRightInverse_le (m : ℕ) (B : ℝ)
    {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤, a =ᵐ[μ⊤] x →
      ∀ (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • f z) i : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • sobolevFieldValues
            (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator a) f) z) i : ℂ)) ∧
        ‖u‖ ≤ K * ‖w‖ := by
  obtain ⟨qc, hqc⟩ := exists_forall_eLpNorm_exp_mul_infDist_smul_orthogonalRightInverse_le m hc
  obtain ⟨K₁, hK₁, hK₁b⟩ :=
    exists_forall_exists_inclusionLp_ae_eq_and_norm_le_add_eLpNorm_exp_mul_softMinDist_smul k
      one_pos B c
  set E : ℝ≥0 := Real.toNNReal (Real.exp (|c| * (√1 + Real.log m)))
  refine ⟨K₁ * (1 + 4 * (E ^ 2 * qc : ℝ≥0)), by positivity, ?_⟩
  intro x D hx hxb hsol hframe hD a hax f w hw
  obtain ⟨hT, hsurj⟩ := isFredholm_and_surjective_sobolevGaugeFixedOperator hx hsol hframe hax
  have hQ := hT.isOrthogonalRightInverse_orthogonalRightInverse sobolevFieldValues_injective hsurj
  -- The values of `Q f` solve `L_x Y = f` weakly. The zero-centred weighted `L²` estimate, moved to
  -- the weight `exp(c Φ_D)`, bounds them by `4 E² qc ‖w‖`, and the weighted elliptic estimate
  -- applies.
  obtain ⟨hQm, hQn⟩ := memLp_and_toReal_eLpNorm_le_of_eLpNorm_le_mul (by positivity)
    (eLpNorm_exp_mul_softMinDist_smul_le zero_le_one
      (hD.card_toFinset_le_of_tendsto_mul_inv_pow hframe)
      ((Lp.aestronglyMeasurable f).mono_measure (Measure.restrict_coe_opens_top _).ge)
      ((Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_coe_opens_top _).ge)
      (hqc x D hx hsol hframe hD a hax f))
    (eLpNorm_le_of_forall_inclusionLp_ae_eq (Nat.cast_nonneg k) hw)
  obtain ⟨u, hu, hun⟩ := hK₁b D.toFinset x hx hxb f _
    ((Lp.memLp f).mono_measure (Measure.restrict_coe_opens_top _).ge)
    ((Lp.memLp _).mono_measure (Measure.restrict_coe_opens_top _).ge) (fun η hη hηc ↦ by
      rw [integral_inner_sobolevFieldValues_gaugeFixedAdjoint hx.continuous hax _ hη hηc,
        hQ.rightInverse f]) hQm w hw
  refine ⟨u, hu, hun.trans ?_⟩
  calc K₁ * (‖w‖ + _) ≤ K₁ * (‖w‖ + (E ^ 2 * qc : ℝ≥0) * (4 * ‖w‖)) := by gcongr
    _ = K₁ * (1 + 4 * (E ^ 2 * qc : ℝ≥0)) * ‖w‖ := by ring

/-- **The weighted Sobolev estimate centred on the zeros for the orthogonal kernel projection,
uniformly over the moduli space.** For every degree `m`, bound `B`, rate `|c| < 1/2` and order `k`
there is a constant `K` with the following property. Let `x` be a smooth plane vortex with the
degree-`m` end framing and zero divisor `D` whose coordinates have bounded derivatives of every
order, bounded by `B` through order `k`, let `Φ_D = softMinDist 1 D.toFinset`, let `a` be the
`L∞` class of `x` and `π` the projection of `H¹(ℂ)⁴` onto the kernel of the realization `L_a`
along its `L²`-orthogonal complement. If `exp(c Φ_D) e` is square integrable, then the coordinates
of `exp(c Φ_D) π e` are given by some `u : Fin 4 → H^(k+1)(ℂ)` with
`‖u‖ ≤ K ‖exp(c Φ_D) e‖₂`. That is,

`‖exp(c Φ_D) π e‖_(H^(k+1)) ≤ K ‖exp(c Φ_D) e‖₂`,

with `K` depending only on `m`, `B`, `c` and `k`, not on the position of the zeros. Over a window
of divisors with the weight centred at the origin this is
`exists_forall_norm_exp_mul_smul_orthogonalKerProjection_le_of_forall_mem_norm_le`. -/
theorem exists_forall_norm_exp_mul_softMinDist_smul_orthogonalKerProjection_le (m : ℕ) (B : ℝ)
    {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤, a =ᵐ[μ⊤] x →
      ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
      MemLp (fun z ↦ Real.exp (c * softMinDist 1 D.toFinset z) • sobolevFieldValues e z) 2
        volume →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • sobolevFieldValues
            (orthogonalKerProjection sobolevFieldValues (sobolevGaugeFixedOperator a) e) z) i :
              ℂ)) ∧
        ‖u‖ ≤ K * (eLpNorm (fun z ↦ Real.exp (c * softMinDist 1 D.toFinset z) •
          sobolevFieldValues e z) 2 volume).toReal := by
  obtain ⟨kπ, hkπ⟩ := exists_forall_eLpNorm_exp_mul_infDist_smul_orthogonalKerProjection_le m hc
  obtain ⟨K₁, hK₁, hK₁b⟩ :=
    exists_forall_exists_inclusionLp_ae_eq_and_norm_le_add_eLpNorm_exp_mul_softMinDist_smul k
      one_pos B c
  set E : ℝ≥0 := Real.toNNReal (Real.exp (|c| * (√1 + Real.log m)))
  refine ⟨K₁ * (E ^ 2 * kπ : ℝ≥0), by positivity, ?_⟩
  intro x D hx hbound hxb hsol hframe hD a hax e he
  obtain ⟨hT, -⟩ := isFredholm_and_surjective_sobolevGaugeFixedOperator hx hsol hframe hax
  have := hT.finite_ker
  have hπ0 : sobolevGaugeFixedOperator a (orthogonalKerProjection sobolevFieldValues
      (sobolevGaugeFixedOperator a) e) = 0 :=
    (isOrthogonalKerProjection_orthogonalKerProjection sobolevFieldValues_injective _).mem_ker e
  -- `π e` is a weak solution of `L_x Y = 0` with weighted `L²` norm at most
  -- `E² kπ ‖exp(c Φ_D) e‖₂`, by the zero-centred estimate moved to the weight `exp(c Φ_D)`.
  obtain ⟨hπm, hπn⟩ := memLp_and_toReal_eLpNorm_le_of_eLpNorm_le_mul (by positivity)
    (eLpNorm_exp_mul_softMinDist_smul_le zero_le_one
      (hD.card_toFinset_le_of_tendsto_mul_inv_pow hframe)
      ((Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_coe_opens_top _).ge)
      ((Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_coe_opens_top _).ge)
      (hkπ x D hx hbound hsol hframe hD a hax e))
    (ENNReal.ofReal_toReal he.eLpNorm_lt_top.ne).ge
  obtain ⟨u, hu, hun⟩ := hK₁b D.toFinset x hx hxb (0 : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) _
    ((Lp.memLp _).mono_measure (Measure.restrict_coe_opens_top _).ge)
    ((Lp.memLp _).mono_measure (Measure.restrict_coe_opens_top _).ge) (fun η hη hηc ↦ by
      rw [integral_inner_sobolevFieldValues_gaugeFixedAdjoint hx.continuous hax _ hη hηc,
        hπ0]) hπm 0 fun i ↦ .of_forall fun z ↦ by simp
  rw [norm_zero, zero_add] at hun
  exact ⟨u, hu, hun.trans (by rw [mul_assoc]; gcongr)⟩

/-- **The weighted Sobolev estimate centred on the zeros for the parameter derivative of the
orthogonal right inverses, uniformly over the moduli space.** For every degree `m`, bound `B`, rate
`|c| < 1/2` and order `k` there is a constant `K` with the following property. Let `x` be a smooth
plane vortex with the degree-`m` end framing and zero divisor `D` whose coordinates have bounded
derivatives of every order, bounded by `B` through order `k`, and let
`Φ_D = softMinDist 1 D.toFinset`. Let `a` be a family of `L∞` coefficients, differentiable at
`p₀`, with `a p₀` the class of `x`, and let `Q p` be the right inverse of the realization `L_(a p)`
with values `L²`-orthogonal to its kernel. Suppose the derivative `Da(p₀) v` of the coefficient is
the class of a smooth field `β` whose coordinates have derivatives bounded by `M` through order
`k`. If the coordinates of `exp(c Φ_D) f` are given by `w : Fin 4 → H^k(ℂ)`, then those of
`exp(c Φ_D) Q' f`, for the derivative `Q'` of `Q` at `p₀` in the direction `v`, are given by some
`u : Fin 4 → H^(k+1)(ℂ)` with `‖u‖ ≤ K M ‖w‖`. That is,

`‖exp(c Φ_D) Q' f‖_(H^(k+1)) ≤ K M ‖exp(c Φ_D) f‖_(H^k)`,

with `K` depending only on `m`, `B`, `c` and `k`, not on the position of the zeros. Over a window
of divisors with the weight centred at the origin this is
`exists_forall_norm_exp_mul_smul_fderiv_orthogonalRightInverse_le_of_forall_mem_norm_le`. -/
theorem exists_forall_norm_exp_mul_softMinDist_smul_fderiv_orthogonalRightInverse_le (m : ℕ)
    (B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
        {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X}, a p₀ =ᵐ[μ⊤] x →
        DifferentiableAt ℝ a p₀ → ∀ (v : X) (β : ℂ → EuclideanSpace ℝ (Fin 4)) (M : ℝ),
        fderiv ℝ a p₀ v =ᵐ[μ⊤] β → ContDiff ℝ ∞ β →
        (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β z i) z‖ ≤ M) →
        ∀ (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • f z) i : ℂ)) →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • sobolevFieldValues
              (fderiv ℝ (fun p ↦ orthogonalRightInverse sobolevFieldValues
                (sobolevGaugeFixedOperator (a p))) p₀ v f) z) i : ℂ)) ∧
          ‖u‖ ≤ K * M * ‖w‖ := by
  obtain ⟨KQ, hKQ, hKQb⟩ :=
    exists_forall_norm_exp_mul_softMinDist_smul_orthogonalRightInverse_le m B hc k
  obtain ⟨K₂, hK₂⟩ :=
    exists_forall_eLpNorm_exp_mul_infDist_smul_fderiv_orthogonalRightInverse_le m hc
  obtain ⟨K₁, hK₁, hK₁b⟩ :=
    exists_forall_exists_inclusionLp_ae_eq_and_norm_le_add_eLpNorm_exp_mul_softMinDist_smul k
      one_pos B c
  obtain ⟨C, hC, hCb⟩ := exists_forall_exists_inclusionLp_ae_eq_neg_gaugeFixedZerothOrder k
  set E : ℝ≥0 := Real.toNNReal (Real.exp (|c| * (√1 + Real.log m)))
  refine ⟨K₁ * (C + 1) * (KQ + 8 * (E ^ 2 * K₂ : ℝ≥0)), by positivity, ?_⟩
  intro x D hx hbound hxb hsol hframe hD X _ _ a p₀ hax ha v β M hb hβ hβb f w hw
  obtain ⟨hT, hsurj, hd, -⟩ :=
    isFredholm_and_differentiableAt_sobolevGaugeFixedOperator hx hsol hframe hax ha
  set Q := orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p₀))
  obtain ⟨hM, hb2⟩ := nonneg_and_norm_le_two_mul_of_ae_eq_of_forall_norm_iteratedFDeriv_le hb hβb
  -- `exp(c Φ_D) Q f` has coordinates `u₀` in `H^(k+1)`.
  obtain ⟨u₀, hu₀, hu₀n⟩ := hKQb x D hx hxb hsol hframe hD (a p₀) hax f w hw
  -- The derivative `y = Q' f` solves `L_x y = -Z(b, Q f)`, with weighted `L²` norm at most
  -- `4 E² K₂ ‖b‖∞ ‖w‖`, where `‖b‖∞ ≤ 2 M`.
  obtain ⟨hym, hyn⟩ := memLp_and_toReal_eLpNorm_le_of_eLpNorm_le_mul
    (K := E ^ 2 * (K₂ * ‖fderiv ℝ a p₀ v‖₊)) (by positivity)
    (eLpNorm_exp_mul_softMinDist_smul_le zero_le_one
      (hD.card_toFinset_le_of_tendsto_mul_inv_pow hframe)
      ((Lp.aestronglyMeasurable f).mono_measure (Measure.restrict_coe_opens_top _).ge)
      ((Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_coe_opens_top _).ge)
      (by simpa only [ENNReal.coe_mul] using hK₂ x D hx hbound hsol hframe hD hax ha v f))
    (eLpNorm_le_of_forall_inclusionLp_ae_eq (Nat.cast_nonneg k) hw)
  obtain ⟨u, hu, hun⟩ := exists_inclusionLp_ae_eq_of_sobolevGaugeFixedOperator_eq_neg_sum
    (φ := softMinDist 1 D.toFinset) hx.continuous hK₁ (hK₁b D.toFinset x hx hxb) hC hCb hax
    (b := ![fderiv ℝ a p₀ v]) (β := ![β]) (M := ![M]) (Fin.forall_fin_one.2 hb)
    (Fin.forall_fin_one.2 hβ) (Fin.forall_fin_one.2 hβb) (e := ![Q f]) (u₀ := ![u₀])
    (Fin.forall_fin_one.2 hu₀) (by
      rw [Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_zero,
        hT.apply_fderiv_orthogonalRightInverse_apply (T := fun p ↦ sobolevGaugeFixedOperator (a p))
          sobolevFieldValues_injective hsurj hd, fderiv_sobolevGaugeFixedOperator_comp_apply ha v])
    hym hyn
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hun
  refine ⟨u, hu, hun.trans ?_⟩
  push_cast
  calc K₁ * (C + 1) * (M * ‖u₀‖ + E ^ 2 * (K₂ * ‖fderiv ℝ a p₀ v‖) * (4 * ‖w‖)) ≤
        K₁ * (C + 1) * (M * (KQ * ‖w‖) + E ^ 2 * (K₂ * (2 * M)) * (4 * ‖w‖)) := by
        gcongr
    _ = K₁ * (C + 1) * (KQ + 8 * (E ^ 2 * K₂)) * M * ‖w‖ := by ring

/-- **The weighted Sobolev estimate centred on the zeros for the parameter derivative of the
orthogonal kernel projections, uniformly over the moduli space.** For every degree `m`, bound `B`,
rate `|c| < 1/2` and order `k` there is a constant `K` with the following property. Let `x` be a
smooth plane vortex with the degree-`m` end framing and zero divisor `D` whose coordinates have
bounded derivatives of every order, bounded by `B` through order `k`, and let
`Φ_D = softMinDist 1 D.toFinset`. Let `a` be a family of `L∞` coefficients, differentiable at
`p₀`, with `a p₀` the class of `x`, and let `π p` be the projection of `H¹(ℂ)⁴` onto the kernel of
the realization `L_(a p)` along its `L²`-orthogonal complement. Suppose the derivative `Da(p₀) v`
of the coefficient is the class of a smooth field `β` whose coordinates have derivatives bounded by
`M` through order `k`. If `exp(c Φ_D) e` is square integrable, then the coordinates of
`exp(c Φ_D) π' e`, for the derivative `π'` of `π` at `p₀` in the direction `v`, are given by some
`u : Fin 4 → H^(k+1)(ℂ)` with `‖u‖ ≤ K M ‖exp(c Φ_D) e‖₂`. That is,

`‖exp(c Φ_D) π' e‖_(H^(k+1)) ≤ K M ‖exp(c Φ_D) e‖₂`,

with `K` depending only on `m`, `B`, `c` and `k`, not on the position of the zeros. Over a window
of divisors with the weight centred at the origin this is
`exists_forall_norm_exp_mul_smul_fderiv_orthogonalKerProjection_le_of_forall_mem_norm_le`. -/
theorem exists_forall_norm_exp_mul_softMinDist_smul_fderiv_orthogonalKerProjection_le (m : ℕ)
    (B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
        {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X}, a p₀ =ᵐ[μ⊤] x →
        DifferentiableAt ℝ a p₀ → ∀ (v : X) (β : ℂ → EuclideanSpace ℝ (Fin 4)) (M : ℝ),
        fderiv ℝ a p₀ v =ᵐ[μ⊤] β → ContDiff ℝ ∞ β →
        (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β z i) z‖ ≤ M) →
        ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
        MemLp (fun z ↦ Real.exp (c * softMinDist 1 D.toFinset z) • sobolevFieldValues e z) 2
          volume →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • sobolevFieldValues
              (fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
                (sobolevGaugeFixedOperator (a p))) p₀ v e) z) i : ℂ)) ∧
          ‖u‖ ≤ K * M * (eLpNorm (fun z ↦ Real.exp (c * softMinDist 1 D.toFinset z) •
            sobolevFieldValues e z) 2 volume).toReal := by
  obtain ⟨K₀, hK₀, hK₀b⟩ :=
    exists_forall_norm_exp_mul_softMinDist_smul_orthogonalKerProjection_le m B hc k
  obtain ⟨K₂, hK₂⟩ :=
    exists_forall_eLpNorm_exp_mul_infDist_smul_fderiv_orthogonalKerProjection_le m hc
  obtain ⟨K₁, hK₁, hK₁b⟩ :=
    exists_forall_exists_inclusionLp_ae_eq_and_norm_le_add_eLpNorm_exp_mul_softMinDist_smul k
      one_pos B c
  obtain ⟨C, hC, hCb⟩ := exists_forall_exists_inclusionLp_ae_eq_neg_gaugeFixedZerothOrder k
  set E : ℝ≥0 := Real.toNNReal (Real.exp (|c| * (√1 + Real.log m)))
  refine ⟨K₁ * (C + 1) * (K₀ + 2 * (E ^ 2 * K₂ : ℝ≥0)), by positivity, ?_⟩
  intro x D hx hbound hxb hsol hframe hD X _ _ a p₀ hax ha v β M hb hβ hβb e he
  obtain ⟨hT, hsurj, hd, -⟩ :=
    isFredholm_and_differentiableAt_sobolevGaugeFixedOperator hx hsol hframe hax ha
  set π := orthogonalKerProjection sobolevFieldValues (sobolevGaugeFixedOperator (a p₀))
  set N := (eLpNorm (fun z ↦ Real.exp (c * softMinDist 1 D.toFinset z) • sobolevFieldValues e z)
    2 volume).toReal
  obtain ⟨hM, hb2⟩ := nonneg_and_norm_le_two_mul_of_ae_eq_of_forall_norm_iteratedFDeriv_le hb hβb
  -- `exp(c Φ_D) π e` has coordinates `u₀` in `H^(k+1)` with `‖u₀‖ ≤ K₀ N`.
  obtain ⟨u₀, hu₀, hu₀n⟩ := hK₀b x D hx hbound hxb hsol hframe hD (a p₀) hax e he
  -- The derivative `y = π' e` solves `L_x y = -Z(b, π e)`, with weighted `L²` norm at most
  -- `E² K₂ ‖b‖∞ N`, where `‖b‖∞ ≤ 2 M`.
  obtain ⟨hym, hyn⟩ := memLp_and_toReal_eLpNorm_le_of_eLpNorm_le_mul
    (K := E ^ 2 * (K₂ * ‖fderiv ℝ a p₀ v‖₊)) (by positivity)
    (eLpNorm_exp_mul_softMinDist_smul_le zero_le_one
      (hD.card_toFinset_le_of_tendsto_mul_inv_pow hframe)
      ((Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_coe_opens_top _).ge)
      ((Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_coe_opens_top _).ge)
      (by simpa only [ENNReal.coe_mul] using hK₂ x D hx hbound hsol hframe hD hax ha v e))
    (ENNReal.ofReal_toReal he.eLpNorm_lt_top.ne).ge
  obtain ⟨u, hu, hun⟩ := exists_inclusionLp_ae_eq_of_sobolevGaugeFixedOperator_eq_neg_sum
    (φ := softMinDist 1 D.toFinset) hx.continuous hK₁ (hK₁b D.toFinset x hx hxb) hC hCb hax
    (b := ![fderiv ℝ a p₀ v]) (β := ![β]) (M := ![M]) (Fin.forall_fin_one.2 hb)
    (Fin.forall_fin_one.2 hβ) (Fin.forall_fin_one.2 hβb) (e := ![π e]) (u₀ := ![u₀])
    (Fin.forall_fin_one.2 hu₀) (by
      rw [Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_zero,
        hT.apply_fderiv_orthogonalKerProjection_apply (T := fun p ↦ sobolevGaugeFixedOperator (a p))
          sobolevFieldValues_injective hsurj hd, fderiv_sobolevGaugeFixedOperator_comp_apply ha v])
    hym hyn
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hun
  refine ⟨u, hu, hun.trans ?_⟩
  push_cast
  calc K₁ * (C + 1) * (M * ‖u₀‖ + E ^ 2 * (K₂ * ‖fderiv ℝ a p₀ v‖) * N) ≤
        K₁ * (C + 1) * (M * (K₀ * N) + E ^ 2 * (K₂ * (2 * M)) * N) := by gcongr
    _ = K₁ * (C + 1) * (K₀ + 2 * (E ^ 2 * K₂)) * M * N := by ring

/-- The weighted Sobolev estimates centred on the zeros of order `n`: the instance of
`exists_norm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_and_orthogonalKerProjection_le` at
the weight `exp(c Φ_D)`, from the elliptic estimate with this weight and the zero-centred weighted
`L²` estimates of order at most `n`, moved to the comparable weight. -/
private theorem exists_forall_norm_exp_mul_softMinDist_smul_iteratedDeriv_le (m : ℕ) (B : ℝ)
    {c : ℝ} (hc : |c| < 1 / 2) (k n : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ l ≤ k, ∀ z, ‖iteratedFDeriv ℝ l (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ (a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) (t₀ : ℝ), a t₀ =ᵐ[μ⊤] x →
      ContDiffAt ℝ n a t₀ → ∀ (β : ℕ → ℂ → EuclideanSpace ℝ (Fin 4)) (M : ℝ),
      (∀ j ∈ Finset.Icc 1 n, iteratedDeriv j a t₀ =ᵐ[μ⊤] β j) →
      (∀ j ∈ Finset.Icc 1 n, ContDiff ℝ ∞ (β j)) →
      (∀ j ∈ Finset.Icc 1 n, ∀ i, ∀ l ≤ k, ∀ z,
        ‖iteratedFDeriv ℝ l (fun z ↦ β j z i) z‖ ≤ M ^ j) →
      (∀ (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • f z) i : ℂ)) →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • sobolevFieldValues
              (iteratedDeriv n (fun t ↦ orthogonalRightInverse sobolevFieldValues
                (sobolevGaugeFixedOperator (a t))) t₀ f) z) i : ℂ)) ∧
          ‖u‖ ≤ K * M ^ n * ‖w‖) ∧
      ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
        MemLp (fun z ↦ Real.exp (c * softMinDist 1 D.toFinset z) • sobolevFieldValues e z) 2
          volume →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • sobolevFieldValues
              (iteratedDeriv n (fun t ↦ orthogonalKerProjection sobolevFieldValues
                (sobolevGaugeFixedOperator (a t))) t₀ e) z) i : ℂ)) ∧
          ‖u‖ ≤ K * M ^ n * (eLpNorm (fun z ↦ Real.exp (c * softMinDist 1 D.toFinset z) •
            sobolevFieldValues e z) 2 volume).toReal := by
  obtain ⟨K₁, hK₁, hK₁b⟩ :=
    exists_forall_exists_inclusionLp_ae_eq_and_norm_le_add_eLpNorm_exp_mul_softMinDist_smul k
      one_pos B c
  choose KQ hKQ using fun j ↦
    exists_forall_eLpNorm_exp_mul_infDist_smul_iteratedDeriv_orthogonalRightInverse_le m hc j
  choose Kπ hKπ using fun j ↦
    exists_forall_eLpNorm_exp_mul_infDist_smul_iteratedDeriv_orthogonalKerProjection_le m hc j
  set E : ℝ≥0 := Real.toNNReal (Real.exp (|c| * (√1 + Real.log m)))
  set L := E ^ 2 * ∑ j ∈ Finset.range (n + 1), (KQ j + Kπ j)
  have hKL (j : ℕ) (hj : j ≤ n) : E ^ 2 * KQ j ≤ L ∧ E ^ 2 * Kπ j ≤ L := by
    have h := Finset.single_le_sum (f := fun j ↦ KQ j + Kπ j) (fun _ _ ↦ zero_le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    exact ⟨mul_le_mul_of_nonneg_left (le_self_add.trans h) zero_le,
      mul_le_mul_of_nonneg_left (le_add_self.trans h) zero_le⟩
  obtain ⟨K, hK₀, hK⟩ :=
    exists_norm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_and_orthogonalKerProjection_le
      k n hK₁ L
  refine ⟨K, hK₀, fun x D hx hbound hxb hsol hframe hD a t₀ hax ha β M hb hβ hβb ↦
    hK hx hsol hframe (hK₁b D.toFinset x hx hxb) hax ha (fun j hj M' hb' f ↦ ?_)
      (fun j hj M' hb' e ↦ ?_) hb hβ hβb⟩
  · -- The zero-centred weighted `L²` estimate of order `j`, moved to the weight `exp(c Φ_D)`.
    have h := hKQ j x D hx hbound hsol hframe hD a t₀ hax (ha.of_le (by exact_mod_cast hj)) M'
      hb' f
    rw [← ENNReal.coe_pow, ← ENNReal.coe_mul] at h
    refine (eLpNorm_exp_mul_softMinDist_smul_le zero_le_one
      (hD.card_toFinset_le_of_tendsto_mul_inv_pow hframe)
      ((Lp.aestronglyMeasurable f).mono_measure (Measure.restrict_coe_opens_top _).ge)
      ((Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_coe_opens_top _).ge) h).trans ?_
    rw [← mul_assoc, ENNReal.coe_mul, ENNReal.coe_pow]
    gcongr
    exact_mod_cast (hKL j hj).1
  · have h := hKπ j x D hx hbound hsol hframe hD a t₀ hax (ha.of_le (by exact_mod_cast hj)) M'
      hb' e
    rw [← ENNReal.coe_pow, ← ENNReal.coe_mul] at h
    refine (eLpNorm_exp_mul_softMinDist_smul_le zero_le_one
      (hD.card_toFinset_le_of_tendsto_mul_inv_pow hframe)
      ((Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_coe_opens_top _).ge)
      ((Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_coe_opens_top _).ge) h).trans ?_
    rw [← mul_assoc, ENNReal.coe_mul, ENNReal.coe_pow]
    gcongr
    exact_mod_cast (hKL j hj).2

/-- **The weighted Sobolev estimate centred on the zeros for the derivatives of every order of the
orthogonal right inverses, uniformly over the moduli space.** For every degree `m`, bound `B`, rate
`|c| < 1/2` and orders `k` and `n` there is a constant `K` with the following property. Let `x` be
a smooth plane vortex with the degree-`m` end framing and zero divisor `D` whose coordinates have
bounded derivatives of every order, bounded by `B` through order `k`, and let
`Φ_D = softMinDist 1 D.toFinset`. Let `a` be a curve of `L∞` coefficients, `Cⁿ` at `t₀`, with
`a t₀` the class of `x`, and suppose that for `1 ≤ j ≤ n` the `j`-th derivative `aⱼ` of `a` at `t₀`
is the class of a smooth field `βⱼ` whose coordinates have derivatives bounded by `Mʲ` through
order `k`. Let `Q t` be the right inverse of the realization `L_(a t)` with values `L²`-orthogonal
to its kernel. If the coordinates of `exp(c Φ_D) f` are given by `w : Fin 4 → H^k(ℂ)`, then those
of `exp(c Φ_D) Qₙ f`, for the `n`-th derivative `Qₙ` of `Q` at `t₀`, are given by some
`u : Fin 4 → H^(k+1)(ℂ)` with `‖u‖ ≤ K Mⁿ ‖w‖`. That is,

`‖exp(c Φ_D) Qₙ f‖_(H^(k+1)) ≤ K Mⁿ ‖exp(c Φ_D) f‖_(H^k)`,

with `K` depending only on `m`, `B`, `c`, `k` and `n`, not on the position of the zeros. Over a
window of divisors with the weight centred at the origin this is
`exists_forall_norm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le`. -/
theorem exists_forall_norm_exp_mul_softMinDist_smul_iteratedDeriv_orthogonalRightInverse_le
    (m : ℕ) (B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k n : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ l ≤ k, ∀ z, ‖iteratedFDeriv ℝ l (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ (a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) (t₀ : ℝ), a t₀ =ᵐ[μ⊤] x →
      ContDiffAt ℝ n a t₀ → ∀ (β : ℕ → ℂ → EuclideanSpace ℝ (Fin 4)) (M : ℝ),
      (∀ j ∈ Finset.Icc 1 n, iteratedDeriv j a t₀ =ᵐ[μ⊤] β j) →
      (∀ j ∈ Finset.Icc 1 n, ContDiff ℝ ∞ (β j)) →
      (∀ j ∈ Finset.Icc 1 n, ∀ i, ∀ l ≤ k, ∀ z,
        ‖iteratedFDeriv ℝ l (fun z ↦ β j z i) z‖ ≤ M ^ j) →
      ∀ (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • f z) i : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • sobolevFieldValues
            (iteratedDeriv n (fun t ↦ orthogonalRightInverse sobolevFieldValues
              (sobolevGaugeFixedOperator (a t))) t₀ f) z) i : ℂ)) ∧
        ‖u‖ ≤ K * M ^ n * ‖w‖ := by
  obtain ⟨K, hK₀, hK⟩ := exists_forall_norm_exp_mul_softMinDist_smul_iteratedDeriv_le m B hc k n
  exact ⟨K, hK₀, fun x D hx hbound hxb hsol hframe hD a t₀ hax ha β M hb hβ hβb ↦
    (hK x D hx hbound hxb hsol hframe hD a t₀ hax ha β M hb hβ hβb).1⟩

/-- **The weighted Sobolev estimate centred on the zeros for the derivatives of every order of the
orthogonal kernel projections, uniformly over the moduli space.** For every degree `m`, bound `B`,
rate `|c| < 1/2` and orders `k` and `n` there is a constant `K` with the following property. Let
`x` be a smooth plane vortex with the degree-`m` end framing and zero divisor `D` whose coordinates
have bounded derivatives of every order, bounded by `B` through order `k`, and let
`Φ_D = softMinDist 1 D.toFinset`. Let `a` be a curve of `L∞` coefficients, `Cⁿ` at `t₀`, with
`a t₀` the class of `x`, and suppose that for `1 ≤ j ≤ n` the `j`-th derivative `aⱼ` of `a` at `t₀`
is the class of a smooth field `βⱼ` whose coordinates have derivatives bounded by `Mʲ` through
order `k`. Let `π t` be the projection of `H¹(ℂ)⁴` onto the kernel of the realization `L_(a t)`
along its `L²`-orthogonal complement. If `exp(c Φ_D) e` is square integrable, then the coordinates
of `exp(c Φ_D) πₙ e`, for the `n`-th derivative `πₙ` of `π` at `t₀`, are given by some
`u : Fin 4 → H^(k+1)(ℂ)` with `‖u‖ ≤ K Mⁿ ‖exp(c Φ_D) e‖₂`. That is,

`‖exp(c Φ_D) πₙ e‖_(H^(k+1)) ≤ K Mⁿ ‖exp(c Φ_D) e‖₂`,

with `K` depending only on `m`, `B`, `c`, `k` and `n`, not on the position of the zeros. Over a
window of divisors with the weight centred at the origin this is
`exists_forall_norm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le`. -/
theorem exists_forall_norm_exp_mul_softMinDist_smul_iteratedDeriv_orthogonalKerProjection_le
    (m : ℕ) (B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k n : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ l ≤ k, ∀ z, ‖iteratedFDeriv ℝ l (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ (a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) (t₀ : ℝ), a t₀ =ᵐ[μ⊤] x →
      ContDiffAt ℝ n a t₀ → ∀ (β : ℕ → ℂ → EuclideanSpace ℝ (Fin 4)) (M : ℝ),
      (∀ j ∈ Finset.Icc 1 n, iteratedDeriv j a t₀ =ᵐ[μ⊤] β j) →
      (∀ j ∈ Finset.Icc 1 n, ContDiff ℝ ∞ (β j)) →
      (∀ j ∈ Finset.Icc 1 n, ∀ i, ∀ l ≤ k, ∀ z,
        ‖iteratedFDeriv ℝ l (fun z ↦ β j z i) z‖ ≤ M ^ j) →
      ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
      MemLp (fun z ↦ Real.exp (c * softMinDist 1 D.toFinset z) • sobolevFieldValues e z) 2
        volume →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • sobolevFieldValues
            (iteratedDeriv n (fun t ↦ orthogonalKerProjection sobolevFieldValues
              (sobolevGaugeFixedOperator (a t))) t₀ e) z) i : ℂ)) ∧
        ‖u‖ ≤ K * M ^ n * (eLpNorm (fun z ↦ Real.exp (c * softMinDist 1 D.toFinset z) •
          sobolevFieldValues e z) 2 volume).toReal := by
  obtain ⟨K, hK₀, hK⟩ := exists_forall_norm_exp_mul_softMinDist_smul_iteratedDeriv_le m B hc k n
  exact ⟨K, hK₀, fun x D hx hbound hxb hsol hframe hD a t₀ hax ha β M hb hβ hβb ↦
    (hK x D hx hbound hxb hsol hframe hD a t₀ hax ha β M hb hβ hβb).2⟩

end TauCeti.Vortex
