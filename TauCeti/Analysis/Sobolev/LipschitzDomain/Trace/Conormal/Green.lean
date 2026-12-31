/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.LipschitzDomain.C2Domain
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Conormal.Derivative
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Green
import TauCeti.Analysis.Sobolev.W1p.ContDiff

/-!
# Green's formula for the conormal derivative

Let `Ω` be a bounded Lipschitz domain of a real inner product space of dimension `n ≥ 2`, with
measure-theoretic outer normal `ν` (`TauCeti.outerNormal`) and surface measure `σ = Hⁿ⁻¹` on
`∂Ω`. Applying Green's first identity from
`TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Green` gives the following representation.
If `U` is harmonic on `Ω`, `C²` at the points of
`∂Ω`, and its restriction to `Ω` is `u ∈ H¹(Ω)`, then the weak conormal derivative of `u`
(`TauCeti.conormalDerivative`) is the functional `v ↦ ∫_{∂Ω} ⟪∇U, ν⟫ Tr v dσ`: it is represented
by the classical normal derivative of `U`. On a bounded `C²` domain `ν` is the pointwise outer unit
normal (`Set.outerUnitNormal`).

## Main results

* `TauCeti.conormalDerivative_apply_eq_setIntegral_inner_outerNormal`: Green's formula for the
  conormal derivative on a bounded Lipschitz domain.
* `TauCeti.conormalDerivative_apply_eq_integral_inner_outerUnitNormal`: the same formula on a
  bounded `C²` domain, with the pointwise outer unit normal.

## References

* S. A. Sauter and C. Schwab, *Boundary Element Methods*, Springer, 2011, Definition 2.7.6 and
  Theorem 2.7.7, p. 69.
-/

public section

open Bornology InnerProductSpace MeasureTheory Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient Laplacian RealInnerProductSpace

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Opens F} [Nontrivial F]

/-- **Green's formula for the conormal derivative** on a bounded Lipschitz domain in dimension at
least two. Let `U` be harmonic on `Ω` and of class `C²` at every frontier point, with
restriction `u ∈ H¹(Ω)` to `Ω`. Then the weak conormal derivative of `u` is
`v ↦ ∫_{∂Ω} ⟪∇U, ν⟫ Tr v dσ`, where `ν` is the outer normal of `Ω`. -/
theorem conormalDerivative_apply_eq_setIntegral_inner_outerNormal
    (hn : 2 ≤ finrank ℝ F) (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) {U : F → ℝ} (hU : ∀ x ∈ frontier (Ω : Set F), ContDiffAt ℝ 2 U x)
    (hharm : HarmonicOnNhd U Ω) {u : W1p volume Ω 2}
    (hu : W1p.value u =ᵐ[volume.restrict Ω] U) (v : HHalf volume Ω) :
    conormalDerivative u v =
      ∫ x in frontier (Ω : Set F), ⟪∇ U x, outerNormal volume ⊤ Ω x⟫ *
        HHalf.traceL hΩ hb v x ∂μHE[finrank ℝ F - 1] := by
  have hU' : ∀ x ∈ closure (Ω : Set F), ContDiffAt ℝ 2 U x := fun x hx ↦ by
    rw [closure_eq_self_union_frontier] at hx
    exact hx.elim (fun h ↦ (hharm x h).1) (hU x)
  have hgrad := W1p.gradient_ae_eq_of_contDiffOn u
    (hharm.contDiffOn.of_le (by norm_num)) hu
  have hzero : ∫ x in Ω, Δ U x * W1p.value (HHalf.subtypeₗᵢ v) x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [(hharm x hx).2.self_of_nhds, Pi.zero_apply, zero_mul]
  rw [HHalf.traceL_apply,
    ← W1p.setIntegral_inner_gradient_add_setIntegral_laplacian_eq_setIntegral_frontierTrace
      (p := 2) hn ENNReal.ofNat_ne_top hΩ hb hU', hzero, add_zero,
    conormalDerivative_apply_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hgrad] with x hx
  rw [hx]

/-- **Green's formula for the conormal derivative on a bounded `C²` domain** of `ℝ × H`, with `H`
of positive dimension. Let `U` be harmonic on `Ω` and of class `C²` at every frontier
point, with restriction `u ∈ H¹(Ω)` to `Ω`. Then the weak conormal derivative of `u` is
`v ↦ ∫ ⟪∇U, ν⟫ Tr v dσ`, where `ν` is the pointwise outer unit normal and `σ` the surface
measure. -/
theorem conormalDerivative_apply_eq_integral_inner_outerUnitNormal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Nontrivial H]
    [MeasurableSpace H] [BorelSpace H] {Ω : Opens (WithLp 2 (ℝ × H))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × H))).IsC2Domain) (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × H))))
    {U : WithLp 2 (ℝ × H) → ℝ}
    (hU : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × H))), ContDiffAt ℝ 2 U x)
    (hharm : HarmonicOnNhd U Ω) {u : W1p volume Ω 2}
    (hu : W1p.value u =ᵐ[volume.restrict Ω] U) (v : HHalf volume Ω) :
    conormalDerivative u v =
      ∫ x, ⟪∇ U x, (Ω : Set (WithLp 2 (ℝ × H))).outerUnitNormal x⟫ *
        HHalf.traceL (hΩ.isLipschitzDomainWith one_pos).isLipschitzDomain hb v x
          ∂boundaryMeasure (Ω : Set (WithLp 2 (ℝ × H))) := by
  rw [conormalDerivative_apply_eq_setIntegral_inner_outerNormal WithLp.two_le_finrank_prod
    (hΩ.isLipschitzDomainWith one_pos).isLipschitzDomain hb hU hharm hu, boundaryMeasure_def]
  simp only [hΩ.outerNormal_eq_outerUnitNormal (Opens.mem_top _)]

end TauCeti
