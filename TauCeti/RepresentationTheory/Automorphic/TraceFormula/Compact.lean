/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.L2
public import TauCeti.RepresentationTheory.Automorphic.RightTranslation.Basic
public import TauCeti.RepresentationTheory.Automorphic.TraceFormula.Geometric
public import TauCeti.RepresentationTheory.Continuous.Integrated.Trace
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Trace
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup

/-!
# The trace formula for a compact quotient

Let `Γ` be a discrete subgroup of a second countable locally compact Hausdorff group `G` with
`Γ \ G` compact, and let `R` be the representation of `G` on `L²(Γ \ G)` by right translation. For
`f` continuous of compact support, `R(f) = ∫ g, f g • R(g)` is the integral operator with kernel
`K_f (x, y) = ∑ γ : Γ, f (x⁻¹ γ y)`, which is continuous on a compact space, so `R(f)` is
Hilbert–Schmidt. If `f = f₁ ⋆ f₂` is a convolution of two such functions, then `R(f) = R(f₁) R(f₂)`
is trace class, and its trace is the integral of `K_f` over the diagonal.

Computing the trace in two ways gives the trace formula. Along a decomposition of `L²(Γ \ G)` as the
Hilbert sum of closed invariant subspaces `W i`, it is the sum of the traces of `f` on the `W i`.
Along the conjugacy classes of `Γ`, it is a sum of volumes times orbital integrals:

`∑_i Tr (R(f) | W i) = Tr R(f) = ∑_[γ] c_γ⁻¹ vol ((Γ ∩ H_γ) \ H_γ) ∫_{H_γ\G} f (x⁻¹ γ x) dx`,

with `H_γ` and `c_γ` as in `TauCeti.RepresentationTheory.Automorphic.TraceFormula.Geometric`. A
decomposition into irreducible subspaces exists by
`Subgroup.isDiscretelyDecomposable_lpRightTranslation`.

The operator `R(f)` is `ContRepresentation.integratedOperatorCc` for the representation
`ContRepresentation.lpRightTranslation`. Trace class is proved for convolutions only: for a general
continuous `f` of compact support, `R(f)` need not be trace class.

## Main definitions

* `Subgroup.automorphicKernelL2`: the automorphic kernel as an element of `L²`.

## Main results

* `Subgroup.integratedOperatorCc_lpRightTranslation_eq_integralOperatorL2`: `R(f)` is the integral
  operator of the automorphic kernel of `f`.
* `Subgroup.integratedOperatorCc_lpRightTranslation_mem_traceClass`: `R(f₁ ⋆ f₂)` is trace class.
* `Subgroup.trace_integratedOperatorCc_lpRightTranslation`: the trace of `R(f₁ ⋆ f₂)` is the
  integral of the automorphic kernel over the diagonal.
* `Subgroup.hasSum_orbitalIntegral_trace`: the trace as a sum over conjugacy classes.
* `Subgroup.tsum_trace_subrepresentation_eq_tsum_orbitalIntegral`: the trace formula.

## References

* J. Arthur, *An introduction to the trace formula*, in: Harmonic analysis, the trace formula, and
  Shimura varieties, Clay Math. Proc. 4 (2005), §1.
* A. Deitmar and S. Echterhoff, *Principles of Harmonic Analysis*, 2nd ed., Springer (2014),
  Chapter 9.
-/

public section

open ContRepresentation MeasureTheory Measure MulAction TauCeti
open scoped CompactlySupported

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (orbitRel.Quotient Γ G)]

/-! ### The operator of the automorphic kernel -/

section Kernel

variable (ν : Measure (orbitRel.Quotient Γ G)) [IsFiniteMeasure ν] (f : C_c(G, ℂ))

/-- The automorphic kernel of a continuous compactly supported function is square integrable on the
square of a compact quotient `Γ \ G`. -/
theorem memLp_automorphicKernel :
    MemLp (Function.uncurry (Γ.automorphicKernel f)) 2 (ν.prod ν) := by
  have : SecondCountableTopology (orbitRel.Quotient Γ G) :=
    ContinuousConstSMul.secondCountableTopology
  exact (Γ.continuous_automorphicKernel (map_continuous f)
    f.hasCompactSupport).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The automorphic kernel of a continuous compactly supported function, as an element of `L²` of
the square of a compact quotient `Γ \ G`. -/
noncomputable def automorphicKernelL2 : Lp ℂ 2 (ν.prod ν) :=
  (Γ.memLp_automorphicKernel ν f).toLp _

/-- The class `Subgroup.automorphicKernelL2` is represented by the automorphic kernel. -/
theorem coeFn_automorphicKernelL2 :
    Γ.automorphicKernelL2 ν f =ᵐ[ν.prod ν] Function.uncurry (Γ.automorphicKernel f) :=
  MemLp.coeFn_toLp _

/-- **`R(f)` is the operator of the automorphic kernel.** On `L²(Γ \ G)`, for `Γ \ G` compact and
`f` continuous of compact support, the integrated operator `R(f) = ∫ g, f g • R(g) ∂μ` of right
translation is the integral operator of the automorphic kernel of `f`. -/
theorem integratedOperatorCc_lpRightTranslation_eq_integralOperatorL2 (μ : Measure G)
    [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] [QuotientMeasureEqMeasurePreimage μ ν]
    [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient Γ G) ν] :
    integratedOperatorCc (lpRightTranslation G ℂ ℂ 2 ν)
      (continuous_lpRightTranslation_apply ENNReal.ofNat_ne_top) μ f =
      integralOperatorL2 ν ν (Γ.automorphicKernelL2 ν f) := by
  ext1 u
  rw [integratedOperatorCc_apply]
  refine (integralOperatorL2_eq_iff.2 ?_).symm
  filter_upwards [Γ.coeFn_integral_smul_lpRightTranslation (μ := μ) (ν := ν) (map_continuous f)
    f.hasCompactSupport u, ae_ae_of_ae_prod (Γ.coeFn_automorphicKernelL2 ν f)] with x hx hK
  rw [hx]
  exact integral_congr_ae (hK.mono fun y hy ↦ by simp [hy])

end Kernel

variable (μ : Measure G) (ν : Measure (orbitRel.Quotient Γ G)) [IsFiniteMeasure ν]
  [QuotientMeasureEqMeasurePreimage μ ν] [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient Γ G) ν]
  {f f₁ f₂ : C_c(G, ℂ)}

/-! ### The trace of a convolution -/

section Trace

variable [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]

/-- For `Γ \ G` compact and `f = f₁ ⋆ f₂` with `f₁`, `f₂` continuous of compact support, the
operator `R(f)` on `L²(Γ \ G)` is trace class. -/
theorem integratedOperatorCc_lpRightTranslation_mem_traceClass
    (hf : ∀ g, f g = (f₁ ⋆ₘ[μ] f₂) g) :
    integratedOperatorCc (lpRightTranslation G ℂ ℂ 2 ν)
      (continuous_lpRightTranslation_apply ENNReal.ofNat_ne_top) μ f ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge (Lp ℂ 2 ν) (Lp ℂ 2 ν)).finiteSubmodule := by
  rw [integratedOperatorCc_eq_comp_of_mconvolution _ _ μ hf]
  simp only [Γ.integratedOperatorCc_lpRightTranslation_eq_integralOperatorL2]
  exact OperatorIdealFamily.comp_mem_traceClass
    (integralOperatorL2_mem_finiteSubmodule_hilbertSchmidt _)
    (integralOperatorL2_mem_finiteSubmodule_hilbertSchmidt _)

/-- **The trace is the integral over the diagonal.** For `Γ \ G` compact and `f = f₁ ⋆ f₂` with
`f₁`, `f₂` continuous of compact support, the trace of `R(f)` on `L²(Γ \ G)` is the integral of the
automorphic kernel of `f` over the diagonal of `Γ \ G`. -/
theorem trace_integratedOperatorCc_lpRightTranslation (hf : ∀ g, f g = (f₁ ⋆ₘ[μ] f₂) g) :
    (integratedOperatorCc (lpRightTranslation G ℂ ℂ 2 ν)
      (continuous_lpRightTranslation_apply ENNReal.ofNat_ne_top) μ f).trace =
      ∫ x, Γ.automorphicKernel f x x ∂ν := by
  have : Countable Γ := Γ.countable_of_discreteTopology
  have := Γ.hasFundamentalDomain_mul_left μ
  rw [integratedOperatorCc_eq_comp_of_mconvolution _ _ μ hf]
  simp only [Γ.integratedOperatorCc_lpRightTranslation_eq_integralOperatorL2]
  refine trace_integralOperatorL2_comp_eq_integral_diag _ _
    (K := Function.uncurry (Γ.automorphicKernel f)) ?_
  filter_upwards [ae_ae_of_ae_prod (Γ.coeFn_automorphicKernelL2 ν f₁),
    ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp
      (Γ.coeFn_automorphicKernelL2 ν f₂))] with x hx₁ hx₂
  rw [Function.uncurry_apply_pair, funext hf, Γ.automorphicKernel_mconvolution ν
    (map_continuous f₁) f₁.hasCompactSupport (map_continuous f₂) f₂.hasCompactSupport]
  refine integral_congr_ae ?_
  filter_upwards [hx₁, hx₂] with y hy₁ hy₂
  simp only [Function.comp_apply, Prod.swap_prod_mk] at hy₂
  rw [hy₁, hy₂, Function.uncurry_apply_pair, Function.uncurry_apply_pair]

end Trace

/-! ### The trace formula -/

variable [μ.IsHaarMeasure] {γ : ConjClasses Γ → Γ} (hγ : ∀ c, ConjClasses.mk (γ c) = c)
  {H : ConjClasses Γ → Subgroup G} (hH : ∀ c, IsClosed (H c : Set G))
  (hHγ : ∀ c, H c ≤ centralizer {(γ c : G)})
  [∀ c, (H c).IsFiniteRelIndex (Γ ⊓ centralizer {(γ c : G)})]
  (η : ∀ c, Measure (H c)) [∀ c, (η c).IsHaarMeasure]

include hγ hH in
/-- **The trace as a sum of orbital integrals.** For `Γ \ G` compact and `f = f₁ ⋆ f₂` with `f₁`,
`f₂` continuous of compact support, the trace of `R(f)` on `L²(Γ \ G)` is the absolutely convergent
sum over the conjugacy classes of `Γ` of volumes times orbital integrals of `f`. The data `γ`, `H`
and `η` are those of `Subgroup.hasSum_orbitalIntegral_integral_automorphicKernel_diag`. -/
theorem hasSum_orbitalIntegral_trace (hf : ∀ g, f g = (f₁ ⋆ₘ[μ] f₂) g) :
    HasSum (fun c ↦ ((H c).relIndex (Γ ⊓ centralizer {(γ c : G)}) : ℝ)⁻¹ •
        (covolume (Γ.subgroupOf (H c)) (H c) (η c)).toReal •
          ∫ z, f z ∂μ.orbitalMeasure (η c) (hHγ c))
      (integratedOperatorCc (lpRightTranslation G ℂ ℂ 2 ν)
        (continuous_lpRightTranslation_apply ENNReal.ofNat_ne_top) μ f).trace := by
  rw [Γ.trace_integratedOperatorCc_lpRightTranslation μ ν hf]
  exact Γ.hasSum_orbitalIntegral_integral_automorphicKernel_diag μ ν (map_continuous f)
    f.hasCompactSupport hγ hH hHγ η

include hγ hH in
/-- **The trace formula for a compact quotient.** Let `Γ` be a discrete subgroup of `G` with `Γ \ G`
compact, let `L²(Γ \ G)` be the Hilbert sum of closed subspaces `W i` invariant under right
translation, and let `f = f₁ ⋆ f₂` with `f₁`, `f₂` continuous of compact support. The sum over `i`
of the traces of `f` on the subrepresentations `W i` equals the sum over the conjugacy classes of
`Γ` of volumes times orbital integrals of `f`. The data `γ`, `H` and `η` are those of
`Subgroup.hasSum_orbitalIntegral_integral_automorphicKernel_diag`. Both series converge absolutely,
to the trace of `R(f)`, by `ContRepresentation.hasSum_trace_integratedOperatorCc` and
`Subgroup.hasSum_orbitalIntegral_trace`. -/
theorem tsum_trace_subrepresentation_eq_tsum_orbitalIntegral {ι : Type*}
    {W : ι → Submodule ℂ (Lp ℂ 2 ν)} [∀ i, CompleteSpace (W i)]
    (hsum : IsHilbertSum ℂ (fun i ↦ W i) fun i ↦ (W i).subtypeₗᵢ)
    (hW : ∀ i g, ∀ u ∈ W i, lpRightTranslation G ℂ ℂ 2 ν g u ∈ W i)
    (hf : ∀ g, f g = (f₁ ⋆ₘ[μ] f₂) g) :
    ∑' i, (integratedOperatorCc ((lpRightTranslation G ℂ ℂ 2 ν).subrepresentation (W i) (hW i))
        (continuous_subrepresentation_apply
          (continuous_lpRightTranslation_apply ENNReal.ofNat_ne_top)) μ f).trace =
      ∑' c, ((H c).relIndex (Γ ⊓ centralizer {(γ c : G)}) : ℝ)⁻¹ •
        (covolume (Γ.subgroupOf (H c)) (H c) (η c)).toReal •
          ∫ z, f z ∂μ.orbitalMeasure (η c) (hHγ c) :=
  (hasSum_trace_integratedOperatorCc _ μ hsum hW
    (Γ.integratedOperatorCc_lpRightTranslation_mem_traceClass μ ν hf)).tsum_eq.trans
      (Γ.hasSum_orbitalIntegral_trace μ ν hγ hH hHγ η hf).tsum_eq.symm

end Subgroup
