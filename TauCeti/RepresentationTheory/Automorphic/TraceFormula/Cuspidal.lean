/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.CuspidalSpectrum.StronglyCuspidal
public import TauCeti.RepresentationTheory.Automorphic.RightTranslation
public import TauCeti.RepresentationTheory.Continuous.Integrated.Trace
import TauCeti.Analysis.OperatorIdeal.Family.Compression
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Block

/-!
# The trace of a strongly cuspidal test function

Let `Γ` be a closed subgroup of a second countable locally compact Hausdorff group `𝒢`, and `ν` a
nonzero right invariant measure on `Γ \ 𝒢`, finite on compact sets. Let `N` be a family of subgroups
of `𝒢` with `Γ ∩ N i` discrete and cocompact in `N i`. *Cuspidal* and *strongly cuspidal* mean
cuspidal and strongly cuspidal along every `N i`. The Haar measure `μ` on `𝒢` is assumed to be
invariant under inversion, that is, `𝒢` is unimodular.

If `Γ \ 𝒢` is not compact, the right convolution operator `R(f) = ∫ g, f g • R(g) ∂μ` on `L²(Γ \ 𝒢)`
is usually not of trace class, because of the continuous spectrum. This file shows that this
difficulty is absent if `f` is strongly cuspidal: then `R(f)` is trace class as soon as it is so on
the cuspidal subspace, and its trace is the trace on the cuspidal subspace. Its expansion along a
decomposition of the cuspidal subspace has no residual and no continuous terms.

If `ν` is finite, trace class on the cuspidal subspace comes from the bounds of Gelfand, Graev and
Piatetski-Shapiro: if `|R(fᵢ) u| ≤ Cᵢ ‖u‖₂` outside a compact set, for `u` cuspidal and `i = 1, 2`,
then `f₁ ⋆ f₂` acts on the cuspidal subspace by a trace-class operator
(`Subgroup.integratedOperatorCc_subrepresentation_mem_traceClass_of_ae_norm_le`).

## Main results

* `Subgroup.integratedOperatorCc_lpRightTranslation_mem_traceClass_iff_cuspidalLpRightTranslation`:
  for `f` strongly cuspidal, `R(f)` is trace class on `L²(Γ \ 𝒢)` exactly when it is on the
  cuspidal subspace.
* `Subgroup.trace_integratedOperatorCc_lpRightTranslation_eq_cuspidalLpRightTranslation`: the two
  traces agree.
* `integratedOperatorCc_lpRightTranslation_mem_traceClass_of_isStronglyCuspidal_of_ae_norm_le`,
  in the namespace `Subgroup`: `R(f)` is trace class if `f = f₁ ⋆ f₂` is strongly cuspidal and
  `R(f₁) u`, `R(f₂) u` are bounded by a multiple of `‖u‖₂` outside a compact set, for `u` cuspidal
  and `ν` finite.
* `Subgroup.hasSum_trace_integratedOperatorCc_lpRightTranslation_of_isStronglyCuspidal`: the trace
  of `R(f)` is the sum of the traces of `f` on the members of a Hilbert sum decomposition of the
  cuspidal subspace.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §16.
* R. Godement, *The spectral decomposition of cusp-forms*, Proc. Sympos. Pure Math. 9 (1966),
  225–234.
* J. Arthur, *An introduction to the trace formula*, in: Harmonic analysis, the trace formula, and
  Shimura varieties, Clay Math. Proc. 4 (2005), 1–263.
-/

public section

open ContRepresentation MeasureTheory Measure MulAction Set TauCeti
open scoped CompactlySupported ENNReal NNReal InnerProductSpace

namespace Subgroup

variable {𝒢 : Type*} [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [LocallyCompactSpace 𝒢]
  [SecondCountableTopology 𝒢] [T2Space 𝒢] [MeasurableSpace 𝒢] [BorelSpace 𝒢] (Γ : Subgroup 𝒢)
  [IsClosed (Γ : Set 𝒢)] {ν : Measure (orbitRel.Quotient Γ 𝒢)}
  [SMulInvariantMeasure 𝒢ᵐᵒᵖ (orbitRel.Quotient Γ 𝒢) ν] [NeZero ν] {𝕜 : Type*} [RCLike 𝕜]
  {ι : Type*} {N : ι → Subgroup 𝒢} [∀ i, LocallyCompactSpace (N i)]
  [∀ i, DiscreteTopology (Γ.subgroupOf (N i))] [∀ i, CompactSpace (N i ⧸ Γ.subgroupOf (N i))]
  (μ : Measure 𝒢) [μ.IsHaarMeasure] [μ.IsInvInvariant] {lam : ∀ i, Measure (N i)}
  [∀ i, (lam i).IsHaarMeasure] {f : C_c(𝒢, 𝕜)} (hcusp : ∀ i, (lam i).IsStronglyCuspidal f)

include hcusp

section Trace

variable [IsFiniteMeasureOnCompacts ν] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedSpace ℝ V] [CompleteSpace V]

/-- With `T = R(f)` on `L²(Γ \ 𝒢)` for `f` strongly cuspidal, `T` maps into the cuspidal subspace,
vanishes on its orthogonal complement, and restricts on it to the operator of `f`. -/
private theorem exists_restrict_eq_integratedOperatorCc_cuspidalLpRightTranslation :
    ∃ hTW : ∀ u, integratedOperatorCc (lpRightTranslation 𝒢 𝕜 V 2 ν)
        (Γ.continuous_lpRightTranslation_apply ENNReal.ofNat_ne_top) μ f u ∈ Γ.cuspidalLp V 2 ν N 𝕜,
      (∀ u ∈ (Γ.cuspidalLp V 2 ν N 𝕜)ᗮ, integratedOperatorCc (lpRightTranslation 𝒢 𝕜 V 2 ν)
        (Γ.continuous_lpRightTranslation_apply ENNReal.ofNat_ne_top) μ f u = 0) ∧
      (integratedOperatorCc (lpRightTranslation 𝒢 𝕜 V 2 ν)
        (Γ.continuous_lpRightTranslation_apply ENNReal.ofNat_ne_top) μ f).restrict
          (fun u _ ↦ hTW u) =
        integratedOperatorCc (Γ.cuspidalLpRightTranslation V 2 ν N 𝕜)
          (Γ.continuous_cuspidalLpRightTranslation_apply ENNReal.ofNat_ne_top) μ f := by
  refine ⟨fun u ↦ ?_, fun u hu ↦ ?_, ?_⟩
  · rw [integratedOperatorCc_apply]
    exact Γ.integral_smul_lpRightTranslation_mem_cuspidalLp μ (map_continuous f)
      f.hasCompactSupport hcusp u
  · rw [integratedOperatorCc_apply]
    exact Γ.integral_smul_lpRightTranslation_eq_zero_of_mem_orthogonal μ (map_continuous f)
      f.hasCompactSupport hcusp hu
  · ext1 u
    refine Subtype.ext ?_
    rw [ContinuousLinearMap.coe_restrict_apply]
    simp only [cuspidalLpRightTranslation_eq_subrepresentation]
    exact (coe_integratedOperatorCc_subrepresentation _ _ μ _ f u).symm

/-- Let `μ` be invariant under inversion. For `f` strongly cuspidal, `R(f)` is trace class on `L²(Γ
\ 𝒢)` exactly when `f` acts on the cuspidal subspace by a trace-class operator. -/
theorem integratedOperatorCc_lpRightTranslation_mem_traceClass_iff_cuspidalLpRightTranslation :
    integratedOperatorCc (lpRightTranslation 𝒢 𝕜 V 2 ν)
        (Γ.continuous_lpRightTranslation_apply ENNReal.ofNat_ne_top) μ f ∈
        ((OperatorIdealFamily.traceClass 𝕜).operatorGauge _ _).finiteSubmodule ↔
      integratedOperatorCc (Γ.cuspidalLpRightTranslation V 2 ν N 𝕜)
        (Γ.continuous_cuspidalLpRightTranslation_apply ENNReal.ofNat_ne_top) μ f ∈
        ((OperatorIdealFamily.traceClass 𝕜).operatorGauge _ _).finiteSubmodule := by
  obtain ⟨hTW, h0, h⟩ := Γ.exists_restrict_eq_integratedOperatorCc_cuspidalLpRightTranslation
    (V := V) (ν := ν) (N := N) μ hcusp
  rw [← h]
  simp only [OperatorGauge.mem_finiteSubmodule, OperatorIdealFamily.operatorGauge_apply,
    OperatorIdealFamily.gauge_restrict_eq_of_forall_mem_orthogonal _ _ h0]

/-- **The trace of a strongly cuspidal function is its trace on the cuspidal spectrum.** Let `μ` be
invariant under inversion. For `f` strongly cuspidal, the trace of `R(f)` on `L²(Γ \ 𝒢)` is the
trace of `f` on the cuspidal subspace. By the convention for the trace, both sides are zero if the
operators are not trace class. -/
theorem trace_integratedOperatorCc_lpRightTranslation_eq_cuspidalLpRightTranslation :
    (integratedOperatorCc (lpRightTranslation 𝒢 𝕜 V 2 ν)
        (Γ.continuous_lpRightTranslation_apply ENNReal.ofNat_ne_top) μ f).trace =
      (integratedOperatorCc (Γ.cuspidalLpRightTranslation V 2 ν N 𝕜)
        (Γ.continuous_cuspidalLpRightTranslation_apply ENNReal.ofNat_ne_top) μ f).trace := by
  by_cases hT : integratedOperatorCc (lpRightTranslation 𝒢 𝕜 V 2 ν)
      (Γ.continuous_lpRightTranslation_apply ENNReal.ofNat_ne_top) μ f ∈
      ((OperatorIdealFamily.traceClass 𝕜).operatorGauge _ _).finiteSubmodule
  · obtain ⟨hTW, -, h⟩ := Γ.exists_restrict_eq_integratedOperatorCc_cuspidalLpRightTranslation
      (V := V) (ν := ν) (N := N) μ hcusp
    rw [← h]
    exact (ContinuousLinearMap.trace_restrict_eq_of_forall_mem hT hTW).symm
  · rw [ContinuousLinearMap.trace_of_notMem hT, ContinuousLinearMap.trace_of_notMem (mt
      (Γ.integratedOperatorCc_lpRightTranslation_mem_traceClass_iff_cuspidalLpRightTranslation
        μ hcusp).2 hT)]

/-- **The spectral expansion of a strongly cuspidal function is discrete.** Let `μ` be invariant
under inversion, let the cuspidal subspace of `L²(Γ \ 𝒢)` be the Hilbert sum of closed invariant
subspaces `W k`, and let `f` be strongly cuspidal and act on the cuspidal subspace by a trace-class
operator. The trace of `R(f)` on all of `L²(Γ \ 𝒢)` is the sum of the traces of `f` on the `W k`. -/
theorem hasSum_trace_integratedOperatorCc_lpRightTranslation_of_isStronglyCuspidal {κ : Type*}
    {W : κ → Submodule 𝕜 (Γ.cuspidalLp V 2 ν N 𝕜)} [∀ k, CompleteSpace (W k)]
    (hsum : IsHilbertSum 𝕜 (fun k ↦ W k) fun k ↦ (W k).subtypeₗᵢ)
    (hW : ∀ k g, ∀ u ∈ W k, Γ.cuspidalLpRightTranslation V 2 ν N 𝕜 g u ∈ W k)
    (hf : integratedOperatorCc (Γ.cuspidalLpRightTranslation V 2 ν N 𝕜)
        (Γ.continuous_cuspidalLpRightTranslation_apply ENNReal.ofNat_ne_top) μ f ∈
        ((OperatorIdealFamily.traceClass 𝕜).operatorGauge _ _).finiteSubmodule) :
    HasSum (fun k ↦ ContinuousLinearMap.trace (E := W k) (integratedOperatorCc
        ((Γ.cuspidalLpRightTranslation V 2 ν N 𝕜).subrepresentation (W k) (hW k))
        (continuous_subrepresentation_apply (Γ.continuous_cuspidalLpRightTranslation_apply
          (p := 2) ENNReal.ofNat_ne_top)) μ f))
      (integratedOperatorCc (lpRightTranslation 𝒢 𝕜 V 2 ν)
        (Γ.continuous_lpRightTranslation_apply ENNReal.ofNat_ne_top) μ f).trace := by
  rw [Γ.trace_integratedOperatorCc_lpRightTranslation_eq_cuspidalLpRightTranslation μ hcusp
    (N := N)]
  exact hasSum_trace_integratedOperatorCc _ μ hsum hW hf

end Trace

/-- **Strongly cuspidal convolutions with bounds on cusp forms are trace class.** Let `ν` be finite,
`μ` invariant under inversion, and let `f = f₁ ⋆ f₂` be strongly cuspidal, with `f₁`, `f₂`
continuous of compact support. If the values of `R(f₁) u` and of `R(f₂) u`, for `u` cuspidal, are
bounded by a multiple of the `L²` norm of `u` outside some compact subset of `Γ \ 𝒢`, then `R(f)` is
trace class on all of `L²(Γ \ 𝒢)`. -/
theorem integratedOperatorCc_lpRightTranslation_mem_traceClass_of_isStronglyCuspidal_of_ae_norm_le
    [IsFiniteMeasure ν] {f₁ f₂ : C_c(𝒢, 𝕜)} (hf : ∀ g, f g = (f₁ ⋆ₘ[μ] f₂) g)
    {Ω₁ Ω₂ : Set (orbitRel.Quotient Γ 𝒢)} (hΩ₁ : IsCompact Ω₁) (hΩ₂ : IsCompact Ω₂) {C₁ C₂ : ℝ≥0}
    (h₁ : ∀ u ∈ Γ.cuspidalLp 𝕜 2 ν N 𝕜, ∀ᵐ x ∂ν, x ∉ Ω₁ →
      ‖(∫ g, f₁ g • lpRightTranslation 𝒢 𝕜 𝕜 2 ν g u ∂μ : Lp 𝕜 2 ν) x‖ ≤ C₁ * ‖u‖)
    (h₂ : ∀ u ∈ Γ.cuspidalLp 𝕜 2 ν N 𝕜, ∀ᵐ x ∂ν, x ∉ Ω₂ →
      ‖(∫ g, f₂ g • lpRightTranslation 𝒢 𝕜 𝕜 2 ν g u ∂μ : Lp 𝕜 2 ν) x‖ ≤ C₂ * ‖u‖) :
    integratedOperatorCc (lpRightTranslation 𝒢 𝕜 𝕜 2 ν)
      (Γ.continuous_lpRightTranslation_apply ENNReal.ofNat_ne_top) μ f ∈
      ((OperatorIdealFamily.traceClass 𝕜).operatorGauge _ _).finiteSubmodule := by
  rw [Γ.integratedOperatorCc_lpRightTranslation_mem_traceClass_iff_cuspidalLpRightTranslation μ
    hcusp]
  simp only [cuspidalLpRightTranslation_eq_subrepresentation]
  exact Γ.integratedOperatorCc_subrepresentation_mem_traceClass_of_ae_norm_le μ _ hf hΩ₁ hΩ₂ h₁ h₂

end Subgroup
