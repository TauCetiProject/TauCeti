/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Length
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup.TraceSq
public import TauCeti.Topology.Algebra.PointwiseTopology.Basic

import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint

/-!
# Trace formula for hyperbolic translation length

The continuous invariant `Matrix.ProjectiveSpecialLinearGroup.traceSq` on `PSL(2, ℝ)` computes
translation length on the hyperbolic locus `4 < traceSq g`. The proof uses conjugacy to a dilation
and the double-angle identity for the hyperbolic cosine.

## Main declarations

* `Matrix.ProjectiveSpecialLinearGroup.translationLength_eq_arcosh_traceSq` computes the translation
  length of a hyperbolic projective element from its squared trace.
* `Matrix.ProjectiveSpecialLinearGroup.translationLength_mk_eq_arcosh_trace_sq` gives the formula
  in terms of the trace of a matrix representative.
* `Matrix.ProjectiveSpecialLinearGroup.continuousOn_translationLength` gives continuity on the
  hyperbolic locus.
* `Matrix.ProjectiveSpecialLinearGroup.continuousOn_translationLength_eval` gives continuity of
  the length of a fixed word on the locus of representations where the word has hyperbolic image,
  in the topology of pointwise convergence.

## References

* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*. Chapter 2, §2.5
  gives the Fricke-space context. Chapter 3, §3.1, Proposition 3.3 gives the trace–length
  formula and the proof by conjugation to a dilation.
* The authors of lean-low-dimensional-topology give the scalar trace formula in their word length
  comparison and use local trace analyticity to study the variation of length.
  [Word length comparison](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/FrickeGeodesicLengthWordCovers.lean#L14-L35),
  [local trace analyticity](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/FrickeLocalTraceAnalytic.lean#L15-L30),
  [Apache License 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public section

open Matrix.SpecialLinearGroup TauCeti UpperHalfPlane
open scoped MatrixGroups TauCeti.PointwiseTopology

namespace Matrix.ProjectiveSpecialLinearGroup

/-- The translation length of a hyperbolic projective element in the upper half-plane is the
inverse hyperbolic cosine of half its squared trace minus one. -/
theorem translationLength_eq_arcosh_traceSq {g : PSL(2, ℝ)} (hg : 4 < traceSq g) :
    translationLength ℍ g = Real.arcosh (traceSq g / 2 - 1) := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  obtain ⟨k, s, -, hs⟩ := TauCeti.UpperHalfPlane.exists_eq_conj_dilation_of_two_lt_abs_trace
    ((four_lt_traceSq_mk_iff A).mp hg)
  rw [hs, translationLength_conj, traceSq_conj, translationLength_dilation]
  have hcosh : traceSq (dilation s : PSL(2, ℝ)) / 2 - 1 = Real.cosh |s| := by
    rw [traceSq_mk, trace_dilation, Real.cosh_abs]
    calc
      _ = 2 * Real.cosh (s / 2) ^ 2 - 1 := by
        rw [Real.cosh_eq]
        ring
      _ = Real.cosh (2 * (s / 2)) := by
        rw [Real.cosh_two_mul, Real.sinh_sq]
        ring
      _ = _ := by rw [mul_div_cancel₀ s two_ne_zero]
  rw [hcosh, Real.arcosh_cosh (abs_nonneg s)]

/-- The translation length of the class of a hyperbolic matrix is computed from its trace. -/
theorem translationLength_mk_eq_arcosh_trace_sq {A : SL(2, ℝ)}
    (hA : 2 < |(A : Matrix (Fin 2) (Fin 2) ℝ).trace|) :
    translationLength ℍ (A : PSL(2, ℝ)) =
      Real.arcosh ((A : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 / 2 - 1) := by
  simpa only [traceSq_mk] using
    translationLength_eq_arcosh_traceSq ((four_lt_traceSq_mk_iff A).mpr hA)

/-- Translation length on the upper half-plane is continuous on the hyperbolic locus. -/
theorem continuousOn_translationLength :
    ContinuousOn (translationLength ℍ : PSL(2, ℝ) → ℝ) {g | 4 < traceSq g} := by
  have hcontinuous : Continuous (fun g : PSL(2, ℝ) ↦ traceSq g / 2 - 1) :=
    ((continuous_traceSq (R := ℝ)).div_const 2).sub continuous_const
  refine (Real.continuousOn_arcosh.comp hcontinuous.continuousOn ?_).congr ?_
  · intro g (hg : 4 < traceSq g)
    exact Set.mem_Ici.2 (by linarith only [hg])
  · exact fun _ hg ↦ translationLength_eq_arcosh_traceSq hg

/-- For the pointwise topology on representations, the length of a fixed word is continuous
where its image is hyperbolic. -/
theorem continuousOn_translationLength_eval {Γ : Type*} [MulOneClass Γ] (w : Γ) :
    ContinuousOn (fun ρ : Γ →* PSL(2, ℝ) ↦ translationLength ℍ (ρ w))
      {ρ | 4 < traceSq (ρ w)} :=
  continuousOn_translationLength.comp (TauCeti.PointwiseTopology.continuous_eval w).continuousOn
    fun _ h ↦ h

end Matrix.ProjectiveSpecialLinearGroup
