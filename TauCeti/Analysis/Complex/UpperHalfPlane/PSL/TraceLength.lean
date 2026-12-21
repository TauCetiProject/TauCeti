/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Length
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup
public import TauCeti.Topology.Algebra.PointwiseTopology.Basic

import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjAct

/-!
# Trace formula for hyperbolic translation length

The squared trace `traceSquared` of a lift to `SL(2, ℝ)` descends to a continuous conjugacy
invariant on `PSL(2, ℝ)`. On the hyperbolic locus `4 < traceSquared g`, the translation length
of `g` acting on `ℍ` is computed by `translationLength_eq_arcosh_traceSquared`. The proof uses
the conjugacy to a dilation and the double-angle identity for the hyperbolic cosine.

The translation length of a fixed word is continuous on the locus of representations where
the word has hyperbolic image, in the topology of pointwise convergence
(`continuousOn_translationLength_eval`).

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

/-- The squared trace of a lift to `SL(2, ℝ)`, independent of the sign of the lift. -/
noncomputable def traceSquared : PSL(2, ℝ) → ℝ :=
  Quotient.lift (fun A : SL(2, ℝ) ↦ (A : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2)
    fun _ _ h ↦ by
      obtain rfl | rfl := mk_eq_mk_iff.mp (Quotient.sound h)
      · rfl
      · rw [SpecialLinearGroup.coe_neg, Matrix.trace_neg, neg_sq]

/-- The squared projective trace is the squared trace of any lift. -/
@[simp]
theorem traceSquared_mk (A : SL(2, ℝ)) :
    traceSquared (A : PSL(2, ℝ)) = (A : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 :=
  (rfl)

/-- The squared projective trace is invariant under conjugation. -/
@[simp]
theorem traceSquared_conj (g h : PSL(2, ℝ)) :
    traceSquared (g * h * g⁻¹) = traceSquared h := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  induction h using QuotientGroup.induction_on with | H B => ?_
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    traceSquared_mk, traceSquared_mk, trace_mul_mul_inv]

/-- The squared projective trace is continuous for the quotient topology. -/
@[fun_prop]
theorem continuous_traceSquared : Continuous traceSquared := by
  refine (QuotientGroup.isQuotientMap_mk (Subgroup.center SL(2, ℝ))).continuous_iff.2 ?_
  exact (continuous_subtypeVal.matrix_trace.pow 2 :
    Continuous fun A : SL(2, ℝ) ↦ (A : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2).congr
    fun A ↦ (traceSquared_mk A).symm

/-- The projective hyperbolicity condition is equivalent to the absolute trace of a lift
exceeding `2`. -/
theorem four_lt_traceSquared_mk_iff (A : SL(2, ℝ)) :
    4 < traceSquared (A : PSL(2, ℝ)) ↔ 2 < |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
  rw [traceSquared_mk, show (4 : ℝ) = 2 ^ 2 by norm_num, sq_lt_sq, abs_of_pos zero_lt_two]

/-- The translation length of a hyperbolic projective element in the upper half-plane is the
inverse hyperbolic cosine of half its squared trace minus one. -/
theorem translationLength_eq_arcosh_traceSquared {g : PSL(2, ℝ)} (hg : 4 < traceSquared g) :
    translationLength ℍ g = Real.arcosh (traceSquared g / 2 - 1) := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  obtain ⟨k, s, -, hs⟩ := TauCeti.UpperHalfPlane.exists_eq_conj_dilation_of_two_lt_abs_trace
    ((four_lt_traceSquared_mk_iff A).mp hg)
  rw [hs, translationLength_conj, traceSquared_conj, translationLength_dilation]
  have hcosh : traceSquared (dilation s : PSL(2, ℝ)) / 2 - 1 = Real.cosh |s| := by
    rw [traceSquared_mk, trace_dilation, Real.cosh_abs]
    have hdouble := Real.cosh_two_mul (s / 2)
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_sq,
      Real.cosh_eq (s / 2)] at hdouble
    rw [hdouble]
    ring
  rw [hcosh, Real.arcosh_cosh (abs_nonneg s)]

/-- The translation length of the class of a hyperbolic matrix is computed from its trace. -/
theorem translationLength_mk_eq_arcosh_trace_sq {A : SL(2, ℝ)}
    (hA : 2 < |(A : Matrix (Fin 2) (Fin 2) ℝ).trace|) :
    translationLength ℍ (A : PSL(2, ℝ)) =
      Real.arcosh ((A : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 / 2 - 1) := by
  simpa only [traceSquared_mk] using
    translationLength_eq_arcosh_traceSquared ((four_lt_traceSquared_mk_iff A).mpr hA)

/-- Translation length on the upper half-plane is continuous on the hyperbolic locus. -/
theorem continuousOn_translationLength :
    ContinuousOn (translationLength ℍ : PSL(2, ℝ) → ℝ) {g | 4 < traceSquared g} := by
  have hcontinuous : Continuous (fun g ↦ traceSquared g / 2 - 1) :=
    (continuous_traceSquared.div_const 2).sub continuous_const
  refine (Real.continuousOn_arcosh.comp hcontinuous.continuousOn ?_).congr ?_
  · intro g (hg : 4 < traceSquared g)
    change 1 ≤ traceSquared g / 2 - 1
    linarith only [hg]
  · exact fun _ hg ↦ translationLength_eq_arcosh_traceSquared hg

/-- For the pointwise topology on representations, the length of a fixed word is continuous
where its image is hyperbolic. -/
theorem continuousOn_translationLength_eval {Γ : Type*} [MulOneClass Γ] (w : Γ) :
    ContinuousOn (fun ρ : Γ →* PSL(2, ℝ) ↦ translationLength ℍ (ρ w))
      {ρ | 4 < traceSquared (ρ w)} :=
  continuousOn_translationLength.comp (TauCeti.PointwiseTopology.continuous_eval w).continuousOn
    fun _ h ↦ h

end Matrix.ProjectiveSpecialLinearGroup
