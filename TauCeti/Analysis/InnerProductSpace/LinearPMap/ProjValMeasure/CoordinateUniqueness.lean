/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SpectralIntegral
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral.Mul
import TauCeti.LinearAlgebra.LinearPMap.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Uniqueness from the full coordinate spectral integral

A representing PVM with coordinate integral equal to a self-adjoint operator
is the operator's canonical spectral PVM. The equality includes the entire
coordinate domain.

## References

* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*,
  Graduate Texts in Mathematics 265, Springer (2012), §5.2, pp. 89–90
  (spectral theorem for unbounded self-adjoint operators).
-/

public noncomputable section

open MeasureTheory Filter Topology TauCeti

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A PVM representing the entire coordinate operator is the canonical spectral PVM.
The whole-map premise includes the coordinate's domain. -/
theorem _root_.IsSelfAdjoint.eq_spectralPVM_of_coordinate {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (P : ProjValMeasure ℝ H)
    (hcoord : P.spectralIntegral (fun t : ℝ ↦ (t : ℂ))
      Complex.continuous_ofReal.measurable = A) : P = A.spectralPVM hA := by
  apply (hA.eq_spectralPVM_iff P).2
  intro z hz x
  let r := BoundedBorelFunction.resolventSymbol z hz.ne'
  let g : BoundedBorelFunction ℝ := z • r - 1
  have hfg (t : ℝ) : (t : ℂ) * r t = g t := by
    simp only [r, g, BoundedBorelFunction.resolventSymbol_apply,
      _root_.smul_apply, _root_.sub_apply, _root_.one_apply, smul_eq_mul]
    have hd : z - (t : ℂ) ≠ 0 := by
      intro he
      have hi := congrArg Complex.im he
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at hi
      exact hz.ne' hi
    field_simp [hd]
    ring
  have hp := P.integral_mem_graph_spectralIntegral_of_ae_mul_eq
    Complex.continuous_ofReal.measurable r g x (Eventually.of_forall hfg)
  rw [hcoord] at hp
  have hm := mem_domain_of_mem_graph hp
  have hv : A ⟨P.integral r x, hm⟩ = z • P.integral r x - x := by
    have hv := ((image_iff hm).2 hp).symm
    simpa only [g, _root_.map_sub, _root_.map_smul, _root_.map_one,
      _root_.sub_apply, _root_.smul_apply,
      one_apply_eq_self] using hv
  have hr : z • P.integral r x - A ⟨P.integral r x, hm⟩ = x := by rw [hv]; abel
  have hc := isResolventAt_resolvent (hA.mem_resolventSet_of_im_ne_zero hz.ne')
  have he := hc.apply_smul_sub ⟨P.integral r x, hm⟩
  rw [hr] at he
  rw [he]
  simpa only [r, BoundedBorelFunction.resolventSymbol_apply] using
    (P.integral_diag_eq_inner_integral r x).symm

end LinearPMap
