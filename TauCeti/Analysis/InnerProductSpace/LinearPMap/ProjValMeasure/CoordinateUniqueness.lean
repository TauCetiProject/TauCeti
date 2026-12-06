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

A PVM whose coordinate spectral integral is a self-adjoint operator is its
canonical spectral PVM. The resolvent identity is derived with the original
coordinate domain, rather than supplied as an additional hypothesis.
-/

public noncomputable section

open MeasureTheory Filter Topology TauCeti

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem spectralIntegral_mem_graph_of_bounded_product (P : ProjValMeasure ℝ H)
    {f : ℝ → ℂ} (hf : Measurable f) (r g : BoundedBorelFunction ℝ)
    (hfg : ∀ t, f t * r t = g t) (x : H) :
    (P.integral r x, P.integral g x) ∈ (P.spectralIntegral f hf).graph := by
  have hr : x ∈ (P.spectralIntegral r r.measurable).domain :=
    P.mem_spectralIntegral_domain_of_ae_eq_boundedBorelFunction (g := r) r.measurable
      (Eventually.of_forall fun _ ↦ rfl)
  have hprod : f * ⇑r =ᵐ[P.diag x] g := Eventually.of_forall hfg
  have hx : x ∈ (P.spectralIntegral (f * ⇑r) (hf.mul r.measurable)).domain :=
    P.mem_spectralIntegral_domain_of_ae_eq_boundedBorelFunction
      (hf.mul r.measurable) hprod
  have hm := (P.spectralIntegral_apply_mem_spectralIntegral_domain_iff
    hf r.measurable ⟨x, hr⟩).2 hx
  have hv := (P.spectralIntegral_apply_spectralIntegral_apply
    hf r.measurable ⟨x, hr⟩ hm).trans
      (P.spectralIntegral_apply_of_ae_eq_boundedBorelFunction
        (hf.mul r.measurable) hprod)
  have hR : P.spectralIntegral r r.measurable ⟨x, hr⟩ = P.integral r x :=
    P.spectralIntegral_apply_of_ae_eq_boundedBorelFunction (g := r) r.measurable
      (Eventually.of_forall fun _ ↦ rfl)
  have hm' : P.integral r x ∈ (P.spectralIntegral f hf).domain := hR ▸ hm
  apply (exists_apply_eq_iff_mem_graph _).1
  refine ⟨hm', ?_⟩
  simpa only [hR] using hv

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
  have hp := spectralIntegral_mem_graph_of_bounded_product P
    Complex.continuous_ofReal.measurable r g hfg x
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
