/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Basic
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Antiunitary
import TauCeti.Analysis.InnerProductSpace.Isometry

/-!
# The spectral measure of an antiunitarily equivalent operator

Let `A` and `B` be self-adjoint operators on complex Hilbert spaces and `J` an antiunitary operator
that carries the graph of `A` into the graph of `B`. Then `J` carries the resolvent of `A` at `z` to
the resolvent of `B` at `conj z`, the spectral measure of `B` is `J P_A J⁻¹`, and `J` carries the
graph of `f(A)` onto the graph of `f(B)` for every real Borel function `f`.

With `A = B` this applies to a conjugation that commutes with `A`, such as complex conjugation on
the complexification of a real operator.

## Main results

* `LinearPMap.resolvent_conj_apply_of_antiunitary`: `R_B(conj z) J = J R_A(z)`.
* `IsSelfAdjoint.spectralPVM_eq_antiunitaryConj`: the spectral measure of `B` is `J P_A J⁻¹`.
* `IsSelfAdjoint.mem_graph_spectralIntegral_iff_of_antiunitary`: `J` carries `f(A)` to `f(B)`.
-/

public section

open MeasureTheory TauCeti
open scoped ComplexConjugate InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  {A : H →ₗ.[ℂ] H} {B : H' →ₗ.[ℂ] H'} {J : H ≃ₗᵢ⋆[ℂ] H'}

omit [CompleteSpace H] [CompleteSpace H'] in
/-- **Antiunitary equivalence reflects the spectral parameter**: if an antiunitary operator `J`
carries the graph of `A` into the graph of `B`, then `R_B(conj z) J = J R_A(z)`. -/
theorem resolvent_conj_apply_of_antiunitary (hJ : ∀ p ∈ A.graph, (J p.1, J p.2) ∈ B.graph) {z : ℂ}
    (hz : z ∈ A.continuousResolventSet) (hz' : conj z ∈ B.continuousResolventSet) (x : H) :
    B.resolvent (conj z) (J x) = J (A.resolvent z x) := by
  have hA := (isResolventAt_iff_forall_mem_graph.1 (isResolventAt_resolvent hz)).1 x
  have hB := (isResolventAt_iff_forall_mem_graph.1 (isResolventAt_resolvent hz')).2 _ (hJ _ hA)
  have h : conj z • J (A.resolvent z x) - J (z • A.resolvent z x - x) = J x := by
    rw [J.map_sub, J.map_smulₛₗ, sub_sub_cancel]
  rwa [h] at hB

/-- **The spectral measure of an antiunitarily equivalent operator.** If an antiunitary operator `J`
carries the graph of a self-adjoint operator `A` into the graph of a self-adjoint operator `B`, then
the spectral measure of `B` is `J P_A J⁻¹`. -/
theorem _root_.IsSelfAdjoint.spectralPVM_eq_antiunitaryConj (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (hJ : ∀ p ∈ A.graph, (J p.1, J p.2) ∈ B.graph) :
    B.spectralPVM hB = (A.spectralPVM hA).antiunitaryConj J := by
  refine ((hB.eq_spectralPVM_iff _).2 fun z hz ξ ↦ ?_).symm
  have hzB : z ∈ B.continuousResolventSet := hB.mem_continuousResolventSet_of_im_ne_zero hz.ne'
  have hzA : conj z ∈ A.continuousResolventSet :=
    hA.mem_continuousResolventSet_of_im_ne_zero (by simpa using hz.ne')
  have hR : B.resolvent z ξ = J (A.resolvent (conj z) (J.symm ξ)) := by
    simpa using resolvent_conj_apply_of_antiunitary hJ hzA (by simpa using hzB) (J.symm ξ)
  have hin := J.toLinearIsometry.inner_map_map_eq_conj (J.symm ξ)
    (A.resolvent (conj z) (J.symm ξ))
  rw [hA.inner_resolvent_apply_eq_integral hzA, ← integral_conj] at hin
  rw [hR, ProjValMeasure.antiunitaryConj_diag]
  simpa using hin

/-- **The Borel calculus of an antiunitarily equivalent operator.** If an antiunitary operator `J`
carries the graph of `A` into that of `B`, both self-adjoint, then it carries the graph of `f(A)`
onto that of `f(B)` for every real Borel function `f`. -/
theorem _root_.IsSelfAdjoint.mem_graph_spectralIntegral_iff_of_antiunitary (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (hJ : ∀ p ∈ A.graph, (J p.1, J p.2) ∈ B.graph) {f : ℝ → ℝ}
    (hf : Measurable f) {x y : H} :
    (J x, J y) ∈ ((B.spectralPVM hB).spectralIntegral (fun t ↦ (f t : ℂ))
        (Complex.measurable_ofReal.comp hf)).graph ↔
      (x, y) ∈ ((A.spectralPVM hA).spectralIntegral (fun t ↦ (f t : ℂ))
        (Complex.measurable_ofReal.comp hf)).graph := by
  have hstar : star (fun t ↦ (f t : ℂ)) = fun t ↦ (f t : ℂ) := by
    ext t
    simp
  rw [hA.spectralPVM_eq_antiunitaryConj hB hJ,
    ProjValMeasure.mem_graph_spectralIntegral_antiunitaryConj_iff]
  simp only [hstar, J.symm_apply_apply]

end LinearPMap
