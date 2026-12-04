/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
public import TauCeti.Analysis.Normed.Operator.Resolvent.SpectrumParts

/-!
# Residual spectrum and the adjoint

For a densely defined partial linear map `A` on a Hilbert space, a point `z` of the residual
spectrum gives an eigenvalue `conj z` of the adjoint `A†`
(`LinearPMap.conj_mem_pointSpectrum_adjoint_of_mem_residualSpectrum`): a nonzero vector
orthogonal to the range of the shift `z • I - A` is an eigenvector of `A†` for `conj z`
(`LinearPMap.forall_inner_smul_sub_eq_zero_iff_exists_adjoint_apply_eq`).

For a self-adjoint `A` the spectrum is real (`IsSelfAdjoint.spectrum_subset_im_eq_zero`), so a
point of the residual spectrum would be an eigenvalue of `A` itself. Hence the residual spectrum
of a self-adjoint operator is empty (`IsSelfAdjoint.residualSpectrum_eq_empty`) and its spectrum
is the union of its point and continuous spectra (`IsSelfAdjoint.spectrum_eq_union`).

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2009, Chapter 2.
* T. Kato, *Perturbation Theory for Linear Operators*, Section III.6.
-/

public section

open Set
open scoped InnerProductSpace ComplexConjugate

namespace LinearPMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {A : E →ₗ.[𝕜] E} {z : 𝕜}

/-- **Residual spectrum and the adjoint.** If `A` is densely defined and `z` is in its residual
spectrum, then `conj z` is an eigenvalue of the adjoint `A†`. -/
theorem conj_mem_pointSpectrum_adjoint_of_mem_residualSpectrum
    (hdense : Dense (A.domain : Set E)) (hz : z ∈ A.residualSpectrum) :
    conj z ∈ A†.pointSpectrum := by
  let L : A.domain →ₗ[𝕜] E := z • A.domain.subtype - A.toFun
  have hL : ⇑L = fun x : A.domain ↦ z • (x : E) - A x := rfl
  have hnd : (LinearMap.range L).topologicalClosure ≠ ⊤ := fun h ↦
    (mem_residualSpectrum_iff.1 hz).2 <| by
      rw [← hL, DenseRange, ← LinearMap.coe_range,
        Submodule.dense_iff_topologicalClosure_eq_top]
      exact h
  rw [Ne, Submodule.topologicalClosure_eq_top_iff] at hnd
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnd
  have horth : ∀ x : A.domain, ⟪y, z • (x : E) - A x⟫_𝕜 = 0 := fun x ↦
    Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self L x) hy
  obtain ⟨hyd, hAy⟩ := (forall_inner_smul_sub_eq_zero_iff_exists_adjoint_apply_eq hdense).1 horth
  exact mem_pointSpectrum_iff_exists.2 ⟨⟨y, hyd⟩, hy0, hAy⟩

end LinearPMap

namespace IsSelfAdjoint

open LinearPMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {A : E →ₗ.[𝕜] E}

/-- **A self-adjoint operator has empty residual spectrum.** -/
theorem residualSpectrum_eq_empty (hA : IsSelfAdjoint A) : A.residualSpectrum = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz ↦ ?_
  have him : RCLike.im z = 0 := hA.spectrum_subset_im_eq_zero (residualSpectrum_subset_spectrum hz)
  have hp := conj_mem_pointSpectrum_adjoint_of_mem_residualSpectrum hA.dense_domain hz
  rw [isSelfAdjoint_def.1 hA, RCLike.conj_eq_iff_im.2 him] at hp
  exact mem_pointSpectrum_iff.1 hp (mem_residualSpectrum_iff.1 hz).1

/-- **The spectrum of a self-adjoint operator** on a Hilbert space is the union of its point and
continuous spectra. -/
theorem spectrum_eq_union (hA : IsSelfAdjoint A) :
    A.spectrum = A.pointSpectrum ∪ A.continuousSpectrum := by
  rw [hA.isClosed.spectrum_eq_union, hA.residualSpectrum_eq_empty, union_empty]

end IsSelfAdjoint
