/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.OneAddSq
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

/-!
# Self-adjoint operators with compact resolvent

Every nonreal scalar lies in the resolvent set of a self-adjoint partial linear map `D` on a
Hilbert space. Hence `D` has compact resolvent exactly when `R(z) = (z - D)⁻¹` is compact at one,
equivalently every, nonreal `z`; in particular exactly when `(D - i)⁻¹ = R(-i, -D)` is compact,
which is the usual normalization for the Dirac operator of a spectral triple.

On a complex Hilbert space the bounded inverse `K = (1 + D²)⁻¹` of `LinearPMap.invOneAddSq` is
`R(i)* R(i)`, a positive injective operator, and it is compact when `D` has compact resolvent.
Mathlib's spectral theorem for compact self-adjoint operators then applies to `K`: its eigenspaces
for nonzero eigenvalues are finite-dimensional
(`IsCompactOperator.finiteDimensional_eigenspace`) and, since `ker K = 0`,
they span a dense subspace of the Hilbert space. Each of them lies in every iterated domain `D(Dⁿ)`
and is invariant under `D` (`LinearPMap.eigenspace_invOneAddSq_le_domainPow`,
`LinearPMap.apply_mem_eigenspace_invOneAddSq`), so they reduce `D` to finite-dimensional pieces. An
orthonormal eigenbasis of `D` itself is constructed from the resolvent at one real point in
`TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis`.

Two consequences of compact resolvent need no self-adjointness: the kernel is finite-dimensional, so
it admits an orthogonal projection, and the Hilbert space is separable, because the adjoint of an
injective compact resolvent is compact with dense range.

## Main results

* `IsSelfAdjoint.hasCompactResolvent_iff_isCompactOperator_resolvent`: a self-adjoint operator
  has compact resolvent exactly when its resolvent at a given nonreal point is compact.
* `IsSelfAdjoint.hasCompactResolvent_iff_isCompactOperator_resolvent_neg_neg`: the same for the
  inverse `(D - z)⁻¹`.
* `IsSelfAdjoint.hasCompactResolvent_toPMap_top_iff`: a bounded self-adjoint operator on a
  complex Hilbert space has compact resolvent if and only if the Hilbert space is
  finite-dimensional.
* `IsSelfAdjoint.invOneAddSq_eq_adjoint_comp`: `(1 + D²)⁻¹ = R(i)* R(i)`.
* `IsSelfAdjoint.isPositive_invOneAddSq`: `(1 + D²)⁻¹` is a positive operator.
* `LinearPMap.HasCompactResolvent.hasOrthogonalProjection_ker`: the finite-dimensional kernel of
  an operator with compact resolvent admits an orthogonal projection.
* `LinearPMap.HasCompactResolvent.separableSpace`: a Hilbert space over `ℝ` or `ℂ` carrying an
  operator with compact resolvent is separable.
* `LinearPMap.IsFormalAdjoint.orthogonalComplement_iSup_eigenspaces_invOneAddSq_eq_bot`: for a
  symmetric operator with compact resolvent, the eigenspaces of `(1 + D²)⁻¹` for nonzero eigenvalues
  span a dense subspace.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*,
  §XIII.14.
* A. Connes, *Noncommutative Geometry*, Chapter IV, §2.
-/

public section

noncomputable section

namespace TauCeti

open _root_.LinearPMap Module End

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {A : E →ₗ.[𝕜] E} {z : 𝕜}

/-- A self-adjoint operator has compact resolvent exactly when its resolvent `(z - A)⁻¹` at a
given nonreal point `z` is compact. -/
theorem _root_.IsSelfAdjoint.hasCompactResolvent_iff_isCompactOperator_resolvent
    (hA : IsSelfAdjoint A) (hz : RCLike.im z ≠ 0) :
    A.HasCompactResolvent ↔ IsCompactOperator (A.resolvent z) :=
  LinearPMap.hasCompactResolvent_iff_isCompactOperator_resolvent
    (hA.mem_continuousResolventSet_of_im_ne_zero hz)

/-- A self-adjoint operator has compact resolvent exactly when the inverse
`(A - z)⁻¹ = R(-z, -A)` at a given nonreal point `z` is compact. For `z = i` this is the
condition that `(A - i)⁻¹` be compact. -/
theorem _root_.IsSelfAdjoint.hasCompactResolvent_iff_isCompactOperator_resolvent_neg_neg
    (hA : IsSelfAdjoint A) (hz : RCLike.im z ≠ 0) :
    A.HasCompactResolvent ↔ IsCompactOperator ((-A).resolvent (-z)) := by
  rw [← hasCompactResolvent_neg_iff]
  exact LinearPMap.hasCompactResolvent_iff_isCompactOperator_resolvent
    (mem_continuousResolventSet_neg_iff.mpr (hA.mem_continuousResolventSet_of_im_ne_zero hz))

/-- An operator with compact resolvent has a finite-dimensional, hence complete, kernel, which
therefore admits an orthogonal projection. -/
theorem _root_.LinearPMap.HasCompactResolvent.hasOrthogonalProjection_ker {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {A : F →ₗ.[𝕜] F} (h : A.HasCompactResolvent) :
    A.ker.HasOrthogonalProjection := by
  have := h.finiteDimensional_ker
  infer_instance

/-- A Hilbert space over `ℝ` or `ℂ` carrying a partial linear map with compact resolvent is
separable. Neither symmetry nor a dense domain is assumed. -/
theorem _root_.LinearPMap.HasCompactResolvent.separableSpace (h : A.HasCompactResolvent) :
    TopologicalSpace.SeparableSpace E := by
  -- The adjoint of an injective compact resolvent is compact and has dense range.
  obtain ⟨z, hz, hc⟩ := hasCompactResolvent_def.1 h
  have hR : DenseRange (A.resolvent z).adjoint := by
    rw [← ContinuousLinearMap.adjoint_injective_iff_denseRange, ContinuousLinearMap.adjoint_adjoint]
    exact resolvent_injective hz
  exact IsCompactOperator.separableSpace_of_denseRange
    (f := ((A.resolvent z).adjoint : E →ₗ[𝕜] E))
    (by simpa only [ContinuousLinearMap.coe_coe] using hc.adjoint)
    (by rwa [ContinuousLinearMap.coe_coe])

end RCLike

section Complex

open Complex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-- A bounded self-adjoint operator on a complex Hilbert space has compact resolvent if and only
if the Hilbert space is finite-dimensional. -/
theorem _root_.IsSelfAdjoint.hasCompactResolvent_toPMap_top_iff {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) :
    ((T : H →ₗ[ℂ] H).toPMap ⊤).HasCompactResolvent ↔ FiniteDimensional ℂ H := by
  refine ⟨LinearPMap.finiteDimensional_of_hasCompactResolvent_toPMap_top, fun _ ↦ ?_⟩
  have : ProperSpace H := FiniteDimensional.proper ℂ H
  rw [(LinearPMap.isSelfAdjoint_toPMap_top hT).hasCompactResolvent_iff_isCompactOperator_resolvent
    (z := Complex.I) (by simp)]
  exact isCompactOperator_of_locallyCompactSpace_dom _

/-- For a self-adjoint operator, `(1 + A²)⁻¹ = R(i)* R(i)`. -/
theorem _root_.IsSelfAdjoint.invOneAddSq_eq_adjoint_comp (hA : IsSelfAdjoint A) :
    A.invOneAddSq = (A.resolvent I).adjoint ∘L A.resolvent I := by
  rw [hA.adjoint_resolvent, conj_I, invOneAddSq_def]

/-- For a self-adjoint operator, `(1 + A²)⁻¹` is a positive operator. -/
theorem _root_.IsSelfAdjoint.isPositive_invOneAddSq (hA : IsSelfAdjoint A) :
    A.invOneAddSq.IsPositive := by
  rw [hA.invOneAddSq_eq_adjoint_comp]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self _

/-- For a symmetric operator `A` with compact resolvent, the eigenspaces of the compact positive
injective operator `(1 + A²)⁻¹` for nonzero eigenvalues span a dense subspace: their orthogonal
complement is zero. -/
theorem _root_.LinearPMap.IsFormalAdjoint.orthogonalComplement_iSup_eigenspaces_invOneAddSq_eq_bot
    (hsymm : A.IsFormalAdjoint A) (h : A.HasCompactResolvent) :
    (⨆ (μ : ℂ) (_ : μ ≠ 0), eigenspace (A.invOneAddSq : End ℂ H) μ)ᗮ = ⊥ := by
  -- There is a real resolvent point, so `A` is self-adjoint.
  obtain ⟨t, -, ht⟩ := h.exists_mem_Ioo_ofReal_mem_continuousResolventSet one_pos
  have hA : IsSelfAdjoint A :=
    hsymm.isSelfAdjoint_of_surjective_smul_sub (RCLike.ofReal_im t)
      (smul_sub_bijective ht).surjective
  have h0 := eigenspace_invOneAddSq_zero_eq_bot hA.I_mem_continuousResolventSet
    hA.neg_I_mem_continuousResolventSet
  have hsup := iSup_split_single (fun μ => eigenspace (A.invOneAddSq : End ℂ H) μ) 0
  rw [h0, bot_sup_eq] at hsup
  rw [← hsup]
  exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    h.isCompactOperator_invOneAddSq hA.isPositive_invOneAddSq.isSymmetric

end Complex

end TauCeti
