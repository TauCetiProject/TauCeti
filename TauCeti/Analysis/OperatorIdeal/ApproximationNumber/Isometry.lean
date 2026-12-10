/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, GPT-6
-/
module

public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Equivalence

/-!
# Approximation numbers under isometric changes of coordinates

The approximation-number sequence is unchanged by isometric changes of coordinates in the domain
and codomain. The changes of coordinates may be semilinear, for a ring automorphism `σ` of the
scalars and its inverse `σ'`: a `σ`-semilinear isometric equivalence `e : E' ≃ E` in the domain
and a `σ'`-semilinear one `f : F ≃ F'` in the codomain make `f ∘ T ∘ e` linear again. The
linear case is `σ = σ' = id`; over `ℂ` the other case of interest is `σ = σ' = conj`, where `e`
and `f` are conjugate-linear isometries such as complex conjugation on `L²`, and `f ∘ T ∘ e` is
the transpose-type operator `J T J`.

Consequently, two operators related by such a change have the same approximation-number
sequence and Ky Fan prefix gauges. This permits transferring approximation-number invariants
between isometric presentations of operator spaces, even across different universes. The result
applies to seminormed spaces without finite-dimensionality or completeness assumptions.

## Provenance

Adapted from `ForTauCeti/Analysis/OperatorIdeal/ApproximationNumber/Isometry.lean`
in [AIQ-Kitware/aiq-dkps-formalization](https://github.com/AIQ-Kitware/aiq-dkps-formalization)
(Kitware, Inc., Apache-2.0), there for linear isometric equivalences.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {σ σ' : 𝕜 →+* 𝕜}
  [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

section Sandwich

universe uX uY uX' uY'

variable {X : Type uX} {Y : Type uY} {X' : Type uX'} {Y' : Type uY'}
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [SeminormedAddCommGroup X'] [NormedSpace 𝕜 X']
  [SeminormedAddCommGroup Y'] [NormedSpace 𝕜 Y']

/-- Sandwiching an operator by semilinear isometric equivalences does not increase its operator
norm. -/
private theorem nnNorm_semilinearIsometryEquiv_sandwich_le (S : X →L[𝕜] Y) (a : X' ≃ₛₗᵢ[σ] X)
    (b : Y ≃ₛₗᵢ[σ'] Y') :
    ‖b.toLinearIsometry.toContinuousLinearMap.comp
        (S.comp a.toLinearIsometry.toContinuousLinearMap)‖₊ ≤ ‖S‖₊ := by
  refine opNNNorm_le_bound _ _ fun x ↦ ?_
  simpa [← NNReal.coe_le_coe] using S.le_opNorm (a x)

/-- Sandwiching an operator of rank at most `n` by semilinear isometric equivalences gives an
operator of rank at most `n`: its range is the image of the range of the operator under the
semilinear bijection `b`. -/
private theorem rank_semilinearIsometryEquiv_sandwich_le (R : X →L[𝕜] Y) (a : X' ≃ₛₗᵢ[σ] X)
    (b : Y ≃ₛₗᵢ[σ'] Y') {n : ℕ} (hR : (R : X →ₗ[𝕜] Y).rank ≤ n) :
    ((b.toLinearIsometry.toContinuousLinearMap.comp
        (R.comp a.toLinearIsometry.toContinuousLinearMap) : X' →L[𝕜] Y') :
          X' →ₗ[𝕜] Y').rank ≤ n := by
  set RL : X' →ₗ[𝕜] Y' := ((b.toLinearIsometry.toContinuousLinearMap.comp
    (R.comp a.toLinearIsometry.toContinuousLinearMap) : X' →L[𝕜] Y') : X' →ₗ[𝕜] Y')
  have hmem (y : LinearMap.range RL) : b.symm y ∈ LinearMap.range (R : X →ₗ[𝕜] Y) := by
    obtain ⟨x, hx⟩ := y.property
    exact ⟨a x, by simp [RL, ← hx]⟩
  let j : LinearMap.range RL →+ LinearMap.range (R : X →ₗ[𝕜] Y) :=
    { toFun := fun y ↦ ⟨b.symm y, hmem y⟩
      map_zero' := by simp
      map_add' := fun y z ↦ by ext; simp }
  have hj := lift_rank_le_of_injective_injectiveₛ σ' j σ'.injective (fun y z h ↦ ?_)
    fun r y ↦ ?_
  · rw [← Cardinal.lift_le.{uY}, Cardinal.lift_natCast]
    exact hj.trans (by simpa using Cardinal.lift_le.{uY'}.2 hR)
  · exact Subtype.ext (b.symm.injective (congrArg Subtype.val h))
  · ext
    simp only [j, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Submodule.coe_smul, map_smulₛₗ,
      RingHomInvPair.comp_apply_eq₂]

/-- Sandwiching an operator by semilinear isometric equivalences does not increase its
approximation numbers. -/
private theorem singularValue_semilinearIsometryEquiv_sandwich_le (S : X →L[𝕜] Y)
    (a : X' ≃ₛₗᵢ[σ] X) (b : Y ≃ₛₗᵢ[σ'] Y') (n : ℕ) :
    (b.toLinearIsometry.toContinuousLinearMap.comp
        (S.comp a.toLinearIsometry.toContinuousLinearMap)).singularValue n ≤
      S.singularValue n := by
  refine (S.isGLB_singularValue n).2 ?_
  rintro _ ⟨R, hR, rfl⟩
  refine (singularValue_le_nnnorm_sub _ (rank_semilinearIsometryEquiv_sandwich_le R a b hR)).trans
    ?_
  have : b.toLinearIsometry.toContinuousLinearMap.comp
        (S.comp a.toLinearIsometry.toContinuousLinearMap) -
      b.toLinearIsometry.toContinuousLinearMap.comp
        (R.comp a.toLinearIsometry.toContinuousLinearMap) =
      b.toLinearIsometry.toContinuousLinearMap.comp
        ((S - R).comp a.toLinearIsometry.toContinuousLinearMap) := by
    ext x
    simp
  rw [this]
  exact nnNorm_semilinearIsometryEquiv_sandwich_le (S - R) a b

end Sandwich

variable {E F E' F' : Type*}
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- Isometric changes of domain and codomain, semilinear for a ring automorphism `σ` and its
inverse `σ'`, preserve the canonical nonnegative approximation numbers, even across different
universes. For `σ = σ' = id` these are linear isometric changes of coordinates; for
`σ = σ' = conj` conjugate-linear ones. -/
@[simp] theorem singularValue_comp_linearIsometryEquiv
    (T : E →L[𝕜] F) (e : E' ≃ₛₗᵢ[σ] E) (f : F ≃ₛₗᵢ[σ'] F') (n : ℕ) :
    (f.toLinearIsometry.toContinuousLinearMap.comp
        (T.comp e.toLinearIsometry.toContinuousLinearMap)).singularValue n =
      T.singularValue n := by
  refine le_antisymm (singularValue_semilinearIsometryEquiv_sandwich_le T e f n) ?_
  have h := singularValue_semilinearIsometryEquiv_sandwich_le
    (f.toLinearIsometry.toContinuousLinearMap.comp
      (T.comp e.toLinearIsometry.toContinuousLinearMap)) e.symm f.symm n
  have heq : f.symm.toLinearIsometry.toContinuousLinearMap.comp
      ((f.toLinearIsometry.toContinuousLinearMap.comp
        (T.comp e.toLinearIsometry.toContinuousLinearMap)).comp
        e.symm.toLinearIsometry.toContinuousLinearMap) = T := by
    ext x
    simp
  rwa [heq] at h

/-- A change of isometric coordinates, semilinear for `σ` and its inverse `σ'`, preserves the
equivalence class of the approximation-number sequence. -/
@[simp] theorem sameSingularValues_comp_linearIsometryEquiv
    (T : E →L[𝕜] F) (e : E' ≃ₛₗᵢ[σ] E) (f : F ≃ₛₗᵢ[σ'] F') :
    SameSingularValues
      (f.toLinearIsometry.toContinuousLinearMap.comp
        (T.comp e.toLinearIsometry.toContinuousLinearMap)) T := by
  apply (sameSingularValues_iff _ _).2
  intro n
  exact singularValue_comp_linearIsometryEquiv T e f n

/-- Ky Fan prefix gauges are invariant under isometric coordinate changes, semilinear for `σ` and
its inverse `σ'`. -/
@[simp] theorem kyFanGauge_comp_linearIsometryEquiv
    (T : E →L[𝕜] F) (e : E' ≃ₛₗᵢ[σ] E) (f : F ≃ₛₗᵢ[σ'] F') (k : ℕ) :
    (f.toLinearIsometry.toContinuousLinearMap.comp
      (T.comp e.toLinearIsometry.toContinuousLinearMap)).kyFanGauge k = T.kyFanGauge k :=
  (sameSingularValues_comp_linearIsometryEquiv T e f).kyFanGauge_eq k

end ContinuousLinearMap
