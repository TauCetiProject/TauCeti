/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.HilbertSum
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Adjointable maps out of a Hilbert direct sum

A family of adjointable maps `T i : E i → F` with `∑ i, ‖T i‖ < ∞` assembles to an adjointable map
`TauCeti.hilbertSum.desc T : hilbertSum A E → F`, `x ↦ ∑' i, T i (x i)`, the norm-convergent sum of
the maps `T i ∘ (single i)*`. It restricts to `T i` on the `i`-th summand, and its adjoint is
`y ↦ ((T i)* y)_i`.

Norm summability is sufficient, not necessary: the identity of `hilbertSum A E` restricts to the
isometries `single A E i`. For an arbitrary family the assembled map need not be adjointable.

## Main declarations

* `TauCeti.hilbertSum.desc`: the assembled adjointable map.
* `TauCeti.hilbertSum.desc_single_apply`: its restriction to a summand.
* `TauCeti.hilbertSum.adjoint_desc_apply`: the coordinates of its adjoint.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 1.
-/

public section

open CStarModule
open scoped InnerProductSpace

namespace TauCeti.hilbertSum

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {ι : Type*} [DecidableEq ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℂ (E i)] [∀ i, SMul A (E i)] [∀ i, CStarModule A (E i)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

/-- The adjointable map `x ↦ ∑' i, T i (x i)` out of the Hilbert direct sum assembled from a
family `T i : E i → F` of adjointable maps with summable norms. The sum converges in the norm of
`AdjointableMap A (hilbertSum A E) F`; see `TauCeti.hilbertSum.hasSum_desc`. -/
noncomputable def desc (T : ∀ i, AdjointableMap A (E i) F) : AdjointableMap A (hilbertSum A E) F :=
  ∑' i, (T i).comp (single A E i).adjoint

variable [∀ i, CompleteSpace (E i)] [CompleteSpace F]

/-- For a family with summable norms, the sum defining `TauCeti.hilbertSum.desc` converges in the
operator norm. -/
theorem hasSum_desc {T : ∀ i, AdjointableMap A (E i) F} (hT : Summable fun i ↦ ‖T i‖) :
    HasSum (fun i ↦ (T i).comp (single A E i).adjoint) (desc T) := by
  refine (Summable.of_norm_bounded hT fun i ↦ ?_).hasSum
  refine AdjointableMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  rw [AdjointableMap.comp_apply, adjoint_single_apply]
  exact ((T i).le_opNorm _).trans (by gcongr; exact norm_apply_le x i)

/-- The assembled map sends `x` to `∑ i, T i (x i)`. -/
theorem hasSum_desc_apply {T : ∀ i, AdjointableMap A (E i) F} (hT : Summable fun i ↦ ‖T i‖)
    (x : hilbertSum A E) : HasSum (fun i ↦ T i (x i)) (desc T x) := by
  simpa using ((ContinuousLinearMap.apply ℂ F x).comp
    AdjointableMap.toContinuousLinearMapₗᵢ.toContinuousLinearMap).hasSum (hasSum_desc hT)

/-- The assembled map restricts to `T i` on the `i`-th summand. -/
@[simp]
theorem desc_single_apply {T : ∀ i, AdjointableMap A (E i) F} (hT : Summable fun i ↦ ‖T i‖)
    (i : ι) (x : E i) : desc T (single A E i x) = T i x := by
  refine (hasSum_desc_apply hT _).unique ?_
  convert _root_.hasSum_single i fun j hj ↦ ?_ using 1
  · simp
  · simp [Pi.single_eq_of_ne hj]

/-- The adjoint of the assembled map has coordinates `(T i)* y`. -/
@[simp]
theorem adjoint_desc_apply {T : ∀ i, AdjointableMap A (E i) F} (hT : Summable fun i ↦ ‖T i‖)
    (y : F) (i : ι) : (desc T).adjoint y i = (T i).adjoint y := by
  have h : (single A E i).adjoint.comp (desc T).adjoint = (T i).adjoint := by
    rw [← AdjointableMap.adjoint_comp]
    exact congrArg _ (AdjointableMap.ext fun x ↦ by simp [hT])
  simpa using DFunLike.congr_fun h y

end TauCeti.hilbertSum
