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

When the modules `E i` and `F` are complete, a family of adjointable maps `T i : E i → F` with
`∑ i, ‖T i‖ < ∞` assembles to an adjointable map `TauCeti.hilbertSum.desc T : hilbertSum A E → F`,
`x ↦ ∑' i, T i (x i)`, the norm-convergent sum of the maps `T i ∘ (single i)*`. It restricts to
`T i` on the `i`-th summand, and its adjoint is `y ↦ ((T i)* y)_i`.

An adjointable map restricting to each `T i` can exist without norm summability: the identity of
`hilbertSum A E` restricts to the isometries `single A E i`. But `desc` only assembles summable
families; otherwise it is the junk value `0`, and for an arbitrary family the pointwise sum
`x ↦ ∑' i, T i (x i)` need not define a bounded map.

## Main declarations

* `TauCeti.hilbertSum.desc`: the assembled adjointable map.
* `TauCeti.hilbertSum.desc_apply`: its value `∑' i, T i (x i)`.
* `TauCeti.hilbertSum.desc_single_apply`, `TauCeti.hilbertSum.desc_comp_single`: its restriction
  to a summand.
* `TauCeti.hilbertSum.adjoint_desc_apply`: the coordinates of its adjoint.
* `TauCeti.hilbertSum.adjointableMap_ext`, `TauCeti.hilbertSum.eq_desc`: an adjointable map out of
  the Hilbert direct sum is determined by its restrictions to the summands, so `desc T` is the
  unique map restricting to each `T i`.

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

/-- The adjointable map out of the Hilbert direct sum assembled from a family `T i : E i → F` of
adjointable maps, defined for every family as the sum `∑' i, T i ∘ (single i)*` in
`AdjointableMap A (hilbertSum A E) F`. When the modules `E i` and `F` are complete and the norms
`‖T i‖` are summable, this sum converges in norm (`TauCeti.hilbertSum.hasSum_desc`) and the map
is `x ↦ ∑' i, T i (x i)` (`TauCeti.hilbertSum.hasSum_desc_apply`). If the sum does not converge,
`desc T` is the junk value `0`. -/
noncomputable def desc (T : ∀ i, AdjointableMap A (E i) F) : AdjointableMap A (hilbertSum A E) F :=
  ∑' i, (T i).comp (single A E i).adjoint

/-- Adjointable maps out of the Hilbert direct sum that agree on every summand are equal. -/
@[ext]
theorem adjointableMap_ext {S S' : AdjointableMap A (hilbertSum A E) F}
    (h : ∀ i, S.comp (single A E i) = S'.comp (single A E i)) : S = S' :=
  AdjointableMap.ext fun x ↦ ((hasSum_single x).map S S.continuous).unique <| by
    convert (hasSum_single x).map S' S'.continuous using 1
    funext i
    simpa using DFunLike.congr_fun (h i) (x i)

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

/-- The value of the assembled map as a sum in `F`. -/
theorem desc_apply {T : ∀ i, AdjointableMap A (E i) F} (hT : Summable fun i ↦ ‖T i‖)
    (x : hilbertSum A E) : desc T x = ∑' i, T i (x i) :=
  (hasSum_desc_apply hT x).tsum_eq.symm

/-- The assembled map restricts to `T i` on the `i`-th summand. -/
@[simp]
theorem desc_single_apply {T : ∀ i, AdjointableMap A (E i) F} (hT : Summable fun i ↦ ‖T i‖)
    (i : ι) (x : E i) : desc T (single A E i x) = T i x := by
  refine (hasSum_desc_apply hT _).unique ?_
  convert _root_.hasSum_single i fun j hj ↦ ?_ using 1
  · simp
  · simp [Pi.single_eq_of_ne hj]

/-- The assembled map composed with the `i`-th inclusion is `T i`. -/
@[simp]
theorem desc_comp_single {T : ∀ i, AdjointableMap A (E i) F} (hT : Summable fun i ↦ ‖T i‖)
    (i : ι) : (desc T).comp (single A E i) = T i :=
  AdjointableMap.ext fun x ↦ by simp [hT]

/-- The adjoint of the assembled map has coordinates `(T i)* y`. -/
@[simp]
theorem adjoint_desc_apply {T : ∀ i, AdjointableMap A (E i) F} (hT : Summable fun i ↦ ‖T i‖)
    (y : F) (i : ι) : (desc T).adjoint y i = (T i).adjoint y := by
  have h : (single A E i).adjoint.comp (desc T).adjoint = (T i).adjoint := by
    rw [← AdjointableMap.adjoint_comp]
    exact congrArg _ (desc_comp_single hT i)
  simpa using DFunLike.congr_fun h y

/-- Uniqueness of the assembled map: an adjointable map out of the Hilbert direct sum that restricts
to `T i` on every summand is `TauCeti.hilbertSum.desc T`. -/
theorem eq_desc {T : ∀ i, AdjointableMap A (E i) F} (hT : Summable fun i ↦ ‖T i‖)
    {S : AdjointableMap A (hilbertSum A E) F} (h : ∀ i, S.comp (single A E i) = T i) :
    S = desc T :=
  adjointableMap_ext fun i ↦ (h i).trans (desc_comp_single hT i).symm

end TauCeti.hilbertSum
