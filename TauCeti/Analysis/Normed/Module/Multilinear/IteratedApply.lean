/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
# Iterated application of linear families of operators

Let `T i : E i → (G → G)`, for `i` in a finite type `ι`, be continuous linear maps with values in
the continuous linear endomorphisms of `G`. For an enumeration `e : Fin n ≃ ι`, this file defines
the continuous linear map sending `y : G` to the continuous multilinear map

`z ↦ T (e 0) (z (e 0)) (T (e 1) (z (e 1)) (⋯ y))`

(`ContinuousMultilinearMap.iteratedApplyL`). For instance, a continuous bilinear action
`B : X → (Y → Y)` and continuous linear maps `C i : E i → X` give the family `T i = B ∘ C i`.

## Main definitions

* `ContinuousMultilinearMap.iteratedApplyL e T`: the map `y ↦ z ↦ T (e 0) (z (e 0)) (⋯ y)`, with
  `ContinuousMultilinearMap.iteratedApplyL_apply_apply`.
* `ContinuousMultilinearMap.sumIteratedApplyL e T D`: the finite sum over `j` of these maps for the
  families `T j`, precomposed with continuous linear maps `D j` into `G`, with
  `ContinuousMultilinearMap.sumIteratedApplyL_apply_apply`.
-/

public section

noncomputable section

namespace ContinuousMultilinearMap

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] {E : ι → Type*} {G : Type*}
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [SeminormedAddCommGroup G]
  [NormedSpace 𝕜 G] {N : Type*} [SeminormedAddCommGroup N] [NormedSpace 𝕜 N] {κ : Type*} [Fintype κ]
  {n : ℕ}

/-- For continuous linear maps `T i` from `E i` to the continuous linear endomorphisms of `G` and an
enumeration `e` of the index type, the continuous linear map sending `y : G` to the continuous
multilinear map `z ↦ T (e 0) (z (e 0)) (T (e 1) (z (e 1)) (⋯ y))`. The operators need not commute,
so the map depends on `e`. -/
def iteratedApplyL (e : Fin n ≃ ι) (T : ∀ i, E i →L[𝕜] G →L[𝕜] G) :
    G →L[𝕜] ContinuousMultilinearMap 𝕜 E G :=
  (((ContinuousMultilinearMap.mkPiAlgebraFin 𝕜 n (G →L[𝕜] G)).domDomCongr
    e).compContinuousLinearMap T).flipLinear

/-- The value of `ContinuousMultilinearMap.iteratedApplyL e T` at `y` and `z` is the product of the
operators `T (e k) (z (e k))`, in the order of `k`, applied to `y`. -/
@[simp]
theorem iteratedApplyL_apply_apply (e : Fin n ≃ ι) (T : ∀ i, E i →L[𝕜] G →L[𝕜] G) (y : G)
    (z : ∀ i, E i) :
    iteratedApplyL e T y z = (List.ofFn fun k ↦ T (e k) (z (e k))).prod y := by
  simp [iteratedApplyL]

/-- For families `T j` of continuous linear maps `T j i` from `E i` to the continuous linear
endomorphisms of `G`, continuous linear maps `D j : N → G` and an enumeration `e` of the index type,
the continuous linear map sending `a : N` to the continuous multilinear map
`z ↦ ∑ j, T j (e 0) (z (e 0)) (T j (e 1) (z (e 1)) (⋯ (D j a)))`. -/
def sumIteratedApplyL (e : Fin n ≃ ι) (T : κ → ∀ i, E i →L[𝕜] G →L[𝕜] G) (D : κ → N →L[𝕜] G) :
    N →L[𝕜] ContinuousMultilinearMap 𝕜 E G :=
  ∑ j, iteratedApplyL e (T j) ∘L D j

/-- The value of `ContinuousMultilinearMap.sumIteratedApplyL e T D` at `a` and `z` is the sum over
`j` of the products of the operators `T j (e k) (z (e k))`, in the order of `k`, applied to
`D j a`. -/
@[simp]
theorem sumIteratedApplyL_apply_apply (e : Fin n ≃ ι) (T : κ → ∀ i, E i →L[𝕜] G →L[𝕜] G)
    (D : κ → N →L[𝕜] G) (a : N) (z : ∀ i, E i) :
    sumIteratedApplyL e T D a z =
      ∑ j, (List.ofFn fun k ↦ T j (e k) (z (e k))).prod (D j a) := by
  simp [sumIteratedApplyL]

end ContinuousMultilinearMap
