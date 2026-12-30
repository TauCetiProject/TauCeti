/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Equivalence of norms on a finite-dimensional subspace

On a finite-dimensional normed space all norms are equivalent, and every linear map out of it is
continuous (`LinearMap.toContinuousLinearMap`). This file records the form of that fact used for
subspaces of spaces that carry no norm of their own, such as spaces of smooth sections or of
polynomial functions: over a complete nontrivially normed field, let `S` be a finite-dimensional
subspace of a vector space `X`, and `D : X → Y` a linear map into a normed space, so that `‖D ·‖`
is a seminorm on `S`. Then every linear map `L : X → Z` into a seminormed space that vanishes on
the vectors of `S` killed by `D` is bounded on `S` for that seminorm: `‖L w‖ ≤ C ‖D w‖` for
`w ∈ S` (`LinearMap.exists_norm_le_mul_norm_of_inf_ker_le`). It is enough that the image `D S` be
finite-dimensional. When `D` is injective on `S`, `‖D ·‖` is a norm and the kernel condition is
automatic: a finite-dimensional space of smooth functions lying in two Sobolev spaces is bounded in
either Sobolev norm by the other. When `D` is a lower-order derivative and `L` a higher-order one,
the statement is an inverse inequality: on a finite-dimensional space of polynomials, a lower
derivative bounds a higher one.

Similarly, a family of operators `T i` is bounded by `C ‖f i‖` when every linear relation between
vectors `f i` of a finite-dimensional space also holds between the `T i`: then `T i` is the image of
`f i` under a bounded linear map.

## Main results

* `LinearMap.exists_norm_le_mul_norm_of_inf_ker_le`: on a finite-dimensional subspace, a linear map
  into a normed space dominates every linear map into a seminormed space that vanishes on its
  kernel there.
* `TauCeti.exists_forall_apply_eq_of_ker_linearCombination_le`: a family of operators whose
  linear relations include those of a family `f` in a finite-dimensional space is the image of `f`
  under a continuous linear map.
* `TauCeti.exists_forall_norm_apply_le_mul_of_ker_linearCombination_le`: a family of operators whose
  linear relations include those of a family `f` in a finite-dimensional space is bounded by a
  constant multiple of `‖f i‖`.
-/

public section

namespace LinearMap

/-- **Seminorms on a finite-dimensional subspace.** Over a complete nontrivially normed field, let
`S` be a subspace of a vector space `X`, `D : X → Y` a linear map into a normed space with
finite-dimensional image `D S`, for instance with `S` finite-dimensional, and `L : X → Z` a linear
map into a seminormed space that vanishes on every vector of `S` killed by `D`. Then `D` dominates
`L` on `S`: there is `C` with `‖L w‖ ≤ C ‖D w‖` for every `w ∈ S`. -/
theorem exists_norm_le_mul_norm_of_inf_ker_le {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [AddCommGroup X] [Module 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z] (L : X →ₗ[𝕜] Z) {D : X →ₗ[𝕜] Y}
    {S : Submodule 𝕜 X} [FiniteDimensional 𝕜 (S.map D)] (hD : S ⊓ ker D ≤ ker L) :
    ∃ C, ∀ w ∈ S, ‖L w‖ ≤ C * ‖D w‖ := by
  -- On `S`, `L` factors through `D` as a linear map `g` on the finite-dimensional normed space
  -- `D S`, which is continuous.
  have hker : ker (D.domRestrict S) ≤ ker (L.domRestrict S) := fun w hw ↦
    hD ⟨w.property, by simpa using hw⟩
  have : FiniteDimensional 𝕜 (range (D.domRestrict S)) := by
    rwa [range_domRestrict]
  set g := LinearMap.toContinuousLinearMap
    ((ker (D.domRestrict S)).liftQ (L.domRestrict S) hker ∘ₗ
      (D.domRestrict S).quotKerEquivRange.symm.toLinearMap)
  refine ⟨‖g‖, fun w hw ↦ ?_⟩
  have hDw := mem_range_self (D.domRestrict S) ⟨w, hw⟩
  have hg : g ⟨D.domRestrict S ⟨w, hw⟩, hDw⟩ = L w := by
    simp only [g, coe_toContinuousLinearMap', comp_apply, LinearEquiv.coe_toLinearMap]
    rw [quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply,
      domRestrict_apply]
  rw [← hg]
  simpa using g.le_opNorm ⟨D.domRestrict S ⟨w, hw⟩, hDw⟩

end LinearMap

namespace TauCeti

/-- **Operators with the linear relations of a family of vectors are linear images of it.** Let
`f i` be vectors in a finite-dimensional normed space `V`, and `T i` operators between normed spaces
such that every linear relation between the `f i` holds between the `T i`. Then there is a
continuous linear map `L` on `V` with `L (f i) = T i` for every `i`. -/
theorem exists_forall_apply_eq_of_ker_linearCombination_le {𝕜 ι V X Y : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [FiniteDimensional 𝕜 V] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] {f : ι → V} {T : ι → X →L[𝕜] Y}
    (h : LinearMap.ker (Finsupp.linearCombination 𝕜 f) ≤
      LinearMap.ker (Finsupp.linearCombination 𝕜 T)) :
    ∃ L : V →L[𝕜] X →L[𝕜] Y, ∀ i, L (f i) = T i := by
  -- The map is determined on the span of the `f i`; extend it to `V`.
  obtain ⟨L, hL⟩ := ((LinearMap.ker (Finsupp.linearCombination 𝕜 f)).liftQ _ h ∘ₗ
    (Finsupp.linearCombination 𝕜 f).quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨LinearMap.toContinuousLinearMap L, fun i ↦ ?_⟩
  have hi := LinearMap.congr_fun hL
    ⟨_, LinearMap.mem_range_self (Finsupp.linearCombination 𝕜 f) (Finsupp.single i 1)⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply] at hi
  simpa using hi

/-- **Operators with the linear relations of a family of vectors are bounded by them.** Let `f i`
be vectors in a finite-dimensional normed space `V`, and `T i` operators between normed spaces such
that every linear relation between the `f i` holds between the `T i`. Then the `T i` are bounded in
terms of the `f i`: `‖T i x‖ ≤ C ‖f i‖ ‖x‖`. In particular, if the `f i` are bounded, so are the
`T i`, uniformly. -/
theorem exists_forall_norm_apply_le_mul_of_ker_linearCombination_le {𝕜 ι V X Y : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [FiniteDimensional 𝕜 V] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] {f : ι → V} {T : ι → X →L[𝕜] Y}
    (h : LinearMap.ker (Finsupp.linearCombination 𝕜 f) ≤
      LinearMap.ker (Finsupp.linearCombination 𝕜 T)) :
    ∃ C, ∀ i x, ‖T i x‖ ≤ C * ‖f i‖ * ‖x‖ := by
  obtain ⟨L, hL⟩ := exists_forall_apply_eq_of_ker_linearCombination_le h
  exact ⟨‖L‖, fun i ↦ (T i).le_of_opNorm_le (hL i ▸ L.le_opNorm (f i))⟩

end TauCeti
