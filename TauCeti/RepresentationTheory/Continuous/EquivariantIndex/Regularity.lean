/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Regularity
public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex

/-!
# Regularity squares keep the equivariant index

Let `T : α →ⁱL β` and `T' : α' →ⁱL β'` be equivariant Fredholm operators, and let `i : X' → X` and
`j : Y' → Y` be injective equivariant continuous linear maps with `T (i x) = j (T' x)`. Think of
`T'` as an elliptic operator on a space of more regular vectors and of `i` and `j` as the
inclusions. If `j` has dense range and `T` is *regular*, in the sense that `T x = j y` only when
`x` is in the range of `i`, then `i` and `j` induce isomorphisms from the kernel and the cokernel of
`T'` onto those of `T` (`LinearMap.kerEquivOfRegularity`, `LinearMap.cokerEquivOfRegularity`).
These isomorphisms are equivariant, so `T` and `T'` have the same equivariant index
(`ContIntertwiningMap.equivariantIndex_eq_of_regularity`).

This is the equivariant form of `ContinuousLinearMap.IsFredholm.index_eq_of_regularity`. It is how
the equivariant index of an elliptic operator is seen not to depend on the Sobolev order or on the
norms used to define it.

## Main results

* `ContIntertwiningMap.equivariantIndex_eq_of_regularity`: regularity squares keep the equivariant
  index.
-/

public section

open scoped ContRepresentation

namespace ContIntertwiningMap

variable {𝕜 G X Y X' Y' : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Monoid G]
  [TopologicalSpace G] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y]
  [NormedSpace 𝕜 Y] [NormedAddCommGroup X'] [NormedSpace 𝕜 X'] [NormedAddCommGroup Y']
  [NormedSpace 𝕜 Y']

/-- **Regularity squares keep the equivariant index.** Let `T'` and `T` be equivariant Fredholm
operators with `T (i x) = j (T' x)`, where `i` and `j` are injective and equivariant and `j` has
dense range, such that `T x = j y` only has solutions in the range of `i`. Then `T'` and `T` have
the same equivariant index. -/
theorem equivariantIndex_eq_of_regularity {α : ContRepresentation 𝕜 G X}
    {β : ContRepresentation 𝕜 G Y} {α' : ContRepresentation 𝕜 G X'}
    {β' : ContRepresentation 𝕜 G Y'} {T : α →ⁱL β} {T' : α' →ⁱL β'}
    (hT : T.toContinuousLinearMap.IsFredholm) (hT' : T'.toContinuousLinearMap.IsFredholm)
    (hα : ∀ v, Continuous fun g ↦ α g v) (hβ : ∀ w, Continuous fun g ↦ β g w)
    (hα' : ∀ v, Continuous fun g ↦ α' g v) (hβ' : ∀ w, Continuous fun g ↦ β' g w)
    {i : X' →L[𝕜] X} {j : Y' →L[𝕜] Y} (hcomm : ∀ x, T (i x) = j (T' x))
    (hiG : ∀ g x, i (α' g x) = α g (i x)) (hjG : ∀ g y, j (β' g y) = β g (j y))
    (hi : Function.Injective i) (hj : Function.Injective j) (hjd : DenseRange j)
    (hreg : ∀ x y, T x = j y → ∃ x', i x' = x) :
    T'.equivariantIndex hT' hα' hβ' = T.equivariantIndex hT hα hβ := by
  have := hT.finite_ker
  have := hT.isClosed_range
  have := hT.finite_coker
  rw [T.equivariantIndex_def]
  refine T'.equivariantIndex_eq_sub_of_linearEquiv hT' hα' hβ' _ _ _ _
    (LinearMap.kerEquivOfRegularity (f := T.toContinuousLinearMap.toLinearMap)
      (f' := T'.toContinuousLinearMap.toLinearMap) hcomm hi hj hreg) (fun g x ↦ ?_)
    (LinearMap.cokerEquivOfRegularity (f := T.toContinuousLinearMap.toLinearMap)
      (f' := T'.toContinuousLinearMap.toLinearMap) hcomm hj hreg
      (hT.range_sup_range_eq_top hjd)) fun g y ↦ ?_
  · ext1
    simp [hiG]
  · induction y using Submodule.Quotient.induction_on with
    | H y => simp [hjG]

end ContIntertwiningMap
