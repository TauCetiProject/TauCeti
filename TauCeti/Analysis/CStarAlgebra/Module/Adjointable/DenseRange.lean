/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Range
public import TauCeti.Analysis.CStarAlgebra.Module.Unitary
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The unitary of an adjointable map with dense range

Let `T : E → F` be an adjointable operator between complete Hilbert C⋆-modules over `A`. The
modulus `|T| = √(T* T)` satisfies `⟪|T| x, |T| y⟫_A = ⟪T x, T y⟫_A`, so the assignment
`|T| x ↦ T x` is a well-defined map from the range of `|T|` to `F` that preserves `A`-valued inner
products. When `T*` has dense range, so does `|T|`, and this map extends by continuity to all of
`E` (`TauCeti.AdjointableMap.denseRange_abs_iff`, which rests on approximating `T*` by `T* T`).
The extension `TauCeti.AdjointableMap.polarIsometry` is a linear isometry `V : E → F` with
`V |T| = T` that preserves the `A`-valued inner product; its range is the closure of the range of
`T`.

If `T` has dense range too, `V` is therefore surjective, and so a module unitary
`TauCeti.AdjointableMap.polarUnitary : E ≅ F` with `T = U |T|`: an adjointable map with dense range
whose adjoint also has dense range identifies its domain and codomain as Hilbert C⋆-modules. Unlike
in Hilbert space, an injective adjointable map need not have a dense-range adjoint, which is why
that hypothesis is stated separately. This identification is the last step of Kasparov's
stabilization theorem.

## Main declarations

* `DenseRange.inner_map_map`: a continuous map between Hilbert C⋆-modules that preserves `A`-valued
  inner products on a dense range preserves them everywhere.
* `TauCeti.AdjointableMap.polarIsometry`: for `T*` with dense range, the linear isometry
  `V : E → F` with `V (|T| x) = T x` (`polarIsometry_apply_abs`), preserving `A`-valued inner
  products (`inner_polarIsometry_polarIsometry`), with range the closure of the range of `T`
  (`range_polarIsometry`), and unique among continuous maps (`polarIsometry_unique`).
* `TauCeti.AdjointableMap.polarUnitary`: for `T` and `T*` with dense range, the module unitary
  `U : E ≅ F` with `U |T| = T` (`toAdjointableMap_polarUnitary_comp_abs`).

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*,
  Proposition 3.8.
-/

public section

/-- A continuous map `U` between Hilbert C⋆-modules preserves `A`-valued inner products as soon as
it does so on a dense range. -/
theorem DenseRange.inner_map_map {A X G F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul A G] [CStarModule A G]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
    {e : X → G} (he : DenseRange e) {U : G → F} (hU : Continuous U)
    (h : ∀ x y, inner A (U (e x)) (U (e y)) = inner A (e x) (e y)) (m m' : G) :
    inner A (U m) (U m') = inner A m m' :=
  he.induction_on₂ (p := fun m m' ↦ inner A (U m) (U m') = inner A m m')
    (isClosed_eq (CStarModule.continuous_inner.comp
      ((hU.comp continuous_fst).prodMk (hU.comp continuous_snd))) CStarModule.continuous_inner)
    h m m'

namespace TauCeti

namespace AdjointableMap

variable {A E F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F] [CompleteSpace F]

/-! ### The isometric part of `T` -/

section Isometry

/-- For an adjointable map `T : E → F` whose adjoint has dense range, the linear isometry
`V : E → F` with `V (|T| x) = T x` for all `x`: the continuous extension of `|T| x ↦ T x` from the
dense range of `|T|`. It preserves `A`-valued inner products (`inner_polarIsometry_polarIsometry`),
and its range is the closure of the range of `T` (`range_polarIsometry`). -/
noncomputable def polarIsometry (T : AdjointableMap A E F) (hT : DenseRange T.adjoint) :
    E →ₗᵢ[ℂ] F :=
  T.toContinuousLinearMap.toLinearMap.extendOfIsometry
    (e := T.abs.toContinuousLinearMap.toLinearMap) (denseRange_abs_iff.2 hT)
    fun x ↦ (norm_abs_apply T x).symm

variable (T : AdjointableMap A E F) (hT : DenseRange T.adjoint)

/-- The isometric part of `T` sends `|T| x` to `T x`. -/
@[simp]
theorem polarIsometry_apply_abs (x : E) : T.polarIsometry hT (T.abs x) = T x :=
  LinearMap.extendOfIsometry_eq _ _ _ x

/-- The isometric part of `T` is the only continuous map sending `|T| x` to `T x` for every `x`. -/
theorem polarIsometry_unique {g : E → F} (hg : Continuous g) (h : ∀ x, g (T.abs x) = T x) :
    ⇑(T.polarIsometry hT) = g :=
  (denseRange_abs_iff.2 hT).equalizer (T.polarIsometry hT).continuous hg <|
    funext fun x ↦ by simp [h]

/-- The isometric part of `T` preserves `A`-valued inner products. -/
@[simp]
theorem inner_polarIsometry_polarIsometry (x y : E) :
    inner A (T.polarIsometry hT x) (T.polarIsometry hT y) = inner A x y :=
  (denseRange_abs_iff.2 hT).inner_map_map (T.polarIsometry hT).continuous
    (fun a b ↦ by simp [inner_abs_abs]) x y

/-- The range of the isometric part of `T` is the closure of the range of `T`. -/
theorem range_polarIsometry : Set.range (T.polarIsometry hT) = closure (Set.range T) := by
  rw [← Set.image_univ, ← (denseRange_abs_iff.2 hT).closure_range,
    ← (T.polarIsometry hT).isometry.isClosedEmbedding.closure_image_eq, ← Set.range_comp,
    show T.polarIsometry hT ∘ T.abs = T from funext (polarIsometry_apply_abs T hT)]

end Isometry

/-! ### The unitary of a map with dense range -/

section Unitary

variable (T : AdjointableMap A E F)

/-- The isometric part of an adjointable map with dense range and dense-range adjoint is
surjective. -/
theorem polarIsometry_surjective (hT : DenseRange T) (hT' : DenseRange T.adjoint) :
    Function.Surjective (T.polarIsometry hT') := by
  rw [← Set.range_eq_univ, range_polarIsometry, hT.closure_range]

/-- **The unitary of an adjointable map with dense range.** If an adjointable map `T : E → F`
between complete Hilbert C⋆-modules has dense range and its adjoint has dense range too, then `E`
and `F` are unitarily isomorphic through the unitary `U` with `U |T| = T`. -/
noncomputable def polarUnitary (hT : DenseRange T) (hT' : DenseRange T.adjoint) :
    CStarModuleUnitary A E F where
  toLinearIsometryEquiv :=
    LinearIsometryEquiv.ofSurjective (T.polarIsometry hT') (polarIsometry_surjective T hT hT')
  inner_map_map' := inner_polarIsometry_polarIsometry T hT'

theorem coe_polarUnitary (hT : DenseRange T) (hT' : DenseRange T.adjoint) :
    ⇑(T.polarUnitary hT hT') = T.polarIsometry hT' :=
  LinearIsometryEquiv.coe_ofSurjective _ (polarIsometry_surjective T hT hT')

/-- The unitary of `T` sends `|T| x` to `T x`. -/
@[simp]
theorem polarUnitary_apply_abs (hT : DenseRange T) (hT' : DenseRange T.adjoint) (x : E) :
    T.polarUnitary hT hT' (T.abs x) = T x := by
  rw [coe_polarUnitary, polarIsometry_apply_abs]

/-- The inverse of the unitary of `T` sends `T x` to `|T| x`. -/
@[simp]
theorem polarUnitary_symm_apply_apply (hT : DenseRange T) (hT' : DenseRange T.adjoint) (x : E) :
    (T.polarUnitary hT hT').symm (T x) = T.abs x := by
  rw [CStarModuleUnitary.symm_apply_eq, polarUnitary_apply_abs]

/-- **Polar decomposition with a unitary.** An adjointable map `T` with dense range whose adjoint
has dense range is `T = U |T|` for the module unitary `U = T.polarUnitary hT hT'`. -/
theorem toAdjointableMap_polarUnitary_comp_abs (hT : DenseRange T)
    (hT' : DenseRange T.adjoint) :
    (T.polarUnitary hT hT').toAdjointableMap.comp T.abs = T :=
  ext fun x ↦ by simp

end Unitary

end AdjointableMap

end TauCeti
