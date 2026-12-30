/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Fibers.Dimension.Local
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Fibers.Dimension.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.Generalizing.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.Data.ENat.Lattice
import TauCeti.Topology.KrullDimension.Local.OpenMap

/-!
# Additivity of local dimension along smooth morphisms

Let `f : X ⟶ Y` be a smooth morphism of schemes. Its local fibre dimension `f.fiberDimAt x` is the
dimension at `x` of the fibre through `x`. It is the relative dimension of `f` near `x`, so it is
locally constant on `X`.

If `Y` is locally Noetherian, then `dim_x X = dim_{f x} Y + dim_x X_{f x}`. Hence `dim_x (f ≫ g) =
dim_x f + dim_{f x} g` for local fibre dimensions, when `g` is locally of finite type. In particular
étale morphisms preserve local dimension, and precomposing with an étale morphism preserves local
fibre dimension.

## Main results

* `AlgebraicGeometry.Scheme.Hom.fiberDimAt_eq_of_smoothOfRelativeDimension`: the local fibre
  dimension of a morphism smooth of relative dimension `n` is `n`.
* `AlgebraicGeometry.Scheme.Hom.isLocallyConstant_fiberDimAt`: the local fibre dimension of a
  smooth morphism is locally constant.
* `AlgebraicGeometry.Scheme.Hom.topologicalKrullDim_eq_add_of_smoothOfRelativeDimension`: the
  dimension of the source of a surjective morphism smooth of relative dimension `n`.
* `AlgebraicGeometry.Scheme.Hom.topologicalKrullDimAt_eq_add_fiberDimAt`: local dimension along a
  smooth morphism.
* `AlgebraicGeometry.Scheme.Hom.fiberDimAt_comp_eq_add`: local fibre dimension of a composite.
-/

public section

open CategoryTheory Order Topology TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}}

/-- The local fibre dimension of a morphism smooth of relative dimension `n` is `n` at every
point. -/
theorem fiberDimAt_eq_of_smoothOfRelativeDimension (n : ℕ) (f : X ⟶ Y)
    [SmoothOfRelativeDimension n f] (x : X) : f.fiberDimAt x = n :=
  have : Smooth f := SmoothOfRelativeDimension.smooth n f
  f.fiberDimAt_eq_of_pureRelativeDimension n x

/-- If `f` is smooth of relative dimension `n` on an open neighbourhood of `x`, then its local fibre
dimension at `x` is `n`. -/
theorem fiberDimAt_eq_of_smoothOfRelativeDimension_ι_comp {n : ℕ} (f : X ⟶ Y) {V : X.Opens}
    (hV : SmoothOfRelativeDimension n (V.ι ≫ f)) {x : X} (hx : x ∈ V) : f.fiberDimAt x = n :=
  have := hV
  (fiberDimAt_comp_of_isOpenImmersion V.ι f ⟨x, hx⟩).symm.trans
    ((V.ι ≫ f).fiberDimAt_eq_of_smoothOfRelativeDimension n _)

/-- The local fibre dimension of a smooth morphism is locally constant on the source. -/
theorem isLocallyConstant_fiberDimAt (f : X ⟶ Y) [Smooth f] : IsLocallyConstant f.fiberDimAt := by
  refine IsLocallyConstant.iff_exists_open _ |>.mpr fun x ↦ ?_
  obtain ⟨V, n, hx, hV⟩ := f.exists_smoothOfRelativeDimension_ι_comp_of_smooth x
  exact ⟨V, V.isOpen, hx, fun y hy ↦
    (f.fiberDimAt_eq_of_smoothOfRelativeDimension_ι_comp hV hy).trans
      (f.fiberDimAt_eq_of_smoothOfRelativeDimension_ι_comp hV hx).symm⟩

/-- If `f` is smooth of relative dimension `n` and surjective onto a locally Noetherian scheme `Y`,
then `dim X = dim Y + n`. -/
theorem topologicalKrullDim_eq_add_of_smoothOfRelativeDimension (n : ℕ) [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [SmoothOfRelativeDimension n f] [Surjective f] :
    topologicalKrullDim X = topologicalKrullDim Y + n := by
  have : Smooth f := SmoothOfRelativeDimension.smooth n f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  refine f.topologicalKrullDim_eq_add_of_generalizingMap (Flat.generalizingMap f) n fun y ↦ ?_
  -- Every fibre is nonempty and has dimension `n` at each of its points.
  obtain ⟨x, rfl⟩ := f.surjective y
  have : Nonempty (f.fiber (f x)) := ⟨f.asFiber x⟩
  rw [iSup_topologicalKrullDimAt]
  simp_rw [f.topologicalKrullDimAt_fiber, f.fiberDimAt_eq_of_smoothOfRelativeDimension n]
  exact ciSup_const

/-- **Local dimension along a smooth morphism.** For `f : X ⟶ Y` smooth and `Y` locally Noetherian,
`dim_x X = dim_{f x} Y + dim_x X_{f x}`. -/
theorem topologicalKrullDimAt_eq_add_fiberDimAt [IsLocallyNoetherian Y] (f : X ⟶ Y) [Smooth f]
    (x : X) : topologicalKrullDimAt X x = topologicalKrullDimAt Y (f x) + f.fiberDimAt x := by
  obtain ⟨V, n, hxV, hV⟩ := f.exists_smoothOfRelativeDimension_ι_comp_of_smooth x
  rw [f.fiberDimAt_eq_of_smoothOfRelativeDimension_ι_comp hV hxV]
  -- An open `U ⊆ V` has the dimension of its image plus `n`.
  refine f.isOpenMap.topologicalKrullDimAt_eq_add f.continuous V.isOpen hxV fun U hUV hU ↦ ?_
  let U' : X.Opens := ⟨U, hU⟩
  let W : Y.Opens := ⟨f '' U, f.isOpenMap _ hU⟩
  have hUW : U' ≤ f ⁻¹ᵁ W := fun u hu ↦ ⟨u, hu, rfl⟩
  have hUV' : U' ≤ V := hUV
  have : SmoothOfRelativeDimension n (U'.ι ≫ f) := by
    rw [← X.homOfLE_ι hUV', Category.assoc]
    exact IsZariskiLocalAtSource.comp hV _
  have : SmoothOfRelativeDimension n (f.resLE W U' hUW) :=
    (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mpr ⟨inferInstance,
      (pureRelativeDimension_comp_iff_of_injective _ W.ι W.ι.isOpenEmbedding.injective).mp
        (by rw [resLE_comp_ι]; infer_instance)⟩
  have : Surjective (f.resLE W U' hUW) := ⟨by
    rintro ⟨_, u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, Subtype.ext (f.coe_resLE_apply hUW ⟨u, hu⟩)⟩⟩
  exact (f.resLE W U' hUW).topologicalKrullDim_eq_add_of_smoothOfRelativeDimension n

/-- Étale morphisms preserve local dimension. -/
theorem topologicalKrullDimAt_eq_of_etale (f : X ⟶ Y) [Etale f] (x : X) :
    topologicalKrullDimAt X x = topologicalKrullDimAt Y (f x) :=
  f.topologicalKrullDimAt_eq_of_flat_of_locallyQuasiFinite x

/-- The map from the fibre of `f ≫ g` through `x` to the fibre of `g` sends the point `x` to
`f x`. -/
private theorem fiberι_fiberCompMap_asFiber (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    g.fiberι ((f ≫ g) x) (f.fiberCompMap g ((f ≫ g) x) ((f ≫ g).asFiber x)) = f x := by
  rw [← comp_apply, fiberCompMap_fiberι, comp_apply, fiberι_asFiber]

/-- **Local fibre dimension of a composite.** For `f` smooth and `g` locally of finite type, the
local fibre dimension of `f ≫ g` at `x` is that of `f` at `x` plus that of `g` at `f x`. -/
theorem fiberDimAt_comp_eq_add (f : X ⟶ Y) (g : Y ⟶ Z) [Smooth f] [LocallyOfFiniteType g] (x : X) :
    (f ≫ g).fiberDimAt x = f.fiberDimAt x + g.fiberDimAt (f x) := by
  -- The map of fibres over `z` is a base change of `f`, with locally Noetherian target.
  let z := (f ≫ g) x
  have hsq := f.isPullback_fiberCompMap g z
  have : Smooth (f.fiberCompMap g z) := MorphismProperty.of_isPullback hsq.flip ‹Smooth f›
  have : IsLocallyNoetherian (g.fiber z) :=
    LocallyOfFiniteType.isLocallyNoetherian (g.fiberToSpecResidueField z)
  have h := (f.fiberCompMap g z).topologicalKrullDimAt_eq_add_fiberDimAt ((f ≫ g).asFiber x)
  rwa [topologicalKrullDimAt_fiber, topologicalKrullDimAt_fiber, fiberι_fiberCompMap_asFiber,
    hsq.flip.fiberDimAt_eq, fiberι_asFiber, add_comm] at h

/-- Precomposing with an étale morphism preserves local fibre dimension. -/
theorem fiberDimAt_comp_of_etale (f : X ⟶ Y) (g : Y ⟶ Z) [Etale f] (x : X) :
    (f ≫ g).fiberDimAt x = g.fiberDimAt (f x) := by
  -- The map of fibres is a base change of `f`, so it is étale.
  let z := (f ≫ g) x
  have : Etale (f.fiberCompMap g z) :=
    MorphismProperty.of_isPullback (f.isPullback_fiberCompMap g z).flip ‹Etale f›
  have h := (f.fiberCompMap g z).topologicalKrullDimAt_eq_of_etale ((f ≫ g).asFiber x)
  rwa [topologicalKrullDimAt_fiber, topologicalKrullDimAt_fiber, fiberι_asFiber,
    fiberι_fiberCompMap_asFiber] at h

end AlgebraicGeometry.Scheme.Hom
