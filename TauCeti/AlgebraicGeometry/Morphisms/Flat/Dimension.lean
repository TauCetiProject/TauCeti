/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Fibers.Dimension.Local
public import TauCeti.Topology.KrullDimension.Local
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Morphisms.Generalizing.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.KrullDimension.Local.OpenMap

/-!
# Dimension under flat morphisms

A flat morphism of schemes is generalizing, so a flat, surjective morphism `f : X ⟶ Y` cannot
increase dimension, and if it is moreover locally quasi-finite it preserves dimension. A flat,
locally quasi-finite morphism locally of finite presentation is open, and preserves local dimension.
Precomposing with such a morphism, for instance an étale one, preserves local fibre dimension.

If `X` is locally Noetherian and `f : X ⟶ Y` is flat, surjective and of pure relative dimension `n`,
then `dim X = dim Y + n`. If `f` is flat and locally of finite type, `Y` is locally Noetherian and
`f` has pure relative dimension `n` near `x`, then `dim_x X = dim_{f x} Y + n`, and precomposing
with `f` adds `n` to the local fibre dimension at `x`. The local statements need `f` to be locally
of finite type: `Spec k⟦t⟧ ⟶ Spec k` is flat of pure relative dimension `1`, but `Spec k⟦t⟧` has
local dimension `0` at its generic point. The case of smooth morphisms is in
`TauCeti.AlgebraicGeometry.Morphisms.Smooth.FiberDimension`.

The pointwise dimension formula for generalizing morphisms, which in particular applies to flat
ones, is `AlgebraicGeometry.Scheme.Hom.coheight_eq_coheight_add_coheight_preimage` in
`TauCeti.AlgebraicGeometry.Morphisms.Generalizing.Dimension`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.topologicalKrullDim_le_of_flat_of_surjective`: a flat,
  surjective morphism of schemes cannot increase dimension.
* `Scheme.Hom.topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite`: a flat,
  surjective, locally quasi-finite morphism of schemes preserves dimension.
* `Scheme.Hom.topologicalKrullDim_opens_eq_of_flat_of_surjective_of_locallyQuasiFinite`: the
  condition that every nonempty open has a prescribed dimension descends along such a morphism.
* `Scheme.Hom.topologicalKrullDimAt_eq_add_of_resLE`: the local dimension of the source of an open
  morphism, from the dimensions of the sources and targets of its surjective restrictions to opens.
* `Scheme.Hom.topologicalKrullDimAt_eq_of_flat_of_locallyQuasiFinite`: a flat, locally
  quasi-finite morphism locally of finite presentation preserves local dimension.
* `Scheme.Hom.fiberDimAt_comp_of_flat_of_locallyQuasiFinite`: precomposing with such a morphism
  preserves local fibre dimension.
* `Scheme.Hom.topologicalKrullDim_eq_add_of_flat_of_pureRelativeDimension`: the dimension of the
  source of a flat, surjective morphism of pure relative dimension `n`.
* `Scheme.Hom.topologicalKrullDimAt_eq_add_of_flat_of_pureRelativeDimension`: the local dimension of
  the source of a flat morphism at a point near which it has pure relative dimension `n`.
* `Scheme.Hom.fiberDimAt_comp_eq_add_of_flat_of_pureRelativeDimension`: the local fibre dimension of
  a composite whose first factor is such a morphism.
-/

public section

open CategoryTheory Topology AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X Y Z : Scheme.{u}}

/-- The target of a flat, surjective morphism of schemes has Krull dimension at most that of
the source. -/
theorem Scheme.Hom.topologicalKrullDim_le_of_flat_of_surjective (f : X ⟶ Y)
    [Flat f] [Surjective f] : topologicalKrullDim Y ≤ topologicalKrullDim X :=
  (Flat.generalizingMap f).topologicalKrullDim_le_of_surjective f.continuous f.surjective

/-- A flat, surjective, locally quasi-finite morphism of schemes preserves Krull dimension.
In particular, this applies to finite faithfully flat covers. -/
theorem Scheme.Hom.topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite (f : X ⟶ Y)
    [Flat f] [Surjective f] [LocallyQuasiFinite f] :
    topologicalKrullDim X = topologicalKrullDim Y :=
  le_antisymm f.topologicalKrullDim_le f.topologicalKrullDim_le_of_flat_of_surjective

/-- If every nonempty open of the source of a flat, surjective, locally quasi-finite morphism
has dimension `d`, the same holds for every nonempty open of its target. This is the dimension
condition used together with descent of regularity along finite faithfully flat covers. -/
theorem Scheme.Hom.topologicalKrullDim_opens_eq_of_flat_of_surjective_of_locallyQuasiFinite
    (f : X ⟶ Y) [Flat f] [Surjective f] [LocallyQuasiFinite f] {d : WithBot ℕ∞}
    (hd : ∀ U : X.Opens, Nonempty U → topologicalKrullDim U = d)
    (U : Y.Opens) [Nonempty U] : topologicalKrullDim U = d := by
  have : Surjective (f ∣_ U) := IsZariskiLocalAtTarget.restrict ‹Surjective f› U
  have : Nonempty (f ⁻¹ᵁ U) := by
    obtain ⟨x, -⟩ := (f ∣_ U).surjective (Classical.choice ‹Nonempty U›)
    exact ⟨x⟩
  rw [← (f ∣_ U).topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite]
  exact hd (f ⁻¹ᵁ U) inferInstance

/-- Let `f` be open and let `V` be an open neighbourhood of `x`. If every surjective restriction
`U ⟶ W` of `f` to opens with `U ≤ V` satisfies `dim U = dim W + d`, then
`dim_x X = dim_{f x} Y + d`. -/
theorem Scheme.Hom.topologicalKrullDimAt_eq_add_of_resLE (f : X ⟶ Y) (hf : IsOpenMap f)
    {V : X.Opens} {x : X} (hx : x ∈ V) {d : WithBot ℕ∞}
    (h : ∀ (U : X.Opens) (W : Y.Opens) (hUW : U ≤ f ⁻¹ᵁ W), U ≤ V → Surjective (f.resLE W U hUW) →
      topologicalKrullDim U = topologicalKrullDim W + d) :
    TauCeti.topologicalKrullDimAt X x = TauCeti.topologicalKrullDimAt Y (f x) + d := by
  refine hf.topologicalKrullDimAt_eq_add f.continuous V.isOpen hx fun U hUV hU ↦ ?_
  have hUW : (⟨U, hU⟩ : X.Opens) ≤ f ⁻¹ᵁ ⟨f '' U, hf _ hU⟩ := fun u hu ↦ ⟨u, hu, rfl⟩
  exact h ⟨U, hU⟩ ⟨f '' U, hf _ hU⟩ hUW hUV (f.surjective_resLE_of_subset_image hUW subset_rfl)

/-- A flat, locally quasi-finite morphism locally of finite presentation, for instance an étale
morphism, preserves local Krull dimension. -/
theorem Scheme.Hom.topologicalKrullDimAt_eq_of_flat_of_locallyQuasiFinite (f : X ⟶ Y)
    [Flat f] [LocallyQuasiFinite f] [LocallyOfFinitePresentation f] (x : X) :
    TauCeti.topologicalKrullDimAt X x = TauCeti.topologicalKrullDimAt Y (f x) := by
  rw [f.topologicalKrullDimAt_eq_add_of_resLE f.isOpenMap (V := ⊤) (d := 0) trivial, add_zero]
  -- The restrictions of `f` are flat and locally quasi-finite.
  intro U W hUW _ _
  have : LocallyQuasiFinite (f.resLE W U hUW) := by
    have : LocallyQuasiFinite (f.resLE W U hUW ≫ W.ι) := by
      rw [Scheme.Hom.resLE_comp_ι]
      infer_instance
    exact .of_comp _ W.ι
  rw [add_zero]
  exact (f.resLE W U hUW).topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite

/-- Precomposing with a flat, locally quasi-finite morphism locally of finite presentation, for
instance an étale morphism, preserves local fibre dimension. -/
theorem Scheme.Hom.fiberDimAt_comp_of_flat_of_locallyQuasiFinite (f : X ⟶ Y) (g : Y ⟶ Z)
    [Flat f] [LocallyQuasiFinite f] [LocallyOfFinitePresentation f] (x : X) :
    (f ≫ g).fiberDimAt x = g.fiberDimAt (f x) := by
  -- The map of fibres is a base change of `f`, so it has the same three properties.
  let z := (f ≫ g) x
  have hsq := (f.isPullback_fiberCompMap g z).flip
  have : Flat (f.fiberCompMap g z) := MorphismProperty.of_isPullback hsq ‹Flat f›
  have : LocallyQuasiFinite (f.fiberCompMap g z) :=
    MorphismProperty.of_isPullback hsq ‹LocallyQuasiFinite f›
  have : LocallyOfFinitePresentation (f.fiberCompMap g z) :=
    MorphismProperty.of_isPullback hsq ‹LocallyOfFinitePresentation f›
  have h := (f.fiberCompMap g z).topologicalKrullDimAt_eq_of_flat_of_locallyQuasiFinite
    ((f ≫ g).asFiber x)
  rwa [topologicalKrullDimAt_fiber, topologicalKrullDimAt_fiber, fiberι_asFiber,
    fiberι_fiberCompMap_asFiber] at h

/-- If `X` is locally Noetherian and `f : X ⟶ Y` is flat, surjective and of pure relative dimension
`n`, then `dim X = dim Y + n`. -/
theorem Scheme.Hom.topologicalKrullDim_eq_add_of_flat_of_pureRelativeDimension (n : ℕ)
    [IsLocallyNoetherian X] (f : X ⟶ Y) [Flat f] [PureRelativeDimension n f] [Surjective f] :
    topologicalKrullDim X = topologicalKrullDim Y + n := by
  refine f.topologicalKrullDim_eq_add_of_generalizingMap (Flat.generalizingMap f) n fun y ↦ ?_
  -- Every fibre is nonempty, so it has dimension `n`.
  obtain ⟨x, rfl⟩ := f.surjective y
  have : Nonempty (f.fiber (f x)) := ⟨f.asFiber x⟩
  exact f.topologicalKrullDim_fiber_eq_of_pureRelativeDimension n (f x)

/-- **Local dimension along a flat morphism.** Let `f : X ⟶ Y` be flat and locally of finite
type, with `Y` locally Noetherian. If `f` has pure relative dimension `n` on an open
neighbourhood of `x`, then `dim_x X = dim_{f x} Y + n`. -/
theorem Scheme.Hom.topologicalKrullDimAt_eq_add_of_flat_of_pureRelativeDimension {n : ℕ}
    [IsLocallyNoetherian Y] (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] {V : X.Opens}
    [PureRelativeDimension n (V.ι ≫ f)] {x : X} (hx : x ∈ V) :
    TauCeti.topologicalKrullDimAt X x = TauCeti.topologicalKrullDimAt Y (f x) + n := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  refine f.topologicalKrullDimAt_eq_add_of_resLE f.isOpenMap hx fun U W hUW hUV _ ↦ ?_
  have : PureRelativeDimension n (f.resLE W U hUW) := by
    rw [← pureRelativeDimension_comp_iff_of_injective _ W.ι W.ι.isOpenEmbedding.injective,
      Scheme.Hom.resLE_comp_ι, ← X.homOfLE_ι hUV, Category.assoc]
    infer_instance
  exact (f.resLE W U hUW).topologicalKrullDim_eq_add_of_flat_of_pureRelativeDimension n

/-- Let `f` and `g` be locally of finite type, and `f` flat. If `f` has pure relative dimension `n`
on an open neighbourhood of `x`, then the local fibre dimension of `f ≫ g` at `x` is that of `g` at
`f x` plus `n`. -/
theorem Scheme.Hom.fiberDimAt_comp_eq_add_of_flat_of_pureRelativeDimension {n : ℕ} (f : X ⟶ Y)
    (g : Y ⟶ Z) [Flat f] [LocallyOfFiniteType f] [LocallyOfFiniteType g] {V : X.Opens}
    [PureRelativeDimension n (V.ι ≫ f)] {x : X} (hx : x ∈ V) :
    (f ≫ g).fiberDimAt x = g.fiberDimAt (f x) + n := by
  -- The map of fibres over `z` is a base change of `f`, with locally Noetherian target.
  let z := (f ≫ g) x
  have hsq := (f.isPullback_fiberCompMap g z).flip
  have : Flat (f.fiberCompMap g z) := MorphismProperty.of_isPullback hsq ‹Flat f›
  have : LocallyOfFiniteType (f.fiberCompMap g z) :=
    MorphismProperty.of_isPullback hsq ‹LocallyOfFiniteType f›
  have : IsLocallyNoetherian (g.fiber z) :=
    LocallyOfFiniteType.isLocallyNoetherian (g.fiberToSpecResidueField z)
  -- Its restriction to the inverse image of `V` is a base change of the restriction of `f` to `V`.
  have : PureRelativeDimension n (((f ≫ g).fiberι z ⁻¹ᵁ V).ι ≫ f.fiberCompMap g z) :=
    .of_isPullback ((isPullback_morphismRestrict ((f ≫ g).fiberι z) V).paste_vert hsq)
  have h := (f.fiberCompMap g z).topologicalKrullDimAt_eq_add_of_flat_of_pureRelativeDimension
    (V := (f ≫ g).fiberι z ⁻¹ᵁ V) (n := n) (x := (f ≫ g).asFiber x)
    (by rwa [Scheme.Hom.mem_preimage, fiberι_asFiber])
  rwa [topologicalKrullDimAt_fiber, topologicalKrullDimAt_fiber, fiberι_asFiber,
    fiberι_fiberCompMap_asFiber] at h

end AlgebraicGeometry
