/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Fibers.Dimension.Local
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth

/-!
# Additivity of local dimension along smooth morphisms

Let `f : X ⟶ Y` be a smooth morphism of schemes. Its local fibre dimension `f.fiberDimAt x` is the
dimension at `x` of the fibre through `x`. It is the relative dimension of `f` near `x`, so it is
locally constant on `X`.

If `Y` is locally Noetherian, then `dim_x X = dim_{f x} Y + dim_x X_{f x}`. Hence `dim_x (f ≫ g) =
dim_x f + dim_{f x} g` for local fibre dimensions, when `g` is locally of finite type. These are
cases of results on flat morphisms having a pure relative dimension near `x`, proved in
`TauCeti.AlgebraicGeometry.Morphisms.Flat.Dimension`.

Étale morphisms preserve local dimension, and precomposing with one preserves local fibre dimension.
These are the cases of an étale morphism in
`Scheme.Hom.topologicalKrullDimAt_eq_of_flat_of_locallyQuasiFinite` and
`Scheme.Hom.fiberDimAt_comp_of_flat_of_locallyQuasiFinite`.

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

/-- Near every point of its source, a smooth morphism has some pure relative dimension. -/
private theorem exists_pureRelativeDimension_ι_comp (f : X ⟶ Y) [Smooth f] (x : X) :
    ∃ (V : X.Opens) (n : ℕ), x ∈ V ∧ PureRelativeDimension n (V.ι ≫ f) :=
  have ⟨V, n, hx, hV⟩ := f.exists_smoothOfRelativeDimension_ι_comp_of_smooth x
  ⟨V, n, hx, ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hV).2⟩

/-- The local fibre dimension of a smooth morphism is locally constant on the source. -/
theorem isLocallyConstant_fiberDimAt (f : X ⟶ Y) [Smooth f] : IsLocallyConstant f.fiberDimAt := by
  refine IsLocallyConstant.iff_exists_open _ |>.mpr fun x ↦ ?_
  obtain ⟨V, n, hx, _⟩ := f.exists_pureRelativeDimension_ι_comp x
  exact ⟨V, V.isOpen, hx, fun y hy ↦ (f.fiberDimAt_eq_of_pureRelativeDimension_ι_comp hy).trans
    (f.fiberDimAt_eq_of_pureRelativeDimension_ι_comp hx).symm⟩

/-- If `f` is smooth of relative dimension `n` and surjective onto a locally Noetherian scheme `Y`,
then `dim X = dim Y + n`. -/
theorem topologicalKrullDim_eq_add_of_smoothOfRelativeDimension (n : ℕ) [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [SmoothOfRelativeDimension n f] [Surjective f] :
    topologicalKrullDim X = topologicalKrullDim Y + n :=
  have : Smooth f := SmoothOfRelativeDimension.smooth n f
  f.topologicalKrullDim_eq_add_of_flat_of_pureRelativeDimension n

/-- **Local dimension along a smooth morphism.** For `f : X ⟶ Y` smooth and `Y` locally Noetherian,
`dim_x X = dim_{f x} Y + dim_x X_{f x}`. -/
theorem topologicalKrullDimAt_eq_add_fiberDimAt [IsLocallyNoetherian Y] (f : X ⟶ Y) [Smooth f]
    (x : X) : topologicalKrullDimAt X x = topologicalKrullDimAt Y (f x) + f.fiberDimAt x := by
  obtain ⟨V, n, hx, _⟩ := f.exists_pureRelativeDimension_ι_comp x
  rw [f.fiberDimAt_eq_of_pureRelativeDimension_ι_comp hx]
  exact f.topologicalKrullDimAt_eq_add_of_flat_of_pureRelativeDimension hx

/-- **Local fibre dimension of a composite.** For `f` smooth and `g` locally of finite type, the
local fibre dimension of `f ≫ g` at `x` is that of `f` at `x` plus that of `g` at `f x`. -/
theorem fiberDimAt_comp_eq_add (f : X ⟶ Y) (g : Y ⟶ Z) [Smooth f] [LocallyOfFiniteType g] (x : X) :
    (f ≫ g).fiberDimAt x = f.fiberDimAt x + g.fiberDimAt (f x) := by
  obtain ⟨V, n, hx, _⟩ := f.exists_pureRelativeDimension_ι_comp x
  rw [f.fiberDimAt_eq_of_pureRelativeDimension_ι_comp hx, add_comm]
  exact f.fiberDimAt_comp_eq_add_of_flat_of_pureRelativeDimension g hx

end AlgebraicGeometry.Scheme.Hom
