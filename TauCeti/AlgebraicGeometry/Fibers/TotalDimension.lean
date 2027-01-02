/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Fibers.Dimension.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.Data.ENat.Lattice
import TauCeti.Topology.Sober

/-!
# Total dimension from the fibers of a morphism

For a morphism of schemes locally of finite type over a field, the dimension of the source
is the supremum over target points of the dimension of their closures plus the dimension of
their scheme-theoretic fibers. A constant fiber dimension therefore gives an additive formula.
The dimension takes values in `WithBot ℕ∞`, with bottom for an empty scheme.

Conversely, a family of morphisms `f i : X i ⟶ Y` with large fibers over the generic points of `Y`
bounds the dimension of `Y` by the dimensions of the schemes `X i`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.topologicalKrullDim_eq_iSup_height_add_fiber`: the source dimension
  as a supremum over the target points.
* `AlgebraicGeometry.Scheme.Hom.topologicalKrullDim_eq_add_of_fiber`: the formula for a constant
  fiber dimension.
* `AlgebraicGeometry.Scheme.Hom.topologicalKrullDim_eq_add_of_smoothOfRelativeDimension`: a
  surjective morphism smooth of relative dimension `n` raises the dimension by `n`.
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_pullback_of_smoothOfRelativeDimension`: the
  dimension of a product with a smooth scheme over a field.
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_le_of_forall_exists_le_fiber`: the bound on the
  target dimension from a family of morphisms.

The argument takes suprema in the pointwise dimension formula
`TauCeti.AlgebraicGeometry.height_eq_height_add_height_asFiber`.
-/

public section

open CategoryTheory Order AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.Hom

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [hX : LocallyOfFiniteType (X ↘ Spec (.of k))] [hY : LocallyOfFiniteType (Y ↘ Spec (.of k))]
    (f : X ⟶ Y) [hOver : f.IsOver (Spec (.of k))]

include hX hY hOver

/-- The source dimension is the supremum of the sums of the dimension of each point closure
in the target and the dimension of the fiber over that point. Empty fibers contribute bottom. -/
theorem topologicalKrullDim_eq_iSup_height_add_fiber :
    topologicalKrullDim X = ⨆ y : Y, (height y : WithBot ℕ∞) + topologicalKrullDim (f.fiber y) := by
  -- Group the source points by their image and take the supremum over each fiber.
  simp_rw [TauCeti.topologicalKrullDim_eq_iSup_height, WithBot.add_iSup_enat, ← WithBot.coe_add]
  apply le_antisymm
  · refine iSup_le fun x ↦ le_iSup_of_le (f x) (le_iSup_of_le (f.asFiber x) ?_)
    rw [TauCeti.AlgebraicGeometry.height_eq_height_add_height_asFiber k f x]
  · refine iSup_le fun y ↦ iSup_le fun z ↦ ?_
    obtain ⟨⟨x, hxy⟩, rfl⟩ := (f.fiberHomeo y).symm.surjective z
    obtain rfl : f x = y := hxy
    apply le_iSup_of_le x
    -- The inverse fiber homeomorphism sends this pair to the canonical point in the fiber.
    change ((height (f x) + height (f.asFiber x) : ℕ∞) : WithBot ℕ∞) ≤ (height x : WithBot ℕ∞)
    rw [TauCeti.AlgebraicGeometry.height_eq_height_add_height_asFiber k f x]

/-- Over a field, a morphism between locally finite type schemes whose fibers all have
dimension `d` has source dimension equal to its target dimension plus `d`. -/
theorem topologicalKrullDim_eq_add_of_fiber (d : WithBot ℕ∞)
    (hf : ∀ y, topologicalKrullDim (f.fiber y) = d) :
    topologicalKrullDim X = topologicalKrullDim Y + d := by
  rw [f.topologicalKrullDim_eq_iSup_height_add_fiber k,
    TauCeti.topologicalKrullDim_eq_iSup_height Y, add_comm _ d, WithBot.add_iSup_enat]
  simp_rw [hf, add_comm d]

/-- Over a field, a surjective morphism between schemes locally of finite type that is smooth of
relative dimension `n` raises the dimension by `n`. -/
theorem topologicalKrullDim_eq_add_of_smoothOfRelativeDimension (n : ℕ)
    [SmoothOfRelativeDimension n f] [Surjective f] :
    topologicalKrullDim X = topologicalKrullDim Y + n :=
  f.topologicalKrullDim_eq_add_of_fiber k n fun y ↦ by
    obtain ⟨x, rfl⟩ := f.surjective y
    have : Nonempty (f.fiber (f x)) := ⟨f.asFiber x⟩
    exact f.topologicalKrullDim_fiber_eq_of_smoothOfRelativeDimension (f x)

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

open Limits in
/-- Over a field `k`, the product `X ×_k Y` of a nonempty scheme `X` smooth of relative dimension
`n` and a scheme `Y` locally of finite type has dimension `dim Y + n`. -/
theorem topologicalKrullDim_pullback_of_smoothOfRelativeDimension {k : Type u} [Field k]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k)) (n : ℕ)
    [SmoothOfRelativeDimension n f] [Nonempty X] [LocallyOfFiniteType g] :
    topologicalKrullDim ↥(pullback f g) = topologicalKrullDim Y + n := by
  let : Y.Over (Spec (.of k)) := ⟨g⟩
  let : (pullback f g).Over (Spec (.of k)) := ⟨pullback.snd f g ≫ g⟩
  have : (pullback.snd f g).IsOver (Spec (.of k)) := ⟨rfl⟩
  have : LocallyOfFiniteType (Y ↘ Spec (.of k)) := ‹LocallyOfFiniteType g›
  have : SmoothOfRelativeDimension n (pullback.snd f g) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f g) inferInstance
  have : Smooth (pullback.snd f g) := SmoothOfRelativeDimension.smooth n _
  have : LocallyOfFiniteType (pullback f g ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd f g ≫ g))
  have : Surjective f := ⟨fun y ↦ ⟨Classical.arbitrary X, Subsingleton.elim _ y⟩⟩
  exact (pullback.snd f g).topologicalKrullDim_eq_add_of_smoothOfRelativeDimension k n

/-- **Dimension bound from a family of parametrizations.** Let `f i : X i ⟶ Y` be morphisms of
schemes locally of finite type over a field. If the generic point of each irreducible component of
`Y` has a fiber of dimension at least `d i` under some `f i`, and `X i` has dimension at most
`n + d i`, then `Y` has dimension at most `n`. The images of the `f i` need not be open or closed,
and no morphism needs to be flat. -/
theorem topologicalKrullDim_le_of_forall_exists_le_fiber (k : Type u) [Field k] {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))] {ι : Type v}
    {X : ι → Scheme.{u}} [∀ i, (X i).Over (Spec (.of k))]
    [∀ i, LocallyOfFiniteType (X i ↘ Spec (.of k))] (f : ∀ i, X i ⟶ Y)
    [∀ i, (f i).IsOver (Spec (.of k))] {n : WithBot ℕ∞} (d : ι → ℕ)
    (hf : ∀ y ∈ genericPoints Y, ∃ i, (d i : WithBot ℕ∞) ≤ topologicalKrullDim ((f i).fiber y))
    (hX : ∀ i, topologicalKrullDim (X i) ≤ n + d i) : topologicalKrullDim Y ≤ n := by
  rw [TauCeti.topologicalKrullDim_eq_iSup_height]
  refine iSup_le fun x ↦ ?_
  -- A generic point `y` that specializes to `x` has a closure of at least the same dimension.
  obtain ⟨y, -, hyx, hmax⟩ := isClosed_univ.exists_maximal_specializes (Set.mem_univ x)
  obtain ⟨i, hi⟩ := hf y (TauCeti.mem_genericPoints_iff.mpr fun z hz ↦ hmax z (Set.mem_univ z) hz)
  refine (WithBot.coe_le_coe.mpr (height_mono (Scheme.le_iff_specializes.mpr hyx))).trans ?_
  refine ENat.WithBot.add_le_add_natCast_right_iff.mp (le_trans ?_ (hX i))
  rw [(f i).topologicalKrullDim_eq_iSup_height_add_fiber k]
  exact (add_le_add_right hi _).trans
    (le_iSup (fun y : Y ↦ (height y : WithBot ℕ∞) + topologicalKrullDim ((f i).fiber y)) y)

end TauCeti.AlgebraicGeometry
