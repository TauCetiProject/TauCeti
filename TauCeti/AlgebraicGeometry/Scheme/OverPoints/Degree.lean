/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import TauCeti.AlgebraicGeometry.Scheme.OverPoints

/-!
# Points of bounded degree

Let `X` be a scheme over a field `K` and `Ω` a field extension of `K`. A point of `X` with values
in `Ω` has *degree at most `D`* over `K` when it is defined over an intermediate field `F` of
`Ω / K` of degree at most `D` over `K`, that is, it factors through `Spec Ω ⟶ Spec F`
(`TauCeti.SchemePointTopology.Points.degreeLE`). These are the points that Northcott-type
finiteness statements for heights count.

## Main definitions

* `TauCeti.SchemePointTopology.Points.degreeLE`: the points with values in `Ω` of degree at most
  `D` over `K`.

## Main results

* `TauCeti.SchemePointTopology.Points.degreeLE_mono`: the set grows with `D`.
* `TauCeti.SchemePointTopology.Points.mapsTo_map_degreeLE`: morphisms over `K` preserve the bound
  on the degree.
* `TauCeti.SchemePointTopology.Points.mem_degreeLE_finrank`: when `Ω` is finite over `K`, every
  point has degree at most `[Ω : K]`.
-/

public section

open CategoryTheory AlgebraicGeometry Module

universe u

namespace TauCeti.SchemePointTopology.Points

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of K))

/-- The points of `X` with values in `Ω` of degree at most `D` over `K`: those defined over an
intermediate field `F` of `Ω / K` that is finite over `K` of degree at most `D`. The finiteness
is needed, since `finrank K F` is `0` when `F` is infinite-dimensional over `K`. -/
def degreeLE (D : ℕ) : Set (Points (R := Ω) f) :=
  {x | ∃ F : IntermediateField K Ω, FiniteDimensional K F ∧ finrank K F ≤ D ∧
    ∃ y : Spec (.of F) ⟶ X, Spec.map (CommRingCat.ofHom (algebraMap F Ω)) ≫ y = x.val}

variable {f}

/-- A point has degree at most `D` when it is defined over an intermediate field that is finite of
degree at most `D` over `K`. -/
theorem mem_degreeLE {D : ℕ} {x : Points (R := Ω) f} :
    x ∈ degreeLE f D ↔ ∃ F : IntermediateField K Ω, FiniteDimensional K F ∧ finrank K F ≤ D ∧
      ∃ y : Spec (.of F) ⟶ X, Spec.map (CommRingCat.ofHom (algebraMap F Ω)) ≫ y = x.val :=
  Iff.rfl

variable (Ω f) in
/-- A point of degree at most `D` has degree at most every `D' ≥ D`. -/
theorem degreeLE_mono : Monotone (degreeLE (Ω := Ω) f) :=
  fun _ _ hD _ ⟨F, hF, hFD, y, hy⟩ ↦ ⟨F, hF, hFD.trans hD, y, hy⟩

/-- A morphism over `K` sends points of degree at most `D` to points of degree at most `D`: the
image of a point defined over `F` is defined over `F`. -/
theorem mapsTo_map_degreeLE {Y : Scheme.{u}} {fY : Y ⟶ Spec (.of K)} (g : X ⟶ Y)
    (hg : g ≫ fY = f) (D : ℕ) :
    Set.MapsTo (map g hg) (degreeLE (Ω := Ω) f D) (degreeLE fY D) :=
  fun _ ⟨F, hF, hFD, y, hy⟩ ↦ ⟨F, hF, hFD, y ≫ g, by rw [map_val, ← hy, Category.assoc]⟩

/-- When `Ω` is finite over `K`, every point with values in `Ω` has degree at most `[Ω : K]`:
it is defined over the top intermediate field. -/
theorem mem_degreeLE_finrank [FiniteDimensional K Ω] (x : Points (R := Ω) f) :
    x ∈ degreeLE f (finrank K Ω) := by
  refine ⟨⊤, inferInstance, (IntermediateField.finrank_top' (F := K) (E := Ω)).le,
    Spec.map (CommRingCat.ofHom (IntermediateField.topEquiv (F := K) (E := Ω)).symm.toRingHom) ≫
      x.val, ?_⟩
  -- `Ω → ⊤ → Ω` is the identity.
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    show (algebraMap (⊤ : IntermediateField K Ω) Ω).comp _ = RingHom.id Ω from rfl,
    CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

end TauCeti.SchemePointTopology.Points
