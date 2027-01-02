/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Basic

/-!
# Points of bounded degree

Let `X` be a scheme over a field `K` and `Ω` a field extension of `K`. A point of `X` with values
in `Ω` has *degree at most `D`* over `K` when it is defined over an intermediate field `F` of
`Ω / K` of degree at most `D` over `K`, that is, it is the image of a point with values in `F`
under the change of coefficients `TauCeti.SchemePointTopology.mapAlgHom` along `F → Ω`
(`TauCeti.SchemePointTopology.Points.degreeLE`). These are the points that Northcott-type
finiteness statements for heights count.

## Main definitions

* `TauCeti.SchemePointTopology.Points.degreeLE`: the points with values in `Ω` of degree at most
  `D` over `K`.

## Main results

* `TauCeti.SchemePointTopology.Points.degreeLE_mono`: the set grows with `D`.
* `TauCeti.SchemePointTopology.Points.mapsTo_map_degreeLE`: morphisms over `K` preserve the bound
  on the degree.
* `TauCeti.SchemePointTopology.Points.mapsTo_mapAlgHom_degreeLE`: homomorphisms of coefficient
  fields over `K` preserve the bound on the degree.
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
    ∃ y : Points (R := F) f, mapAlgHom F.val y = x}

variable {f}

/-- A point has degree at most `D` when it is defined over an intermediate field that is finite of
degree at most `D` over `K`. -/
theorem mem_degreeLE {D : ℕ} {x : Points (R := Ω) f} :
    x ∈ degreeLE f D ↔ ∃ F : IntermediateField K Ω, FiniteDimensional K F ∧ finrank K F ≤ D ∧
      ∃ y : Points (R := F) f, mapAlgHom F.val y = x :=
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
  fun _ ⟨F, hF, hFD, y, hy⟩ ↦ ⟨F, hF, hFD, map g hg y, by rw [← map_mapAlgHom, hy]⟩

/-- A homomorphism `ψ : Ω →ₐ[K] Ω'` of coefficient fields sends points of degree at most `D` to
points of degree at most `D`: the image of a point defined over `F` is defined over the image
`F.map ψ`, which is isomorphic to `F`. -/
theorem mapsTo_mapAlgHom_degreeLE {Ω' : Type u} [Field Ω'] [Algebra K Ω'] (ψ : Ω →ₐ[K] Ω')
    (D : ℕ) : Set.MapsTo (mapAlgHom ψ) (degreeLE f D) (degreeLE f D) := by
  rintro _ ⟨F, hF, hFD, y, rfl⟩
  let e := IntermediateField.equivMap F ψ
  have h : (F.map ψ).val.comp e.toAlgHom = ψ.comp F.val := by
    ext z
    simp [e]
  refine ⟨F.map ψ, e.toLinearEquiv.finiteDimensional, e.toLinearEquiv.finrank_eq ▸ hFD,
    mapAlgHom e.toAlgHom y, ?_⟩
  rw [mapAlgHom_mapAlgHom, mapAlgHom_mapAlgHom, h]

/-- When `Ω` is finite over `K`, every point with values in `Ω` has degree at most `[Ω : K]`:
it is defined over the top intermediate field. -/
@[simp]
theorem mem_degreeLE_finrank [FiniteDimensional K Ω] (x : Points (R := Ω) f) :
    x ∈ degreeLE f (finrank K Ω) := by
  refine ⟨⊤, inferInstance, IntermediateField.finrank_top'.le,
    mapAlgHom IntermediateField.topEquiv.symm.toAlgHom x, ?_⟩
  -- `Ω → ⊤ → Ω` is the identity.
  have h : (IntermediateField.val ⊤).comp IntermediateField.topEquiv.symm.toAlgHom =
      AlgHom.id K Ω := by
    ext z
    simp
  rw [mapAlgHom_mapAlgHom, h, mapAlgHom_id]

end TauCeti.SchemePointTopology.Points
