/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.AlgebraicGeometry.Descent.Contraction.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf

/-!
# Descent along a structure map with a section

Let `π : X ⟶ S` have a section `x₀` and satisfy `𝒪_S ≅ π_*𝒪_X`. The section makes `π` a
topological quotient map, so `π` is a contraction in the sense of
`TauCeti.AlgebraicGeometry.Descent.Contraction.Basic`. Hence a morphism over `S` out of `X` whose
map of points is constant on the fibres of `π` is pulled back from its value at `x₀`
(`AlgebraicGeometry.Scheme.Hom.eq_toUnit_comp_of_factorsThrough`).
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Topology

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {S : Scheme.{u}} {X Y : Over S}

/-- A morphism over `S` out of `X` whose map of points is constant on the fibres of `X ⟶ S` is
pulled back from its value at any section `x₀` of `X`, provided the structure map induces an
isomorphism on the sections of the structure sheaves over affine opens. -/
theorem eq_toUnit_comp_of_factorsThrough
    (hX : ∀ V : S.affineOpens, IsIso (X.hom.app V))
    (x₀ : 𝟙_ (Over S) ⟶ X) (φ : X ⟶ Y) (hφ : Function.FactorsThrough φ.left X.hom) :
    φ = toUnit X ≫ x₀ ≫ φ := by
  have hx₀ : x₀.left ≫ X.hom = 𝟙 S := by
    simpa only [Over.tensorUnit_hom] using x₀.w
  have hq : IsQuotientMap X.hom := by
    apply IsQuotientMap.of_inverse x₀.left.continuous X.hom.continuous
    intro s
    rw [← Scheme.Hom.comp_apply, hx₀]
    rfl
  have hBasis : TopologicalSpace.Opens.IsBasis (Set.range ((↑) : S.affineOpens → S.Opens)) := by
    rw [Subtype.range_coe_subtype]
    exact S.isBasis_affineOpens
  obtain ⟨k, hk, -⟩ := X.hom.existsUnique_comp_eq_of_isQuotientMap hq
    (X.hom.isIso_app_of_isBasis hBasis hX) φ.left hφ
  have hk₀ : x₀.left ≫ φ.left = k := by
    rw [← hk, ← Category.assoc, hx₀]
    exact Category.id_comp k
  apply Over.OverMorphism.ext
  simpa only [Over.comp_left, Over.toUnit_left, hk₀] using hk.symm

end AlgebraicGeometry.Scheme.Hom
