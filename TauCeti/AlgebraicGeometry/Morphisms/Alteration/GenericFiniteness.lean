/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Finiteness
public import TauCeti.AlgebraicGeometry.Morphisms.Alteration
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-!
# Generic finiteness of proper morphisms

Let `f : X ⟶ Y` be a dominant morphism of integral schemes whose pullback of rational functions
`f^* : K(Y) → K(X)` is integral, for instance finite. Then the generic point of `X` is the only
point of `X` over the generic point of `Y`: at a point `x` with `f x = η_Y`, the stalk `𝒪_{X,x}`
is a domain between the field `K(Y)` and the integral extension `K(X)`, hence a field, and a point
whose stalk is a field has no proper generization
(`AlgebraicGeometry.Scheme.eq_genericPoint_of_isField_stalk`). If `f` is moreover proper, it is
finite over an open neighbourhood of `η_Y` (Mathlib's
`AlgebraicGeometry.exists_isFinite_morphismRestrict_of_finite_preimage_singleton`, from Zariski's
main theorem), so `f` is an alteration. This applies when `f` has nonzero topological degree, as
`f^*` is then finite.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isField_stalk_of_apply_eq_genericPoint`: for `f^*` integral, the
  stalk at a point over `η_Y` is a field.
* `AlgebraicGeometry.Scheme.Hom.eq_genericPoint_of_apply_eq_genericPoint`: for `f^*` integral, a
  point over `η_Y` is `η_X`; `AlgebraicGeometry.Scheme.Hom.preimage_genericPoint` is the fibre
  form `f⁻¹{η_Y} = {η_X}`.
* `AlgebraicGeometry.Scheme.Hom.isAlteration_of_isIntegral_functionFieldMap`: **generic
  finiteness**, a proper dominant morphism of integral schemes with `f^*` integral is an
  alteration.
* `AlgebraicGeometry.Scheme.Hom.isAlteration_of_topologicalDegree_ne_zero`: a proper dominant
  morphism of integral schemes of nonzero topological degree is an alteration.

-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

namespace Scheme.Hom

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

/-- **A point over the generic point has a field as stalk** when `f^*` is integral. Let
`f : X ⟶ Y` be a dominant morphism of integral schemes with `f^* : K(Y) → K(X)` integral, and
`x` a point with `f x = η_Y`. Then `𝒪_{X,x}` is a field. -/
theorem isField_stalk_of_apply_eq_genericPoint (f : X ⟶ Y) [IsDominant f]
    (hf : f.functionFieldMap.hom.IsIntegral) {x : X} (hx : f x = genericPoint Y) :
    IsField (X.presheaf.stalk x) := by
  -- `𝒪_{X,x}` is a domain receiving `K(Y)` through the map of stalks, compatibly with `f^*` and
  -- the inclusion `𝒪_{X,x} ⊆ K(X)`, so it is integral over the field `K(Y)`.
  -- `ψ : K(Y) → 𝒪_{X,x}` is the map of stalks at `x`, read from the generic stalk of `Y`.
  let ψ : Y.functionField ⟶ X.presheaf.stalk x :=
    Y.presheaf.stalkSpecializes (specializes_of_eq hx) ≫ f.stalkMap x
  let ι := algebraMap (X.presheaf.stalk x) X.functionField
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  -- `ι ∘ ψ = f^*`.
  have hcomp (a : Y.functionField) : ι (ψ.hom a) = f.functionFieldMap.hom a := by
    have h := f.functionFieldMap_algebraMap_stalk x
      (Y.presheaf.stalkSpecializes (specializes_of_eq hx) a)
    have hid : algebraMap (Y.presheaf.stalk (f x)) Y.functionField
        (Y.presheaf.stalkSpecializes (specializes_of_eq hx) a) = a := by
      simp [RingHom.algebraMap_toAlgebra]
    rw [hid] at h
    exact h.symm
  let := ψ.hom.toAlgebra
  have : Algebra.IsIntegral Y.functionField (X.presheaf.stalk x) := by
    refine ⟨fun r => ?_⟩
    obtain ⟨p, hp, hpr⟩ := hf (ι r)
    refine ⟨p, hp, hι ?_⟩
    rw [map_zero, Polynomial.hom_eval₂, ← hpr]
    congr 1
    ext a
    exact hcomp a
  exact isField_of_isIntegral_of_isField' (Field.toIsField Y.functionField)

/-- **The generic point is the only point over the generic point** when `f^*` is integral: for a
dominant morphism `f : X ⟶ Y` of integral schemes with `f^* : K(Y) → K(X)` integral (for
instance finite), a point `x` with `f x = η_Y` is `η_X`. -/
theorem eq_genericPoint_of_apply_eq_genericPoint (f : X ⟶ Y) [IsDominant f]
    (hf : f.functionFieldMap.hom.IsIntegral) {x : X} (hx : f x = genericPoint Y) :
    x = genericPoint X :=
  Scheme.eq_genericPoint_of_isField_stalk (f.isField_stalk_of_apply_eq_genericPoint hf hx)

/-- **The generic fibre is a point**: for a dominant morphism `f : X ⟶ Y` of integral schemes
with `f^* : K(Y) → K(X)` integral, `f⁻¹{η_Y} = {η_X}`. -/
theorem preimage_genericPoint (f : X ⟶ Y) [IsDominant f]
    (hf : f.functionFieldMap.hom.IsIntegral) :
    f ⁻¹' {genericPoint Y} = {genericPoint X} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨f.eq_genericPoint_of_apply_eq_genericPoint hf,
    fun h => h ▸ f.genericPoint_eq_of_isDominant⟩

/-- **Generic finiteness.** A proper dominant morphism `f : X ⟶ Y` of integral schemes whose
pullback of rational functions `f^* : K(Y) → K(X)` is integral (for instance finite) is finite
over an open neighbourhood of the generic point of `Y`. -/
theorem exists_isFinite_morphismRestrict_of_isIntegral_functionFieldMap (f : X ⟶ Y) [IsProper f]
    [IsDominant f] (hf : f.functionFieldMap.hom.IsIntegral) :
    ∃ V : Y.Opens, genericPoint Y ∈ V ∧ IsFinite (f ∣_ V) :=
  exists_isFinite_morphismRestrict_of_finite_preimage_singleton f _
    (by rw [f.preimage_genericPoint hf]; exact Set.finite_singleton _)

/-- **Generic finiteness: proper generically finite morphisms are alterations.** A proper dominant
morphism `f : X ⟶ Y` of integral schemes whose pullback of rational functions
`f^* : K(Y) → K(X)` is integral (for instance finite) is an alteration. -/
theorem isAlteration_of_isIntegral_functionFieldMap (f : X ⟶ Y) [IsProper f] [IsDominant f]
    (hf : f.functionFieldMap.hom.IsIntegral) : IsAlteration f := by
  obtain ⟨V, hV, _⟩ := f.exists_isFinite_morphismRestrict_of_isIntegral_functionFieldMap hf
  exact (isAlteration_iff f).2 ⟨inferInstance, inferInstance, V, ⟨_, hV⟩, inferInstance⟩

/-- **Proper morphisms of nonzero topological degree are alterations.** A proper dominant morphism
`g : X ⟶ Y` of integral schemes with `e(g) ≠ 0` is finite over a nonempty open of `Y`. -/
theorem isAlteration_of_topologicalDegree_ne_zero (g : X ⟶ Y) [IsProper g] [IsDominant g]
    (h : g.toRationalMap.topologicalDegree ≠ 0) : IsAlteration g :=
  g.isAlteration_of_isIntegral_functionFieldMap
    (.of_finite (g.finite_functionFieldMap_of_topologicalDegree_ne_zero h))

end Scheme.Hom

end AlgebraicGeometry
