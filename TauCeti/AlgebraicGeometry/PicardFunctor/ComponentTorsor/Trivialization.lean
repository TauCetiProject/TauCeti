/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Period
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action

/-!
# Trivialising the components of the Picard scheme

Let `f : X ⟶ S` be a smooth proper geometrically connected family of curves, for instance a smooth
projective geometrically connected curve over a field `k` with `S = Spec k`, possibly without a
rational point, and suppose that the degree-`d` component `Picᵈ_{X/S}` and the degree-zero component
`Pic⁰_{X/S}` of its relative Picard fppf sheaf are representable. Then `Picᵈ_{X/S}` is a
`Pic⁰_{X/S}`-torsor (`isTorsor_picardComponent`). This file makes two consequences explicit.

* **A section trivialises `Picᵈ_{X/S}`.** A section `x` of `Picᵈ_{X/S}` over `S`, an `S`-rational
  divisor class of degree `d`, gives the isomorphism `a ↦ a + x` from `Pic⁰_{X/S}` onto
  `Picᵈ_{X/S}` (`picardComponentTrivialization`), equivariant for the action of `Pic⁰_{X/S}`.
  Conversely an equivariant isomorphism `Pic⁰_{X/S} ≅ Picᵈ_{X/S}` sends the unit section to a
  section. So `Picᵈ_{X/S}` is the trivial torsor exactly when it has a section, that is, exactly
  when the period of `f` divides `d` (`exists_isModHom_iso_picardComponent_iff`); this is the
  geometric counterpart of the vanishing of its class in `Sheaf.NonabelianH1`
  (`mk_toTorsor_picardComponent_eq_one_iff`).
* **`Picᵈ_{X/S}` looks like `Pic⁰_{X/S}` fppf-locally on `S`.** Over an fppf covering of `S` on
  which `Picᵈ_{X/S}` has a section, it is isomorphic to `Pic⁰_{X/S}`, so every property of
  morphisms that is stable under base change and descends along fppf coverings passes from the
  structure morphism of `Pic⁰_{X/S}` to that of `Picᵈ_{X/S}` (`MorphismProperty.of_isTorsor`).
  In particular `Picᵈ_{X/S}` is proper over `S` when `Pic⁰_{X/S}` is
  (`isProper_picardComponent`), and smooth over `S` when `Pic⁰_{X/S}` is
  (`smooth_picardComponent`), with no section of `f` and no section of `Picᵈ_{X/S}`.

## Main declarations

* `TauCeti.AlgebraicGeometry.picardComponentTrivialization`: the isomorphism
  `Pic⁰_{X/S} ≅ Picᵈ_{X/S}`, `a ↦ a + x`, of a section `x` of `Picᵈ_{X/S}`;
* `TauCeti.AlgebraicGeometry.exists_isModHom_iso_picardComponent_iff`: `Picᵈ_{X/S}` is
  isomorphic to `Pic⁰_{X/S}` as a `Pic⁰_{X/S}`-torsor exactly when the period divides `d`;
* `TauCeti.AlgebraicGeometry.isProper_picardComponent`,
  `TauCeti.AlgebraicGeometry.smooth_picardComponent`: `Picᵈ_{X/S}` is proper, respectively smooth,
  over `S` when `Pic⁰_{X/S}` is.

## References

* B. Poonen, M. Stoll, *The Cassels–Tate pairing on polarized abelian varieties*, Ann. of Math.
  150 (1999), Section 2, for the torsors `Picᵈ_{X/k}` and their trivialisation by a point.
* J. S. Milne, *Abelian varieties*, Part III, Remark 1.11.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f] [HasPicardComponent f 0] (d : ℤ) [HasPicardComponent f d]

/-! ### Trivialisation by a section -/

section Trivialization

variable {f d} (x : 𝟙_ (Over S) ⟶ picardComponent f d)

/-- The **trivialisation of `Picᵈ_{X/S}` by a section** `x` over `S`: the isomorphism
`a ↦ a + x` from `Pic⁰_{X/S}` onto `Picᵈ_{X/S}`, the orbit morphism of `x` for the action of
`Pic⁰_{X/S}` by tensor product of line-bundle classes. -/
def picardComponentTrivialization : picardComponent f 0 ≅ picardComponent f d :=
  asIso (orbitMap (picardComponent f 0) x)

theorem picardComponentTrivialization_hom :
    (picardComponentTrivialization x).hom = orbitMap (picardComponent f 0) x := by
  rw [picardComponentTrivialization, asIso_hom]

/-- The trivialisation of `Picᵈ_{X/S}` by a section `x` is equivariant for the action of
`Pic⁰_{X/S}`. -/
instance isModHom_picardComponentTrivialization_hom :
    IsModHom (picardComponent f 0) (picardComponentTrivialization x).hom :=
  isModHom_orbitMap _ (picardComponentSMul_zero f) x

-- Not `@[simp]`, like the other `(picardComponentRepresentableBy f d).homEquiv` lemmas in
-- `ComponentTorsor/Basic.lean`: `simp` rewrites the type of the sections of `Picᵈ_{X/S}` by
-- `Subfunctor.toFunctor_obj` and `Functor.comp_obj`, after which the left-hand side no longer
-- matches.
/-- The trivialisation of `Picᵈ_{X/S}` by a section `x` sends the class `a` of degree zero to
the class `a + x` of degree `d`. -/
theorem picardComponentRepresentableBy_homEquiv_comp_picardComponentTrivialization_hom_val
    {T : Over S} (a : T ⟶ picardComponent f 0) :
    ((picardComponentRepresentableBy f d).homEquiv
        (a ≫ (picardComponentTrivialization x).hom)).val =
      ((picardComponentRepresentableBy f 0).homEquiv a).val +
        ((picardComponentRepresentableBy f d).homEquiv (toUnit T ≫ x)).val := by
  rw [picardComponentTrivialization_hom, comp_orbitMap,
    picardComponentRepresentableBy_homEquiv_smul_val]

/-- The trivialisation of `Picᵈ_{X/S}` by a section `x` sends the unit section of `Pic⁰_{X/S}`
to `x`. Not `@[simp]`: `simp` unfolds the unit section `η` of `Pic⁰_{X/S}` through its
representation, after which the left-hand side no longer matches. -/
theorem one_comp_picardComponentTrivialization_hom :
    η[picardComponent f 0] ≫ (picardComponentTrivialization x).hom = x := by
  rw [picardComponentTrivialization_hom, comp_orbitMap, toUnit_unique (toUnit _) (𝟙 _),
    Category.id_comp, ← Category.id_comp η[picardComponent f 0],
    ← toUnit_unique (toUnit _) (𝟙 _), ← Hom.one_def, one_smul]

end Trivialization

/-- **`Picᵈ_{X/S}` is the trivial `Pic⁰_{X/S}`-torsor exactly when the period divides `d`**
(Poonen–Stoll, Section 2): there is an isomorphism `Pic⁰_{X/S} ≅ Picᵈ_{X/S}` equivariant for the
action of `Pic⁰_{X/S}` if and only if the period of `f` divides `d`. A section `x` gives the
isomorphism `a ↦ a + x` (`picardComponentTrivialization`), and an equivariant isomorphism sends the
unit section to a section. -/
theorem exists_isModHom_iso_picardComponent_iff :
    (∃ e : picardComponent f 0 ≅ picardComponent f d, IsModHom (picardComponent f 0) e.hom) ↔
      (curvePeriod f : ℤ) ∣ d := by
  rw [← exists_section_picardComponent_iff]
  constructor
  · rintro ⟨e, -⟩
    exact ⟨(η[picardComponent f 0] ≫ e.hom).left, Over.w (η[picardComponent f 0] ≫ e.hom)⟩
  · rintro ⟨s, hs⟩
    let x : 𝟙_ (Over S) ⟶ picardComponent f d := Over.homMk s hs
    exact ⟨picardComponentTrivialization x, inferInstance⟩

/-! ### Properties inherited from `Pic⁰` -/

/-- **`Picᵈ_{X/S}` is proper when `Pic⁰_{X/S}` is**, as every torsor under a proper group scheme
is. No section of `f` and no section of `Picᵈ_{X/S}` is needed. -/
theorem isProper_picardComponent [IsProper (picardComponent f 0).hom] :
    IsProper (picardComponent f d).hom :=
  GroupScheme.isProper_of_isTorsor (isTorsor_picardComponent f d)

/-- **`Picᵈ_{X/S}` is smooth when `Pic⁰_{X/S}` is**, as every torsor under a smooth group scheme
is. No section of `f` and no section of `Picᵈ_{X/S}` is needed. -/
theorem smooth_picardComponent [Smooth (picardComponent f 0).hom] :
    Smooth (picardComponent f d).hom :=
  GroupScheme.smooth_of_isTorsor (isTorsor_picardComponent f d)

end

end TauCeti.AlgebraicGeometry
