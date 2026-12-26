/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Transitive
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Open orbits on connected group schemes over an algebraically closed field

Let `K` be an algebraically closed field, `f₁ f₂ : G ⟶ H` two homomorphisms of group schemes over
`K` and `H` connected and locally of finite type. The group `G` acts on `H` by
`g • y = f₁ g * y * (f₂ g)⁻¹`, and the orbit of a `K`-point `a` of `H` is the image of
`x ↦ (f₁ x)⁻¹ * a * f₂ x`. If all these orbits are open, there is only one: `x ↦ (f₁ x)⁻¹ * f₂ x`
is surjective.

This is the case of the two-sided action on `H` of a general fact on actions of group schemes on
connected schemes (`TauCeti.SchemeAction.orbit_eq_univ_of_forall_isOpen`).

For `f₁ = 1` the orbits are the translates `a · U` of the image `U` of `f₂`. They are open as soon
as `U` is, so a homomorphism with open image onto `H` is surjective.

This is the topological half of Lang's theorem: for a group scheme locally of finite presentation
over a finite field, the orbit maps of the Lang map over an algebraic closure are étale, hence open,
so the Lang map is surjective when the group scheme is geometrically connected.

## Main results

* `TauCeti.GroupScheme.surjective_inv_mul_of_isOpen_range`: if the orbit maps
  `x ↦ (f₁ x)⁻¹ * a * f₂ x` of two homomorphisms have open images in a connected group scheme,
  then `x ↦ (f₁ x)⁻¹ * f₂ x` is surjective.
* `TauCeti.GroupScheme.surjective_of_isOpen_range`: a homomorphism with open image onto a
  connected group scheme locally of finite type over an algebraically closed field is surjective.

## References

* J. S. Milne, *Algebraic Groups*, Cambridge Stud. Adv. Math. 170 (2017), Proposition 1.34 (open
  subgroups of algebraic groups are closed) and Theorem 17.96 (Lang's theorem).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

/-- The image of `f` translated by a point `a` of `H`, the image of `x ↦ a * f x`, is open if the
image of `f` is. -/
private theorem isOpen_range_mul {S : Scheme.{u}} {G H : Over S} [GrpObj H] (f : G ⟶ H)
    (hf : IsOpen (Set.range f.left)) (a : 𝟙_ (Over S) ⟶ H) :
    IsOpen (Set.range ((toUnit G ≫ a) * f).left) := by
  have h : Set.range ((toUnit G ≫ a) * f).left =
      (leftTranslation a).hom.left '' Set.range f.left := by
    simp only [← comp_leftTranslation_hom, Over.comp_left, Scheme.Hom.comp_base,
      TopCat.hom_comp, ContinuousMap.coe_comp, Set.range_comp]
  rw [h]
  exact (leftTranslation a).hom.left.isOpenMap _ hf

/-- The image of `x ↦ (f₁ x)⁻¹ * a * f₂ x` is the orbit of `a` under the two-sided action
`g • y = f₁ g * y * (f₂ g)⁻¹`. -/
private theorem range_inv_mul_mul_eq_orbit {S : Scheme.{u}} {G H : Over S} [GrpObj G] [GrpObj H]
    (f₁ f₂ : G ⟶ H) [IsMonHom f₁] [IsMonHom f₂] (a : 𝟙_ (Over S) ⟶ H) :
    letI := ModObj.twoSided f₁ f₂
    Set.range (f₁⁻¹ * (toUnit G ≫ a) * f₂).left = SchemeAction.orbit G a := by
  let := ModObj.twoSided f₁ f₂
  have hι (f : G ⟶ H) [IsMonHom f] : ι[G] ≫ f = f⁻¹ := by
    rw [GrpObj.inv_eq_inv, GrpObj.inv_comp, Category.id_comp]
  have h : ι[G] ≫ orbitMap G a = f₁⁻¹ * (toUnit G ≫ a) * f₂ := by
    rw [comp_orbitMap, ModObj.smul_twoSided, hι, hι, inv_inv]
  have hsurj : Function.Surjective ι[G].left :=
    ((Over.forget S).mapIso (asIso ι[G])).hom.surjective
  simp only [← h, SchemeAction.orbit_def, Over.comp_left, Scheme.Hom.comp_base, TopCat.hom_comp,
    ContinuousMap.coe_comp, Set.range_comp, hsurj.range_eq, Set.image_univ]

variable {K : Type u} [Field K] [IsAlgClosed K] {G H : Over (Spec (CommRingCat.of K))} [GrpObj G]
  [GrpObj H] [LocallyOfFiniteType H.hom] [ConnectedSpace H.left]

/-- **Open orbits fill a connected group scheme.** Let `f₁ f₂ : G ⟶ H` be homomorphisms of group
schemes over an algebraically closed field `K`, with `H` connected and locally of finite type. If
for every `K`-point `a` of `H` the image of the orbit map `x ↦ (f₁ x)⁻¹ * a * f₂ x` is open, then
the map `x ↦ (f₁ x)⁻¹ * f₂ x` is surjective. -/
theorem surjective_inv_mul_of_isOpen_range (f₁ f₂ : G ⟶ H) [IsMonHom f₁] [IsMonHom f₂]
    (hf : ∀ a : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ H,
      IsOpen (Set.range (f₁⁻¹ * (toUnit G ≫ a) * f₂).left)) :
    Surjective (f₁⁻¹ * f₂).left := by
  let := ModObj.twoSided f₁ f₂
  have hT (a) := range_inv_mul_mul_eq_orbit f₁ f₂ a
  have h := SchemeAction.orbit_eq_univ_of_forall_isOpen G (fun a ↦ hT a ▸ hf a) 1
  rw [← hT, MonObj.comp_one, _root_.mul_one] at h
  exact ⟨Set.range_eq_univ.1 h⟩

/-- **A homomorphism with open image onto a connected group scheme is surjective.** Let
`f : G ⟶ H` be a homomorphism of group schemes over an algebraically closed field `K`, with `H`
connected and locally of finite type. If the image of `f` is open, for instance if `f` is flat and
locally of finite presentation, then `f` is surjective. -/
theorem surjective_of_isOpen_range (f : G ⟶ H) [IsMonHom f] (hf : IsOpen (Set.range f.left)) :
    Surjective f.left := by
  have h := surjective_inv_mul_of_isOpen_range (1 : G ⟶ H) f fun a ↦ by
    rw [inv_one, _root_.one_mul]
    exact isOpen_range_mul f hf a
  rwa [inv_one, _root_.one_mul] at h

end TauCeti.GroupScheme
