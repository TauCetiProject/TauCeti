/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic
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

This is the topological half of Lang's theorem: for a group scheme locally of finite presentation
over a finite field, the orbit maps of the Lang map over an algebraic closure are étale, hence open,
so the Lang map is surjective when the group scheme is geometrically connected.

## Main results

* `TauCeti.GroupScheme.surjective_inv_mul_of_isOpen_range`: if the orbit maps
  `x ↦ (f₁ x)⁻¹ * a * f₂ x` of two homomorphisms have open images in a connected group scheme,
  then `x ↦ (f₁ x)⁻¹ * f₂ x` is surjective.

## References

* J. S. Milne, *Algebraic Groups*, Cambridge Stud. Adv. Math. 170 (2017), Theorem 17.96
  (Lang's theorem).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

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
  have h := SchemeAction.orbit_eq_univ_of_forall_isOpen G
    (fun a ↦ SchemeAction.orbit_twoSided f₁ f₂ a ▸ hf a) 1
  rw [SchemeAction.orbit_twoSided, MonObj.comp_one, _root_.mul_one] at h
  exact ⟨Set.range_eq_univ.1 h⟩

end TauCeti.GroupScheme
