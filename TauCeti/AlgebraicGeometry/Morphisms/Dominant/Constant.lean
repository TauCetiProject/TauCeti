/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# Constant morphisms are not dominant

A morphism `f : X ⟶ Y` whose image is contained in a single closed point of a scheme `Y` with more
than one point is not dominant (`AlgebraicGeometry.Scheme.Hom.not_isDominant_of_forall_apply_eq`),
since its image is not dense. This applies to a morphism `X ⟶ Spec K ⟶ Y` factoring through a
`K`-rational point of a `K`-scheme `Y`, whose image is contained in the closed point given by the
rational point (`AlgebraicGeometry.Scheme.Hom.not_isDominant_comp_of_section`). When `X` and `Y`
are irreducible, such a morphism therefore induces no homomorphism of generic stalks compatible
with the pullback of sections, by the criterion
`AlgebraicGeometry.Scheme.Hom.isDominant_iff_exists_germToFunctionField_comp_eq`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.not_isDominant_of_forall_apply_eq`: a morphism with image in a
  single closed point of a scheme with more than one point is not dominant.
* `AlgebraicGeometry.Scheme.Hom.not_isDominant_comp_of_section`: a morphism factoring through a
  rational point of a scheme with more than one point is not dominant, and
  `AlgebraicGeometry.Scheme.Hom.not_exists_germToFunctionField_comp_eq_of_section`: between
  irreducible schemes, it induces no homomorphism of generic stalks compatible with the pullback
  of sections.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section I.6.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

/-- **A constant morphism with closed value is not dominant**: a morphism `f : X ⟶ Y` sending every
point to the same closed point `y` of a scheme `Y` with more than one point is not dominant, since
its image, contained in `{y}`, is not dense. -/
theorem not_isDominant_of_forall_apply_eq [Nontrivial Y] (f : X ⟶ Y) {y : Y} (hy : IsClosed {y})
    (h : ∀ x, f x = y) : ¬ IsDominant f := fun _ ↦
  Set.singleton_ne_univ y (hy.dense_iff.mp (f.denseRange.mono (Set.range_subset_iff.mpr h)))

variable {K : Type u} [Field K] {π : Y ⟶ Spec (.of K)} {p : Spec (.of K) ⟶ Y}

/-- **A morphism through a rational point is not dominant**: if `p` is a `K`-rational point of a
scheme `Y` over `Spec K` with more than one point, every morphism `X ⟶ Spec K ⟶ Y` factoring
through `p` is not dominant. Its image is contained in the closed point given by `p`. -/
theorem not_isDominant_comp_of_section [Nontrivial Y] (hp : p ≫ π = 𝟙 (Spec (.of K)))
    (g : X ⟶ Spec (.of K)) : ¬ IsDominant (g ≫ p) :=
  not_isDominant_of_forall_apply_eq _ (TauCeti.AlgebraicGeometry.isClosed_singleton_of_section hp)
    fun x ↦ by rw [Scheme.Hom.comp_apply, Subsingleton.elim (g x) (IsLocalRing.closedPoint K)]

/-- **A morphism through a rational point induces no homomorphism of generic stalks**: if `p` is a
`K`-rational point of an irreducible scheme `Y` over `Spec K` with more than one point, and `X` is
irreducible, no homomorphism `K(Y) ⟶ K(X)` of generic stalks (function fields when `X` and `Y`
are integral) sends the germ of every section to the germ of its pullback along a morphism
`X ⟶ Spec K ⟶ Y` factoring through `p`. -/
theorem not_exists_germToFunctionField_comp_eq_of_section [IrreducibleSpace X] [IrreducibleSpace Y]
    [Nontrivial Y] (hp : p ≫ π = 𝟙 (Spec (.of K))) (g : X ⟶ Spec (.of K)) :
    ¬ ∃ φ : Y.functionField ⟶ X.functionField,
      ∀ (U : Y.Opens) [Nonempty U] [Nonempty ((g ≫ p) ⁻¹ᵁ U)],
        Y.germToFunctionField U ≫ φ = (g ≫ p).app U ≫ X.germToFunctionField ((g ≫ p) ⁻¹ᵁ U) :=
  (isDominant_iff_exists_germToFunctionField_comp_eq (g ≫ p)).not.mp
    (not_isDominant_comp_of_section hp g)

end AlgebraicGeometry.Scheme.Hom
