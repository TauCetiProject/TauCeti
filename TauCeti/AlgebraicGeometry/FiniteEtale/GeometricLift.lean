/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Fiber
import TauCeti.AlgebraicGeometry.Morphisms.Epi

/-!
# Lifts of geometric points to finite étale schemes

Let `X` be a finite étale scheme over `S` and `x : Spec Ω ⟶ S` a geometric point, with `Ω` a
separably closed field. The lifts of `x` to `X`, that is the morphisms `Over.mk x ⟶ X` over `S`,
are as many as the rank of `X` at the image of `x`
(`TauCeti.FiniteEtaleScheme.natCard_hom_eq_finrank`).

Consequently these lifts do not change under extension of the separably closed field: for a
second separably closed field `Ω'` and any morphism `h : Spec Ω' ⟶ Spec Ω`, precomposition with
`h` is a bijection from the lifts of `x` to the lifts of the geometric point `h ≫ x`
(`TauCeti.FiniteEtaleScheme.bijective_homMk_comp`). It is injective because `h` is an
epimorphism of schemes, and both sets have as many elements as the rank of `X` at the common
image point.

For `S = Spec K`, this says that a finite étale `K`-scheme has the same points with values in a
separable closure of `K` as with values in any separably closed extension of it. It is the input
that makes the torsion points of an abelian variety, for orders invertible in the base field,
independent of the separably closed field in which they are taken.

## References

* The Stacks Project, Tag 03QR (schemes étale over a point).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

variable {S : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']

/-- **Lifts of a geometric point to a finite étale scheme are counted by the rank.** For a
geometric point `x : Spec Ω ⟶ S`, with `Ω` separably closed, the number of morphisms
`Over.mk x ⟶ X` over `S` is the rank of `X` at the image of `x`. -/
theorem natCard_hom_eq_finrank (x : Spec (.of Ω) ⟶ S) (X : FiniteEtaleScheme S) :
    Nat.card (Over.mk x ⟶ X.obj) = X.obj.hom.finrank (x default) :=
  (Nat.card_congr ((fiberCompInclIso x).app X).toEquiv).symm.trans (natCard_fiber_obj X x)

/-- A geometric point has finitely many lifts to a finite étale scheme. -/
instance finite_hom (x : Spec (.of Ω) ⟶ S) (X : FiniteEtaleScheme S) :
    Finite (Over.mk x ⟶ X.obj) :=
  have : Finite ((fiber x).obj X) := inferInstance
  Finite.of_equiv ((fiber x).obj X) ((fiberCompInclIso x).app X).toEquiv

/-- **Lifts of geometric points are unchanged by extension of the separably closed field.** Let
`x : Spec Ω ⟶ S` and `y : Spec Ω' ⟶ S` be geometric points and `h : Spec Ω' ⟶ Spec Ω` a morphism
with `h ≫ x = y`. Then precomposition with `h` is a bijection from the lifts of `x` to a finite
étale `S`-scheme `X` to the lifts of `y`. -/
theorem bijective_homMk_comp (x : Spec (.of Ω) ⟶ S) {y : Spec (.of Ω') ⟶ S}
    (h : Spec (.of Ω') ⟶ Spec (.of Ω)) (w : h ≫ x = y) (X : FiniteEtaleScheme S) :
    Function.Bijective fun g : Over.mk x ⟶ X.obj ↦
      Over.homMk (U := Over.mk y) (V := Over.mk x) h w ≫ g := by
  refine Function.Injective.bijective_of_nat_card_le (fun g g' hg ↦ ?_) ?_
  · -- `h` is an epimorphism of schemes, so precomposition with it is injective.
    have hleft := congrArg CommaMorphism.left hg
    simp only [Over.comp_left, Over.homMk_left, cancel_epi] at hleft
    exact Over.OverMorphism.ext hleft
  · -- Both sets are counted by the rank of `X` at the single image point of `Spec Ω`.
    subst w
    rw [natCard_hom_eq_finrank, natCard_hom_eq_finrank, Scheme.Hom.comp_apply,
      Subsingleton.elim (h default) default]

/-- The bijection `bijective_homMk_comp` between the lifts of a geometric point `x` to a finite
étale scheme and the lifts of a geometric point `y` factoring as `h ≫ x`, for a morphism `h` of
spectra of separably closed fields. -/
noncomputable def homMkCompEquiv (x : Spec (.of Ω) ⟶ S) {y : Spec (.of Ω') ⟶ S}
    (h : Spec (.of Ω') ⟶ Spec (.of Ω)) (w : h ≫ x = y) (X : FiniteEtaleScheme S) :
    (Over.mk x ⟶ X.obj) ≃ (Over.mk y ⟶ X.obj) :=
  Equiv.ofBijective _ (bijective_homMk_comp x h w X)

/-- The bijection `homMkCompEquiv` is precomposition with `h`. -/
@[simp]
theorem homMkCompEquiv_apply (x : Spec (.of Ω) ⟶ S) {y : Spec (.of Ω') ⟶ S}
    (h : Spec (.of Ω') ⟶ Spec (.of Ω)) (w : h ≫ x = y) (X : FiniteEtaleScheme S)
    (g : Over.mk x ⟶ X.obj) :
    homMkCompEquiv x h w X g = Over.homMk (U := Over.mk y) (V := Over.mk x) h w ≫ g :=
  (rfl)

end TauCeti.FiniteEtaleScheme
