/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.Twisted.Braided
public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Gauge

/-!
# Braided pointed categories

Let `R` be a commutative ring and `G` a commutative monoid, typically a finite abelian group. An
abelian `3`-cocycle `σ` on `G` with values in `Rˣ` makes the category `Vec^ω_G` of finitely
supported `G`-graded modules with finite projective components, with associator twisted by
`ω = σ.ω`, a braided category. When `R` is a field and `G` a group, this is a braided pointed tensor
category. The braiding acts on the summand `X g ⊗ Y h` as `σ.c g h` times
the symmetry of `R`-modules. In particular `σ.c g h` is the braiding scalar of `δ_g ⊗ δ_h`, its
self-braiding scalars form the quadratic form `σ.quadraticForm`, and its double braiding acts on
`X g ⊗ Y h` as the bicharacter `σ.bicharacter g h`.

The braided structure restricts the braiding of all cocycle-twisted graded modules,
`TauCeti.TwistedGradedObject.braidedCategory`, to the full monoidal subcategory `Vec^ω_G`. It is a
definition rather than an instance, since the associator cocycle does not determine the braiding
scalars. A gauge between two abelian `3`-cocycles whose two-cochain intertwines their braiding
scalars makes both functors of the gauge equivalence of `Vec^ω_G` braided
(`VecTwisted.gaugeEquivalenceFunctorBraided`, `VecTwisted.gaugeEquivalenceInverseBraided`).

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.4
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CategoryTheory.GradedObject.Monoidal

universe u

namespace TauCeti.VecTwisted

variable {R G : Type u} [CommRing R] [CommMonoid G] [DecidableEq G]
  (σ : GradedObject.AbelianCocycle (Additive G) R)

/-- The braided structure on `Vec^ω_G` given by an abelian `3`-cocycle `σ` on a commutative
monoid `G`, with `ω = σ.ω`: the braiding acts on the summand `X g ⊗ Y h` as `σ.c g h` times the
symmetry of `R`-modules. -/
@[instance_reducible]
def braidedCategory : BraidedCategory (VecTwisted R G σ.toTwistingCocycle) :=
  letI := TwistedGradedObject.braidedCategory σ (ModuleCat.{u} R)
  inferInstance

variable {σ}

/-- The braiding of `Vec^ω_G` given by an abelian `3`-cocycle `σ` is, on underlying graded modules,
the braiding of graded modules twisted by `σ.c`. -/
theorem braiding_hom_hom (X Y : VecTwisted R G σ.toTwistingCocycle) :
    (@BraidedCategory.braiding _ _ _ (braidedCategory σ) X Y).hom.hom =
      (twistedBraiding σ.c X.obj Y.obj).hom :=
  -- The braiding of a full braided subcategory is the braiding of the ambient category.
  congrArg Iso.hom (TwistedGradedObject.braiding_eq X.obj Y.obj)

/-- The braiding of `Vec^ω_G` given by an abelian `3`-cocycle `σ` acts on the summand
`X g ⊗ Y h` of the component of `X ⊗ Y` in degree `g + h` as `σ.c g h` times the symmetry of
`R`-modules. -/
@[reassoc (attr := simp)]
theorem ι_braiding_hom_hom (X Y : VecTwisted R G σ.toTwistingCocycle) (g h k : Additive G)
    (hk : g + h = k) :
    ιTensorObj X.obj Y.obj g h k hk ≫
        (@BraidedCategory.braiding _ _ _ (braidedCategory σ) X Y).hom.hom k =
      (σ.c g h : R) • ((β_ (X.obj g) (Y.obj h)).hom ≫
        ιTensorObj Y.obj X.obj h g k (by rw [add_comm, hk])) := by
  rw [braiding_hom_hom]
  exact ι_twistedBraiding_hom σ.c X.obj Y.obj g h k hk

/-- The inverse braiding of `Vec^ω_G` given by an abelian `3`-cocycle `σ`, on underlying graded
modules, is the inverse of the braiding of graded modules twisted by `σ.c`. -/
theorem braiding_inv_hom (X Y : VecTwisted R G σ.toTwistingCocycle) :
    (@BraidedCategory.braiding _ _ _ (braidedCategory σ) X Y).inv.hom =
      (twistedBraiding σ.c X.obj Y.obj).inv :=
  -- The braiding of a full braided subcategory is the braiding of the ambient category.
  congrArg Iso.inv (TwistedGradedObject.braiding_eq X.obj Y.obj)

/-- The inverse braiding of `Vec^ω_G` given by an abelian `3`-cocycle `σ` acts on the summand
`Y h ⊗ X g` of the component of `Y ⊗ X` in degree `h + g` as `(σ.c g h)⁻¹` times the symmetry
of `R`-modules. -/
@[reassoc (attr := simp)]
theorem ι_braiding_inv_hom (X Y : VecTwisted R G σ.toTwistingCocycle) (g h k : Additive G)
    (hk : h + g = k) :
    ιTensorObj Y.obj X.obj h g k hk ≫
        (@BraidedCategory.braiding _ _ _ (braidedCategory σ) X Y).inv.hom k =
      (((σ.c g h)⁻¹ : Rˣ) : R) • ((β_ (X.obj g) (Y.obj h)).inv ≫
        ιTensorObj X.obj Y.obj g h k (by rw [add_comm, hk])) := by
  rw [braiding_inv_hom]
  exact ι_twistedBraiding_inv σ.c X.obj Y.obj g h k hk

/-- The double braiding of `Vec^ω_G` given by an abelian `3`-cocycle `σ` acts on the summand
`X g ⊗ Y h` as the bicharacter `σ.bicharacter g h`: the double braiding of `R`-modules is the
identity. -/
@[reassoc]
theorem ι_braiding_hom_braiding_hom_hom (X Y : VecTwisted R G σ.toTwistingCocycle)
    (g h k : Additive G) (hk : g + h = k) :
    ιTensorObj X.obj Y.obj g h k hk ≫
        ((@BraidedCategory.braiding _ _ _ (braidedCategory σ) X Y).hom ≫
          (@BraidedCategory.braiding _ _ _ (braidedCategory σ) Y X).hom).hom k =
      (σ.bicharacter g h : R) • ιTensorObj X.obj Y.obj g h k hk := by
  simp [smul_smul]

/-- A gauge between the associator cocycles of two abelian `3`-cocycles `σ` and `τ` whose
two-cochain intertwines their braiding scalars, `u g h * σ.c g h = τ.c g h * u h g`, makes the
change-of-associator functor of `Vec^ω_G` braided for the braidings given by `σ` and `τ`. -/
@[instance_reducible]
def gaugeFunctorBraided {τ : GradedObject.AbelianCocycle (Additive G) R}
    (u : GradedObject.TwistingCocycle.Gauge σ.toTwistingCocycle τ.toTwistingCocycle)
    (hu : ∀ g h, u.u g h * σ.c g h = τ.c g h * u.u h g) :
    letI := braidedCategory σ
    letI := braidedCategory τ
    (gaugeFunctor u).Braided :=
  letI := braidedCategory σ
  letI := braidedCategory τ
  { braided X Y := by
      apply ObjectProperty.hom_ext
      rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
        gaugeFunctor_μ_hom, gaugeFunctor_μ_hom, gaugeFunctor_map_hom, braiding_hom_hom,
        braiding_hom_hom]
      exact scaleTensorObj_twistedBraiding_hom u.u σ.c τ.c X.obj Y.obj hu }

/-- The forward functor of the gauge equivalence of `Vec^ω_G` given by a gauge intertwining the
braiding scalars, `u g h * σ.c g h = τ.c g h * u h g`, is braided for the braidings given by `σ`
and `τ`. -/
@[instance_reducible]
def gaugeEquivalenceFunctorBraided {τ : GradedObject.AbelianCocycle (Additive G) R}
    (u : GradedObject.TwistingCocycle.Gauge σ.toTwistingCocycle τ.toTwistingCocycle)
    (hu : ∀ g h, u.u g h * σ.c g h = τ.c g h * u.u h g) :
    letI := braidedCategory σ
    letI := braidedCategory τ
    (gaugeEquivalence u).functor.Braided :=
  gaugeFunctorBraided u hu

/-- The inverse functor of the gauge equivalence of `Vec^ω_G` given by a gauge intertwining the
braiding scalars, `u g h * σ.c g h = τ.c g h * u h g`, is braided for the braidings given by `τ`
and `σ`. -/
@[instance_reducible]
def gaugeEquivalenceInverseBraided {τ : GradedObject.AbelianCocycle (Additive G) R}
    (u : GradedObject.TwistingCocycle.Gauge σ.toTwistingCocycle τ.toTwistingCocycle)
    (hu : ∀ g h, u.u g h * σ.c g h = τ.c g h * u.u h g) :
    letI := braidedCategory σ
    letI := braidedCategory τ
    (gaugeEquivalence u).inverse.Braided :=
  gaugeFunctorBraided u.symm (GradedObject.TwistingCocycle.Gauge.symm_u_mul_c hu)

end TauCeti.VecTwisted
