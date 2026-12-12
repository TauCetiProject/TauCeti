/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Torsion
public import TauCeti.AlgebraicGeometry.LineBundle.Cube.Finite
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension

/-!
# Multiplication by a nonzero integer from an ample class with trivial cube class

Let `A` be an abelian variety over a field `K` carrying an ample line-bundle class `c` whose cube
class is trivial. Then multiplication by every nonzero integer `n` on `A` is an isogeny, in every
characteristic of `K`. By the cube identity, `[n]` pulls back `c · (1^* c) ^ (n² - 1)`, where
`1^* c` is the pullback of `c` along the constant map through the zero section, to
`c ^ (n(n+1)/2) · (ι^* c) ^ (n(n-1)/2)` with `ι` the inversion. Both exponents are nonnegative and
not both zero, so this class is ample, and a proper morphism along which some class pulls back to
an ample class is finite. Multiplication by `n` is an endomorphism, so finiteness makes it an
isogeny.

When `n` is nonzero in `K` this also follows from the tangent space
(`TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_mulBy_of_ne_zero`). The point here is the
characteristic `p` of `K`, where multiplication by `p` acts as zero on the tangent space. Over a
field, the theorem of the cube says that every line-bundle class on `A` has trivial cube class, and
every abelian variety is projective, so it carries an ample class; with these two inputs the
statements below hold for every abelian variety.

Consequences: a positive-dimensional `A` has `[n] ≠ 0` for every `n ≠ 0`, and homomorphisms out of
`A` have no torsion, so they embed into homomorphisms with rational coefficients.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_mulBy_of_isAmple`: multiplication by every
  nonzero integer is an isogeny.
* `TauCeti.AlgebraicGeometry.AbelianVariety.mulBy_ne_one_of_isAmple`: in positive dimension it is
  not the zero homomorphism.
* `TauCeti.AlgebraicGeometry.AbelianVariety.CoefficientHom.ofHom_injective_of_isAmple`: integral
  homomorphisms out of `A` embed into rational homomorphisms.

## References

* [Stacks Project, Tag 0BFG](https://stacks.math.columbia.edu/tag/0BFG).
* D. Mumford, *Abelian Varieties*, §4, Application 2 and §6, Application 2.
* J. S. Milne, *Abelian Varieties* (2008), Theorem 7.2.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj nonZeroDivisors

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

variable {K : Type u} [Field K]

/-- **Multiplication by a nonzero integer is an isogeny.** If an abelian variety `A` carries an
ample line-bundle class with trivial cube class, then multiplication by every nonzero integer `n`
on `A` is an isogeny, whatever the characteristic of the ground field. -/
theorem isIsogeny_mulBy_of_isAmple (A : AbelianVariety K) {c : LineBundleClass A.toScheme}
    (hample : c.IsAmple) (hc : LineBundleClass.cubeClass c = 1) {n : ℤ} (hn : n ≠ 0) :
    IsIsogeny (mulBy A n) := by
  have : IsFinite (Hom.toSchemeHom (mulBy A n)) := by
    rw [Hom.toSchemeHom, mulBy_eq_zpow, toOverHom_zpow, Hom.toOverHom_id]
    exact LineBundleClass.isFinite_zpow_id_left_of_isAmple hample hc hn
  exact isIsogeny_of_isFinite _ le_rfl

/-- On a positive-dimensional abelian variety carrying an ample line-bundle class with trivial
cube class, multiplication by a nonzero integer is not the zero homomorphism `1`. -/
theorem mulBy_ne_one_of_isAmple {A : AbelianVariety K} (hA : A.dim ≠ 0)
    {c : LineBundleClass A.toScheme} (hample : c.IsAmple) (hc : LineBundleClass.cubeClass c = 1)
    {n : ℤ} (hn : n ≠ 0) : mulBy A n ≠ 1 := fun h ↦
  not_isIsogeny_one hA (h ▸ isIsogeny_mulBy_of_isAmple A hample hc hn)

namespace CoefficientHom

/-- If `A` carries an ample line-bundle class with trivial cube class, integral homomorphisms out
of `A` embed into rational homomorphisms, whatever the characteristic of the ground field. -/
theorem ofHom_injective_of_isAmple {A B : AbelianVariety K} {c : LineBundleClass A.toScheme}
    (hample : c.IsAmple) (hc : LineBundleClass.cubeClass c = 1) :
    Function.Injective (ofHom ℚ : (A ⟶ B) → CoefficientHom ℚ A B) :=
  ofHom_injective_of_isLocalization ℤ⁰ fun _ hs ↦
    isIsogeny_mulBy_of_isAmple A hample hc (nonZeroDivisors.ne_zero hs)

end CoefficientHom

end TauCeti.AlgebraicGeometry.AbelianVariety
