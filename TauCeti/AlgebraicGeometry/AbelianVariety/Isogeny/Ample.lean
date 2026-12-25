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
import TauCeti.AlgebraicGeometry.AbelianVariety.Projectivity
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Theorem

/-!
# Multiplication by a nonzero integer from an ample class

Let `A` be an abelian variety over a field `K` carrying an ample line-bundle class `c`. Then
multiplication by every nonzero integer `n` on `A` is an isogeny, in every
characteristic of `K`. By the theorem of the cube, `[n]` pulls back `c · (1^* c) ^ (n² - 1)`, where
`1^* c` is the pullback of `c` along the constant map through the zero section, to
`c ^ (n(n+1)/2) · (ι^* c) ^ (n(n-1)/2)` with `ι` the inversion. Both exponents are nonnegative and
not both zero, so this class is ample, and a proper morphism along which some class pulls back to
an ample class is finite. Multiplication by `n` is an endomorphism, so finiteness makes it an
isogeny.

Every abelian variety carries an ample line-bundle class
(`TauCeti.AlgebraicGeometry.AbelianVariety.exists_isAmple`), so multiplication by every nonzero
integer is an isogeny on every abelian variety over every field
(`TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_mulBy`).

When `n` is nonzero in `K` this also follows from the tangent space
(`TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_mulBy_of_ne_zero`). The point here is the
characteristic `p` of `K`, where multiplication by `p` acts as zero on the tangent space.

Consequences: a positive-dimensional `A` has `[n] ≠ 0` for every `n ≠ 0`, and homomorphisms out of
`A` have no torsion, so they embed into homomorphisms with rational coefficients.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_mulBy_of_isAmple`: multiplication by every
  nonzero integer is an isogeny on an abelian variety with a given ample class.
* `TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_mulBy`: multiplication by every nonzero
  integer is an isogeny on every abelian variety.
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
ample line-bundle class, then multiplication by every nonzero integer `n` on `A` is
an isogeny, whatever the characteristic of the ground field. -/
theorem isIsogeny_mulBy_of_isAmple (A : AbelianVariety K) {c : LineBundleClass A.toScheme}
    (hample : c.IsAmple) {n : ℤ} (hn : n ≠ 0) : IsIsogeny (mulBy A n) := by
  have : IsFinite (Hom.toSchemeHom (mulBy A n)) := by
    rw [Hom.toSchemeHom, mulBy_eq_zpow, toOverHom_zpow, Hom.toOverHom_id]
    exact LineBundleClass.isFinite_zpow_id_left_of_isAmple hample
      (LineBundleClass.cubeClass_eq_one c) hn
  exact isIsogeny_of_isFinite _ le_rfl

/-- **Multiplication by a nonzero integer on an abelian variety is an isogeny**, over every field
and in every characteristic, including multiplication by the characteristic itself. -/
theorem isIsogeny_mulBy (A : AbelianVariety K) {n : ℤ} (hn : n ≠ 0) :
    IsIsogeny (mulBy A n) := by
  obtain ⟨c, hc⟩ := A.exists_isAmple
  exact isIsogeny_mulBy_of_isAmple A hc hn

/-- On a positive-dimensional abelian variety carrying an ample line-bundle class,
multiplication by a nonzero integer is not the zero homomorphism `1`. -/
theorem mulBy_ne_one_of_isAmple {A : AbelianVariety K} (hA : A.dim ≠ 0)
    {c : LineBundleClass A.toScheme} (hample : c.IsAmple) {n : ℤ} (hn : n ≠ 0) :
    mulBy A n ≠ 1 := fun h ↦
  not_isIsogeny_one hA (h ▸ isIsogeny_mulBy_of_isAmple A hample hn)

namespace CoefficientHom

/-- If `A` carries an ample line-bundle class, integral homomorphisms out of `A` embed into
rational homomorphisms, whatever the characteristic of the ground field. -/
theorem ofHom_injective_of_isAmple {A B : AbelianVariety K} {c : LineBundleClass A.toScheme}
    (hample : c.IsAmple) :
    Function.Injective (ofHom ℚ : (A ⟶ B) → CoefficientHom ℚ A B) :=
  ofHom_injective_of_isLocalization ℤ⁰ fun _ hs ↦
    isIsogeny_mulBy_of_isAmple A hample (nonZeroDivisors.ne_zero hs)

end CoefficientHom

end TauCeti.AlgebraicGeometry.AbelianVariety
