/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup
public import TauCeti.AlgebraicGeometry.LineBundle.Pairing.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Theorem
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

/-!
# The cube pairing on homomorphisms of abelian varieties

Let `A` and `B` be abelian varieties over a field `K` and `c` a line-bundle class on `B`. For
homomorphisms `x, y : A ⟶ B` the class `⟨x, y⟩_c = (x + y)^* c ⊗ (x^* c)⁻¹ ⊗ (y^* c)⁻¹` on `A` is
bimultiplicative in `x` and `y` by the theorem of the cube. This file packages it as a
bimultiplicative map on the group `Hom(A, B)` and computes it on the diagonal.

## Main results

* `AbelianVariety.homPairing`: the bimultiplicative pairing `⟨x, y⟩_c` on `Hom(A, B)`.
* `AbelianVariety.pairing_toOverHom_self`: `⟨f, f⟩_c = f^* (c ⊗ [-1]^* c)`.

## References

* D. Mumford, *Abelian Varieties*, §6, Corollary 2 to the theorem of the cube.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open LineBundleClass
open scoped CategoryTheory.MonObj Hom

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-- The **cube pairing on homomorphisms**: for a class `c` on `B` and homomorphisms
`x, y : A ⟶ B`, the class `⟨x, y⟩_c = (x + y)^* c ⊗ (x^* c)⁻¹ ⊗ (y^* c)⁻¹` on `A`. By the theorem of
the cube it is bimultiplicative, that is, biadditive in the additively written group
`Hom(A, B)`. -/
noncomputable def homPairing (c : LineBundleClass B.toScheme) :
    (A ⟶ B) →* (A ⟶ B) →* LineBundleClass A.toScheme :=
  ((pairingHom (cubeClass_eq_one c) A.toOver).compl₂
    (MonoidHom.mk' Hom.toOverHom Hom.toOverHom_mul)).comp
      (MonoidHom.mk' Hom.toOverHom Hom.toOverHom_mul)

@[simp]
theorem homPairing_apply (c : LineBundleClass B.toScheme) (x y : A ⟶ B) :
    homPairing c x y = pairing c (Hom.toOverHom x) (Hom.toOverHom y) := by
  simp only [homPairing, MonoidHom.comp_apply, MonoidHom.compl₂_apply, MonoidHom.mk'_apply,
    pairingHom_apply]

/-- For a class `c` on `B` and a homomorphism `f : A ⟶ B`, the cube pairing of `f` with itself,
`⟨f, f⟩_c = (f + f)^* c ⊗ (f^* c)⁻²`, is the pullback of `c ⊗ [-1]^* c` along `f`. -/
theorem pairing_toOverHom_self (c : LineBundleClass B.toScheme) (f : A ⟶ B) :
    pairing c (Hom.toOverHom f) (Hom.toOverHom f) =
      pullback (Hom.toSchemeHom f) (c * pullback ι[B.toOver].left c) := by
  have h1 : pullback (1 : A.toOver ⟶ B.toOver).left c = 1 :=
    pullback_one_point (Subsingleton.elim (α := LineBundleClass (Spec (.of K))) _ _)
  rw [pairing_self_of_cubeClass_eq_one (cubeClass_eq_one _), h1, div_one, div_one,
    pullback_inv_point, pullback_mul]

end TauCeti.AlgebraicGeometry.AbelianVariety
