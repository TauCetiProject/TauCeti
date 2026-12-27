/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import Mathlib.RingTheory.Noetherian.Defs
import TauCeti.RingTheory.Noetherian.Hopfian

/-!
# Quotient morphisms followed by an isomorphism

A Hopf-ideal quotient `H ⧸ I` is often known only up to an isomorphism `e : H ⧸ I ≅ X`, for
example with the coordinate ring of a split torus. The composite `H ⟶ H ⧸ I ≅ X` is then a
surjective morphism of commutative Hopf algebras whose Hopf-ideal kernel is `I`: contravariantly,
the closed immersion of `Spec X` with image the closed subgroup cut out by `I`.

More generally, following a surjective morphism `f : H ⟶ X` by an isomorphism `e : X ≅ Y` keeps
it surjective and does not change its Hopf-ideal kernel.

If `H` is Noetherian, then `H ⧸ I` is isomorphic to `H` itself only for `I = ⊥`: a proper closed
subgroup of `Spec H` is not isomorphic to `Spec H`.

## Main declarations

* `CommHopfAlgCat.comp_iso_hom_surjective`: a surjective morphism followed by an isomorphism is
  surjective.
* `CommHopfAlgCat.kerOfSurjective_comp_iso_hom`: following a surjective morphism by an
  isomorphism does not change its Hopf-ideal kernel.
* `CommHopfAlgCat.mkQuotient_comp_hom_surjective`: the composite `H ⟶ H ⧸ I ≅ X` is surjective.
* `CommHopfAlgCat.kerOfSurjective_mkQuotient_comp_hom`: its Hopf-ideal kernel is `I`.
* `CommHopfAlgCat.nonempty_quotient_iso_iff`: for Noetherian `H`, the quotient `H ⧸ I` is
  isomorphic to `H` if and only if `I = ⊥`.
-/

public section

open CategoryTheory TauCeti

universe u v

namespace CommHopfAlgCat

variable {R : Type u} [CommRing R] {H X Y : CommHopfAlgCat.{v} R}

/-- A surjective morphism followed by an isomorphism is surjective. -/
theorem comp_iso_hom_surjective {f : H ⟶ X} (hf : Function.Surjective f.hom) (e : X ≅ Y) :
    Function.Surjective (f ≫ e.hom).hom := by
  rw [hom_comp, BialgHom.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso e.hom).2.comp hf

/-- Following a surjective morphism by an isomorphism does not change its Hopf-ideal kernel. -/
theorem kerOfSurjective_comp_iso_hom {f : H ⟶ X} (hf : Function.Surjective f.hom) (e : X ≅ Y)
    (hs : Function.Surjective (f ≫ e.hom).hom) :
    HopfIdeal.kerOfSurjective (f ≫ e.hom).hom hs = HopfIdeal.kerOfSurjective f.hom hf := by
  ext x
  rw [HopfIdeal.mem_kerOfSurjective, HopfIdeal.mem_kerOfSurjective, hom_comp,
    BialgHom.comp_apply]
  exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso e.hom).1

variable {I : HopfIdeal R H}

/-- The quotient morphism by `I` followed by an isomorphism out of the quotient is surjective. -/
theorem mkQuotient_comp_hom_surjective (e : quotient H I ≅ X) :
    Function.Surjective (mkQuotient H I ≫ e.hom).hom :=
  comp_iso_hom_surjective (mkQuotient_surjective H I) e

/-- The quotient morphism by `I` followed by an isomorphism out of the quotient has Hopf-ideal
kernel `I`. -/
theorem kerOfSurjective_mkQuotient_comp_hom (e : quotient H I ≅ X) :
    HopfIdeal.kerOfSurjective (mkQuotient H I ≫ e.hom).hom (mkQuotient_comp_hom_surjective e) =
      I :=
  (kerOfSurjective_comp_iso_hom (mkQuotient_surjective H I) e _).trans
    (HopfIdeal.kerOfSurjective_mkBialgHom I)

/-- **A proper closed subgroup of a Noetherian affine group is not isomorphic to the whole group.**
If `H` is a Noetherian ring, then `H ⧸ I` is isomorphic to `H` if and only if `I = ⊥`. -/
theorem nonempty_quotient_iso_iff [IsNoetherianRing H] : Nonempty (quotient H I ≅ H) ↔ I = ⊥ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨quotientBotIso H⟩⟩
  -- The composite `H ⟶ H ⧸ I ≅ H` is a surjective endomorphism, hence injective, with kernel `I`.
  have hinj : Function.Injective (mkQuotient H I ≫ e.hom).hom :=
    RingHom.injective_of_surjective_of_isNoetherianRing
      (f := ((mkQuotient H I ≫ e.hom).hom : H →+* H)) (mkQuotient_comp_hom_surjective e)
  rw [← kerOfSurjective_mkQuotient_comp_hom e, eq_bot_iff]
  intro x hx
  rw [HopfIdeal.mem_kerOfSurjective] at hx
  rw [HopfIdeal.mem_bot]
  exact (map_eq_zero_iff _ hinj).1 hx

end CommHopfAlgCat
