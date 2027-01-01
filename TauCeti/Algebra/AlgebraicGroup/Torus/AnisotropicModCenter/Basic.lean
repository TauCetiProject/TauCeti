/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Weight
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer

/-!
# Homomorphisms which are anisotropic modulo the center

Let `T → G` be a homomorphism of affine groups over a commutative ring `R`, given by the morphism
`φ : H' →ₐc[R] H` of coordinate rings. It is called *anisotropic modulo the center* of `G` here if
every cocharacter `𝔾ₘ → T` over `R` becomes central in `G`. If `R` is a field and `T` is a torus,
the images of the cocharacters over `R` generate the largest split subtorus of `T`, so the condition
says that `T → G` maps this subtorus to the center. A maximal torus `T` of a reductive group `G`
with this property is called *elliptic*.

If `T` is of finite type, one may replace cocharacters by homomorphisms from the slope protorus
`D`, that is, by rational cocharacters. This is the form in which the condition applies to Newton
morphisms.

## Main definitions

* `BialgHom.IsAnisotropicModCenter`: every cocharacter of `T` is central in `G`.

## Main results

* `BialgHom.isAnisotropicModCenter_of_isCocomm`: the condition holds if `G` is commutative.
* `BialgHom.IsAnisotropicModCenter.comp` and
  `BialgHom.IsAnisotropicModCenter.comp_of_injective`: composition with a homomorphism `T' → T`, and
  with a dominant homomorphism `G → G'`.
* `BialgHom.IsAnisotropicModCenter.isCentralPoint_comp` and
  `BialgHom.isAnisotropicModCenter_iff_forall_slopeProtorus`: the description by homomorphisms from
  the slope protorus.
* `BialgHom.isAnisotropicModCenter_id_quotient_iff`: for the identity of a closed subgroup `M` of
  `G`, the condition says that `M` centralizes every cocharacter of `G` with values in `M`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §5.
* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, §1.1.
-/

public section

open TauCeti WithConv

namespace BialgHom

variable {R H : Type*} [CommRing R] [Semiring H] [Bialgebra R H]

section Basic

variable {H' H'' : Type*} [CommRing H'] [Bialgebra R H']

/-- A homomorphism `T → G` of affine groups over `R`, given by the morphism `φ` of coordinate rings,
is **anisotropic modulo the center** of `G` if the composite of every cocharacter `l : 𝔾ₘ → T` over
`R` with `T → G` is central in `G`. For the inclusion of a maximal torus of a reductive group over a
field, this says that the torus is elliptic. -/
def IsAnisotropicModCenter (φ : H' →ₐc[R] H) : Prop :=
  ∀ l : H →ₐc[R] LaurentPolynomial R, HopfAlgebra.IsCentralPoint (toConv (l.comp φ).toAlgHom)

/-- The definition of `BialgHom.IsAnisotropicModCenter`. -/
theorem isAnisotropicModCenter_iff {φ : H' →ₐc[R] H} :
    φ.IsAnisotropicModCenter ↔ ∀ l : H →ₐc[R] LaurentPolynomial R,
      HopfAlgebra.IsCentralPoint (toConv (l.comp φ).toAlgHom) :=
  .rfl

/-- Every homomorphism to a commutative group is anisotropic modulo the center. -/
theorem isAnisotropicModCenter_of_isCocomm [Coalgebra.IsCocomm R H'] (φ : H' →ₐc[R] H) :
    φ.IsAnisotropicModCenter :=
  fun _ ↦ HopfAlgebra.isCentralPoint_of_isCocomm _

/-- If `T → G` is anisotropic modulo the center, then so is `T' → T → G` for every homomorphism
`T' → T`. -/
theorem IsAnisotropicModCenter.comp [Semiring H''] [Bialgebra R H''] {φ : H' →ₐc[R] H}
    (hφ : φ.IsAnisotropicModCenter) (ψ : H →ₐc[R] H'') : (ψ.comp φ).IsAnisotropicModCenter :=
  fun l ↦ by
    rw [← comp_assoc]
    exact hφ (l.comp ψ)

/-- If `T → G` is anisotropic modulo the center, then so is `T → G → G'` for every homomorphism
`G → G'` which is dominant, that is, injective on coordinate rings. -/
theorem IsAnisotropicModCenter.comp_of_injective [CommRing H''] [Bialgebra R H'']
    {φ : H' →ₐc[R] H} (hφ : φ.IsAnisotropicModCenter) {f : H'' →ₐc[R] H'}
    (hf : Function.Injective f) : (φ.comp f).IsAnisotropicModCenter :=
  fun l ↦ by
    simpa only [mapDomain_apply, ofConv_toConv, ← comp_toAlgHom, comp_assoc] using
      (hφ l).mapDomain_of_injective hf

end Basic

section ClosedSubgroup

open Cocharacter

variable {G : Type*} [CommRing G] [HopfAlgebra R G]

/-- A closed subgroup `M = Spec (G ⧸ I)` of an affine group is anisotropic modulo its center, that
is, every cocharacter of `M` is central in `M`, exactly when `M` lies in the centralizer in the
ambient group of every cocharacter with values in `M`. -/
theorem isAnisotropicModCenter_id_quotient_iff (I : HopfIdeal R G) :
    (BialgHom.id R (G ⧸ I.toIdeal)).IsAnisotropicModCenter ↔
      ∀ m : G →ₐc[R] LaurentPolynomial R, I.toIdeal ≤ RingHom.ker m.toAlgHom.toRingHom →
        leviDefiningHopfIdeal m ≤ I := by
  have hsurj := Bialgebra.Quotient.mkBialgHom_surjective (R := R) I.toIdeal
  have key (l : G ⧸ I.toIdeal →ₐc[R] LaurentPolynomial R) :
      HopfAlgebra.IsCentralPoint (toConv (l.comp (BialgHom.id R _)).toAlgHom) ↔
        leviDefiningHopfIdeal (l.comp (Bialgebra.Quotient.mkBialgHom I.toIdeal)) ≤ I := by
    rw [BialgHom.comp_id, ← l.leviDefiningHopfIdeal_eq_bot_iff_isCentralPoint,
      BialgHom.leviDefiningHopfIdeal_eq_map_of_surjective _ hsurj,
      HopfIdeal.map_eq_bot_iff_le_ker _ _ hsurj, HopfIdeal.kerOfSurjective_mkBialgHom]
  rw [isAnisotropicModCenter_iff]
  refine ⟨fun h m hm ↦ ?_, fun h l ↦ (key l).mpr (h _ fun x hx ↦ ?_)⟩
  · simpa only [Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom] using
      (key (Bialgebra.Quotient.liftBialgHom I.toIdeal m hm)).mp (h _)
  · rw [BialgHom.mem_ker_toAlgHom_toRingHom, BialgHom.comp_apply,
      Bialgebra.Quotient.mkBialgHom_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

end ClosedSubgroup

section SlopeProtorus

variable {H' : Type*} [CommRing H'] [Bialgebra R H'] {φ : H' →ₐc[R] H}

/-- If `T → G` is anisotropic modulo the center and `T` is of finite type, then the composite of
every homomorphism `ν : D → T` from the slope protorus with `T → G` is central in `G`. -/
theorem IsAnisotropicModCenter.isCentralPoint_comp [Algebra.FiniteType R H]
    (hφ : φ.IsAnisotropicModCenter) (ν : H →ₐc[R] SlopeProtorus.CoordinateRing R) :
    HopfAlgebra.IsCentralPoint (toConv (ν.comp φ).toAlgHom) := by
  -- A positive multiple of `ν` is a cocharacter, and `ν` is central if this multiple is.
  obtain ⟨n, hn, l, hl, -⟩ := SlopeProtorus.exists_pos_existsUnique_character_one_comp_eq ν
  rw [← SlopeProtorus.isCentralPoint_scale_comp_iff _ (Nat.cast_ne_zero.2 hn.ne'), ← comp_assoc,
    ← hl, comp_assoc, SlopeProtorus.isCentralPoint_character_comp_iff _ one_ne_zero]
  exact hφ l

/-- **Anisotropy modulo the center by rational cocharacters.** Let `T` be of finite type. Then
`T → G` is anisotropic modulo the center if and only if the composite of every homomorphism `D → T`
from the slope protorus with `T → G` is central in `G`. -/
theorem isAnisotropicModCenter_iff_forall_slopeProtorus [Algebra.FiniteType R H] :
    φ.IsAnisotropicModCenter ↔ ∀ ν : H →ₐc[R] SlopeProtorus.CoordinateRing R,
      HopfAlgebra.IsCentralPoint (toConv (ν.comp φ).toAlgHom) :=
  ⟨fun hφ ↦ hφ.isCentralPoint_comp, fun h l ↦
    (SlopeProtorus.isCentralPoint_character_comp_iff _ one_ne_zero).1 <| by
      rw [← comp_assoc]
      exact h _⟩

end SlopeProtorus

end BialgHom
