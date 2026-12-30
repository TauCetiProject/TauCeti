/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Weight
import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Centralizer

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
  fun l ↦ hφ (l.comp ψ)

/-- If `T → G` is anisotropic modulo the center, then so is `T → G → G'` for every homomorphism
`G → G'` which is dominant, that is, injective on coordinate rings. -/
theorem IsAnisotropicModCenter.comp_of_injective [CommRing H''] [Bialgebra R H'']
    {φ : H' →ₐc[R] H} (hφ : φ.IsAnisotropicModCenter) {f : H'' →ₐc[R] H'}
    (hf : Function.Injective f) : (φ.comp f).IsAnisotropicModCenter :=
  fun l ↦ by
    simpa only [mapDomain_apply, ofConv_toConv, ← comp_toAlgHom, comp_assoc] using
      (hφ l).mapDomain_of_injective hf

end Basic

section SlopeProtorus

variable {H' : Type*} [CommRing H'] [HopfAlgebra R H'] {φ : H' →ₐc[R] H}

/-- If `T → G` is anisotropic modulo the center and `T` is of finite type, then the composite of
every homomorphism `ν : D → T` from the slope protorus with `T → G` is central in `G`. -/
theorem IsAnisotropicModCenter.isCentralPoint_comp [Algebra.FiniteType R H]
    (hφ : φ.IsAnisotropicModCenter) (ν : H →ₐc[R] SlopeProtorus.CoordinateRing R) :
    HopfAlgebra.IsCentralPoint (toConv (ν.comp φ).toAlgHom) := by
  -- A positive multiple of `ν` is a cocharacter, and `ν` has the same centralizer as this multiple.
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
    (SlopeProtorus.isCentralPoint_character_comp_iff _ one_ne_zero).1 (h (.comp _ l))⟩

end SlopeProtorus

end BialgHom
