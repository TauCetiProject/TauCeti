/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Light.NullSequence.Tensor
public import TauCeti.Condensed.Light.Solid.Monoidal
public import TauCeti.Condensed.Light.Solid.Projective

/-!
# The tensor square of the countable free solid module

The solid tensor square of the countable product of discrete copies of a quotient of the
integers is again that product, with coordinates indexed by pairs of natural numbers.
The comparison is fixed by its restriction to the null sequences of unit vectors: it sends
the pair of generators indexed by `n` and `m` to the generator indexed by `Nat.pair n m`.

We solidify the tensor identity for the reduced free null-sequence module, using the strong
monoidal structure of solidification. The resulting ordinary tensor identity is the countably
infinite generator case of the product calculation in Rodríguez Camargo, *Notes on Solid
Geometry*, [Theorem 3.2.4(13)](https://arxiv.org/abs/2603.03012v1). It makes no assertion about
higher derived tensor products or flatness.
-/

public section

universe u

open CategoryTheory Category MonoidalCategory

namespace TauCeti

variable {R : Type u} [CommRing R]

/-- The solid tensor square of the countable product of discrete copies of a quotient of
`ℤ`, with the two finite indices combined by `Nat.pair`. -/
noncomputable def lightSolidPiTensorIso (hR : Function.Surjective (Int.cast : ℤ → R)) :
    lightSolidPi R ⊗ lightSolidPi R ≅ lightSolidPi R :=
  tensorIso (lightSolidificationNullSeqIso hR).symm (lightSolidificationNullSeqIso hR).symm ≪≫
    Functor.Monoidal.μIso (IsLightSolid (R := R)).ι.leftAdjoint (nullSeq R) (nullSeq R) ≪≫
      (IsLightSolid (R := R)).ι.leftAdjoint.mapIso (nullSeqTensorIso R) ≪≫
        lightSolidificationNullSeqIso hR

/-- In the solid tensor comparison, the two solidification units combine to the
solidification unit after the null-sequence tensor isomorphism. This characterizes the
comparison on the generating null sequences of unit vectors. -/
@[reassoc (attr := simp)]
lemma tensorHom_nullSeqToPi_comp_μ_comp_lightSolidPiTensorIso_hom_hom
    (hR : Function.Surjective (Int.cast : ℤ → R)) :
    (nullSeqToPi R ⊗ₘ nullSeqToPi R) ≫
        Functor.LaxMonoidal.μ (IsLightSolid (R := R)).ι (lightSolidPi R) (lightSolidPi R) ≫
          (lightSolidPiTensorIso hR).hom.hom =
      (nullSeqTensorIso R).hom ≫ nullSeqToPi R := by
  let a := Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι
  let e := lightSolidificationNullSeqIso hR
  have he : a.homEquiv _ _ e.hom = nullSeqToPi R := by
    rw [Adjunction.homEquiv_unit]
    exact unit_comp_lightSolidificationNullSeqIso_hom hR
  have ht := a.homEquiv_δ_comp_tensorHom_comp e.hom e.hom (lightSolidPiTensorIso hR).hom
  have hc : Functor.OplaxMonoidal.δ (IsLightSolid (R := R)).ι.leftAdjoint
        (nullSeq R) (nullSeq R) ≫ (e.hom ⊗ₘ e.hom) ≫ (lightSolidPiTensorIso hR).hom =
      (IsLightSolid (R := R)).ι.leftAdjoint.map (nullSeqTensorIso R).hom ≫ e.hom := by
    simp [lightSolidPiTensorIso, e, tensorHom_comp_tensorHom_assoc]
  rw [hc, a.homEquiv_naturality_left, he] at ht
  exact ht.symm

end TauCeti
