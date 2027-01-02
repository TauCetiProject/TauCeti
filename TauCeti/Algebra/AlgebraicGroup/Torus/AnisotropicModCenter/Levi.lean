/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Torus.AnisotropicModCenter.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer

/-!
# Closed subgroups which are anisotropic modulo their center

A closed subgroup `M` of an affine group `G` over a commutative ring is anisotropic modulo its
center if every cocharacter of `M` over the base is central in `M`. This is the condition
`BialgHom.IsAnisotropicModCenter` for the identity of `M`. A cocharacter of `M` is a cocharacter `m`
of `G` with values in `M`, and the centralizer of `m` in `G` is the dynamic Levi subgroup `Z(m)`, so
the condition can be stated in terms of `G`: `M` is contained in `Z(m)` for every such `m`.

## Main results

* `BialgHom.isAnisotropicModCenter_id_quotient_iff`: `M` is anisotropic modulo its center if and
  only if it centralizes every cocharacter of `G` with values in `M`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open TauCeti TauCeti.Cocharacter WithConv

namespace BialgHom

variable {R G : Type*} [CommRing R] [CommRing G] [HopfAlgebra R G]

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

end BialgHom
