/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.Algebra.Bialgebra.RelativeFrobenius
public import TauCeti.AlgebraicGeometry.Frobenius.Relative
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints
import TauCeti.Algebra.AlgebraicGroup.Frobenius.Trivial

/-!
# The relative Frobenius of an affine group scheme

Let `H` be a commutative Hopf algebra over a commutative ring `R` in which the prime `p` vanishes.
The relative Frobenius of the group scheme `Spec H` over `Spec R` is trivial if and only if the
relative Frobenius of the bialgebra `H` is: both say that `x ^ p` is the constant `ε(x) ^ p` for
every `x` in `H`, where `ε` is the counit
(`TauCeti.toConv_relativeFrobeniusBialgHom_eq_one_iff`).

## Main results

* `TauCeti.relativeFrobeniusGrpHom_hopfSpec_eq_zero_iff`: the comparison.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite WithConv
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H] {p : ℕ} [Fact p.Prime]

/-- **Trivial Frobenius of an affine group scheme.** Let `H` be a commutative Hopf algebra over a
ring `R` in which the prime `p` vanishes. The relative Frobenius of the group scheme `Spec H` over
`Spec R` is trivial if and only if the relative Frobenius of the bialgebra `H` is the trivial
convolution point. -/
theorem relativeFrobeniusGrpHom_hopfSpec_eq_zero_iff (hR : (p : R) = 0) :
    (Spec (.of R)).relativeFrobeniusGrpHom p
        (by simpa using congr((Scheme.ΓSpecIso (.of R)).inv $hR))
        ((hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H))) = 0 ↔
      toConv (relativeFrobeniusBialgHom hR H) = 1 := by
  have hH : (p : H) = 0 := by simpa using congr(algebraMap R H $hR)
  have h1 : (1 : (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)) ⟶
      (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))).left =
      Spec.map (CommRingCat.ofHom (1 : WithConv (H →ₐ[R] H)).ofConv) := by
    rw [← CommHopfAlgCat.mapMulEquiv_left, map_one]
  rw [Scheme.relativeFrobeniusGrpHom_eq_zero_iff, toConv_relativeFrobeniusBialgHom_eq_one_iff]
  -- The identity on the left is one of morphisms of spectra, as the Hopf spectrum is `Spec H` over
  -- `Spec R` by definition.
  trans Spec.map (CommRingCat.ofHom (1 : WithConv (H →ₐ[R] H)).ofConv) ≫
      Spec.map (CommRingCat.ofHom (powRingHom H p hH)) =
        Spec.map (CommRingCat.ofHom (powRingHom H p hH))
  · rw [← h1, Scheme.Spec_map_powRingHom (.of H) hH]
    exact Iff.rfl
  rw [← Spec.map_comp, Spec.map_injective.eq_iff, CommRingCat.hom_ext_iff, RingHom.ext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [eq_comm]
  simp

end TauCeti
