/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Cohomology
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
import TauCeti.FieldTheory.GaloisCohomology.SpecialLinearHilbert90

/-!
# Hilbert 90 for the group schemes `GLₙ` and `SLₙ`

For a field extension `L/k`, finite or infinite, the nonabelian cohomology `H¹(Gal(L/k), G(L))` is
trivial for the group schemes `G = GLₙ` and `G = SLₙ` over `k`.

## Main results

* `TauCeti.GaloisPoints.subsingleton_nonabelianH1_generalLinear`: `H¹(Gal(L/k), GLₙ(L))` is
  trivial.
* `TauCeti.GaloisPoints.subsingleton_nonabelianH1_specialLinear`: `H¹(Gal(L/k), SLₙ(L))` is
  trivial.

## References

* J.-P. Serre, *Galois Cohomology*, Chapter III, §1.1, Lemma 1 and §3.2.
-/

public section

namespace TauCeti.GaloisPoints

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

variable (k L) in
/-- **Hilbert's Theorem 90 for the group scheme `GLₙ`.** For a field extension `L/k`, finite or
infinite, `H¹(Gal(L/k), GLₙ(L))` is trivial. -/
instance subsingleton_nonabelianH1_generalLinear (n : ℕ) :
    Subsingleton (NonabelianH1 (L ≃ₐ[k] L)
      (GaloisPoints k (GeneralLinear.coordinateHopfAlgebra k n) L)) :=
  (GeneralLinear.pointsMulEquiv (R := k) (A := L) n).subsingleton_nonabelianH1_galoisPoints
    (fun σ ↦ Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom (L ≃ₐ[k] L) L σ))
    (fun σ x ↦ GeneralLinear.pointsMulEquiv_mapValue n (σ : L →ₐ[k] L) x)
    GaloisDescent.exists_mul_map_eq_of_isLocallyConstant_generalLinearGroup_cocycle

variable (k L) in
/-- **Hilbert's Theorem 90 for the group scheme `SLₙ`.** For a field extension `L/k`, finite or
infinite, `H¹(Gal(L/k), SLₙ(L))` is trivial. -/
instance subsingleton_nonabelianH1_specialLinear (n : ℕ) :
    Subsingleton (NonabelianH1 (L ≃ₐ[k] L)
      (GaloisPoints k (SpecialLinear.coordinateHopfAlgebra k n) L)) :=
  (SpecialLinear.pointsMulEquiv (R := k) (A := L) n).subsingleton_nonabelianH1_galoisPoints
    (fun σ ↦ Matrix.SpecialLinearGroup.map (MulSemiringAction.toRingHom (L ≃ₐ[k] L) L σ))
    (fun σ x ↦ SpecialLinear.pointsMulEquiv_mapValue (n := n) (phi := (σ : L →ₐ[k] L)) (f := x))
    GaloisDescent.exists_mul_map_eq_of_isLocallyConstant_specialLinearGroup_cocycle

end TauCeti.GaloisPoints
