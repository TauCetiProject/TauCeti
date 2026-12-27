/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic
import TauCeti.FieldTheory.GaloisCohomology.SpecialLinearHilbert90

/-!
# Hilbert 90 for the group schemes `GLₙ` and `SLₙ`

For a Galois extension `L/k`, finite or infinite, the nonabelian cohomology `H¹(Gal(L/k), G(L))` is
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

/-- `H¹(Gal(L/k), G(L))` is trivial, if `e` identifies `G(L)` with a group `B` such that each
locally constant cocycle in `B` is a coboundary. -/
private theorem subsingleton_nonabelianH1_of_mulEquiv {A B : Type*} [CommRing A]
    [_root_.HopfAlgebra k A] [Group B] (e : WithConv (A →ₐ[k] L) ≃* B) (φ : (L ≃ₐ[k] L) → B →* B)
    (he : ∀ (σ : L ≃ₐ[k] L) x, e (AlgHom.mapValue (H := A) (σ : L →ₐ[k] L) x) = φ σ (e x))
    (h : ∀ c : (L ≃ₐ[k] L) → B, IsLocallyConstant c → (∀ σ τ, c (σ * τ) = c σ * φ σ (c τ)) →
      ∃ X, ∀ σ, c σ * φ σ X = X) :
    Subsingleton (NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k A L)) := by
  let e' : GaloisPoints k A L ≃* B := (equiv k A L).symm.trans e
  have he' (σ : L ≃ₐ[k] L) (x : GaloisPoints k A L) : e' (σ • x) = φ σ (e' x) := by
    simp only [e', MulEquiv.trans_apply, equiv_symm_smul, he]
  suffices H : ∀ f : NonabelianH1.Cocycle (L ≃ₐ[k] L) (GaloisPoints k A L),
      NonabelianH1.mk f = 1 from
    ⟨fun x y ↦ x.induction_on fun f ↦ y.induction_on fun g ↦ by rw [H, H]⟩
  intro f
  obtain ⟨X, hX⟩ := h (fun σ ↦ e' (f σ))
    ((IsLocallyConstant.iff_continuous _).2 f.continuous |>.comp e')
    fun σ τ ↦ by rw [f.apply_mul, map_mul, he']
  refine NonabelianH1.mk_eq_one_iff.2 ⟨e'.symm X⁻¹, fun σ ↦ e'.injective ?_⟩
  rw [map_mul, map_inv, he', e'.apply_symm_apply, inv_inv, map_inv, eq_mul_inv_iff_mul_eq, hX]

variable [IsGalois k L]

variable (k L) in
/-- **Hilbert's Theorem 90 for the group scheme `GLₙ`.** For a Galois extension `L/k`, finite or
infinite, `H¹(Gal(L/k), GLₙ(L))` is trivial. -/
instance subsingleton_nonabelianH1_generalLinear (n : ℕ) :
    Subsingleton (NonabelianH1 (L ≃ₐ[k] L)
      (GaloisPoints k (GeneralLinear.coordinateHopfAlgebra k n) L)) :=
  subsingleton_nonabelianH1_of_mulEquiv (GeneralLinear.pointsMulEquiv n)
    (fun σ ↦ Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom (L ≃ₐ[k] L) L σ))
    (fun σ x ↦ GeneralLinear.pointsMulEquiv_mapValue n (σ : L →ₐ[k] L) x)
    GaloisDescent.exists_mul_map_eq_of_isLocallyConstant_generalLinearGroup_cocycle

variable (k L) in
/-- **Hilbert's Theorem 90 for the group scheme `SLₙ`.** For a Galois extension `L/k`, finite or
infinite, `H¹(Gal(L/k), SLₙ(L))` is trivial. -/
instance subsingleton_nonabelianH1_specialLinear (n : ℕ) :
    Subsingleton (NonabelianH1 (L ≃ₐ[k] L)
      (GaloisPoints k (SpecialLinear.coordinateHopfAlgebra k n) L)) :=
  subsingleton_nonabelianH1_of_mulEquiv (SpecialLinear.pointsMulEquiv (R := k) (A := L) n)
    (fun σ ↦ Matrix.SpecialLinearGroup.map (MulSemiringAction.toRingHom (L ≃ₐ[k] L) L σ))
    (fun σ x ↦ SpecialLinear.pointsMulEquiv_mapValue (n := n) (phi := (σ : L →ₐ[k] L)) (f := x))
    GaloisDescent.exists_mul_map_eq_of_isLocallyConstant_specialLinearGroup_cocycle

end TauCeti.GaloisPoints
