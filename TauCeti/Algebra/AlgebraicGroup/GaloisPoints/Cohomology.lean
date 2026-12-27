/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic

/-!
# Vanishing of Galois cohomology via an equivariant group isomorphism

For fields `k` and `L` with `L/k` an extension, the theorem
`TauCeti.GaloisPoints.subsingleton_nonabelianH1_of_mulEquiv` gives trivial first cohomology
when the group of points is identified equivariantly with a group whose locally constant
cocycles are coboundaries.

## References

* J.-P. Serre, *Galois Cohomology*, Chapter III, §1.1, Lemma 1.
-/

public section

namespace TauCeti.GaloisPoints

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- `H¹(Gal(L/k), G(L))` is trivial, if `e` identifies `G(L)` with a group `B` such that each
locally constant cocycle in `B` is a coboundary. -/
theorem subsingleton_nonabelianH1_of_mulEquiv {A B : Type*} [CommRing A]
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
  simpa [he'] using (eq_mul_inv_iff_mul_eq.mpr (hX σ))

end TauCeti.GaloisPoints
