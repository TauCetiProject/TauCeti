/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Determinants under conjugation by semilinear isomorphisms

Conjugating a linear endomorphism `A` of a module `M` over a commutative ring by a linear
isomorphism `M ≃ N` leaves its determinant unchanged (`LinearMap.det_conj`). Conjugating it instead
by an isomorphism `K : M ≃ N` semilinear over a ring isomorphism `σ`, the composite `K ∘ A ∘ K⁻¹`
is again linear, and its determinant is `σ (det A)` (`LinearMap.det_conjₛₗ`). For a
conjugate-linear `K` this is the conjugate of `det A`. Over `ℂ`, a complex vector space with a real
structure, such as the complexification of a real vector space, is the leading example: there `K`
is the conjugation fixing the real points.

The matrix of `K ∘ A ∘ K⁻¹` in the image under `K` of a basis of `M` is the matrix of `A` in that
basis with `σ` applied to every entry, and `σ` commutes with determinants of matrices
(`RingHom.map_det`).

## Main results

* `LinearMap.det_conjₛₗ`: conjugation by a `σ`-semilinear isomorphism applies `σ` to the
  determinant.
* `LinearEquiv.det_conjₛₗ`: the same for a linear automorphism, with determinants in the units.
* `Module.Basis.det_coordConj_comp_comp_coordConj`: conjugation by the conjugation of the
  coordinates in a basis conjugates the determinant.
* `LinearMap.even_finrank_of_conjLinear_sq_eq_neg`: a conjugate-linear endomorphism squaring to
  minus the identity forces even finrank on a free module when no scalar times its conjugate
  equals minus one. For finite-dimensional complex cohomology, this gives the parity
  obstruction to a quaternionic structure.
-/

public section

namespace LinearMap

variable {R S M N : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ']
  [RingHomInvPair σ' σ]

/-- **Conjugation by a semilinear isomorphism.** For an isomorphism `K : M ≃ N` semilinear over a
ring isomorphism `σ : R → S`, the determinant of the linear map `K ∘ A ∘ K⁻¹` is the image under
`σ` of the determinant of `A`. -/
@[simp]
theorem det_conjₛₗ (A : M →ₗ[R] M) (K : M ≃ₛₗ[σ] N) :
    LinearMap.det ((K : M →ₛₗ[σ] N) ∘ₛₗ A ∘ₛₗ (K.symm : N →ₛₗ[σ'] M)) =
      σ (LinearMap.det A) := by
  classical
  by_cases H : ∃ s : Finset M, Nonempty (Module.Basis s R M)
  · obtain ⟨s, ⟨b⟩⟩ := H
    have hmat : LinearMap.toMatrix (b.mapₛₗ K) (b.mapₛₗ K)
        ((K : M →ₛₗ[σ] N) ∘ₛₗ A ∘ₛₗ (K.symm : N →ₛₗ[σ'] M)) =
          σ.mapMatrix (LinearMap.toMatrix b b A) := by
      ext i j
      simp [LinearMap.toMatrix_apply]
    rw [← LinearMap.det_toMatrix (b.mapₛₗ K), hmat, ← RingHom.map_det, LinearMap.det_toMatrix]
  · have H' : ¬∃ t : Finset N, Nonempty (Module.Basis t S N) := fun ⟨t, ⟨c⟩⟩ ↦
      H ⟨_, ⟨(c.mapₛₗ K.symm).reindexFinsetRange⟩⟩
    simp [LinearMap.coe_det, H, H']

/-- **Conjugation of an automorphism by a semilinear isomorphism.** For an isomorphism `K : M ≃ N`
semilinear over a ring isomorphism `σ : R → S`, the determinant of the automorphism `K ∘ A ∘ K⁻¹`
is the image under `σ` of the determinant of `A`, as units. -/
@[simp]
theorem _root_.LinearEquiv.det_conjₛₗ (A : M ≃ₗ[R] M) (K : M ≃ₛₗ[σ] N) :
    LinearEquiv.det ((K.symm.trans A).trans K) = Units.map σ (LinearEquiv.det A) :=
  Units.ext <| by
    rw [LinearEquiv.coe_det, LinearEquiv.coe_trans, LinearEquiv.coe_trans, LinearMap.det_conjₛₗ]
    simp

/-- **Conjugating an endomorphism by the conjugation of the coordinates in a basis conjugates its
determinant.** -/
@[simp]
theorem _root_.Module.Basis.det_coordConj_comp_comp_coordConj [StarRing R] {ι : Type*}
    (b : Module.Basis ι R M) (f : M →ₗ[R] M) :
    LinearMap.det (b.coordConj.toLinearMap ∘ₛₗ f ∘ₛₗ b.coordConj.toLinearMap) =
      star (LinearMap.det f) := by
  have h := LinearMap.det_conjₛₗ f b.coordConj
  rwa [b.coordConj_symm, starRingEnd_apply] at h

/-- A conjugate-linear endomorphism squaring to minus the identity forces even finrank on a free
module when no scalar times its conjugate equals minus one. The finrank is zero for a free module
with no finite basis.

This generalizes the determinant argument in `Module.End.even_finrank_of_mul_self_eq_neg_one`
from linear maps to conjugate-linear maps. -/
theorem even_finrank_of_conjLinear_sq_eq_neg {K V : Type*} [CommRing K] [StarRing K]
    [AddCommGroup V] [Module K V] [Module.Free K V] (J : V →ₛₗ[starRingEnd K] V)
    (hJ : ∀ x, J (J x) = -x) (hK : ∀ z : K, z * star z ≠ -1) :
    Even (Module.finrank K V) := by
  classical
  let : Nontrivial K := ⟨⟨0, -1, by simpa only [zero_mul] using hK 0⟩⟩
  by_cases hfinite : Module.Finite K V
  · let : Module.Finite K V := hfinite
    rcases Nat.even_or_odd (Module.finrank K V) with he | ho
    · exact he
    let b := Module.finBasis K V
    let κ := b.coordConj.toLinearMap
    let f : V →ₗ[K] V := J.comp κ
    let g : V →ₗ[K] V := κ ∘ₛₗ f ∘ₛₗ κ
    have hfg : f * g = -1 := by
      apply LinearMap.ext
      intro x
      simp only [mul_apply_eq_comp, f, g, κ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        b.coordConj_coordConj, hJ, LinearMap.neg_apply, one_apply_eq_self]
    have hg : g.det = star f.det := b.det_coordConj_comp_comp_coordConj f
    have hdet : LinearMap.det (-1 : V →ₗ[K] V) = (-1 : K) ^ Module.finrank K V := by
      simpa using LinearMap.det_smul (-1 : K) (1 : V →ₗ[K] V)
    have hd : f.det * star f.det = -1 := by
      rw [← hg, ← map_mul (LinearMap.det : (V →ₗ[K] V) →* K) f g, hfg, hdet,
        ho.neg_one_pow]
    exact (hK f.det hd).elim
  · rw [Module.finrank_of_not_finite hfinite]
    exact Even.zero

end LinearMap
