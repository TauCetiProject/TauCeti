/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Determinants and semilinear maps

Conjugating a linear endomorphism `A` of a module `M` over a commutative star ring by
a linear isomorphism `M ≃ N` leaves its determinant unchanged (`LinearMap.det_conj`). Conjugating
it instead by a conjugate-linear isomorphism `K : M ≃ N`, the composite `K ∘ A ∘ K⁻¹` is again
linear, and its determinant is the conjugate `star (det A)` (`LinearMap.det_conjₛₗ`). Over `ℂ`, a
complex vector space with a real structure, such as the complexification of a real vector space,
is the leading example: there `K` is the conjugation fixing the real points.

The proof writes `K` as the linear isomorphism `K ∘ K₀⁻¹`, whose conjugation is handled by
`LinearMap.det_conj`, composed with the coordinatewise conjugation `K₀` of a basis of `M`.
Conjugating by `K₀` conjugates every matrix entry, and the determinant of the conjugated matrix
is the conjugate of the determinant (`RingHom.map_det`).

For a homomorphism `σ` of commutative rings and a `σ`-semilinear map `F : M → M'` that need not be
bijective, suppose that `M` is finite free, that the range of `F` spans `M'`, and that `M` and `M'`
have the same rank. If `F` intertwines an endomorphism `f` of `M` with an endomorphism `g` of `M'`,
then `det g = σ (det f)`.

## Main results

* `LinearMap.det_eq_map_of_comp_eq`: `det g = σ (det f)` when `g F = F f` for a `σ`-semilinear map
  `F` with spanning range from a finite free module to a module of the same rank.
* `LinearMap.det_conjₛₗ`: conjugation by a conjugate-linear isomorphism conjugates
  the determinant.
* `LinearMap.even_finrank_of_conjLinear_sq_eq_neg`: a conjugate-linear endomorphism squaring to
  minus the identity forces even finrank on a free module when no scalar times its conjugate
  equals minus one. For finite-dimensional complex cohomology, this gives the parity
  obstruction to a quaternionic structure.
-/

public section

namespace LinearMap

open Module in
/-- **Determinants of intertwined endomorphisms.** Let `F : M → M'` be a `σ`-semilinear map from a
finite free module over a commutative ring `R` to a module of the same rank over a commutative ring
`S`, and let the range of `F` span `M'`. If `F` intertwines an endomorphism `f` of `M` with an
endomorphism `g` of `M'`, then the determinant of `g` is the image under `σ` of the determinant of
`f`. -/
theorem det_eq_map_of_comp_eq {R S M M' : Type*} [CommRing R] [CommRing S] {σ : R →+* S}
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] [AddCommGroup M']
    [Module S M'] {F : M →ₛₗ[σ] M'} (hF : Submodule.span S (Set.range F) = ⊤)
    (hrank : finrank R M = finrank S M') {f : M →ₗ[R] M} {g : M' →ₗ[S] M'}
    (h : ∀ x, g (F x) = F (f x)) : LinearMap.det g = σ (LinearMap.det f) := by
  let b := Free.chooseBasis R M
  obtain ⟨c, -, hc⟩ := exists_basis_toMatrix_eq_map b hF hrank h
  rw [← det_toMatrix c, hc, ← det_toMatrix b, RingHom.map_det, RingHom.mapMatrix_apply]

variable {R M : Type*} [CommRing R] [StarRing R] [AddCommGroup M] [Module R M]

/-- **Conjugation by a conjugate-linear isomorphism.** For a conjugate-linear isomorphism
`K : M ≃ N`, the determinant of the linear map `K ∘ A ∘ K⁻¹` is the conjugate of the determinant
of `A`. -/
@[simp]
theorem det_conjₛₗ {N : Type*} [AddCommGroup N] [Module R N] (A : M →ₗ[R] M)
    (K : M ≃ₗ⋆[R] N) :
    LinearMap.det ((K : M →ₗ⋆[R] N) ∘ₛₗ A ∘ₛₗ (K.symm : N →ₗ⋆[R] M)) =
      star (LinearMap.det A) := by
  classical
  by_cases H : ∃ s : Finset M, Nonempty (Module.Basis s R M)
  swap
  · have H' : ¬∃ t : Finset N, Nonempty (Module.Basis t R N) := by
      rintro ⟨t, ⟨c⟩⟩
      exact H ⟨_, ⟨(Module.Basis.ofEquivFun
        ((K.trans c.equivFun).trans (starLinearEquiv R))).reindexFinsetRange⟩⟩
    simp [LinearMap.coe_det, H, H']
  obtain ⟨s, ⟨b⟩⟩ := H
  -- Coordinatewise conjugation in the basis `b`, and the linear part `K ∘ K₀⁻¹` of `K`.
  let K₀ : M ≃ₗ⋆[R] M := (b.equivFun.trans (starLinearEquiv R)).trans b.equivFun.symm
  let L : M ≃ₗ[R] N := K₀.symm.trans K
  have hrepr (v : M) (i) : b.repr (K₀ v) i = star (b.repr v i) := by
    simp [K₀, Module.Basis.equivFun_symm_apply, Finsupp.single_apply]
  have hb (j) : K₀.symm (b j) = b j := by
    apply K₀.injective
    simp only [LinearEquiv.apply_symm_apply]
    refine b.ext_elem fun i ↦ ?_
    rw [hrepr]
    by_cases h : j = i <;> simp [h]
  have hsplit : (K : M →ₗ⋆[R] N) ∘ₛₗ A ∘ₛₗ (K.symm : N →ₗ⋆[R] M) =
      (L : M →ₗ[R] N) ∘ₗ ((K₀ : M →ₗ⋆[R] M) ∘ₛₗ
        A ∘ₛₗ (K₀.symm : M →ₗ⋆[R] M)) ∘ₗ
        (L.symm : N →ₗ[R] M) := by
    ext v
    simp [L]
  have hmat : LinearMap.toMatrix b b
      ((K₀ : M →ₗ⋆[R] M) ∘ₛₗ A ∘ₛₗ (K₀.symm : M →ₗ⋆[R] M)) =
        (LinearMap.toMatrix b b A).map star := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Matrix.map_apply]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.coe_toLinearMap, hb,
      hrepr]
  rw [hsplit, LinearMap.det_conj, ← LinearMap.det_toMatrix b, hmat, ← LinearMap.det_toMatrix b A,
    ← starRingEnd_apply]
  exact ((starRingEnd R).map_det _).symm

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
