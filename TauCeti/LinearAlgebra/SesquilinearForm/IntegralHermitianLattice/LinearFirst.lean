/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.IntegralHermitianLattice.Invariants
import TauCeti.LinearAlgebra.SesquilinearForm.Basic

/-!
# Integral hermitian lattices in the linear-first convention

`TauCeti.IntegralHermitianLattice` uses a hermitian form `H` that is conjugate-linear in its first
argument. The special homomorphism pairing `h(x, y) = λ_Ē⁻¹ ∘ y^∨ ∘ λ_X ∘ x` of Li and Zhang is
instead linear in its first argument and conjugate-linear in its second. The two are exchanged by
swapping the arguments, `H(x, y) = h(y, x)` (Mathlib's `LinearMap.flip`), and an `R`-lattice `L`
for `h` is the integral hermitian lattice `L : IntegralHermitianLattice R h.flip`. This file
checks that the lattice invariants read off in the linear-first convention are those of `L`:

* `L` is integral for `h.flip` exactly when `h(L, L) ⊆ R` and `h(y, x) = conj h(x, y)`
  (`TauCeti.IntegralHermitianLattice.ofLinearFirst`), and the norms `h(x, x) = h.flip x x` agree;
* the dual `L^∨ = {x | h(x, L) ⊆ R}` of the linear-first convention is the dual of `L`
  (`TauCeti.IntegralHermitianLattice.mem_dual_iff_linearFirst`); testing `h(L, x) ⊆ R` instead is
  `TauCeti.IntegralHermitianLattice.mem_dual_iff` for `h.flip`. So both conventions have the same
  discriminant module `L^∨ / L`, hence the same fundamental invariants, valuation and type;
* the valuation is the valuation of the linear-first Gram determinant `det (h(bᵢ, bⱼ))` of any basis
  `b` of `L` (`TauCeti.IntegralHermitianLattice.valuation_eq_log_ordFrac_det_linearFirst`): this
  Gram matrix is the transpose of the conjugate-first one, which has the same determinant.

The representation counts of the two conventions are compared in
`TauCeti/LinearAlgebra/Matrix/Hermitian/LinearFirst.lean`, and the underlying spaces in
`TauCeti/LinearAlgebra/SesquilinearForm/SignedHermitianSpace/LinearFirst.lean`.

## References

* Chao Li and Wei Zhang, *Kudla–Rapoport cycles and derivatives of local densities*, J. Amer.
  Math. Soc. 35 (2022), §§1.7 and 2.2.
-/

public section

open Module

namespace TauCeti

namespace IntegralHermitianLattice

section CommRing

variable {K V : Type*} [CommRing K] [StarRing K] [AddCommGroup V] [Module K V] {R : Subring K}
  {h : V →ₗ[K] V →ₛₗ[starRingEnd K] K}

/-- The integral hermitian lattice with carrier `M` for the form `H(x, y) = h(y, x)`, built from a
form `h` that is linear in its first argument, hermitian in the sense `h(y, x) = conj h(x, y)`, and
`R`-valued on `M`. -/
def ofLinearFirst (M : Submodule R V) [M.IsFullLattice K] (hR : ∀ ⦃a : K⦄, a ∈ R → star a ∈ R)
    (hh : ∀ x y, h y x = star (h x y)) (hM : ∀ x ∈ M, ∀ y ∈ M, h x y ∈ R) :
    IntegralHermitianLattice R h.flip :=
  ofCarrier M hR (LinearMap.isSymm_iff_eq_star.2 hh) fun x hx y hy ↦ hM y hy x hx

/-- The lattice built from linear-first data on `M` has carrier `M`. -/
@[simp]
theorem carrier_ofLinearFirst (M : Submodule R V) [M.IsFullLattice K]
    (hR : ∀ ⦃a : K⦄, a ∈ R → star a ∈ R) (hh : ∀ x y, h y x = star (h x y))
    (hM : ∀ x ∈ M, ∀ y ∈ M, h x y ∈ R) : (ofLinearFirst M hR hh hM).carrier = M :=
  (rfl)

/-- **The dual in the linear-first convention.** A vector `x` lies in the dual of `L` exactly when
`h(x, y) ∈ R` for every `y ∈ L`, with `x` in the linear argument of `h`. -/
theorem mem_dual_iff_linearFirst (L : IntegralHermitianLattice R h.flip) {x : V} :
    x ∈ L.dual ↔ ∀ y ∈ L.carrier, h x y ∈ R := by
  simp only [mem_dual_iff_right, LinearMap.flip_apply]

end CommRing

section DiscreteValuationRing

variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V] {R : Subring K}
  [IsDiscreteValuationRing R] {h : V →ₗ[K] V →ₛₗ[starRingEnd K] K}

/-- **The valuation from the linear-first Gram matrix.** For a form `h` that is nondegenerate in
its first argument and an `R`-basis `b` of `L`, `val(L) = v(det (h(bᵢ, bⱼ)))`, where
`v = log ∘ Ring.ordFrac R` is the normalized valuation of `K`. -/
theorem valuation_eq_log_ordFrac_det_linearFirst [IsFractionRing R K]
    {L : IntegralHermitianLattice R h.flip} (hh : h.SeparatingLeft) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι R L.carrier) :
    (L.valuation : ℤ) =
      WithZero.log (Ring.ordFrac R (Matrix.of fun i j ↦ h (b i) (b j)).det) := by
  -- `h.flip` is nondegenerate in its first argument because it is hermitian.
  have hH : h.flip.SeparatingLeft := fun x hx ↦ hh x fun y ↦ by
    rw [← LinearMap.flip_apply h, ← L.isSymm.eq x y, hx y, map_zero]
  -- The linear-first Gram matrix is the transpose of the conjugate-first one.
  have hT : (Matrix.of fun i j ↦ h.flip (b i) (b j)).transpose =
      Matrix.of fun i j ↦ h (b i) (b j) := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, LinearMap.flip_apply]
  rw [valuation_eq_log_ordFrac_det hH b, ← Matrix.det_transpose, hT]

/-- In rank one both conventions give the single invariant `a` of `h(e, e) = π ^ a`: the lattice
`R e` with `h(e, e) = π ^ 3` has valuation `3` and type `1`, and its dual is `R (h(e, e))⁻¹ e`. -/
example (L : IntegralHermitianLattice R h.flip) {e : V} (hL : L.carrier = R ∙ e)
    (he : K ∙ e = ⊤) {ϖ : R} (hϖ : Irreducible ϖ) (hee : h e e = ((ϖ ^ 3 : R) : K)) :
    L.valuation = 3 ∧ L.type = 1 ∧ L.dual = R ∙ (h e e)⁻¹ • e := by
  have hee' : h.flip e e = ((1 * ϖ ^ 3 : R) : K) := by
    rw [LinearMap.flip_apply, hee, one_mul]
  have hinv := L.fundamentalInvariants_eq_singleton hL hϖ 1 3 hee'
  refine ⟨by rw [valuation_def, hinv]; rfl, by rw [type_def, hinv]; decide, ?_⟩
  rw [L.dual_eq_span_singleton hL he, LinearMap.flip_apply]
  rw [LinearMap.flip_apply, hee]
  exact_mod_cast pow_ne_zero 3 hϖ.ne_zero

end DiscreteValuationRing

end IntegralHermitianLattice

end TauCeti
