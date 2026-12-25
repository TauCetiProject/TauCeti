/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArtinRepresentation.LocalPolynomial.Basic
public import TauCeti.NumberTheory.ArtinRepresentation.Operations
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.LinearAlgebra.Charpoly.Dual
import TauCeti.LinearAlgebra.Charpoly.Semiconj
import TauCeti.LinearAlgebra.End.FiniteOrder
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.Invariants.FiniteImage

/-!
# Local polynomials of direct sums and contragredients

The Artin local polynomial `det(1 - T Φ | Vᴵ)` at a finite place is multiplicative on direct
sums, and the local polynomial of the contragredient is its complex conjugate: the polynomial
whose coefficients are the complex conjugates of those of the local polynomial. These are the
local forms of the additivity of Artin L-functions and of the relation between the L-functions
of `ρ` and of its contragredient `ρ^∨` that enters the functional equation.

For a direct sum the inertia invariants are the product of the inertia invariants, and Frobenius
acts on them componentwise.

For the contragredient, inertia acts through finitely many operators, so restriction identifies
the inertia-invariant functionals with the functionals on the inertia invariants
(`Representation.bijective_dualRestrict_comp_subtype_invariants_dual`). Under this identification
Frobenius on the contragredient becomes the transpose of the inverse Frobenius operator. That
operator has finite order, and the characteristic polynomial of the inverse of such an operator
is the complex conjugate of its characteristic polynomial
(`Module.End.map_conj_charpoly_eq_charpoly_pow_sub_one`).

## Main results

* `TauCeti.ArtinRep.inertiaInvariants_prod`: the inertia invariants of a direct sum.
* `TauCeti.ArtinRep.charpoly_frobeniusOnInertiaInvariants_prod`,
  `TauCeti.ArtinRep.localPolynomial_prod`: Frobenius on the inertia invariants of a direct sum, and
  the local polynomial of a direct sum is the product of the local polynomials.
* `TauCeti.ArtinRep.charpoly_frobeniusOnInertiaInvariants_dual`,
  `TauCeti.ArtinRep.localPolynomial_dual`: Frobenius on the inertia invariants of the
  contragredient, and the local polynomial of the contragredient is the complex conjugate of the
  local polynomial.

## References

* J. W. Cogdell, *On Artin L-functions*, p. 12 (local factors and their properties).
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §10.
-/

public section

noncomputable section

open NumberField IsDedekindDomain Polynomial TauCeti.GaloisRep

namespace TauCeti.ArtinRep

variable {F : Type*} [Field F] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

local notation "O" => integralClosure (𝓞 F) (AlgebraicClosure F)

/-! ### Direct sums -/

/-- **The inertia invariants of a direct sum are the product of the inertia invariants.** -/
@[simp]
theorem inertiaInvariants_prod (ρ : ArtinRep F V) (τ : ArtinRep F W) (Q : Ideal O) :
    (ρ.prod τ).inertiaInvariants Q = (ρ.inertiaInvariants Q).prod (τ.inertiaInvariants Q) := by
  ext x
  simp [mem_inertiaInvariants_iff, Prod.ext_iff, forall_and]

/-- Frobenius on the inertia invariants of a direct sum has characteristic polynomial the product
of those on the inertia invariants of the summands. -/
@[simp]
theorem charpoly_frobeniusOnInertiaInvariants_prod (ρ : ArtinRep F V) (τ : ArtinRep F W)
    {Q : Ideal O} [Q.IsPrime] {σ : Field.absoluteGaloisGroup F}
    (hσ : IsArithFrobAtIntegralPrime σ Q) :
    ((ρ.prod τ).frobeniusOnInertiaInvariants hσ).charpoly =
      (ρ.frobeniusOnInertiaInvariants hσ).charpoly *
        (τ.frobeniusOnInertiaInvariants hσ).charpoly := by
  rw [← LinearMap.charpoly_prodMap]
  refine LinearEquiv.charpoly_eq_of_semiconj
    ((LinearEquiv.ofEq _ _ (inertiaInvariants_prod ρ τ Q)).trans (Submodule.prodEquiv _ _))
    fun x ↦ ?_
  ext <;> simp [Submodule.prodEquiv]

/-! ### Contragredients -/

/-- Inertia acts through finitely many operators, since `ρ` has finite image. -/
private theorem isUnit_ncard_range_inertia (ρ : ArtinRep F V) (Q : Ideal O) :
    IsUnit ((Set.range ((ρ.toRepresentation.comp (decompositionGroup F Q).subtype).comp
      (Q.inertia (decompositionGroup F Q)).subtype)).ncard : ℂ) := by
  have hfin : (Set.range ((ρ.toRepresentation.comp (decompositionGroup F Q).subtype).comp
      (Q.inertia (decompositionGroup F Q)).subtype)).Finite :=
    (ρ.finite_set_range.image fun A : V →L[ℂ] V ↦ (A : V →ₗ[ℂ] V)).subset <| by
      rintro _ ⟨s, rfl⟩
      exact ⟨_, Set.mem_range_self _, (toRepresentation_apply_eq_coe ρ _).symm⟩
  exact (Nat.cast_ne_zero.mpr (Set.ncard_ne_zero_of_mem (Set.mem_range_self 1) hfin)).isUnit

/-- In finite dimension continuous functionals are algebraic functionals, and those invariant under
inertia for the contragredient are those invariant under inertia for `Representation.dual`. -/
private theorem map_inertiaInvariants_dual (ρ : ArtinRep F V) (Q : Ideal O) :
    (ρ.dual.inertiaInvariants Q).map
        ((LinearMap.toContinuousLinearMap.symm : StrongDual ℂ V ≃ₗ[ℂ] Module.Dual ℂ V) :
          StrongDual ℂ V →ₗ[ℂ] Module.Dual ℂ V) =
      (Representation.dual ((ρ.toRepresentation.comp (decompositionGroup F Q).subtype).comp
        (Q.inertia (decompositionGroup F Q)).subtype)).invariants := by
  ext ψ
  rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, mem_inertiaInvariants_iff,
    TauCeti.Representation.mem_invariants_dual_iff]
  -- Both sides say that precomposition with inertia does not change `ψ`.
  have key (s : Field.absoluteGaloisGroup F) :
      ρ.dual.toRepresentation s (LinearMap.toContinuousLinearMap ψ) =
          LinearMap.toContinuousLinearMap ψ ↔ ∀ u, ψ (ρ s⁻¹ u) = ψ u := by
    rw [ContinuousLinearMap.ext_iff]
    simp
  refine ⟨fun h g u ↦ ?_, fun h s hs ↦ (key s).2 fun u ↦ ?_⟩
  · simpa [toRepresentation_apply] using (key _).1 (h _ (inv_mem (g.property : _))) u
  · simpa [toRepresentation_apply] using
      h ⟨⟨s⁻¹, Q.inertia_le_stabilizer (inv_mem hs)⟩, inv_mem hs⟩ u

/-- **The inertia invariants of the contragredient are the dual of the inertia invariants**:
restricting an inertia-invariant functional to `Vᴵ` identifies the inertia invariants of
`ρ.dual` with `Module.Dual ℂ Vᴵ`. Inertia acts through finitely many operators, so averaging over
them extends every functional on `Vᴵ` to an invariant one. -/
def dualInertiaInvariantsEquiv (ρ : ArtinRep F V) (Q : Ideal O) :
    ρ.dual.inertiaInvariants Q ≃ₗ[ℂ] Module.Dual ℂ (ρ.inertiaInvariants Q) :=
  (LinearMap.toContinuousLinearMap.symm.ofSubmodules _ _ (map_inertiaInvariants_dual ρ Q)).trans
    ((LinearEquiv.ofBijective _
      (Representation.bijective_dualRestrict_comp_subtype_invariants_dual _
        (isUnit_ncard_range_inertia ρ Q))).trans
      (LinearEquiv.ofEq _ _ (inertiaInvariants_def ρ Q)).dualMap)

/-- `TauCeti.ArtinRep.dualInertiaInvariantsEquiv` restricts a functional to the inertia
invariants. -/
@[simp]
theorem dualInertiaInvariantsEquiv_apply_apply (ρ : ArtinRep F V) (Q : Ideal O)
    (f : ρ.dual.inertiaInvariants Q) (x : ρ.inertiaInvariants Q) :
    ρ.dualInertiaInvariantsEquiv Q f x = (f : StrongDual ℂ V) x := by
  simp [dualInertiaInvariantsEquiv, Submodule.dualRestrict_apply]

/-- Frobenius on the inertia invariants of the contragredient has characteristic polynomial the
complex conjugate of that on the inertia invariants of `ρ`. -/
@[simp]
theorem charpoly_frobeniusOnInertiaInvariants_dual (ρ : ArtinRep F V) {Q : Ideal O} [Q.IsPrime]
    {σ : Field.absoluteGaloisGroup F} (hσ : IsArithFrobAtIntegralPrime σ Q) :
    (ρ.dual.frobeniusOnInertiaInvariants hσ).charpoly =
      (ρ.frobeniusOnInertiaInvariants hσ).charpoly.map (starRingEnd ℂ) := by
  obtain ⟨n, hn, hpow⟩ :=
    isOfFinOrder_iff_pow_eq_one.mp (ρ.isOfFinOrder_frobeniusOnInertiaInvariants hσ)
  rw [Module.End.map_conj_charpoly_eq_charpoly_pow_sub_one hn.ne' hpow,
    ← LinearMap.charpoly_dualMap (ρ.frobeniusOnInertiaInvariants hσ ^ (n - 1))]
  -- Restricted to `Vᴵ`, Frobenius on `ρ.dual` is the transpose of `σ⁻¹`, acting as `σ ^ (n - 1)`.
  refine LinearEquiv.charpoly_eq_of_semiconj (ρ.dualInertiaInvariantsEquiv Q)
    fun f ↦ LinearMap.ext fun x ↦ ?_
  have hx : ρ.toRepresentation (σ ^ n) x = x := by
    rw [← coe_frobeniusOnInertiaInvariants_pow_apply ρ hσ n x, hpow, one_apply_eq_self]
  have hinv : σ⁻¹ * σ ^ n = σ ^ (n - 1) := by
    rw [inv_mul_eq_iff_eq_mul, ← pow_succ', Nat.sub_add_cancel hn]
  rw [LinearMap.dualMap_apply, dualInertiaInvariantsEquiv_apply_apply,
    dualInertiaInvariantsEquiv_apply_apply, coe_frobeniusOnInertiaInvariants_apply,
    coe_frobeniusOnInertiaInvariants_pow_apply ρ hσ (n - 1) x, ← hinv, map_mul,
    mul_apply_eq_comp, hx, toRepresentation_apply, toRepresentation_apply, dual_apply_apply]

/-! ### Local polynomials -/

variable [NumberField F]

/-- **The local polynomial of a direct sum is the product of the local polynomials.** -/
@[simp]
theorem localPolynomial_prod (ρ : ArtinRep F V) (τ : ArtinRep F W)
    (v : HeightOneSpectrum (𝓞 F)) :
    (ρ.prod τ).localPolynomial v = ρ.localPolynomial v * τ.localPolynomial v := by
  obtain ⟨Q, hQ, hv, σ, hσ⟩ := exists_prime_and_isArithFrobAtIntegralPrime v.asIdeal
  have : Q.IsPrime := hQ
  rw [localPolynomial_eq_reverse_charpoly _ v hv hσ, localPolynomial_eq_reverse_charpoly _ v hv hσ,
    localPolynomial_eq_reverse_charpoly _ v hv hσ, charpoly_frobeniusOnInertiaInvariants_prod,
    reverse_mul_of_domain]

/-- **The local polynomial of the contragredient is the complex conjugate of the local
polynomial**: its coefficients are the complex conjugates of those of `ρ.localPolynomial v`. -/
@[simp]
theorem localPolynomial_dual (ρ : ArtinRep F V) (v : HeightOneSpectrum (𝓞 F)) :
    ρ.dual.localPolynomial v = (ρ.localPolynomial v).map (starRingEnd ℂ) := by
  obtain ⟨Q, hQ, hv, σ, hσ⟩ := exists_prime_and_isArithFrobAtIntegralPrime v.asIdeal
  have : Q.IsPrime := hQ
  rw [localPolynomial_eq_reverse_charpoly _ v hv hσ, localPolynomial_eq_reverse_charpoly _ v hv hσ,
    charpoly_frobeniusOnInertiaInvariants_dual,
    reverse_map_of_isUnit_leadingCoeff (by
      rw [(LinearMap.charpoly_monic (ρ.frobeniusOnInertiaInvariants hσ)).leadingCoeff]
      exact isUnit_one)]

end TauCeti.ArtinRep
