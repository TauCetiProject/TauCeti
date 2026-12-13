/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Group.Torsion
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.LinearAlgebra.Charpoly.Aeval.Comp
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton

/-!
# Characteristic polynomials of algebra actions

Agreement of traces on an algebra gives agreement of the characteristic polynomials of each
operator: the unit tests the ranks and powers in the algebra test the power traces.

For a faithful action `ρ : E →ₐ[K] Module.End L V` of a `K`-algebra `E` on a finite-dimensional
vector space over a field extension `L` of `K`, an element `α` whose image has characteristic
polynomial `q ∈ K[X]` satisfies `q(α) = 0`, and `q` and the minimal polynomial of `α` have the
same irreducible factors, hence the same roots in any field extension of `K`.

## Main results

* `AlgHom.charpoly_apply_eq_of_trace_eq`: actions with equal traces have equal characteristic
  polynomials.
* `AlgHom.aeval_eq_zero_of_charpoly_eq_map`, `AlgHom.isIntegral_of_charpoly_eq_map`,
  `AlgHom.dvd_iff_dvd_minpoly_of_charpoly_eq_map` and
  `AlgHom.aeval_eq_zero_iff_aeval_minpoly_eq_zero_of_charpoly_eq_map`: for a faithful action, a
  rational characteristic polynomial kills the element and shares its irreducible factors and
  roots with the minimal polynomial.

## References

* J. S. Milne, *Abelian Varieties*, version 2.00 (2008), proof of Proposition 10.23.
-/

public section

namespace AlgHom

/-- Over a commutative ring without additive torsion, finite free actions with equal traces
have the same characteristic polynomial at every element of the algebra. -/
theorem charpoly_apply_eq_of_trace_eq {R A V W : Type*} [CommRing R]
    [IsAddTorsionFree R] [Semiring A] [Algebra R A]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    [AddCommGroup W] [Module R W] [Module.Free R W] [Module.Finite R W]
    (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W)
    (htrace : ∀ a, LinearMap.trace R V (ρ a) = LinearMap.trace R W (σ a)) (a : A) :
    (ρ a).charpoly = (σ a).charpoly := by
  nontriviality R
  have hrank : Module.finrank R V = Module.finrank R W := by
    apply IsAddTorsionFree.nsmul_left_injective (one_ne_zero : (1 : R) ≠ 0)
    simpa only [map_one, LinearMap.trace_one, nsmul_one] using htrace 1
  refine LinearMap.charpoly_eq_of_trace_pow_eq hrank fun n _ _ ↦ ?_
  simpa only [map_pow] using htrace (a ^ n)

section Minpoly

open Polynomial

variable {K L V E : Type*} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module L V]
  [Module K V] [IsScalarTower K L V] [FiniteDimensional L V] [Ring E] [Algebra K E]

/-- If a faithful representation `ρ : E →ₐ[K] Module.End L V` sends `α` to an endomorphism whose
characteristic polynomial is the image of `q ∈ K[X]`, then `q(α) = 0`. -/
theorem aeval_eq_zero_of_charpoly_eq_map (ρ : E →ₐ[K] Module.End L V)
    (hρ : Function.Injective ρ) {α : E} {q : K[X]}
    (hq : (ρ α).charpoly = q.map (algebraMap K L)) : aeval α q = 0 :=
  hρ <| by
    rw [map_zero, ← aeval_algHom_apply, ← aeval_map_algebraMap L, ← hq,
      LinearMap.aeval_self_charpoly]

/-- If a faithful representation `ρ : E →ₐ[K] Module.End L V` sends `α` to an endomorphism whose
characteristic polynomial has coefficients in `K`, then `α` is integral over `K`. -/
theorem isIntegral_of_charpoly_eq_map (ρ : E →ₐ[K] Module.End L V)
    (hρ : Function.Injective ρ) {α : E} {q : K[X]}
    (hq : (ρ α).charpoly = q.map (algebraMap K L)) : IsIntegral K α :=
  ⟨q, monic_map_iff.1 (hq ▸ (ρ α).charpoly_monic), by
    rw [← aeval_def, aeval_eq_zero_of_charpoly_eq_map ρ hρ hq]⟩

/-- Let `ρ : E →ₐ[K] Module.End L V` be a faithful representation of a `K`-algebra `E`, and let
`α ∈ E` be such that the characteristic polynomial of `ρ α` over `L` is the image of `q ∈ K[X]`.
Then `q` and the minimal polynomial of `α` over `K` have the same irreducible factors, which may
occur with different multiplicities. -/
theorem dvd_iff_dvd_minpoly_of_charpoly_eq_map (ρ : E →ₐ[K] Module.End L V)
    (hρ : Function.Injective ρ) {α : E} {q : K[X]}
    (hq : (ρ α).charpoly = q.map (algebraMap K L)) {r : K[X]} (hr : Irreducible r) :
    r ∣ q ↔ r ∣ minpoly K α := by
  have hmin : aeval (ρ α) ((minpoly K α).map (algebraMap K L)) = 0 := by
    rw [aeval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero]
  constructor
  · -- `χ(ρ α)` divides a power of the minimal polynomial, and `r` is prime
    intro h
    have hdvd := (ρ α).charpoly_dvd_pow_of_isNilpotent_aeval (hmin ▸ IsNilpotent.zero)
    rw [hq, ← Polynomial.map_pow, map_dvd_map'] at hdvd
    exact hr.prime.dvd_of_dvd_pow (h.trans hdvd)
  · -- if `r ∤ q`, then `r(ρ α)` is invertible, so the cofactor `s` of `r` in the minimal
    -- polynomial already kills `α`, which is impossible for degree reasons
    rintro ⟨s, hs⟩
    by_contra h
    have hcop : IsCoprime (ρ α).charpoly (r.map (algebraMap K L)) := by
      simpa [hq] using ((hr.coprime_iff_not_dvd).2 h).symm.map (mapRingHom (algebraMap K L))
    have hunit : IsUnit (aeval (ρ α) (r.map (algebraMap K L))) :=
      isUnit_aeval_of_isCoprime (LinearMap.aeval_self_charpoly _) hcop
    have hs0 : aeval α s = 0 := hρ <| by
      rw [map_zero, ← aeval_algHom_apply, ← aeval_map_algebraMap L, ← hunit.mul_right_eq_zero,
        ← map_mul, ← Polynomial.map_mul, ← hs, hmin]
    have hs_ne : s ≠ 0 := by
      rintro rfl
      exact minpoly.ne_zero (isIntegral_of_charpoly_eq_map ρ hρ hq) (by rw [hs, mul_zero])
    have hle := natDegree_le_of_dvd (minpoly.dvd K α hs0) hs_ne
    rw [hs, natDegree_mul hr.ne_zero hs_ne] at hle
    have := hr.natDegree_pos
    omega

/-- Let `ρ : E →ₐ[K] Module.End L V` be a faithful representation of a `K`-algebra `E`, and let
`α ∈ E` be such that the characteristic polynomial of `ρ α` over `L` is the image of `q ∈ K[X]`.
Then `q` and the minimal polynomial of `α` have the same roots in every field extension of `K`. -/
theorem aeval_eq_zero_iff_aeval_minpoly_eq_zero_of_charpoly_eq_map
    (ρ : E →ₐ[K] Module.End L V) (hρ : Function.Injective ρ) {α : E} {q : K[X]}
    (hq : (ρ α).charpoly = q.map (algebraMap K L)) {M : Type*} [Field M] [Algebra K M] (μ : M) :
    aeval μ q = 0 ↔ aeval μ (minpoly K α) = 0 := by
  rw [← minpoly.dvd_iff, ← minpoly.dvd_iff]
  by_cases hμ : IsIntegral K μ
  · exact dvd_iff_dvd_minpoly_of_charpoly_eq_map ρ hρ hq (minpoly.irreducible hμ)
  · -- otherwise `minpoly K μ = 0`, which divides neither side
    rw [minpoly.eq_zero hμ, zero_dvd_iff, zero_dvd_iff]
    exact iff_of_false (monic_map_iff.1 (hq ▸ (ρ α).charpoly_monic)).ne_zero
      (minpoly.ne_zero (isIntegral_of_charpoly_eq_map ρ hρ hq))

end Minpoly

end AlgHom
