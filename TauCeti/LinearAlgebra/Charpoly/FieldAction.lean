/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.LinearAlgebra.Charpoly.Aeval.Comp
import TauCeti.LinearAlgebra.Charpoly.Trace

/-!
# Field actions whose characteristic polynomials have coefficients in the base field

Let `K ⊆ L` be fields, `V` a finite-dimensional `L`-vector space and `F` a finite separable field
extension of `K` acting `L`-linearly on `V` through a `K`-algebra map
`ρ : F →ₐ[K] Module.End L V`. Suppose that the characteristic polynomial over `L` of every
`ρ β` has its coefficients in `K`. Then `[F : K]` divides `dim_L V`, and every `ρ β` has the
characteristic polynomial of multiplication by `β` on `F`, raised to the power
`dim_L V / [F : K]` (`AlgHom.charpoly_eq_map_charpoly_lmul_pow`). Consequently
`trace (ρ β) = (dim_L V / [F : K]) • Tr_{F/K} β` and `det (ρ β) = N_{F/K}(β) ^ (dim_L V / [F : K])`.

The key input is `LinearMap.exists_charpoly_eq_map_pow_of_mem_lifts`: an endomorphism killed, up
to nilpotence, by an irreducible monic `p ∈ K[X]` and whose characteristic polynomial has
coefficients in `K` has characteristic polynomial a power of `p`. Over `L` itself `p` may split
into several factors, which a priori could occur with different multiplicities; rationality of
the characteristic polynomial forces them to occur equally often.

For a faithful action of an arbitrary `K`-algebra `E`, an element `α` whose image has
characteristic polynomial `q ∈ K[X]` satisfies `q(α) = 0`, and `q` and the minimal polynomial of
`α` have the same irreducible factors, hence the same roots in any field extension of `K`.

This is the linear algebra behind the trace and degree of an endomorphism of an abelian variety
lying in a subfield `F` of its rational endomorphism algebra: there `V` is the rational `ℓ`-adic
Tate module, `L = ℚ_ℓ` and `K = ℚ`. Without rationality of the characteristic polynomials the
conclusion fails: `ℚ(i)` acting on the one-dimensional `ℚ(i)`-vector space by multiplication has
`[ℚ(i) : ℚ] = 2`, which does not divide `1`. Separability of `F / K` is also needed: for a
purely inseparable `F / K` of degree `p²` and exponent one, every element `β` of `F` acting on
`V = F^p` has characteristic polynomial `X ^ p - β ^ p ∈ K[X]`, while `p²` does not divide `p`.

## Main results

* `AlgHom.aeval_eq_zero_of_charpoly_eq_map`, `AlgHom.dvd_iff_dvd_minpoly_of_charpoly_eq_map` and
  `AlgHom.aeval_eq_zero_iff_aeval_minpoly_eq_zero_of_charpoly_eq_map`: for a faithful action, a
  rational characteristic polynomial kills the element and shares its irreducible factors and
  roots with the minimal polynomial.
* `AlgHom.finrank_dvd_finrank_of_charpoly_mem_lifts`: `[F : K]` divides `dim_L V`.
* `AlgHom.charpoly_eq_map_charpoly_lmul_pow`: the characteristic polynomial of `ρ β` is that of
  multiplication by `β` on `F`, to the power `dim_L V / [F : K]`.
* `AlgHom.trace_eq_nsmul_algebraMap_trace` and `AlgHom.det_eq_algebraMap_norm_pow`: the trace
  and determinant of `ρ β` are `(dim_L V / [F : K]) • Tr_{F/K} β` and
  `N_{F/K}(β) ^ (dim_L V / [F : K])`.

## References

* J. S. Milne, *Abelian Varieties*, version 2.00 (2008), Proposition 10.23 and its proof.
-/

public section

open Polynomial Module

namespace AlgHom

variable {K L V : Type*} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module L V]
  [Module K V] [IsScalarTower K L V] [FiniteDimensional L V]

section Minpoly

variable {E : Type*} [Ring E] [Algebra K E]

/-- If a faithful representation `ρ : E →ₐ[K] Module.End L V` sends `α` to an endomorphism whose
characteristic polynomial is the image of `q ∈ K[X]`, then `q(α) = 0`; in particular `α` is
integral over `K`. -/
theorem aeval_eq_zero_of_charpoly_eq_map (ρ : E →ₐ[K] Module.End L V)
    (hρ : Function.Injective ρ) {α : E} {q : K[X]}
    (hq : (ρ α).charpoly = q.map (algebraMap K L)) : aeval α q = 0 :=
  hρ <| by
    rw [map_zero, ← aeval_algHom_apply, ← aeval_map_algebraMap L, ← hq,
      LinearMap.aeval_self_charpoly]

/-- Let `ρ : E →ₐ[K] Module.End L V` be a faithful representation of a `K`-algebra `E`, and let
`α ∈ E` be such that the characteristic polynomial of `ρ α` over `L` is the image of `q ∈ K[X]`.
Then `q` and the minimal polynomial of `α` over `K` have the same irreducible factors, which may
occur with different multiplicities. -/
theorem dvd_iff_dvd_minpoly_of_charpoly_eq_map (ρ : E →ₐ[K] Module.End L V)
    (hρ : Function.Injective ρ) {α : E} {q : K[X]}
    (hq : (ρ α).charpoly = q.map (algebraMap K L)) {r : K[X]} (hr : Irreducible r) :
    r ∣ q ↔ r ∣ minpoly K α := by
  have hqm : q.Monic := monic_map_iff.1 (hq ▸ (ρ α).charpoly_monic)
  have hint : IsIntegral K α :=
    ⟨q, hqm, by rw [← aeval_def, aeval_eq_zero_of_charpoly_eq_map ρ hρ hq]⟩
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
      exact minpoly.ne_zero hint (by rw [hs, mul_zero])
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
  have hq0 : q ≠ 0 := (monic_map_iff.1 (hq ▸ (ρ α).charpoly_monic)).ne_zero
  have hiff := fun r (hr : Irreducible r) ↦ dvd_iff_dvd_minpoly_of_charpoly_eq_map ρ hρ hq hr
  constructor
  · intro h
    have hμ : IsIntegral K μ := (show IsAlgebraic K μ from ⟨q, hq0, h⟩).isIntegral
    obtain ⟨t, ht⟩ := (hiff _ (minpoly.irreducible hμ)).1 (minpoly.dvd K μ h)
    rw [ht, map_mul, minpoly.aeval, zero_mul]
  · intro h
    have hint : IsIntegral K α := ⟨q, monic_map_iff.1 (hq ▸ (ρ α).charpoly_monic), by
      rw [← aeval_def, aeval_eq_zero_of_charpoly_eq_map ρ hρ hq]⟩
    have hμ : IsIntegral K μ :=
      (show IsAlgebraic K μ from ⟨_, minpoly.ne_zero hint, h⟩).isIntegral
    obtain ⟨t, ht⟩ := (hiff _ (minpoly.irreducible hμ)).2 (minpoly.dvd K μ h)
    rw [ht, map_mul, minpoly.aeval, zero_mul]

end Minpoly

section Field

variable {F : Type*} [Field F] [Algebra K F]

/-- For `β ∈ F`, the characteristic polynomial of `ρ β` is a power of the minimal polynomial of
`β`, to the power `k` with `k * deg (minpoly K β) = dim_L V`. -/
private theorem exists_charpoly_eq_map_minpoly_pow [FiniteDimensional K F]
    (ρ : F →ₐ[K] Module.End L V) (β : F) (hβ : (ρ β).charpoly ∈ lifts (algebraMap K L)) :
    ∃ k, (ρ β).charpoly = (minpoly K β).map (algebraMap K L) ^ k ∧
      k * (minpoly K β).natDegree = finrank L V := by
  have hint : IsIntegral K β := .of_finite K β
  refine (ρ β).exists_charpoly_eq_map_pow_of_mem_lifts (minpoly.irreducible hint)
    (minpoly.monic hint) ?_ hβ
  rw [aeval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero]
  exact IsNilpotent.zero

/-- Multiplication by `β ∈ F` on `F` has characteristic polynomial a power of the minimal
polynomial of `β`, to the power `k` with `k * deg (minpoly K β) = [F : K]`. -/
private theorem exists_charpoly_lmul_eq_minpoly_pow [FiniteDimensional K F] (β : F) :
    ∃ k, (Algebra.lmul K F β).charpoly = minpoly K β ^ k ∧
      k * (minpoly K β).natDegree = finrank K F := by
  simpa using exists_charpoly_eq_map_minpoly_pow (L := K) (Algebra.lmul K F) β
    (mem_lifts_of_surjective Function.surjective_id _)

/-- If `F / K` is finite separable and acts on a finite-dimensional `L`-vector space `V` through
`ρ : F →ₐ[K] Module.End L V` with characteristic polynomials over `K`, then `[F : K]` divides
`dim_L V`. -/
theorem finrank_dvd_finrank_of_charpoly_mem_lifts [FiniteDimensional K F]
    [Algebra.IsSeparable K F] (ρ : F →ₐ[K] Module.End L V)
    (hρ : ∀ β, (ρ β).charpoly ∈ lifts (algebraMap K L)) : finrank K F ∣ finrank L V := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K F
  obtain ⟨k, -, hk⟩ := exists_charpoly_eq_map_minpoly_pow ρ α (hρ α)
  rw [← IntermediateField.adjoin.finrank (.of_finite K α), hα,
    IntermediateField.finrank_top'] at hk
  exact ⟨k, by rw [← hk, mul_comm]⟩

/-- **Characteristic polynomials of a field action with coefficients in the base field.** Let
`F / K` be finite separable, acting on a finite-dimensional `L`-vector space `V` through
`ρ : F →ₐ[K] Module.End L V`, such that every `ρ β` has its characteristic polynomial in `K[X]`.
Then the characteristic polynomial of `ρ β` is that of multiplication by `β` on `F`, raised to the
power `dim_L V / [F : K]`. (Milne, *Abelian Varieties*, Proposition 10.23.) -/
theorem charpoly_eq_map_charpoly_lmul_pow [FiniteDimensional K F] [Algebra.IsSeparable K F]
    (ρ : F →ₐ[K] Module.End L V) (hρ : ∀ β, (ρ β).charpoly ∈ lifts (algebraMap K L)) (β : F) :
    (ρ β).charpoly =
      (Algebra.lmul K F β).charpoly.map (algebraMap K L) ^ (finrank L V / finrank K F) := by
  obtain ⟨m, hm⟩ := finrank_dvd_finrank_of_charpoly_mem_lifts ρ hρ
  obtain ⟨k, hk, hkd⟩ := exists_charpoly_eq_map_minpoly_pow ρ β (hρ β)
  obtain ⟨j, hj, hjd⟩ := exists_charpoly_lmul_eq_minpoly_pow (K := K) β
  have hd : 0 < (minpoly K β).natDegree := minpoly.natDegree_pos (.of_finite K β)
  have hf : 0 < finrank K F := finrank_pos
  -- comparing `k * d = dim V = [F : K] * m = j * d * m` gives `k = j * m`
  have hkjm : k = j * m := by
    refine Nat.eq_of_mul_eq_mul_right hd ?_
    rw [hkd, hm, ← hjd]
    ring
  rw [hk, hj, hm, Nat.mul_div_cancel_left _ hf, hkjm, Polynomial.map_pow, pow_mul]

/-- With the hypotheses of `AlgHom.charpoly_eq_map_charpoly_lmul_pow`, the trace of `ρ β` is
`(dim_L V / [F : K]) • Tr_{F/K} β`. -/
theorem trace_eq_nsmul_algebraMap_trace [FiniteDimensional K F] [Algebra.IsSeparable K F]
    (ρ : F →ₐ[K] Module.End L V) (hρ : ∀ β, (ρ β).charpoly ∈ lifts (algebraMap K L)) (β : F) :
    LinearMap.trace L V (ρ β) =
      (finrank L V / finrank K F) • algebraMap K L (Algebra.trace K F β) := by
  rw [LinearMap.trace_eq_neg_charpoly_nextCoeff, charpoly_eq_map_charpoly_lmul_pow ρ hρ,
    ((LinearMap.charpoly_monic _).map _).nextCoeff_pow, nextCoeff_map (algebraMap K L).injective,
    Algebra.trace_apply, LinearMap.trace_eq_neg_charpoly_nextCoeff, map_neg, smul_neg]

/-- With the hypotheses of `AlgHom.charpoly_eq_map_charpoly_lmul_pow`, the determinant of `ρ β`
is `N_{F/K}(β) ^ (dim_L V / [F : K])`. -/
theorem det_eq_algebraMap_norm_pow [FiniteDimensional K F] [Algebra.IsSeparable K F]
    (ρ : F →ₐ[K] Module.End L V) (hρ : ∀ β, (ρ β).charpoly ∈ lifts (algebraMap K L)) (β : F) :
    LinearMap.det (ρ β) = algebraMap K L (Algebra.norm K β) ^ (finrank L V / finrank K F) := by
  obtain ⟨m, hm⟩ := finrank_dvd_finrank_of_charpoly_mem_lifts ρ hρ
  have hf : 0 < finrank K F := finrank_pos
  rw [LinearMap.det_eq_sign_charpoly_coeff, charpoly_eq_map_charpoly_lmul_pow ρ hρ,
    coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, coeff_map, Algebra.norm_apply,
    LinearMap.det_eq_sign_charpoly_coeff, map_mul, map_pow, map_neg, map_one, mul_pow, hm,
    Nat.mul_div_cancel_left _ hf, pow_mul]

end Field

end AlgHom
