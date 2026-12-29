/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.PowerSeries.Holonomic.Basic
import TauCeti.Algebra.Polynomial.Map.Basic
import TauCeti.Algebra.Polynomial.PseudoDivision
import TauCeti.RingTheory.Derivation.MapCoeffs
import TauCeti.RingTheory.PowerSeries.Algebraic.Basic
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Algebraic power series without branch points in `U` are holonomic on `U`

Let `f` be a power series that is a root of a polynomial `P (x, Y)`. Then `f` satisfies a linear
differential equation with polynomial coefficients. Its solutions are combinations of the roots of
`P (x, Y)`, and so may be ramified. If `P (x, Y)` splits into linear factors over the meromorphic
germs at every point of a set `U ⊆ ℂ`, then the equation has a full basis of meromorphic solutions
at every point of `U`: the series `f` is holonomic on `U`
(`PowerSeries.IsHolonomicOn.of_splits`). Splitting is a condition on points, so `U` may be any set,
and poles of the roots in `U` are allowed.

The polynomial `P` may have coefficients in an extension `L` of the field `k` that contains the
coefficients of `f`. The differential equation still has coefficients in `k`: the irreducible
equation of `f` over `k[x]` divides `P` over `L[x]`, so it splits where `P` does.

## The proof

Let `P` be irreducible of degree `d` in `Y`. It is separable, so for one polynomial `R` over `k(x)`
every root `g` of `P`, in any differential ring containing `k[x]`, satisfies `g' = R (g)`. Reducing
`i Yⁱ⁻¹ R` modulo `P` gives one linear system satisfied by the powers `1, g, …, g ^ (d - 1)` of
every root. If `P` splits over the germs at a point, then the powers of its `d` distinct roots there
form a Vandermonde matrix of solutions, which is invertible.

## Main results

* `PowerSeries.IsHolonomicOn.of_splits`: the criterion.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  38 (2025), 627–702, proof of Proposition 3.0.1, pp. 650–651, where the criterion is used for
  modular functions.
-/

public section

open Matrix Polynomial TauCeti TauCeti.meromorphicGerms

namespace PowerSeries

variable {k : Type*} [Field k] [Algebra k ℂ] {U : Set ℂ} {f : k⟦X⟧}

/-- The criterion for the irreducible equation of `f`. -/
private theorem IsHolonomicOn.of_irreducible {P : k[X][X]} (hP : Irreducible P)
    (hPf : Polynomial.aeval f P = 0) (h : ∀ α ∈ U, (P.map (ofPolynomial k α)).Splits) :
    IsHolonomicOn k U f := by
  classical
  have : CharZero k := (algebraMap k ℂ).charZero
  have hprim := hP.isPrimitive (natDegree_pos_of_aeval_root hP.ne_zero hPf
    (by simp [algebraMap_polynomial_powerSeries])).ne'
  have hsep : (P.map (algebraMap k[X] (FractionRing k[X]))).Separable :=
    (hprim.irreducible_iff_irreducible_map_fraction_map.mp hP).separable
  obtain ⟨a, b, r, hr, hab⟩ := Polynomial.isCoprime_map_algebraMap_iff.mp
    (by rwa [Polynomial.separable_def, Polynomial.derivative_map] at hsep)
  -- `r g' = R (g)` for every root `g` of `P`
  let R : k[X][X] := -(b * PolynomialModule.equivPolynomial (Polynomial.derivative'.mapCoeffs P))
  -- reduce `Y` and the derivatives of its powers modulo `P`
  obtain ⟨q, hq, M, hM⟩ := Polynomial.exists_forall_dvd_C_mul_sub_sum hP.ne_zero
    fun i : Option (Fin P.natDegree) ↦
      i.elim Polynomial.X fun i ↦ Polynomial.derivative (Polynomial.X ^ (i : ℕ)) * R
  have hPf' : P.eval₂ (algebraMap k[X] k⟦X⟧) f = 0 := by rwa [← Polynomial.aeval_def]
  refine .of_isSystemSolution (q := q * r) (b := q) (M := .of fun i ↦ M (some i))
    (y := .of fun i _ ↦ f ^ (i : ℕ)) (c := M none) (mul_ne_zero hq hr) hq ?_ (fun α hα ↦ ?_) ?_
  · exact Derivation.isSystemSolution_pow_of_dvd (g := fun _ : Unit ↦ f) (fun _ ↦ hPf')
      (fun _ ↦ Derivation.apply_mul_apply_eq_eval₂
        (fun p ↦ derivative_algebraMap_polynomial p) hab hPf') fun i ↦ hM (some i)
  · -- the germs at `α` contain `P.natDegree` distinct roots
    have hinj := ofPolynomial_injective (k := k) α
    have hnodup : (P.map (ofPolynomial k α)).roots.Nodup := by
      refine nodup_roots ?_
      rw [Polynomial.separable_def, Polynomial.derivative_map]
      exact Polynomial.isCoprime_map_of_mul_add_mul_eq_C ((map_ne_zero_iff _ hinj).mpr hr).isUnit
        hab
    have hcard : (P.map (ofPolynomial k α)).roots.toFinset.card = P.natDegree := by
      rw [Multiset.toFinset_card_of_nodup hnodup, ← (h α hα).natDegree_eq_card_roots,
        natDegree_map_eq_of_injective hinj]
    let e := (Finset.equivFinOfCardEq hcard).symm
    have hroot (t) : P.eval₂ (ofPolynomial k α) (e t : meromorphicGerms ℂ α) = 0 := by
      have := isRoot_of_mem_roots (Multiset.mem_toFinset.mp (e t).property)
      rwa [IsRoot, eval_map] at this
    refine ⟨_, Derivation.isSystemSolution_pow_of_dvd hroot (fun t ↦
      Derivation.apply_mul_apply_eq_eval₂ (fun p ↦ derivation_ofPolynomial p) hab (hroot t))
        fun i ↦ hM (some i), ?_⟩
    have hV : (Matrix.of fun (i : Fin P.natDegree) t ↦
        (e t : meromorphicGerms ℂ α) ^ (i : ℕ))ᵀ = vandermonde fun t ↦ (e t).val := by
      ext; simp [vandermonde_apply]
    rw [isUnit_iff_ne_zero, ← det_transpose, hV]
    exact det_vandermonde_ne_zero_iff.mpr (Subtype.val_injective.comp e.injective)
  · simpa [Algebra.smul_def, sub_eq_zero] using
      Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (hM none) hPf

/-- **Algebraic power series that are unramified over `U` are holonomic on `U`.** Let `f` be a power
series over a subfield `k` of `ℂ` that is a root of a nonzero polynomial `P` over `L[X]`, where
`L` is a field between `k` and `ℂ`. If `P` splits into linear factors over the meromorphic germs at
every point of `U`, then `f` is holonomic on `U` over `k`: it satisfies a linear differential
equation over `k[X]` with a full meromorphic solution basis at every point of `U`. -/
theorem IsHolonomicOn.of_splits {L : Type*} [Field L] [Algebra k L] [Algebra L ℂ]
    [IsScalarTower k L ℂ] {P : L[X][X]} (hP : P ≠ 0)
    (hPf : Polynomial.aeval (map (algebraMap k L) f) P = 0)
    (h : ∀ α ∈ U, (P.map (ofPolynomial L α)).Splits) : IsHolonomicOn k U f := by
  obtain ⟨Q, hQ, hQf, hQP⟩ := exists_irreducible_aeval_eq_zero_map_dvd hP hPf
  refine .of_irreducible hQ hQf fun α hα ↦ ?_
  have hcomp : (ofPolynomial L α).comp (Polynomial.mapRingHom (algebraMap k L)) =
      ofPolynomial k α :=
    RingHom.ext fun p ↦ ofPolynomial_map_algebraMap α p
  rw [← hcomp, ← Polynomial.map_map]
  exact (h α hα).of_dvd ((Polynomial.map_ne_zero_iff (ofPolynomial_injective α)).mpr hP)
    (Polynomial.map_dvd _ hQP)

end PowerSeries
