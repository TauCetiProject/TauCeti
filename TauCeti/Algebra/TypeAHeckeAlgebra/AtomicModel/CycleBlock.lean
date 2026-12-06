/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.Block
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Ram
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Regular

/-!
# Atomic traces of the cycle-block elements on positive letters

Let `ι` be a finite linearly ordered alphabet of positive letters with weights `p : ι → R`, and
let `atomicTrace (fun _ ↦ True) q p n` be the atomic trace `x ↦ tr (ρ(x) * D)` on the Hecke algebra
on `n` strands, where `ρ` is the signed checked representation on the word space
`(Fin n → ι) →₀ R` and `D` is the product density of the weights. With `Q = q ^ 2`, its values on
the cycle words `ζₘ` and on the cycle-block elements `ζ_μ` are Ram's deformed power sums `q_m` and
their products `q_μ` (`TauCeti.ramPsum`, `TauCeti.ramPsumPart`), evaluated at the weights:

`tr (ζₘ) = q_m(p)` for `m > 0`, and `tr (ζ_μ) = q_μ(p)` for every partition `μ`.

This is the computation of the character of the tensor space in Ram's proof of the Frobenius
formula for the characters of the Hecke algebras. The first identity compares two generating
functions. The cycle-trace generating identity
(`TauCeti.TypeAHeckeAlgebra.atomicTrace_cycleWord_generating_function`) and the generating
function of the `q_m` (`TauCeti.ramPsum_generating_function`) say that
`1 + (Q - 1) ∑ tr (ζₘ) tᵐ` and `1 + (Q - 1) ∑ q_m(p) tᵐ` are both `∏ₐ (1 - pₐ t) / (1 - Q pₐ t)`.
This identifies `(Q - 1) tr (ζₘ)` with `(Q - 1) q_m(p)`. At the universal Laurent parameter `u`
the factor `u ^ 2 - 1` is regular and cancels, and specializing `u` to `q` gives the identity over
every commutative ring and at every unit parameter, `Q = 1` included. The second identity follows
because the atomic trace is multiplicative on disjoint blocks of strands
(`TauCeti.TypeAHeckeAlgebra.atomicTrace_castAdd_mul_natAdd`).

## Main results

* `TauCeti.TypeAHeckeAlgebra.atomicTrace_cycleWord_eq_aeval_ramPsum`: `tr (ζₘ) = q_m(p)`.
* `TauCeti.TypeAHeckeAlgebra.atomicTrace_cycleBlock_eq_aeval_ramPsumPart`: `tr (ζ_μ) = q_μ(p)`.

## References

* A. Ram, *A Frobenius formula for the characters of the Hecke algebras*, Invent. Math. 106
  (1991), 461–488, Theorem 4.13 and its proof.
-/

public section

open Finset

namespace TauCeti.TypeAHeckeAlgebra

variable {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι] [Fintype ι]

open PowerSeries in
/-- If `q ^ 2 - 1` is left-regular, the atomic trace of `ζₘ`, `m ≠ 0`, on an alphabet of positive
letters is `q_m` at the weights. -/
private theorem atomicTrace_cycleWord_eq_aeval_ramPsum_of_regular (q : Rˣ)
    (hq : IsLeftRegular ((q : R) ^ 2 - 1)) (p : ι → R) {m : ℕ} (hm : m ≠ 0) :
    atomicTrace (fun _ ↦ True) q p m (cycleWord q m) =
      MvPolynomial.aeval p (ramPsum ι R ((q : R) ^ 2) m) := by
  have hgen := atomicTrace_cycleWord_generating_function (fun _ : ι ↦ True) q p
  simp only [↓reduceIte] at hgen
  -- The generating function of the `q_m`, evaluated at the weights, has the same denominator and
  -- the same numerator.
  have hram := congrArg (PowerSeries.map (MvPolynomial.aeval p).toRingHom)
    (ramPsum_generating_function (σ := ι) (R := R) ((q : R) ^ 2))
  simp only [map_mul, map_add, map_one, map_prod, map_sub, PowerSeries.map_C, PowerSeries.map_X,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply] at hram
  simp only [map_mul] at hgen
  have hunit : IsUnit (∏ a : ι, (1 - C ((q : R) ^ 2) * C (p a) * X)) :=
    isUnit_iff_constantCoeff.2 (by simp [map_prod])
  have hcoeff := congrArg (coeff m) (hunit.mul_left_injective (hgen.trans hram.symm))
  simp only [coeff_mk, hm, ↓reduceIte, map_add, map_sub, sub_mul, one_mul, coeff_one, coeff_C_mul,
    PowerSeries.coeff_map, RingHom.coe_coe] at hcoeff
  exact hq (by linear_combination hcoeff)

/-- **The atomic trace of a cycle word on positive letters is Ram's deformed power sum.** Over any
commutative ring and for any unit `q`, the atomic trace of `ζₘ`, `m ≠ 0`, on an alphabet of
positive letters with weights `p` is `q_m(p)` for `Q = q ^ 2`. -/
theorem atomicTrace_cycleWord_eq_aeval_ramPsum (q : Rˣ) (p : ι → R) {m : ℕ} (hm : m ≠ 0) :
    atomicTrace (fun _ ↦ True) q p m (cycleWord q m) =
      MvPolynomial.aeval p (ramPsum ι R ((q : R) ^ 2) m) := by
  let u := LaurentPolynomial.genericUnit R
  let f := LaurentPolynomial.eval₂ (RingHom.id R) q
  have hu : Units.map f.toMonoidHom u = q := by
    apply Units.ext
    simp [f, u, LaurentPolynomial.eval₂_T]
  have hreg : IsLeftRegular ((u : LaurentPolynomial R) ^ 2 - 1) := by
    have h := (LaurentPolynomial.isRegular_toLaurent_of_isUnit_leadingCoeff
      (p := Polynomial.X ^ 2 - (1 : Polynomial R)) (by
        rw [Polynomial.monic_X_pow_sub_one (by decide)]
        exact isUnit_one)).left
    simpa [u, map_sub, Polynomial.toLaurent_X_pow] using h
  -- Evaluating at the constant weights and then specializing `u` to `q` is evaluating at `p` after
  -- specializing the coefficients.
  have hf (x : MvPolynomial ι (LaurentPolynomial R)) :
      f (MvPolynomial.aeval (fun a ↦ LaurentPolynomial.C (p a)) x) =
        MvPolynomial.aeval p (MvPolynomial.map f x) := by
    induction x using MvPolynomial.induction_on with
    | C r => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | mul_X x i hx =>
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.map_X, hx]
      simp [f, LaurentPolynomial.eval₂_C]
  have h := congrArg f (atomicTrace_cycleWord_eq_aeval_ramPsum_of_regular u hreg
    (fun a ↦ LaurentPolynomial.C (p a)) hm)
  rw [map_atomicTrace_cycleWord, hu, hf, map_ramPsum] at h
  simpa [f, u, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_C] using h

/-- **The atomic trace of a cycle-block element on positive letters is a product of Ram's
deformed power sums.** Over any commutative ring and for any unit `q`, the atomic trace on an
alphabet of positive letters with weights `p` of the element `ζ_μ` of a partition `μ` of `n`,
viewed in the Hecke algebra on `n` strands, is `q_μ(p)` for `Q = q ^ 2`. -/
theorem atomicTrace_cycleBlock_eq_aeval_ramPsumPart (q : Rˣ) (p : ι → R) {n : ℕ}
    (μ : n.Partition) :
    atomicTrace (fun _ ↦ True) q p n ((stageEquiv R q n).symm
        ⟨InfiniteTypeAHeckeAlgebra.cycleBlock q μ,
          InfiniteTypeAHeckeAlgebra.cycleBlock_mem_stage μ⟩) =
      MvPolynomial.aeval p (ramPsumPart ι R ((q : R) ^ 2) μ) := by
  rw [apply_stageEquiv_symm_cycleBlock (fun _ _ ↦ atomicTrace_castAdd_mul_natAdd _ q p),
    atomicTrace_one, pow_zero, one_mul, ramPsumPart_def, map_multiset_prod, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun m hm ↦
    atomicTrace_cycleWord_eq_aeval_ramPsum q p (μ.parts_pos hm).ne')

end TauCeti.TypeAHeckeAlgebra
