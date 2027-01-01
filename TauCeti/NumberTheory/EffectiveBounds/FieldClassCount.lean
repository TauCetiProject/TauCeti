/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.JacobianOpen
public import TauCeti.RingTheory.MvPolynomial.CoefficientBox
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.RingTheory.Ideal.Quotient.FieldQuotients
import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.NonsingularZeros

/-!
# Counting the fields presented by bounded square systems

A square system `E` of polynomials over a field `k`, with equations and variables indexed by `σ`,
presents every field `K` onto which its Jacobian-open algebra `TauCeti.JacobianOpenAlgebra E`
(the quotient `k[X] ⧸ (E i)` with the Jacobian determinant inverted) maps surjectively. This is
how a number field is a factor of one of Couveignes's small models.

If every equation has total degree at most `d`, a family of pairwise nonisomorphic fields
presented by systems from a finite set `S` is finite, of size at most `|S| * d ^ |σ|`
(`TauCeti.JacobianOpenAlgebra.finite_and_natCard_le_ncard_mul_pow`). Indeed the fields presented by
one system are quotients of its Jacobian-open algebra with pairwise distinct kernels, so they give
distinct points of that algebra over an algebraic closure of `k`
(`TauCeti.exists_injective_algHom_of_pairwise_not_nonempty_algEquiv`). These points are the
nonsingular zeros of the system, and there are at most `d ^ |σ|` of them
(`TauCeti.JacobianOpenAlgebra.finite_algHom_and_natCard_le_pow`), even though the zero locus
may have components of positive dimension.

For integer systems in the coefficient box of total degree at most `d` and coefficients of
absolute value at most `C`, which has `(2C + 1) ^ (|σ| M)` elements with
`M = (d + |σ| choose |σ|)`, this gives Couveignes's bound `(2C + 1) ^ (|σ| M) * d ^ |σ|` on the
number of pairwise nonisomorphic fields presented by systems of the box
(`TauCeti.JacobianOpenAlgebra.finite_and_natCard_le_two_mul_add_one_pow_mul_pow`). A system may
present several nonisomorphic fields, such as `ℚ(√2)` and `ℚ(√3)` for `(X² - 2)(X² - 3)`, and
several systems may present the same field; the count bounds isomorphism classes, each counted
once.

## Main results

* `TauCeti.JacobianOpenAlgebra.finite_and_natCard_le_ncard_mul_pow`: pairwise nonisomorphic fields
  presented by systems of total degree at most `d` from a finite set `S` are at most
  `|S| * d ^ |σ|`.
* `TauCeti.JacobianOpenAlgebra.finite_and_natCard_le_two_mul_add_one_pow_mul_pow`: pairwise
  nonisomorphic fields presented by integer systems of the coefficient box are at most
  `(2C + 1) ^ (|σ| M) * d ^ |σ|`.

## References

* J.-M. Couveignes, *Enumerating number fields*, Ann. of Math. 192 (2020), 487–497, §4, p. 496,
  for the count of the fields presented by the systems of a coefficient box.
-/

public section

open MvPolynomial

namespace TauCeti.JacobianOpenAlgebra

variable {k σ : Type*} [Field k] [Fintype σ] [DecidableEq σ]

/-- **Pairwise nonisomorphic fields presented by one bounded system.** A family of pairwise
nonisomorphic fields, each a quotient of the Jacobian-open algebra of the same square system `E`
of equations of total degree at most `d`, is finite with at most `d ^ card σ` members. -/
private theorem finite_and_natCard_le_pow {E : σ → MvPolynomial σ k} {d : ℕ}
    (hE : ∀ i, (E i).totalDegree ≤ d) {ι : Type*} {K : ι → Type*} [∀ i, Field (K i)]
    [∀ i, Algebra k (K i)] (hK : Pairwise fun i j ↦ ¬Nonempty (K i ≃ₐ[k] K j))
    (h : ∀ i, ∃ φ : JacobianOpenAlgebra E →ₐ[k] K i, Function.Surjective φ) :
    Finite ι ∧ Nat.card ι ≤ d ^ Fintype.card σ := by
  -- Each `K i` is a quotient of a finite-dimensional algebra, hence algebraic over `k`.
  have (i : ι) : Algebra.IsAlgebraic k (K i) := by
    obtain ⟨φ, hφ⟩ := h i
    have := Algebra.IsIntegral.of_surjective φ hφ
    infer_instance
  obtain ⟨χ, hχ⟩ :=
    exists_injective_algHom_of_pairwise_not_nonempty_algEquiv k (AlgebraicClosure k) hK h
  obtain ⟨hfin, hcard⟩ := finite_algHom_and_natCard_le_pow (AlgebraicClosure k) hE
  exact ⟨Finite.of_injective χ hχ, (Nat.card_le_card_of_injective χ hχ).trans hcard⟩

/-- **Counting the fields presented by bounded systems.** Let `S` be a finite set of square
systems over a field `k`, with equations of total degree at most `d`. A family of pairwise
nonisomorphic fields over `k`, each a quotient of the Jacobian-open algebra of some system in `S`,
is finite with at most `|S| * d ^ card σ` members. -/
theorem finite_and_natCard_le_ncard_mul_pow {S : Set (σ → MvPolynomial σ k)} (hS : S.Finite)
    {d : ℕ} (hd : ∀ E ∈ S, ∀ i, (E i).totalDegree ≤ d) {ι : Type*} {K : ι → Type*}
    [∀ i, Field (K i)] [∀ i, Algebra k (K i)] (hK : Pairwise fun i j ↦ ¬Nonempty (K i ≃ₐ[k] K j))
    (h : ∀ i, ∃ E ∈ S, ∃ φ : JacobianOpenAlgebra E →ₐ[k] K i, Function.Surjective φ) :
    Finite ι ∧ Nat.card ι ≤ S.ncard * d ^ Fintype.card σ := by
  have := hS.fintype
  choose e he hφ using h
  -- Count the members of the family along the fibres of `i ↦ e i`, one system at a time.
  let f : ι → S := fun i ↦ ⟨e i, he i⟩
  have hfib (E : S) : Finite {i // f i = E} ∧ Nat.card {i // f i = E} ≤ d ^ Fintype.card σ :=
    finite_and_natCard_le_pow (hd E E.property) (fun i j hij ↦ hK (Subtype.val_injective.ne hij))
      fun i ↦ congrArg Subtype.val i.property ▸ hφ i
  have (E : S) := (hfib E).1
  have hsig := Equiv.sigmaFiberEquiv f
  refine ⟨Finite.of_equiv _ hsig, ?_⟩
  rw [← Nat.card_congr hsig, Nat.card_sigma]
  calc ∑ E, Nat.card {i // f i = E} ≤ ∑ _E : S, d ^ Fintype.card σ :=
        Finset.sum_le_sum fun E _ ↦ (hfib E).2
    _ = S.ncard * d ^ Fintype.card σ := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
          Nat.card_coe_set_eq]

/-- **Couveignes's count of the fields presented by a coefficient box.** A family of pairwise
nonisomorphic fields over a field `k`, each a quotient of the Jacobian-open algebra over `k` of an
integer square system in `card σ` variables with equations of total degree at most `d` and
coefficients of absolute value at most `C`, is finite with at most
`(2C + 1) ^ (card σ * M) * d ^ card σ` members, where `M = (d + card σ choose card σ)` is the
number of monomials of total degree at most `d`. -/
theorem finite_and_natCard_le_two_mul_add_one_pow_mul_pow {d C : ℕ} {ι : Type*} {K : ι → Type*}
    [∀ i, Field (K i)] [∀ i, Algebra k (K i)] (hK : Pairwise fun i j ↦ ¬Nonempty (K i ≃ₐ[k] K j))
    (h : ∀ i, ∃ E ∈ TauCeti.MvPolynomial.coefficientBox σ σ d C,
      ∃ φ : JacobianOpenAlgebra (fun j ↦ (E j).map (Int.castRingHom k)) →ₐ[k] K i,
        Function.Surjective φ) :
    Finite ι ∧ Nat.card ι ≤
      (2 * C + 1) ^ (Fintype.card σ * (d + Fintype.card σ).choose (Fintype.card σ)) *
        d ^ Fintype.card σ := by
  have hB := TauCeti.MvPolynomial.finite_coefficientBox σ σ d C
  let m : (σ → MvPolynomial σ ℤ) → σ → MvPolynomial σ k := fun E j ↦ (E j).map (Int.castRingHom k)
  obtain ⟨hfin, hcard⟩ := finite_and_natCard_le_ncard_mul_pow (hB.image m)
    (by
      rintro _ ⟨E, hE, rfl⟩ i
      exact (totalDegree_map_le _ _).trans (TauCeti.MvPolynomial.mem_coefficientBox.1 hE i).1) hK
    fun i ↦ by
      obtain ⟨E, hE, hφ⟩ := h i
      exact ⟨m E, Set.mem_image_of_mem m hE, hφ⟩
  refine ⟨hfin, hcard.trans (Nat.mul_le_mul_right _ ?_)⟩
  rw [← TauCeti.MvPolynomial.ncard_coefficientBox]
  exact Set.ncard_image_le hB

end TauCeti.JacobianOpenAlgebra
