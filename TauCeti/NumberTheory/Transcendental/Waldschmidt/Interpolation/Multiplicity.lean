/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.Data
public import TauCeti.RingTheory.Derivation.FormalFlow
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.LinearAlgebra.End.Aeval

/-!
# Directional multiplicities at Waldschmidt grid points

On `𝔾ₐᵐ × 𝔾ₘ`, the direction used to differentiate the auxiliary polynomials
is `∂/∂z₀ + Y ∂/∂Y`. We work in the polynomial ring of the ambient affine
space: `none` denotes `Y` and `some i` denotes `zᵢ`. This vector field restricts
to the torus because `D Y = Y`, and has the slice `z₀`.

At the points `(s · y, α^s)`, vanishing of the first `N` directional derivatives
defines an ideal of colength `N`, which is primary for positive `N`.
For pairwise distinct grid points,
the combined conditions have colength `∑ N(s)`, without a degree restriction
on the polynomial. These are the local multiplicities counted before bounding
the degrees of the zero loci. No zero estimate or full-rank assertion is assumed.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*,
  Springer (2000), Chapter 5 and §9.2.3, Proposition 9.16.
-/

public section

open MvPolynomial
open scoped Pointwise

namespace TauCeti

section Direction

variable {n : ℕ} {K : Type*} [CommSemiring K]

/-- The invariant direction `(e₀, 1)` on the additive group times the torus,
written on its ambient polynomial ring with torus coordinate `none`. -/
noncomputable def waldschmidtDerivation :
    Derivation K (MvPolynomial (Option (Fin (n + 1))) K)
      (MvPolynomial (Option (Fin (n + 1))) K) :=
  pderiv (some 0) + (X none : MvPolynomial (Option (Fin (n + 1))) K) • pderiv none

/-- The invariant direction differentiates additively in `z₀` and by the Euler operator
in the torus coordinate. -/
theorem waldschmidtDerivation_apply (F : MvPolynomial (Option (Fin (n + 1))) K) :
    waldschmidtDerivation F = pderiv (some 0) F + X none * pderiv none F := by
  simp [waldschmidtDerivation, smul_eq_mul]

/-- The additive coordinate `z₀` is a slice for the invariant direction. -/
@[simp]
theorem waldschmidtDerivation_X_zero :
    waldschmidtDerivation (n := n) (K := K) (X (some 0)) = 1 := by
  simp [waldschmidtDerivation, pderiv_X]

/-- The invariant direction differentiates the additive coordinates as `∂/∂z₀`. -/
theorem waldschmidtDerivation_X_some (i : Fin (n + 1)) :
    waldschmidtDerivation (n := n) (K := K) (X (some i)) = if i = 0 then 1 else 0 := by
  simp [waldschmidtDerivation_apply, pderiv_X, Pi.single_apply, eq_comm]

/-- The torus coordinate is an eigenvector of the invariant direction. -/
@[simp]
theorem waldschmidtDerivation_X_none :
    waldschmidtDerivation (n := n) (K := K) (X none) = X none := by
  simp [waldschmidtDerivation, pderiv_X]

/-- The invariant direction differentiates `Yᵏ` to `k Yᵏ`. It takes precedence over the
general `Derivation.leibniz_pow`, whose output `k • Y ^ (k - 1) • Y` is not normalized. -/
@[simp high]
theorem waldschmidtDerivation_X_none_pow (k : ℕ) :
    waldschmidtDerivation (n := n) (K := K) (X none ^ k) =
      (k : MvPolynomial (Option (Fin (n + 1))) K) * X none ^ k := by
  rw [Derivation.leibniz_pow, waldschmidtDerivation_X_none]
  cases k <;> simp [← pow_succ]

/-- On polynomials independent of the torus coordinate, the invariant direction is
partial differentiation in the additive coordinate `z₀`. -/
@[simp]
theorem waldschmidtDerivation_rename (F : MvPolynomial (Fin (n + 1)) K) :
    waldschmidtDerivation (rename some F) = rename some (pderiv 0 F) := by
  have h : pderiv none (rename some F) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro hm
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 (vars_rename _ _ hm)
    cases hi
  rw [waldschmidtDerivation_apply, pderiv_rename (Option.some_injective _), h, mul_zero, add_zero]

/-- The coefficient of `Yᵏ` is differentiated by `∂/∂z₀ + k`. -/
theorem waldschmidtDerivation_rename_mul_pow (F : MvPolynomial (Fin (n + 1)) K) (k : ℕ) :
    waldschmidtDerivation (rename some F * X none ^ k) =
      rename some (pderiv 0 F + (k : K) • F) * X none ^ k := by
  rw [Derivation.leibniz, waldschmidtDerivation_X_none_pow, waldschmidtDerivation_rename]
  simp [Algebra.smul_def]
  ring

/-- The invariant direction acts on the coefficient of `Yᵏ` as `∂/∂z₀ + k`. -/
@[simp]
theorem coeff_optionEquivLeft_waldschmidtDerivation
    (F : MvPolynomial (Option (Fin (n + 1))) K) (k : ℕ) :
    (optionEquivLeft K _ (waldschmidtDerivation F)).coeff k =
      pderiv 0 ((optionEquivLeft K _ F).coeff k) +
        k • (optionEquivLeft K _ F).coeff k := by
  obtain ⟨p, rfl⟩ := (optionEquivLeft K (Fin (n + 1))).symm.surjective F
  induction p using Polynomial.induction_on' generalizing k with
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, hp, hq, nsmul_add]
    abel
  | monomial m G =>
    have hG : (optionEquivLeft K (Fin (n + 1))).symm (Polynomial.monomial m G) =
        rename some G * X none ^ m := by
      apply (optionEquivLeft K (Fin (n + 1))).injective
      simp [optionEquivLeft_rename_some, optionEquivLeft_X_none, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hG, waldschmidtDerivation_rename_mul_pow]
    simp only [map_mul, map_pow, optionEquivLeft_rename_some, optionEquivLeft_X_none,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> simp_all [Nat.cast_smul_eq_nsmul]

/-- Invariant differentiation preserves the additive degree bound on every torus coefficient. -/
theorem totalDegree_coeff_optionEquivLeft_waldschmidtDerivation_le
    (F : MvPolynomial (Option (Fin (n + 1))) K) (k : ℕ) :
    ((optionEquivLeft K _ (waldschmidtDerivation F)).coeff k).totalDegree ≤
      ((optionEquivLeft K _ F).coeff k).totalDegree := by
  rw [coeff_optionEquivLeft_waldschmidtDerivation]
  exact (totalDegree_add _ _).trans (max_le
    ((totalDegree_pderiv_le _ _).trans (Nat.sub_le _ _)) (totalDegree_smul_le _ _))

/-- A polynomial differential operator on `G(z)Yᵏ` is the Taylor-shifted
operator on `G`, times `Yᵏ`. -/
theorem aeval_waldschmidtDerivation_rename_mul_pow (F : MvPolynomial (Fin (n + 1)) K)
    (k : ℕ) (P : Polynomial K) :
    Polynomial.aeval (waldschmidtDerivation (n := n) (K := K)).toLinearMap P
        (rename some F * X none ^ k) =
      rename some (Polynomial.aeval (pderiv (0 : Fin (n + 1)) :
        Derivation K (MvPolynomial (Fin (n + 1)) K) _).toLinearMap
          (Polynomial.taylor (k : K) P) F) * X none ^ k := by
  let f : MvPolynomial (Fin (n + 1)) K →ₗ[K] MvPolynomial (Option (Fin (n + 1))) K :=
    (LinearMap.mulRight K (X none ^ k)).comp (rename some).toLinearMap
  have h : (waldschmidtDerivation (n := n) (K := K)).toLinearMap.comp f =
      f.comp ((pderiv (0 : Fin (n + 1))).toLinearMap +
        algebraMap K (Module.End K (MvPolynomial (Fin (n + 1)) K)) (k : K)) := by
    apply LinearMap.ext
    intro G
    simpa [f, Algebra.algebraMap_eq_smul_one, Algebra.smul_def] using
      waldschmidtDerivation_rename_mul_pow G k
  have he := LinearMap.congr_fun (Module.End.aeval_comp_of_comp_eq h P) F
  simpa [f, Polynomial.taylor_apply, Polynomial.aeval_comp] using he

end Direction

variable {n : ℕ} {K : Type*} [Field K] [CharZero K]

/-- Distinct Waldschmidt grid points impose exactly the sum of their directional jet lengths
as independent linear conditions on the full polynomial ring. The hypothesis on differences
is the injectivity condition for `s ↦ s · y`; it holds on `(S - S) ∩ V` under the corresponding
condition on `(S - S)[2]`. -/
theorem finrank_quotient_iInf_ker_waldschmidtDerivation_curveJet
    (α : Fin (n + 1) → K) (b : Fin (n + 1) → K)
    {S : Set (Fin (n + 1) → ℤ)}
    (hb : b 0 ≠ 0 ∨ ∀ v ∈ S - S,
      (fun i ↦ (v i : K)) ∈ K ∙ Fin.snoc (fun k : Fin n ↦ b k.succ) (-1) → v = 0)
    [Fintype S] (N : S → ℕ) :
    Module.finrank K
      (MvPolynomial (Option (Fin (n + 1))) K ⧸ ⨅ s : S,
        RingHom.ker (waldschmidtDerivation.curveJet
          (aeval (fun i ↦ i.elim (∏ j, α j ^ s.val j) (waldschmidtPoint b s.val))) (N s) :
            MvPolynomial (Option (Fin (n + 1))) K →+*
              AdjoinRoot (Polynomial.X ^ N s : Polynomial K))) =
      ∑ s : S, N s := by
  apply Derivation.finrank_quotient_iInf_ker_curveJet _ _ _
    (x := X (some 0)) waldschmidtDerivation_X_zero
  intro s t hst
  apply Subtype.ext
  apply injOn_waldschmidtPoint hb s.property t.property
  ext i
  simpa using congrArg
    (fun f : MvPolynomial (Option (Fin (n + 1))) K →ₐ[K] K ↦ f (X (some i))) hst

end TauCeti
