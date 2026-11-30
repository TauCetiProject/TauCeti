/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Subst
import TauCeti.Data.Finsupp.Multiset
import TauCeti.Data.Fintype.Multinomial
import TauCeti.Data.Nat.Choose.Multinomial
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Trace duals of homogeneous matrix polynomials

A homogeneous polynomial in the entries of a matrix can be represented, after clearing
multinomial denominators, by the trace pairing with a Kronecker power. The representing
matrix is invariant under simultaneous permutation of tensor factors on its two indices.
In an additively torsion-free local ring, a power of a nonunit prime clears the denominators.

This supplies the trace construction used in the invariant-average argument of
`New.Average.exists_isAverage` in [grh-lean][short-proof],
`New/UpperBound/ElementaryDivisors/InvariantAverage.lean`.

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public section

open Finset MvPolynomial

namespace Matrix

variable {R ι : Type*} [CommSemiring R] [Fintype ι] {d : ℕ}

/-- The homogeneous matrix polynomial `X ↦ tr(A X^⊗d)`. -/
noncomputable def kroneckerPowerTrace (A : Matrix (Fin d → ι) (Fin d → ι) R) :
    MvPolynomial (ι × ι) R :=
  (A.map C * (mvPolynomialX ι ι R).kroneckerPower (Fin d)).trace

/-- The trace pairing with the Kronecker power of the generic matrix. -/
theorem kroneckerPowerTrace_def (A : Matrix (Fin d → ι) (Fin d → ι) R) :
    A.kroneckerPowerTrace = (A.map C * (mvPolynomialX ι ι R).kroneckerPower (Fin d)).trace := (rfl)

/-- Evaluating the generic trace polynomial recovers the ordinary matrix trace pairing. -/
@[simp]
theorem eval_kroneckerPowerTrace (A : Matrix (Fin d → ι) (Fin d → ι) R) (M : Matrix ι ι R) :
    eval (fun ij ↦ M ij.1 ij.2) A.kroneckerPowerTrace = (A * M.kroneckerPower (Fin d)).trace := by
  classical
  let e := eval (fun ij : ι × ι ↦ M ij.1 ij.2)
  rw [kroneckerPowerTrace_def, AddMonoidHom.map_trace e, Matrix.map_mul]
  congr 2
  · exact Matrix.ext fun _ _ ↦ eval_C _
  · exact Matrix.ext fun _ _ ↦ by simp [e, map_prod]

/-- The multiset of paired indices of a generic Kronecker entry, written as an exponent vector. -/
private noncomputable def entryExponent (a b : Fin d → ι) : (ι × ι) →₀ ℕ :=
  ∑ j, Finsupp.single (a j, b j) 1

omit [Fintype ι] in
private theorem kroneckerPower_mvPolynomialX_apply (a b : Fin d → ι) :
    (mvPolynomialX ι ι R).kroneckerPower (Fin d) a b = monomial (entryExponent a b) 1 := by
  simp only [kroneckerPower_apply, mvPolynomialX_apply, entryExponent, monomial_sum_one, X]

private theorem entryExponent_sum (a b : Fin d → ι) : ∑ i, entryExponent a b i = d := by
  classical
  simp only [entryExponent, Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]
  simp

private theorem coeff_kroneckerPowerTrace (A : Matrix (Fin d → ι) (Fin d → ι) R)
    [DecidableEq ι] (e : (ι × ι) →₀ ℕ) :
    A.kroneckerPowerTrace.coeff e = ∑ ab : (Fin d → ι) × (Fin d → ι),
      if entryExponent ab.2 ab.1 = e then A ab.1 ab.2 else 0 := by
  simp only [kroneckerPowerTrace_def, trace, diag, Matrix.mul_apply, Matrix.map_apply,
    kroneckerPower_mvPolynomialX_apply, C_mul_monomial, mul_one, coeff_sum, coeff_monomial,
    Fintype.sum_prod_type]

/-- The trace polynomial of a coefficient matrix in tensor degree `d` is homogeneous of
that degree. -/
theorem isHomogeneous_kroneckerPowerTrace (A : Matrix (Fin d → ι) (Fin d → ι) R) :
    A.kroneckerPowerTrace.IsHomogeneous d := by
  classical
  intro e he
  contrapose! he
  rw [coeff_kroneckerPowerTrace]
  apply sum_eq_zero
  intro ab _
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at he
  by_cases h : entryExponent ab.2 ab.1 = e
  · exact (he (h ▸ entryExponent_sum ab.2 ab.1)).elim
  · simp [h]

/-- Multiplying the coefficient matrix by two Kronecker powers corresponds to substituting
`L * X * B` for `X`. The two multipliers on the coefficient matrix occur in reverse order. -/
theorem kroneckerPowerTrace_mul_mul (A : Matrix (Fin d → ι) (Fin d → ι) R)
    (L B : Matrix ι ι R) :
    (B.kroneckerPower (Fin d) * A * L.kroneckerPower (Fin d)).kroneckerPowerTrace =
      mvPolynomialSubst L B A.kroneckerPowerTrace := by
  classical
  let X := mvPolynomialX ι ι R
  let s := mvPolynomialSubst L B
  rw [kroneckerPowerTrace_def, kroneckerPowerTrace_def,
    AddMonoidHom.map_trace s (A.map C * X.kroneckerPower (Fin d))]
  have hA : (A.map C).map s = A.map C := by ext a b; simp [s]
  have hX : (X.kroneckerPower (Fin d)).map s =
      (L.map C * X * B.map C).kroneckerPower (Fin d) := by
    rw [← mvPolynomialX_map_mvPolynomialSubst]
    apply Matrix.ext
    intro a b
    simp only [s, X, map_apply, kroneckerPower_apply, map_prod]
  have hC (M : Matrix ι ι R) :
      (M.kroneckerPower (Fin d)).map (C : R →+* MvPolynomial (ι × ι) R) =
      (M.map C).kroneckerPower (Fin d) := by
    apply Matrix.ext
    intro a b
    simp only [map_apply, kroneckerPower_apply, map_prod]
  simp only [Matrix.map_mul, hA, hX, kroneckerPower_mul, hC, Matrix.mul_assoc]
  rw [trace_mul_comm ((B.map C).kroneckerPower (Fin d))]
  simp only [Matrix.mul_assoc, X]

private theorem card_entryExponent_eq_multinomial [DecidableEq ι] (e : (ι × ι) →₀ ℕ)
    (he : ∑ ij, e ij = d) :
    (univ.filter (fun ab : (Fin d → ι) × (Fin d → ι) ↦ entryExponent ab.2 ab.1 = e)).card =
      Nat.multinomial univ e := by
  rw [← Function.card_filter_occCount_eq_multinomial (α := Fin d) (⇑e) (by simpa using he)]
  refine Finset.card_equiv ((Equiv.prodComm _ _).trans
    (Equiv.arrowProdEquivProdArrow (Fin d) (fun _ ↦ ι) (fun _ ↦ ι)).symm) fun ab ↦ ?_
  simp only [mem_filter, mem_univ, true_and, Equiv.trans_apply, Equiv.prodComm_apply]
  rw [Finsupp.ext_iff]
  simp only [entryExponent, Finsupp.sum_single_one_apply, Function.occCount_eq_card_filter]
  rfl

private theorem coeff_kroneckerPowerTrace_of_perm
    (A : Matrix (Fin d → ι) (Fin d → ι) R)
    (hA : ∀ (σ : Equiv.Perm (Fin d)) a b, A (a ∘ σ) (b ∘ σ) = A a b)
    (a b : Fin d → ι) :
    A.kroneckerPowerTrace.coeff (entryExponent b a) =
      Nat.multinomial univ (entryExponent b a) • A a b := by
  classical
  rw [coeff_kroneckerPowerTrace, ← sum_filter,
    ← card_entryExponent_eq_multinomial _ (entryExponent_sum b a), ← sum_const]
  refine sum_congr rfl fun uv huv ↦ ?_
  have he := (mem_filter.mp huv).2
  obtain ⟨σ, hσ⟩ := Function.exists_perm_of_occCount_eq
    (u := fun i ↦ (uv.2 i, uv.1 i)) (v := fun i ↦ (b i, a i)) (fun ij ↦ by
      simpa only [entryExponent, Finsupp.sum_single_one_apply, Function.occCount_eq_card_filter]
        using congrArg (fun e : (ι × ι) →₀ ℕ ↦ e ij) he)
  have h1 : a ∘ σ = uv.1 := funext fun j ↦ congrArg Prod.snd (congrFun hσ j)
  have h2 : b ∘ σ = uv.2 := funext fun j ↦ congrArg Prod.fst (congrFun hσ j)
  simpa only [h1, h2] using hA σ a b

/-- A matrix invariant under simultaneous permutation of the tensor factors in its two
indices is determined by its trace pairing with the generic Kronecker power, provided
multiplication by positive integers is injective on the coefficients. -/
theorem ext_of_kroneckerPowerTrace_eq [IsAddTorsionFree R]
    {A B : Matrix (Fin d → ι) (Fin d → ι) R}
    (hA : ∀ (σ : Equiv.Perm (Fin d)) a b, A (a ∘ σ) (b ∘ σ) = A a b)
    (hB : ∀ (σ : Equiv.Perm (Fin d)) a b, B (a ∘ σ) (b ∘ σ) = B a b)
    (h : A.kroneckerPowerTrace = B.kroneckerPowerTrace) : A = B := by
  classical
  apply Matrix.ext
  intro a b
  have hc := congrArg (fun P : MvPolynomial (ι × ι) R ↦ P.coeff (entryExponent b a)) h
  rw [coeff_kroneckerPowerTrace_of_perm A hA, coeff_kroneckerPowerTrace_of_perm B hB] at hc
  exact (AddCommute.all _ _).eq_of_nsmul_eq_nsmul (Nat.multinomial_pos _ _).ne' hc

omit [Fintype ι] in
private theorem traceDual_perm (w : ((ι × ι) →₀ ℕ) → R) (P : MvPolynomial (ι × ι) R)
    (σ : Equiv.Perm (Fin d)) (a b : Fin d → ι) :
    w (entryExponent (b ∘ σ) (a ∘ σ)) * P.coeff (entryExponent (b ∘ σ) (a ∘ σ)) =
      w (entryExponent b a) * P.coeff (entryExponent b a) := by
  congr 2 <;> exact Fintype.sum_equiv σ _ _ (fun _ ↦ rfl)

private theorem kroneckerPowerTrace_of_traceDual (c : R)
    (w : ((ι × ι) →₀ ℕ) → R) (hw : ∀ e : (ι × ι) →₀ ℕ, ∑ i, e i = d →
      (Nat.multinomial univ e : R) * w e = c)
    (P : MvPolynomial (ι × ι) R) (hP : P.IsHomogeneous d) :
    kroneckerPowerTrace (Matrix.of fun a b : Fin d → ι ↦
      w (entryExponent b a) * P.coeff (entryExponent b a)) = c • P := by
  classical
  ext e
  rw [coeff_kroneckerPowerTrace, ← sum_filter, smul_eq_C_mul, coeff_C_mul]
  by_cases he : ∑ i, e i = d
  · calc
      _ = ∑ _ab ∈ univ.filter (fun ab : (Fin d → ι) × (Fin d → ι) ↦
            entryExponent ab.2 ab.1 = e), w e * P.coeff e := by
          exact sum_congr rfl fun _ hab ↦ by rw [Matrix.of_apply, (mem_filter.mp hab).2]
      _ = c * P.coeff e := by
        rw [sum_const, card_entryExponent_eq_multinomial _ he, nsmul_eq_mul,
          ← mul_assoc, hw e he]
  · have hempty : (univ.filter (fun ab : (Fin d → ι) × (Fin d → ι) ↦
        entryExponent ab.2 ab.1 = e)) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro ab _ hab
      exact he (hab ▸ entryExponent_sum ab.2 ab.1)
    simp [hempty, hP.coeff_eq_zero (Finsupp.degree_eq_sum e ▸ he)]

/-- Over a local ring, a power of a nonunit prime clears the denominators in the trace dual
of homogeneous matrix polynomials of degree `d`. The representing matrix is linear in the
polynomial, invariant under simultaneous permutations of the tensor factors, and equivariant
for matrix substitution. Each entry lies in every ideal containing its corresponding coefficient.
It is uniquely determined by the trace identity and tensor-factor invariance, by
`Matrix.ext_of_kroneckerPowerTrace_eq`. -/
theorem exists_trace_dual_kronecker_power {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAddTorsionFree O] {p f : ℕ} (hp : p.Prime) (hpO : ¬ IsUnit (p : O))
    (hd : Nat.log p d ≤ f) :
    ∃ T : homogeneousSubmodule (ι × ι) O d →ₗ[O] Matrix (Fin d → ι) (Fin d → ι) O,
      (∀ P, (T P).kroneckerPowerTrace = (p : O) ^ (Fintype.card ι ^ 2 * f) • P.val) ∧
      (∀ P (σ : Equiv.Perm (Fin d)) a b, T P (a ∘ σ) (b ∘ σ) = T P a b) ∧
      (∀ P (a b : Fin d → ι) (J : Ideal O),
        P.val.coeff (∑ i, Finsupp.single (b i, a i) 1) ∈ J → T P a b ∈ J) ∧
      ∀ (P : homogeneousSubmodule (ι × ι) O d) (L B : Matrix ι ι O),
        T ⟨mvPolynomialSubst L B P.val, P.property.mvPolynomialSubst L B⟩ =
          B.kroneckerPower (Fin d) * T P * L.kroneckerPower (Fin d) := by
  classical
  let c : O := (p : O) ^ (Fintype.card ι ^ 2 * f)
  have hw (e : (ι × ι) →₀ ℕ) (he : ∑ ij, e ij = d) :
      ∃ w : O, (Nat.multinomial univ e : O) * w = c := by
    apply hp.exists_natCast_mul_eq_prime_pow hpO (Nat.multinomial_pos _ _).ne'
    have h := (univ : Finset (ι × ι)).factorization_multinomial_le_mul_log e p
    rw [he, card_univ, Fintype.card_prod, ← sq] at h
    exact h.trans (Nat.mul_le_mul (Nat.sub_le _ _) hd)
  let w (e : (ι × ι) →₀ ℕ) := if he : ∑ ij, e ij = d then (hw e he).choose else 0
  have hw' (e : (ι × ι) →₀ ℕ) (he : ∑ ij, e ij = d) :
      (Nat.multinomial univ e : O) * w e = c := by
    simpa only [w, dite_eq_left he] using (hw e he).choose_spec
  let T : homogeneousSubmodule (ι × ι) O d →ₗ[O] Matrix (Fin d → ι) (Fin d → ι) O :=
    { toFun P := Matrix.of fun a b ↦ w (entryExponent b a) * P.val.coeff (entryExponent b a)
      map_add' P Q := Matrix.ext fun a b ↦ by simp [mul_add]
      map_smul' z P := Matrix.ext fun a b ↦ by simp [mul_left_comm] }
  have htrace (P : homogeneousSubmodule (ι × ι) O d) : (T P).kroneckerPowerTrace = c • P.val :=
    kroneckerPowerTrace_of_traceDual c w hw' P.val P.property
  refine ⟨T, htrace, fun P ↦ traceDual_perm w P.val, fun P a b J h ↦ J.mul_mem_left _ h, ?_⟩
  intro P L B
  let Q : homogeneousSubmodule (ι × ι) O d :=
    ⟨mvPolynomialSubst L B P.val, P.property.mvPolynomialSubst L B⟩
  refine ext_of_kroneckerPowerTrace_eq (traceDual_perm w Q.val) (fun σ a b ↦ ?_) ?_
  · let π := Equiv.arrowCongr σ.symm (Equiv.refl ι)
    have hK (M : Matrix ι ι O) : (M.kroneckerPower (Fin d)).submatrix π π =
        M.kroneckerPower (Fin d) := by
      apply Matrix.ext
      intro u v
      simp only [submatrix_apply, kroneckerPower_apply]
      exact Fintype.prod_equiv σ _ _ (fun _ ↦ rfl)
    have hP : (T P).submatrix π π = T P := Matrix.ext fun u v ↦ traceDual_perm w P.val σ u v
    have h₁ := submatrix_mul_equiv (B.kroneckerPower (Fin d) * T P)
      (L.kroneckerPower (Fin d)) π π π
    have h₂ := submatrix_mul_equiv (B.kroneckerPower (Fin d)) (T P) π π π
    rw [hK, ← h₂, hK, hP] at h₁
    exact (congrArg (fun M : Matrix (Fin d → ι) (Fin d → ι) O ↦ M a b) h₁).symm
  · rw [kroneckerPowerTrace_mul_mul]
    calc
      _ = c • Q.val := htrace Q
      _ = mvPolynomialSubst L B ((T P).kroneckerPowerTrace) := by
        rw [htrace P, map_smul]

end Matrix
