/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Subst
import TauCeti.Data.Finsupp.Multiset
import TauCeti.Data.Fintype.Multinomial
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Homogeneous.Basic
public import TauCeti.RingTheory.LocalRing.Multinomial

/-!
# Trace duals of homogeneous matrix polynomials

A homogeneous polynomial in the entries of a matrix can be represented, after clearing
multinomial denominators, by the trace pairing with a Kronecker power. The representing
matrix is invariant under simultaneous permutation of tensor factors on its two indices.
In a local ring, a power of a nonunit prime clears the denominators. Uniqueness and
substitution equivariance below use cancellation by the degree factorial.

The matrix-entry formula comes from `New.Average.dualOperator` and the prime-power
normalization from `New.Average.exists_isAdjointWeight` in the pinned
[grh-lean source][short-proof] for the invariant-average theorem `New.Average.exists_isAverage`.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/InvariantAverage.lean
-/

public section

open Finset MvPolynomial

/-- The exponent vector recording the multiplicities of the pairs `(a j, b j)` in a
Kronecker-power entry. -/
@[expose] noncomputable def TauCeti.matrixEntryExponent {κ m n : Type*} [Fintype κ] (a : κ → m)
    (b : κ → n) : (m × n) →₀ ℕ :=
  ∑ j, Finsupp.single (a j, b j) 1

namespace Matrix

open TauCeti

variable {R ι : Type*} [CommSemiring R] [Fintype ι] {d : ℕ}

/-- The homogeneous matrix polynomial `X ↦ tr(A X^⊗d)`. -/
noncomputable def kroneckerPowerTrace (A : Matrix (Fin d → ι) (Fin d → ι) R) :
    MvPolynomial (ι × ι) R :=
  (A.map C * (mvPolynomialX ι ι R).kroneckerPower (Fin d)).trace

/-- The trace pairing with the Kronecker power of the generic matrix. -/
theorem kroneckerPowerTrace_def (A : Matrix (Fin d → ι) (Fin d → ι) R) :
    A.kroneckerPowerTrace = (A.map C * (mvPolynomialX ι ι R).kroneckerPower (Fin d)).trace := (rfl)

/-- The trace polynomial of the zero coefficient matrix is zero. -/
@[simp]
theorem kroneckerPowerTrace_zero :
    kroneckerPowerTrace (0 : Matrix (Fin d → ι) (Fin d → ι) R) = 0 := by
  simp [kroneckerPowerTrace_def]

/-- The trace polynomial is additive in the coefficient matrix. -/
@[simp]
theorem kroneckerPowerTrace_add (A B : Matrix (Fin d → ι) (Fin d → ι) R) :
    (A + B).kroneckerPowerTrace = A.kroneckerPowerTrace + B.kroneckerPowerTrace := by
  simp only [kroneckerPowerTrace_def, Matrix.map_add _ (map_add C), Matrix.add_mul, trace_add]

/-- Scaling the coefficient matrix scales its trace polynomial. -/
@[simp]
theorem kroneckerPowerTrace_smul (A : Matrix (Fin d → ι) (Fin d → ι) R) (r : R) :
    (r • A).kroneckerPowerTrace = r • A.kroneckerPowerTrace := by
  simp only [kroneckerPowerTrace_def, map_smul' _ _ _ (map_mul C), Matrix.smul_mul,
    trace_smul, smul_eq_C_mul, smul_eq_mul]

/-- Evaluating the generic trace polynomial recovers the ordinary matrix trace pairing. -/
@[simp]
theorem eval_kroneckerPowerTrace (A : Matrix (Fin d → ι) (Fin d → ι) R) (M : Matrix ι ι R) :
    eval (fun ij ↦ M ij.1 ij.2) A.kroneckerPowerTrace = (A * M.kroneckerPower (Fin d)).trace := by
  classical
  let e := eval (fun ij : ι × ι ↦ M ij.1 ij.2)
  have hX : (mvPolynomialX ι ι R).map e = M := mvPolynomialX_mapMatrix_eval M
  rw [kroneckerPowerTrace_def, AddMonoidHom.map_trace e, Matrix.map_mul, map_kroneckerPower, hX]
  have hA : (A.map C).map e = A := Matrix.ext fun _ _ ↦ eval_C _
  rw [hA]

omit [Fintype ι] in
private theorem kroneckerPower_mvPolynomialX_apply (a b : Fin d → ι) :
    (mvPolynomialX ι ι R).kroneckerPower (Fin d) a b = monomial (matrixEntryExponent a b) 1 := by
  simp only [kroneckerPower_apply, mvPolynomialX_apply, matrixEntryExponent, monomial_sum_one, X]

private theorem matrixEntryExponent_sum (a b : Fin d → ι) :
    ∑ i, matrixEntryExponent a b i = d := by
  simpa only [matrixEntryExponent, Fintype.card_fin] using
    Finsupp.sum_sum_single_one_apply (f := fun j ↦ (a j, b j)) (fun _ ↦ mem_univ _)

omit [Fintype ι] in
private theorem matrixEntryExponent_apply_eq_occCount (a b : Fin d → ι) (ij : ι × ι) :
    matrixEntryExponent a b ij = Function.occCount (fun j ↦ (a j, b j)) ij := by
  classical
  rw [matrixEntryExponent, Finsupp.sum_single_one_apply, Function.occCount_eq_card_filter]

/-- The coefficient of `e` is the sum of the entries whose reversed index pair has exponent `e`. -/
theorem coeff_kroneckerPowerTrace (A : Matrix (Fin d → ι) (Fin d → ι) R)
    [DecidableEq ι] (e : (ι × ι) →₀ ℕ) :
    A.kroneckerPowerTrace.coeff e = ∑ ab : (Fin d → ι) × (Fin d → ι),
      if matrixEntryExponent ab.2 ab.1 = e then A ab.1 ab.2 else 0 := by
  simp only [kroneckerPowerTrace_def, trace, diag, Matrix.mul_apply, Matrix.map_apply,
    kroneckerPower_mvPolynomialX_apply, C_mul_monomial, mul_one, coeff_sum, coeff_monomial,
    Fintype.sum_prod_type]

/-- The trace polynomial of a coefficient matrix in tensor degree `d` is homogeneous of
that degree. -/
theorem isHomogeneous_kroneckerPowerTrace (A : Matrix (Fin d → ι) (Fin d → ι) R) :
    A.kroneckerPowerTrace.IsHomogeneous d := by
  rw [kroneckerPowerTrace_def, trace]
  refine IsHomogeneous.sum _ _ _ fun a _ ↦ IsHomogeneous.sum _ _ _ fun b _ ↦ ?_
  have h := (mvPolynomialX ι ι R).isHomogeneous_kroneckerPower (fun i j ↦ by
    simpa only [mvPolynomialX_apply] using isHomogeneous_X R (i, j)) b a
  rw [Fintype.card_fin, Nat.mul_one] at h
  simpa only [diag_apply, mul_apply, map_apply] using h.C_mul (A a b)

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
  have hX : X.map s = L.map C * X * B.map C := mvPolynomialX_map_mvPolynomialSubst L B
  simp only [Matrix.map_mul, map_kroneckerPower, hA, hX, kroneckerPower_mul, Matrix.mul_assoc]
  rw [trace_mul_comm ((B.map C).kroneckerPower (Fin d))]
  simp only [Matrix.mul_assoc, X]

private theorem card_matrixEntryExponent_eq_multinomial [DecidableEq ι] (e : (ι × ι) →₀ ℕ)
    (he : ∑ ij, e ij = d) :
    (univ.filter (fun ab : (Fin d → ι) × (Fin d → ι) ↦ matrixEntryExponent ab.2 ab.1 = e)).card =
      Nat.multinomial univ e := by
  rw [← Function.natCard_occCount_eq_multinomial (α := Fin d) (⇑e) (by simpa using he),
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (((Equiv.prodComm _ _).trans
    (Equiv.arrowProdEquivProdArrow (Fin d) (fun _ ↦ ι) (fun _ ↦ ι)).symm).subtypeEquiv
    fun ab ↦ ?_)
  simp only [Finsupp.ext_iff, matrixEntryExponent_apply_eq_occCount, Equiv.trans_apply,
    Equiv.prodComm_apply, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk,
    Prod.fst_swap, Prod.snd_swap]

/-- For a coefficient matrix invariant under permuting the tensor factors, the coefficient
at the exponent of `(b, a)` is `A a b` multiplied by its multinomial multiplicity. -/
theorem coeff_kroneckerPowerTrace_of_perm
    (A : Matrix (Fin d → ι) (Fin d → ι) R)
    (hA : ∀ (σ : Equiv.Perm (Fin d)) a b, A (a ∘ σ) (b ∘ σ) = A a b)
    (a b : Fin d → ι) :
    A.kroneckerPowerTrace.coeff (matrixEntryExponent b a) =
      Nat.multinomial univ (matrixEntryExponent b a) • A a b := by
  classical
  rw [coeff_kroneckerPowerTrace, ← sum_filter,
    ← card_matrixEntryExponent_eq_multinomial _ (matrixEntryExponent_sum b a), ← sum_const]
  refine sum_congr rfl fun uv huv ↦ ?_
  have he := (mem_filter.mp huv).2
  obtain ⟨σ, hσ⟩ := Function.exists_perm_of_occCount_eq
    (u := fun i ↦ (uv.2 i, uv.1 i)) (v := fun i ↦ (b i, a i)) (fun ij ↦ by
      simpa only [matrixEntryExponent_apply_eq_occCount]
        using congrArg (fun e : (ι × ι) →₀ ℕ ↦ e ij) he)
  have h1 : a ∘ σ = uv.1 := funext fun j ↦ congrArg Prod.snd (congrFun hσ j)
  have h2 : b ∘ σ = uv.2 := funext fun j ↦ congrArg Prod.fst (congrFun hσ j)
  simpa only [h1, h2] using hA σ a b

/-- A matrix invariant under simultaneous permutation of the tensor factors in its two
indices is determined by its trace pairing with the generic Kronecker power, provided
multiplication by `d!` is injective on the coefficients. -/
theorem ext_of_kroneckerPowerTrace_eq {A B : Matrix (Fin d → ι) (Fin d → ι) R}
    (hcanc : Function.Injective (fun x : R ↦ d.factorial • x))
    (hA : ∀ (σ : Equiv.Perm (Fin d)) a b, A (a ∘ σ) (b ∘ σ) = A a b)
    (hB : ∀ (σ : Equiv.Perm (Fin d)) a b, B (a ∘ σ) (b ∘ σ) = B a b)
    (h : A.kroneckerPowerTrace = B.kroneckerPowerTrace) : A = B := by
  classical
  apply Matrix.ext
  intro a b
  have hc := congrArg (fun P : MvPolynomial (ι × ι) R ↦ P.coeff (matrixEntryExponent b a)) h
  rw [coeff_kroneckerPowerTrace_of_perm A hA, coeff_kroneckerPowerTrace_of_perm B hB] at hc
  have hfac := Nat.multinomial_spec univ (matrixEntryExponent b a)
  rw [matrixEntryExponent_sum] at hfac
  apply hcanc
  change d.factorial • A a b = d.factorial • B a b
  rw [← hfac, mul_smul, mul_smul, hc]

end Matrix

namespace TauCeti

open Matrix

variable {R ι : Type*} [CommSemiring R] [Fintype ι] {d : ℕ}

omit [Fintype ι] in
private theorem traceDual_perm (w : ((ι × ι) →₀ ℕ) → R) (P : MvPolynomial (ι × ι) R)
    (σ : Equiv.Perm (Fin d)) (a b : Fin d → ι) :
    w (matrixEntryExponent (b ∘ σ) (a ∘ σ)) * P.coeff (matrixEntryExponent (b ∘ σ) (a ∘ σ)) =
      w (matrixEntryExponent b a) * P.coeff (matrixEntryExponent b a) := by
  have h : matrixEntryExponent (b ∘ σ) (a ∘ σ) = matrixEntryExponent b a :=
    Fintype.sum_equiv σ _ _ fun _ ↦ rfl
  rw [h]

private theorem kroneckerPowerTrace_of_traceDual (c : R)
    (w : ((ι × ι) →₀ ℕ) → R) (hw : ∀ e : (ι × ι) →₀ ℕ, ∑ i, e i = d →
      (Nat.multinomial univ e : R) * w e = c)
    (P : MvPolynomial (ι × ι) R) (hP : P.IsHomogeneous d) :
    kroneckerPowerTrace (Matrix.of fun a b : Fin d → ι ↦
      w (matrixEntryExponent b a) * P.coeff (matrixEntryExponent b a)) = c • P := by
  classical
  ext e
  rw [coeff_kroneckerPowerTrace, ← sum_filter, smul_eq_C_mul, coeff_C_mul]
  by_cases he : ∑ i, e i = d
  · calc
      _ = ∑ _ab ∈ univ.filter (fun ab : (Fin d → ι) × (Fin d → ι) ↦
            matrixEntryExponent ab.2 ab.1 = e), w e * P.coeff e := by
          exact sum_congr rfl fun _ hab ↦ by rw [Matrix.of_apply, (mem_filter.mp hab).2]
      _ = c * P.coeff e := by
        rw [sum_const, card_matrixEntryExponent_eq_multinomial _ he, nsmul_eq_mul,
          ← mul_assoc, hw e he]
  · have hempty : (univ.filter (fun ab : (Fin d → ι) × (Fin d → ι) ↦
        matrixEntryExponent ab.2 ab.1 = e)) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro ab _ hab
      exact he (hab ▸ matrixEntryExponent_sum ab.2 ab.1)
    simp [hempty, hP.coeff_eq_zero (Finsupp.degree_eq_sum e ▸ he)]

/-- If `c` is a common multiple of the degree-`d` multinomial coefficients, it scales every
homogeneous matrix polynomial of degree `d` into the image of the Kronecker trace pairing.
The representing matrix depends linearly on the polynomial. Its entries lie in every ideal
containing the corresponding coefficients, and simultaneous permutation of the two tensor
indices leaves it invariant. Cancellation by `d!` gives uniqueness among invariant matrices
and equivariance for matrix substitution. -/
theorem exists_trace_dual_kronecker_power_of_dvd (c : R)
    (hc : ∀ e : (ι × ι) →₀ ℕ, ∑ ij, e ij = d → (Nat.multinomial univ e : R) ∣ c)
    (hcanc : Function.Injective (fun x : R ↦ d.factorial • x)) :
    ∃ T : homogeneousSubmodule (ι × ι) R d →ₗ[R] Matrix (Fin d → ι) (Fin d → ι) R,
      (∀ P, (T P).kroneckerPowerTrace = c • P.val) ∧
      (∀ P (σ : Equiv.Perm (Fin d)) a b, T P (a ∘ σ) (b ∘ σ) = T P a b) ∧
      (∀ P (a b : Fin d → ι) (J : Ideal R),
        P.val.coeff (matrixEntryExponent b a) ∈ J → T P a b ∈ J) ∧
      ∀ (P : homogeneousSubmodule (ι × ι) R d) (L B : Matrix ι ι R),
        T ⟨mvPolynomialSubst L B P.val, P.property.mvPolynomialSubst L B⟩ =
          B.kroneckerPower (Fin d) * T P * L.kroneckerPower (Fin d) := by
  classical
  let w (e : (ι × ι) →₀ ℕ) := if he : ∑ ij, e ij = d then (hc e he).choose else 0
  have hw (e : (ι × ι) →₀ ℕ) (he : ∑ ij, e ij = d) :
      (Nat.multinomial univ e : R) * w e = c := by
    simpa only [w, dite_eq_left he] using (hc e he).choose_spec.symm
  let T : homogeneousSubmodule (ι × ι) R d →ₗ[R] Matrix (Fin d → ι) (Fin d → ι) R :=
    { toFun P := Matrix.of fun a b ↦
        w (matrixEntryExponent b a) * P.val.coeff (matrixEntryExponent b a)
      map_add' P Q := Matrix.ext fun a b ↦ by simp [mul_add]
      map_smul' z P := Matrix.ext fun a b ↦ by simp [mul_left_comm] }
  have htrace (P : homogeneousSubmodule (ι × ι) R d) : (T P).kroneckerPowerTrace = c • P.val :=
    kroneckerPowerTrace_of_traceDual c w hw P.val P.property
  refine ⟨T, htrace, fun P ↦ traceDual_perm w P.val, fun P a b J h ↦ J.mul_mem_left _ h, ?_⟩
  intro P L B
  let Q : homogeneousSubmodule (ι × ι) R d :=
    ⟨mvPolynomialSubst L B P.val, P.property.mvPolynomialSubst L B⟩
  refine ext_of_kroneckerPowerTrace_eq hcanc (traceDual_perm w Q.val) (fun σ a b ↦ ?_) ?_
  · let π := Equiv.arrowCongr σ.symm (Equiv.refl ι)
    have hπ (u : Fin d → ι) : π u = u ∘ σ := by
      funext j
      change u (σ.symm.symm j) = u (σ j)
      rw [Equiv.symm_symm]
    have hK (M : Matrix ι ι R) : (M.kroneckerPower (Fin d)).submatrix π π =
        M.kroneckerPower (Fin d) := by
      simpa only [show (π : (Fin d → ι) → Fin d → ι) = _ from funext hπ] using
        M.submatrix_kroneckerPower_factor_perm σ
    have hP : (T P).submatrix π π = T P := Matrix.ext fun u v ↦ by
      simpa only [submatrix_apply, hπ, T, LinearMap.coe_mk, AddHom.coe_mk, of_apply] using
        traceDual_perm w P.val σ u v
    have hprod : (B.kroneckerPower (Fin d) * T P * L.kroneckerPower (Fin d)).submatrix π π =
        B.kroneckerPower (Fin d) * T P * L.kroneckerPower (Fin d) := by
      rw [← submatrix_mul_equiv _ _ π π π, ← submatrix_mul_equiv _ _ π π π, hK, hK, hP]
    simpa only [submatrix_apply, hπ] using congr($hprod a b)
  · rw [kroneckerPowerTrace_mul_mul]
    calc
      _ = c • Q.val := htrace Q
      _ = mvPolynomialSubst L B ((T P).kroneckerPowerTrace) := by
        rw [htrace P, map_smul]

/-- Over a local ring, a power of a nonunit prime clears the denominators in the degree-`d`
Kronecker trace dual. With cancellation by `d!` (for example over an additively torsion-free
ring), the trace identity and tensor-factor invariance determine the representing matrix
uniquely. The matrix satisfies the coefficient-ideal and substitution laws of
`exists_trace_dual_kronecker_power_of_dvd`. -/
theorem exists_trace_dual_kronecker_power {O : Type*} [CommRing O] [IsLocalRing O]
    {p f : ℕ} (hp : p.Prime) (hpO : ¬ IsUnit (p : O)) (hd : Nat.log p d ≤ f)
    (hcanc : Function.Injective (fun x : O ↦ d.factorial • x)) :
    ∃ T : homogeneousSubmodule (ι × ι) O d →ₗ[O] Matrix (Fin d → ι) (Fin d → ι) O,
      (∀ P, (T P).kroneckerPowerTrace = (p : O) ^ (Fintype.card ι ^ 2 * f) • P.val) ∧
      (∀ P (σ : Equiv.Perm (Fin d)) a b, T P (a ∘ σ) (b ∘ σ) = T P a b) ∧
      (∀ P (a b : Fin d → ι) (J : Ideal O),
        P.val.coeff (matrixEntryExponent b a) ∈ J → T P a b ∈ J) ∧
      ∀ (P : homogeneousSubmodule (ι × ι) O d) (L B : Matrix ι ι O),
        T ⟨mvPolynomialSubst L B P.val, P.property.mvPolynomialSubst L B⟩ =
          B.kroneckerPower (Fin d) * T P * L.kroneckerPower (Fin d) := by
  refine exists_trace_dual_kronecker_power_of_dvd _ (fun e he ↦ ?_) hcanc
  obtain ⟨w, hw⟩ := hp.exists_multinomial_mul_eq_prime_pow (e := Fintype.card ι ^ 2 * f)
    hpO univ e (by
    rw [he, card_univ, Fintype.card_prod, ← sq]
    exact Nat.mul_le_mul (Nat.sub_le _ _) hd)
  exact ⟨w, hw.symm⟩

end TauCeti
