/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Generalized eigenspaces of a polynomial in an endomorphism

For an endomorphism `f` of a module over a commutative ring and a polynomial `p`, a vector killed
by `(f - μ) ^ k` is killed by `(p(f) - p(μ)) ^ k`: the generalized eigenspace of `f` at `μ` of
level `k` is contained in that of `p(f)` at `p(μ)`
(`Module.End.genEigenspace_le_genEigenspace_aeval`), and in particular so is the maximal one
(`Module.End.maxGenEigenspace_le_maxGenEigenspace_aeval`). For `p = c X + d` this compares `f` with
`c f + d` (`Module.End.genEigenspace_le_genEigenspace_smul_add_smul_one`). The reason is that
`p - p(μ)` is divisible by `X - μ`, and the quotient evaluated at `f` commutes with `f - μ`. This is
the eigenspace form of the spectral mapping theorem for the characteristic roots of `p(f)`.

The generalized eigenspace of `f` at `μ` of finite level `k` is the kernel of `(X - μ) ^ k`
evaluated at `f` (`Module.End.genEigenspace_nat_eq_ker_aeval`), and on it a polynomial in `f` acts
through its Taylor expansion at `μ` truncated below `k`
(`Module.End.aeval_apply_eq_sum_of_mem_genEigenspace`).

Along a divisibility `p ∣ q`, a vector killed by `p(f)` is killed by `q(f)`
(`Module.End.aeval_apply_eq_zero_of_dvd`), and one killed by a power of `p(f)` is killed by the
same power of `q(f)` (`Module.End.genEigenspace_aeval_zero_le_of_dvd`,
`Module.End.maxGenEigenspace_aeval_zero_le_of_dvd`). An eigenvector of `f²` for `μ` is killed by
`f² - μ` (`Module.End.mem_maxGenEigenspace_aeval_X_sq_sub_C`). Over a field, geometric chains
of roots `q ^ i / d` (`i < k`) cancel from `P` when adjacent roots cancel one step at a time
(`Module.End.aeval_apply_eq_zero_of_eq_prod_mul`).

Conversely, if `p(f)` kills a nonzero vector and `p` is a nonzero polynomial that splits, then some
root of `p` is an eigenvalue of `f`
(`Module.End.exists_isRoot_hasEigenvalue_of_aeval_apply_eq_zero`). So over an algebraically closed
field the eigenvalues of `f ^ n`, for `n ≠ 0`, are the `n`-th powers of those of `f`
(`Module.End.HasEigenvalue.exists_pow_eq`), and on a finite-dimensional space `p(f)` is bijective
exactly when no eigenvalue of `f` is a root of `p` (`Module.End.bijective_aeval_iff`).

For a family of endomorphisms, a multivariate polynomial acts on a joint eigenvector by its value
at the tuple of eigenvalues (`MvPolynomial.algHom_apply_eq_aeval_smul_of_jointEigenvector`).

## References

* P. Deligne, *La conjecture de Weil. I*, Publ. Math. IHÉS 43 (1974), (1.5.1).
-/

public section

open Module MvPolynomial in
/-- If each variable acts on a vector by a scalar, each polynomial acts on that vector by its
value at those scalars. -/
theorem MvPolynomial.algHom_apply_eq_aeval_smul_of_jointEigenvector
    {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (ρ : MvPolynomial ι R →ₐ[R] End R M) {χ : ι → R} {v : M}
    (hχ : ∀ i, ρ (X i) v = χ i • v) (P : MvPolynomial ι R) :
    ρ P v = aeval χ P • v := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [-algebraMap_eq, C_eq_algebraMap, Module.algebraMap_end_apply]
  | add p q hp hq => simp [hp, hq, add_smul]
  | mul_X p i hp => simp [hχ, hp, smul_smul, mul_comm]

open Polynomial

namespace Module.End

/-- The generalized eigenspace of `f` at `μ` of finite level `k` is the kernel of `(X - μ) ^ k`
evaluated at `f`. This is `Module.End.genEigenspace_nat` in terms of a polynomial in `f`. -/
theorem genEigenspace_nat_eq_ker_aeval {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : End R M) (μ : R) (k : ℕ) :
    f.genEigenspace μ k = LinearMap.ker (aeval f ((X - C μ) ^ k)) := by
  rw [genEigenspace_nat, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]

/-- **Polynomials on a generalized eigenspace.** On a vector `v` of the generalized eigenspace of
`f` at `μ` of level `k`, the value of a polynomial `p` at `f` is given by the Taylor expansion of
`p` at `μ`, truncated below `k`: `p(f) v = ∑_{j < k} (D_j p)(μ) • (f - μ)^j v`, with `D_j` the
`j`-th Hasse derivative. -/
theorem aeval_apply_eq_sum_of_mem_genEigenspace {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (p : R[X]) {f : End R M} {μ : R} {k : ℕ} {v : M}
    (hv : v ∈ f.genEigenspace μ k) :
    aeval f p v = ∑ j ∈ Finset.range k, (hasseDeriv j p).eval μ • ((f - μ • 1) ^ j) v := by
  rw [mem_genEigenspace_nat, LinearMap.mem_ker] at hv
  have ht : aeval f p = aeval (f - μ • 1) (taylor μ p) := by
    rw [taylor_apply, aeval_comp, map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      sub_add_cancel]
  rw [ht, aeval_eq_sum_range' (n := max (p.natDegree + 1) k)
    (by rw [natDegree_taylor]; omega), LinearMap.sum_apply]
  -- The terms of order at least `k` vanish on `v`.
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (le_max_right _ _)) fun j _ hj ↦ ?_]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.smul_apply, taylor_coeff]
  · rw [Finset.mem_range, not_lt] at hj
    rw [LinearMap.smul_apply, ← Nat.sub_add_cancel hj, pow_add, mul_apply_eq_comp, hv, map_zero,
      smul_zero]

/-- The generalized eigenspace of an endomorphism `f` at `μ` of level `k` is contained in the
generalized eigenspace of `p(f)` at `p(μ)` of the same level. -/
theorem genEigenspace_le_genEigenspace_aeval {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (f : End R M) (p : R[X]) (μ : R) (k : ℕ∞) :
    f.genEigenspace μ k ≤ (aeval f p).genEigenspace (p.eval μ) k := by
  intro x hx
  obtain ⟨l, hlk, hl⟩ := mem_genEigenspace.1 hx
  -- `p - p(μ)` vanishes at `μ`, so it is `q * (X - μ)` and `p(f) - p(μ) = q(f) * (f - μ)`.
  set q := (p - C (p.eval μ)) /ₘ (X - C μ)
  have hq : p - C (p.eval μ) = q * (X - C μ) := by
    rw [mul_comm, mul_divByMonic_eq_iff_isRoot.2 (by simp)]
  have hpf : aeval f p - p.eval μ • (1 : End R M) = aeval f q * (f - μ • 1) := by
    simpa [Algebra.algebraMap_eq_smul_one] using congrArg (aeval f) hq
  refine mem_genEigenspace.2 ⟨l, hlk, ?_⟩
  have hc : Commute (aeval f q) (f - μ • 1) := by
    have h := (Commute.all q (X - C μ)).map (aeval f)
    rwa [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at h
  rw [LinearMap.mem_ker] at hl ⊢
  rw [hpf, hc.mul_pow, mul_apply_eq_comp, hl, map_zero]

/-- The maximal generalized eigenspace of an endomorphism `f` at `μ` is contained in the maximal
generalized eigenspace of `p(f)` at `p(μ)`. -/
theorem maxGenEigenspace_le_maxGenEigenspace_aeval {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (f : End R M) (p : R[X]) (μ : R) :
    f.maxGenEigenspace μ ≤ (aeval f p).maxGenEigenspace (p.eval μ) :=
  genEigenspace_le_genEigenspace_aeval f p μ ⊤

/-- The generalized eigenspace of an endomorphism `f` at `μ` of level `k` is contained in the
generalized eigenspace of `c f + d` at `c μ + d` of the same level. -/
theorem genEigenspace_le_genEigenspace_smul_add_smul_one {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (f : End R M) (c d μ : R) (k : ℕ∞) :
    f.genEigenspace μ k ≤ (c • f + d • (1 : End R M)).genEigenspace (c * μ + d) k := by
  have h : aeval f (C c * X + C d) = c • f + d • (1 : End R M) := by
    rw [map_add, map_mul, aeval_X, aeval_C, aeval_C, Algebra.smul_def, Algebra.smul_def, mul_one]
  have he : (C c * X + C d).eval μ = c * μ + d := by simp
  rw [← h, ← he]
  exact genEigenspace_le_genEigenspace_aeval f _ μ k

/-- If a nonzero vector is killed by `p(f)` for a nonzero polynomial `p` that splits, then some root
of `p` is an eigenvalue of `f`. The space need not be finite-dimensional. -/
theorem exists_isRoot_hasEigenvalue_of_aeval_apply_eq_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {f : End K V} {p : K[X]} (hp : p.Splits) (hp0 : p ≠ 0) {v : V} (hv : v ≠ 0)
    (h : aeval f p v = 0) : ∃ μ, p.IsRoot μ ∧ f.HasEigenvalue μ := by
  suffices H : ∀ s : Multiset K, aeval f (s.map (X - C ·)).prod v = 0 →
      ∃ μ ∈ s, f.HasEigenvalue μ by
    rw [hp.eq_prod_roots, map_mul, aeval_C, mul_apply_eq_comp, Module.algebraMap_end_apply,
      smul_eq_zero_iff_right (leadingCoeff_ne_zero.2 hp0)] at h
    exact (H _ h).imp fun μ hμ ↦ ⟨isRoot_of_mem_roots hμ.1, hμ.2⟩
  intro s
  induction s using Multiset.induction with
  | empty => exact fun h ↦ absurd (by simpa using h) hv
  | cons μ s ih =>
    intro h
    by_cases hs : aeval f (s.map (X - C ·)).prod v = 0
    · exact (ih hs).imp fun _ ↦ And.imp_left Multiset.mem_cons_of_mem
    · refine ⟨μ, Multiset.mem_cons_self μ s, hasEigenvalue_of_hasEigenvector
        ⟨mem_eigenspace_iff.2 (sub_eq_zero.1 ?_), hs⟩⟩
      simpa [Module.algebraMap_end_apply] using h

/-- Over an algebraically closed field, `p(f)` is bijective on a finite-dimensional space exactly
when no eigenvalue of `f` is a root of `p`. -/
theorem bijective_aeval_iff {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {f : End K V} {p : K[X]} :
    Function.Bijective (aeval f p) ↔ ∀ μ, f.HasEigenvalue μ → p.eval μ ≠ 0 := by
  cases subsingleton_or_nontrivial V with
  | inl h =>
    refine iff_of_true (Function.bijective_of_subsingleton _) fun μ hμ ↦ ?_
    exact absurd (Subsingleton.elim _ _) hμ.exists_hasEigenvector.choose_spec.2
  | inr h =>
    rw [← isUnit_iff, ← spectrum.zero_notMem_iff K, spectrum.map_polynomial_aeval_of_nonempty _ _
      (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional K f)]
    simp [hasEigenvalue_iff_mem_spectrum]

/-- Over an algebraically closed field every eigenvalue of `f ^ n`, for `n ≠ 0`, is the `n`-th power
of an eigenvalue of `f`. The space need not be finite-dimensional. -/
theorem HasEigenvalue.exists_pow_eq {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V]
    [Module K V] {f : End K V} {n : ℕ} (hn : n ≠ 0) {μ : K} (h : (f ^ n).HasEigenvalue μ) :
    ∃ ν, ν ^ n = μ ∧ f.HasEigenvalue ν := by
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  obtain ⟨ν, hν, hf⟩ := exists_isRoot_hasEigenvalue_of_aeval_apply_eq_zero (f := f)
    (IsAlgClosed.splits (X ^ n - C μ)) (X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hn) μ) hv.2
    (by simp [hv.apply_eq_smul, Module.algebraMap_end_apply])
  exact ⟨ν, by simpa [sub_eq_zero] using hν, hf⟩

/-- If `p` divides `q`, a vector killed by `p(f)` is killed by `q(f)`. -/
theorem aeval_apply_eq_zero_of_dvd {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {f : End R M} {p q : R[X]} (hpq : p ∣ q) {v : M} (hv : aeval f p v = 0) :
    aeval f q v = 0 := by
  obtain ⟨r, rfl⟩ := hpq
  rw [mul_comm, map_mul, mul_apply_eq_comp, hv, map_zero]

/-- If `p` divides `q`, a vector killed by `p(f) ^ k` is killed by `q(f) ^ k`. -/
theorem genEigenspace_aeval_zero_le_of_dvd {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (f : End R M) {p q : R[X]} (hpq : p ∣ q) (k : ℕ∞) :
    (aeval f p).genEigenspace 0 k ≤ (aeval f q).genEigenspace 0 k := by
  obtain ⟨r, rfl⟩ := hpq
  intro x hx
  obtain ⟨l, hlk, hl⟩ := mem_genEigenspace.1 hx
  refine mem_genEigenspace.2 ⟨l, hlk, ?_⟩
  rw [LinearMap.mem_ker, zero_smul, sub_zero] at hl ⊢
  rw [mul_comm, map_mul, ((Commute.all r p).map (aeval f)).mul_pow, mul_apply_eq_comp, hl,
    map_zero]

/-- If `p` divides `q`, a vector killed by a power of `p(f)` is killed by a power of `q(f)`. -/
theorem maxGenEigenspace_aeval_zero_le_of_dvd {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (f : End R M) {p q : R[X]} (hpq : p ∣ q) :
    (aeval f p).maxGenEigenspace 0 ≤ (aeval f q).maxGenEigenspace 0 :=
  genEigenspace_aeval_zero_le_of_dvd f hpq ⊤

/-- An eigenvector of `f²` for `μ` is killed by `f² - μ`. -/
theorem mem_maxGenEigenspace_aeval_X_sq_sub_C {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {f : End R M} {μ : R} {v : M} (hv : f (f v) = μ • v) :
    v ∈ (aeval f (X ^ 2 - C μ)).maxGenEigenspace 0 :=
  (mem_maxGenEigenspace _ _ _).2 ⟨1, by simp [sq, hv]⟩

/-- If `P (U)` kills `y` and `(P / (X - c)) (U)` still kills `y` whenever `c ≠ 0` and `q * c` are
both roots of `P`, then any geometric chain `q ^ i / d` (`i < k`) ending below a root `q ^ k / d`
cancels from `P`, provided the powers `q ^ i` are pairwise distinct.

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/LocalGL/SphericalChainLemma.lean`. -/
theorem aeval_apply_eq_zero_of_eq_prod_mul {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {U : End K V} {y : V} {P : K[X]} {q d : K}
    (hq : Function.Injective (q ^ · : ℕ → K)) (aeval_P : aeval U P y = 0)
    (two_roots :
      ∀ {c : K} (F : K[X]), (X - C c) * F = P → P.IsRoot (q * c) → c ≠ 0 →
        aeval U F y = 0)
    (hd : d ≠ 0) (k : ℕ) (R : K[X]) (hroot : P.IsRoot (q ^ k / d))
    (hP : P = (∏ i ∈ Finset.range k, (C d * X - C (q ^ i))) * R) :
    aeval U R y = 0 := by
  have hq0 : q ≠ 0 := fun h0 ↦ by
    have : (1 : ℕ) = 2 := hq (by simp [h0])
    omega
  induction k generalizing R with
  | zero => simpa [hP] using aeval_P
  | succ k ih =>
    simp only [Finset.prod_range_succ, mul_assoc, pow_succ', mul_div_assoc] at hP hroot
    have h_root_k : P.IsRoot (q ^ k / d) := by simp [hP, field]
    have eigen_R : U (aeval U R y) = (d⁻¹ * q ^ k) • aeval U R y := by
      simpa [sub_eq_zero, ← eq_inv_smul_iff₀ hd, smul_smul, -map_pow] using ih _ h_root_k hP
    set Q : K[X] := ∏ i ∈ Finset.range k, (C d * X - C (q ^ i))
    have cancel : (X - C (q ^ k / d)) * (d • Q * R) = P := by
      rw [hP, smul_eq_C_mul]
      have h1 : (X - C (q ^ k / d)) * C d = C d * X - C (q ^ k) := by
        rw [sub_mul, ← map_mul, div_mul_cancel₀ _ hd, mul_comm X]
      linear_combination (Q * R) * h1
    have killed : aeval U Q (aeval U R y) = 0 := by
      simpa [hd] using two_roots _ cancel hroot (div_ne_zero (pow_ne_zero k hq0) hd)
    have eval_ne : Q.eval (d⁻¹ * q ^ k) ≠ 0 := by
      intro h0
      rw [eval_prod, Finset.prod_eq_zero_iff] at h0
      obtain ⟨i, hi, h_eq⟩ := h0
      simp only [Finset.mem_range, eval_sub, eval_mul, eval_C, eval_X, sub_eq_zero] at hi h_eq
      have h_pow : q ^ k = q ^ i := by
        simpa [← mul_assoc, mul_inv_cancel₀ hd] using h_eq
      exact hi.ne' (hq h_pow)
    rwa [Module.End.aeval_apply_of_mem_apply_eq_smul (p := Q) eigen_R,
      smul_eq_zero_iff_right eval_ne] at killed

end Module.End
