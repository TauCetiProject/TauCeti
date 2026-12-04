/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.MahlerBasis.Basic
public import Mathlib.Algebra.Polynomial.Module.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling

/-!
# Polynomial functions in Mahler coordinates

The Mahler coefficient of `x ↦ x ^ k` at index `n` is `n! S(k,n)`, where `S` is the
Stirling number of the second kind. Consequently polynomial functions have finite Mahler
expansions, and their continuous sup norm can be computed as a finite maximum of explicit
linear combinations of their monomial coefficients. This maximum need not be the monomial
Gauss norm.

The monomial formula also holds for `x ↦ x ^ k • a` with values in any complete ultrametric
module with contractive `ℤ_p` action, including torsion modules. No division by factorials is
used. We use Mathlib's `Nat.pow_eq_sum_stirlingSecond_mul_descFactorial` for the change from
powers to descending factorials, and `PadicInt.mahlerEquiv` for the coefficient isometry.

For a normed `ℤ_p`-module `E`, the `E`-valued polynomial functions on `ℤ_p` form the submodule
`TauCeti.PadicInt.polynomialFunctions p E` of `C(ℤ_p, E)`, spanned by the monomials
`x ↦ xᵏ • a`; its elements are the functions `x ↦ ∑ₖ xᵏ • aₖ` of the polynomials with
coefficients in `E` (`TauCeti.PadicInt.mem_polynomialFunctions`, stated with Mathlib's
`PolynomialModule`). For a normed `ℤ_p`-algebra `A`, for instance `A = ℤ_p`, the `A`-valued ones
are exactly the functions of polynomials in `A[X]`
(`TauCeti.PadicInt.mem_polynomialFunctions_iff_exists_polynomial`). The submodule is stable under
scalars acting continuously and commuting with `ℤ_p`, such as `ℚ_p`
(`TauCeti.PadicInt.smul_mem_polynomialFunctions`).
Its elements have only finitely many nonzero Mahler coefficients. When `E` is moreover a
`ℚ_p`-vector space the converse holds, since `x ↦ (x choose n) • a` is the polynomial function
`x ↦ x (x - 1) ⋯ (x - n + 1) • (n!⁻¹ • a)`
(`TauCeti.PadicInt.mem_polynomialFunctions_iff_eventually_mahlerEquiv_eq_zero`).
-/

public section

open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap

variable {p : ℕ} [Fact p.Prime]

namespace TauCeti

/-- The finite Mahler expansion of a monomial, with Stirling coefficients. -/
theorem id_pow_eq_sum_stirlingSecond_smul_mahler (k : ℕ) :
    (ContinuousMap.id ℤ_[p]) ^ k = ∑ n ∈ Finset.range (k + 1),
      (n.factorial * k.stirlingSecond n) • mahler n := by
  apply DFunLike.coe_injective
  apply PadicInt.denseRange_natCast.equalizer (map_continuous _) (map_continuous _)
  funext m
  have h := congrArg (Nat.cast : ℕ → ℤ_[p])
    (Nat.pow_eq_sum_stirlingSecond_mul_descFactorial m k)
  simpa [mahler_natCast_eq, Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc, mul_comm, mul_left_comm]
    using h

end TauCeti

namespace PadicInt

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]

/-- The finite Mahler expansion of a module-valued monomial. -/
theorem pow_smul_eq_sum_mahlerTerm (k : ℕ) (a : E) :
    (ContinuousMap.id ℤ_[p]) ^ k • ContinuousMap.const ℤ_[p] a =
      ∑ n ∈ Finset.range (k + 1), mahlerTerm ((n.factorial * k.stirlingSecond n) • a) n := by
  rw [TauCeti.id_pow_eq_sum_stirlingSecond_smul_mahler, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro n _
  apply ContinuousMap.ext
  intro x
  simp only [ContinuousMap.smul_apply', ContinuousMap.smul_apply, ContinuousMap.const_apply,
    mahlerTerm_apply]
  rw [smul_assoc, smul_comm (n.factorial * k.stirlingSecond n) ((mahler n) x) a]

variable [IsUltrametricDist E] [CompleteSpace E]

/-- The Mahler coordinates of a module-valued monomial are the Stirling coefficients,
acting on its value `a`. This includes coordinates beyond the degree, where `S(k,n) = 0`. -/
@[simp]
theorem mahlerEquiv_pow_smul_apply (k n : ℕ) (a : E) :
    mahlerEquiv E ((ContinuousMap.id ℤ_[p]) ^ k • ContinuousMap.const ℤ_[p] a) n =
      (n.factorial * k.stirlingSecond n) • a := by
  rw [pow_smul_eq_sum_mahlerTerm]
  simp only [map_sum, mahlerEquiv_mahlerTerm, sum_single_apply]
  by_cases hn : n < k + 1
  · simp [hn]
  · simp [hn, Nat.stirlingSecond_eq_zero_of_lt (by omega : k < n)]

/-- The Mahler coefficient of the scalar monomial `x ^ k` is `n! S(k,n)`. -/
@[simp]
theorem mahlerEquiv_id_pow_apply (k n : ℕ) :
    mahlerEquiv ℤ_[p] ((ContinuousMap.id ℤ_[p]) ^ k) n =
      (n.factorial * k.stirlingSecond n : ℕ) := by
  simpa using mahlerEquiv_pow_smul_apply (p := p) k n (1 : ℤ_[p])

end PadicInt

namespace Polynomial

/-- The Mahler coefficients of a polynomial function are the factorial-weighted Stirling
transform of its monomial coefficients. -/
theorem mahlerEquiv_toContinuousMap_apply (P : ℤ_[p][X]) (n : ℕ) :
    PadicInt.mahlerEquiv ℤ_[p] P.toContinuousMap n =
      ∑ k ∈ P.support, P.coeff k * (n.factorial * k.stirlingSecond n : ℕ) := by
  have hP : P.toContinuousMap = ∑ k ∈ P.support,
      P.coeff k • (ContinuousMap.id ℤ_[p]) ^ k := by
    apply ContinuousMap.ext
    intro x
    simpa [Polynomial.sum, ContinuousMap.smul_apply] using P.eval_eq_sum (x := x)
  rw [hP]
  simp [PadicInt.mahlerEquiv_id_pow_apply]

/-- A polynomial has no Mahler coefficients above its degree, including the zero polynomial. -/
theorem mahlerEquiv_toContinuousMap_eq_zero_of_natDegree_lt (P : ℤ_[p][X]) {n : ℕ}
    (hn : P.natDegree < n) : PadicInt.mahlerEquiv ℤ_[p] P.toContinuousMap n = 0 := by
  rw [mahlerEquiv_toContinuousMap_apply]
  exact Finset.sum_eq_zero fun k hk ↦ by
    simp [Nat.stirlingSecond_eq_zero_of_lt ((le_natDegree_of_mem_supp k hk).trans_lt hn)]

/-- The continuous sup norm of a polynomial is the finite maximum of the norms of its
factorial-weighted Stirling coefficients, not in general of its monomial coefficients. -/
theorem nnnorm_toContinuousMap_eq_sup_stirlingSecond (P : ℤ_[p][X]) :
    ‖P.toContinuousMap‖₊ = (Finset.range (P.natDegree + 1)).sup fun n ↦
      ‖∑ k ∈ P.support, P.coeff k * (n.factorial * k.stirlingSecond n : ℕ)‖₊ := by
  have hfinite : PadicInt.mahlerEquiv ℤ_[p] P.toContinuousMap =
      ∑ n ∈ Finset.range (P.natDegree + 1),
        single n (PadicInt.mahlerEquiv ℤ_[p] P.toContinuousMap n) := by
    ext n
    rw [sum_single_apply]
    by_cases hn : n < P.natDegree + 1
    · simp [hn]
    · simp [hn, mahlerEquiv_toContinuousMap_eq_zero_of_natDegree_lt P (by omega :
        P.natDegree < n)]
  rw [← (PadicInt.mahlerEquiv ℤ_[p]).nnNorm_map P.toContinuousMap, hfinite,
    nnnorm_sum_single]
  simp only [mahlerEquiv_toContinuousMap_apply]

end Polynomial

/-! ### The space of polynomial functions -/

namespace TauCeti.PadicInt

open Filter _root_.PadicInt
open scoped Polynomial

section PolynomialFunctions

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]

variable (p E) in
/-- The `E`-valued polynomial functions on `ℤ_p`: the `ℤ_p`-span of the monomials `x ↦ xᵏ • a`.
They are the functions `x ↦ ∑ₖ xᵏ • aₖ` of the polynomials with coefficients in `E`
(`TauCeti.PadicInt.mem_polynomialFunctions`); for `E = ℤ_p`, the functions of the polynomials in
`ℤ_p[X]` (`TauCeti.PadicInt.mem_polynomialFunctions_self_iff`).
When `E` is a `ℚ_p`-vector space they are exactly the continuous functions with only finitely many
nonzero Mahler coefficients
(`TauCeti.PadicInt.mem_polynomialFunctions_iff_eventually_mahlerEquiv_eq_zero`). -/
noncomputable def polynomialFunctions : Submodule ℤ_[p] C(ℤ_[p], E) :=
  Submodule.span ℤ_[p] <| Set.range fun ka : ℕ × E ↦
    (ContinuousMap.id ℤ_[p]) ^ ka.1 • ContinuousMap.const ℤ_[p] ka.2

/-- The monomial `x ↦ xᵏ • a` is a polynomial function. -/
theorem pow_smul_const_mem_polynomialFunctions (k : ℕ) (a : E) :
    (ContinuousMap.id ℤ_[p]) ^ k • ContinuousMap.const ℤ_[p] a ∈ polynomialFunctions p E :=
  Submodule.subset_span ⟨(k, a), rfl⟩

/-- A continuous function `f : ℤ_p → E` is a polynomial function exactly when it is
`x ↦ ∑ₖ xᵏ • aₖ` for a polynomial `∑ₖ aₖ Xᵏ` with coefficients in `E`. -/
theorem mem_polynomialFunctions {f : C(ℤ_[p], E)} :
    f ∈ polynomialFunctions p E ↔
      ∃ P : PolynomialModule ℤ_[p] E, ∀ x, f x = PolynomialModule.eval x P := by
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨⟨k, a⟩, rfl⟩ := hf
      exact ⟨PolynomialModule.single ℤ_[p] k a, fun x ↦ by simp⟩
    | zero => exact ⟨0, fun x ↦ by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨P, hP⟩ := hf
      obtain ⟨Q, hQ⟩ := hg
      exact ⟨P + Q, fun x ↦ by simp [hP, hQ]⟩
    | smul c f _ hf =>
      obtain ⟨P, hP⟩ := hf
      exact ⟨c • P, fun x ↦ by simp [hP]⟩
  · rintro ⟨P, hfP⟩
    have key (Q : PolynomialModule ℤ_[p] E) :
        ∃ g ∈ polynomialFunctions p E, ∀ x, g x = PolynomialModule.eval x Q := by
      induction Q using PolynomialModule.induction_linear with
      | zero => exact ⟨0, zero_mem _, fun x ↦ by simp⟩
      | add P Q ihP ihQ =>
        obtain ⟨g, hg, hgP⟩ := ihP
        obtain ⟨g', hg', hgQ⟩ := ihQ
        exact ⟨g + g', add_mem hg hg', fun x ↦ by simp [hgP, hgQ]⟩
      | single k a =>
        exact ⟨_, pow_smul_const_mem_polynomialFunctions k a, fun x ↦ by simp⟩
    obtain ⟨g, hg, hgP⟩ := key P
    convert hg
    exact ContinuousMap.ext fun x ↦ (hfP x).trans (hgP x).symm

/-- The function `x ↦ P(x) • a` of a polynomial `P ∈ ℤ_p[X]` and a vector `a` is a polynomial
function. -/
theorem _root_.Polynomial.toContinuousMap_smul_const_mem_polynomialFunctions (P : ℤ_[p][X])
    (a : E) : P.toContinuousMap • ContinuousMap.const ℤ_[p] a ∈ polynomialFunctions p E := by
  have hP : P.toContinuousMap = ∑ k ∈ P.support, P.coeff k • (ContinuousMap.id ℤ_[p]) ^ k := by
    refine ContinuousMap.ext fun x ↦ ?_
    simpa [Polynomial.sum, ContinuousMap.smul_apply] using P.eval_eq_sum (x := x)
  rw [hP, Finset.sum_smul]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  have hk : (P.coeff k • (ContinuousMap.id ℤ_[p]) ^ k) • ContinuousMap.const ℤ_[p] a =
      P.coeff k • ((ContinuousMap.id ℤ_[p]) ^ k • ContinuousMap.const ℤ_[p] a) :=
    ContinuousMap.ext fun x ↦ by simp [mul_smul]
  rw [hk]
  exact Submodule.smul_mem _ _ (pow_smul_const_mem_polynomialFunctions k a)

/-- The function of a polynomial in `ℤ_p[X]` is a polynomial function. -/
theorem _root_.Polynomial.toContinuousMap_mem_polynomialFunctions (P : ℤ_[p][X]) :
    P.toContinuousMap ∈ polynomialFunctions p ℤ_[p] := by
  simpa using P.toContinuousMap_smul_const_mem_polynomialFunctions (1 : ℤ_[p])

/-- For a normed `ℤ_p`-algebra `A`, the function `x ↦ P(x)` on `ℤ_p` of a polynomial `P ∈ A[X]`
is a polynomial function. -/
theorem _root_.Polynomial.toContinuousMap_comp_algebraMap_mem_polynomialFunctions {A : Type*}
    [NormedRing A] [Algebra ℤ_[p] A] [IsBoundedSMul ℤ_[p] A] (P : A[X]) :
    P.toContinuousMap.comp ⟨algebraMap ℤ_[p] A, continuous_algebraMap ℤ_[p] A⟩ ∈
      polynomialFunctions p A := by
  have hP : P.toContinuousMap.comp ⟨algebraMap ℤ_[p] A, continuous_algebraMap ℤ_[p] A⟩ =
      ∑ k ∈ P.support, (ContinuousMap.id ℤ_[p]) ^ k • ContinuousMap.const ℤ_[p] (P.coeff k) := by
    refine ContinuousMap.ext fun x ↦ ?_
    simp only [ContinuousMap.comp_apply, Polynomial.toContinuousMap_apply, ContinuousMap.coe_mk,
      ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply', ContinuousMap.pow_apply,
      ContinuousMap.id_apply, ContinuousMap.const_apply, P.eval_eq_sum, Polynomial.sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Algebra.smul_def, Algebra.commutes, map_pow]
  rw [hP]
  exact Submodule.sum_mem _ fun k _ ↦ pow_smul_const_mem_polynomialFunctions k _

/-- For a normed `ℤ_p`-algebra `A`, the `A`-valued polynomial functions on `ℤ_p` are exactly the
functions `x ↦ P(x)` of the polynomials `P ∈ A[X]`. -/
theorem mem_polynomialFunctions_iff_exists_polynomial {A : Type*} [NormedRing A]
    [Algebra ℤ_[p] A] [IsBoundedSMul ℤ_[p] A] {f : C(ℤ_[p], A)} :
    f ∈ polynomialFunctions p A ↔ ∃ P : A[X],
      f = P.toContinuousMap.comp ⟨algebraMap ℤ_[p] A, continuous_algebraMap ℤ_[p] A⟩ := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨⟨k, a⟩, rfl⟩ := hf
      refine ⟨Polynomial.monomial k a, ContinuousMap.ext fun x ↦ ?_⟩
      simpa [Algebra.smul_def] using Algebra.commutes (x ^ k) a
    | zero => exact ⟨0, ContinuousMap.ext fun x ↦ by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨P, rfl⟩ := hf
      obtain ⟨Q, rfl⟩ := hg
      exact ⟨P + Q, ContinuousMap.ext fun x ↦ by simp⟩
    | smul c f _ hf =>
      obtain ⟨P, rfl⟩ := hf
      exact ⟨c • P, ContinuousMap.ext fun x ↦ by simp⟩
  · rintro ⟨P, rfl⟩
    exact P.toContinuousMap_comp_algebraMap_mem_polynomialFunctions

/-- The `ℤ_p`-valued polynomial functions on `ℤ_p` are exactly the functions of the polynomials
in `ℤ_p[X]`. -/
theorem mem_polynomialFunctions_self_iff {f : C(ℤ_[p], ℤ_[p])} :
    f ∈ polynomialFunctions p ℤ_[p] ↔ ∃ P : ℤ_[p][X], f = P.toContinuousMap := by
  rw [mem_polynomialFunctions_iff_exists_polynomial]
  exact exists_congr fun P ↦ by
    rw [show (⟨algebraMap ℤ_[p] ℤ_[p], continuous_algebraMap ℤ_[p] ℤ_[p]⟩ : C(ℤ_[p], ℤ_[p])) =
      ContinuousMap.id ℤ_[p] from ContinuousMap.ext fun x ↦ rfl, ContinuousMap.comp_id]

/-- The polynomial functions are stable under scalars acting continuously on `E` and commuting
with `ℤ_p`, for instance under `ℚ_p` when `E` is a `ℚ_p`-Banach space. -/
theorem smul_mem_polynomialFunctions {S : Type*} [DistribSMul S E] [ContinuousConstSMul S E]
    [SMulCommClass ℤ_[p] S E] (s : S) {f : C(ℤ_[p], E)} (hf : f ∈ polynomialFunctions p E) :
    s • f ∈ polynomialFunctions p E := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨k, a⟩, rfl⟩ := hf
    convert pow_smul_const_mem_polynomialFunctions k (s • a) using 1
    exact ContinuousMap.ext fun x ↦ by simpa using (smul_comm (x ^ k) s a).symm
  | zero =>
    convert zero_mem (polynomialFunctions p E) using 1
    exact ContinuousMap.ext fun x ↦ by simp
  | add f g _ _ hf hg =>
    convert add_mem hf hg using 1
    exact ContinuousMap.ext fun x ↦ by simp
  | smul c f _ hf =>
    convert Submodule.smul_mem _ c hf using 1
    exact ContinuousMap.ext fun x ↦ by simpa using (smul_comm c s (f x)).symm

/-- The Mahler term `x ↦ (x choose n) • a` is a polynomial function when `E` is a `ℚ_p`-module:
it is `x ↦ x (x - 1) ⋯ (x - n + 1) • (n!⁻¹ • a)`. -/
theorem mahlerTerm_mem_polynomialFunctions [Module ℚ_[p] E] (a : E) (n : ℕ) :
    mahlerTerm a n ∈ polynomialFunctions p E := by
  have ha : n.factorial • (((n.factorial : ℚ_[p]))⁻¹ • a) = a := by
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p], smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_smul]
  have hterm : mahlerTerm a n = (descPochhammer ℤ_[p] n).toContinuousMap •
      ContinuousMap.const ℤ_[p] (((n.factorial : ℚ_[p]))⁻¹ • a) := by
    rw [← TauCeti.factorial_smul_mahler]
    ext x
    simp only [mahlerTerm_apply, ContinuousMap.smul_apply', ContinuousMap.smul_apply,
      ContinuousMap.const_apply, smul_assoc]
    rw [smul_comm n.factorial, ha]
  rw [hterm]
  exact Polynomial.toContinuousMap_smul_const_mem_polynomialFunctions _ _

variable [IsUltrametricDist E] [CompleteSpace E]

/-- A polynomial function has only finitely many nonzero Mahler coefficients. -/
theorem eventually_mahlerEquiv_eq_zero_of_mem_polynomialFunctions {f : C(ℤ_[p], E)}
    (hf : f ∈ polynomialFunctions p E) : ∀ᶠ n in atTop, mahlerEquiv E f n = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨k, a⟩, rfl⟩ := hf
    filter_upwards [eventually_gt_atTop k] with n hn
    simp [Nat.stirlingSecond_eq_zero_of_lt hn]
  | zero => simp
  | add f g _ _ hf hg =>
    filter_upwards [hf, hg] with n hfn hgn
    simp [hfn, hgn]
  | smul c f _ hf =>
    filter_upwards [hf] with n hn
    simp [hn]

/-- **Polynomial functions in Mahler coordinates.** For a `ℚ_p`-module `E`, a continuous function
`f : ℤ_p → E` is a polynomial function exactly when only finitely many of its Mahler coefficients
are nonzero. -/
theorem mem_polynomialFunctions_iff_eventually_mahlerEquiv_eq_zero [Module ℚ_[p] E]
    {f : C(ℤ_[p], E)} :
    f ∈ polynomialFunctions p E ↔ ∀ᶠ n in atTop, mahlerEquiv E f n = 0 := by
  refine ⟨eventually_mahlerEquiv_eq_zero_of_mem_polynomialFunctions, fun hf ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hf
  have hsum : f = ∑ n ∈ Finset.range N, mahlerTerm (mahlerEquiv E f n) n := by
    refine (mahlerEquiv E).injective (ZeroAtInftyContinuousMap.ext fun n ↦ ?_)
    simp only [map_sum, mahlerEquiv_mahlerTerm, sum_single_apply, Finset.mem_range]
    split_ifs with hn
    · rfl
    · exact hN n (not_lt.mp hn)
  rw [hsum]
  exact Submodule.sum_mem _ fun n _ ↦ mahlerTerm_mem_polynomialFunctions _ n

end PolynomialFunctions

end TauCeti.PadicInt

-- The square has Mahler expansion `binom(x,1) + 2 binom(x,2)`.
example : PadicInt.mahlerEquiv ℤ_[p] ((ContinuousMap.id ℤ_[p]) ^ 2) =
    single 1 1 + single 2 2 := by
  ext n
  rw [PadicInt.mahlerEquiv_id_pow_apply]
  by_cases h : n ≤ 2
  · interval_cases n <;> norm_num [Nat.stirlingSecond, single_apply]
  · simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : 2 < n),
      show n ≠ 1 by omega, show n ≠ 2 by omega]
