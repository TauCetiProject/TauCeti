/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.LinearMap
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Analysis.RCLike.Sum
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Data.Nat.Factorization.Basic
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.Eigenspace.Split
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Trace.IsIntegral
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.RingTheory.IntegralClosure.Quotient
import TauCeti.RingTheory.RootsOfUnity.Complex

/-!
# Endomorphisms of finite order

An endomorphism `f` with `f ^ n = 1` is annihilated by `X ^ n - 1`. Two consequences are recorded
here: every eigenvalue of `f` is an `n`-th root of unity when the module is torsion-free over an
integral domain, and so is every root of its characteristic polynomial when the module is moreover
finite and free; and if `n` is invertible in the coefficient field then `f` is semisimple, because
`X ^ n - 1` is then squarefree.

If `f ^ a = f ^ b` with `a ≠ b`, then `f` is integral over any ring `R` below `k`, and so is its
trace. Finite order is the case `b = 0`: the trace of an endomorphism of finite order is an
algebraic integer over **any** field. Over a commutative ring the trace of an endomorphism of finite
order is still integral over `ℤ`; this reduces to the case of a field by passing to the quotients by
the minimal primes.

Over an algebraically closed field semisimplicity is diagonalizability, so the eigenspaces of such
an `f` decompose the space. Every power of `f` acts on the `μ`-eigenspace as the scalar `μ ^ m`,
which turns the trace of `f ^ m` into the sum `∑ μ, dim(V_μ) * μ ^ m` over the eigenvalues.

Over an algebraically closed field in which the order `n` is invertible, the eigenvalues of `f`
determine its order: `X ^ n - 1` is separable, so the eigenspaces span the space, in any dimension,
and `f ^ m = 1` as soon as every eigenvalue is an `m`-th root of unity. In particular every
prime power dividing the order of `f` divides the order of some eigenvalue.

Without semisimplicity the trace of `f ^ m` is still the sum of `μ ^ m` over the roots `μ` of the
characteristic polynomial of `f`, counted with multiplicity
(`Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits`). That sum is what makes the trace transform
predictably under a ring endomorphism `σ` of the coefficient field: the multiplicities are natural
numbers and so are fixed by `σ`, so if `σ` raises every `n`-th root of unity to the `j`-th power
then `σ (tr f) = tr (f ^ j)`, whether or not `n` is invertible in the field. Over `ℂ` complex
conjugation is such a `σ`, with `j = n - 1`, since it sends a root of unity `μ` to
`μ⁻¹ = μ ^ (n - 1)`; that instance is the source of `conj (χ g) = χ g⁻¹` for characters of complex
representations.

The results are stated in the `Module.End` namespace, so they are available through dot notation
on endomorphisms.

## Main results

* `Module.End.exists_int_eq_mul_of_hasEigenvalue_of_pow_eq_one`: an eigenvalue
  `exp (2 π i r)` of an endomorphism satisfying `M ^ n = 1` gives an integer `n * r`,
  including `n = 0`, without a finite-dimensionality or semisimplicity hypothesis.
* `Module.End.pow_eq_one_of_hasEigenvalue`: for a torsion-free module over an integral domain, the
  eigenvalues of an endomorphism of finite order `n` are `n`-th roots of unity.
* `Module.End.pow_eq_one_of_isRoot_charpoly`: for a finite free module over an integral domain, the
  roots of the characteristic polynomial of an endomorphism of finite order `n` are `n`-th roots of
  unity.
* `Module.End.isSemisimple_of_pow_eq_one`: an endomorphism of finite order `n`, with `n`
  invertible in the field, is semisimple.
* `Module.End.pow_eq_one_of_forall_hasEigenvalue`: over an algebraically closed field, an
  endomorphism of invertible finite order whose eigenvalues are all `m`-th roots of unity satisfies
  `f ^ m = 1`.
* `Module.End.exists_hasEigenvalue_pow_dvd_orderOf`: over an algebraically closed field, every
  prime power dividing the invertible order of an endomorphism divides the order of one of its
  eigenvalues.
* `Module.End.isIntegral_trace_of_pow_eq_one`: over any field, the trace of an endomorphism of
  finite order is integral over `ℤ`.
* `Module.End.isIntegral_trace_of_isOfFinOrder`: over any commutative ring, the trace of an
  endomorphism of finite order is integral over `ℤ`.
* `Module.End.isIntegral_trace_of_pow_eq_pow`: an endomorphism with two equal distinct powers
  has trace integral over every ring below the field.
* `Module.End.trace_pow_eq_sum_eigenvalue_pow`: over an algebraically closed field, the trace of
  `f ^ m` is the sum of the `m`-th powers of the eigenvalues of `f`, weighted by the dimensions of
  the eigenspaces.
* `Module.End.map_trace_eq_trace_pow`: over an algebraically closed field, a ring endomorphism
  raising every `n`-th root of unity to the `j`-th power sends the trace of an endomorphism of
  finite order `n` to the trace of its `j`-th power, with no condition on the characteristic.
* `Module.End.conj_trace_eq_trace_pow_sub_one`: over `ℂ`, the conjugate of the trace of an
  endomorphism of finite order `n` is the trace of its inverse `f ^ (n - 1)`.
* `Module.End.map_conj_charpoly_eq_charpoly_pow_sub_one`: over `ℂ`, the complex conjugate of the
  characteristic polynomial of an endomorphism of finite order `n` is the characteristic
  polynomial of its inverse `f ^ (n - 1)`.
* `Module.End.exists_eq_smul_of_norm_trace_eq_finrank`: over `ℂ`, an endomorphism of finite order
  whose trace has absolute value the dimension **is a scalar**, the scalar being a root of unity.
  The trace is the sum of `finrank ℂ V` many roots of unity, so that absolute value is the largest
  it can take, and it is attained only when the eigenvalues all coincide.
* `Module.End.trace_eq_finrank_iff`: over any field of characteristic zero, an endomorphism of
  finite order has trace equal to the dimension **exactly when it is the identity**. Over an
  algebraic closure the eigenvalues are `finrank k V` many roots of unity, and such a sum is
  `finrank k V` only when each of them is `1`.
-/

public section

open Module Polynomial

universe u w

namespace Module.End

section CommRing

variable {R : Type u} {M : Type w} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every power of `f` maps each eigenspace of `f` to itself. -/
theorem mapsTo_pow_eigenspace (f : End R M) (μ : R) (m : ℕ) :
    Set.MapsTo (f ^ m) (f.eigenspace μ) (f.eigenspace μ) :=
  mapsTo_genEigenspace_of_comm (Commute.self_pow f m) μ 1

variable [IsDomain R]

/-- Every eigenvalue of an endomorphism `f` with `f ^ n = 1` is an `n`-th root of unity. -/
theorem pow_eq_one_of_hasEigenvalue [IsTorsionFree R M] {f : End R M} {n : ℕ} (hf : f ^ n = 1)
    {μ : R} (hμ : f.HasEigenvalue μ) : μ ^ n = 1 := by
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have h := hx.pow_apply n
  rw [hf, one_apply_eq_self] at h
  exact smul_left_injective R hx.2 (h.symm.trans (one_smul R x).symm)

/-- Every root of the characteristic polynomial of an endomorphism `f` with `f ^ n = 1` is an
`n`-th root of unity. -/
theorem pow_eq_one_of_isRoot_charpoly [Module.Free R M] [Module.Finite R M] {f : End R M} {n : ℕ}
    (hf : f ^ n = 1) {μ : R} (hμ : f.charpoly.IsRoot μ) : μ ^ n = 1 :=
  pow_eq_one_of_hasEigenvalue hf ((f.hasEigenvalue_iff_isRoot_charpoly μ).2 hμ)

/-- Every characteristic root of a finite-order endomorphism is a root of unity. -/
theorem isOfFinOrder_of_isRoot_charpoly [Module.Free R M] [Module.Finite R M] {f : End R M}
    (hf : IsOfFinOrder f) {μ : R} (hμ : f.charpoly.IsRoot μ) : IsOfFinOrder μ := by
  obtain ⟨n, hn, h⟩ := hf.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, pow_eq_one_of_isRoot_charpoly h hμ⟩

end CommRing

variable {k : Type u} {V : Type w} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

omit [FiniteDimensional k V] in
/-- **An endomorphism with two equal distinct powers has integral trace**: if `f ^ a = f ^ b` with
`a ≠ b`, then the trace of `f` is integral over every ring `R` below `k`. If `V` is not
finite-dimensional, `LinearMap.trace` is `0` by convention, so the statement holds trivially. -/
theorem isIntegral_trace_of_pow_eq_pow {R : Type*} [CommRing R] [Algebra R k] {f : End k V}
    {a b : ℕ} (hab : a ≠ b) (h : f ^ a = f ^ b) : IsIntegral R (LinearMap.trace k V f) := by
  by_cases hfin : Module.Finite k V
  swap
  · rw [TauCeti.LinearMap.trace_eq_zero_of_not_finite hfin, LinearMap.zero_apply]
    exact isIntegral_zero
  wlog hlt : a < b generalizing a b
  · exact this hab.symm h.symm (hab.lt_or_gt.resolve_left hlt)
  -- The matrix of `f` is killed by the monic polynomial `X ^ b - X ^ a` over `R`.
  have : Nontrivial R := (algebraMap R k).domain_nontrivial
  let bs := Module.Free.chooseBasis k V
  have hM : IsIntegral R (LinearMap.toMatrixAlgEquiv bs f) := by
    refine ⟨X ^ b - X ^ a, monic_X_pow_sub (by rw [degree_X_pow]; exact_mod_cast hlt), ?_⟩
    simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, ← map_pow, h]
  rw [LinearMap.trace_eq_matrix_trace k bs]
  exact Matrix.isIntegral_trace hM

omit [FiniteDimensional k V] in
/-- **The trace of an endomorphism of finite order is an algebraic integer**, over an arbitrary
field: if `f ^ n = 1` with `n ≠ 0`, then the trace of `f` is integral over `ℤ`. -/
theorem isIntegral_trace_of_pow_eq_one {f : End k V} {n : ℕ} (hn : n ≠ 0) (hf : f ^ n = 1) :
    IsIntegral ℤ (LinearMap.trace k V f) :=
  isIntegral_trace_of_pow_eq_pow hn (by rwa [pow_zero])

/-- The trace of an endomorphism of finite order of a module over a commutative ring `R` is integral
over `ℤ`. If the module is not finite and free, the trace is `0` by the convention of
`LinearMap.trace`. If `R` is a field see also `Module.End.isIntegral_trace_of_pow_eq_one`. -/
theorem isIntegral_trace_of_isOfFinOrder {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {f : Module.End R M} (hf : IsOfFinOrder f) : IsIntegral ℤ (LinearMap.trace R M f) := by
  obtain ⟨n, hn, hfn⟩ := hf.exists_pow_eq_one
  by_cases hV : ∃ s : Finset M, Nonempty (Module.Basis s R M)
  swap
  · rw [TauCeti.LinearMap.trace_eq_zero_of_not_exists_basis hV, LinearMap.zero_apply]
    exact isIntegral_zero
  obtain ⟨t, ⟨b⟩⟩ := hV
  have : Module.Free R M := .of_basis b
  have : Module.Finite R M := .of_basis b
  refine TauCeti.isIntegral_of_forall_isMinimalPrime fun P hP ↦ ?_
  have : P.IsPrime := hP.isPrime
  -- Extend scalars to a fraction field `K` of `R ⧸ P`. It is kept abstract, because the instances
  -- of `FractionRing` give it a second structure of a `ℤ`-algebra.
  obtain ⟨K, _, _, _⟩ : ∃ (K : Type _) (_ : Field K) (_ : Algebra (R ⧸ P) K),
      IsFractionRing (R ⧸ P) K :=
    ⟨FractionRing (R ⧸ P), inferInstance, inferInstance, inferInstance⟩
  let : Algebra R K := Algebra.compHom K (Ideal.Quotient.mk P)
  have hinj : Function.Injective (algebraMap (R ⧸ P) K) := IsFractionRing.injective _ K
  have hfK : f.baseChange K ^ n = 1 := by
    rw [← LinearMap.baseChange_pow, hfn, Module.End.one_eq_id, LinearMap.baseChange_id,
      Module.End.one_eq_id]
  have h := isIntegral_trace_of_pow_eq_one hn.ne' hfK
  rw [LinearMap.trace_baseChange] at h
  exact (isIntegral_algHom_iff (algebraMap (R ⧸ P) K).toIntAlgHom hinj).1 h

omit [FiniteDimensional k V] in
/-- An endomorphism `f` with `f ^ n = 1` for some `n` invertible in `k` is semisimple, because it
is annihilated by the squarefree polynomial `X ^ n - 1`. -/
theorem isSemisimple_of_pow_eq_one {f : End k V} {n : ℕ} (hn : (n : k) ≠ 0) (hf : f ^ n = 1) :
    f.IsSemisimple := by
  refine End.isSemisimple_of_squarefree_aeval_eq_zero (p := X ^ n - 1) ?_ ?_
  · simpa using (Polynomial.separable_X_pow_sub_C (1 : k) hn one_ne_zero).squarefree
  · simp [hf]

section Eigenspace

variable {f : End k V} {n : ℕ}

omit [FiniteDimensional k V] in
/-- The trace of `f ^ m` on the `μ`-eigenspace of `f` is `finrank k (f.eigenspace μ) * μ ^ m`,
because `f ^ m` acts there as the scalar `μ ^ m`. If the eigenspace is not finite-dimensional, both
`LinearMap.trace` and `finrank` are `0` by convention, so both sides vanish. -/
theorem trace_pow_restrict_eigenspace (f : End k V) (μ : k) (m : ℕ) :
    LinearMap.trace k _ ((f ^ m).restrict (mapsTo_pow_eigenspace f μ m)) =
      (finrank k (f.eigenspace μ) : k) * μ ^ m := by
  by_cases hfin : Module.Finite k (f.eigenspace μ)
  swap
  · simp [TauCeti.LinearMap.trace_eq_zero_of_not_finite hfin, Module.finrank_of_not_finite hfin]
  have hrestrict : (f ^ m).restrict (mapsTo_pow_eigenspace f μ m) = μ ^ m • LinearMap.id := by
    ext x
    refine (LinearMap.coe_restrict_apply _ x).trans ?_
    simpa using End.aeval_apply_of_mem_apply_eq_smul (p := X ^ m)
        (End.mem_eigenspace_iff.1 x.property)
  rw [hrestrict, map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]

variable [IsAlgClosed k]

/-- **The eigenspaces of an endomorphism of finite order decompose the space**, `n` being invertible
in the algebraically closed field `k`: such an `f` is semisimple, hence diagonalizable. -/
theorem isInternal_eigenspace_of_pow_eq_one [DecidableEq k] (hn : (n : k) ≠ 0) (hf : f ^ n = 1) :
    DirectSum.IsInternal f.eigenspace :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top f.eigenspaces_iSupIndep
    (isSemisimple_of_pow_eq_one hn hf).iSup_eigenspace_eq_top

/-- **The trace of a power of an endomorphism of finite order is the weighted sum of the powers of
its eigenvalues**: `tr (f ^ m) = ∑ μ, dim(V_μ) * μ ^ m`, the sum being over the eigenvalues of `f`.
The hypothesis `(n : k) ≠ 0` makes `f` diagonalizable, so that the eigenspaces already exhaust the
space. -/
theorem trace_pow_eq_sum_eigenvalue_pow (hn : (n : k) ≠ 0) (hf : f ^ n = 1) (m : ℕ) :
    LinearMap.trace k V (f ^ m) =
      ∑ μ ∈ (End.finite_hasEigenvalue f).toFinset, (finrank k (f.eigenspace μ) : k) * μ ^ m := by
  classical
  rw [LinearMap.trace_eq_sum_trace_restrict' (isInternal_eigenspace_of_pow_eq_one hn hf)
    (End.finite_hasEigenvalue f) (mapsTo_pow_eigenspace f · m)]
  exact Finset.sum_congr rfl fun μ _ => trace_pow_restrict_eigenspace f μ m

omit [FiniteDimensional k V] in
/-- **A ring endomorphism raising the roots of unity to the `j`-th power raises an endomorphism of
finite order to the `j`-th power, as far as the trace can see**: if `f ^ n = 1` and `σ μ = μ ^ j`
for every `n`-th root of unity `μ`, then `σ (tr f) = tr (f ^ j)`. For finite-dimensional `V`, both
sides are the sum of `μ ^ j` over the roots `μ` of the characteristic polynomial of `f`, counted
with multiplicity, and those roots are `n`-th roots of unity. If `V` is not finite-dimensional,
`LinearMap.trace` is `0` by convention, so both sides are `0`. -/
theorem map_trace_eq_trace_pow {j : ℕ} (hf : f ^ n = 1) (σ : k →+* k)
    (hσ : ∀ μ : k, μ ^ n = 1 → σ μ = μ ^ j) :
    σ (LinearMap.trace k V f) = LinearMap.trace k V (f ^ j) := by
  by_cases hfin : Module.Finite k V
  swap
  · simp [TauCeti.LinearMap.trace_eq_zero_of_not_finite hfin]
  classical
  let b := Module.Free.chooseBasis k V
  have h := Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits
    (IsAlgClosed.splits (LinearMap.toMatrix b b f).charpoly) (X ^ j)
  rw [aeval_X_pow, LinearMap.toMatrix_pow, ← LinearMap.trace_eq_matrix_trace,
    LinearMap.charpoly_toMatrix] at h
  rw [h, Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _), map_multiset_sum]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun μ hμ ↦ ?_)
  simp [hσ μ (pow_eq_one_of_isRoot_charpoly hf (isRoot_of_mem_roots hμ))]

end Eigenspace

section Order

variable [IsAlgClosed k]

omit [FiniteDimensional k V] in
/-- **The order is read off from the eigenvalues.** If `f ^ n = 1` with `n` invertible in an
algebraically closed field `k`, and every eigenvalue of `f` is an `m`-th root of unity, then
`f ^ m = 1`. The space may be infinite-dimensional. -/
theorem pow_eq_one_of_forall_hasEigenvalue {f : End k V} {n m : ℕ} (hn : (n : k) ≠ 0)
    (hf : f ^ n = 1) (h : ∀ μ, f.HasEigenvalue μ → μ ^ m = 1) : f ^ m = 1 := by
  -- `X ^ n - 1` is separable and splits, so the eigenspaces span.
  have htop : ⨆ μ : k, f.eigenspace μ = ⊤ :=
    iSup_eigenspace_eq_top_of_aeval_eq_zero (IsAlgClosed.splits _)
      (X_pow_sub_one_separable_iff.2 hn) (by simp [hf])
  have hm : aeval f (X ^ m - 1 : k[X]) = 0 :=
    (aeval_eq_zero_iff_of_iSup_eigenspace_eq_top htop).2 fun μ hμ ↦ by
      simp [IsRoot.def, h μ hμ]
  rwa [map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at hm

omit [FiniteDimensional k V] in
/-- If an endomorphism `f` has finite order invertible in an algebraically closed field `k` and
`p ^ j` divides that order, for a prime `p` and `j > 0`, then the order of some eigenvalue of `f`
is divisible by `p ^ j`. The space may be infinite-dimensional. -/
theorem exists_hasEigenvalue_pow_dvd_orderOf {f : End k V} (hn : (orderOf f : k) ≠ 0) {p j : ℕ}
    (hp : p.Prime) (hj : 0 < j) (hpj : p ^ j ∣ orderOf f) :
    ∃ μ, f.HasEigenvalue μ ∧ p ^ j ∣ orderOf μ := by
  by_contra! H
  have hn0 : orderOf f ≠ 0 := fun h ↦ hn (by rw [h, Nat.cast_zero])
  have hpn : p ∣ orderOf f := (dvd_pow_self p hj.ne').trans hpj
  -- Every eigenvalue is an `orderOf f / p`-th root of unity, so `f ^ (orderOf f / p) = 1`.
  have h := pow_eq_one_of_forall_hasEigenvalue (m := orderOf f / p) hn (pow_orderOf_eq_one f)
    fun μ hμ ↦ by
      have hd := orderOf_dvd_of_pow_eq_one (pow_eq_one_of_hasEigenvalue (pow_orderOf_eq_one f) hμ)
      exact orderOf_dvd_iff_pow_eq_one.1 ((hp.dvd_div_prime_iff_not_ordProj_dvd hn0 hpn hd).2
        fun hfull ↦ H μ hμ (((hp.pow_dvd_iff_dvd_ordProj hn0).1 hpj).trans hfull))
  exact (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp.one_lt).not_ge (Nat.le_of_dvd
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn) hp.pos) (orderOf_dvd_of_pow_eq_one h))

end Order

section Complex

variable {V : Type w} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- **Complex conjugation of the trace inverts the endomorphism.** If `f ^ n = 1` with `n ≠ 0`, then
the conjugate of the trace of `f` is the trace of its inverse `f ^ (n - 1)`. For finite-dimensional
`V`, the eigenvalues of `f` are `n`-th roots of unity, and conjugation inverts those. If `V` is not
finite-dimensional, `LinearMap.trace` is `0` by convention, so both sides are `0`. -/
theorem conj_trace_eq_trace_pow_sub_one {f : End ℂ V} {n : ℕ} (hn : n ≠ 0) (hf : f ^ n = 1) :
    (starRingEnd ℂ) (LinearMap.trace ℂ V f) = LinearMap.trace ℂ V (f ^ (n - 1)) :=
  map_trace_eq_trace_pow hf (starRingEnd ℂ) fun μ hμ => by
    rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hμ hn)]
    exact inv_eq_of_mul_eq_one_right
      (by rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn), hμ])

/-- **Complex conjugation of the characteristic polynomial inverts the endomorphism.** If
`f ^ n = 1` with `n ≠ 0`, then conjugating the coefficients of the characteristic polynomial of `f`
gives the characteristic polynomial of its inverse `f ^ (n - 1)`. The traces of the powers of the
two sides agree by `Module.End.conj_trace_eq_trace_pow_sub_one`, and over a field of
characteristic zero these traces determine the characteristic polynomial. -/
theorem map_conj_charpoly_eq_charpoly_pow_sub_one {f : End ℂ V} {n : ℕ} (hn : n ≠ 0)
    (hf : f ^ n = 1) : f.charpoly.map (starRingEnd ℂ) = (f ^ (n - 1)).charpoly := by
  let b := Module.finBasis ℂ V
  rw [← LinearMap.charpoly_toMatrix f b, ← LinearMap.charpoly_toMatrix (f ^ (n - 1)) b,
    ← Matrix.charpoly_map]
  refine Matrix.charpoly_eq_of_trace_pow_eq rfl fun j _ _ ↦ ?_
  have hj : (f ^ j) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hf, one_pow]
  have htr : starRingEnd ℂ (LinearMap.trace ℂ V (f ^ j)) =
      LinearMap.trace ℂ V ((f ^ (n - 1)) ^ j) := by
    rw [conj_trace_eq_trace_pow_sub_one hn hj, ← pow_mul, ← pow_mul, mul_comm]
  simpa [← Matrix.map_pow, ← AddMonoidHom.map_trace, ← LinearMap.toMatrix_pow,
    LinearMap.trace_eq_matrix_trace ℂ b] using htr

/-- **An endomorphism of finite order whose trace has the largest possible absolute value is a
scalar.** The eigenvalues of `f` are `n`-th roots of unity and the trace is their sum, weighted by
the dimensions of the eigenspaces, which add up to `finrank ℂ V`. A sum of `finrank ℂ V` many unit
vectors of `ℂ` has absolute value `finrank ℂ V` only when they all point the same way, so every
eigenvalue equals the common phase `μ`; `f` is diagonalizable, so it is `μ` times the identity.

The bound itself, `‖tr f‖ ≤ finrank ℂ V`, is the triangle inequality;
`Module.End.eq_one_of_trace_eq_finrank` is the case `μ = 1`, where the trace attains the bound at
the positive real value `finrank ℂ V`. -/
theorem exists_eq_smul_of_norm_trace_eq_finrank {f : End ℂ V} {n : ℕ}
    (hn : n ≠ 0) (hf : f ^ n = 1)
    (h : ‖LinearMap.trace ℂ V f‖ = (finrank ℂ V : ℝ)) : ∃ μ : ℂ, μ ^ n = 1 ∧ f = μ • 1 := by
  classical
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rcases Nat.eq_zero_or_pos (finrank ℂ V) with hV | hV
  · have : Subsingleton V := Module.finrank_zero_iff.1 hV
    exact ⟨1, one_pow n, LinearMap.ext fun _ => Subsingleton.elim _ _⟩
  set E := (End.finite_hasEigenvalue f).toFinset
  have hdim : ∑ μ ∈ E, (finrank ℂ (f.eigenspace μ) : ℂ) = (finrank ℂ V : ℂ) := by
    simpa using (trace_pow_eq_sum_eigenvalue_pow hn' hf 0).symm
  have htrace : ∑ μ ∈ E, (finrank ℂ (f.eigenspace μ) : ℂ) * μ = LinearMap.trace ℂ V f := by
    simpa using (trace_pow_eq_sum_eigenvalue_pow hn' hf 1).symm
  have hNne : (finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hV.ne'
  -- the common phase of the eigenvalues
  set μ₀ : ℂ := LinearMap.trace ℂ V f / (finrank ℂ V : ℂ) with hμ₀def
  have htμ₀ : LinearMap.trace ℂ V f = μ₀ * (finrank ℂ V : ℂ) := by
    rw [hμ₀def, div_mul_cancel₀ _ hNne]
  have hnormμ₀ : ‖μ₀‖ = 1 := by
    rw [hμ₀def, norm_div, h, Complex.norm_natCast]
    exact div_self (Nat.cast_ne_zero.2 hV.ne')
  have hall : ∀ μ ∈ E, μ = μ₀ :=
    Complex.eq_of_sum_mul_eq_of_norm_eq_one (z := id)
      (d := fun μ => (finrank ℂ (f.eigenspace μ) : ℝ)) hnormμ₀
      (fun μ hμ => by
        have := hasEigenvalue_iff.1 ((End.finite_hasEigenvalue f).mem_toFinset.1 hμ)
        exact Nat.cast_pos.2 (Nat.pos_of_ne_zero (by simpa [Submodule.finrank_eq_zero] using this)))
      (fun μ hμ => Complex.norm_eq_one_of_pow_eq_one
        (pow_eq_one_of_hasEigenvalue hf ((End.finite_hasEigenvalue f).mem_toFinset.1 hμ)) hn)
      (by simpa only [Complex.ofReal_natCast, id, hdim] using htrace.trans htμ₀)
  have hEne : E.Nonempty := by
    rcases Finset.eq_empty_or_nonempty E with hEmp | hne
    · rw [hEmp, Finset.sum_empty] at hdim
      exact absurd hdim.symm hNne
    · exact hne
  obtain ⟨ν, hν⟩ := hEne
  have hμ₀E : μ₀ ∈ E := by rw [← hall ν hν]; exact hν
  refine ⟨μ₀,
    pow_eq_one_of_hasEigenvalue hf ((End.finite_hasEigenvalue f).mem_toFinset.1 hμ₀E), ?_⟩
  -- `f - μ₀` is semisimple with every eigenvalue `0`, hence zero
  have hss : (f - μ₀ • (1 : End ℂ V)).IsSemisimple := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (End.isSemisimple_sub_algebraMap_iff (μ := μ₀)).2 (isSemisimple_of_pow_eq_one hn' hf)
  refine sub_eq_zero.1 (hss.eq_zero_iff_forall_eigenvalue.2 fun μ hμ => ?_)
  -- `End.hasEigenvalue_sub_iff` shifts the eigenvalues of `f - c • LinearMap.id` by `c`, so the
  -- subtracted scalar has to be written as that scalar action before it applies
  have hid : (f - μ₀ • (1 : End ℂ V)) = f - μ₀ • LinearMap.id := by rw [End.one_eq_id]
  rw [hid, End.hasEigenvalue_sub_iff] at hμ
  have := hall (μ + μ₀) ((End.finite_hasEigenvalue f).mem_toFinset.2 hμ)
  linear_combination this

end Complex

section CharZero

variable {k : Type u} {V : Type w} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- **An endomorphism of finite order with trace the dimension is the identity**, over any field of
characteristic zero: if `f ^ n = 1` with `n ≠ 0` and the trace of `f` is `finrank k V`, then
`f = 1`. -/
theorem eq_one_of_trace_eq_finrank {f : End k V} {n : ℕ} (hn : n ≠ 0) (hf : f ^ n = 1)
    (h : LinearMap.trace k V f = (finrank k V : k)) : f = 1 := by
  let K := AlgebraicClosure k
  have hg : f.baseChange K ^ n = 1 := by
    rw [← LinearMap.baseChange_pow, hf, LinearMap.baseChange_one]
  have hsplit := IsAlgClosed.splits (f.baseChange K).charpoly
  have hcard : (f.baseChange K).charpoly.roots.card = finrank k V := by
    rw [← hsplit.natDegree_eq_card_roots, LinearMap.charpoly_natDegree, Module.finrank_baseChange]
  -- the eigenvalues are roots of unity whose sum is their number
  have hroots : ∀ μ ∈ (f.baseChange K).charpoly.roots, μ = 1 := by
    refine Multiset.eq_one_of_sum_eq_card_of_pow_eq_one hn
      (fun μ hμ => pow_eq_one_of_isRoot_charpoly hg (isRoot_of_mem_roots hμ)) ?_
    rw [← trace_eq_sum_roots_charpoly_of_splits hsplit, LinearMap.trace_baseChange, h, map_natCast,
      hcard]
  -- so `f` is the identity after base change to `K`, which reflects equality
  have hone : f.baseChange K ^ 1 = 1 :=
    pow_eq_one_of_forall_hasEigenvalue (Nat.cast_ne_zero.2 hn) hg fun μ hμ => by
      rw [pow_one]
      exact hroots μ ((mem_roots (LinearMap.charpoly_monic _).ne_zero).2
        ((End.hasEigenvalue_iff_isRoot_charpoly _ _).1 hμ))
  rw [pow_one, ← LinearMap.baseChange_one] at hone
  exact (LinearMap.baseChange_inj k V K).1 hone

/-- **An endomorphism of finite order has trace the dimension exactly when it is the identity**,
over any field of characteristic zero. The forward direction is
`Module.End.eq_one_of_trace_eq_finrank`; the converse is `LinearMap.trace_one`. -/
theorem trace_eq_finrank_iff {f : End k V} {n : ℕ} (hn : n ≠ 0) (hf : f ^ n = 1) :
    LinearMap.trace k V f = (finrank k V : k) ↔ f = 1 :=
  ⟨eq_one_of_trace_eq_finrank hn hf, fun h => by rw [h, LinearMap.trace_one]⟩

end CharZero

end Module.End

namespace Module.End

public section

/-- If `exp (2 π i r)` is an eigenvalue of `M` and `M ^ n = 1`, then `n * r` is an
integer. The exponent may be zero, and no finite-dimensionality or semisimplicity is needed. -/
theorem exists_int_eq_mul_of_hasEigenvalue_of_pow_eq_one {V : Type*} [AddCommGroup V]
    [Module ℂ V] (M : Module.End ℂ V) (n : ℕ) (r : ℝ)
    (hμ : M.HasEigenvalue (Complex.exp (2 * Real.pi * Complex.I * r)))
    (hMt : M ^ n = 1) : ∃ z : ℤ, (n : ℝ) * r = z :=
  Complex.exists_int_eq_mul_of_exp_two_pi_mul_I_pow_eq_one n r
    (Module.End.pow_eq_one_of_hasEigenvalue hMt hμ)

end

end Module.End
