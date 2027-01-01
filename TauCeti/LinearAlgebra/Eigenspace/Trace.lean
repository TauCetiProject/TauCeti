/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.RingTheory.Finiteness.Nilpotent
import TauCeti.Algebra.CharP.Two
import TauCeti.LinearAlgebra.Eigenspace.Decomposition
import TauCeti.LinearAlgebra.Eigenspace.Involution
import TauCeti.LinearAlgebra.Eigenspace.Quadratic
import TauCeti.LinearAlgebra.Eigenspace.Separation
import TauCeti.LinearAlgebra.FixedSubmodule
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.LinearAlgebra.Trace.Exchange
import TauCeti.LinearAlgebra.Trace.Idempotent
import TauCeti.LinearAlgebra.Vandermonde

/-!
# Traces along the generalized eigenspaces of an endomorphism

Let `f` and `X` be commuting endomorphisms of a finite-dimensional vector space `V`. Then `X`
preserves every generalized eigenspace `V_μ` of `f`, and `f` acts on `V_μ` as `μ` plus a nilpotent
endomorphism commuting with `X`, so the trace of `f ^ l * X` on `V_μ` is `μ ^ l` times the trace
of `X` there. Over an algebraically closed field the `V_μ` decompose `V`, and summing over them
gives

`tr (f ^ l * X) = ∑ μ, μ ^ l * tr (X|V_μ)`,

the sum running over any finite set of scalars containing the eigenvalues of `f`. For `X = 1` the
trace of `X|V_μ` is the dimension of `V_μ` cast into the field.

Together with the independence of the sequences `l ↦ μ ^ l` for distinct `μ`
(`Finset.apply_eq_of_forall_sum_pow_succ_mul_eq`), in characteristic zero these formulas read off
the dimensions of the generalized eigenspaces of nonzero eigenvalue from the traces of the
positive powers of `f`.

## Main results

* `Module.End.trace_restrict_mul_maxGenEigenspace`: on the generalized `μ`-eigenspace of `f`,
  `tr (f * Y) = μ * tr Y` for `Y` commuting with `f`.
* `Module.End.trace_restrict_eq_mul_finrank_of_le_maxGenEigenspace`: on an invariant subspace of
  the generalized `c`-eigenspace of `b`, the trace of `b` is `c * dim`;
  `Module.End.trace_restrict_ne_zero_of_le_maxGenEigenspace` is its non-vanishing for `c ≠ 0` on a
  non-zero subspace, in characteristic zero.
* `Module.End.trace_restrict_inf_iInf_maxGenEigenspace`: on the part in an invariant subspace `p`
  of a common generalized eigenspace of a family, the trace of `g` is that of `g|p` on the common
  generalized eigenspace of the restricted family.
* `Module.End.trace_restrict_pow_mul_maxGenEigenspace`: on the generalized `μ`-eigenspace of `f`,
  `tr (f ^ l * X) = μ ^ l * tr X` for `X` commuting with `f`.
* `Module.End.trace_pow_mul_eq_sum`: `tr (f ^ l * X) = ∑ μ ∈ s, μ ^ l * tr (X|V_μ)` over an
  algebraically closed field.
* `Module.End.trace_pow_eq_sum_finrank`: `tr (f ^ l) = ∑ μ ∈ s, μ ^ l * dim V_μ`.
* `Module.End.trace_restrict_maxGenEigenspace_eq_of_trace_pow_succ_mul_eq`: the traces of
  `f ^ l * X` for `l ≥ 1` determine the trace of `X` on each generalized eigenspace of `f` of
  nonzero eigenvalue; `Module.End.finrank_maxGenEigenspace_eq_of_trace_pow_succ_eq` is the case
  `X = 1`, for the dimensions in characteristic zero.
* `Module.End.sum_mul_trace_pow_eq_zero_of_forall_ge`: over any field, if a linear combination
  `∑ i, c i * tr (f i ^ m)` of traces of powers of finitely many endomorphisms vanishes for all
  large `m`, then it vanishes for all `m ≥ 1`.
* `Module.End.trace_eq_finrank_eigenspace_one_sub_finrank_eigenspace_neg_one`: the trace of an
  involution is `dim V₊ - dim V₋`, the difference of the dimensions of its `±1`-eigenspaces;
  `Module.End.trace_restrict_eq_finrank_inf_eigenspace_one_sub_finrank_inf_eigenspace_neg_one`
  is the same count on an invariant finite-dimensional subspace. This is the supertrace of the
  identity of a `ℤ/2`-graded space, its super dimension.
* `Module.End.exists_trace_eq_intCast_neg`: if `V ≠ 0` is the sum of the eigenspaces of `f` for
  negative integers, then the trace of `f` is a negative integer.
* `Module.End.trace_eq_zero_of_involutive_of_finrank_eq_two`: an involution of a plane that is
  not a scalar has trace `0`, in every characteristic.
* `Module.End.finrank_eigenspace_restrict`: the eigenspaces of the restriction of `f` to an
  invariant subspace `p` have the dimensions of those of `f` intersected with `p`.
* `Module.End.finrank_inf_eigenspace_one_add_finrank_inf_eigenspace_neg_one`: an invariant
  finite-dimensional subspace has dimension `dim (p ∩ V₊) + dim (p ∩ V₋)`.
-/

public section

open Module LinearMap

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- On the generalized `μ`-eigenspace of `f`, an endomorphism `Y` commuting with `f` satisfies
`tr (f * Y) = μ * tr Y`: there `f` is `μ` plus a nilpotent endomorphism commuting with `Y`. -/
theorem trace_restrict_mul_maxGenEigenspace {f Y : End K V} (h : Commute f Y) (μ : K) :
    trace K (f.maxGenEigenspace μ)
        ((f * Y).restrict (f.mapsTo_maxGenEigenspace_of_comm ((Commute.refl f).mul_right h) μ)) =
      μ * trace K (f.maxGenEigenspace μ) (Y.restrict (f.mapsTo_maxGenEigenspace_of_comm h μ)) := by
  have hf := f.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ
  have hY := f.mapsTo_maxGenEigenspace_of_comm h μ
  have hfY : (f * Y).restrict (f.mapsTo_maxGenEigenspace_of_comm ((Commute.refl f).mul_right h) μ) =
      Y.restrict hY ∘ₗ f.restrict hf :=
    LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun h.eq x)
  rw [hfY, trace_comp_eq_mul_of_commute_of_isNilpotent μ (restrict_commute h.symm hY hf)
      (f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ)]

/-- On the generalized `μ`-eigenspace of `f`, an endomorphism `X` commuting with `f` satisfies
`tr (f ^ l * X) = μ ^ l * tr X`. -/
theorem trace_restrict_pow_mul_maxGenEigenspace {f X : End K V} (h : Commute f X) (μ : K)
    (l : ℕ) :
    trace K (f.maxGenEigenspace μ)
        ((f ^ l * X).restrict
          (f.mapsTo_maxGenEigenspace_of_comm (((Commute.refl f).pow_right l).mul_right h) μ)) =
      μ ^ l *
        trace K (f.maxGenEigenspace μ) (X.restrict (f.mapsTo_maxGenEigenspace_of_comm h μ)) := by
  induction l with
  | zero =>
    simp only [pow_zero, one_mul]
  | succ l ih =>
    have hl : Commute f (f ^ l * X) := ((Commute.refl f).pow_right l).mul_right h
    simp only [pow_succ', mul_assoc]
    rw [trace_restrict_mul_maxGenEigenspace hl μ, ih, ← mul_assoc]

variable [IsAlgClosed K]

/-- **The trace of `f ^ l * X` along the generalized eigenspaces of `f`.** For `X` commuting
with `f`, over an algebraically closed field,
`tr (f ^ l * X) = ∑ μ ∈ s, μ ^ l * tr (X|V_μ)`, where `V_μ` is the generalized `μ`-eigenspace of
`f` and `s` is any finite set of scalars containing the eigenvalues of `f`. -/
theorem trace_pow_mul_eq_sum {f X : End K V} (h : Commute f X) (s : Finset K)
    (hs : ∀ μ, f.HasEigenvalue μ → μ ∈ s) (l : ℕ) :
    trace K V (f ^ l * X) = ∑ μ ∈ s, μ ^ l *
      trace K (f.maxGenEigenspace μ) (X.restrict (f.mapsTo_maxGenEigenspace_of_comm h μ)) := by
  classical
  have hl : Commute f (f ^ l * X) := ((Commute.refl f).pow_right l).mul_right h
  have hfin : {μ | f.maxGenEigenspace μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep f.independent_maxGenEigenspace
  rw [trace_eq_sum_trace_restrict' (isInternal_maxGenEigenspace f) hfin
    (f.mapsTo_maxGenEigenspace_of_comm hl)]
  refine Finset.sum_subset (fun μ hμ ↦ hs μ ?_) (fun μ _ hμ ↦ ?_) |>.trans
    (Finset.sum_congr rfl fun μ _ ↦ trace_restrict_pow_mul_maxGenEigenspace h μ l)
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hμ
    exact (hasUnifEigenvalue_iff_hasUnifEigenvalue_one (k := ⊤) WithTop.top_pos).mp hμ
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hμ
    have : Subsingleton (f.maxGenEigenspace μ) := by
      rw [hμ]
      infer_instance
    exact LinearMap.trace_eq_zero_of_subsingleton _

/-- **The trace of `f ^ l` from the dimensions of the generalized eigenspaces.** Over an
algebraically closed field, `tr (f ^ l) = ∑ μ ∈ s, μ ^ l * dim V_μ` for any finite set `s`
containing the eigenvalues of `f`. -/
theorem trace_pow_eq_sum_finrank (f : End K V) (s : Finset K)
    (hs : ∀ μ, f.HasEigenvalue μ → μ ∈ s) (l : ℕ) :
    trace K V (f ^ l) = ∑ μ ∈ s, μ ^ l * (finrank K (f.maxGenEigenspace μ) : K) := by
  rw [← mul_one (f ^ l), trace_pow_mul_eq_sum (Commute.one_right f) s hs l]
  -- Restricting the identity is definitionally `1`; normalize it so `trace_one` matches.
  change (∑ μ ∈ s, μ ^ l * trace K (f.maxGenEigenspace μ) 1) = _
  simp only [trace_one]

variable {V' : Type*} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']

/-- **Traces on the generalized eigenspaces from the traces of `f ^ l * X`.** Let `X` commute
with `f` on `V` and `X'` with `f'` on `V'`, over an algebraically closed field. If
`tr (f ^ l * X) = tr (f' ^ l * X')` for every `l ≥ 1`, then for every `μ ≠ 0` the traces of `X` on
the generalized `μ`-eigenspace of `f` and of `X'` on that of `f'` agree. -/
theorem trace_restrict_maxGenEigenspace_eq_of_trace_pow_succ_mul_eq {f X : End K V}
    {f' X' : End K V'} (h : Commute f X) (h' : Commute f' X')
    (htr : ∀ l : ℕ, trace K V (f ^ (l + 1) * X) = trace K V' (f' ^ (l + 1) * X')) {μ : K}
    (hμ : μ ≠ 0) :
    trace K (f.maxGenEigenspace μ) (X.restrict (f.mapsTo_maxGenEigenspace_of_comm h μ)) =
      trace K (f'.maxGenEigenspace μ) (X'.restrict (f'.mapsTo_maxGenEigenspace_of_comm h' μ)) := by
  classical
  let s := insert μ (f.finite_hasEigenvalue.toFinset ∪ f'.finite_hasEigenvalue.toFinset)
  have hs : ∀ ν, f.HasEigenvalue ν → ν ∈ s := fun ν hν ↦ Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (f.finite_hasEigenvalue.mem_toFinset.mpr hν))
  have hs' : ∀ ν, f'.HasEigenvalue ν → ν ∈ s := fun ν hν ↦ Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (f'.finite_hasEigenvalue.mem_toFinset.mpr hν))
  refine s.apply_eq_of_forall_sum_pow_succ_mul_eq
    (f := fun ν ↦
      trace K (f.maxGenEigenspace ν) (X.restrict (f.mapsTo_maxGenEigenspace_of_comm h ν)))
    (g := fun ν ↦
      trace K (f'.maxGenEigenspace ν) (X'.restrict (f'.mapsTo_maxGenEigenspace_of_comm h' ν)))
    (fun l ↦ ?_) (Finset.mem_insert_self μ _) hμ
  rw [← trace_pow_mul_eq_sum h s hs, ← trace_pow_mul_eq_sum h' s hs', htr]

/-- **Dimensions of the generalized eigenspaces from the traces of the positive powers.** Over an
algebraically closed field of characteristic zero, if `tr (f ^ l) = tr (f' ^ l)` for every
`l ≥ 1`, then the generalized `μ`-eigenspaces of `f` and of `f'` have the same dimension for every
`μ ≠ 0`. -/
theorem finrank_maxGenEigenspace_eq_of_trace_pow_succ_eq [CharZero K] {f : End K V}
    {f' : End K V'} (htr : ∀ l : ℕ, trace K V (f ^ (l + 1)) = trace K V' (f' ^ (l + 1)))
    {μ : K} (hμ : μ ≠ 0) :
    finrank K (f.maxGenEigenspace μ) = finrank K (f'.maxGenEigenspace μ) := by
  have h := trace_restrict_maxGenEigenspace_eq_of_trace_pow_succ_mul_eq (Commute.one_right f)
    (Commute.one_right f') (fun l ↦ by rw [mul_one, mul_one, htr]) hμ
  -- Both identity restrictions are definitionally `1`, the input expected by `trace_one`.
  change trace K (f.maxGenEigenspace μ) 1 = trace K (f'.maxGenEigenspace μ) 1 at h
  rw [trace_one, trace_one] at h
  exact_mod_cast h

end Module.End

namespace Module.End

/-! ### Linear combinations of traces of powers -/

/-- **A linear combination of traces of powers that vanishes for all large powers vanishes for
all positive powers.** Let `f i` be endomorphisms of finite-dimensional vector spaces `V i` over a
field `K` of any characteristic, for `i` in a finite type, and let `c i ∈ K`. If
`∑ i, c i * tr (f i ^ m) = 0` for all `m ≥ m₀`, then this holds for every `m ≠ 0`. The case
`m = 0` can fail: take `f = 0` on `K` and `c = 1`. -/
theorem sum_mul_trace_pow_eq_zero_of_forall_ge {K ι : Type*} [Field K] [Fintype ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, FiniteDimensional K (V i)] (f : ∀ i, End K (V i)) (c : ι → K) {m₀ : ℕ}
    (h : ∀ m ≥ m₀, ∑ i, c i * trace K (V i) (f i ^ m) = 0) {m : ℕ} (hm : m ≠ 0) :
    ∑ i, c i * trace K (V i) (f i ^ m) = 0 := by
  classical
  let L := AlgebraicClosure K
  let s := Finset.univ.biUnion fun i ↦ (finite_hasEigenvalue ((f i).baseChange L)).toFinset
  have hs i μ (hμ : HasEigenvalue ((f i).baseChange L) μ) : μ ∈ s :=
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, (Set.Finite.mem_toFinset _).2 hμ⟩
  have key n : algebraMap K L (∑ i, c i * trace K (V i) (f i ^ n)) = ∑ μ ∈ s,
      (∑ i, algebraMap K L (c i) * (finrank L (maxGenEigenspace ((f i).baseChange L) μ) : L)) *
        μ ^ n := by
    simp only [map_sum, map_mul, ← trace_baseChange, baseChange_pow]
    simp only [fun i ↦ trace_pow_eq_sum_finrank ((f i).baseChange L) s (hs i) n, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun μ _ ↦ by ring
  apply (algebraMap K L).injective
  rw [key, map_zero]
  exact TauCeti.sum_mul_pow_eq_zero_of_forall_ge (θ := fun μ ↦ μ)
    (fun n hn ↦ by rw [← key, h n hn, map_zero]) hm

end Module.End

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-! ### The trace of an involution -/

/-- **The trace of an involution.** Over a field in which `2 ≠ 0`, the trace of an involutive
endomorphism `f` of a finite-dimensional space is `dim V₊ - dim V₋`, the difference of the
dimensions of its `1`- and `-1`-eigenspaces: these are complementary
(`TauCeti.isCompl_eigenspace_one_neg_one`), and `f` acts on them by `1` and `-1`. -/
theorem trace_eq_finrank_eigenspace_one_sub_finrank_eigenspace_neg_one (h2 : (2 : K) ≠ 0)
    {f : End K V} (hf : Function.Involutive f) [FiniteDimensional K V] :
    trace K V f = finrank K (f.eigenspace 1) - finrank K (f.eigenspace (-1)) := by
  have hquad : (f - (1 : K) • 1) * (f - (-1 : K) • 1) = 0 := by
    ext x
    simp [hf x, add_comm]
  have hne : (1 : K) ≠ -1 := TauCeti.one_ne_neg_one_of_two_ne_zero h2
  simpa [sub_eq_add_neg] using trace_eq_of_sub_smul_one_mul_eq_zero hquad hne

/-- The eigenspaces of the restriction of `f` to an invariant subspace `p` have the dimensions of
those of `f` intersected with `p`. -/
theorem finrank_eigenspace_restrict {f : End K V} {p : Submodule K V}
    (hfp : ∀ x ∈ p, f x ∈ p) (μ : K) :
    finrank K (eigenspace (f.restrict hfp) μ) = finrank K ↥(p ⊓ f.eigenspace μ) := by
  rw [Submodule.inf_genEigenspace f p hfp]
  exact (Submodule.equivMapOfInjective _ p.injective_subtype _).finrank_eq

/-- **The trace of an involution on an invariant subspace.** If an involution `f` maps a
finite-dimensional subspace `p` into itself, then over a field in which `2 ≠ 0` the trace of the
restriction of `f` to `p` is `dim (p ∩ V₊) - dim (p ∩ V₋)`, for the `±1`-eigenspaces `V₊` and `V₋`
of `f`. -/
theorem trace_restrict_eq_finrank_inf_eigenspace_one_sub_finrank_inf_eigenspace_neg_one
    (h2 : (2 : K) ≠ 0) {f : End K V} (hf : Function.Involutive f) {p : Submodule K V}
    [FiniteDimensional K p] (hfp : ∀ x ∈ p, f x ∈ p) :
    trace K p (f.restrict hfp) =
      finrank K ↥(p ⊓ f.eigenspace 1) - finrank K ↥(p ⊓ f.eigenspace (-1)) := by
  rw [trace_eq_finrank_eigenspace_one_sub_finrank_eigenspace_neg_one h2
      (fun x ↦ Subtype.ext (hf x)), finrank_eigenspace_restrict, finrank_eigenspace_restrict]

/-- **An invariant subspace splits under an involution.** If an involution `f` maps a
finite-dimensional subspace `p` into itself, then over a field in which `2 ≠ 0`,
`dim p = dim (p ∩ V₊) + dim (p ∩ V₋)` for the `±1`-eigenspaces `V₊` and `V₋` of `f`. -/
theorem finrank_inf_eigenspace_one_add_finrank_inf_eigenspace_neg_one (h2 : (2 : K) ≠ 0)
    {f : End K V} (hf : Function.Involutive f) {p : Submodule K V} [FiniteDimensional K p]
    (hfp : ∀ x ∈ p, f x ∈ p) :
    finrank K ↥(p ⊓ f.eigenspace 1) + finrank K ↥(p ⊓ f.eigenspace (-1)) = finrank K p := by
  rw [← finrank_eigenspace_restrict hfp, ← finrank_eigenspace_restrict hfp]
  exact Submodule.finrank_add_eq_of_isCompl
    (TauCeti.isCompl_eigenspace_one_neg_one h2.isUnit fun x ↦ Subtype.ext (hf x))

/-- **A two-dimensional involution that is not a scalar has trace `0`.** Its `1`-eigenspace is a
line (`Module.End.finrank_eigenspace_eq_one_of_involutive_of_finrank_eq_two`), and
`2 dim ker (1 - f) = dim V + tr f` for an involution `f`
(`TauCeti.LinearMap.two_mul_finrank_ker_one_sub_of_sq_eq_one`). This holds in every
characteristic. -/
theorem trace_eq_zero_of_involutive_of_finrank_eq_two {f : End K V} (hf : Function.Involutive f)
    (hV : finrank K V = 2) (hc : ∀ c : K, f ≠ c • 1) : trace K V f = 0 := by
  have := Module.finite_of_finrank_eq_succ hV
  have htr := TauCeti.LinearMap.two_mul_finrank_ker_one_sub_of_sq_eq_one (σ := f) <|
    LinearMap.ext fun v ↦ by rw [sq, mul_apply_eq_comp, hf, one_apply_eq_self]
  rw [ker_one_sub_eq_eigenspace_one,
    finrank_eigenspace_eq_one_of_involutive_of_finrank_eq_two hf hV hc (one_mul 1), hV] at htr
  push_cast at htr
  linear_combination -htr

/-- On a subspace `p` preserved by `b` and contained in the generalized `c`-eigenspace of `b`, the
trace of `b` is `c * dim p`: there `b - c` is nilpotent if `p` is finite dimensional, and both sides
are `0` otherwise. -/
theorem trace_restrict_eq_mul_finrank_of_le_maxGenEigenspace {p : Submodule K V} {b : End K V}
    {c : K} (hp_le : p ≤ b.maxGenEigenspace c) (h_stable : ∀ x ∈ p, b x ∈ p) :
    trace K p (b.restrict h_stable) = c * finrank K p := by
  by_cases hp : FiniteDimensional K p
  swap
  · rw [finrank_of_not_finite hp, TauCeti.LinearMap.trace_eq_zero_of_not_finite hp,
      LinearMap.zero_apply, Nat.cast_zero, mul_zero]
  have h_nil : IsNilpotent (b.restrict h_stable - c • 1) :=
    isNilpotent_iff_of_finite.2 fun v ↦ mem_genEigenspace_top.1
      ((genEigenspace_restrict b p ⊤ c h_stable).ge (hp_le v.property))
  simpa [sub_eq_zero] using isNilpotent_trace_of_isNilpotent h_nil

/-- If `p ≠ ⊥` is finite dimensional, stable under `b` and contained in the generalized eigenspace
of `b` for `c ≠ 0`, then `b` has non-zero trace on `p`, in characteristic zero. -/
theorem trace_restrict_ne_zero_of_le_maxGenEigenspace [CharZero K] {p : Submodule K V}
    [FiniteDimensional K p] {b : End K V} {c : K} (hc : c ≠ 0) (hp_ne : p ≠ ⊥)
    (hp_le : p ≤ b.maxGenEigenspace c) (h_stable : ∀ x ∈ p, b x ∈ p) :
    trace K p (b.restrict h_stable) ≠ 0 := by
  simp [trace_restrict_eq_mul_finrank_of_le_maxGenEigenspace hp_le h_stable, hc, hp_ne]


/-- If a finite-dimensional space `V ≠ 0` in characteristic zero is the sum of the eigenspaces of
`f` for negative integers, then the trace of `f` is a negative integer. -/
theorem exists_trace_eq_intCast_neg [CharZero K] [FiniteDimensional K V] [Nontrivial V]
    {f : End K V} (h : ⨆ (n : ℤ) (_ : n < 0), eigenspace f (n : K) = ⊤) :
    ∃ n : ℤ, n < 0 ∧ trace K V f = n := by
  classical
  let E (n : {n : ℤ // n < 0}) : Submodule K V := eigenspace f ((n : ℤ) : K)
  have hE : DirectSum.IsInternal E :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨(eigenspaces_iSupIndep f).comp (Int.cast_injective.comp Subtype.val_injective),
        by rwa [iSup_subtype]⟩
  have hfin : {n | E n ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep hE.submodule_iSupIndep
  have hmaps (n) : Set.MapsTo f (E n) (E n) := f.mapsTo_genEigenspace_of_comm (.refl f) _ _
  refine ⟨∑ n ∈ hfin.toFinset, (n : ℤ) * (finrank K (E n) : ℤ),
    Finset.sum_neg (fun n hn ↦ ?_) ?_, ?_⟩
  · have : Nontrivial (E n) := Submodule.nontrivial_iff_ne_bot.mpr (hfin.mem_toFinset.mp hn)
    exact mul_neg_of_neg_of_pos n.property (mod_cast finrank_pos)
  · by_contra! hemp
    have hb (n) : E n = ⊥ := by
      by_contra hn
      exact Finset.notMem_empty n (hemp ▸ hfin.mem_toFinset.mpr hn)
    exact bot_ne_top (α := Submodule K V)
      (by rw [← hE.submodule_iSup_eq_top, iSup_congr hb, iSup_bot])
  · rw [LinearMap.trace_eq_sum_trace_restrict' hE hfin hmaps, Int.cast_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [trace_restrict_eq_mul_finrank_of_le_maxGenEigenspace
      ((f.genEigenspace _).monotone le_top) (hmaps n)]
    push_cast
    rfl

end Module.End

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Let the operators `f i` and `g` preserve a subspace `p`, and let `g` preserve the part of the
common generalized `θ`-eigenspace of the `f i` lying in `p`. The trace of `g` on that part equals
the trace of the restriction `g|p` on the common generalized `θ`-eigenspace of the restrictions
`f i|p`, which is the same subspace seen inside `p`. -/
theorem trace_restrict_inf_iInf_maxGenEigenspace {ι : Type*} {p : Submodule R M} {f : ι → End R M}
    {g : End R M} (hf : ∀ i, ∀ x ∈ p, f i x ∈ p) (hg : ∀ x ∈ p, g x ∈ p) (θ : ι → R)
    (h_stable : ∀ x ∈ p ⊓ ⨅ i, (f i).maxGenEigenspace (θ i),
      g x ∈ p ⊓ ⨅ i, (f i).maxGenEigenspace (θ i))
    (h_stable' : ∀ x ∈ ⨅ i, maxGenEigenspace ((f i).restrict (hf i)) (θ i),
      g.restrict hg x ∈ ⨅ i, maxGenEigenspace ((f i).restrict (hf i)) (θ i)) :
    trace R ↥(⨅ i, maxGenEigenspace ((f i).restrict (hf i)) (θ i))
        ((g.restrict hg).restrict h_stable') =
      trace R ↥(p ⊓ ⨅ i, (f i).maxGenEigenspace (θ i)) (g.restrict h_stable) := by
  have hU : (p ⊓ ⨅ i, (f i).maxGenEigenspace (θ i)).comap p.subtype =
      ⨅ i, maxGenEigenspace ((f i).restrict (hf i)) (θ i) := by
    rw [Submodule.inf_iInf_maxGenEigenspace_of_forall_mapsTo f p hf,
      Submodule.comap_map_eq_of_injective p.injective_subtype]
  rw [← trace_restrict_congr hU (g.restrict hg) (fun x hx ↦ h_stable _ hx) h_stable',
    trace_restrict_restrict inf_le_left h_stable hg]

end Module.End
