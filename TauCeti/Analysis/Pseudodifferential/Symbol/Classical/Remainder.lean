/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Basic

/-!
# Remainders of classical symbols

The remainder `a - ∑_{j<N} χ(ξ) a_{m-j}` after `N` terms is linear in the classical symbol `a`
(`TauCeti.ClassicalSymbol.remainderLinearMap`). The remainders of the classical symbol
`χ(ξ) a(x, ξ)` of a homogeneous symbol, of the inclusion of a classical symbol of lower order, and
of the tail `a - χ(ξ) a_m` are computed explicitly
(`TauCeti.ClassicalSymbol.remainder_ofHomogeneous_succ`,
`TauCeti.ClassicalSymbol.remainder_inclusion_add`, `TauCeti.ClassicalSymbol.remainder_tail`).

If every homogeneous term of a classical symbol `a` from index `K` on vanishes, then its remainder
`a - ∑_{j<N} χ(ξ) a_{m-j}` after `N ≥ K` terms equals its remainder after `K` terms
(`TauCeti.ClassicalSymbol.coefficient_remainder_eq_of_term_eq_zero`). Since the remainder after
`N` terms has order `m - N`, these remainders are then smoothing
(`TauCeti.ClassicalSymbol.isSmoothing_remainder_of_term_eq_zero`). In particular, after any
positive number of terms the remainder of the classical symbol
`TauCeti.ClassicalSymbol.ofContDiffHomogeneous f` of a smooth coefficient `f`, homogeneous in the
frequency, is `(1 - χ(ξ)) f(x, ξ)`
(`TauCeti.ClassicalSymbol.coefficient_remainder_ofContDiffHomogeneous`).
-/

public section

noncomputable section

open scoped ContDiff

namespace TauCeti.ClassicalSymbol

open HomogeneousSymbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

/-- If every homogeneous term of `a` from index `K` on vanishes, then the remainder after any
`N ≥ K` terms equals the remainder after `K` terms. -/
theorem coefficient_remainder_eq_of_term_eq_zero (a : ClassicalSymbol n V W m)
    (χ : FrequencyCutoff (CoordinateSpace n)) {K N : ℕ} (hK : ∀ k, a.term (k + K) = 0)
    (hN : K ≤ N) (p : CoordinateSpace n × CoordinateSpace n) :
    (a.remainder χ N).coefficient p = (a.remainder χ K).coefficient p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [coefficient_remainder, coefficient_remainder, Finset.sum_range_add,
    Finset.sum_eq_zero (s := Finset.range k) fun j _ ↦ by rw [add_comm, hK]; simp, add_zero]

/-- If every homogeneous term of `a` from index `K` on vanishes, then the remainder after any
`N ≥ K` terms is smoothing: it agrees with the remainders after more terms, of arbitrarily
negative order. -/
theorem isSmoothing_remainder_of_term_eq_zero (a : ClassicalSymbol n V W m)
    (χ : FrequencyCutoff (CoordinateSpace n)) {K N : ℕ} (hK : ∀ k, a.term (k + K) = 0)
    (hN : K ≤ N) : (a.remainder χ N).IsSmoothing :=
  Symbol.isSmoothing_iff_forall_nat.2 fun M ↦
    ⟨Symbol.inclusion (by push_cast; linarith) (a.remainder χ (N + M)), funext fun p ↦ by
      rw [Symbol.coefficient_inclusion, coefficient_remainder_eq_of_term_eq_zero a χ hK
        (hN.trans (Nat.le_add_right N M)), coefficient_remainder_eq_of_term_eq_zero a χ hK hN]⟩

/-- After any positive number of terms, the remainder of the classical symbol
`ClassicalSymbol.ofContDiffHomogeneous f` of a smooth coefficient `f`, homogeneous in the frequency,
is `(1 - χ(ξ)) f(x, ξ)`, which vanishes at frequencies of norm at least `2`. -/
theorem coefficient_remainder_ofContDiffHomogeneous
    (f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W) (hf : ContDiff ℝ ∞ f)
    (hhom : ∀ x ξ, ξ ≠ 0 → ∀ t : ℝ, 0 < t → f (x, t • ξ) = t ^ m • f (x, ξ))
    (χ : FrequencyCutoff (CoordinateSpace n)) {N : ℕ} (hN : 1 ≤ N)
    (p : CoordinateSpace n × CoordinateSpace n) :
    ((ofContDiffHomogeneous f hf hhom).remainder χ N).coefficient p = (1 - χ p.2) • f p := by
  rw [coefficient_remainder_eq_of_term_eq_zero _ χ (term_ofContDiffHomogeneous_succ f hf hhom) hN,
    coefficient_remainder]
  obtain ⟨x, ξ⟩ := p
  -- At `ξ = 0` the cutoff vanishes; elsewhere the principal symbol is `f` itself.
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · simp [← coefficient_principal, coefficient_mk'_of_ne_zero _ _ _ hξ, sub_smul]

/-! ### The remainders as linear maps -/

section Linear

variable (χ : FrequencyCutoff (CoordinateSpace n)) (N : ℕ) (a b : ClassicalSymbol n V W m)
  (c : ℂ)

@[simp]
theorem remainder_zero : (0 : ClassicalSymbol n V W m).remainder χ N = 0 :=
  Symbol.ext <| funext fun p => by simp

@[simp]
theorem remainder_add : (a + b).remainder χ N = a.remainder χ N + b.remainder χ N :=
  Symbol.ext <| funext fun p => by
    simp only [coefficient_remainder, toSymbol_add, Symbol.coefficient_add, Pi.add_apply,
      term_add, HomogeneousSymbol.coefficient_add, smul_add, Finset.sum_add_distrib]
    abel

@[simp]
theorem remainder_smul : (c • a).remainder χ N = c • a.remainder χ N :=
  Symbol.ext <| funext fun p => by
    simp only [coefficient_remainder, toSymbol_smul, Symbol.coefficient_smul, Pi.smul_apply,
      term_smul, HomogeneousSymbol.coefficient_smul, smul_sub, Finset.smul_sum, smul_comm c]

@[simp]
theorem remainder_neg : (-a).remainder χ N = -a.remainder χ N := by
  rw [← neg_one_smul ℂ a, remainder_smul, neg_one_smul]

@[simp]
theorem remainder_sub : (a - b).remainder χ N = a.remainder χ N - b.remainder χ N := by
  rw [sub_eq_add_neg a b, remainder_add, remainder_neg, sub_eq_add_neg (a.remainder χ N)]

@[simp]
theorem remainder_nsmul (k : ℕ) : (k • a).remainder χ N = k • a.remainder χ N := by
  rw [← Nat.cast_smul_eq_nsmul ℂ k a, remainder_smul, Nat.cast_smul_eq_nsmul]

@[simp]
theorem remainder_zsmul (k : ℤ) : (k • a).remainder χ N = k • a.remainder χ N := by
  rw [← Int.cast_smul_eq_zsmul ℂ k a, remainder_smul, Int.cast_smul_eq_zsmul]

@[simp]
theorem remainder_sum {ι : Type*} (s : Finset ι) (a : ι → ClassicalSymbol n V W m) :
    (∑ i ∈ s, a i).remainder χ N = ∑ i ∈ s, (a i).remainder χ N :=
  map_sum (AddMonoidHom.mk' (fun a : ClassicalSymbol n V W m => a.remainder χ N)
    fun a b => remainder_add χ N a b) a s

variable (n V W m) in
/-- The remainder `a ↦ a - ∑_{j<N} χ(ξ) a_{m-j}` after `N` terms, as a linear map to the symbols
of order `m - N`. -/
def remainderLinearMap : ClassicalSymbol n V W m →ₗ[ℂ] Symbol n V W (m - N) where
  toFun a := a.remainder χ N
  map_add' a b := remainder_add χ N a b
  map_smul' c a := remainder_smul χ N a c

@[simp]
theorem remainderLinearMap_apply : remainderLinearMap n V W m χ N a = a.remainder χ N :=
  (rfl)

end Linear

/-! ### The remainders of particular classical symbols -/

section Remainders

variable (χ : FrequencyCutoff (CoordinateSpace n))

/-- The remainder after no terms, included in the symbols of order `m`, is the full symbol. -/
@[simp]
theorem inclusion_remainder_zero (a : ClassicalSymbol n V W m) :
    Symbol.inclusion (by simp) (a.remainder χ 0) = a.toSymbol :=
  Symbol.ext <| funext fun p => by simp

/-- Before any term is removed, the remainder of the classical symbol `χ(ξ) a(x, ξ)` is the
cut-off term itself. -/
@[simp]
theorem remainder_ofHomogeneous_zero
    (a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) :
    (ofHomogeneous χ a).remainder χ 0 = Symbol.inclusion (by simp) (cutoffSymbol χ a) :=
  Symbol.ext <| funext fun p => by simp

/-- The remainder of the classical symbol `χ(ξ) a(x, ξ)` after its leading term vanishes. -/
@[simp]
theorem remainder_ofHomogeneous_succ
    (a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) (N : ℕ) :
    (ofHomogeneous χ a).remainder χ (N + 1) = 0 :=
  Symbol.ext <| funext fun p => by simp [Finset.sum_range_succ']

variable {m' : ℝ} (k : ℕ) (hk : m' = m - k) (b : ClassicalSymbol n V W m')

/-- After `k + M` terms, the remainder of the inclusion of a classical symbol `b` of order
`m - k` is the remainder of `b` after `M` terms. -/
@[simp]
theorem remainder_inclusion_add (M : ℕ) :
    (inclusion k hk b).remainder χ (k + M) =
      Symbol.inclusion (le_of_eq (by rw [hk]; push_cast; ring)) (b.remainder χ M) :=
  Symbol.ext <| funext fun p => by
    simp only [coefficient_remainder, toSymbol_inclusion, Symbol.coefficient_inclusion,
      Finset.sum_range_add]
    rw [Finset.sum_eq_zero fun j hj => by
      simp [term_inclusion_of_lt k hk b (Finset.mem_range.1 hj)], zero_add]
    simp

/-- Before `k` terms, the remainder of the inclusion of a classical symbol `b` of order `m - k` is
the full symbol of `b`. -/
@[simp]
theorem remainder_inclusion_of_lt {N : ℕ} (hN : N < k) :
    (inclusion k hk b).remainder χ N =
      Symbol.inclusion (by rw [hk]; gcongr) b.toSymbol :=
  Symbol.ext <| funext fun p => by
    simp only [coefficient_remainder, toSymbol_inclusion, Symbol.coefficient_inclusion]
    rw [Finset.sum_eq_zero fun j hj => by
      simp [term_inclusion_of_lt k hk b ((Finset.mem_range.1 hj).trans hN)], sub_zero]

/-- The remainders of the tail `a - χ(ξ) a_m` for the same cutoff are those of `a` after one
more term. -/
@[simp]
theorem remainder_tail (a : ClassicalSymbol n V W m) (N : ℕ) :
    (a.tail χ).remainder χ N =
      Symbol.inclusion (le_of_eq (by push_cast; ring)) (a.remainder χ (N + 1)) :=
  Symbol.ext <| funext fun p => by
    simp only [coefficient_remainder, coefficient_toSymbol_tail, term_tail,
      coefficient_castDegree, Symbol.coefficient_inclusion, Finset.sum_range_succ' _ N]
    abel

end Remainders

end TauCeti.ClassicalSymbol
