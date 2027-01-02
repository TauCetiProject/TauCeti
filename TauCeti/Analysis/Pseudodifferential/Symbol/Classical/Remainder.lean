/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Basic
import TauCeti.Analysis.Pseudodifferential.Symbol.Map
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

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
(`TauCeti.ClassicalSymbol.coefficient_remainder_ofContDiffHomogeneous`). Dually, if the terms of
`a` before index `J` vanish, then `a` has the coefficient of its remainder after `J` terms
(`TauCeti.ClassicalSymbol.coefficient_remainder_of_forall_lt_term_eq_zero`), and the remainders
after `J` and `J + 1` terms differ by the `J`-th cut-off term
(`TauCeti.ClassicalSymbol.coefficient_remainder_succ`).

A symbol `p` that agrees near a compact set `K` with the principal symbol `σ(a)` at large
frequencies, such as a model of `σ(a)` modified at low frequencies or far from `K`, can replace the
first cut-off term of `a`: near `K`, `a = p + ∑_{l < N} χ(ξ) a_{m-(l+1)} + e` for a symbol `e` of
order `m - (N + 1)` with compact spatial support
(`TauCeti.ClassicalSymbol.exists_eventually_coefficient_eq_add_sum_cutoffSymbol_add`).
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

/-- If the terms of a classical symbol of order `m` vanish before the `J`-th one, then its
coefficient is that of its remainder after `J` terms, a symbol of order `m - J`. -/
theorem coefficient_remainder_of_forall_lt_term_eq_zero (a : ClassicalSymbol n V W m)
    (χ : FrequencyCutoff (CoordinateSpace n)) {J : ℕ} (hJ : ∀ j < J, a.term j = 0) :
    (a.remainder χ J).coefficient = a.toSymbol.coefficient := by
  funext p
  rw [coefficient_remainder, Finset.sum_eq_zero fun j hj ↦ by
    rw [hJ j (Finset.mem_range.1 hj), HomogeneousSymbol.coefficient_zero, Pi.zero_apply,
      smul_zero], sub_zero]

/-- The remainders of a classical symbol after `J` and `J + 1` terms differ by the cut-off `J`-th
term. -/
theorem coefficient_remainder_succ (a : ClassicalSymbol n V W m)
    (χ : FrequencyCutoff (CoordinateSpace n)) (J : ℕ) :
    (a.remainder χ (J + 1)).coefficient =
      (a.remainder χ J).coefficient - (cutoffSymbol χ (a.term J)).coefficient := by
  funext p
  rw [Pi.sub_apply, coefficient_remainder, coefficient_remainder, Finset.sum_range_succ,
    coefficient_cutoffSymbol, sub_sub]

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

/-! ### Expansions around a symbol with the same principal part -/

open Filter Topology in
/-- **Expanding a classical symbol around a symbol with the same principal part.** Let `p` be a
symbol of order `m` that agrees with the principal symbol `σ(a)` near a compact set `K` at the
frequencies of norm at least some radius `ρ`. Then for every frequency cutoff `χ` and every `N`,
near `K`,

`a = p + ∑_{l < N} χ(ξ) a_{m-(l+1)} + e`

for a symbol `e` of order `m - (N + 1)` with compact spatial support. -/
theorem exists_eventually_coefficient_eq_add_sum_cutoffSymbol_add (a : ClassicalSymbol n V W m)
    {p : Symbol n V W m} {K : Set (CoordinateSpace n)} (hK : IsCompact K) {ρ : ℝ}
    (hp : ∀ᶠ x in 𝓝ˢ K, ∀ ξ, ρ ≤ ‖ξ‖ → p.coefficient (x, ξ) = a.principal.coefficient (x, ξ))
    (χ : FrequencyCutoff (CoordinateSpace n)) (N : ℕ) :
    ∃ e : Symbol n V W (m - ((N + 1 : ℕ) : ℝ)), e.HasCompactSpatialSupport ∧
      ∀ᶠ x in 𝓝ˢ K, ∀ ξ, a.toSymbol.coefficient (x, ξ) = p.coefficient (x, ξ) +
        ∑ l ∈ Finset.range N, (cutoffSymbol χ (a.term (l + 1))).coefficient (x, ξ) +
          e.coefficient (x, ξ) := by
  -- A cutoff `ψ` equal to `1` near `K` and supported where `p = σ(a)` at large frequencies.
  obtain ⟨W', hW'o, hKW', hW'⟩ := mem_nhdsSet_iff_exists.1 hp
  obtain ⟨ψ, hψ, -, hψ1, hψc', hψW'⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hW'o hKW'
  have hψc : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ) := Complex.ofRealCLM.contDiff.comp hψ
  -- `e = ψ (a - p - ∑_{l < N} χ a_{m-(l+1)})`, which at frequencies of norm at least `ρ` and `2`
  -- is `ψ` times the remainder of `a` after `N + 1` terms.
  obtain ⟨e, he⟩ := Symbol.exists_coefficient_eq_of_forall_le_norm
    (f := fun q ↦ (ψ q.1 : ℂ) • (a.toSymbol.coefficient q - p.coefficient q -
      ∑ l ∈ Finset.range N, (cutoffSymbol χ (a.term (l + 1))).coefficient q))
    ((hψc.comp contDiff_fst).smul ((a.toSymbol.contDiff_coefficient.sub
      p.contDiff_coefficient).sub
        (ContDiff.sum fun l _ ↦ (cutoffSymbol χ (a.term (l + 1))).contDiff_coefficient)))
    (Symbol.smulLeft hψc (a.remainder χ (N + 1))) (max ρ 2) fun x ξ hξ ↦ by
      rw [Symbol.coefficient_smulLeft, coefficient_remainder, Finset.sum_range_succ']
      by_cases hx : ψ x = 0
      · simp [hx]
      rw [hW' (hψW' (subset_tsupport _ hx)) ξ (le_of_max_le_left hξ)]
      simp only [coefficient_cutoffSymbol, coefficient_principal,
        χ.apply_eq_one_of_two_le_norm (le_of_max_le_right hξ), one_smul, Function.comp_apply,
        Complex.ofRealCLM_apply]
      congr 1
      abel
  refine ⟨e, Symbol.hasCompactSpatialSupport_iff.2 ⟨tsupport ψ, hψc'.isCompact,
    fun x hx ξ ↦ by simp [he, image_eq_zero_of_notMem_tsupport hx]⟩,
    (eventually_nhdsSet_iff_forall.2 hψ1).mono fun x hx ξ ↦ ?_⟩
  rw [he]
  simp only [hx, Complex.ofReal_one, one_smul]
  abel

end TauCeti.ClassicalSymbol
