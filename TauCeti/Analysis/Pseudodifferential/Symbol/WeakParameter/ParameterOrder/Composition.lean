/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Quantization
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Composition
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.ParameterOrder.Basic

/-!
# Composition of operators and parameter orders of weakly parameter-dependent symbols

The classes `S^{m, δ}` (`TauCeti.weakParameterSymbols`) of weakly parameter-dependent symbols
`a(x, ξ, r)`, `r = 1 / λ`, have a frequency order `m` and a parameter order `δ`: their elements are
`O(|λ| ^ δ)` with values in the symbols of order `m`. This file shows that the composition of
pseudodifferential operators respects both orders. For `b ∈ S^{m', δ'}` and `a ∈ S^{m, δ}`, with
`a` vanishing at the positions outside a compact set, the composition symbols `b(r) # a(r)`, the
terms of their asymptotic expansion and its remainders satisfy

`b # a ∈ S^{m' + m, δ' + δ}`,  `sharpTerm b a k ∈ S^{m' + m - k, δ' + δ}`,
`b # a - ∑_{k < N} sharpTerm b a k ∈ S^{m' + m - N, δ' + δ}`.

So the expansion lowers the frequency order without a loss in the parameter order. In particular the
smoothing symbols with a given polynomial decay in the parameter, the elements of `⋂ₘ S^{m, δ}`, are
mapped to such symbols by composition with an element of `S^{m', δ'}` on either side.

Both orders are multiplied by `j` in the `j`-th power of an operator. If `e ∈ S^{-ε, -1}` is the
error of a parametrix of `λ - A`, the errors `Op(e(r)) ^ j` left over by its Neumann series are
`O(|λ| ^ (-j))` as operators `H^s → H^{s + j ε}`. This is how remainders with an arbitrary
polynomial decay in the spectral parameter arise.

## Main results

* `TauCeti.sharp_mem_weakParameterSymbols`, `TauCeti.sharpTerm_mem_weakParameterSymbols`,
  `TauCeti.sharpRemainder_mem_weakParameterSymbols`: the orders of the composition, of the terms of
  its expansion and of the remainders.
* `TauCeti.sharp_mem_weakParameterSymbols_of_forall_mem_left`,
  `TauCeti.sharp_mem_weakParameterSymbols_of_forall_mem_right`: composition with smoothing symbols
  of a given parameter order.
* `TauCeti.exists_forall_norm_quantizeSobolev_sharpRemainder_le`: the remainder operators
  `H^s → H^{s - m' - m + N}` have norm `O(|λ| ^ (δ' + δ))`.
* `TauCeti.exists_quantizeUniformCLM_eq_pow`: the powers `Op(e(r)) ^ j` are quantizations of
  symbols which lie in `S^{j m, j δ}` for all orders `(m, δ)` of `e`.

## Implementation notes

The elements of `S^{m, δ}` are functions of `(x, ξ)` and `r`, while the composition is defined for
symbols. The factors are therefore families `b`, `a` of symbols, indexed by `r ∈ ℂ`, whose
coefficients form elements of the classes. The order `μ` of the symbols `a(r)` need not be the
frequency order `m` of the class, so that one family can be used for all the classes which contain
its coefficients.

The parameter region is assumed not to contain `r = 0`, that is `λ = ∞`, where the factors
`(-r) ^ (-δ)` have no useful value: `0 ^ δ' * 0 ^ δ ≠ 0 ^ (δ' + δ)` if `δ' + δ = 0` and `δ ≠ 0`.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* G. Grubb and L. Hansen, *Complex powers of resolvents of pseudodifferential operators*,
  Comm. Partial Differential Equations 27 (2002), §2.
-/

public section

noncomputable section

open Set

namespace TauCeti

variable {n : ℕ} {R : TopologicalSpace.Opens ℂ} {U V W : Type*} [NormedAddCommGroup U]
  [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {d m m' δ δ' μ μ' : ℝ}

/-- An element of `S^{m, δ}` which vanishes at the positions outside a compact set is `(-r) ^ (-δ)`
times a weakly parameter-dependent symbol with compact spatial support. -/
theorem exists_hasCompactSpatialSupport_of_mem_weakParameterSymbols (h0 : (0 : ℂ) ∉ R)
    {a : CoordinateSpace n × CoordinateSpace n → ℂ → V →L[ℂ] W}
    (ha : a ∈ weakParameterSymbols n R V W d m δ) {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (haK : ∀ x ∉ K, ∀ ξ r, a (x, ξ) r = 0) :
    ∃ c : WeakParameterSymbol n R V W d m, c.HasCompactSpatialSupport ∧
      ∀ p r, a p r = (-r) ^ ((-δ : ℝ) : ℂ) • c.coefficient p r := by
  obtain ⟨c, hc⟩ := mem_weakParameterSymbols_iff.1 ha
  refine ⟨c, WeakParameterSymbol.hasCompactSpatialSupport_iff_forall_mem.2
    ⟨K, hK, fun x hx ξ r hr ↦ ?_⟩, hc⟩
  have hr0 : (-r) ^ ((-δ : ℝ) : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.2 (.inl (neg_ne_zero.2 (ne_of_mem_of_not_mem hr h0)))
  exact (smul_eq_zero_iff_right hr0).1 ((hc _ r).symm.trans (haK x hx ξ r))

/-- A weakly parameter-dependent symbol of order `m` multiplied by `(-r) ^ (-δ')` and by
`(-r) ^ (-δ)` lies in `S^{m, δ' + δ}`. -/
private theorem mem_weakParameterSymbols_of_eq_smul_smul (h0 : (0 : ℂ) ∉ R)
    {a : CoordinateSpace n × CoordinateSpace n → ℂ → V →L[ℂ] W}
    (c : WeakParameterSymbol n R V W d m)
    (h : ∀ p r, a p r = (-r) ^ ((-δ' : ℝ) : ℂ) • (-r) ^ ((-δ : ℝ) : ℂ) • c.coefficient p r) :
    a ∈ weakParameterSymbols n R V W d m (δ' + δ) := by
  refine mem_weakParameterSymbols_iff_forall_mem.2 ⟨fun p r hr ↦ ?_, c, fun p r hr ↦ ?_⟩
  · rw [h, c.coefficient_of_notMem p r hr, smul_zero, smul_zero]
  · rw [h, smul_smul, ← Complex.cpow_add _ _ (neg_ne_zero.2 (ne_of_mem_of_not_mem hr h0))]
    congr 2
    push_cast
    ring

/-! ### The orders of a composition -/

section Composition

variable {b : ℂ → Symbol n W U μ'} {a : ℂ → Symbol n V W μ} {K : Set (CoordinateSpace n)}

/-- **The composition of operators adds both orders.** If the coefficients of the symbols `b(r)` and
`a(r)` form elements of `S^{m', δ'}` and `S^{m, δ}`, and the symbols `a(r)` vanish at the positions
outside one compact set, then the symbols `b(r) # a(r)` of the operators `Op(b(r)) ∘ Op(a(r))` form
an element of `S^{m' + m, δ' + δ}`. -/
theorem sharp_mem_weakParameterSymbols (h0 : (0 : ℂ) ∉ R)
    (hb : (fun p r ↦ (b r).coefficient p) ∈ weakParameterSymbols n R W U d m' δ')
    (ha : (fun p r ↦ (a r).coefficient p) ∈ weakParameterSymbols n R V W d m δ)
    (hK : IsCompact K) (haK : ∀ x ∉ K, ∀ ξ r, (a r).coefficient (x, ξ) = 0)
    (hc : ∀ r, (a r).HasCompactSpatialSupport) :
    (fun p r ↦ ((b r).sharp (a r) (hc r)).coefficient p) ∈
      weakParameterSymbols n R V U d (m' + m) (δ' + δ) := by
  obtain ⟨b', hb'⟩ := mem_weakParameterSymbols_iff.1 hb
  obtain ⟨a', ha'c, ha'⟩ := exists_hasCompactSpatialSupport_of_mem_weakParameterSymbols h0 ha hK haK
  refine mem_weakParameterSymbols_of_eq_smul_smul h0 (b'.sharp a' ha'c) fun ⟨x, ξ⟩ r ↦ ?_
  trans (((-r) ^ ((-δ' : ℝ) : ℂ) • b'.eval r).sharp ((-r) ^ ((-δ : ℝ) : ℂ) • a'.eval r)
    ((ha'c.eval r).smul _)).coefficient (x, ξ)
  · simp only [Symbol.coefficient_sharp, Symbol.coefficient_smul, Pi.smul_apply, hb', ha',
      WeakParameterSymbol.coefficient_eval]
  · rw [Symbol.smul_sharp, Symbol.sharp_smul _ (ha'c.eval r),
      ← WeakParameterSymbol.coefficient_eval, WeakParameterSymbol.eval_sharp]
    simp only [Symbol.coefficient_smul, Pi.smul_apply]

variable [CompleteSpace W] [CompleteSpace U]

/-- **The orders of the terms of the composition expansion.** For `b ∈ S^{m', δ'}` and
`a ∈ S^{m, δ}` the term `((-i)ᵏ / k!) ∑_{|w| = k} ∂_ξ^w b ∘ ∂_x^w a` lies in
`S^{m' + m - k, δ' + δ}`. -/
theorem sharpTerm_mem_weakParameterSymbols (h0 : (0 : ℂ) ∉ R)
    (hb : (fun p r ↦ (b r).coefficient p) ∈ weakParameterSymbols n R W U d m' δ')
    (ha : (fun p r ↦ (a r).coefficient p) ∈ weakParameterSymbols n R V W d m δ) (k : ℕ) :
    (fun p r ↦ ((b r).sharpTerm (a r) k).coefficient p) ∈
      weakParameterSymbols n R V U d (m' + m - k) (δ' + δ) := by
  obtain ⟨b', hb'⟩ := mem_weakParameterSymbols_iff.1 hb
  obtain ⟨a', ha'⟩ := mem_weakParameterSymbols_iff.1 ha
  refine mem_weakParameterSymbols_of_eq_smul_smul h0 (b'.sharpTerm a' k) fun p r ↦ ?_
  have hterm : (b'.sharpTerm a' k).coefficient p r =
      ((b'.eval r).sharpTerm (a'.eval r) k).coefficient p := by
    by_cases hr : r ∈ R
    · simp only [WeakParameterSymbol.eval_eq_toSymbol _ hr,
        ← WeakParameterSymbol.toSymbol_sharpTerm, WeakParameterSymbol.coefficient_toSymbol]
    · rw [WeakParameterSymbol.coefficient_of_notMem _ _ _ hr, b'.eval_of_notMem hr]
      simpa using (congrFun (Symbol.coefficient_smul_sharpTerm 0 (0 : Symbol n W U m')
        (a'.eval r) k) p).symm
  trans (((-r) ^ ((-δ' : ℝ) : ℂ) • b'.eval r).sharpTerm
    ((-r) ^ ((-δ : ℝ) : ℂ) • a'.eval r) k).coefficient p
  · exact congrFun (Symbol.coefficient_sharpTerm_congr (funext fun q ↦ by simp [hb'])
      (funext fun q ↦ by simp [ha']) k) p
  · rw [Symbol.coefficient_smul_sharpTerm, Symbol.coefficient_sharpTerm_smul, hterm]
    simp only [Pi.smul_apply]

/-- **The orders of the remainders of the composition expansion.** For `b ∈ S^{m', δ'}` and
`a ∈ S^{m, δ}`, with `a` vanishing at the positions outside a compact set, the remainder
`b # a - ∑_{k < N} sharpTerm b a k` lies in `S^{m' + m - N, δ' + δ}`: it gains `N` frequency orders
without a loss in the parameter order. -/
theorem sharpRemainder_mem_weakParameterSymbols (h0 : (0 : ℂ) ∉ R)
    (hb : (fun p r ↦ (b r).coefficient p) ∈ weakParameterSymbols n R W U d m' δ')
    (ha : (fun p r ↦ (a r).coefficient p) ∈ weakParameterSymbols n R V W d m δ)
    (hK : IsCompact K) (haK : ∀ x ∉ K, ∀ ξ r, (a r).coefficient (x, ξ) = 0)
    (hc : ∀ r, (a r).HasCompactSpatialSupport) (N : ℕ) :
    (fun p r ↦ ((b r).sharpRemainder (a r) (hc r) N).coefficient p) ∈
      weakParameterSymbols n R V U d (m' + m - N) (δ' + δ) := by
  obtain ⟨b', hb'⟩ := mem_weakParameterSymbols_iff.1 hb
  obtain ⟨a', ha'c, ha'⟩ := exists_hasCompactSpatialSupport_of_mem_weakParameterSymbols h0 ha hK haK
  refine mem_weakParameterSymbols_of_eq_smul_smul h0 (b'.sharpRemainder a' ha'c N) fun p r ↦ ?_
  have hrem : (b'.sharpRemainder a' ha'c N).coefficient p r =
      ((b'.eval r).sharpRemainder (a'.eval r) (ha'c.eval r) N).coefficient p := by
    by_cases hr : r ∈ R
    · rw [← WeakParameterSymbol.coefficient_toSymbol _ hr,
        WeakParameterSymbol.toSymbol_sharpRemainder]
      simp only [WeakParameterSymbol.eval_eq_toSymbol _ hr]
    · rw [WeakParameterSymbol.coefficient_of_notMem _ _ _ hr, b'.eval_of_notMem hr]
      simpa using (congrArg (fun s ↦ s.coefficient p) (Symbol.smul_sharpRemainder 0
        (0 : Symbol n W U m') (ha'c.eval r) N)).symm
  trans (((-r) ^ ((-δ' : ℝ) : ℂ) • b'.eval r).sharpRemainder
    ((-r) ^ ((-δ : ℝ) : ℂ) • a'.eval r) ((ha'c.eval r).smul _) N).coefficient p
  · exact congrFun (Symbol.coefficient_sharpRemainder_congr _ _ (funext fun q ↦ by simp [hb'])
      (funext fun q ↦ by simp [ha']) N) p
  · rw [Symbol.smul_sharpRemainder, Symbol.sharpRemainder_smul _ (ha'c.eval r), hrem]
    simp only [Symbol.coefficient_smul, Pi.smul_apply]

omit [CompleteSpace W] [CompleteSpace U] in
/-- **Smoothing symbols on the left.** If `b` is smoothing of parameter order `δ'`, that is, lies in
`S^{M, δ'}` for every `M`, then `b # a` is smoothing of parameter order `δ' + δ` for every
`a ∈ S^{m, δ}` vanishing at the positions outside a compact set. -/
theorem sharp_mem_weakParameterSymbols_of_forall_mem_left (h0 : (0 : ℂ) ∉ R)
    (hb : ∀ M, (fun p r ↦ (b r).coefficient p) ∈ weakParameterSymbols n R W U d M δ')
    (ha : (fun p r ↦ (a r).coefficient p) ∈ weakParameterSymbols n R V W d m δ)
    (hK : IsCompact K) (haK : ∀ x ∉ K, ∀ ξ r, (a r).coefficient (x, ξ) = 0)
    (hc : ∀ r, (a r).HasCompactSpatialSupport) (M : ℝ) :
    (fun p r ↦ ((b r).sharp (a r) (hc r)).coefficient p) ∈
      weakParameterSymbols n R V U d M (δ' + δ) := by
  simpa using sharp_mem_weakParameterSymbols h0 (hb (M - m)) ha hK haK hc

omit [CompleteSpace W] [CompleteSpace U] in
/-- **Smoothing symbols on the right.** If `a` vanishes at the positions outside a compact set and
is smoothing of parameter order `δ`, that is, lies in `S^{M, δ}` for every `M`, then `b # a` is
smoothing of parameter order `δ' + δ` for every `b ∈ S^{m', δ'}`. -/
theorem sharp_mem_weakParameterSymbols_of_forall_mem_right (h0 : (0 : ℂ) ∉ R)
    (hb : (fun p r ↦ (b r).coefficient p) ∈ weakParameterSymbols n R W U d m' δ')
    (ha : ∀ M, (fun p r ↦ (a r).coefficient p) ∈ weakParameterSymbols n R V W d M δ)
    (hK : IsCompact K) (haK : ∀ x ∉ K, ∀ ξ r, (a r).coefficient (x, ξ) = 0)
    (hc : ∀ r, (a r).HasCompactSpatialSupport) (M : ℝ) :
    (fun p r ↦ ((b r).sharp (a r) (hc r)).coefficient p) ∈
      weakParameterSymbols n R V U d M (δ' + δ) := by
  simpa using sharp_mem_weakParameterSymbols h0 hb (ha (M - m')) hK haK hc

end Composition

/-! ### Powers of operators -/

/-- **Powers of a family of operators.** Let `e(r)` be symbols which vanish at the positions outside
one compact set `K`, and `j ≥ 1`. The powers `Op(e(r)) ^ j` on Schwartz space are the quantizations
of symbols `c(r)`, which vanish at the positions outside `K` and lie in `S^{j m, j δ}` whenever
`e ∈ S^{m, δ}`. So if `e ∈ S^{m, -1}` with `m ≤ 0`, then `Op(e(r)) ^ j` has polynomial decay of
order `j` in the spectral parameter `λ = 1 / r`, and gains `-j m` frequency orders. -/
theorem exists_quantizeUniformCLM_eq_pow [CompleteSpace V] (h0 : (0 : ℂ) ∉ R)
    (e : ℂ → Symbol n V V μ) {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (heK : ∀ x ∉ K, ∀ ξ r, (e r).coefficient (x, ξ) = 0) {j : ℕ} (hj : j ≠ 0) :
    ∃ c : ℂ → Symbol n V V (j * μ), (∀ x ∉ K, ∀ ξ r, (c r).coefficient (x, ξ) = 0) ∧
      (∀ {d m δ : ℝ}, (fun p r ↦ (e r).coefficient p) ∈ weakParameterSymbols n R V V d m δ →
        (fun p r ↦ (c r).coefficient p) ∈ weakParameterSymbols n R V V d (j * m) (j * δ)) ∧
      ∀ r (hc : (c r).IsUniform) (he : (e r).IsUniform),
        (c r).quantizeUniformCLM hc = (e r).quantizeUniformCLM he ^ j := by
  have hec (r : ℂ) : (e r).HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨K, hK, fun x hx ξ ↦ heK x hx ξ r⟩
  induction j, Nat.one_le_iff_ne_zero.2 hj using Nat.le_induction with
  | base =>
    refine ⟨fun r ↦ Symbol.inclusion (by simp) (e r), fun x hx ξ r ↦ by simp [heK x hx ξ r],
      fun he ↦ by simpa using he, fun r hc he ↦ ?_⟩
    ext u x
    simp
  | succ j hj' ih =>
    obtain ⟨c, hcK, hcm, hcp⟩ := ih (Nat.one_le_iff_ne_zero.1 hj')
    have hcc (r : ℂ) : (c r).IsUniform := Symbol.HasCompactSpatialSupport.isUniform
      (Symbol.hasCompactSpatialSupport_iff.2 ⟨K, hK, fun x hx ξ ↦ hcK x hx ξ r⟩)
    refine ⟨fun r ↦ Symbol.inclusion (by push_cast; linarith) ((c r).sharp (e r) (hec r)),
      fun x hx ξ r ↦ by simp [Symbol.coefficient_sharp, hcK x hx], fun {d m δ} he ↦ ?_,
      fun r hc he ↦ ?_⟩
    · have h := sharp_mem_weakParameterSymbols h0 (hcm he) he hK heK hec
      rw [← add_one_mul, ← add_one_mul] at h
      simpa using h
    · rw [pow_succ, ← hcp r (hcc r) he, ContinuousLinearMap.mul_def]
      refine Eq.trans ?_ (Symbol.quantizeUniformCLM_sharp (hcc r) (hec r))
      ext u x
      simp

/-! ### Operator norms -/

section Sobolev

variable {V W U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [NormedAddCommGroup U]
  [InnerProductSpace ℂ U] [CompleteSpace U] {b : ℂ → Symbol n W U m'} {a : ℂ → Symbol n V W m}
  {K L : Set (CoordinateSpace n)}

/-- **The remainder operators of a composition.** For `b ∈ S^{m', δ'}` and `a ∈ S^{m, δ}`, both
vanishing at the positions outside compact sets, the difference of `Op(b(r)) ∘ Op(a(r))` and the
quantization of the first `N` terms of the expansion has norm `O(|λ| ^ (δ' + δ))` as an operator
`H^s → H^{s - (m' + m - N)}`. -/
theorem exists_forall_norm_quantizeSobolev_sharpRemainder_le (h0 : (0 : ℂ) ∉ R)
    (hb : (fun p r ↦ (b r).coefficient p) ∈ weakParameterSymbols n R W U d m' δ')
    (ha : (fun p r ↦ (a r).coefficient p) ∈ weakParameterSymbols n R V W d m δ)
    (hL : IsCompact L) (hbL : ∀ x ∉ L, ∀ ξ r, (b r).coefficient (x, ξ) = 0)
    (hK : IsCompact K) (haK : ∀ x ∉ K, ∀ ξ r, (a r).coefficient (x, ξ) = 0)
    (hc : ∀ r, (a r).HasCompactSpatialSupport) (N : ℕ) (s : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ r, ∀ hr : ((b r).sharpRemainder (a r) (hc r) N).HasCompactSpatialSupport,
      ‖((b r).sharpRemainder (a r) (hc r) N).quantizeSobolev hr s‖ ≤ C * ‖r‖ ^ (-(δ' + δ)) := by
  refine exists_forall_norm_quantizeSobolev_le_of_mem_weakParameterSymbols
    (sharpRemainder_mem_weakParameterSymbols h0 hb ha hK haK hc N) (fun _ _ ↦ rfl) hL
    (fun x hx ξ r ↦ ?_) s
  have hterm (k : ℕ) : ((b r).sharpTerm (a r) k).coefficient (x, ξ) = 0 := by
    rw [Symbol.coefficient_sharpTerm_congr_left (a := (0 : Symbol n W U m'))
      (fun η ↦ by simp [hbL x hx])]
    simpa using congrFun (Symbol.coefficient_smul_sharpTerm 0 (0 : Symbol n W U m') (a r) k) (x, ξ)
  rw [Symbol.coefficient_sharpRemainder]
  simp [Symbol.coefficient_sharp, hbL x hx, hterm]

end Sobolev

end TauCeti
