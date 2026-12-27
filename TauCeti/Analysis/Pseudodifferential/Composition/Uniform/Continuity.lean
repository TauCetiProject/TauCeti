/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Uniform.Basic

/-!
# Seminorm estimates for the composition of uniform symbols

Let `a` and `b` be symbols of orders `m'` and `m` on `ℝⁿ` whose estimates hold uniformly in the
position (`TauCeti.Symbol.IsUniform`). Their composition
`a # b = TauCeti.Symbol.uniformSharp a b hb` is a uniform symbol of order `m' + m` with
`Op(a # b) = Op(a) ∘ Op(b)`, and it has the uniform asymptotic expansion `∑ₖ sharpTerm a b k`. This
file names the remainders

`R_N(a, b) = a # b - ∑_{k < N} sharpTerm a b k`

of this expansion as uniform symbols of order `m' + m - N`, and bounds each constant of the symbol
estimates of `a # b` and of `R_N(a, b)` by a product of finitely many constants of `a` and finitely
many constants of `b`. All constants are taken over all positions, and no support condition is
imposed on either symbol. For right factors vanishing outside a fixed compact set the corresponding
statements, with seminorms over compact sets of positions, are in
`TauCeti.Analysis.Pseudodifferential.Composition.Continuity`.

## Main definitions and results

* `TauCeti.Symbol.uniformSharpRemainder`: the remainder `R_N(a, b)`, a uniform symbol of order
  `m' + m - N`, with
  `TauCeti.Symbol.uniformSharp_eq_sum_sharpTerm_add_uniformSharpRemainder`. It is bilinear in
  `(a, b)`, satisfies the Leibniz rules, and agrees with `TauCeti.Symbol.sharpRemainder` when `b`
  has compact spatial support.
* `TauCeti.Symbol.exists_norm_mixedDeriv_uniformSharpRemainder_le` and
  `TauCeti.Symbol.exists_norm_mixedDeriv_uniformSharp_le`: **the bilinear estimates**. For all
  words `α`, `β` there are finitely many pairs of words and a constant `C` such that, if the
  corresponding constants of `a` are at most `A` and those of `b` at most `B`, then
  `‖∂_x^α ∂_ξ^β R_N(a, b)(x, ξ)‖ ≤ C A B ⟨ξ⟩ ^ (m' + m - N - |β|)` for all `x` and `ξ`, and
  likewise for `a # b` with `N = 0`.
* `TauCeti.Symbol.eventually_norm_mixedDeriv_uniformSharpRemainder_sub_le` and
  `TauCeti.Symbol.eventually_norm_mixedDeriv_uniformSharp_sub_le`: **joint continuity**. If all
  constants of `a t - a₀` and of `b t - b₀` tend to `0` along a filter, then so do all constants
  of `R_N(a t, b t) - R_N(a₀, b₀)` and of `a t # b t - a₀ # b₀`.

## The estimates

The remainder estimates hold with common constants for families of pairs `(aᵢ, bᵢ)` whose estimates
have common constants (`TauCeti.Symbol.exists_forall_norm_mixedDeriv_sub_sum_sharpTerm_le`). Since
the remainder is homogeneous in each factor, this bounds it by finitely many of the constants of the
factors: otherwise suitably rescaled pairs `(aₖ, bₖ)` would violate the common bound
(`TauCeti.Symbol.exists_finset_forall_le_of_forall_seq_isUniform₂`). Continuity follows from the
bilinear estimates and

`R_N(a, b) - R_N(a₀, b₀) = R_N(a - a₀, b - b₀) + R_N(a - a₀, b₀) + R_N(a₀, b - b₀)`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Theorem 18.1.8.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (2.5)–(2.7).
-/

public section

noncomputable section

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m m' : ℝ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]

/-! ### The remainders of the composition expansion -/

section Remainder

variable {a : Symbol n W U m'} {b : Symbol n V W m}

/-- The remainder `a # b - ∑_{k < N} sharpTerm a b k` of the composition expansion of two uniform
symbols after `N` terms, a symbol of order `m' + m - N`
(`uniformSharp_eq_sum_sharpTerm_add_uniformSharpRemainder`). -/
def uniformSharpRemainder (a : Symbol n W U m') (b : Symbol n V W m) (ha : a.IsUniform)
    (hb : b.IsUniform) (N : ℕ) : Symbol n V U (m' + m - N) :=
  (isUniformAsymptoticSum_iff.1 (ha.isUniformAsymptoticSum_uniformSharp hb) N).choose

/-- The remainders of the composition expansion of uniform symbols are uniform. -/
@[simp]
theorem isUniform_uniformSharpRemainder (ha : a.IsUniform) (hb : b.IsUniform) (N : ℕ) :
    (a.uniformSharpRemainder b ha hb N).IsUniform :=
  (isUniformAsymptoticSum_iff.1 (ha.isUniformAsymptoticSum_uniformSharp hb) N).choose_spec.1

@[simp]
theorem coefficient_uniformSharpRemainder (ha : a.IsUniform) (hb : b.IsUniform) (N : ℕ) :
    (a.uniformSharpRemainder b ha hb N).coefficient =
      (a.uniformSharp b hb).coefficient -
        ∑ k ∈ Finset.range N, (a.sharpTerm b k).coefficient := by
  refine (isUniformAsymptoticSum_iff.1
    (ha.isUniformAsymptoticSum_uniformSharp hb) N).choose_spec.2.symm.trans ?_
  rw [coefficient_inclusion]

/-- Symbols with the same coefficient functions give remainders with the same coefficient
functions, even when the symbols are assigned different orders. -/
theorem coefficient_uniformSharpRemainder_congr {μ μ' : ℝ} {a' : Symbol n W U μ'}
    {b' : Symbol n V W μ} (ha : a.IsUniform) (hb : b.IsUniform) (ha' : a'.IsUniform)
    (hb' : b'.IsUniform) (haa' : a.coefficient = a'.coefficient)
    (hbb' : b.coefficient = b'.coefficient) (N : ℕ) :
    (a.uniformSharpRemainder b ha hb N).coefficient =
      (a'.uniformSharpRemainder b' ha' hb' N).coefficient := by
  simp only [coefficient_uniformSharpRemainder, coefficient_uniformSharp_congr hb hb' haa' hbb',
    coefficient_sharpTerm_congr haa' hbb']

/-- **The expansion of the composition with remainder.** For every `N`,
`a # b = ∑_{k < N} sharpTerm a b k + R_N(a, b)`, where `sharpTerm a b k` is the term
`((-i)^k / k!) ∑_{|w| = k} ∂_ξ^w a ∘ ∂_x^w b` of order `m' + m - k` and `R_N(a, b)` has order
`m' + m - N`. -/
theorem uniformSharp_eq_sum_sharpTerm_add_uniformSharpRemainder (ha : a.IsUniform)
    (hb : b.IsUniform) (N : ℕ) :
    a.uniformSharp b hb =
      ∑ k ∈ Finset.range N, inclusion (sub_le_self _ (Nat.cast_nonneg k)) (a.sharpTerm b k) +
        inclusion (sub_le_self _ (Nat.cast_nonneg N)) (a.uniformSharpRemainder b ha hb N) := by
  ext1
  simp

/-- The composition `a # b` of uniform symbols is the pointwise composition `a ∘ b` up to a uniform
symbol of order `m' + m - 1`. -/
theorem uniformSharp_eq_comp_add_uniformSharpRemainder_one (ha : a.IsUniform) (hb : b.IsUniform) :
    a.uniformSharp b hb =
      a.comp b + inclusion (by simp) (a.uniformSharpRemainder b ha hb 1) := by
  ext1
  funext p
  simp

/-- If the right factor has compact spatial support, these are the remainders
`TauCeti.Symbol.sharpRemainder`. -/
theorem uniformSharpRemainder_eq_sharpRemainder (ha : a.IsUniform)
    (hb : b.HasCompactSpatialSupport) (N : ℕ) :
    a.uniformSharpRemainder b ha hb.isUniform N = a.sharpRemainder b hb N := by
  ext1
  simp [uniformSharp_eq_sharp hb]

/-- **The Leibniz rule for the remainder in the position.**
`∂_{xⱼ} R_N(a, b) = R_N(∂_{xⱼ} a, b) + R_N(a, ∂_{xⱼ} b)`. -/
theorem spatialDeriv_uniformSharpRemainder (ha : a.IsUniform) (hb : b.IsUniform) (N : ℕ)
    (j : Fin n) :
    spatialDeriv j (a.uniformSharpRemainder b ha hb N) =
      (spatialDeriv j a).uniformSharpRemainder b (ha.spatialDeriv j) hb N +
        a.uniformSharpRemainder (spatialDeriv j b) ha (hb.spatialDeriv j) N := by
  have h := congrArg (spatialDeriv j)
    (uniformSharp_eq_sum_sharpTerm_add_uniformSharpRemainder ha hb N)
  simp only [spatialDeriv_uniformSharp, map_add, map_sum, spatialDeriv_inclusion,
    spatialDeriv_sharpTerm] at h
  have h' := congrArg coefficient h
  simp only [coefficient_add, coefficient_sum, coefficient_inclusion, Finset.sum_add_distrib] at h'
  ext1
  simp only [coefficient_add, coefficient_uniformSharpRemainder]
  rw [← sub_eq_iff_eq_add'] at h'
  rw [← h']
  abel

/-- **The Leibniz rule for the remainder in the frequency.**
`∂_{ξⱼ} R_N(a, b) = R_N(∂_{ξⱼ} a, b) + R_N(a, ∂_{ξⱼ} b)` on coefficients; the three symbols have
the same order `m' + m - N - 1`, written differently. -/
theorem coefficient_frequencyDeriv_uniformSharpRemainder (ha : a.IsUniform) (hb : b.IsUniform)
    (N : ℕ) (j : Fin n) :
    (frequencyDeriv j (a.uniformSharpRemainder b ha hb N)).coefficient =
      ((frequencyDeriv j a).uniformSharpRemainder b (ha.frequencyDeriv j) hb N).coefficient +
        (a.uniformSharpRemainder (frequencyDeriv j b) ha (hb.frequencyDeriv j) N).coefficient := by
  funext ⟨x, ξ⟩
  have h := congrArg (fun c ↦ (frequencyDeriv j c).coefficient (x, ξ))
    (uniformSharp_eq_sum_sharpTerm_add_uniformSharpRemainder ha hb N)
  simp only [coefficient_frequencyDeriv_uniformSharp, map_add, map_sum, frequencyDeriv_inclusion,
    coefficient_add, coefficient_sum, coefficient_inclusion, Pi.add_apply, Finset.sum_apply,
    coefficient_frequencyDeriv_sharpTerm, Finset.sum_add_distrib] at h
  simp only [Pi.add_apply, coefficient_uniformSharpRemainder, Pi.sub_apply, Finset.sum_apply]
  rw [← sub_eq_iff_eq_add'] at h
  rw [← h]
  abel

/-! #### Bilinearity of the remainder -/

/-- The remainder of the composition expansion is additive in the left symbol. -/
theorem add_uniformSharpRemainder {a₁ a₂ : Symbol n W U m'} (ha₁ : a₁.IsUniform)
    (ha₂ : a₂.IsUniform) (hb : b.IsUniform) (N : ℕ) :
    (a₁ + a₂).uniformSharpRemainder b (ha₁.add ha₂) hb N =
      a₁.uniformSharpRemainder b ha₁ hb N + a₂.uniformSharpRemainder b ha₂ hb N := by
  ext1
  simp only [coefficient_add, coefficient_uniformSharpRemainder, add_uniformSharp,
    coefficient_sharpTerm_eq_add_left (coefficient_add a₁ a₂), Finset.sum_add_distrib]
  abel

/-- The remainder of the composition expansion is additive in the right symbol. -/
theorem uniformSharpRemainder_add (ha : a.IsUniform) {b₁ b₂ : Symbol n V W m}
    (hb₁ : b₁.IsUniform) (hb₂ : b₂.IsUniform) (N : ℕ) :
    a.uniformSharpRemainder (b₁ + b₂) ha (hb₁.add hb₂) N =
      a.uniformSharpRemainder b₁ ha hb₁ N + a.uniformSharpRemainder b₂ ha hb₂ N := by
  ext1
  simp only [coefficient_add, coefficient_uniformSharpRemainder, uniformSharp_add a hb₁ hb₂,
    coefficient_sharpTerm_eq_add_right (coefficient_add b₁ b₂), Finset.sum_add_distrib]
  abel

/-- The remainder of the composition expansion is homogeneous in the left symbol. -/
@[simp]
theorem smul_uniformSharpRemainder (c : ℂ) (ha : a.IsUniform) (hb : b.IsUniform) (N : ℕ) :
    (c • a).uniformSharpRemainder b (ha.smul c) hb N = c • a.uniformSharpRemainder b ha hb N := by
  have h (k : ℕ) : ((c • a).sharpTerm b k).coefficient = c • (a.sharpTerm b k).coefficient := by
    simpa using coefficient_sharpTerm_eq_sum_left {()} (fun _ ↦ c) (fun _ ↦ a) (by simp) b k
  ext1
  simp only [coefficient_smul, coefficient_uniformSharpRemainder, smul_uniformSharp, h,
    ← Finset.smul_sum, smul_sub]

/-- The remainder of the composition expansion is homogeneous in the right symbol. -/
@[simp]
theorem uniformSharpRemainder_smul (ha : a.IsUniform) (hb : b.IsUniform) (c : ℂ) (N : ℕ) :
    a.uniformSharpRemainder (c • b) ha (hb.smul c) N = c • a.uniformSharpRemainder b ha hb N := by
  have h (k : ℕ) : (a.sharpTerm (c • b) k).coefficient = c • (a.sharpTerm b k).coefficient := by
    simpa using coefficient_sharpTerm_eq_sum_right {()} (fun _ ↦ c) (fun _ ↦ b) (by simp) a k
  ext1
  simp only [coefficient_smul, coefficient_uniformSharpRemainder, uniformSharp_smul a hb, h,
    ← Finset.smul_sum, smul_sub]

@[simp]
theorem zero_uniformSharpRemainder (hb : b.IsUniform) (N : ℕ) :
    (0 : Symbol n W U m').uniformSharpRemainder b isUniform_zero hb N = 0 := by
  simpa using smul_uniformSharpRemainder (0 : ℂ) (isUniform_zero (V := W) (W := U)) hb N

@[simp]
theorem uniformSharpRemainder_zero (ha : a.IsUniform) (N : ℕ) :
    a.uniformSharpRemainder (0 : Symbol n V W m) ha isUniform_zero N = 0 := by
  simpa using uniformSharpRemainder_smul ha (isUniform_zero (V := V) (W := W)) 0 N

@[simp]
theorem neg_uniformSharpRemainder (ha : a.IsUniform) (hb : b.IsUniform) (N : ℕ) :
    (-a).uniformSharpRemainder b ha.neg hb N = -a.uniformSharpRemainder b ha hb N := by
  simpa using smul_uniformSharpRemainder (-1 : ℂ) ha hb N

@[simp]
theorem uniformSharpRemainder_neg (ha : a.IsUniform) (hb : b.IsUniform) (N : ℕ) :
    a.uniformSharpRemainder (-b) ha hb.neg N = -a.uniformSharpRemainder b ha hb N := by
  simpa using uniformSharpRemainder_smul ha hb (-1) N

/-- The remainder of the composition expansion is subtractive in the left symbol. -/
theorem sub_uniformSharpRemainder {a₁ a₂ : Symbol n W U m'} (ha₁ : a₁.IsUniform)
    (ha₂ : a₂.IsUniform) (hb : b.IsUniform) (N : ℕ) :
    (a₁ - a₂).uniformSharpRemainder b (ha₁.sub ha₂) hb N =
      a₁.uniformSharpRemainder b ha₁ hb N - a₂.uniformSharpRemainder b ha₂ hb N := by
  simp only [sub_eq_add_neg, add_uniformSharpRemainder ha₁ ha₂.neg,
    neg_uniformSharpRemainder ha₂]

/-- The remainder of the composition expansion is subtractive in the right symbol. -/
theorem uniformSharpRemainder_sub (ha : a.IsUniform) {b₁ b₂ : Symbol n V W m}
    (hb₁ : b₁.IsUniform) (hb₂ : b₂.IsUniform) (N : ℕ) :
    a.uniformSharpRemainder (b₁ - b₂) ha (hb₁.sub hb₂) N =
      a.uniformSharpRemainder b₁ ha hb₁ N - a.uniformSharpRemainder b₂ ha hb₂ N := by
  simp only [sub_eq_add_neg, uniformSharpRemainder_add ha hb₁ hb₂.neg,
    uniformSharpRemainder_neg ha hb₂]

/-- Raising the order of the left symbol raises the order of the remainder. -/
theorem inclusion_uniformSharpRemainder {m'' : ℝ} (h : m' ≤ m'') (ha : a.IsUniform)
    (hb : b.IsUniform) (N : ℕ) :
    (inclusion h a).uniformSharpRemainder b (ha.inclusion h) hb N =
      inclusion (by linarith) (a.uniformSharpRemainder b ha hb N) := by
  ext1
  rw [coefficient_inclusion]
  exact coefficient_uniformSharpRemainder_congr _ _ _ _ (by simp) rfl N

/-- Raising the order of the right symbol raises the order of the remainder. -/
theorem uniformSharpRemainder_inclusion {m'' : ℝ} (h : m ≤ m'') (ha : a.IsUniform)
    (hb : b.IsUniform) (N : ℕ) :
    a.uniformSharpRemainder (inclusion h b) ha (hb.inclusion h) N =
      inclusion (by linarith) (a.uniformSharpRemainder b ha hb N) := by
  ext1
  rw [coefficient_inclusion]
  exact coefficient_uniformSharpRemainder_congr _ _ _ _ rfl (by simp) N

end Remainder

/-! ### Bilinear estimates by finitely many seminorms -/

/-- **Estimates of the remainders of the composition expansion.** For every `N` and words `α`, `β`
there are finitely many pairs of words `(αᵢ, βᵢ)` and a constant `C` such that, for all uniform
symbols `a` of order `m'` and `b` of order `m` and all `A` and `B`, if

`‖∂_x^αᵢ ∂_ξ^βᵢ a(x, ξ)‖ ≤ A ⟨ξ⟩ ^ (m' - |βᵢ|)` and `‖∂_x^αᵢ ∂_ξ^βᵢ b(x, ξ)‖ ≤ B ⟨ξ⟩ ^ (m - |βᵢ|)`

for all `i`, `x` and `ξ`, then the remainder `R_N(a, b) = a # b - ∑_{k < N} sharpTerm a b k`
satisfies

`‖∂_x^α ∂_ξ^β R_N(a, b)(x, ξ)‖ ≤ C A B ⟨ξ⟩ ^ (m' + m - N - |β|)` for all `x` and `ξ`.

No support condition is imposed on `a` or `b`. -/
theorem exists_norm_mixedDeriv_uniformSharpRemainder_le (N : ℕ) (α β : List (Fin n)) :
    ∃ (s : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n W U m') (b : Symbol n V W m) (ha : a.IsUniform) (hb : b.IsUniform)
        (A B : ℝ),
        (∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 a.coefficient x ξ‖ ≤
          A * (1 + ‖ξ‖ ^ 2) ^ ((m' - i.2.length) / 2)) →
        (∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 b.coefficient x ξ‖ ≤
          B * (1 + ‖ξ‖ ^ 2) ^ ((m - i.2.length) / 2)) →
        ∀ x ξ, ‖mixedDeriv α β (a.uniformSharpRemainder b ha hb N).coefficient x ξ‖ ≤
          C * A * B * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - β.length) / 2) := by
  obtain ⟨s, C, hC0, hC⟩ := exists_finset_forall_le_of_forall_seq_isUniform₂
    (fun (a : Symbol n W U m') (b : Symbol n V W m) ha hb
      (q : CoordinateSpace n × CoordinateSpace n) ↦
        ‖mixedDeriv α β (a.uniformSharpRemainder b ha hb N).coefficient q.1 q.2‖)
    (fun q ↦ (1 + ‖q.2‖ ^ 2) ^ ((m' + m - N - β.length) / 2)) (fun _ ↦ by positivity)
    (fun c hc a b ha hb q ↦ by
      rw [smul_uniformSharpRemainder _ ha, coefficient_smul, mixedDeriv_const_smul, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg hc.le])
    (fun c hc a b ha hb q ↦ by
      rw [uniformSharpRemainder_smul ha hb, coefficient_smul, mixedDeriv_const_smul, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg hc.le])
    (fun a b ha hb habd hbbd ↦ by
      obtain ⟨C, hC⟩ := exists_forall_norm_mixedDeriv_sub_sum_sharpTerm_le ha habd hb hbbd
        (fun k ↦ (ha k).uniformSharp (hb k))
        (fun k ↦ (quantizeUniformCLM_uniformSharp (ha k) (hb k)).symm) N α β
      exact ⟨C, fun k q ↦ by simpa only [coefficient_uniformSharpRemainder] using hC k q.1 q.2⟩)
  exact ⟨s, C, hC0, fun a b ha hb A B hA hB x ξ ↦ hC a b ha hb A B hA hB (x, ξ)⟩

/-- **Estimates of the composition of uniform symbols.** For all words `α`, `β` there are finitely
many pairs of words `(αᵢ, βᵢ)` and a constant `C` such that, for all uniform symbols `a` of order
`m'` and `b` of order `m` and all `A` and `B`, if

`‖∂_x^αᵢ ∂_ξ^βᵢ a(x, ξ)‖ ≤ A ⟨ξ⟩ ^ (m' - |βᵢ|)` and `‖∂_x^αᵢ ∂_ξ^βᵢ b(x, ξ)‖ ≤ B ⟨ξ⟩ ^ (m - |βᵢ|)`

for all `i`, `x` and `ξ`, then `‖∂_x^α ∂_ξ^β (a # b)(x, ξ)‖ ≤ C A B ⟨ξ⟩ ^ (m' + m - |β|)` for all
`x` and `ξ`. -/
theorem exists_norm_mixedDeriv_uniformSharp_le (α β : List (Fin n)) :
    ∃ (s : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n W U m') (b : Symbol n V W m) (_ : a.IsUniform) (hb : b.IsUniform)
        (A B : ℝ),
        (∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 a.coefficient x ξ‖ ≤
          A * (1 + ‖ξ‖ ^ 2) ^ ((m' - i.2.length) / 2)) →
        (∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 b.coefficient x ξ‖ ≤
          B * (1 + ‖ξ‖ ^ 2) ^ ((m - i.2.length) / 2)) →
        ∀ x ξ, ‖mixedDeriv α β (a.uniformSharp b hb).coefficient x ξ‖ ≤
          C * A * B * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - β.length) / 2) := by
  obtain ⟨s, C, hC0, hC⟩ := exists_norm_mixedDeriv_uniformSharpRemainder_le (V := V) (W := W)
    (U := U) (m := m) (m' := m') 0 α β
  exact ⟨s, C, hC0, fun a b ha hb A B hA hB ↦ by simpa using hC a b ha hb A B hA hB⟩

/-! ### Joint continuity -/

omit [CompleteSpace V] [CompleteSpace W] in
/-- Finitely many of the estimates of a uniform symbol hold with a common constant. -/
private theorem IsUniform.exists_forall_mem_norm_mixedDeriv_le {a : Symbol n V W m}
    (ha : a.IsUniform) (s : Finset (List (Fin n) × List (Fin n))) :
    ∃ A, 0 ≤ A ∧ ∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 a.coefficient x ξ‖ ≤
      A * (1 + ‖ξ‖ ^ 2) ^ ((m - i.2.length) / 2) := by
  choose A hA0 hA using isUniform_iff.1 ha
  refine ⟨∑ i ∈ s, A i.1 i.2, Finset.sum_nonneg fun i _ ↦ hA0 _ _, fun i hi x ξ ↦
    (hA i.1 i.2 x ξ).trans ?_⟩
  gcongr
  exact Finset.single_le_sum (f := fun i ↦ A i.1 i.2) (fun i _ ↦ hA0 _ _) hi

/-- **Joint continuity of the remainders of the composition expansion.** If the uniform symbols
`a t` of order `m'` and `b t` of order `m` converge to the uniform symbols `a₀` and `b₀` along a
filter, in the sense that every constant of the symbol estimates of `a t - a₀` and `b t - b₀` tends
to `0`, then for every `N` the remainders `R_N(a t, b t)` converge to `R_N(a₀, b₀)` in the same
sense, as symbols of order `m' + m - N`. -/
theorem eventually_norm_mixedDeriv_uniformSharpRemainder_sub_le {X : Type*} {l : Filter X}
    {a : X → Symbol n W U m'} (ha : ∀ t, (a t).IsUniform) {a₀ : Symbol n W U m'}
    (ha₀ : a₀.IsUniform) {b : X → Symbol n V W m} (hb : ∀ t, (b t).IsUniform) {b₀ : Symbol n V W m}
    (hb₀ : b₀.IsUniform)
    (hla : ∀ (α β : List (Fin n)) (ε : ℝ), 0 < ε → ∀ᶠ t in l, ∀ x ξ,
      ‖mixedDeriv α β (a t - a₀).coefficient x ξ‖ ≤ ε * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2))
    (hlb : ∀ (α β : List (Fin n)) (ε : ℝ), 0 < ε → ∀ᶠ t in l, ∀ x ξ,
      ‖mixedDeriv α β (b t - b₀).coefficient x ξ‖ ≤ ε * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2))
    (N : ℕ) (α β : List (Fin n)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in l, ∀ x ξ,
      ‖mixedDeriv α β ((a t).uniformSharpRemainder (b t) (ha t) (hb t) N -
        a₀.uniformSharpRemainder b₀ ha₀ hb₀ N).coefficient x ξ‖ ≤
          ε * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - β.length) / 2) := by
  obtain ⟨s, C, hC0, hC⟩ := exists_norm_mixedDeriv_uniformSharpRemainder_le (V := V) (W := W)
    (U := U) (m := m) (m' := m') N α β
  obtain ⟨A, hA0, hA⟩ := ha₀.exists_forall_mem_norm_mixedDeriv_le s
  obtain ⟨B, hB0, hB⟩ := hb₀.exists_forall_mem_norm_mixedDeriv_le s
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, C * δ * δ + C * δ * B + C * A * δ ≤ ε := by
    have hδ : 0 < min 1 (ε / (C * (1 + A + B) + 1)) := lt_min one_pos (by positivity)
    refine ⟨_, hδ, ?_⟩
    set δ := min 1 (ε / (C * (1 + A + B) + 1))
    have h₁ : δ * (C * (1 + A + B) + 1) ≤ ε :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h₂ : C * δ * δ ≤ C * δ := mul_le_of_le_one_right (by positivity) (min_le_left _ _)
    linarith
  filter_upwards [(Filter.eventually_all_finset s).2 fun i _ ↦ hla i.1 i.2 δ hδ,
    (Filter.eventually_all_finset s).2 fun i _ ↦ hlb i.1 i.2 δ hδ] with t hat hbt x ξ
  have ha' := (ha t).sub ha₀
  have hb' := (hb t).sub hb₀
  have hsplit : (a t).uniformSharpRemainder (b t) (ha t) (hb t) N -
      a₀.uniformSharpRemainder b₀ ha₀ hb₀ N =
        (a t - a₀).uniformSharpRemainder (b t - b₀) ha' hb' N +
        (a t - a₀).uniformSharpRemainder b₀ ha' hb₀ N +
        a₀.uniformSharpRemainder (b t - b₀) ha₀ hb' N := by
    rw [uniformSharpRemainder_sub ha' (hb t) hb₀, uniformSharpRemainder_sub ha₀ (hb t) hb₀,
      sub_uniformSharpRemainder (ha t) ha₀ (hb t)]
    abel
  have h₁ := hC _ _ ha' hb' δ δ hat hbt x ξ
  have h₂ := hC _ _ ha' hb₀ δ B hat hB x ξ
  have h₃ := hC _ _ ha₀ hb' A δ hA hbt x ξ
  rw [hsplit, coefficient_add, coefficient_add]
  refine (norm_mixedDeriv_add_le ((contDiff_coefficient _).add (contDiff_coefficient _))
    (contDiff_coefficient _) (norm_mixedDeriv_add_le (contDiff_coefficient _)
      (contDiff_coefficient _) h₁ h₂) h₃).trans ?_
  gcongr

/-- **Joint continuity of the composition of uniform symbols.** If the uniform symbols `a t` of
order `m'` and `b t` of order `m` converge to the uniform symbols `a₀` and `b₀` along a filter, in
the sense that every constant of the symbol estimates of `a t - a₀` and `b t - b₀` tends to `0`,
then the composition symbols `a t # b t` converge to `a₀ # b₀` in the same sense. -/
theorem eventually_norm_mixedDeriv_uniformSharp_sub_le {X : Type*} {l : Filter X}
    {a : X → Symbol n W U m'} (ha : ∀ t, (a t).IsUniform) {a₀ : Symbol n W U m'}
    (ha₀ : a₀.IsUniform) {b : X → Symbol n V W m} (hb : ∀ t, (b t).IsUniform) {b₀ : Symbol n V W m}
    (hb₀ : b₀.IsUniform)
    (hla : ∀ (α β : List (Fin n)) (ε : ℝ), 0 < ε → ∀ᶠ t in l, ∀ x ξ,
      ‖mixedDeriv α β (a t - a₀).coefficient x ξ‖ ≤ ε * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2))
    (hlb : ∀ (α β : List (Fin n)) (ε : ℝ), 0 < ε → ∀ᶠ t in l, ∀ x ξ,
      ‖mixedDeriv α β (b t - b₀).coefficient x ξ‖ ≤ ε * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2))
    (α β : List (Fin n)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in l, ∀ x ξ,
      ‖mixedDeriv α β ((a t).uniformSharp (b t) (hb t) -
        a₀.uniformSharp b₀ hb₀).coefficient x ξ‖ ≤
          ε * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - β.length) / 2) := by
  simpa using eventually_norm_mixedDeriv_uniformSharpRemainder_sub_le ha ha₀ hb hb₀ hla hlb 0 α β hε

end Symbol

end TauCeti
