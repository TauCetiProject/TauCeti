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
position (`TauCeti.Symbol.IsUniform`), and let `a # b = TauCeti.Symbol.uniformSharp a b hb` be the
symbol of `Op(a) ∘ Op(b)`. This file bounds `a # b` and all remainders

`R_N(a, b) = a # b - ∑_{k < N} sharpTerm a b k`

of its asymptotic expansion by finitely many constants of the symbol estimates of `a` and of `b`,
bilinearly. The constants of `a` and `b` and those of the remainders are taken over all positions,
and no support condition is imposed. So every truncation of the expansion has a remainder of the
claimed order `m' + m - N` which depends continuously on the two factors. For right factors
vanishing outside a fixed compact set, the corresponding statements with constants over compact sets
of positions are in `TauCeti.Analysis.Pseudodifferential.Composition.Continuity`.

## Main definitions

* `TauCeti.Symbol.uniformSharpRemainder`: the remainder `R_N(a, b)`, a symbol of order `m' + m - N`
  whose estimates hold uniformly in the position.

## Main results

* `TauCeti.Symbol.uniformSharp_eq_sum_sharpTerm_add_uniformSharpRemainder`: the expansion
  `a # b = ∑_{k < N} sharpTerm a b k + R_N(a, b)`.
* `TauCeti.Symbol.exists_norm_mixedDeriv_uniformSharpRemainder_le`: every constant of the estimates
  of order `m' + m - N` of `R_N(a, b)` is bounded by a multiple of the product of finitely many
  constants of `a` and finitely many constants of `b`. The case `N = 0` is
  `TauCeti.Symbol.exists_norm_mixedDeriv_uniformSharp_le`, for `a # b`.
* `TauCeti.Symbol.eventually_norm_mixedDeriv_uniformSharpRemainder_sub_le` and
  `TauCeti.Symbol.eventually_norm_mixedDeriv_uniformSharp_sub_le`: if `a t → a₀` and `b t → b₀` in
  all these constants, then `R_N(a t, b t) → R_N(a₀, b₀)` and `a t # b t → a₀ # b₀`.

The remainder estimates hold with common constants for all families of symbols whose estimates have
common constants
(`TauCeti.Symbol.IsUniformFamily.exists_norm_mixedDeriv_uniformSharp_sub_sum_sharpTerm_le`), and
since `R_N` is bilinear this implies the bound by finitely many constants
(`TauCeti.Symbol.exists_finset_forall_le_mul_of_forall_seq_isUniform`). Continuity follows by
writing `R_N(a, b) - R_N(a₀, b₀) = R_N(a - a₀, b - b₀) + R_N(a - a₀, b₀) + R_N(a₀, b - b₀)`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1,
  Theorem 18.1.8.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (2.5)–(2.7).
-/

public section

noncomputable section

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m m' : ℝ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]
  [CompleteSpace V] [CompleteSpace W] [CompleteSpace U]

/-! ### The remainders of the composition expansion -/

/-- The remainder `a # b - ∑_{k < N} sharpTerm a b k` of the expansion of the composition of two
uniform symbols after `N` terms, a symbol of order `m' + m - N`
(`uniformSharp_eq_sum_sharpTerm_add_uniformSharpRemainder`). -/
def uniformSharpRemainder (a : Symbol n W U m') (b : Symbol n V W m) (ha : a.IsUniform)
    (hb : b.IsUniform) (N : ℕ) : Symbol n V U (m' + m - N) :=
  (isUniformAsymptoticSum_iff.1 (ha.isUniformAsymptoticSum_uniformSharp hb) N).choose

/-- The remainders of the composition expansion of uniform symbols are uniform. -/
@[simp]
theorem isUniform_uniformSharpRemainder {a : Symbol n W U m'} {b : Symbol n V W m}
    (ha : a.IsUniform) (hb : b.IsUniform) (N : ℕ) :
    (a.uniformSharpRemainder b ha hb N).IsUniform :=
  (isUniformAsymptoticSum_iff.1 (ha.isUniformAsymptoticSum_uniformSharp hb) N).choose_spec.1

@[simp]
theorem coefficient_uniformSharpRemainder {a : Symbol n W U m'} {b : Symbol n V W m}
    (ha : a.IsUniform) (hb : b.IsUniform) (N : ℕ) :
    (a.uniformSharpRemainder b ha hb N).coefficient =
      (a.uniformSharp b hb).coefficient - ∑ k ∈ Finset.range N, (a.sharpTerm b k).coefficient := by
  refine (isUniformAsymptoticSum_iff.1
    (ha.isUniformAsymptoticSum_uniformSharp hb) N).choose_spec.2.symm.trans ?_
  rw [coefficient_inclusion]

/-- **The expansion of the composition with remainder.** For uniform symbols `a` and `b` and every
`N`, `a # b = ∑_{k < N} sharpTerm a b k + R_N(a, b)`, where `sharpTerm a b k` is the term
`((-i)^k / k!) ∑_{|w| = k} ∂_ξ^w a ∘ ∂_x^w b` of order `m' + m - k` and `R_N(a, b)` has order
`m' + m - N`. -/
theorem uniformSharp_eq_sum_sharpTerm_add_uniformSharpRemainder {a : Symbol n W U m'}
    {b : Symbol n V W m} (ha : a.IsUniform) (hb : b.IsUniform) (N : ℕ) :
    a.uniformSharp b hb =
      ∑ k ∈ Finset.range N, inclusion (sub_le_self _ (Nat.cast_nonneg k)) (a.sharpTerm b k) +
        inclusion (sub_le_self _ (Nat.cast_nonneg N)) (a.uniformSharpRemainder b ha hb N) := by
  ext1
  simp

/-- When the right factor has compact spatial support, these are the remainders
`TauCeti.Symbol.sharpRemainder`. -/
theorem uniformSharpRemainder_eq_sharpRemainder {a : Symbol n W U m'} {b : Symbol n V W m}
    (ha : a.IsUniform) (hb : b.HasCompactSpatialSupport) (N : ℕ) :
    a.uniformSharpRemainder b ha hb.isUniform N = a.sharpRemainder b hb N := by
  ext1
  simp [uniformSharp_eq_sharp hb]

/-- The remainder of the composition expansion is additive in the left symbol. -/
theorem add_uniformSharpRemainder {a₁ a₂ : Symbol n W U m'} {b : Symbol n V W m}
    (ha₁ : a₁.IsUniform) (ha₂ : a₂.IsUniform) (hb : b.IsUniform) (N : ℕ) :
    (a₁ + a₂).uniformSharpRemainder b (ha₁.add ha₂) hb N =
      a₁.uniformSharpRemainder b ha₁ hb N + a₂.uniformSharpRemainder b ha₂ hb N := by
  ext1
  simp only [coefficient_add, coefficient_uniformSharpRemainder, add_uniformSharp,
    coefficient_sharpTerm_eq_add_left (coefficient_add a₁ a₂), Finset.sum_add_distrib]
  abel

/-- The remainder of the composition expansion is additive in the right symbol. -/
theorem uniformSharpRemainder_add {a : Symbol n W U m'} {b₁ b₂ : Symbol n V W m}
    (ha : a.IsUniform) (hb₁ : b₁.IsUniform) (hb₂ : b₂.IsUniform) (N : ℕ) :
    a.uniformSharpRemainder (b₁ + b₂) ha (hb₁.add hb₂) N =
      a.uniformSharpRemainder b₁ ha hb₁ N + a.uniformSharpRemainder b₂ ha hb₂ N := by
  ext1
  simp only [coefficient_add, coefficient_uniformSharpRemainder, uniformSharp_add a hb₁ hb₂,
    coefficient_sharpTerm_eq_add_right (coefficient_add b₁ b₂), Finset.sum_add_distrib]
  abel

/-- The remainder of the composition expansion is homogeneous in the left symbol. -/
@[simp]
theorem smul_uniformSharpRemainder (c : ℂ) {a : Symbol n W U m'} {b : Symbol n V W m}
    (ha : a.IsUniform) (hb : b.IsUniform) (N : ℕ) :
    (c • a).uniformSharpRemainder b (ha.smul c) hb N = c • a.uniformSharpRemainder b ha hb N := by
  have h (k : ℕ) : ((c • a).sharpTerm b k).coefficient = c • (a.sharpTerm b k).coefficient := by
    simpa using coefficient_sharpTerm_eq_sum_left {()} (fun _ ↦ c) (fun _ ↦ a) (by simp) b k
  ext1
  simp only [coefficient_smul, coefficient_uniformSharpRemainder, smul_uniformSharp, h,
    ← Finset.smul_sum, smul_sub]

/-- The remainder of the composition expansion is homogeneous in the right symbol. -/
@[simp]
theorem uniformSharpRemainder_smul {a : Symbol n W U m'} {b : Symbol n V W m} (ha : a.IsUniform)
    (hb : b.IsUniform) (c : ℂ) (N : ℕ) :
    a.uniformSharpRemainder (c • b) ha (hb.smul c) N = c • a.uniformSharpRemainder b ha hb N := by
  have h (k : ℕ) : (a.sharpTerm (c • b) k).coefficient = c • (a.sharpTerm b k).coefficient := by
    simpa using coefficient_sharpTerm_eq_sum_right {()} (fun _ ↦ c) (fun _ ↦ b) (by simp) a k
  ext1
  simp only [coefficient_smul, coefficient_uniformSharpRemainder, uniformSharp_smul a hb, h,
    ← Finset.smul_sum, smul_sub]

/-- The remainder of the composition expansion is subtractive in the left symbol. -/
theorem sub_uniformSharpRemainder {a₁ a₂ : Symbol n W U m'} {b : Symbol n V W m}
    (ha₁ : a₁.IsUniform) (ha₂ : a₂.IsUniform) (hb : b.IsUniform) (N : ℕ) :
    (a₁ - a₂).uniformSharpRemainder b (ha₁.sub ha₂) hb N =
      a₁.uniformSharpRemainder b ha₁ hb N - a₂.uniformSharpRemainder b ha₂ hb N := by
  rw [eq_sub_iff_add_eq, ← add_uniformSharpRemainder]
  congr 1
  exact sub_add_cancel a₁ a₂

/-- The remainder of the composition expansion is subtractive in the right symbol. -/
theorem uniformSharpRemainder_sub {a : Symbol n W U m'} {b₁ b₂ : Symbol n V W m}
    (ha : a.IsUniform) (hb₁ : b₁.IsUniform) (hb₂ : b₂.IsUniform) (N : ℕ) :
    a.uniformSharpRemainder (b₁ - b₂) ha (hb₁.sub hb₂) N =
      a.uniformSharpRemainder b₁ ha hb₁ N - a.uniformSharpRemainder b₂ ha hb₂ N := by
  rw [eq_sub_iff_add_eq, ← uniformSharpRemainder_add]
  congr 1
  exact sub_add_cancel b₁ b₂

/-! ### Estimates by finitely many seminorms -/

/-- **Estimates of the remainders of the composition expansion.** For every `N` and words `α`, `β`
there are finite sets `s` and `t` of pairs of words and a constant `C` such that, for all uniform
symbols `a` of order `m'` and `b` of order `m` and all `A` and `B`, if

`‖∂_x^γ ∂_ξ^δ a(x, ξ)‖ ≤ A ⟨ξ⟩ ^ (m' - |δ|)` for `(γ, δ) ∈ s` and
`‖∂_x^γ ∂_ξ^δ b(x, ξ)‖ ≤ B ⟨ξ⟩ ^ (m - |δ|)` for `(γ, δ) ∈ t`, for all `x` and `ξ`,

then the remainder `R_N(a, b) = a # b - ∑_{k < N} sharpTerm a b k` satisfies

`‖∂_x^α ∂_ξ^β R_N(a, b)(x, ξ)‖ ≤ C A B ⟨ξ⟩ ^ (m' + m - N - |β|)` for all `x` and `ξ`.

No support condition is imposed on `a` or `b`. -/
theorem exists_norm_mixedDeriv_uniformSharpRemainder_le (N : ℕ) (α β : List (Fin n)) :
    ∃ (s t : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n W U m') (b : Symbol n V W m) (ha : a.IsUniform) (hb : b.IsUniform)
        (A B : ℝ),
        (∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 a.coefficient x ξ‖ ≤
          A * (1 + ‖ξ‖ ^ 2) ^ ((m' - i.2.length) / 2)) →
        (∀ i ∈ t, ∀ x ξ, ‖mixedDeriv i.1 i.2 b.coefficient x ξ‖ ≤
          B * (1 + ‖ξ‖ ^ 2) ^ ((m - i.2.length) / 2)) →
        ∀ x ξ, ‖mixedDeriv α β (a.uniformSharpRemainder b ha hb N).coefficient x ξ‖ ≤
          C * A * B * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - β.length) / 2) := by
  obtain ⟨s, t, C, hC0, hC⟩ := exists_finset_forall_le_mul_of_forall_seq_isUniform
    (fun (a : Symbol n W U m') (b : Symbol n V W m) ha hb
        (q : CoordinateSpace n × CoordinateSpace n) ↦
      ‖mixedDeriv α β (a.uniformSharpRemainder b ha hb N).coefficient q.1 q.2‖)
    (fun q ↦ (1 + ‖q.2‖ ^ 2) ^ ((m' + m - N - β.length) / 2)) (fun _ ↦ by positivity)
    (fun c d hc hd a b ha hb q ↦ by
      rw [smul_uniformSharpRemainder _ ha, uniformSharpRemainder_smul ha hb, smul_smul,
        coefficient_smul, mixedDeriv_const_smul, norm_smul, ← Complex.ofReal_mul,
        Complex.norm_real, Real.norm_of_nonneg (mul_pos hc hd).le])
    (fun a b ha hb ↦ by
      obtain ⟨C, hC⟩ :=
        ha.exists_norm_mixedDeriv_uniformSharp_sub_sum_sharpTerm_le hb N α β
      exact ⟨C, fun k q ↦ by simpa only [coefficient_uniformSharpRemainder] using hC k q.1 q.2⟩)
  exact ⟨s, t, C, hC0, fun a b ha hb A B hA hB x ξ ↦ hC a b ha hb A B hA hB (x, ξ)⟩

/-- **Estimates of the composition symbol.** For all words `α`, `β` there are finite sets `s` and
`t` of pairs of words and a constant `C` such that, for all uniform symbols `a` of order `m'` and
`b` of order `m` and all `A` and `B`, if `‖∂_x^γ ∂_ξ^δ a(x, ξ)‖ ≤ A ⟨ξ⟩ ^ (m' - |δ|)` for
`(γ, δ) ∈ s` and `‖∂_x^γ ∂_ξ^δ b(x, ξ)‖ ≤ B ⟨ξ⟩ ^ (m - |δ|)` for `(γ, δ) ∈ t`, for all `x` and `ξ`,
then `‖∂_x^α ∂_ξ^β (a # b)(x, ξ)‖ ≤ C A B ⟨ξ⟩ ^ (m' + m - |β|)` for all `x` and `ξ`. -/
theorem exists_norm_mixedDeriv_uniformSharp_le (α β : List (Fin n)) :
    ∃ (s t : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n W U m') (b : Symbol n V W m) (_ : a.IsUniform) (hb : b.IsUniform)
        (A B : ℝ),
        (∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 a.coefficient x ξ‖ ≤
          A * (1 + ‖ξ‖ ^ 2) ^ ((m' - i.2.length) / 2)) →
        (∀ i ∈ t, ∀ x ξ, ‖mixedDeriv i.1 i.2 b.coefficient x ξ‖ ≤
          B * (1 + ‖ξ‖ ^ 2) ^ ((m - i.2.length) / 2)) →
        ∀ x ξ, ‖mixedDeriv α β (a.uniformSharp b hb).coefficient x ξ‖ ≤
          C * A * B * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - β.length) / 2) := by
  simpa using exists_norm_mixedDeriv_uniformSharpRemainder_le (V := V) (W := W) (U := U) (m := m)
    (m' := m') 0 α β

/-! ### Continuity -/

omit [CompleteSpace V] [CompleteSpace W] in
/-- Finitely many of the constants of a uniform symbol have a common bound. -/
private theorem IsUniform.exists_forall_mem_norm_mixedDeriv_le {b : Symbol n V W m}
    (hb : b.IsUniform) (t : Finset (List (Fin n) × List (Fin n))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i ∈ t, ∀ x ξ, ‖mixedDeriv i.1 i.2 b.coefficient x ξ‖ ≤
      B * (1 + ‖ξ‖ ^ 2) ^ ((m - i.2.length) / 2) := by
  choose D hD0 hD using fun i : List (Fin n) × List (Fin n) ↦ isUniform_iff.1 hb i.1 i.2
  refine ⟨∑ i ∈ t, D i, Finset.sum_nonneg fun i _ ↦ hD0 i, fun i hi x ξ ↦ (hD i x ξ).trans ?_⟩
  gcongr
  exact Finset.single_le_sum (fun i _ ↦ hD0 i) hi

/-- The difference of two values of the bilinear remainder `R_N`, expanded about `(a₀, b₀)`. -/
private theorem uniformSharpRemainder_sub_uniformSharpRemainder {a a₀ : Symbol n W U m'}
    {b b₀ : Symbol n V W m} (ha : a.IsUniform) (ha₀ : a₀.IsUniform) (hb : b.IsUniform)
    (hb₀ : b₀.IsUniform) (N : ℕ) :
    a.uniformSharpRemainder b ha hb N - a₀.uniformSharpRemainder b₀ ha₀ hb₀ N =
      (a - a₀).uniformSharpRemainder (b - b₀) (ha.sub ha₀) (hb.sub hb₀) N +
        (a - a₀).uniformSharpRemainder b₀ (ha.sub ha₀) hb₀ N +
          a₀.uniformSharpRemainder (b - b₀) ha₀ (hb.sub hb₀) N := by
  simp only [sub_uniformSharpRemainder ha ha₀, uniformSharpRemainder_sub _ hb hb₀]
  abel

/-- **Continuity of the remainders of the composition expansion.** If the uniform symbols `a t` of
order `m'` and `b t` of order `m` converge to the uniform symbols `a₀` and `b₀` along a filter, in
the sense that every constant of the symbol estimates of `a t - a₀` and of `b t - b₀` tends to `0`,
then for every `N` the remainders `R_N(a t, b t)` converge to `R_N(a₀, b₀)` in the same sense, as
symbols of order `m' + m - N`. -/
theorem eventually_norm_mixedDeriv_uniformSharpRemainder_sub_le {X : Type*} {l : Filter X}
    {a : X → Symbol n W U m'} (ha : ∀ t, (a t).IsUniform) {a₀ : Symbol n W U m'}
    (ha₀ : a₀.IsUniform) {b : X → Symbol n V W m} (hb : ∀ t, (b t).IsUniform)
    {b₀ : Symbol n V W m} (hb₀ : b₀.IsUniform)
    (hA : ∀ (α β : List (Fin n)) (ε : ℝ), 0 < ε → ∀ᶠ t in l, ∀ x ξ,
      ‖mixedDeriv α β (a t - a₀).coefficient x ξ‖ ≤ ε * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2))
    (hB : ∀ (α β : List (Fin n)) (ε : ℝ), 0 < ε → ∀ᶠ t in l, ∀ x ξ,
      ‖mixedDeriv α β (b t - b₀).coefficient x ξ‖ ≤ ε * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2))
    (N : ℕ) (α β : List (Fin n)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in l, ∀ x ξ,
      ‖mixedDeriv α β ((a t).uniformSharpRemainder (b t) (ha t) (hb t) N -
        a₀.uniformSharpRemainder b₀ ha₀ hb₀ N).coefficient x ξ‖ ≤
          ε * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - β.length) / 2) := by
  obtain ⟨s, s', C, hC0, hC⟩ := exists_norm_mixedDeriv_uniformSharpRemainder_le (V := V) (W := W)
    (U := U) (m := m) (m' := m') N α β
  obtain ⟨A, hA0, hA₀⟩ := ha₀.exists_forall_mem_norm_mixedDeriv_le s
  obtain ⟨B, hB0, hB₀⟩ := hb₀.exists_forall_mem_norm_mixedDeriv_le s'
  -- With all constants of the differences at most `δ`, the three terms add up to
  -- `C δ (δ + B + A) ≤ ε`.
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ C * δ * δ + C * δ * B + C * A * δ ≤ ε := by
    have hK : 0 < C * (1 + B + A) + 1 := by positivity
    refine ⟨min 1 (ε / (C * (1 + B + A) + 1)), by positivity, ?_⟩
    set δ := min 1 (ε / (C * (1 + B + A) + 1))
    have hδ0 : 0 ≤ δ := by positivity
    have h₁ : C * δ * δ ≤ C * δ * 1 := by gcongr; exact min_le_left _ _
    have h₂ : δ * (C * (1 + B + A) + 1) ≤ ε := (le_div_iff₀ hK).1 (min_le_right _ _)
    linarith
  filter_upwards [(Filter.eventually_all_finset s).2 fun i _ ↦ hA i.1 i.2 δ hδ0,
    (Filter.eventually_all_finset s').2 fun i _ ↦ hB i.1 i.2 δ hδ0] with t hat hbt x ξ
  have ha' := (ha t).sub ha₀
  have hb' := (hb t).sub hb₀
  rw [uniformSharpRemainder_sub_uniformSharpRemainder, coefficient_add,
    mixedDeriv_add (contDiff_coefficient _) (contDiff_coefficient _),
    coefficient_add, mixedDeriv_add (contDiff_coefficient _) (contDiff_coefficient _)]
  refine (norm_add₃_le.trans (add_le_add_three (hC _ _ ha' hb' δ δ hat hbt x ξ)
    (hC _ _ ha' hb₀ δ B hat hB₀ x ξ) (hC _ _ ha₀ hb' A δ hA₀ hbt x ξ))).trans ?_
  rw [← add_mul, ← add_mul]
  gcongr

/-- **Continuity of the composition symbol.** If the uniform symbols `a t` of order `m'` and `b t`
of order `m` converge to the uniform symbols `a₀` and `b₀` along a filter, in the sense that every
constant of the symbol estimates of `a t - a₀` and of `b t - b₀` tends to `0`, then the composition
symbols `a t # b t` converge to `a₀ # b₀` in the same sense. -/
theorem eventually_norm_mixedDeriv_uniformSharp_sub_le {X : Type*} {l : Filter X}
    {a : X → Symbol n W U m'} (ha : ∀ t, (a t).IsUniform) {a₀ : Symbol n W U m'}
    (ha₀ : a₀.IsUniform) {b : X → Symbol n V W m} (hb : ∀ t, (b t).IsUniform)
    {b₀ : Symbol n V W m} (hb₀ : b₀.IsUniform)
    (hA : ∀ (α β : List (Fin n)) (ε : ℝ), 0 < ε → ∀ᶠ t in l, ∀ x ξ,
      ‖mixedDeriv α β (a t - a₀).coefficient x ξ‖ ≤ ε * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2))
    (hB : ∀ (α β : List (Fin n)) (ε : ℝ), 0 < ε → ∀ᶠ t in l, ∀ x ξ,
      ‖mixedDeriv α β (b t - b₀).coefficient x ξ‖ ≤ ε * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2))
    (α β : List (Fin n)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in l, ∀ x ξ,
      ‖mixedDeriv α β ((a t).uniformSharp (b t) (hb t) -
        a₀.uniformSharp b₀ hb₀).coefficient x ξ‖ ≤
          ε * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - β.length) / 2) := by
  simpa using
    eventually_norm_mixedDeriv_uniformSharpRemainder_sub_le ha ha₀ hb hb₀ hA hB 0 α β hε

end Symbol

end TauCeti
