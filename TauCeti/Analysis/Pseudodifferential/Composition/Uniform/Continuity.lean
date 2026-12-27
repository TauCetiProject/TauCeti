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
* `TauCeti.Symbol.exists_norm_mixedDeriv_uniformSharp_le`: every constant of the estimates of order
  `m' + m` of `a # b` is bounded by a multiple of the product of finitely many constants of `a` and
  finitely many constants of `b`.
* `TauCeti.Symbol.exists_norm_mixedDeriv_uniformSharpRemainder_le`: the same for the estimates of
  order `m' + m - N` of `R_N(a, b)`.
* `TauCeti.Symbol.eventually_norm_mixedDeriv_uniformSharp_sub_le` and
  `TauCeti.Symbol.eventually_norm_mixedDeriv_uniformSharpRemainder_sub_le`: if `a t → a₀` and
  `b t → b₀` in all these constants, then `a t # b t → a₀ # b₀` and `R_N(a t, b t) → R_N(a₀, b₀)`.

The estimates hold with common constants for all families of symbols whose estimates have common
constants (`TauCeti.Symbol.IsUniformFamily.uniformSharp` and
`TauCeti.Symbol.IsUniformFamily.uniformSharpRemainder`), and since `a # b` and `R_N` are bilinear
this implies the bounds by finitely many constants
(`TauCeti.Symbol.exists_finset_forall_le_mul_of_forall_seq_isUniformFamily`). Continuity follows by
writing `F(a, b) - F(a₀, b₀) = F(a - a₀, b - b₀) + F(a - a₀, b₀) + F(a₀, b - b₀)` for `F = #` and
`F = R_N`. The results on `a # b` need no completeness of the coefficient spaces; those on `R_N`,
whose existence comes from the lattice decomposition of `b`, assume it.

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

/-! ### Bilinear operations on uniform symbols -/

/-- **Bounds by finitely many constants for bilinear operations.** If `F` is positively homogeneous
in each of the uniform symbols `a` and `b`, and its estimates of order `k` hold with common
constants on all uniform families, then every constant of the estimates of `F a b` is bounded by a
multiple of the product of finitely many constants of `a` and finitely many constants of `b`. -/
private theorem exists_norm_mixedDeriv_le_of_isUniformFamily {k : ℝ}
    (F : ∀ (a : Symbol n W U m') (b : Symbol n V W m), a.IsUniform → b.IsUniform → Symbol n V U k)
    (hsmul : ∀ (c d : ℂ) a b (ha : a.IsUniform) (hb : b.IsUniform),
      F (c • a) (d • b) (ha.smul c) (hb.smul d) = (c * d) • F a b ha hb)
    (hfam : ∀ (a : ℕ → Symbol n W U m') (b : ℕ → Symbol n V W m) (ha : IsUniformFamily a)
      (hb : IsUniformFamily b),
        IsUniformFamily fun i ↦ F (a i) (b i) (ha.isUniform i) (hb.isUniform i))
    (α β : List (Fin n)) :
    ∃ (s t : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n W U m') (b : Symbol n V W m) (ha : a.IsUniform) (hb : b.IsUniform)
        (A B : ℝ),
        (∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 a.coefficient x ξ‖ ≤
          A * (1 + ‖ξ‖ ^ 2) ^ ((m' - i.2.length) / 2)) →
        (∀ i ∈ t, ∀ x ξ, ‖mixedDeriv i.1 i.2 b.coefficient x ξ‖ ≤
          B * (1 + ‖ξ‖ ^ 2) ^ ((m - i.2.length) / 2)) →
        ∀ x ξ, ‖mixedDeriv α β (F a b ha hb).coefficient x ξ‖ ≤
          C * A * B * (1 + ‖ξ‖ ^ 2) ^ ((k - β.length) / 2) := by
  obtain ⟨s, t, C, hC0, hC⟩ := exists_finset_forall_le_mul_of_forall_seq_isUniformFamily
    (fun (a : Symbol n W U m') (b : Symbol n V W m) ha hb
        (q : CoordinateSpace n × CoordinateSpace n) ↦
      ‖mixedDeriv α β (F a b ha hb).coefficient q.1 q.2‖)
    (fun q ↦ (1 + ‖q.2‖ ^ 2) ^ ((k - β.length) / 2)) (fun _ ↦ by positivity)
    (fun c d hc hd a b ha hb q ↦ by
      rw [hsmul, coefficient_smul, mixedDeriv_const_smul, norm_smul, ← Complex.ofReal_mul,
        Complex.norm_real, Real.norm_of_nonneg (mul_pos hc hd).le])
    (fun a b ha hb ↦ by
      obtain ⟨C, hC⟩ := isUniformFamily_iff.1 (hfam a b ha hb) α β
      exact ⟨C, fun i q ↦ hC i q.1 q.2⟩)
  exact ⟨s, t, C, hC0, fun a b ha hb A B hA hB x ξ ↦ hC a b ha hb A B hA hB (x, ξ)⟩

/-- **Continuity of bilinear operations.** If `F` is bounded by finitely many constants of `a` and
of `b`, and `F a b - F a₀ b₀ = F (a - a₀) (b - b₀) + F (a - a₀) b₀ + F a₀ (b - b₀)`, then `F a b`
converges to `F a₀ b₀` in every constant of the symbol estimates when `a` and `b` do. -/
private theorem eventually_norm_mixedDeriv_sub_le_of_bilinear {k : ℝ}
    (F : ∀ (a : Symbol n W U m') (b : Symbol n V W m), a.IsUniform → b.IsUniform → Symbol n V U k)
    (hsub : ∀ a a₀ b b₀ (ha : a.IsUniform) (ha₀ : a₀.IsUniform) (hb : b.IsUniform)
      (hb₀ : b₀.IsUniform), F a b ha hb - F a₀ b₀ ha₀ hb₀ =
        F (a - a₀) (b - b₀) (ha.sub ha₀) (hb.sub hb₀) + F (a - a₀) b₀ (ha.sub ha₀) hb₀ +
          F a₀ (b - b₀) ha₀ (hb.sub hb₀))
    (hbound : ∀ α β : List (Fin n), ∃ (s t : Finset (List (Fin n) × List (Fin n))) (C : ℝ),
      0 ≤ C ∧ ∀ (a : Symbol n W U m') (b : Symbol n V W m) (ha : a.IsUniform) (hb : b.IsUniform)
        (A B : ℝ),
        (∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 a.coefficient x ξ‖ ≤
          A * (1 + ‖ξ‖ ^ 2) ^ ((m' - i.2.length) / 2)) →
        (∀ i ∈ t, ∀ x ξ, ‖mixedDeriv i.1 i.2 b.coefficient x ξ‖ ≤
          B * (1 + ‖ξ‖ ^ 2) ^ ((m - i.2.length) / 2)) →
        ∀ x ξ, ‖mixedDeriv α β (F a b ha hb).coefficient x ξ‖ ≤
          C * A * B * (1 + ‖ξ‖ ^ 2) ^ ((k - β.length) / 2))
    {X : Type*} {l : Filter X}
    {a : X → Symbol n W U m'} (ha : ∀ t, (a t).IsUniform) {a₀ : Symbol n W U m'}
    (ha₀ : a₀.IsUniform) {b : X → Symbol n V W m} (hb : ∀ t, (b t).IsUniform)
    {b₀ : Symbol n V W m} (hb₀ : b₀.IsUniform)
    (hA : ∀ (α β : List (Fin n)) (ε : ℝ), 0 < ε → ∀ᶠ t in l, ∀ x ξ,
      ‖mixedDeriv α β (a t - a₀).coefficient x ξ‖ ≤ ε * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2))
    (hB : ∀ (α β : List (Fin n)) (ε : ℝ), 0 < ε → ∀ᶠ t in l, ∀ x ξ,
      ‖mixedDeriv α β (b t - b₀).coefficient x ξ‖ ≤ ε * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2))
    (α β : List (Fin n)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in l, ∀ x ξ,
      ‖mixedDeriv α β (F (a t) (b t) (ha t) (hb t) - F a₀ b₀ ha₀ hb₀).coefficient x ξ‖ ≤
        ε * (1 + ‖ξ‖ ^ 2) ^ ((k - β.length) / 2) := by
  obtain ⟨s, s', C, hC0, hC⟩ := hbound α β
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
  rw [hsub, coefficient_add, mixedDeriv_add (contDiff_coefficient _) (contDiff_coefficient _),
    coefficient_add, mixedDeriv_add (contDiff_coefficient _) (contDiff_coefficient _)]
  refine (norm_add₃_le.trans (add_le_add_three (hC _ _ ha' hb' δ δ hat hbt x ξ)
    (hC _ _ ha' hb₀ δ B hat hB₀ x ξ) (hC _ _ ha₀ hb' A δ hA₀ hbt x ξ))).trans ?_
  rw [← add_mul, ← add_mul]
  gcongr

/-! ### The composition symbol -/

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
          C * A * B * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - β.length) / 2) :=
  exists_norm_mixedDeriv_le_of_isUniformFamily (fun a b _ hb ↦ a.uniformSharp b hb)
    (fun c d a _ _ hb ↦ by rw [smul_uniformSharp, uniformSharp_smul, smul_smul])
    (fun _ _ ha hb ↦ ha.uniformSharp hb) α β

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
          ε * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - β.length) / 2) :=
  eventually_norm_mixedDeriv_sub_le_of_bilinear (fun a b _ hb ↦ a.uniformSharp b hb)
    (fun a a₀ b b₀ _ _ hb hb₀ ↦ by
      simp only [sub_uniformSharp, uniformSharp_sub _ hb hb₀]
      abel)
    exists_norm_mixedDeriv_uniformSharp_le ha ha₀ hb hb₀ hA hB α β hε

/-! ### The remainders of the composition expansion -/

section Remainder

variable [CompleteSpace V] [CompleteSpace W] [CompleteSpace U]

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
  ext1
  simp only [coefficient_smul, coefficient_uniformSharpRemainder, smul_uniformSharp,
    coefficient_smul_sharpTerm, ← Finset.smul_sum, smul_sub]

/-- The remainder of the composition expansion is homogeneous in the right symbol. -/
@[simp]
theorem uniformSharpRemainder_smul {a : Symbol n W U m'} {b : Symbol n V W m} (ha : a.IsUniform)
    (hb : b.IsUniform) (c : ℂ) (N : ℕ) :
    a.uniformSharpRemainder (c • b) ha (hb.smul c) N = c • a.uniformSharpRemainder b ha hb N := by
  ext1
  simp only [coefficient_smul, coefficient_uniformSharpRemainder, uniformSharp_smul a hb,
    coefficient_sharpTerm_smul, ← Finset.smul_sum, smul_sub]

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

/-- The remainder of the expansion of the composition of uniform symbols vanishes when the left
symbol is `0`. -/
@[simp]
theorem zero_uniformSharpRemainder {b : Symbol n V W m} (hb : b.IsUniform) (N : ℕ) :
    (0 : Symbol n W U m').uniformSharpRemainder b isUniform_zero hb N = 0 := by
  simpa using smul_uniformSharpRemainder (0 : ℂ) (isUniform_zero (m := m') (V := W) (W := U)) hb N

/-- The remainder of the expansion of the composition of uniform symbols vanishes when the right
symbol is `0`. -/
@[simp]
theorem uniformSharpRemainder_zero {a : Symbol n W U m'} (ha : a.IsUniform) (N : ℕ) :
    a.uniformSharpRemainder (0 : Symbol n V W m) ha isUniform_zero N = 0 := by
  simpa using uniformSharpRemainder_smul ha (isUniform_zero (m := m) (V := V) (W := W)) 0 N

/-- The remainder of the composition expansion commutes with negation of the left symbol. -/
@[simp]
theorem neg_uniformSharpRemainder {a : Symbol n W U m'} {b : Symbol n V W m} (ha : a.IsUniform)
    (hb : b.IsUniform) (N : ℕ) :
    (-a).uniformSharpRemainder b ha.neg hb N = -a.uniformSharpRemainder b ha hb N := by
  simpa using smul_uniformSharpRemainder (-1 : ℂ) ha hb N

/-- The remainder of the composition expansion commutes with negation of the right symbol. -/
@[simp]
theorem uniformSharpRemainder_neg {a : Symbol n W U m'} {b : Symbol n V W m} (ha : a.IsUniform)
    (hb : b.IsUniform) (N : ℕ) :
    a.uniformSharpRemainder (-b) ha hb.neg N = -a.uniformSharpRemainder b ha hb N := by
  simpa using uniformSharpRemainder_smul ha hb (-1) N

/-- Symbols with the same coefficient functions give remainders with the same coefficient
functions, even when the symbols are assigned different orders. -/
theorem coefficient_uniformSharpRemainder_congr {μ μ' : ℝ} {a : Symbol n W U m'}
    {b : Symbol n V W m} {a' : Symbol n W U μ'} {b' : Symbol n V W μ} (ha : a.IsUniform)
    (hb : b.IsUniform) (ha' : a'.IsUniform) (hb' : b'.IsUniform)
    (haa' : a.coefficient = a'.coefficient) (hbb' : b.coefficient = b'.coefficient) (N : ℕ) :
    (a.uniformSharpRemainder b ha hb N).coefficient =
      (a'.uniformSharpRemainder b' ha' hb' N).coefficient := by
  simp only [coefficient_uniformSharpRemainder, coefficient_uniformSharp_congr hb hb' haa' hbb',
    coefficient_sharpTerm_congr haa' hbb']

/-- The remainder `R_N(a, b)`, as a symbol of order `m' + m`, is
`a # b - ∑_{k < N} sharpTerm a b k`. -/
private theorem inclusion_uniformSharpRemainder {a : Symbol n W U m'} {b : Symbol n V W m}
    (ha : a.IsUniform) (hb : b.IsUniform) (N : ℕ) :
    inclusion (sub_le_self _ (Nat.cast_nonneg N)) (a.uniformSharpRemainder b ha hb N) =
      a.uniformSharp b hb -
        ∑ k ∈ Finset.range N, inclusion (sub_le_self _ (Nat.cast_nonneg k)) (a.sharpTerm b k) :=
  eq_sub_of_add_eq' (uniformSharp_eq_sum_sharpTerm_add_uniformSharpRemainder ha hb N).symm

/-- **The Leibniz rule for the remainder in the position.**
`∂_{xⱼ} R_N(a, b) = R_N(∂_{xⱼ} a, b) + R_N(a, ∂_{xⱼ} b)`. -/
theorem spatialDeriv_uniformSharpRemainder {a : Symbol n W U m'} {b : Symbol n V W m}
    (ha : a.IsUniform) (hb : b.IsUniform) (N : ℕ) (j : Fin n) :
    spatialDeriv j (a.uniformSharpRemainder b ha hb N) =
      (spatialDeriv j a).uniformSharpRemainder b (ha.spatialDeriv j) hb N +
        a.uniformSharpRemainder (spatialDeriv j b) ha (hb.spatialDeriv j) N := by
  apply inclusion_injective (sub_le_self (m' + m) (Nat.cast_nonneg N))
  rw [map_add, ← spatialDeriv_inclusion, inclusion_uniformSharpRemainder,
    inclusion_uniformSharpRemainder, inclusion_uniformSharpRemainder, map_sub, map_sum,
    spatialDeriv_uniformSharp]
  simp only [spatialDeriv_inclusion, spatialDeriv_sharpTerm, map_add, Finset.sum_add_distrib]
  abel

/-- **The Leibniz rule for the remainder in the frequency.**
`∂_{ξⱼ} R_N(a, b) = R_N(∂_{ξⱼ} a, b) + R_N(a, ∂_{ξⱼ} b)` on coefficients; the three symbols have
the same order `m' + m - N - 1`, written differently. -/
theorem coefficient_frequencyDeriv_uniformSharpRemainder {a : Symbol n W U m'}
    {b : Symbol n V W m} (ha : a.IsUniform) (hb : b.IsUniform) (N : ℕ) (j : Fin n) :
    (frequencyDeriv j (a.uniformSharpRemainder b ha hb N)).coefficient =
      ((frequencyDeriv j a).uniformSharpRemainder b (ha.frequencyDeriv j) hb N).coefficient +
        (a.uniformSharpRemainder (frequencyDeriv j b) ha (hb.frequencyDeriv j) N).coefficient := by
  have h {μ μ' : ℝ} (a : Symbol n W U μ') (b : Symbol n V W μ) (ha : a.IsUniform)
      (hb : b.IsUniform) : (a.uniformSharpRemainder b ha hb N).coefficient =
        (a.uniformSharp b hb).coefficient -
          ∑ k ∈ Finset.range N, (inclusion (sub_le_self _ (Nat.cast_nonneg k))
            (a.sharpTerm b k)).coefficient := by
    rw [← coefficient_sum, ← coefficient_sub, ← inclusion_uniformSharpRemainder ha hb N,
      coefficient_inclusion]
  have hd : (frequencyDeriv j (a.uniformSharpRemainder b ha hb N)).coefficient =
      (frequencyDeriv j (inclusion (sub_le_self _ (Nat.cast_nonneg N))
        (a.uniformSharpRemainder b ha hb N))).coefficient := by
    rw [frequencyDeriv_inclusion, coefficient_inclusion]
  rw [hd, inclusion_uniformSharpRemainder, h, h]
  funext ⟨x, ξ⟩
  simp only [map_sub, map_sum, coefficient_sub, coefficient_sum, frequencyDeriv_inclusion,
    coefficient_inclusion, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
    coefficient_frequencyDeriv_uniformSharp, coefficient_frequencyDeriv_sharpTerm,
    Finset.sum_add_distrib]
  abel

/-- **Composition remainders preserve common constants.** If the symbol estimates of the families
`aᵢ` and `bᵢ` hold with constants independent of the position and of `i`, so do those of order
`m' + m - N` of the remainders `R_N(aᵢ, bᵢ)`. -/
theorem IsUniformFamily.uniformSharpRemainder {ι : Type*} {a : ι → Symbol n W U m'}
    {b : ι → Symbol n V W m} (ha : IsUniformFamily a) (hb : IsUniformFamily b) (N : ℕ) :
    IsUniformFamily fun i ↦
      (a i).uniformSharpRemainder (b i) (ha.isUniform i) (hb.isUniform i) N :=
  isUniformFamily_iff.2 fun α β ↦ by
    obtain ⟨C, hC⟩ := ha.exists_norm_mixedDeriv_uniformSharp_sub_sum_sharpTerm_le hb N α β
    exact ⟨C, fun i x ξ ↦ by simpa only [coefficient_uniformSharpRemainder] using hC i x ξ⟩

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
          C * A * B * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - β.length) / 2) :=
  exists_norm_mixedDeriv_le_of_isUniformFamily (fun a b ha hb ↦ a.uniformSharpRemainder b ha hb N)
    (fun c d a b ha hb ↦ by
      rw [smul_uniformSharpRemainder _ ha, uniformSharpRemainder_smul ha hb, smul_smul])
    (fun _ _ ha hb ↦ ha.uniformSharpRemainder hb N) α β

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
          ε * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - β.length) / 2) :=
  eventually_norm_mixedDeriv_sub_le_of_bilinear
    (fun a b ha hb ↦ a.uniformSharpRemainder b ha hb N)
    (fun a a₀ b b₀ ha ha₀ hb hb₀ ↦ by
      simp only [sub_uniformSharpRemainder ha ha₀, uniformSharpRemainder_sub _ hb hb₀]
      abel)
    (exists_norm_mixedDeriv_uniformSharpRemainder_le N) ha ha₀ hb hb₀ hA hB α β hε

end Remainder

end Symbol

end TauCeti
