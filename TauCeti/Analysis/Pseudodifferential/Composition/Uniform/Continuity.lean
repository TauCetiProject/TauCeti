/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Uniform.Basic
public import TauCeti.Analysis.Pseudodifferential.Quantization.Uniform
import TauCeti.Analysis.LocallyConvex.Bilinear
import TauCeti.Analysis.LocallyConvex.Multilinear
import TauCeti.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# The composition of uniform symbols depends continuously on both symbols

Let `a` and `b` be symbols of orders `m'` and `m` on `ℝⁿ` whose estimates hold uniformly in the
position (`TauCeti.Symbol.IsUniform`), and let `a # b = TauCeti.Symbol.uniformSharp a b hb` be the
symbol of `Op(a) ∘ Op(b)`. This file shows that `a # b` and every truncation of its asymptotic
expansion

`a # b = ∑_{k < N} sharpTerm a b k + R_N(a, b)`

are bounded by finitely many constants of the symbol estimates of `a` and of `b`, bilinearly, and
deduces that they are jointly continuous in `(a, b)` for the Fréchet topology of the uniform symbols
(`TauCeti.UniformSymbol`). Each piece is continuous with the order it claims: the term
`sharpTerm a b k` in the uniform symbols of order `m' + m - k`, and the remainder `R_N(a, b)` in
those of order `m' + m - N`. The statement about `R_N` is stronger than what follows from the
continuity of `a # b` and of the terms, which only gives continuity in order `m' + m`.

On operators, the error `Op(a) ∘ Op(b) - ∑_{k < N} Op(sharpTerm a b k)` on Schwartz functions is
the quantization `Op(R_N(a, b))` of the remainder. The resulting estimate of this error from
`H^{s,p}` to `H^{s - (m' + m - N),p}` is in `TauCeti.Analysis.Pseudodifferential.Lp.Composition`.

No support condition is imposed on either symbol. For right factors vanishing outside a fixed
compact set, the corresponding statements with constants over compact sets of positions are in
`TauCeti.Analysis.Pseudodifferential.Composition.Continuity`.

## Main definitions

* `TauCeti.UniformSymbol.sharp`: the map `(a, b) ↦ a # b`, as a continuous bilinear map.
* `TauCeti.UniformSymbol.sharpTerm`, `TauCeti.UniformSymbol.sharpRemainder`: the terms and the
  remainders of the composition expansion, as continuous bilinear maps to the uniform symbols of
  orders `m' + m - k` and `m' + m - N`.

## Main results

* `TauCeti.Symbol.exists_norm_mixedDeriv_uniformSharp_le`,
  `TauCeti.Symbol.exists_norm_mixedDeriv_sharpTerm_le` and
  `TauCeti.Symbol.exists_norm_mixedDeriv_uniformSharpRemainder_le`: every constant of the estimates
  of `a # b`, of the terms and of the remainders is bounded by a multiple of the product of finitely
  many constants of `a` and finitely many constants of `b`.
* `TauCeti.UniformSymbol.continuous_sharp`, `TauCeti.UniformSymbol.continuous_sharpTerm` and
  `TauCeti.UniformSymbol.continuous_sharpRemainder`: joint continuity in the two symbols.
* `TauCeti.UniformSymbol.exists_seminorm_sharp_le`,
  `TauCeti.UniformSymbol.exists_seminorm_sharpTerm_le` and
  `TauCeti.UniformSymbol.exists_seminorm_sharpRemainder_le`: the bilinear seminorm estimates.
* `TauCeti.UniformSymbol.sharp_eq_sum_sharpTerm_add_sharpRemainder`: the expansion of `a # b`.
* `TauCeti.UniformSymbol.quantizeCLM_sharp`: `Op(a # b) = Op(a) ∘ Op(b)`.
* `TauCeti.UniformSymbol.quantizeCLM_comp_sub_sum`:
  `Op(a) ∘ Op(b) - ∑_{k < N} Op(sharpTerm k a b) = Op(R_N(a, b))`.

The symbol estimates hold with common constants for all families of symbols whose estimates have
common constants (`TauCeti.Symbol.IsUniformFamily.uniformSharp`,
`TauCeti.Symbol.IsUniformFamily.sharpTerm` and
`TauCeti.Symbol.IsUniformFamily.uniformSharpRemainder`), and by bilinearity this implies the bounds
by finitely many constants
(`TauCeti.Symbol.exists_finset_forall_le_mul_of_forall_seq_isUniformFamily`). The estimates and the
continuity of `a # b` and of the terms need no completeness of the coefficient spaces.
`TauCeti.UniformSymbol.quantizeCLM_sharp` assumes that `W` and `U` are complete, associativity that
all coefficient spaces are, and the results on `R_N`, whose existence comes from the lattice
decomposition of `b`, that `V`, `W` and `U` are.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1,
  Definition 18.1.1 and Theorem 18.1.8.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (2.5)–(2.7).
-/

public section

noncomputable section

open scoped NNReal SchwartzMap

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

/-! ### The terms of the composition expansion -/

/-- **Estimates of the terms of the composition expansion.** For every `k` and words `α`, `β` there
are finite sets `s` and `t` of pairs of words and a constant `C` such that, for all uniform symbols
`a` of order `m'` and `b` of order `m` and all `A` and `B`, if
`‖∂_x^γ ∂_ξ^δ a(x, ξ)‖ ≤ A ⟨ξ⟩ ^ (m' - |δ|)` for `(γ, δ) ∈ s` and
`‖∂_x^γ ∂_ξ^δ b(x, ξ)‖ ≤ B ⟨ξ⟩ ^ (m - |δ|)` for `(γ, δ) ∈ t`, for all `x` and `ξ`, then
`‖∂_x^α ∂_ξ^β (sharpTerm a b k)(x, ξ)‖ ≤ C A B ⟨ξ⟩ ^ (m' + m - k - |β|)` for all `x` and `ξ`. -/
theorem exists_norm_mixedDeriv_sharpTerm_le (k : ℕ) (α β : List (Fin n)) :
    ∃ (s t : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n W U m') (b : Symbol n V W m) (_ : a.IsUniform) (_ : b.IsUniform)
        (A B : ℝ),
        (∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 a.coefficient x ξ‖ ≤
          A * (1 + ‖ξ‖ ^ 2) ^ ((m' - i.2.length) / 2)) →
        (∀ i ∈ t, ∀ x ξ, ‖mixedDeriv i.1 i.2 b.coefficient x ξ‖ ≤
          B * (1 + ‖ξ‖ ^ 2) ^ ((m - i.2.length) / 2)) →
        ∀ x ξ, ‖mixedDeriv α β (a.sharpTerm b k).coefficient x ξ‖ ≤
          C * A * B * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - k - β.length) / 2) :=
  exists_norm_mixedDeriv_le_of_isUniformFamily (fun a b _ _ ↦ a.sharpTerm b k)
    (fun c d a b _ _ ↦ Symbol.ext <| by simp [smul_smul, mul_comm])
    (fun _ _ ha hb ↦ ha.sharpTerm hb k) α β

/-! ### The remainders of the composition expansion -/

section Remainder

variable [CompleteSpace V] [CompleteSpace W] [CompleteSpace U]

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

end Remainder

end Symbol

/-! ### Continuity in the Fréchet topology -/

namespace UniformSymbol

variable {n : ℕ} {m m' : ℝ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]

/-- A bilinear map on uniform symbols whose values satisfy symbol estimates with constants bounded
by a multiple of the product of finitely many constants of the two factors is jointly continuous. -/
private theorem continuous_uncurry_of_norm_mixedDeriv_le {k : ℝ}
    (F : UniformSymbol n W U m' →ₗ[ℂ] UniformSymbol n V W m →ₗ[ℂ] UniformSymbol n V U k)
    (hF : ∀ α β : List (Fin n), ∃ (s t : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : UniformSymbol n W U m') (b : UniformSymbol n V W m) (A B : ℝ),
        (∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 a.toSymbol.coefficient x ξ‖ ≤
          A * (1 + ‖ξ‖ ^ 2) ^ ((m' - i.2.length) / 2)) →
        (∀ i ∈ t, ∀ x ξ, ‖mixedDeriv i.1 i.2 b.toSymbol.coefficient x ξ‖ ≤
          B * (1 + ‖ξ‖ ^ 2) ^ ((m - i.2.length) / 2)) →
        ∀ x ξ, ‖mixedDeriv α β (F a b).toSymbol.coefficient x ξ‖ ≤
          C * A * B * (1 + ‖ξ‖ ^ 2) ^ ((k - β.length) / 2)) :
    Continuous fun z : UniformSymbol n W U m' × UniformSymbol n V W m ↦ F z.1 z.2 := by
  refine F.continuous_uncurry_of_seminorm_le withSeminorms withSeminorms withSeminorms
    fun ⟨α, β⟩ ↦ ?_
  obtain ⟨s, t, C, hC0, hC⟩ := hF α β
  refine ⟨s, t, C, fun a b ↦ ?_⟩
  rw [seminormFamily_apply]
  exact seminorm_le_bound α β _
    (mul_nonneg (mul_nonneg hC0 (apply_nonneg _ _)) (apply_nonneg _ _))
    (hC a b _ _ (norm_mixedDeriv_le_finset_sup_seminormFamily s a)
      (norm_mixedDeriv_le_finset_sup_seminormFamily t b))

/-! ### The composition symbol -/

section Sharp

variable (n V W U m m') in
/-- The composition `(a, b) ↦ a # b` of uniform symbols, as a bilinear map. -/
private def sharpBilinearMap :
    UniformSymbol n W U m' →ₗ[ℂ] UniformSymbol n V W m →ₗ[ℂ] UniformSymbol n V U (m' + m) :=
  LinearMap.mk₂ ℂ
    (fun a b ↦
      ⟨a.toSymbol.uniformSharp b.toSymbol b.isUniform, a.isUniform.uniformSharp b.isUniform⟩)
    (fun a₁ a₂ b ↦ UniformSymbol.ext (Symbol.add_uniformSharp a₁.toSymbol a₂.toSymbol b.isUniform))
    (fun c a b ↦ UniformSymbol.ext (Symbol.smul_uniformSharp c a.toSymbol b.isUniform))
    (fun a b₁ b₂ ↦ UniformSymbol.ext
      (Symbol.uniformSharp_add a.toSymbol b₁.isUniform b₂.isUniform))
    fun c a b ↦ UniformSymbol.ext (Symbol.uniformSharp_smul a.toSymbol b.isUniform c)

private theorem toSymbol_sharpBilinearMap (a : UniformSymbol n W U m')
    (b : UniformSymbol n V W m) :
    (sharpBilinearMap n m m' V W U a b).toSymbol =
      a.toSymbol.uniformSharp b.toSymbol b.isUniform := (rfl)

private theorem continuous_sharpBilinearMap :
    Continuous fun z : UniformSymbol n W U m' × UniformSymbol n V W m ↦
      sharpBilinearMap n m m' V W U z.1 z.2 :=
  continuous_uncurry_of_norm_mixedDeriv_le _ fun α β ↦
    let ⟨s, t, C, hC0, hC⟩ := Symbol.exists_norm_mixedDeriv_uniformSharp_le
      (V := V) (W := W) (U := U) (m := m) (m' := m') α β
    ⟨s, t, C, hC0, fun a b ↦ by
      simpa only [toSymbol_sharpBilinearMap] using
        hC a.toSymbol b.toSymbol a.isUniform b.isUniform⟩

/-- **The composition of uniform symbols, as a continuous bilinear map.** For uniform symbols `a` of
order `m'` and `b` of order `m`, `sharp a b` is the symbol `a # b` of `Op(a) ∘ Op(b)`, a uniform
symbol of order `m' + m` (`TauCeti.UniformSymbol.quantizeCLM_sharp`). -/
def sharp :
    UniformSymbol n W U m' →L[ℂ] UniformSymbol n V W m →L[ℂ] UniformSymbol n V U (m' + m) :=
  (sharpBilinearMap n m m' V W U).mkContinuousOfUncurry continuous_sharpBilinearMap

@[simp]
theorem toSymbol_sharp (a : UniformSymbol n W U m') (b : UniformSymbol n V W m) :
    (sharp a b).toSymbol = a.toSymbol.uniformSharp b.toSymbol b.isUniform := by
  rw [sharp, LinearMap.mkContinuousOfUncurry_apply, toSymbol_sharpBilinearMap]

/-- **Joint continuity of the composition.** The symbol `a # b` depends continuously on the pair of
uniform symbols `(a, b)`. -/
theorem continuous_sharp :
    Continuous fun z : UniformSymbol n W U m' × UniformSymbol n V W m ↦ sharp z.1 z.2 := by
  simpa only [sharp, LinearMap.mkContinuousOfUncurry_apply] using
    continuous_sharpBilinearMap

/-- **Seminorm estimate of the composition.** Each seminorm of `a # b` is at most a constant times
finitely many seminorms of `a` times finitely many seminorms of `b`. -/
theorem exists_seminorm_sharp_le (α β : List (Fin n)) :
    ∃ (s t : Finset (List (Fin n) × List (Fin n))) (C : ℝ≥0),
      ∀ (a : UniformSymbol n W U m') (b : UniformSymbol n V W m),
        UniformSymbol.seminorm α β (sharp a b) ≤
          C * s.sup (seminormFamily n W U m') a * t.sup (seminormFamily n V W m) b :=
  exists_continuousBilinearMap_seminorm_bound withSeminorms withSeminorms
    (continuous_seminorm α β) continuous_sharp

/-- `Op(a # b) = Op(a) ∘ Op(b)` on Schwartz functions. -/
theorem quantizeCLM_sharp [CompleteSpace W] [CompleteSpace U] (a : UniformSymbol n W U m')
    (b : UniformSymbol n V W m) :
    quantizeCLM n V U (m' + m) (sharp a b) = quantizeCLM n W U m' a ∘L quantizeCLM n V W m b := by
  simpa only [quantizeCLM_apply, toSymbol_sharp] using
    Symbol.quantizeUniformCLM_uniformSharp a.isUniform b.isUniform

/-- Composition of uniform symbols is associative: `(a # b) # c = a # (b # c)`, up to the
identification of the orders `(m'' + m') + m = m'' + (m' + m)`. -/
theorem sharp_assoc {U' : Type*} [NormedAddCommGroup U'] [NormedSpace ℂ U'] [CompleteSpace V]
    [CompleteSpace W] [CompleteSpace U] [CompleteSpace U'] {m'' : ℝ} (a : UniformSymbol n U U' m'')
    (b : UniformSymbol n W U m') (c : UniformSymbol n V W m) :
    sharp (sharp a b) c = inclusion (add_assoc m'' m' m).ge (sharp a (sharp b c)) :=
  UniformSymbol.ext <| by simpa using Symbol.uniformSharp_assoc a.toSymbol b.isUniform c.isUniform

/-- Raising the order of the left factor raises the order of the composition. -/
@[simp]
theorem sharp_inclusion_left {m'' : ℝ} (h : m' ≤ m'') (a : UniformSymbol n W U m')
    (b : UniformSymbol n V W m) :
    sharp (inclusion h a) b = inclusion (by linarith) (sharp a b) :=
  UniformSymbol.ext <| by simpa using Symbol.inclusion_uniformSharp h a.toSymbol b.isUniform

/-- Raising the order of the right factor raises the order of the composition. -/
@[simp]
theorem sharp_inclusion_right {m'' : ℝ} (h : m ≤ m'') (a : UniformSymbol n W U m')
    (b : UniformSymbol n V W m) :
    sharp a (inclusion h b) = inclusion (by linarith) (sharp a b) :=
  UniformSymbol.ext <| by simpa using Symbol.uniformSharp_inclusion h a.toSymbol b.isUniform

/-- **Leibniz rule in the position**: `∂_{xⱼ} (a # b) = ∂_{xⱼ} a # b + a # ∂_{xⱼ} b`. -/
theorem spatialDeriv_sharp (j : Fin n) (a : UniformSymbol n W U m') (b : UniformSymbol n V W m) :
    spatialDeriv j (sharp a b) = sharp (spatialDeriv j a) b + sharp a (spatialDeriv j b) :=
  UniformSymbol.ext <| by simpa using Symbol.spatialDeriv_uniformSharp b.isUniform j

/-- **Leibniz rule in the frequency**: `∂_{ξⱼ} (a # b) = ∂_{ξⱼ} a # b + a # ∂_{ξⱼ} b`. The three
symbols have the same order `m' + m - 1`, written differently. -/
theorem frequencyDeriv_sharp (j : Fin n) (a : UniformSymbol n W U m') (b : UniformSymbol n V W m) :
    frequencyDeriv j (sharp a b) =
      inclusion (by linarith) (sharp (frequencyDeriv j a) b) +
        inclusion (by linarith) (sharp a (frequencyDeriv j b)) :=
  UniformSymbol.ext <| by simpa using Symbol.frequencyDeriv_uniformSharp b.isUniform j

end Sharp

/-! ### The terms of the expansion -/

section SharpTerm

variable (n V W U m m') in
/-- The term `(a, b) ↦ sharpTerm a b k` of the composition expansion, as a bilinear map. -/
private def sharpTermBilinearMap (k : ℕ) :
    UniformSymbol n W U m' →ₗ[ℂ] UniformSymbol n V W m →ₗ[ℂ] UniformSymbol n V U (m' + m - k) :=
  LinearMap.mk₂ ℂ
    (fun a b ↦ ⟨a.toSymbol.sharpTerm b.toSymbol k, a.isUniform.sharpTerm b.isUniform k⟩)
    (fun a₁ a₂ b ↦ UniformSymbol.ext <| Symbol.ext <|
      Symbol.coefficient_sharpTerm_eq_add_left (by simp) b.toSymbol k)
    (fun c a b ↦ UniformSymbol.ext <| Symbol.ext <| by simp)
    (fun a b₁ b₂ ↦ UniformSymbol.ext <| Symbol.ext <|
      Symbol.coefficient_sharpTerm_eq_add_right (by simp) a.toSymbol k)
    fun c a b ↦ UniformSymbol.ext <| Symbol.ext <| by simp

private theorem toSymbol_sharpTermBilinearMap (k : ℕ) (a : UniformSymbol n W U m')
    (b : UniformSymbol n V W m) :
    (sharpTermBilinearMap n m m' V W U k a b).toSymbol =
      a.toSymbol.sharpTerm b.toSymbol k := (rfl)

private theorem continuous_sharpTermBilinearMap (k : ℕ) :
    Continuous fun z : UniformSymbol n W U m' × UniformSymbol n V W m ↦
      sharpTermBilinearMap n m m' V W U k z.1 z.2 :=
  continuous_uncurry_of_norm_mixedDeriv_le _ fun α β ↦
    let ⟨s, t, C, hC0, hC⟩ := Symbol.exists_norm_mixedDeriv_sharpTerm_le
      (V := V) (W := W) (U := U) (m := m) (m' := m') k α β
    ⟨s, t, C, hC0, fun a b ↦ by
      simpa only [toSymbol_sharpTermBilinearMap] using
        hC a.toSymbol b.toSymbol a.isUniform b.isUniform⟩

/-- **The terms of the composition expansion, as continuous bilinear maps.** For uniform symbols `a`
of order `m'` and `b` of order `m`, `sharpTerm k a b` is the term
`((-i)^k / k!) ∑_{|w| = k} ∂_ξ^w a ∘ ∂_x^w b` of the expansion of `a # b`, a uniform symbol of order
`m' + m - k`. -/
def sharpTerm (k : ℕ) :
    UniformSymbol n W U m' →L[ℂ] UniformSymbol n V W m →L[ℂ] UniformSymbol n V U (m' + m - k) :=
  (sharpTermBilinearMap n m m' V W U k).mkContinuousOfUncurry (continuous_sharpTermBilinearMap k)

@[simp]
theorem toSymbol_sharpTerm (k : ℕ) (a : UniformSymbol n W U m') (b : UniformSymbol n V W m) :
    (sharpTerm k a b).toSymbol = a.toSymbol.sharpTerm b.toSymbol k := by
  rw [sharpTerm, LinearMap.mkContinuousOfUncurry_apply, toSymbol_sharpTermBilinearMap]

/-- **Joint continuity of the terms of the composition expansion.** The term `sharpTerm k a b`, as a
uniform symbol of order `m' + m - k`, depends continuously on `(a, b)`. -/
theorem continuous_sharpTerm (k : ℕ) :
    Continuous fun z : UniformSymbol n W U m' × UniformSymbol n V W m ↦ sharpTerm k z.1 z.2 := by
  simpa only [sharpTerm, LinearMap.mkContinuousOfUncurry_apply] using
    continuous_sharpTermBilinearMap k

/-- **Seminorm estimate of the terms of the composition expansion.** Each seminorm of
`sharpTerm k a b`, as a uniform symbol of order `m' + m - k`, is at most a constant times finitely
many seminorms of `a` times finitely many seminorms of `b`. -/
theorem exists_seminorm_sharpTerm_le (k : ℕ) (α β : List (Fin n)) :
    ∃ (s t : Finset (List (Fin n) × List (Fin n))) (C : ℝ≥0),
      ∀ (a : UniformSymbol n W U m') (b : UniformSymbol n V W m),
        UniformSymbol.seminorm α β (sharpTerm k a b) ≤
          C * s.sup (seminormFamily n W U m') a * t.sup (seminormFamily n V W m) b :=
  exists_continuousBilinearMap_seminorm_bound withSeminorms withSeminorms
    (continuous_seminorm α β) (continuous_sharpTerm k)

/-- Raising the order of the left factor raises the order of the terms. -/
@[simp]
theorem sharpTerm_inclusion_left {m'' : ℝ} (h : m' ≤ m'') (k : ℕ) (a : UniformSymbol n W U m')
    (b : UniformSymbol n V W m) :
    sharpTerm k (inclusion h a) b = inclusion (by linarith) (sharpTerm k a b) :=
  UniformSymbol.ext <| Symbol.ext <| by
    simpa using Symbol.coefficient_sharpTerm_congr (Symbol.coefficient_inclusion h a.toSymbol) rfl k

/-- Raising the order of the right factor raises the order of the terms. -/
@[simp]
theorem sharpTerm_inclusion_right {m'' : ℝ} (h : m ≤ m'') (k : ℕ) (a : UniformSymbol n W U m')
    (b : UniformSymbol n V W m) :
    sharpTerm k a (inclusion h b) = inclusion (by linarith) (sharpTerm k a b) :=
  UniformSymbol.ext <| Symbol.ext <| by
    simpa using Symbol.coefficient_sharpTerm_congr rfl (Symbol.coefficient_inclusion h b.toSymbol) k

/-- **Leibniz rule for the terms in the position**:
`∂_{xⱼ} (sharpTerm k a b) = sharpTerm k (∂_{xⱼ} a) b + sharpTerm k a (∂_{xⱼ} b)`. -/
theorem spatialDeriv_sharpTerm (j : Fin n) (k : ℕ) (a : UniformSymbol n W U m')
    (b : UniformSymbol n V W m) :
    spatialDeriv j (sharpTerm k a b) =
      sharpTerm k (spatialDeriv j a) b + sharpTerm k a (spatialDeriv j b) :=
  UniformSymbol.ext <| by simpa using Symbol.spatialDeriv_sharpTerm j a.toSymbol b.toSymbol k

/-- **Leibniz rule for the terms in the frequency**:
`∂_{ξⱼ} (sharpTerm k a b) = sharpTerm k (∂_{ξⱼ} a) b + sharpTerm k a (∂_{ξⱼ} b)`. The three symbols
have the same order `m' + m - k - 1`, written differently. -/
theorem frequencyDeriv_sharpTerm (j : Fin n) (k : ℕ) (a : UniformSymbol n W U m')
    (b : UniformSymbol n V W m) :
    frequencyDeriv j (sharpTerm k a b) =
      inclusion (by linarith) (sharpTerm k (frequencyDeriv j a) b) +
        inclusion (by linarith) (sharpTerm k a (frequencyDeriv j b)) :=
  UniformSymbol.ext <| Symbol.ext <| funext fun p ↦ by
    simpa using Symbol.coefficient_frequencyDeriv_sharpTerm j a.toSymbol b.toSymbol k p

end SharpTerm

/-! ### The remainders of the expansion -/

section SharpRemainder

variable [CompleteSpace V] [CompleteSpace W] [CompleteSpace U]

variable (n V W U m m') in
/-- The remainder `(a, b) ↦ R_N(a, b)` of the composition expansion, as a bilinear map. -/
private def sharpRemainderBilinearMap (N : ℕ) :
    UniformSymbol n W U m' →ₗ[ℂ] UniformSymbol n V W m →ₗ[ℂ] UniformSymbol n V U (m' + m - N) :=
  LinearMap.mk₂ ℂ
    (fun a b ↦ ⟨a.toSymbol.uniformSharpRemainder b.toSymbol a.isUniform b.isUniform N,
      Symbol.isUniform_uniformSharpRemainder _ _ N⟩)
    (fun a₁ a₂ b ↦ UniformSymbol.ext
      (Symbol.add_uniformSharpRemainder a₁.isUniform a₂.isUniform b.isUniform N))
    (fun c a b ↦ UniformSymbol.ext
      (Symbol.smul_uniformSharpRemainder c a.isUniform b.isUniform N))
    (fun a b₁ b₂ ↦ UniformSymbol.ext
      (Symbol.uniformSharpRemainder_add a.isUniform b₁.isUniform b₂.isUniform N))
    fun c a b ↦ UniformSymbol.ext
      (Symbol.uniformSharpRemainder_smul a.isUniform b.isUniform c N)

private theorem toSymbol_sharpRemainderBilinearMap (N : ℕ) (a : UniformSymbol n W U m')
    (b : UniformSymbol n V W m) :
    (sharpRemainderBilinearMap n m m' V W U N a b).toSymbol =
      a.toSymbol.uniformSharpRemainder b.toSymbol a.isUniform b.isUniform N := (rfl)

private theorem continuous_sharpRemainderBilinearMap (N : ℕ) :
    Continuous fun z : UniformSymbol n W U m' × UniformSymbol n V W m ↦
      sharpRemainderBilinearMap n m m' V W U N z.1 z.2 :=
  continuous_uncurry_of_norm_mixedDeriv_le _ fun α β ↦
    let ⟨s, t, C, hC0, hC⟩ := Symbol.exists_norm_mixedDeriv_uniformSharpRemainder_le
      (V := V) (W := W) (U := U) (m := m) (m' := m') N α β
    ⟨s, t, C, hC0, fun a b ↦ by
      simpa only [toSymbol_sharpRemainderBilinearMap] using
        hC a.toSymbol b.toSymbol a.isUniform b.isUniform⟩

/-- **The remainders of the composition expansion, as continuous bilinear maps.** For uniform
symbols `a` of order `m'` and `b` of order `m`, `sharpRemainder N a b` is the remainder
`R_N(a, b) = a # b - ∑_{k < N} sharpTerm k a b`, a uniform symbol of order `m' + m - N`. -/
def sharpRemainder (N : ℕ) :
    UniformSymbol n W U m' →L[ℂ] UniformSymbol n V W m →L[ℂ] UniformSymbol n V U (m' + m - N) :=
  (sharpRemainderBilinearMap n m m' V W U N).mkContinuousOfUncurry
    (continuous_sharpRemainderBilinearMap N)

@[simp]
theorem toSymbol_sharpRemainder (N : ℕ) (a : UniformSymbol n W U m') (b : UniformSymbol n V W m) :
    (sharpRemainder N a b).toSymbol =
      a.toSymbol.uniformSharpRemainder b.toSymbol a.isUniform b.isUniform N := by
  rw [sharpRemainder, LinearMap.mkContinuousOfUncurry_apply, toSymbol_sharpRemainderBilinearMap]

/-- **Joint continuity of the remainders of the composition expansion.** The remainder `R_N(a, b)`,
as a uniform symbol of order `m' + m - N`, depends continuously on `(a, b)`. -/
theorem continuous_sharpRemainder (N : ℕ) :
    Continuous fun z : UniformSymbol n W U m' × UniformSymbol n V W m ↦
      sharpRemainder N z.1 z.2 := by
  simpa only [sharpRemainder, LinearMap.mkContinuousOfUncurry_apply] using
    continuous_sharpRemainderBilinearMap N

/-- **Seminorm estimate of the remainders of the composition expansion.** Each seminorm of
`R_N(a, b)`, as a uniform symbol of order `m' + m - N`, is at most a constant times finitely many
seminorms of `a` times finitely many seminorms of `b`. -/
theorem exists_seminorm_sharpRemainder_le (N : ℕ) (α β : List (Fin n)) :
    ∃ (s t : Finset (List (Fin n) × List (Fin n))) (C : ℝ≥0),
      ∀ (a : UniformSymbol n W U m') (b : UniformSymbol n V W m),
        UniformSymbol.seminorm α β (sharpRemainder N a b) ≤
          C * s.sup (seminormFamily n W U m') a * t.sup (seminormFamily n V W m) b :=
  exists_continuousBilinearMap_seminorm_bound withSeminorms withSeminorms
    (continuous_seminorm α β) (continuous_sharpRemainder N)

/-- Raising the order of the left factor raises the order of the remainders. -/
@[simp]
theorem sharpRemainder_inclusion_left {m'' : ℝ} (h : m' ≤ m'') (N : ℕ) (a : UniformSymbol n W U m')
    (b : UniformSymbol n V W m) :
    sharpRemainder N (inclusion h a) b = inclusion (by linarith) (sharpRemainder N a b) :=
  UniformSymbol.ext <| by
    simpa using Symbol.inclusion_uniformSharpRemainder h a.isUniform b.isUniform N

/-- Raising the order of the right factor raises the order of the remainders. -/
@[simp]
theorem sharpRemainder_inclusion_right {m'' : ℝ} (h : m ≤ m'') (N : ℕ) (a : UniformSymbol n W U m')
    (b : UniformSymbol n V W m) :
    sharpRemainder N a (inclusion h b) = inclusion (by linarith) (sharpRemainder N a b) :=
  UniformSymbol.ext <| by
    simpa using Symbol.uniformSharpRemainder_inclusion h a.isUniform b.isUniform N

/-- **Leibniz rule for the remainders in the position**:
`∂_{xⱼ} R_N(a, b) = R_N(∂_{xⱼ} a, b) + R_N(a, ∂_{xⱼ} b)`. -/
theorem spatialDeriv_sharpRemainder (j : Fin n) (N : ℕ) (a : UniformSymbol n W U m')
    (b : UniformSymbol n V W m) :
    spatialDeriv j (sharpRemainder N a b) =
      sharpRemainder N (spatialDeriv j a) b + sharpRemainder N a (spatialDeriv j b) :=
  UniformSymbol.ext <| by
    simpa using Symbol.spatialDeriv_uniformSharpRemainder a.isUniform b.isUniform N j

/-- **Leibniz rule for the remainders in the frequency**:
`∂_{ξⱼ} R_N(a, b) = R_N(∂_{ξⱼ} a, b) + R_N(a, ∂_{ξⱼ} b)`. The three symbols have the same order
`m' + m - N - 1`, written differently. -/
theorem frequencyDeriv_sharpRemainder (j : Fin n) (N : ℕ) (a : UniformSymbol n W U m')
    (b : UniformSymbol n V W m) :
    frequencyDeriv j (sharpRemainder N a b) =
      inclusion (by linarith) (sharpRemainder N (frequencyDeriv j a) b) +
        inclusion (by linarith) (sharpRemainder N a (frequencyDeriv j b)) :=
  UniformSymbol.ext <| Symbol.ext <| by
    simpa only [toSymbol_frequencyDeriv, toSymbol_sharpRemainder, toSymbol_add, toSymbol_inclusion,
      Symbol.coefficient_add, Symbol.coefficient_inclusion] using
      Symbol.coefficient_frequencyDeriv_uniformSharpRemainder a.isUniform b.isUniform N j

/-- Passing from the remainder after `k` terms to the one after `k + 1` terms splits off the term
of index `k`: `R_k(a, b) = sharpTerm k a b + R_{k + 1}(a, b)`. -/
theorem sharpRemainder_eq_sharpTerm_add (k : ℕ) (a : UniformSymbol n W U m')
    (b : UniformSymbol n V W m) :
    sharpRemainder k a b = sharpTerm k a b +
      inclusion (by push_cast; linarith) (sharpRemainder (k + 1) a b) :=
  UniformSymbol.ext <| Symbol.ext <| by simp [Finset.sum_range_succ, sub_add_eq_sub_sub]

/-- **The expansion of the composition with remainder.** For every `N` and uniform symbols `a` of
order `m'` and `b` of order `m`, `a # b = ∑_{k < N} sharpTerm k a b + R_N(a, b)`, where
`sharpTerm k a b` has order `m' + m - k` and `R_N(a, b) = sharpRemainder N a b` has order
`m' + m - N`. -/
theorem sharp_eq_sum_sharpTerm_add_sharpRemainder (N : ℕ) (a : UniformSymbol n W U m')
    (b : UniformSymbol n V W m) :
    sharp a b = ∑ k ∈ Finset.range N, inclusion (sub_le_self _ (Nat.cast_nonneg k))
      (sharpTerm k a b) + inclusion (sub_le_self _ (Nat.cast_nonneg N)) (sharpRemainder N a b) :=
  UniformSymbol.ext <| by
    simpa using Symbol.uniformSharp_eq_sum_sharpTerm_add_uniformSharpRemainder
      a.isUniform b.isUniform N

/-- **The error of the truncated composition expansion on operators.** On Schwartz functions,
`Op(a) ∘ Op(b) - ∑_{k < N} Op(sharpTerm k a b)` is the quantization `Op(R_N(a, b))` of the
remainder. -/
theorem quantizeCLM_comp_sub_sum (N : ℕ) (a : UniformSymbol n W U m') (b : UniformSymbol n V W m) :
    quantizeCLM n W U m' a ∘L quantizeCLM n V W m b -
        ∑ k ∈ Finset.range N, quantizeCLM n V U (m' + m - k) (sharpTerm k a b) =
      quantizeCLM n V U (m' + m - N) (sharpRemainder N a b) := by
  rw [← quantizeCLM_sharp, sharp_eq_sum_sharpTerm_add_sharpRemainder N a b, map_add, map_sum]
  simp only [quantizeCLM_inclusion, add_sub_cancel_left]

end SharpRemainder

end UniformSymbol

end TauCeti
