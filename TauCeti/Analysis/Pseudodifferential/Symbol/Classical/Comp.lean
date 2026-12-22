/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Basic

/-!
# Pointwise composition of classical symbols

Pointwise composition adds the orders of two classical symbols. The homogeneous coefficient at
degree drop `k` is the sum of the composites of coefficients at degree drops `i` and `k - i`.
In particular, the principal symbol of a composite is the composite of its principal symbols.

The remainders of a composite `b ∘ a` have the right order by induction on the number of terms:
removing the leading term `χ(ξ) b₀` of `b` splits the remainder at large frequencies into
`χ(ξ) b₀` composed with a remainder of `a` and a remainder of `(b - χ(ξ) b₀) ∘ a`
(`TauCeti.ClassicalSymbol.coefficient_comp_sub_sum_compTerms_succ_of_two_le_norm`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Definition 18.1.5
  and Proposition 18.1.3.
* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (1.17) and (4.1)–(4.6).
* R. B. Melrose, *Introduction to Microlocal Analysis*, Chapter 2, §2.9, Lemma 2.5.
-/

public section

noncomputable section

namespace TauCeti

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

open HomogeneousSymbol

namespace ClassicalSymbol

section Comp

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] {m' : ℝ}

/-- The homogeneous terms `cₖ = ∑_{i + j = k} qᵢ ∘ pⱼ` of the pointwise composition
`(x, ξ) ↦ b(x, ξ) ∘ a(x, ξ)` of two classical symbols, with the terms `qᵢ` of degree `m' - i` and
`pⱼ` of degree `m - j`. The term `cₖ` has degree `m' + m - k`. -/
def compTerms
    (q : (i : ℕ) → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W U (m' - i))
    (p : (j : ℕ) → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W (m - j))
    (k : ℕ) : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V U (m' + m - k) :=
  ∑ i ∈ Finset.range (k + 1),
    if h : i ≤ k then ((q i).comp (p (k - i))).castDegree (by rw [Nat.cast_sub h]; ring) else 0

section CompTerms

variable (q : (i : ℕ) → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W U (m' - i))
  (p : (j : ℕ) → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W (m - j))

/-- The coefficient of `cₖ` is `∑_{i ≤ k} qᵢ ∘ pₖ₋ᵢ`. -/
theorem coefficient_compTerms (k : ℕ) (z : CoordinateSpace n × CoordinateSpace n) :
    (compTerms q p k).coefficient z =
      ∑ i ∈ Finset.range (k + 1), ((q i).coefficient z).comp ((p (k - i)).coefficient z) := by
  rw [compTerms, HomogeneousSymbol.coefficient_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Nat.le_of_lt_succ (Finset.mem_range.1 hi)]

@[simp]
theorem coefficient_compTerms_zero (z : CoordinateSpace n × CoordinateSpace n) :
    (compTerms q p 0).coefficient z = ((q 0).coefficient z).comp ((p 0).coefficient z) := by
  simp [coefficient_compTerms]

/-- The recursion `cₖ₊₁ = q₀ ∘ pₖ₊₁ + ∑_{i + j = k} qᵢ₊₁ ∘ pⱼ` for the terms of a composition. -/
theorem coefficient_compTerms_succ (k : ℕ) (z : CoordinateSpace n × CoordinateSpace n) :
    (compTerms q p (k + 1)).coefficient z =
      ((q 0).coefficient z).comp ((p (k + 1)).coefficient z) +
        (compTerms (m' := m' - 1) (fun i => (q (i + 1)).castDegree (by push_cast; ring)) p
          k).coefficient z := by
  rw [coefficient_compTerms, coefficient_compTerms, Finset.sum_range_succ', add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coefficient_castDegree, coefficient_congr_index p (Nat.add_sub_add_right k 1 i)]

end CompTerms

/-- **Removing the leading term of the left factor.** At frequencies of norm at least `2`,
`b ∘ a - ∑_{k ≤ N} χ cₖ = χ b₀ ∘ (a - ∑_{j ≤ N} χ aⱼ) + (b₁ ∘ a - ∑_{k < N} χ cₖ')`, where
`b₁ = b - χ b₀` is the tail of `b`, of order `m' - 1`, and the `cₖ'` are the terms of `b₁ ∘ a`. -/
theorem coefficient_comp_sub_sum_compTerms_succ_of_two_le_norm
    (χ : FrequencyCutoff (CoordinateSpace n)) (b : ClassicalSymbol n W U m')
    (a : ClassicalSymbol n V W m) (N : ℕ) {x ξ : CoordinateSpace n} (hξ : 2 ≤ ‖ξ‖) :
    (b.toSymbol.comp a.toSymbol).coefficient (x, ξ) -
        ∑ k ∈ Finset.range (N + 1), χ ξ • (compTerms b.term a.term k).coefficient (x, ξ) =
      ((cutoffSymbol χ b.principal).comp (a.remainder χ (N + 1))).coefficient (x, ξ) +
        (((b.tail χ).toSymbol.comp a.toSymbol).coefficient (x, ξ) -
          ∑ k ∈ Finset.range N, χ ξ • (compTerms (b.tail χ).term a.term k).coefficient (x, ξ)) := by
  have hχ := χ.apply_eq_one_of_two_le_norm hξ
  have ht := funext (b.term_tail χ)
  simp only [Symbol.coefficient_comp, ht, coefficient_remainder, coefficient_toSymbol_tail,
    coefficient_cutoffSymbol, coefficient_principal, hχ, one_smul, Finset.sum_range_succ' _ N,
    coefficient_compTerms_succ, coefficient_compTerms_zero, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_finsetSum,
    Finset.sum_add_distrib]
  abel

/-- The remainders of the pointwise composition of classical symbols after `N` terms have
order `m' + m - N`. -/
private theorem exists_remainder_comp (χ : FrequencyCutoff (CoordinateSpace n))
    (a : ClassicalSymbol n V W m) (N : ℕ) :
    ∀ {m' : ℝ} (b : ClassicalSymbol n W U m'), ∃ r : Symbol n V U (m' + m - N), ∀ p,
      r.coefficient p = (b.toSymbol.comp a.toSymbol).coefficient p -
        ∑ k ∈ Finset.range N, χ p.2 • (compTerms b.term a.term k).coefficient p := by
  -- Induct on the number `N` of terms, removing the leading term of `b` at each step.
  induction N with
  | zero => exact fun b => ⟨Symbol.inclusion (le_of_eq (by simp)) (b.toSymbol.comp a.toSymbol),
      fun p => by simp⟩
  | succ N ih =>
    intro m' b
    -- Split `b = χ(ξ) b₀ + b₁`, where `b₁` has order `m' - 1` and the terms `b₁, b₂, …`. Then
    -- `b ∘ a - ∑_{k ≤ N} χ cₖ = χ b₀ ∘ (a - ∑_{j ≤ N} χ aⱼ) + (b₁ ∘ a - ∑_{k < N} χ cₖ')` for
    -- `‖ξ‖ ≥ 2`, where `cₖ'` are the terms of `b₁ ∘ a`, and both summands have order
    -- `m' + m - (N + 1)`.
    obtain ⟨R, hR⟩ := ih (b.tail χ)
    obtain ⟨r, hr⟩ := Symbol.exists_coefficient_eq_of_forall_le_norm
      ((b.toSymbol.comp a.toSymbol).contDiff_coefficient.sub
        (Symbol.contDiff_sum_coefficient (Finset.range (N + 1))
          fun k => cutoffSymbol χ (compTerms b.term a.term k)))
      (Symbol.inclusion (le_of_eq (by push_cast; ring))
          ((cutoffSymbol χ b.principal).comp (a.remainder χ (N + 1))) +
        Symbol.inclusion (le_of_eq (by push_cast; ring)) R : Symbol n V U (m' + m - (N + 1 : ℕ)))
      2 fun x ξ hξ => by
      simp only [Finset.sum_apply, Symbol.coefficient_add, Pi.add_apply,
        Symbol.coefficient_inclusion, hR, coefficient_cutoffSymbol]
      exact coefficient_comp_sub_sum_compTerms_succ_of_two_le_norm χ b a N hξ
    exact ⟨r, fun p => by simp [hr, Finset.sum_apply]⟩

/-- **Pointwise composition.** The pointwise composition `(x, ξ) ↦ b(x, ξ) ∘ a(x, ξ)` of classical
symbols of orders `m'` and `m` is a classical symbol of order `m' + m`, whose terms
`cₖ = ∑_{i + j = k} bᵢ ∘ aⱼ` collect the products of the terms of total degree drop `k`. This is
not the composition of the operators: the lower order terms of the symbol of a composition of
operators also involve derivatives of the symbols. -/
def comp (b : ClassicalSymbol n W U m') (a : ClassicalSymbol n V W m) :
    ClassicalSymbol n V U (m' + m) where
  toSymbol := b.toSymbol.comp a.toSymbol
  term := compTerms b.term a.term
  exists_remainder' := ⟨default, fun N => exists_remainder_comp default a N b⟩

variable (b : ClassicalSymbol n W U m') (a : ClassicalSymbol n V W m)

@[simp]
theorem toSymbol_comp : (b.comp a).toSymbol = b.toSymbol.comp a.toSymbol :=
  (rfl)

@[simp]
theorem term_comp (k : ℕ) : (b.comp a).term k = compTerms b.term a.term k :=
  (rfl)

theorem comp_add (b : ClassicalSymbol n W U m') (a₁ a₂ : ClassicalSymbol n V W m) :
    b.comp (a₁ + a₂) = b.comp a₁ + b.comp a₂ :=
  ext (Symbol.comp_add _ _ _)

theorem add_comp (b₁ b₂ : ClassicalSymbol n W U m') (a : ClassicalSymbol n V W m) :
    (b₁ + b₂).comp a = b₁.comp a + b₂.comp a :=
  ext (Symbol.add_comp _ _ _)

@[simp]
theorem comp_smul (c : ℂ) : b.comp (c • a) = c • b.comp a :=
  ext (Symbol.comp_smul _ _ _)

@[simp]
theorem smul_comp (c : ℂ) : (c • b).comp a = c • b.comp a :=
  ext (Symbol.smul_comp _ _ _)

@[simp]
theorem comp_zero : b.comp (0 : ClassicalSymbol n V W m) = 0 :=
  ext (Symbol.comp_zero _)

@[simp]
theorem zero_comp : (0 : ClassicalSymbol n W U m').comp a = 0 :=
  ext (Symbol.zero_comp _)

/-- **The principal symbol is multiplicative** for the pointwise composition. -/
@[simp]
theorem principal_comp : (b.comp a).principal = b.principal.comp a.principal := by
  ext1
  funext z
  simp

@[simp]
theorem comp_neg (b : ClassicalSymbol n W U m') (a : ClassicalSymbol n V W m) :
    b.comp (-a) = -b.comp a :=
  ext (Symbol.comp_neg _ _)

@[simp]
theorem neg_comp (b : ClassicalSymbol n W U m') (a : ClassicalSymbol n V W m) :
    (-b).comp a = -b.comp a :=
  ext (Symbol.neg_comp _ _)

theorem comp_sub (b : ClassicalSymbol n W U m') (a₁ a₂ : ClassicalSymbol n V W m) :
    b.comp (a₁ - a₂) = b.comp a₁ - b.comp a₂ :=
  ext (Symbol.comp_sub _ _ _)

theorem sub_comp (b₁ b₂ : ClassicalSymbol n W U m') (a : ClassicalSymbol n V W m) :
    (b₁ - b₂).comp a = b₁.comp a - b₂.comp a :=
  ext (Symbol.sub_comp _ _ _)

/-- The product of two cut-off homogeneous terms is the cut-off composition of the terms, for the
product cutoff. -/
theorem ofHomogeneous_comp_ofHomogeneous (χ χ' : FrequencyCutoff (CoordinateSpace n))
    (b : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W U m')
    (a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) :
    (ofHomogeneous χ b).comp (ofHomogeneous χ' a) = ofHomogeneous (χ * χ') (b.comp a) := by
  ext : 2
  funext p
  simp [smul_smul, mul_comm]

end Comp

end ClassicalSymbol

end TauCeti
