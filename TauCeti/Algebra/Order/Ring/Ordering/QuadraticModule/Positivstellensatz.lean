/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Ring.Ordering.QuadraticModule.MvPolynomial
public import TauCeti.Algebra.Order.Ring.Ordering.QuadraticModule.Representation
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Algebra.Ring.Semireal

/-!
# Putinar's Positivstellensatz

The real characters of the polynomial algebra `ℝ[x₁, …, x_d]` are the evaluations at the points
of `ℝ^d`, so for `Q ⊆ ℝ[x₁, …, x_d]` the characters nonnegative on `Q` are the evaluations at the
points where every element of `Q` is nonnegative (`TauCeti.charactersOn_eq_image_aeval`). For
generators `g = (g₁, …, g_k)` these points form the basic closed set `K(g)`, both for the
quadratic module `Q(g)` and for the preprime `P(g)` (`TauCeti.charactersOn_quadraticModuleOf`,
`TauCeti.charactersOn_preprimeOf`).

With the representation theorem of Stone, Kadison, Krivine and Jacobi
(`TauCeti.mem_of_forall_charactersOn_pos`) this gives the positivity half of the Archimedean
Positivstellensätze: an Archimedean quadratic module or preprime of `ℝ[x₁, …, x_d]` contains every
polynomial that is positive wherever all its elements are nonnegative
(`TauCeti.mem_of_forall_eval_pos`). For `Q(g)` this is **Putinar's Positivstellensatz**: if
`Q(g)` is Archimedean, every polynomial positive on `K(g)` lies in `Q(g)`
(`TauCeti.mem_quadraticModuleOf_of_forall_eval_pos`). For `P(g)` it says that if `P(g)` is
Archimedean, every polynomial positive on `K(g)` lies in `P(g)`
(`TauCeti.mem_preprimeOf_of_forall_eval_pos`); Handelman's theorem is the case where the
Archimedean property of `P(g)` comes from a compact polyhedron.

For the closed unit ball, `g = (1 - ∑ xᵢ²)` makes `Q(g)` Archimedean, so every polynomial positive
on the ball is `σ₀ + σ₁ (1 - ∑ xᵢ²)` with sums of squares `σ₀`, `σ₁`
(`TauCeti.exists_isSumSq_eq_add_mul_one_sub_sum_sq`).

Positivity on `K(g)` cannot be weakened to nonnegativity: in `ℝ[x]` the quadratic module `Q(-x²)`
is Archimedean and `x ≥ 0` on `K(-x²) = {0}`, but `x ∉ Q(-x²)`
(`TauCeti.exists_isArchimedeanCone_forall_eval_nonneg_notMem_quadraticModuleOf`).

The variables `ι` may be infinite throughout, except for the unit ball.

## Main statements

* `TauCeti.charactersOn_eq_image_aeval`: the characters of `ℝ[x₁, …, x_d]` nonnegative on `Q`
  are the evaluations at the points where `Q` is nonnegative.
* `TauCeti.charactersOn_quadraticModuleOf`, `TauCeti.charactersOn_preprimeOf`: the characters
  nonnegative on `Q(g)`, or on `P(g)`, are the evaluations at the points of `K(g)`.
* `TauCeti.mem_of_forall_eval_pos`: the representation theorem for `ℝ[x₁, …, x_d]`.
* `TauCeti.mem_quadraticModuleOf_of_forall_eval_pos`: Putinar's Positivstellensatz.
* `TauCeti.mem_preprimeOf_of_forall_eval_pos`: the Positivstellensatz for Archimedean `P(g)`.
* `TauCeti.exists_isSumSq_eq_add_mul_one_sub_sum_sq`: Putinar certificates on the unit ball.
* `TauCeti.exists_isArchimedeanCone_forall_eval_nonneg_notMem_quadraticModuleOf`: positivity
  cannot be weakened to nonnegativity in Putinar's Positivstellensatz.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  (12.10), p. 288, Theorems 12.35 and 12.36, p. 302, and Theorem 12.44, p. 308.
* M. Putinar, *Positive polynomials on compact semi-algebraic sets*, Indiana Univ. Math. J. 42
  (1993), 969–984.
-/

public section

open MvPolynomial

namespace TauCeti

variable {ι : Type*}

section Characters

/-- The evaluation at `x` is a character nonnegative on `Q` exactly when every element of `Q` is
nonnegative at `x`. -/
theorem aeval_mem_charactersOn_iff {Q : Set (MvPolynomial ι ℝ)} {x : ι → ℝ} :
    aeval x ∈ charactersOn Q ↔ ∀ q ∈ Q, 0 ≤ eval x q := by
  simp [mem_charactersOn]

/-- The characters of `ℝ[x₁, …, x_d]` nonnegative on `Q` are the evaluations at the points where
every element of `Q` is nonnegative (Schmüdgen, after (12.10)). -/
theorem charactersOn_eq_image_aeval (Q : Set (MvPolynomial ι ℝ)) :
    charactersOn Q = (fun x ↦ aeval x) '' {x | ∀ q ∈ Q, 0 ≤ eval x q} := by
  ext χ
  refine ⟨fun hχ ↦ ⟨χ ∘ X, ?_, (aeval_unique χ).symm⟩, ?_⟩
  · rw [Set.mem_ofPred_eq, ← aeval_mem_charactersOn_iff, ← aeval_unique]
    exact hχ
  · rintro ⟨x, hx, rfl⟩
    exact aeval_mem_charactersOn_iff.2 hx

variable {k : ℕ} (g : Fin k → MvPolynomial ι ℝ)

/-- The characters nonnegative on `Q(g)` are the evaluations at the points of `K(g)`. -/
theorem charactersOn_quadraticModuleOf :
    charactersOn (quadraticModuleOf g) = (fun x ↦ aeval x) '' basicClosedSet g := by
  simp only [charactersOn_eq_image_aeval, forall_mem_quadraticModuleOf_eval_nonneg_iff,
    Set.ofPred_mem_eq]

/-- The characters nonnegative on `P(g)` are the evaluations at the points of `K(g)`. -/
theorem charactersOn_preprimeOf :
    charactersOn (preprimeOf g) = (fun x ↦ aeval x) '' basicClosedSet g := by
  simp only [charactersOn_eq_image_aeval, forall_mem_preprimeOf_eval_nonneg_iff,
    Set.ofPred_mem_eq]

end Characters

/-- **The representation theorem for polynomials** (Schmüdgen, Theorem 12.35 for
`ℝ[x₁, …, x_d]`): an Archimedean quadratic module or preprime `Q` of `ℝ[x₁, …, x_d]` contains
every polynomial that is positive at each point where all elements of `Q` are nonnegative. -/
theorem mem_of_forall_eval_pos {Q : Set (MvPolynomial ι ℝ)}
    (hQ : IsQuadraticModule Q ∨ IsPreprime Q) (hA : IsArchimedeanCone Q) {p : MvPolynomial ι ℝ}
    (hp : ∀ x : ι → ℝ, (∀ q ∈ Q, 0 ≤ eval x q) → 0 < eval x p) : p ∈ Q := by
  refine mem_of_forall_charactersOn_pos hQ hA fun χ hχ ↦ ?_
  rw [charactersOn_eq_image_aeval] at hχ
  obtain ⟨x, hx, rfl⟩ := hχ
  simpa [coe_aeval_eq_eval] using hp x hx

variable {k : ℕ} {g : Fin k → MvPolynomial ι ℝ}

/-- **Putinar's Positivstellensatz** (Schmüdgen, Theorem 12.36; Putinar 1993): if the quadratic
module `Q(g)` is Archimedean, every polynomial positive on `K(g)` lies in `Q(g)`. -/
theorem mem_quadraticModuleOf_of_forall_eval_pos (hA : IsArchimedeanCone (quadraticModuleOf g))
    {p : MvPolynomial ι ℝ} (hp : ∀ x ∈ basicClosedSet g, 0 < eval x p) :
    p ∈ quadraticModuleOf g :=
  mem_of_forall_eval_pos (.inl (isQuadraticModule_quadraticModuleOf g)) hA fun x hx ↦
    hp x (forall_mem_quadraticModuleOf_eval_nonneg_iff.1 hx)

/-- **The Positivstellensatz for Archimedean preprimes** (Schmüdgen, Theorem 12.35 for `P(g)`, the
first step of Theorem 12.44): if the preprime `P(g)` is Archimedean, every polynomial positive on
`K(g)` lies in `P(g)`. -/
theorem mem_preprimeOf_of_forall_eval_pos (hA : IsArchimedeanCone (preprimeOf g))
    {p : MvPolynomial ι ℝ} (hp : ∀ x ∈ basicClosedSet g, 0 < eval x p) : p ∈ preprimeOf g :=
  mem_of_forall_eval_pos (.inr (isPreprime_preprimeOf g)) hA fun x hx ↦
    hp x (forall_mem_preprimeOf_eval_nonneg_iff.1 hx)

/-- **Putinar certificates on the unit ball**: a polynomial positive on the closed unit ball of
`ℝ^d` is `σ₀ + σ₁ (1 - ∑ xᵢ²)` with sums of squares `σ₀` and `σ₁`, since the quadratic module
`Q(1 - ∑ xᵢ²)` is Archimedean. -/
theorem exists_isSumSq_eq_add_mul_one_sub_sum_sq [Fintype ι] {p : MvPolynomial ι ℝ}
    (hp : ∀ x : ι → ℝ, ∑ i, x i ^ 2 ≤ 1 → 0 < eval x p) :
    ∃ σ₀ σ₁ : MvPolynomial ι ℝ, IsSumSq σ₀ ∧ IsSumSq σ₁ ∧
      p = σ₀ + σ₁ * (1 - ∑ i, X i ^ 2) := by
  set g : Fin 1 → MvPolynomial ι ℝ := ![1 - ∑ i, X i ^ 2]
  have hA : IsArchimedeanCone (quadraticModuleOf g) :=
    ((isQuadraticModule_quadraticModuleOf g).isArchimedeanCone_iff.1.2
      ⟨1, by simpa [g] using apply_mem_quadraticModuleOf (g := g) 0⟩)
  obtain ⟨s, hs, hps⟩ := mem_quadraticModuleOf.1 <|
    mem_quadraticModuleOf_of_forall_eval_pos hA fun x hx ↦
      hp x (by simpa [g, sub_nonneg] using (mem_basicClosedSet.1 hx) 0)
  exact ⟨s 0, s 1, hs 0, hs 1, by simpa [g] using hps⟩

/-- The variable `xᵢ` does not lie in the quadratic module `Q(-xᵢ²)`. -/
theorem X_notMem_quadraticModuleOf_neg_X_sq (i : ι) :
    (X i : MvPolynomial ι ℝ) ∉ quadraticModuleOf ![-(X i ^ 2)] := by
  -- Along the diagonal `t ↦ (t, …, t)`, an identity `xᵢ = σ₀ - σ₁ xᵢ²` makes the sum of squares
  -- `σ₀` equal to `t + σ₁(t) t²`, which is negative for small `t < 0`.
  intro h
  obtain ⟨s, hs, hX⟩ := mem_quadraticModuleOf.1 h
  -- the values of `σ₁ = s 1` along the diagonal
  set f : ℝ → ℝ := fun t ↦ eval (fun _ ↦ t) (s 1)
  have hf : Continuous f :=
    (MvPolynomial.continuous_eval _).comp (continuous_pi fun _ ↦ continuous_id)
  set c := f 0 + 1
  have h1 : ∀ᶠ t in nhds 0, f t < c :=
    hf.continuousAt.eventually_lt continuousAt_const (by simp [c])
  have h2 : ∀ᶠ t in nhds (0 : ℝ), -t * c < 1 / 2 :=
    ((continuous_neg.mul continuous_const).continuousAt (x := 0)).eventually_lt continuousAt_const
      (by simp)
  obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Iio 0))).exists
  have hσ₀ : 0 ≤ eval (fun _ ↦ t) (s 0) := ((hs 0).map (eval fun _ ↦ t)).nonneg
  have heq := congrArg (eval fun _ ↦ t) hX
  simp only [Fin.sum_univ_one, Fin.succ_zero_eq_one, Matrix.cons_val_zero, map_add, map_mul,
    map_neg, map_pow, eval_X] at heq
  nlinarith [mul_nonneg (sub_nonneg.2 ht1.le) (sq_nonneg t), show t < 0 from ht]

/-- **Positivity cannot be weakened to nonnegativity** in Putinar's Positivstellensatz: in `ℝ[x]`
the quadratic module `Q(-x²)` is Archimedean, as it contains `1 - x²`, and `x` is nonnegative on
`K(-x²) = {0}`, but `x ∉ Q(-x²)`. -/
theorem exists_isArchimedeanCone_forall_eval_nonneg_notMem_quadraticModuleOf :
    ∃ (g : Fin 1 → MvPolynomial (Fin 1) ℝ) (p : MvPolynomial (Fin 1) ℝ),
      IsArchimedeanCone (quadraticModuleOf g) ∧ (∀ x ∈ basicClosedSet g, 0 ≤ eval x p) ∧
        p ∉ quadraticModuleOf g := by
  refine ⟨![-(X 0 ^ 2)], X 0, ?_, fun x hx ↦ ?_, X_notMem_quadraticModuleOf_neg_X_sq 0⟩
  · have hQ := isQuadraticModule_quadraticModuleOf ![-(X (0 : Fin 1) ^ 2 : MvPolynomial _ ℝ)]
    refine hQ.isArchimedeanCone_iff.1.2 ⟨1, ?_⟩
    have h := hQ.add_mem hQ.one_mem (apply_mem_quadraticModuleOf 0)
    simpa [← sub_eq_add_neg] using h
  · have hx0 : 0 ≤ -x 0 ^ 2 := by simpa using (mem_basicClosedSet.1 hx) 0
    have : x 0 = 0 := by nlinarith [sq_nonneg (x 0)]
    simp [this]

end TauCeti
