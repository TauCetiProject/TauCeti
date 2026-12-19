/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.QiuIterate.Basic
public import TauCeti.Analysis.Normed.Module.RademacherSum.PiLp
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Sharp restrictions on the type and cotype of iterated mixed norms

The binary iteration `X ↦ ℓ^p_2(ℓ^q_2(X))` contains growing isometric ℓᵖ and ℓ^q blocks.
For a nonzero real normed starting space, a common type `t` constant for all iterates
therefore requires `t ≤ min 2 (min p q)`. A common cotype `s` constant requires
`max 2 (max p q) ≤ s`. The same restrictions hold for every ℓ^r sum of all the iterates,
regardless of the outer exponent `r ≥ 1`.

These are the obstruction halves of the sharp type and cotype formulas. They do not
assert the corresponding upper estimates. Complex spaces are included by taking their
underlying real normed spaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorem 4.3.17, pp. 318–319.
* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*,
  J. Funct. Anal. 263 (2012), 2409–2429, Theorem 3.10.
-/

public noncomputable section

open scoped ENNReal NNReal

namespace TauCeti.QiuIterate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  {p q r t s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {C : ℝ≥0}

private def finiteBlockIsometry {a : ℝ≥0∞} [Fact (1 ≤ a)] (n : ℕ)
    (h : Nonempty ((PiLp a fun _ : Fin n → Fin 2 ↦ E) →ₗᵢ[ℝ] QiuIterate p q E n)) :
    (PiLp a fun _ : Fin (n + 1) ↦ E) →ₗᵢ[ℝ] QiuIterate p q E n :=
  (Classical.choice h).comp (LinearIsometry.piLpExtendByZero a ℝ E
    (Classical.choice (Function.Embedding.nonempty_of_card_le
      (by simpa [Nat.succ_le_iff] using (Nat.lt_two_pow_self (n := n))))))

private def lpInclusion [Fact (1 ≤ r)] (n : ℕ) :
    QiuIterate p q E n →ₗᵢ[ℝ] lp (QiuIterate p q E) r where
  toLinearMap := lp.lsingle (𝕜 := ℝ) r n
  norm_map' := lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ r)) n

/-- A uniform type constant on all binary mixed-norm iterates forces the type exponent
to be at most `2`, the outer exponent `p` and the inner exponent `q`. -/
theorem le_min_of_forall_hasType [Fact (1 ≤ t)]
    (h : ∀ n : ℕ, HasType (QiuIterate p q E n) t C) : t ≤ min 2 (min p q) := by
  refine le_min (h 0).le_two (le_min ?_ ?_)
  · exact le_of_forall_hasType_piLp (C := C) fun n ↦ (h n).of_linearIsometry
      (finiteBlockIsometry n (nonempty_linearIsometry_piLp_outer (p := p) (q := q) ℝ E n))
  · exact le_of_forall_hasType_piLp (C := C) fun n ↦ (h n).of_linearIsometry
      (finiteBlockIsometry n (nonempty_linearIsometry_piLp_inner (p := p) (q := q) ℝ E n))

/-- A uniform cotype constant on all binary mixed-norm iterates forces the cotype
exponent to be at least `2`, the outer exponent `p` and the inner exponent `q`. -/
theorem max_le_of_forall_hasCotype [Fact (1 ≤ s)]
    (h : ∀ n : ℕ, HasCotype (QiuIterate p q E n) s C) : max 2 (max p q) ≤ s := by
  refine max_le (h 0).two_le (max_le ?_ ?_)
  · exact le_of_forall_hasCotype_piLp (C := C) fun n ↦ (h n).of_linearIsometry
      (finiteBlockIsometry n (nonempty_linearIsometry_piLp_outer (p := p) (q := q) ℝ E n))
  · exact le_of_forall_hasCotype_piLp (C := C) fun n ↦ (h n).of_linearIsometry
      (finiteBlockIsometry n (nonempty_linearIsometry_piLp_inner (p := p) (q := q) ℝ E n))

/-- The type exponent of any ℓ^r sum of all the mixed-norm iterates is at most
`min 2 (min p q)`, including when the summation exponent is infinity. -/
theorem le_min_of_hasType_lp [Fact (1 ≤ r)] [Fact (1 ≤ t)]
    (h : HasType (lp (QiuIterate p q E) r) t C) : t ≤ min 2 (min p q) := by
  refine le_min_of_forall_hasType (E := E) (p := p) (q := q) (C := C) fun n ↦ ?_
  exact h.of_linearIsometry (lpInclusion (r := r) n)

/-- The cotype exponent of any ℓ^r sum of all the mixed-norm iterates is at least
`max 2 (max p q)`, including when the summation exponent is infinity. -/
theorem max_le_of_hasCotype_lp [Fact (1 ≤ r)] [Fact (1 ≤ s)]
    (h : HasCotype (lp (QiuIterate p q E) r) s C) : max 2 (max p q) ≤ s := by
  refine max_le_of_forall_hasCotype (E := E) (p := p) (q := q) (C := C) fun n ↦ ?_
  exact h.of_linearIsometry (lpInclusion (r := r) n)

end TauCeti.QiuIterate
