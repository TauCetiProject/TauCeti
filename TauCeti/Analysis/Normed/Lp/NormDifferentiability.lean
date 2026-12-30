/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Convex.GenericDifferentiability
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.Basic

/-!
# Differentiability of the `ℓ¹` norm

Let `E i` be real normed spaces, and let `lp E 1` be their `ℓ¹` sum. This file determines where the
norm of `lp E 1` is differentiable.

The norm is differentiable at `x` along `v` exactly when, for every `i`, the norm of `E i` is
differentiable at `x i` along `v i`; the derivative is then the sum of the derivatives in the
coordinates. If the `E i` are nontrivial inner product spaces, for instance if they are all `ℝ`, it
follows that the norm of `lp E 1` is Gâteaux differentiable at `x`, with a continuous linear
derivative, exactly when `x` has no zero entry. When the index set is countable, these points form a
dense `G_δ` set, as Mazur's theorem on the generic differentiability of convex functions predicts
for the separable space `ℓ¹` of real sequences.

In contrast, the norm of `lp E 1` is Fréchet differentiable at no point when infinitely many of the
`E i` are nontrivial. So a continuous convex function on a separable Banach space need not have any
point of Fréchet differentiability.

## Main results

* `lp.hasLineDerivAt_norm_one`: the directional derivative of the `ℓ¹` norm is the sum of the
  directional derivatives in the coordinates.
* `lp.lineDifferentiableAt_norm_one_iff`: differentiability of the `ℓ¹` norm along a direction is
  differentiability in every coordinate.
* `lp.hasLineDerivAt_norm_one_of_inner`: the directional derivative for an `ℓ¹` sum of inner product
  spaces.
* `lp.exists_forall_hasLineDerivAt_norm_one_iff`: for nontrivial inner product spaces, the `ℓ¹` norm
  is Gâteaux differentiable exactly at the points with no zero entry.
* `lp.isGδ_setOf_forall_apply_ne_zero`, `lp.dense_setOf_forall_apply_ne_zero`: for a countable
  index set, nontrivial real normed spaces `E i` and `1 ≤ p`, the points of `lp E p` with no zero
  entry form a dense `G_δ` set.
* `lp.not_differentiableAt_norm_one`: if infinitely many of the spaces are nontrivial, then the `ℓ¹`
  norm is nowhere Fréchet differentiable.

## References

* J. M. Borwein and J. D. Vanderwerff, *Convex Functions: Constructions, Characterizations and
  Counterexamples*, Cambridge University Press, 2010, Section 4.6.
-/

public section

open Asymptotics Filter Set
open scoped ENNReal Topology

namespace lp

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]

section NormedSpace

variable [∀ i, NormedSpace ℝ (E i)] {x v : lp E 1}

/-- A second difference of the norm of `E i` is at most that of the norm of the `ℓ¹` sum. -/
private theorem secondDiff_norm_apply_le (x v : lp E 1) (i : ι) :
    ‖x i + v i‖ + ‖x i - v i‖ - 2 * ‖x i‖ ≤ ‖x + v‖ + ‖x - v‖ - 2 * ‖x‖ :=
  le_hasSum (((hasSum_norm_one (x + v)).add (hasSum_norm_one (x - v))).sub
    ((hasSum_norm_one x).mul_left 2)) i fun _ _ ↦
      sub_nonneg.2 (TauCeti.two_mul_norm_le_norm_add_norm_of_add_eq (add_add_sub_cancel _ _ _))

/-- If, for every `i`, the norm of `E i` has derivative `f' i` at `x i` along `v i`, then the norm
of the `ℓ¹` sum has derivative `∑' i, f' i` at `x` along `v`. -/
theorem hasLineDerivAt_norm_one {f' : ι → ℝ}
    (h : ∀ i, HasLineDerivAt ℝ (‖·‖) (f' i) (x i) (v i)) :
    HasLineDerivAt ℝ (‖·‖) (∑' i, f' i) x v := by
  rw [hasLineDerivAt_iff_tendsto_slope_zero]
  -- The difference quotient is the sum of those of the coordinates, which are at most `‖v i‖`.
  have hsum (t : ℝ) : t⁻¹ • (‖x + t • v‖ - ‖x‖) =
      ∑' i, t⁻¹ • (‖x i + t • v i‖ - ‖x i‖) :=
    (((hasSum_norm_one (x + t • v)).sub (hasSum_norm_one x)).const_smul t⁻¹).tsum_eq.symm
  simp only [hsum]
  refine tendsto_tsum_of_dominated_convergence (hasSum_norm_one v).summable
    (fun i ↦ (h i).tendsto_slope_zero) (eventually_mem_nhdsWithin.mono fun t ht i ↦ ?_)
  have ht : 0 < ‖t‖ := norm_pos_iff.2 ht
  rw [norm_smul, norm_inv, inv_mul_le_iff₀ ht, ← norm_smul]
  simpa using abs_norm_sub_norm_le (x i + t • v i) (x i)

/-- The norm of an `ℓ¹` sum is differentiable at `x` along `v` if and only if the norm of every
`E i` is differentiable at `x i` along `v i`. -/
theorem lineDifferentiableAt_norm_one_iff :
    LineDifferentiableAt ℝ (‖·‖) x v ↔ ∀ i, LineDifferentiableAt ℝ (‖·‖) (x i) (v i) := by
  refine ⟨fun h i ↦ ?_, fun h ↦
    (hasLineDerivAt_norm_one fun i ↦ (h i).hasLineDerivAt).lineDifferentiableAt⟩
  rw [convexOn_univ_norm.lineDifferentiableAt_iff_isLittleO univ_mem] at h ⊢
  refine (IsBigO.of_norm_le fun t ↦ ?_).trans_isLittleO h
  rw [Real.norm_of_nonneg (sub_nonneg.2
    (TauCeti.two_mul_norm_le_norm_add_norm_of_add_eq (add_add_sub_cancel _ _ _)))]
  exact secondDiff_norm_apply_le x (t • v) i

/-- If infinitely many of the spaces `E i` are nontrivial, then the norm of their `ℓ¹` sum is
Fréchet differentiable at no point. In particular, this holds for the space `ℓ¹` of real sequences
indexed by an infinite set. -/
theorem not_differentiableAt_norm_one (hE : {i | Nontrivial (E i)}.Infinite) (x : lp E 1) :
    ¬ DifferentiableAt ℝ (‖·‖) x := by
  classical
  rw [convexOn_univ_norm.differentiableAt_iff_isLittleO univ_mem continuous_norm.continuousAt]
  intro h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h.def (c := 1 / 2) (by norm_num))
  -- Choose a coordinate with `‖x i‖ < δ / 4`, and there a vector `w` of norm `δ / 2`.
  have hlt : ∀ᶠ i in cofinite, ‖x i‖ < δ / 4 :=
    ((lp.memℓp x).tendsto_norm_cofinite_zero ENNReal.one_ne_top).eventually_lt_const (by positivity)
  obtain ⟨i, hi, hxi⟩ := (hE.frequently_cofinite.and_eventually hlt).exists
  have : Nontrivial (E i) := hi
  obtain ⟨w, hw⟩ := exists_norm_eq (E i) (half_pos hδ).le
  have hh : ‖lp.single 1 i w‖ = δ / 2 := by rw [lp.norm_single one_pos, hw]
  have hle := (le_abs_self _).trans
    (hball (y := lp.single 1 i w) (by rw [dist_zero_right, hh]; exact half_lt_self hδ))
  have hge := secondDiff_norm_apply_le x (lp.single 1 i w) i
  rw [lp.single_apply_self] at hge
  have htri : 2 * ‖w‖ ≤ ‖x i + w‖ + ‖w - x i‖ :=
    TauCeti.two_mul_norm_le_norm_add_norm_of_add_eq (by abel)
  rw [norm_sub_rev w, hw] at htri
  rw [hh] at hle
  linarith

end NormedSpace

section InnerProductSpace

variable [∀ i, InnerProductSpace ℝ (E i)] {x v : lp E 1}

/-- Let the `E i` be real inner product spaces, and let `x` and `v` be points of their `ℓ¹` sum such
that `v i = 0` whenever `x i = 0`. Then the norm has derivative `∑' i, ⟪x i, v i⟫ / ‖x i‖` at `x`
along `v`, where the terms with `x i = 0` are `0`. For real sequences, the summand is the product of
`v i` with the sign of `x i`. -/
theorem hasLineDerivAt_norm_one_of_inner (h : ∀ i, x i = 0 → v i = 0) :
    HasLineDerivAt ℝ (‖·‖) (∑' i, inner ℝ (x i) (v i) / ‖x i‖) x v := by
  refine hasLineDerivAt_norm_one fun i ↦ ?_
  by_cases hx : x i = 0
  · simpa [hx, h i hx] using hasLineDerivAt_zero (𝕜 := ℝ) (f := fun y : E i ↦ ‖y‖) (x := x i)
  · simpa [div_eq_inv_mul] using (TauCeti.hasFDerivAt_norm_of_ne hx).hasLineDerivAt (v i)

/-- The norm of an `ℓ¹` sum of nontrivial real inner product spaces, for instance the norm of the
space `ℓ¹` of real sequences, is Gâteaux differentiable at `x`, with a continuous linear derivative,
if and only if `x` has no zero entry. -/
theorem exists_forall_hasLineDerivAt_norm_one_iff [∀ i, Nontrivial (E i)] :
    (∃ L : StrongDual ℝ (lp E 1), ∀ v, HasLineDerivAt ℝ (‖·‖) (L v) x v) ↔ ∀ i, x i ≠ 0 := by
  classical
  refine ⟨fun ⟨L, hL⟩ i hi ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨w, hw⟩ := exists_ne (0 : E i)
    -- Along `lp.single 1 i w` the norm of `E i` restricts to `t ↦ |t| * ‖w‖`.
    have h := lineDifferentiableAt_norm_one_iff.1 (hL (lp.single 1 i w)).lineDifferentiableAt i
    rw [lp.single_apply_self, hi, LineDifferentiableAt] at h
    refine not_differentiableAt_abs_zero ?_
    simpa [norm_smul, hw] using h.mul_const ‖w‖⁻¹
  · exact convexOn_univ_norm.exists_forall_hasLineDerivAt_of_dense univ_mem
      continuous_norm.continuousAt dense_univ fun v _ ↦
        (hasLineDerivAt_norm_one_of_inner fun i hi ↦ (h i hi).elim).lineDifferentiableAt

end InnerProductSpace

section NonzeroEntries

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] [Countable ι]

/-- For a countable index set, the points of `lp E p` with no zero entry form a `G_δ` set. -/
theorem isGδ_setOf_forall_apply_ne_zero : IsGδ {x : lp E p | ∀ i, x i ≠ 0} := by
  rw [ofPred_forall]
  exact .iInter_of_isOpen fun i ↦
    isOpen_ne_fun (lp.lipschitzWith_one_eval p i).continuous continuous_const

/-- For a countable family of nontrivial real normed spaces `E i`, the points of `lp E p` with no
zero entry are dense. -/
theorem dense_setOf_forall_apply_ne_zero [∀ i, NormedSpace ℝ (E i)] [∀ i, Nontrivial (E i)] :
    Dense {x : lp E p | ∀ i, x i ≠ 0} := by
  -- Let `w` have no zero entry. For each `i` at most one `x + t • w` vanishes at `i`, so
  -- `x + t • w` has no zero entry for `t` outside a countable set. Unlike a Baire category
  -- argument, this does not need the spaces `E i` to be complete.
  obtain ⟨ε, hε, c, hc, -⟩ := NNReal.exists_pos_sum_of_countable one_ne_zero ι
  choose w hw using fun i ↦ exists_norm_eq (E i) (ε i).coe_nonneg
  have hwp : Memℓp w p := by
    refine Memℓp.of_exponent_ge (memℓp_gen ?_) (Fact.out : 1 ≤ p)
    simpa [hw] using NNReal.summable_coe.2 hc.summable
  have hw₀ (i : ι) : w i ≠ 0 := norm_pos_iff.1 (by rw [hw]; exact_mod_cast hε i)
  intro x
  have hcount : {t : ℝ | ∃ i, x i + t • w i = 0}.Countable := by
    rw [ofPred_exists]
    refine countable_iUnion fun i ↦ Subsingleton.countable fun s hs t ht ↦ ?_
    exact smul_left_injective ℝ (hw₀ i) (add_left_cancel (hs.trans ht.symm))
  have hline : Continuous fun t : ℝ ↦ x + t • (⟨w, hwp⟩ : lp E p) := by fun_prop
  have hmem := hline.range_subset_closure_image_dense (hcount.dense_compl ℝ) (mem_range_self 0)
  rw [zero_smul, add_zero] at hmem
  refine closure_mono ?_ hmem
  rintro _ ⟨t, ht, rfl⟩ i hi
  exact ht ⟨i, hi⟩

end NonzeroEntries

end lp
