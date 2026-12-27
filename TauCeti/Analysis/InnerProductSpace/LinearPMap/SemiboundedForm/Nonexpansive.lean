/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm
public import TauCeti.Analysis.Semigroups.Generator.Basic
import TauCeti.Analysis.Semigroups.BackwardEuler
import TauCeti.Analysis.Semigroups.Resolvent.Identity

/-!
# Nonexpansive maps that operate on a semibounded form

Let `q` be a semibounded form on a dense subspace `D` of a real Hilbert space `H`, let `A` be the
operator it represents, and let `S t = e^{-tA}` be a strongly continuous semigroup with generator
`-A`. A map `φ : H → H` *operates* on `q` if it maps `D` into itself without increasing the form,
`q(φ u, φ u) ≤ q(u, u)`. If moreover `φ` is nonexpansive, `‖φ u - φ v‖ ≤ ‖u - v‖`, then the
semigroup preserves the fixed points of `φ`: `φ x = x` implies `φ (S t x) = S t x`
(`TauCeti.SemiboundedForm.apply_semigroup_eq_self`).

For the nearest point projection onto a closed convex set `C`, whose fixed points are the points of
`C`, this is a criterion for `C` to be invariant under the semigroup. On `L²`, with `φ` the
composition with a contraction of the line, it is the principle behind the Beurling–Deny criteria
for the positivity and the sub-Markov property of a semigroup.

The proof is variational. For large `α`, the vector `v = α (α + A)⁻¹ x` is the only minimizer of
`w ↦ q(w, w) + α ‖w - x‖²` on `D`
(`TauCeti.SemiboundedForm.eq_of_re_form_self_add_mul_norm_sub_sq_le`). If `φ x = x` then `φ v` does
no worse than `v`, so `φ v = v`. The exponential formula
`S t x = lim ((n / t) (n / t + A)⁻¹) ^ n x` transfers this from the resolvent to the semigroup.

## Main statements

* `TauCeti.SemiboundedForm.eq_of_re_form_self_add_mul_norm_sub_sq_le`: uniqueness of the minimizer
  of `w ↦ q(w, w) + α ‖w - x‖²`.
* `TauCeti.SemiboundedForm.apply_semigroup_eq_self`: the semigroup of `q` preserves the fixed
  points of the nonexpansive maps that operate on `q`.

## References

* E. M. Ouhabaz, *Analysis of Heat Equations on Domains*, London Mathematical Society Monographs 31,
  Princeton University Press, 2005: §2.1 (invariance of closed convex sets).
* M. Fukushima, Y. Oshima and M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*,
  2nd ed., de Gruyter, 2011: Theorem 1.4.1.
* D. Chafaï, *MarkovDiffusionOperators*, a Lean formalization of Bakry–Gentil–Ledoux,
  [github.com/djalilchafai/MarkovDiffusionOperators](https://github.com/djalilchafai/MarkovDiffusionOperators)
  (Apache-2.0), whose file `BGL/Analysis/Hilbert/BeurlingDeny.lean` proves a related invariance
  principle for closed cones by comparison in the resolvent equation.
-/

public section

open Filter RCLike Set Topology
open TauCeti.Semigroups
open scoped InnerProductSpace NNReal

namespace TauCeti.SemiboundedForm

/-- **Uniqueness of the minimizer of `w ↦ q(w, w) + α ‖w - x‖²`.** Let `α` be an admissible shift
of `q`, and let `v` solve `q(v, y) = α ⟪x - v, y⟫` for every `y` in the form domain, that is
`v = α (α + A)⁻¹ x` for the operator `A` represented by `q`. A vector `w` of the form domain at
which the functional is at most its value at `v` is equal to `v`. -/
theorem eq_of_re_form_self_add_mul_norm_sub_sq_le {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {q : SemiboundedForm 𝕜 H} {α : ℝ} (hα : q.IsAdmissibleShift α)
    {x : H} {v w : q.domain}
    (hv : ∀ y : q.domain, q.form v y = α * ⟪x - (v : H), (y : H)⟫_𝕜)
    (hw : re (q.form w w) + α * ‖(w : H) - x‖ ^ 2 ≤ re (q.form v v) + α * ‖(v : H) - x‖ ^ 2) :
    w = v := by
  obtain ⟨d, rfl⟩ : ∃ d, w = v + d := ⟨w - v, by abel⟩
  -- Expand both terms about `v`: the linear parts cancel by the equation for `v`, and what remains
  -- is the squared form norm of `d`.
  have hform : re (q.form (v + d) (v + d)) =
      re (q.form v v) + 2 * (α * re ⟪x - (v : H), (d : H)⟫_𝕜) + re (q.form d d) := by
    have hsymm : re (q.form d v) = re (q.form v d) := by
      rw [q.form_apply_eq_star d v, star_def, conj_re]
    simp only [map_add, LinearMap.add_apply, hsymm]
    rw [hv d, re_ofReal_mul]
    ring
  have hnorm : ‖((v + d : q.domain) : H) - x‖ ^ 2 =
      ‖(v : H) - x‖ ^ 2 - 2 * re ⟪x - (v : H), (d : H)⟫_𝕜 + ‖(d : H)‖ ^ 2 := by
    rw [Submodule.coe_add, add_sub_right_comm, @norm_add_sq 𝕜, ← neg_sub x (v : H), inner_neg_left,
      map_neg]
    ring
  have hd : ‖q.toFormSpace hα d‖ ^ 2 ≤ 0 := by
    rw [norm_toFormSpace_sq]
    rw [hform, hnorm] at hw
    linarith
  have hd0 : q.toFormSpace hα d = 0 := by simpa using hd
  rw [(q.toFormSpace hα).map_eq_zero_iff.1 hd0, add_zero]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **The semigroup of a form preserves the fixed points of the nonexpansive maps operating on the
form.** Let `S` be a strongly continuous semigroup whose generator is minus the operator
represented by the semibounded form `q`, and let `φ` be a nonexpansive map that maps the form
domain into itself with `q (φ u) (φ u) ≤ q u u`. If `φ x = x`, then `φ (S t x) = S t x` for every
`t`. -/
theorem apply_semigroup_eq_self {q : SemiboundedForm ℝ H} {hd : Dense (q.domain : Set H)}
    {S : StronglyContinuousSemigroup H} (hS : S.generator = -q.operator hd) {φ : H → H}
    (hφ : LipschitzWith 1 φ)
    (hφq : ∀ u : q.domain, ∃ hu : φ u ∈ q.domain, q.form ⟨φ u, hu⟩ ⟨φ u, hu⟩ ≤ q.form u u)
    {x : H} (hx : φ x = x) (t : ℝ≥0) : φ (S t x) = S t x := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  obtain ⟨γ, hγ⟩ := q.exists_isLowerBound
  refine S.mapsTo_of_eventually_mapsTo_smul_resolvent (C := {x | φ x = x})
    (isClosed_eq hφ.continuous continuous_id) ?_ t hx
  filter_upwards [eventually_gt_atTop ω, eventually_gt_atTop (-γ), eventually_ge_atTop 0]
    with α hωα hγα hα0 x (hx : φ x = x)
  -- `v = α (α + A)⁻¹ x` lies in the form domain and solves `q v y = α ⟪x - v, y⟫`.
  have hgraph := (LinearPMap.isResolventAt_iff_forall_mem_graph.1
    (LinearPMap.isResolventAt_resolvent (S.mem_continuousResolventSet_generator hb hωα))).1 x
  have hA : (S.generator.resolvent α x, x - α • S.generator.resolvent α x) ∈
      (q.operator hd).graph := by
    rw [← neg_neg (q.operator hd), ← hS, LinearPMap.neg_graph]
    exact Submodule.mem_map.2 ⟨_, hgraph, by simp⟩
  obtain ⟨v, hv, hvy⟩ := (q.mem_graph_operator_iff hd).1 (Submodule.smul_mem _ α hA)
  obtain ⟨hmem, hle⟩ := hφq v
  have hdist : ‖φ v - x‖ ≤ ‖(v : H) - x‖ := by
    simpa only [hx, one_mul, NNReal.coe_one] using hφ.norm_sub_le v x
  have h : (⟨φ v, hmem⟩ : q.domain) = v :=
    eq_of_re_form_self_add_mul_norm_sub_sq_le (q.isAdmissibleShift_iff.2 ⟨γ, hγ, hγα⟩) (x := x)
      (fun y ↦ by simpa [hv, real_inner_smul_left] using hvy y)
      (add_le_add (by simpa using hle) (by gcongr))
  simpa only [mem_ofPred_eq, smul_apply, ← hv] using congrArg Subtype.val h

end TauCeti.SemiboundedForm
