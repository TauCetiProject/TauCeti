/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovDiffusion.Semigroup
import TauCeti.Algebra.Order.Group.Lattice
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.Nonexpansive
import TauCeti.Probability.MarkovDiffusion.NormalContraction

/-!
# The semigroup of a diffusion triple is sub-Markov

Let `P_t = e^{tL}` be the semigroup on `L²(μ)` of a diffusion triple `(E, μ, Γ)`
(`TauCeti.DiffusionTriple.semigroup`). This file proves that `P_t` is **positivity preserving**,
`u ≥ 0` implies `P_t u ≥ 0`, and **sub-Markov**, `0 ≤ u ≤ 1` implies `0 ≤ P_t u ≤ 1`, where the
inequalities hold almost everywhere. More precisely, `P_t` preserves every upper bound `b ≥ 0`:
`u ≤ b` implies `P_t u ≤ b` (`TauCeti.DiffusionTriple.ae_semigroup_le`). Consequently
`|u| ≤ b` implies `|P_t u| ≤ b`, so `P_t` is a contraction for the `L^∞` norm on `L² ∩ L^∞`.

The constant `1` is not in `L²(μ)` when `μ` is infinite, and `P_t` need not be conservative: the
upper bound may be strict. For instance, on the interval `(0, 1)` with test functions compactly
supported in `(0, 1)`, `P_t` is the heat semigroup with Dirichlet boundary conditions, which loses
mass at the boundary.

The proof applies the principle that a semigroup preserves the fixed points of the nonexpansive maps
operating on its form (`TauCeti.SemiboundedForm.apply_semigroup_eq_self`) to the maps `u ↦ g ∘ u`
with `g` a normal contraction, which operate on the Dirichlet form
(`TauCeti.DiffusionTriple.closedDirichletForm_form_compLp_self_le`). So `P_t u` is fixed by every
normal contraction that fixes `u` (`TauCeti.DiffusionTriple.compLp_semigroup_eq_self`), and
`g r = min r b` gives the upper bound.

## Main statements

* `TauCeti.DiffusionTriple.compLp_semigroup_eq_self`: normal contractions that fix `u` fix `P_t u`.
* `TauCeti.DiffusionTriple.ae_semigroup_le`: `u ≤ b` implies `P_t u ≤ b`, for `b ≥ 0`.
* `TauCeti.DiffusionTriple.semigroup_nonneg`, `TauCeti.DiffusionTriple.semigroup_mono`,
  `TauCeti.DiffusionTriple.abs_semigroup_le`: `P_t` is positivity preserving, hence monotone, and
  `|P_t u| ≤ P_t |u|`.
* `TauCeti.DiffusionTriple.ae_semigroup_mem_Icc`: `P_t` preserves the intervals `[a, b]` with
  `a ≤ 0 ≤ b`. For `[0, 1]` this is the sub-Markov property.
* `TauCeti.DiffusionTriple.ae_abs_semigroup_le`, `TauCeti.DiffusionTriple.eLpNorm_top_semigroup_le`:
  `|u| ≤ b` implies `|P_t u| ≤ b`, so `P_t` is a contraction for the `L^∞` norm.

## References

* D. Bakry, I. Gentil and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Grundlehren der mathematischen Wissenschaften 348, Springer, 2014: §1.7 and §3.1.
* M. Fukushima, Y. Oshima and M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*,
  2nd ed., de Gruyter, 2011: Theorem 1.4.1.
* E. B. Davies, *Heat Kernels and Spectral Theory*, Cambridge Tracts in Mathematics 92, Cambridge
  University Press, 1989: Theorems 1.3.2 and 1.3.3.
* D. Chafaï, *MarkovDiffusionOperators*, a Lean formalization of Bakry–Gentil–Ledoux,
  [github.com/djalilchafai/MarkovDiffusionOperators](https://github.com/djalilchafai/MarkovDiffusionOperators)
  (Apache-2.0), whose file `BGL/Semigroup/Markov.lean` proves positivity and the sub-Markov property
  by a related argument, comparison in the resolvent equation.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace TauCeti.DiffusionTriple

variable {E : Type*} [MeasurableSpace E] {T : DiffusionTriple E} {u : Lp ℝ 2 T.μ} {b : ℝ}

/-- **Normal contractions that fix `u` fix `P_t u`.** If `g` is `1`-Lipschitz with `g 0 = 0` and
`g ∘ u = u`, then `g ∘ P_t u = P_t u`. -/
theorem compLp_semigroup_eq_self (t : ℝ≥0) {g : ℝ → ℝ} (hg : LipschitzWith 1 g) (hg0 : g 0 = 0)
    (hu : hg.compLp hg0 u = u) : hg.compLp hg0 (T.semigroup t u) = T.semigroup t u :=
  SemiboundedForm.apply_semigroup_eq_self (T.semigroup_generator.trans T.generator_def)
    (hg.lipschitzWith_compLp hg0) (fun v ↦ ⟨compLp_mem_domain_closedDirichletForm hg hg0 v.property,
      by simpa using closedDirichletForm_form_compLp_self_le hg hg0 v⟩) hu t

/-- **The semigroup preserves nonnegative upper bounds**: if `u ≤ b` almost everywhere, with
`b ≥ 0`, then `P_t u ≤ b` almost everywhere. -/
theorem ae_semigroup_le (t : ℝ≥0) (hb : 0 ≤ b) (hu : ∀ᵐ x ∂T.μ, u x ≤ b) :
    ∀ᵐ x ∂T.μ, T.semigroup t u x ≤ b := by
  have hg : LipschitzWith 1 fun r : ℝ ↦ min r b := LipschitzWith.id.min_const b
  have hg0 : min 0 b = 0 := min_eq_left hb
  have hfix : hg.compLp hg0 u = u := Lp.ext <| by
    filter_upwards [hg.coeFn_compLp hg0 u, hu] with x hx hxb
    rw [hx, Function.comp_apply, min_eq_left hxb]
  filter_upwards [hg.coeFn_compLp hg0 (T.semigroup t u)] with x hx
  rw [compLp_semigroup_eq_self t hg hg0 hfix] at hx
  exact min_eq_left_iff.1 hx.symm

/-- The semigroup preserves nonpositive lower bounds: if `b ≤ u` almost everywhere, with `b ≤ 0`,
then `b ≤ P_t u` almost everywhere. -/
theorem ae_le_semigroup (t : ℝ≥0) (hb : b ≤ 0) (hu : ∀ᵐ x ∂T.μ, b ≤ u x) :
    ∀ᵐ x ∂T.μ, b ≤ T.semigroup t u x := by
  have hu' : ∀ᵐ x ∂T.μ, (-u : Lp ℝ 2 T.μ) x ≤ -b := by
    filter_upwards [hu, Lp.coeFn_neg u] with x hx hx'
    rw [hx', Pi.neg_apply]
    exact neg_le_neg hx
  have h := ae_semigroup_le t (neg_nonneg.2 hb) hu'
  rw [map_neg] at h
  filter_upwards [h, Lp.coeFn_neg (T.semigroup t u)] with x hx hx'
  rw [hx', Pi.neg_apply] at hx
  exact neg_le_neg_iff.1 hx

/-- **The semigroup of a diffusion triple is positivity preserving.** -/
theorem semigroup_nonneg (t : ℝ≥0) (hu : 0 ≤ u) : 0 ≤ T.semigroup t u :=
  (Lp.coeFn_nonneg _).1 (ae_le_semigroup t le_rfl ((Lp.coeFn_nonneg _).2 hu))

variable (T) in
/-- The operators `P_t` are monotone. -/
theorem semigroup_mono (t : ℝ≥0) : Monotone (T.semigroup t) :=
  (monotone_iff_map_nonneg (T.semigroup t)).2 fun _ ↦ semigroup_nonneg t

/-- The absolute value of `P_t u` is bounded by the action of `P_t` on `|u|`:
`|P_t u| ≤ P_t |u|`. -/
theorem abs_semigroup_le (t : ℝ≥0) (u : Lp ℝ 2 T.μ) : |T.semigroup t u| ≤ T.semigroup t |u| :=
  abs_apply_le_apply_abs (T.semigroup t) (semigroup_mono T t) u

/-- The semigroup preserves the intervals `[a, b]` with `a ≤ 0 ≤ b`: if `a ≤ u ≤ b` almost
everywhere, then `a ≤ P_t u ≤ b` almost everywhere. For `a = 0` and `b = 1` this is the
**sub-Markov property**: `0 ≤ u ≤ 1` implies `0 ≤ P_t u ≤ 1`. -/
theorem ae_semigroup_mem_Icc (t : ℝ≥0) {a : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hu : ∀ᵐ x ∂T.μ, u x ∈ Set.Icc a b) : ∀ᵐ x ∂T.μ, T.semigroup t u x ∈ Set.Icc a b :=
  (ae_le_semigroup t ha (hu.mono fun _ hx ↦ hx.1)).and
    (ae_semigroup_le t hb (hu.mono fun _ hx ↦ hx.2))

/-- The semigroup preserves bounds on the absolute value: if `|u| ≤ b` almost everywhere, then
`|P_t u| ≤ b` almost everywhere. -/
theorem ae_abs_semigroup_le (t : ℝ≥0) (hu : ∀ᵐ x ∂T.μ, |u x| ≤ b) :
    ∀ᵐ x ∂T.μ, |T.semigroup t u x| ≤ b := by
  rcases le_or_gt 0 b with hb | hb
  · simp only [abs_le] at hu ⊢
    exact ae_semigroup_mem_Icc t (neg_nonpos.2 hb) hb hu
  · -- For `b < 0` the hypothesis fails at every point, so `μ = 0`.
    filter_upwards [hu] with x hx using absurd ((abs_nonneg _).trans hx) hb.not_ge

/-- **The semigroup is a contraction for the `L^∞` norm** on `L²(μ) ∩ L^∞(μ)`. -/
theorem eLpNorm_top_semigroup_le (t : ℝ≥0) (u : Lp ℝ 2 T.μ) :
    eLpNorm (T.semigroup t u) ∞ T.μ ≤ eLpNorm u ∞ T.μ := by
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _),
    eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  rcases eq_or_ne (eLpNormEssSup u T.μ) ∞ with h | h
  · rw [h]
    exact le_top
  rw [← ENNReal.ofReal_toReal h]
  refine eLpNormEssSup_le_of_ae_bound (ae_abs_semigroup_le t ?_)
  filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := T.μ)] with x hx
  simpa using ENNReal.toReal_mono h hx

end TauCeti.DiffusionTriple
