/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Topology
import TauCeti.Analysis.Calculus.IteratedFDeriv.Parametric

/-!
# Continuity of the symbols of multiplication operators

For a smooth function `f` on `ℝⁿ`, the symbol `ofSpatial f` of multiplication by `f`
(`TauCeti.Symbol.ofSpatial`) has order `0` and does not depend on the frequency. Its seminorm
`p_{K,α,β}` vanishes when it involves a frequency derivative, and is otherwise the supremum of
`‖∂^α f‖` on the compact set `K`; in either case it is at most any bound of `‖∂^α f‖` on `K`
(`TauCeti.Symbol.seminorm_ofSpatial_le`). So a family of smooth functions `f y` whose derivatives
`∂^α (f y) (x)` are jointly continuous in the parameter `y` and the position `x` has symbols
`ofSpatial (f y)` depending continuously on `y`
(`TauCeti.Symbol.continuous_ofSpatial`): on a compact set of positions, the derivatives of `f y`
converge uniformly to those of `f y₀` as `y → y₀` (`IsCompact.mem_uniformity_of_prod`). This
applies in particular to families that are jointly smooth in a parameter of a real normed space and
the position (`TauCeti.Symbol.continuous_ofSpatial_of_contDiff`), such as the readings in a chart
of a smooth family of functions on a manifold.

## Main results

* `TauCeti.Symbol.seminorm_ofSpatial_le`: the seminorms of `ofSpatial f` are bounded by the
  derivatives of `f` on the compact set.
* `TauCeti.Symbol.continuous_ofSpatial`: continuity of `y ↦ ofSpatial (f y)` for jointly
  continuous derivatives.
* `TauCeti.Symbol.continuous_ofSpatial_of_contDiff`: continuity of `p ↦ ofSpatial (f p)` for a
  jointly smooth family.
-/

public section

noncomputable section

open TopologicalSpace (Compacts)
open scoped ContDiff Topology

namespace TauCeti

namespace Symbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- The seminorm `p_{K,α,β}` of the symbol `ofSpatial f` of multiplication by `f` is at most any
bound `C ≥ 0` of the derivative `∂^α f` on `K`. For `β ≠ []` this holds because the frequency
derivatives of `ofSpatial f` vanish. -/
theorem seminorm_ofSpatial_le (f : CoordinateSpace n → V →L[ℂ] W) (hf : ContDiff ℝ ∞ f)
    (K : Compacts (CoordinateSpace n)) (α β : List (Fin n)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ K, ‖coordinateDeriv α f x‖ ≤ C) :
    Symbol.seminorm K α β (ofSpatial f hf) ≤ C := by
  refine seminorm_le_bound K α β _ hC fun x hx ξ ↦ ?_
  rw [coefficient_ofSpatial_eq]
  rcases eq_or_ne β [] with rfl | hβ
  · simpa [mixedDeriv_nil_comp_fst] using h x hx
  · rw [mixedDeriv_comp_fst f α hβ, norm_zero]
    exact mul_nonneg hC (rpow_weight_pos ξ _).le

/-- **Continuity of the symbols of multiplication operators.** Let `f y`, for `y` in a topological
space, be smooth functions on `ℝⁿ` whose derivatives `∂^α (f y) (x)` depend jointly continuously on
`(y, x)`. Then the symbols `ofSpatial (f y)` of multiplication by `f y` depend continuously on `y`:
on a compact set the derivatives of `f y` converge uniformly to those of `f y₀`. -/
theorem continuous_ofSpatial {X : Type*} [TopologicalSpace X]
    {f : X → CoordinateSpace n → V →L[ℂ] W} (hf : ∀ y, ContDiff ℝ ∞ (f y))
    (hcont : ∀ α : List (Fin n),
      Continuous fun q : X × CoordinateSpace n ↦ coordinateDeriv α (f q.1) q.2) :
    Continuous fun y ↦ ofSpatial (f y) (hf y) := by
  refine continuous_iff_continuousAt.2 fun y₀ ↦ ?_
  rw [ContinuousAt, withSeminorms.tendsto_nhds _ _]
  rintro ⟨K, α, β⟩ ε hε
  -- On `K` the derivatives `∂^α (f y)` are uniformly `ε / 2`-close to `∂^α (f y₀)` near `y₀`.
  obtain ⟨v, hv, hvK⟩ := K.isCompact.mem_uniformity_of_prod
    (f := fun y x ↦ coordinateDeriv α (f y) x) (s := Set.univ) (hcont α).continuousOn
    (Set.mem_univ y₀) (Metric.dist_mem_uniformity (half_pos hε))
  rw [nhdsWithin_univ] at hv
  filter_upwards [hv] with y hy
  rw [seminormFamily_apply, ← ofSpatial_sub]
  refine (seminorm_ofSpatial_le _ _ K α β (half_pos hε).le fun x hx ↦ ?_).trans_lt
    (half_lt_self hε)
  -- `ContDiff.neg` is stated for `fun x ↦ -f y₀ x`, which is `-f y₀` by definition of `Pi.neg`.
  have hneg : ContDiff ℝ α.length (-f y₀) := (hf y₀).neg.of_le (by simp)
  have hsub : coordinateDeriv α (f y - f y₀) = coordinateDeriv α (f y) - coordinateDeriv α (f y₀) :=
    by rw [sub_eq_add_neg, coordinateDeriv_add α ((hf y).of_le (by simp)) hneg,
      coordinateDeriv_neg, ← sub_eq_add_neg]
  rw [hsub, Pi.sub_apply, ← dist_eq_norm]
  exact (hvK y hy x hx).le

/-- **Continuity of the symbols of smooth families of multiplication operators.** If `f` is jointly
smooth in the parameter, taken in a real normed space, and the position, then the symbols
`ofSpatial (f p)` of multiplication by `f p` depend continuously on `p`. -/
theorem continuous_ofSpatial_of_contDiff {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → CoordinateSpace n → V →L[ℂ] W}
    (hf : ContDiff ℝ ∞ fun q : P × CoordinateSpace n ↦ f q.1 q.2) :
    Continuous fun p ↦ ofSpatial (f p) (hf.comp (contDiff_const.prodMk contDiff_id)) := by
  refine continuous_ofSpatial _ fun α ↦ ?_
  -- `∂^α (f p) x` is the iterated derivative of `f p` at `x` on basis vectors, which is jointly
  -- continuous in `(p, x)`.
  have h : Continuous fun q : P × CoordinateSpace n ↦ iteratedFDeriv ℝ α.length (f q.1) q.2 :=
    continuous_iff_continuousAt.2 fun q ↦
      (hf.contDiffAt.iteratedFDeriv_snd (f := f) (m := 0) (by simp)).continuousAt
  refine ((continuous_eval_const fun i ↦ EuclideanSpace.single (α.get i) 1).comp h).congr
    fun q ↦ ?_
  exact (coordinateDeriv_eq_iteratedFDeriv α
    ((hf.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)) q.2).symm

end Symbol

end TauCeti
