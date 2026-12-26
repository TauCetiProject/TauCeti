/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Tree.Plane.DyckWord
import TauCeti.Probability.BrownianMotion.Excursion.PlaneTree
import TauCeti.Probability.GaltonWatson.ConditionedTree

/-!
# Examples: the contour of a conditioned tree with geometric offspring

The Bienaymé–Galton–Watson tree with geometric offspring of any parameter `0 < q < 1`, conditioned
to have `n + 1` vertices, is a uniform plane tree, so the limits of its contour do not depend on
`q`.
-/

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.PlaneTree TauCeti.Probability
open scoped Topology unitInterval

/-- At half of the time, the local limit of the contour is the density `(8 √2 / √π) x² exp (-2x²)`
of the normalized excursion at time `1 / 2`. For trees with `2 n + 1` vertices this is the time
`2 n`, and the height is even. -/
example {q : I} (hq : q ≠ 0) (hq' : q ≠ 1) {y : ℕ → ℕ} {x : ℝ}
    (hy : Tendsto (fun n ↦ ((2 * y n : ℕ) : ℝ) / √(2 * (2 * n : ℕ))) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ ↦ √(2 * (2 * n : ℕ)) / 2 *
        ((geometricMeasure q).sizeConditionedLaw (2 * n + 1)).real
          {T | T.contour.getD (2 * n) 0 = 2 * y n}) atTop
      (𝓝 (8 * √2 / √Real.pi * x ^ 2 * Real.exp (-2 * x ^ 2))) := by
  have hk : Tendsto (fun n : ℕ ↦ ((2 * n : ℕ) : ℝ) / (2 * (2 * n : ℕ))) atTop (𝓝 (1 / 2)) :=
    tendsto_const_nhds.congr' <| (eventually_gt_atTop 0).mono fun n hn ↦ by
      have : (0 : ℝ) < (2 * n : ℕ) := by positivity
      field_simp
  have hlim := tendsto_pow_mul_uniformOn_real_contour_getD_eq (p := 0) (n := fun n ↦ 2 * n)
    (tendsto_id.const_mul_atTop' two_pos) (k := fun n _ ↦ 2 * n) (y := fun n _ ↦ 2 * y n)
    (t := fun _ ↦ 1 / 2) (x := fun _ ↦ x) (Subsingleton.strictMono (α := Fin 1) _) (by norm_num)
    (by norm_num) (fun _ ↦ hk) (fun _ ↦ hy) (.of_forall fun n _ ↦ ⟨n + y n, by ring⟩)
  rw [excursionDensity_half] at hlim
  simpa [sizeConditionedLaw_geometric_eq_uniformOn hq hq'] using hlim

/-- The parity condition of the local limit is needed: at the time `2 n` the contour is at no odd
height, whatever the point `x` to which the rescaled heights tend. -/
example (n y : ℕ) : (uniformOn {T : PlaneTree Unit | T.size = 2 * n + 1}).real
    {T | T.contour.getD (2 * n) 0 = 2 * y + 1} = 0 := by
  refine measureReal_eq_zero_iff (by finiteness) |>.2 (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [ae_size_eq_uniformOn (2 * n + 1)] with T hT (h : T.contour.getD (2 * n) 0 = _)
  have := T.contour_getD_mod_two (i := 2 * n) (by omega)
  omega

/-- A limit in distribution of the rescaled contour functions is a normalized excursion, for every
parameter of the geometric offspring law. -/
example {q : I} (hq : q ≠ 0) (hq' : q ≠ 1) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {Ω' : Type*} [MeasurableSpace Ω']
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {T : ∀ n, Ω n → PlaneTree Unit}
    (hT : ∀ n, HasLaw (T n) ((geometricMeasure q).sizeConditionedLaw (n + 1)) (μ n))
    {e : Ω' → C(I, ℝ)}
    (he : TendstoInDistribution (fun (n : ℕ) ω ↦ (√(2 * n))⁻¹ • (T n ω).contourFunction) atTop e
      μ μ') :
    IsNormalizedExcursion e μ' :=
  isNormalizedExcursion_of_tendstoInDistribution_contourFunction
    (fun n ↦ sizeConditionedLaw_geometric_eq_uniformOn hq hq' _ ▸ hT n) tendsto_id he
