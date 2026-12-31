/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
public import TauCeti.Analysis.Semigroups.GrowthBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Eigenvalues of the generator bound the growth of a semigroup from below

Let `A` be the generator of a strongly continuous semigroup `S` on a real Banach space. A complex
eigenvalue `a + b i` of `A`, with eigenvector `p + i q` in the complexification, is a pair of
vectors `p`, `q` with `A p = a p - b q` and `A q = b p + a q`. The span of `p` and `q` is invariant,
and `S` acts on it by the rotation of angle `b t` scaled by `exp (a t)`. So the norm of `S t` is at
least of the order `exp (a t)`, and no growth bound `‖S t‖ ≤ M exp (ω t)` can have `ω < a`.

Stating this for a pair of real vectors avoids the complexification of the semigroup. A real
eigenvalue is the case `b = 0`, `q = 0`.

## Main results

* `TauCeti.Semigroups.StronglyContinuousSemigroup.exp_smul_cos_smul_add_sin_smul_eq`: the action of
  `S` on such a pair, solved for `p`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.HasGrowthBound.le_of_mem_graph_generator`: the
  real part of an eigenvalue is at most the rate of every growth bound.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Chapter IV, §§2–3.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {S : StronglyContinuousSemigroup X} {a b : ℝ} {p q : X}

/-- Let the generator send `p` to `a p - b q` and `q` to `b p + a q`, so that `p + i q` is an
eigenvector for `a + b i`. Then `p = exp (-a t) (cos (b t) S t p + sin (b t) S t q)` for `t ≥ 0`. -/
theorem exp_smul_cos_smul_add_sin_smul_eq (hp : (p, a • p - b • q) ∈ S.generator.graph)
    (hq : (q, b • p + a • q) ∈ S.generator.graph) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-(a * t)) • (Real.cos (b * t) • S.realOperator t p +
      Real.sin (b * t) • S.realOperator t q) = p := by
  have horb {x y : X} (hxy : (x, y) ∈ S.generator.graph) {s : ℝ} (hs : 0 ≤ s) :
      HasDerivWithinAt (fun r ↦ S.realOperator r x) (S.realOperator s y) (Ici s) s := by
    obtain ⟨⟨x, hx⟩, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 hxy
    rw [S.generator_domain] at hx
    exact S.realOperator_hasDerivWithinAt_map_generator ⟨x, hx⟩ hs
  have hcont (x : X) : ContinuousOn (fun r ↦ S.realOperator r x) (Icc 0 t) :=
    S.continuousOn_realOperator_apply continuousOn_id continuousOn_const
  have h := constant_of_has_deriv_right_zero (a := 0) (b := t)
    (f := fun s ↦ Real.exp (-(a * s)) • (Real.cos (b * s) • S.realOperator s p +
      Real.sin (b * s) • S.realOperator s q)) ?_ (fun s hs ↦ ?_) t (right_mem_Icc.2 ht)
  · simpa [S.realOperator_zero_apply] using h
  · have := hcont p
    have := hcont q
    fun_prop
  · have he : HasDerivAt (fun s ↦ Real.exp (-(a * s))) (Real.exp (-(a * s)) * -a) s := by
      simpa using ((hasDerivAt_id s).const_mul a).neg.exp
    have hc : HasDerivAt (fun s ↦ Real.cos (b * s)) (-Real.sin (b * s) * b) s := by
      simpa using ((hasDerivAt_id s).const_mul b).cos
    have hsin : HasDerivAt (fun s ↦ Real.sin (b * s)) (Real.cos (b * s) * b) s := by
      simpa using ((hasDerivAt_id s).const_mul b).sin
    refine (he.hasDerivWithinAt.smul ((hc.hasDerivWithinAt.smul (horb hp hs.1)).add
      (hsin.hasDerivWithinAt.smul (horb hq hs.1)))).congr_deriv ?_
    simp only [_root_.map_add, map_sub, map_smul, Pi.add_apply, Pi.smul_apply']
    module

/-- **The real part of an eigenvalue of the generator is at most the rate of every growth bound.**
Let the generator send `p ≠ 0` to `a p - b q` and `q` to `b p + a q`, so that `p + i q` is an
eigenvector for `a + b i`. If `‖S t‖ ≤ M exp (ω t)` for all `t ≥ 0`, then `a ≤ ω`. -/
theorem HasGrowthBound.le_of_mem_graph_generator {ω M : ℝ} (hb : S.HasGrowthBound ω M)
    (hp : (p, a • p - b • q) ∈ S.generator.graph) (hq : (q, b • p + a • q) ∈ S.generator.graph)
    (hp0 : p ≠ 0) : a ≤ ω := by
  by_contra! h
  have hle (t : ℝ) (ht : 0 ≤ t) : ‖p‖ ≤ M * (‖p‖ + ‖q‖) * Real.exp ((ω - a) * t) := by
    have hS (x : X) : ‖S.realOperator t x‖ ≤ M * Real.exp (ω * t) * ‖x‖ :=
      (S.realOperator t).le_of_opNorm_le (hb.bound t ht) x
    have hrot : ‖Real.cos (b * t) • S.realOperator t p + Real.sin (b * t) • S.realOperator t q‖ ≤
        ‖S.realOperator t p‖ + ‖S.realOperator t q‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul]
      · exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
      · exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
    calc ‖p‖ = Real.exp (-(a * t)) * ‖Real.cos (b * t) • S.realOperator t p +
            Real.sin (b * t) • S.realOperator t q‖ := by
          conv_lhs => rw [← exp_smul_cos_smul_add_sin_smul_eq hp hq ht]
          rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
      _ ≤ Real.exp (-(a * t)) * (M * Real.exp (ω * t) * ‖p‖ + M * Real.exp (ω * t) * ‖q‖) := by
          gcongr
          exact hrot.trans (add_le_add (hS p) (hS q))
      _ = M * (‖p‖ + ‖q‖) * Real.exp ((ω - a) * t) := by
          rw [show (ω - a) * t = -(a * t) + ω * t by ring, Real.exp_add]
          ring
  have hlim : Tendsto (fun t ↦ M * (‖p‖ + ‖q‖) * Real.exp ((ω - a) * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (sub_neg.2 h))).const_mul (M * (‖p‖ + ‖q‖))
  exact hp0 (norm_le_zero_iff.1 (ge_of_tendsto hlim ((eventually_ge_atTop 0).mono hle)))

end TauCeti.Semigroups.StronglyContinuousSemigroup
