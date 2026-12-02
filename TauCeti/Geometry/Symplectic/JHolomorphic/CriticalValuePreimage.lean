/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.CriticalPoint
public import TauCeti.Geometry.Symplectic.JHolomorphic.RiemannSurface

/-!
# Computing the preimage of the critical values of a curve

For a map `u : S → N` from a Riemann surface, the factorization of a closed pseudoholomorphic
curve through a simple one is built off the finite set `B = u⁻¹(u(Crit u))`
(`TauCeti.criticalValuePreimage`), the full preimage of the critical values rather than the
critical set `Crit u` alone. This file computes `B` in two situations.

* **Composition with an immersion.** If `ι : N → N'` is injective on the image of `u` and has
  injective differential there, as for the inclusion of an embedded line, then `ι ∘ u` has the
  same critical points as `u` and the same fibres, hence the same set `B`
  (`TauCeti.criticalValuePreimage_comp`).
* **Polynomial maps of the Riemann sphere.** For a polynomial `p` of degree at least `2`, the
  critical points of its extension to the Riemann sphere are `∞` and the roots of `p'`
  (`TauCeti.RiemannSurface.setOf_mfderiv_real_onePointMap_eval_eq_zero`), so `B` consists of `∞`
  and of the finite points `z` with `p(z) = p(c)` for some root `c` of `p'`
  (`TauCeti.criticalValuePreimage_onePointMap_eval`). Such a `z` need not be critical itself: for
  `p = X² (X - 1)` the point `1` has the critical value `p(0) = 0` but `p'(1) = 1`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., American
  Mathematical Society Colloquium Publications 52, 2012, Proposition 2.5.1 and its proof.
-/

public section

open Function OnePoint Polynomial Set

open scoped Manifold

namespace TauCeti

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  {E' H' N' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N'] [ChartedSpace H' N']
  {u : S → N}

/-- **The preimage of the critical values is unchanged by an immersion.** If `ι` is injective on
the image of `u`, and differentiable with injective differential at the points of that image, then
`ι ∘ u` has the same preimage `B = u⁻¹(u(Crit u))` of its critical values as `u`. -/
theorem criticalValuePreimage_comp {ι : N → N'} (hι : InjOn ι (range u))
    (hιd : ∀ x, MDifferentiableAt I I' ι (u x)) (hι' : ∀ x, Injective (mfderiv I I' ι (u x)))
    (hu : MDifferentiable 𝓘(ℝ, ℂ) I u) :
    criticalValuePreimage I' (ι ∘ u) = criticalValuePreimage I u := by
  -- By the chain rule, `ι ∘ u` and `u` have the same critical points.
  have hcrit (x : S) : mfderiv 𝓘(ℝ, ℂ) I' (ι ∘ u) x = 0 ↔ mfderiv 𝓘(ℝ, ℂ) I u x = 0 := by
    rw [mfderiv_comp x (hιd x) (hu x)]
    refine ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ hι' x ?_, fun h ↦ ?_⟩
    · simpa using congr($h v)
    · rw [h, ContinuousLinearMap.comp_zero]
  ext z
  simp only [mem_criticalValuePreimage, hcrit, comp_apply]
  exact exists_congr fun x ↦ and_congr_right fun _ ↦ hι.eq_iff (mem_range_self x) (mem_range_self z)

/-- **The preimage of the critical values of a polynomial map of the Riemann sphere.** For a
polynomial `p` of degree at least `2`, the set `B = u⁻¹(u(Crit u))` of its extension `u` to the
Riemann sphere consists of `∞` and of the finite points `z` with `p(z) = p(c)` for some root `c`
of the derivative `p'`. -/
theorem criticalValuePreimage_onePointMap_eval {p : ℂ[X]} (hp : 1 < p.natDegree) :
    criticalValuePreimage 𝓘(ℝ, ℂ) (OnePoint.map fun z : ℂ ↦ p.eval z) =
      insert ∞ (((↑) : ℂ → OnePoint ℂ) ''
        {z | ∃ c, p.derivative.IsRoot c ∧ p.eval c = p.eval z}) := by
  have hp0 : 0 < p.natDegree := zero_lt_one.trans hp
  ext x
  rw [mem_criticalValuePreimage]
  induction x using OnePoint.rec with
  | infty =>
    simp only [mem_insert_iff, true_or, iff_true]
    exact ⟨∞, (RiemannSurface.mfderiv_real_onePointMap_eval_infty_eq_zero_iff hp0).2 hp, rfl⟩
  | coe z =>
    rw [mem_insert_iff, or_iff_right (coe_ne_infty z), coe_injective.mem_set_image]
    constructor
    · rintro ⟨y, hy, hyz⟩
      induction y using OnePoint.rec with
      | infty => simp at hyz
      | coe c =>
        exact ⟨c, (RiemannSurface.mfderiv_real_onePointMap_eval_coe_eq_zero_iff hp0).1 hy,
          by simpa using hyz⟩
    · rintro ⟨c, hc, hcz⟩
      exact ⟨c, (RiemannSurface.mfderiv_real_onePointMap_eval_coe_eq_zero_iff hp0).2 hc,
        by simp [hcz]⟩

end TauCeti
