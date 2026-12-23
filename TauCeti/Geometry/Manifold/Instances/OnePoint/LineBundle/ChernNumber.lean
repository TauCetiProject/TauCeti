/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.LineBundle
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.Section.Degree

/-!
# The first Chern number of `𝒪(k)` on the Riemann sphere

For `k ≥ 0`, the line bundle `𝒪(k)` on the Riemann sphere `OnePoint ℂ`
(`OnePoint.twistCore k`) has first Chern number `k`: its first Chern class evaluates to `k` on the
fundamental class of the sphere for its complex orientation
(`OnePoint.evalFundamentalClass_firstChernClass_twistCore`). The section `zᵏ`
(`OnePoint.monomialSection k k`) has a single zero, at `0`, where it is the `k`-th power of the
affine coordinate, and is `1` at `∞` in the inverted frame; so the zero count of
`TauCeti.evalFundamentalClass_firstChernClass_eq_sum_of_eventuallyEq_pow_mul` gives `k`.

In particular `𝒪(1)` has first Chern number `1`. This is the degree with which a bundle
identified with `𝒪(1)`, such as the normal bundle of a line of the complex projective plane,
enters the Riemann–Roch formula and the zero count of Cauchy–Riemann operators.

## Main results

* `OnePoint.evalFundamentalClass_firstChernClass_twistCore`: `c₁(𝒪(k))[ℙ¹] = k` for `k ≥ 0`.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81,
  Springer, 1981, §16 and §29.
-/

public noncomputable section

open Bundle Set Filter Topology
open scoped Manifold ContDiff

namespace OnePoint

/-- **The first Chern number of `𝒪(k)`.** For `k ≥ 0`, the first Chern class of the line bundle
`𝒪(k)` on the Riemann sphere evaluates to `k` on its fundamental class, for the complex
orientation. -/
theorem evalFundamentalClass_firstChernClass_twistCore (k : ℕ) :
    ((TauCeti.complexHomologicalOrientation (OnePoint ℂ)).evalFundamentalClass
      Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id _)
      (TauCeti.firstChernClass ℂ (twistCore (𝕜 := ℂ) (k : ℤ)).Fiber)).down = k := by
  -- The section `zᵏ` of `𝒪(k)`.
  let s : ∀ x, (twistCore (𝕜 := ℂ) (k : ℤ)).Fiber x := monomialSection k k
  have hs : Continuous fun x ↦ TotalSpace.mk' ℂ x (s x) :=
    (contMDiff_monomialSection (𝕜 := ℂ) (le_refl k)).continuous
  -- It vanishes at most at `0`.
  have hZ0 : {x | s x = 0} ⊆ {((0 : ℂ) : OnePoint ℂ)} := by
    intro x hx
    induction x using OnePoint.rec with
    | infty =>
      have h : monomialSection k k (∞ : OnePoint ℂ) = 0 := hx
      rw [monomialSection_infty, ite_eq_left rfl] at h
      exact (one_ne_zero h).elim
    | coe z =>
      have h : monomialSection k k (z : OnePoint ℂ) = 0 := hx
      rw [monomialSection_coe] at h
      exact congrArg _ (eq_zero_of_pow_eq_zero h)
  have hZ := (finite_singleton _).subset hZ0
  rw [TauCeti.evalFundamentalClass_firstChernClass_eq_sum_of_eventuallyEq_pow_mul hs hZ
    (fun _ ↦ k) fun x hx ↦ ?_]
  · rw [Finset.sum_const, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have : hZ.toFinset = {((0 : ℂ) : OnePoint ℂ)} := by
        refine Finset.ext fun x ↦ ⟨fun hx ↦ Finset.mem_singleton.2 (hZ0 (hZ.mem_toFinset.1 hx)),
          fun hx ↦ hZ.mem_toFinset.2 ?_⟩
        rw [Finset.mem_singleton.1 hx]
        exact (monomialSection_coe k k (0 : ℂ)).trans (zero_pow hk.ne')
      simp [this]
  · -- At `0`, the reading of `zᵏ` in the affine chart and frame is `zᵏ`.
    obtain rfl := hZ0 hx
    refine ⟨fun _ ↦ 1, continuousAt_const, one_ne_zero, Eventually.of_forall fun z ↦ ?_⟩
    rw [TauCeti.preferredChartReading_apply, chartAt_coe, affineChart_symm_apply]
    refine (trivializationAt_twistCore_apply (𝕜 := ℂ) (k : ℤ) _ _ (monomialSection k k _)).trans ?_
    simp

end OnePoint
