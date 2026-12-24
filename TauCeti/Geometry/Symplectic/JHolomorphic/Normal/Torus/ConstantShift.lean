/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Operator
import TauCeti.Analysis.Complex.Wirtinger.FlatTorus.Vanishing
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Spectrum
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.ComplexReference
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Index
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Adding a constant to the conjugate-linear term of a normal operator of a torus

Let `Λ` be a full lattice in `ℂ` and `D = ∂bar + ν + μ conj` a normal Cauchy–Riemann operator on
the trivial line over the torus `ℂ ⧸ Λ`. This file studies the operators
`D_t = ∂bar + ν + (μ + t) conj` for real constants `t`.

**A dominant constant.** If `|ν| + |μ - τ| < |τ|` everywhere for a constant `τ`, then no twist of
`∂bar + ν + μ conj` along any full lattice has a nonzero solution
(`TauCeti.signTwisted_inf_contDiffCauchyRiemannKernel_eq_bot_of_norm_add_norm_sub_lt`), by the
vanishing theorem `ContDiff.eq_zero_of_norm_conjWirtingerDeriv_add_mul_conj_lt`. So, for continuous
coefficients, `D_t` is nondegenerate for large `|t|`.

**Finitely many degenerate constants.** For smooth coefficients the realizations `W^{1,2} → L²` of
the operators `D_t` have index `0`, so at a large `t = T` the realization is an isomorphism. They
form an affine family in `t` whose direction is a difference of realizations of two Cauchy–Riemann
operators, hence compact. So by the spectral theory of compact pencils
(`ContinuousLinearMap.finite_inter_setOf_not_isInvertible_smul_sub`) only finitely many `t` in a
bounded set make `D_t` degenerate on `Λ`-periodic functions. As large `t` do not, only finitely
many `t` do at all (`ContMDiff.finite_signTwisted_zero_inf_contDiffCauchyRiemannKernel_add_ne_bot`).

## Main results

* `TauCeti.signTwisted_inf_contDiffCauchyRiemannKernel_eq_bot_of_norm_add_norm_sub_lt`: a dominant
  constant conjugate-linear term makes every twist nondegenerate.
* `ContMDiff.finite_signTwisted_zero_inf_contDiffCauchyRiemannKernel_add_ne_bot`:
  only finitely many constants make the normal operator of a torus degenerate.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1 (real Cauchy–Riemann operators).
-/

public section

noncomputable section

open Bundle Set MeasureTheory Complex ComplexConjugate Module
open scoped Manifold ContDiff ENNReal

namespace TauCeti

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule]

/-- **A dominant constant conjugate-linear term makes every twist nondegenerate.** Let `Λ` be a full
lattice in `ℂ`, let `ν μ : ℂ → ℂ` be arbitrary functions and `τ` a complex constant with
`|ν| + |μ - τ| < |τ|` everywhere. Then `∂bar v + ν v + μ conj v = 0` has no nonzero `C¹` solution
twisted by a sign character of `Λ`. The hypothesis does not involve the lattice. -/
theorem signTwisted_inf_contDiffCauchyRiemannKernel_eq_bot_of_norm_add_norm_sub_lt {ν μ : ℂ → ℂ}
    {τ : ℂ} (hτ : ∀ z, ‖ν z‖ + ‖μ z - τ‖ < ‖τ‖) (χ : Λ →+ ZMod 2) :
    signTwisted ℝ Λ.subtype χ ⊓ contDiffCauchyRiemannKernel ν μ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro v ⟨hvχ, hv⟩
  rw [SetLike.mem_coe, mem_contDiffCauchyRiemannKernel, mem_cauchyRiemannKernel] at hv
  obtain ⟨L, hL⟩ := Λ.exists_periodPair_mem_iff_of_isZLattice
  have h₁ : L.ω₁ ∈ Λ := (hL _).2 ⟨1, 0, by simp⟩
  have h₂ : L.ω₂ ∈ Λ := (hL _).2 ⟨0, 1, by simp⟩
  refine hv.2.eq_zero_of_norm_conjWirtingerDeriv_add_mul_conj_lt
    (linearIndependent_pair_iff_im_conj_mul_ne_zero.1 L.indep)
    (mem_signTwisted.1 hvχ ⟨_, h₁⟩) (mem_signTwisted.1 hvχ ⟨_, h₂⟩)
    (τ := τ) fun z hz ↦ ?_
  have hD : conjWirtingerDeriv v z 1 + τ * conj (v z) =
      -(ν z * v z) - (μ z - τ) * conj (v z) := by
    linear_combination hv.1.2 z
  calc ‖conjWirtingerDeriv v z 1 + τ * conj (v z)‖
      ≤ ‖ν z‖ * ‖v z‖ + ‖μ z - τ‖ * ‖v z‖ := by
        rw [hD]
        exact (norm_sub_le _ _).trans_eq (by simp)
    _ = (‖ν z‖ + ‖μ z - τ‖) * ‖v z‖ := (add_mul _ _ _).symm
    _ < ‖τ‖ * ‖v z‖ := mul_lt_mul_of_pos_right (hτ z) (norm_pos_iff.2 hz)

variable {ν μ : ℂ ⧸ Λ → ℂ}

/-- Adding a real constant of large absolute value to `μ` makes the normal operator of a torus with
continuous coefficients nondegenerate. -/
private theorem exists_forall_signTwisted_zero_inf_contDiffCauchyRiemannKernel_add_eq_bot
    (hν : Continuous ν) (hμ : Continuous μ) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ |t| → signTwisted ℝ Λ.subtype 0 ⊓
      contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z + t) = ⊥ := by
  obtain ⟨a, ha⟩ := isCompact_univ.exists_bound_of_continuousOn hν.continuousOn
  obtain ⟨b, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hμ.continuousOn
  refine ⟨|a| + |b| + 1, fun t ht ↦
    signTwisted_inf_contDiffCauchyRiemannKernel_eq_bot_of_norm_add_norm_sub_lt
      (τ := t) (fun z ↦ ?_) 0⟩
  rw [add_sub_cancel_right, norm_real, Real.norm_eq_abs]
  linarith [ha z (mem_univ _), hb z (mem_univ _), le_abs_self a, le_abs_self b]

/-- **Degenerate constants are finite in number.** For smooth coefficients `ν μ` on a torus
`ℂ ⧸ Λ`, only finitely many real constants `t` make `∂bar v + ν v + (μ + t) conj v = 0` have a
nonzero `C¹` `Λ`-periodic solution. -/
theorem _root_.ContMDiff.finite_signTwisted_zero_inf_contDiffCauchyRiemannKernel_add_ne_bot
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ) :
    {t : ℝ | signTwisted ℝ Λ.subtype 0 ⊓
      contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z + t) ≠ ⊥}.Finite := by
  let A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ) :=
    Classical.choice FiniteBundleAtlas.nonempty
  have hμt (t : ℝ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦ μ x + t := hμ.add contMDiff_const
  let D (t : ℝ) := torusCauchyRiemannSobolevL A hν (hμt t) 2
  have hker (t : ℝ) : signTwisted ℝ Λ.subtype 0 ⊓
      contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z + t) = ⊥ ↔
        Function.Injective (D t) := by
    rw [← Submodule.subsingleton_iff_eq_bot,
      ← (kerTorusCauchyRiemannSobolevLEquiv A hν (hμt t)
        ENNReal.one_lt_two).toEquiv.subsingleton_congr,
      Submodule.subsingleton_iff_eq_bot]
    exact LinearMap.ker_eq_bot
  -- The family is affine in the constant, with compact direction.
  have hcomp : IsCompactOperator (D 1 - D 0) :=
    isCompactOperator_torusCauchyRiemannSobolevL_sub_torusCauchyRiemannSobolevL A hν 2 (hμt 1) hν
      (hμt 0) ENNReal.ofNat_ne_top
  have hD (t : ℝ) : t • (D 1 - D 0) - -D 0 = D t := by
    have h : t • (D 1 - D 0) - -D 0 = D 0 + t • (D 1 - D 0) := by abel
    refine h.trans ?_
    rw [← torusCauchyRiemannSobolevL_add_smul_sub A hν (hμt 0) 2 hν (hμt 1) t
      (hν.add_mul_sub hν _) ((hμt 0).add_mul_sub (hμt 1) _)]
    exact torusCauchyRiemannSobolevL_congr A _ _ 2 _ _ (funext fun x ↦ by simp)
      (funext fun x ↦ by simp)
  -- At a large constant `T` the operator is an isomorphism.
  obtain ⟨T, hT⟩ :=
    exists_forall_signTwisted_zero_inf_contDiffCauchyRiemannKernel_add_eq_bot hν.continuous
      hμ.continuous
  have hDT : Function.Bijective (D T) :=
    bijective_torusCauchyRiemannSobolevL_of_ker_eq_bot A hν (hμt T) ENNReal.one_lt_two
      ENNReal.ofNat_ne_top (LinearMap.ker_eq_bot.2 ((hker T).1 (hT T (le_abs_self T))))
  have hinv : (T • (D 1 - D 0) - -D 0).IsInvertible := by
    rw [hD]
    exact ⟨.ofBijective (D T) (LinearMap.ker_eq_bot.2 hDT.1) (LinearMap.range_eq_top.2 hDT.2),
      ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  -- Degenerate constants are smaller than `T`, and the operators at them are not invertible.
  refine (ContinuousLinearMap.finite_inter_setOf_not_isInvertible_smul_sub hcomp hinv
    (Metric.isBounded_closedBall (x := 0) (r := T))).subset fun t ht ↦ ⟨?_, fun h ↦ ht ?_⟩
  · rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    exact (not_le.1 fun h ↦ ht (hT t h)).le
  · rw [hD] at h
    exact (hker t).2 h.bijective.1

end TauCeti
