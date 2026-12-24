/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.TwistSign
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Analysis.Complex.Wirtinger.FlatTorus.Vanishing
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair
import TauCeti.Geometry.Manifold.ContMDiff.LineMap
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.Pullback

/-!
# Normal operators of a torus that are nondegenerate on all finite covers

Let `Λ` be a full lattice in `ℂ` and `D = ∂bar + ν + μ conj` a normal Cauchy–Riemann operator on
the trivial line over the torus `C = ℂ ⧸ Λ`, with smooth coefficients `ν μ : ℂ ⧸ Λ → ℂ`. Taubes
counts square-zero pseudoholomorphic tori together with their multiple covers, so his admissible
data require more than nondegeneracy of `D` and its twists by the four sign characters of `Λ`: the
operator pulled back to every finite unbranched cover `ℂ ⧸ Λ'`, `Λ' ≤ Λ` of finite index, must be
nondegenerate too, with every twist by a sign character of `Λ'`. This file shows that this holds
after adding to `μ` a real constant outside a countable set, in particular after adding
arbitrarily small constants.

**A dominant constant.** If `|ν| + |μ - τ| < |τ|` everywhere for a constant `τ`, then no twist of
`∂bar + ν + μ conj` along any full lattice has a nonzero solution
(`TauCeti.signTwisted_inf_contDiffCauchyRiemannKernel_eq_bot_of_norm_add_norm_sub_lt`), by the
vanishing theorem `TauCeti.eq_zero_of_norm_conjWirtingerDeriv_add_mul_conj_lt`. So
`D_t = ∂bar + ν + (μ + t) conj` is nondegenerate for large real `t`.

**One torus.** The realizations `W^{1,2} → L²` of the operators `D_t` have index `0`, so at a large
`t = T` the realization is an isomorphism. They form an affine family in `t` whose direction is a
difference of realizations of two Cauchy–Riemann operators, hence compact. So by the
spectral theory of compact operators (`IsCompactOperator.finite_not_injective_add_smul`) only
finitely many `t` in a bounded interval make `D_t` degenerate on `Λ`-periodic functions
(`TauCeti.finite_signTwisted_zero_inf_contDiffCauchyRiemannKernel_add_ne_bot`).

**All covers.** A function twisted by a sign character along a sublattice `Λ'` of index `d` in `Λ`
is periodic under `2 d Λ`. So the solutions on all covers of degree at most `N`, with all twists,
are periodic under the one lattice `2 N! Λ`, and the previous step for the torus `ℂ ⧸ 2 N! Λ` leaves
finitely many degenerate `t` in a bounded interval
(`TauCeti.finite_exists_relIndex_le_signTwisted_inf_contDiffCauchyRiemannKernel_add_ne_bot`).
Taking the union over `N` leaves countably many for all finite covers.

The change of `D` is a constant, so its derivatives vanish and it is as small as `t` in every `Cᵏ`
norm. Realizing it by a change of the almost complex structure near an embedded torus is not done
here.

## Main results

* `TauCeti.eventually_forall_relIndex_le_signTwisted_inf_contDiffCauchyRiemannKernel_add_eq_bot`:
  every sufficiently small nonzero `t` makes all twists on all covers of degree at most `N`
  nondegenerate.
* `TauCeti.countable_exists_signTwisted_inf_contDiffCauchyRiemannKernel_add_ne_bot`: all `t` outside
  a countable set make all twists on all finite covers nondegenerate.
* `TauCeti.exists_pos_lt_forall_torusTwistSign_ne_zero`: there are arbitrarily small `t > 0` for
  which the twisted determinant signs of all finite covers are nonzero, so that the law
  `TauCeti.torusTwistSign_eq_coverTwistSign` for the signs of a cover applies to all of them.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1 (real Cauchy–Riemann operators).
-/

public section

noncomputable section

open Bundle Set MeasureTheory Complex ComplexConjugate Filter Topology Module
open scoped Manifold ContDiff ENNReal Pointwise

namespace TauCeti

/-! ### A dominant constant term -/

section Dominant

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
  refine eq_zero_of_norm_conjWirtingerDeriv_add_mul_conj_lt hv.2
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

end Dominant

/-! ### One torus -/

section Torus

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule]
  {ν μ : ℂ ⧸ Λ → ℂ}

/-- Adding a large real constant to `μ` makes the normal operator of a torus with continuous
coefficients nondegenerate. -/
private theorem exists_pos_signTwisted_zero_inf_contDiffCauchyRiemannKernel_add_eq_bot
    (hν : Continuous ν) (hμ : Continuous μ) :
    ∃ T : ℝ, 0 < T ∧ signTwisted ℝ Λ.subtype 0 ⊓
      contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z + T) = ⊥ := by
  obtain ⟨a, ha⟩ := isCompact_univ.exists_bound_of_continuousOn hν.continuousOn
  obtain ⟨b, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hμ.continuousOn
  have hT : 0 < |a| + |b| + 1 := by positivity
  refine ⟨|a| + |b| + 1, hT,
    signTwisted_inf_contDiffCauchyRiemannKernel_eq_bot_of_norm_add_norm_sub_lt
      (τ := (|a| + |b| + 1 : ℝ)) (fun z ↦ ?_) 0⟩
  rw [add_sub_cancel_right, norm_real, Real.norm_of_nonneg hT.le]
  linarith [ha z (mem_univ _), hb z (mem_univ _), le_abs_self a, le_abs_self b]

/-- **Degenerate constants are finite in number.** For smooth coefficients `ν μ` on a torus
`ℂ ⧸ Λ`, only finitely many real constants `t` in each bounded interval make
`∂bar v + ν v + (μ + t) conj v = 0` have a nonzero `C¹` `Λ`-periodic solution. -/
theorem finite_signTwisted_zero_inf_contDiffCauchyRiemannKernel_add_ne_bot
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ) (r : ℝ) :
    {t : ℝ | |t| ≤ r ∧ signTwisted ℝ Λ.subtype 0 ⊓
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
  -- At a large constant `T` the operator is an isomorphism.
  obtain ⟨T, hTpos, hT⟩ :=
    exists_pos_signTwisted_zero_inf_contDiffCauchyRiemannKernel_add_eq_bot hν.continuous
      hμ.continuous
  have hDT : Function.Bijective (D T) :=
    bijective_torusCauchyRiemannSobolevL_of_ker_eq_bot A hν (hμt T) ENNReal.one_lt_two
      ENNReal.ofNat_ne_top (LinearMap.ker_eq_bot.2 ((hker T).1 hT))
  -- The family is affine in the constant, with compact direction.
  let e := ContinuousLinearEquiv.ofBijective (D T) (LinearMap.ker_eq_bot.2 hDT.1)
    (LinearMap.range_eq_top.2 hDT.2)
  have hcomp : IsCompactOperator (D (T + 1) - D T) := by
    simp only [D, torusCauchyRiemannSobolevL_def]
    exact IsRealCauchyRiemannOperator.isCompactOperator_sobolevL_sub A _ _ _ _ volume
      ENNReal.ofNat_ne_top
  have hD (t : ℝ) : D t = D T + (t - T) • (D (T + 1) - D T) := by
    rw [← torusCauchyRiemannSobolevL_add_smul_sub A hν (hμt T) 2 hν (hμt (T + 1)) (t - T)
      (hν.add_mul_sub hν _) ((hμt T).add_mul_sub (hμt (T + 1)) _)]
    refine torusCauchyRiemannSobolevL_congr A _ _ 2 _ _ (funext fun x ↦ ?_) (funext fun x ↦ ?_)
    · simp
    · push_cast
      ring
  refine ((IsCompactOperator.finite_not_injective_add_smul e hcomp (r + T)).image
    (· + T)).subset ?_
  rintro t ⟨htr, ht⟩
  refine ⟨t - T, ⟨?_, ?_⟩, sub_add_cancel t T⟩
  · rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by rw [abs_of_pos hTpos]; gcongr)
  · rw [Ne, hker, hD] at ht
    exact ht

end Torus

/-! ### All finite covers -/

section Covers

variable {Λ : AddSubgroup ℂ}

/-- Maps twisted by a sign character of a subgroup `Λ'` of finite index `d` in `Λ` are periodic
under every subgroup of the `n`-fold multiples of elements of `Λ`, if `2 d` divides `n`. -/
private theorem signTwisted_le_signTwisted_zero_of_dvd {Λ' Γ : AddSubgroup ℂ} {n : ℕ}
    (hn : 2 * Λ'.relIndex Λ ∣ n) (hΓ : ∀ g ∈ Γ, ∃ w ∈ Λ, n • w = g) (χ : Λ' →+ ZMod 2) :
    (signTwisted ℝ Λ'.subtype χ : Submodule ℝ (ℂ → ℂ)) ≤ signTwisted ℝ Γ.subtype 0 := by
  intro v hv
  refine mem_signTwisted_zero.2 fun ⟨g, hg⟩ z ↦ ?_
  obtain ⟨w, hw, rfl⟩ := hΓ g hg
  obtain ⟨k, rfl⟩ := hn
  let h : Λ' := ⟨k • Λ'.relIndex Λ • w, Λ'.nsmul_mem (Λ'.nsmul_relIndex_mem hw) k⟩
  have hh : ((2 * Λ'.relIndex Λ * k) • w : ℂ) = Λ'.subtype (2 • h) := by
    simp only [h, map_nsmul, AddSubgroup.coe_subtype, smul_smul]
    congr 1
    ring
  have hχ : χ (2 • h) = 0 := by
    rw [map_nsmul, two_nsmul, CharTwo.add_self_eq_zero]
  have hvh := mem_signTwisted.1 hv (2 • h) z
  rwa [← hh, hχ, uzpow_zero, one_smul] at hvh

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule] {ν μ : ℂ ⧸ Λ → ℂ}

/-- **Degenerate constants for the covers of bounded degree are finite in number.** For smooth
coefficients `ν μ` on a torus `ℂ ⧸ Λ`, only finitely many real constants `t` in each bounded
interval make the operator `∂bar + ν + (μ + t) conj`, pulled back to some cover `ℂ ⧸ Λ'` of
degree at most `N` and twisted by some sign character of `Λ'`, have a nonzero `C¹` solution. -/
theorem finite_exists_relIndex_le_signTwisted_inf_contDiffCauchyRiemannKernel_add_ne_bot
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ) (N : ℕ) (r : ℝ) :
    {t : ℝ | |t| ≤ r ∧ ∃ Λ' ≤ Λ, Λ'.relIndex Λ ≠ 0 ∧ Λ'.relIndex Λ ≤ N ∧ ∃ χ : Λ' →+ ZMod 2,
      signTwisted ℝ Λ'.subtype χ ⊓
        contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z + t) ≠ ⊥}.Finite := by
  -- All these twisted solutions are periodic under the single lattice `Γ = n Λ`, `n = 2 N!`.
  set n : ℕ := 2 * N.factorial
  have : NeZero (n : ℝ) := ⟨by positivity⟩
  let Γ : AddSubgroup ℂ := ((n : ℝ) • Λ.toIntSubmodule).toAddSubgroup
  have hΓ (g : ℂ) (hg : g ∈ Γ) : ∃ w ∈ Λ, n • w = g := by
    obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hg
    exact ⟨w, hw, (Nat.cast_smul_eq_nsmul ℝ n w).symm⟩
  have hΓΛ : Γ ≤ Λ := fun g hg ↦ by
    obtain ⟨w, hw, rfl⟩ := hΓ g hg
    exact Λ.nsmul_mem hw n
  have : DiscreteTopology Γ := .of_subset ‹DiscreteTopology Λ› hΓΛ
  have : IsZLattice ℝ Γ.toIntSubmodule :=
    inferInstanceAs (IsZLattice ℝ ((n : ℝ) • Λ.toIntSubmodule))
  have hq : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (AddSubgroup.quotientMapOfLE hΓΛ) :=
    (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Γ hΓΛ).contMDiff
  refine (finite_signTwisted_zero_inf_contDiffCauchyRiemannKernel_add_ne_bot (hν.comp hq)
    (hμ.comp hq) r).subset ?_
  rintro t ⟨htr, Λ', -, h0, hN, χ, hχ⟩
  exact ⟨htr, fun h ↦ hχ (eq_bot_mono (inf_le_inf_right _ (signTwisted_le_signTwisted_zero_of_dvd
    (mul_dvd_mul_left 2 (Nat.dvd_factorial (Nat.pos_of_ne_zero h0) hN)) hΓ χ)) h)⟩

/-- **Small constants make all covers of bounded degree nondegenerate.** For smooth coefficients
`ν μ` on a torus `ℂ ⧸ Λ` and a degree `N`, for every sufficiently small nonzero real constant `t`
the operator `∂bar + ν + (μ + t) conj`, pulled back to any cover `ℂ ⧸ Λ'` of degree at most `N`
and twisted by any sign character of `Λ'`, has no nonzero `C¹` solution. -/
theorem eventually_forall_relIndex_le_signTwisted_inf_contDiffCauchyRiemannKernel_add_eq_bot
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ) (N : ℕ) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ Λ' ≤ Λ, Λ'.relIndex Λ ≠ 0 → Λ'.relIndex Λ ≤ N →
      ∀ χ : Λ' →+ ZMod 2, signTwisted ℝ Λ'.subtype χ ⊓
        contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z + t) = ⊥ := by
  have hS :=
    finite_exists_relIndex_le_signTwisted_inf_contDiffCauchyRiemannKernel_add_ne_bot hν hμ N 1
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, |t| ≤ 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht
    simpa using ht
  filter_upwards [nhdsWithin_le_nhds ((hS.subset sdiff_subset).isClosed.compl_mem_nhds
    fun h : (0 : ℝ) ∈ _ \ {0} ↦ h.2 rfl), nhdsWithin_le_nhds h1, self_mem_nhdsWithin]
    with t htS ht1 ht0 Λ' hΛ' h0 hN χ
  by_contra h
  exact htS ⟨⟨ht1, Λ', hΛ', h0, hN, χ, h⟩, ht0⟩

/-- **Degenerate constants for all finite covers are countable in number.** For smooth coefficients
`ν μ` on a torus `ℂ ⧸ Λ`, for all real constants `t` outside a countable set the operator
`∂bar + ν + (μ + t) conj`, pulled back to any finite cover `ℂ ⧸ Λ'` and twisted by any sign
character of `Λ'`, has no nonzero `C¹` solution. -/
theorem countable_exists_signTwisted_inf_contDiffCauchyRiemannKernel_add_ne_bot
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ) :
    {t : ℝ | ∃ Λ' ≤ Λ, Λ'.relIndex Λ ≠ 0 ∧ ∃ χ : Λ' →+ ZMod 2, signTwisted ℝ Λ'.subtype χ ⊓
      contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z + t) ≠ ⊥}.Countable := by
  refine (countable_iUnion fun N : ℕ ↦
    (finite_exists_relIndex_le_signTwisted_inf_contDiffCauchyRiemannKernel_add_ne_bot
      hν hμ N N).countable).mono ?_
  rintro t ⟨Λ', hΛ', h0, χ, hχ⟩
  obtain ⟨M, hM⟩ := exists_nat_ge |t|
  exact mem_iUnion.2 ⟨max M (Λ'.relIndex Λ), hM.trans (by exact_mod_cast le_max_left _ _), Λ',
    hΛ', h0, le_max_right _ _, χ, hχ⟩

/-- **Regular data for all finite covers.** For smooth coefficients `ν μ` on a torus `ℂ ⧸ Λ` and
`ε > 0`, there is a real constant `0 < t < ε` such that the normal operator
`∂bar + ν + (μ + t) conj` is nondegenerate on every finite cover `ℂ ⧸ Λ'` with every twist: for
coefficients `ν'`, `μ'` on `ℂ ⧸ Λ'` pulled back from `ν`, `μ + t` and every `1 < p < ∞`, all
determinant signs `TauCeti.torusTwistSign` are nonzero. -/
theorem exists_pos_lt_forall_torusTwistSign_ne_zero (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν)
    (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ ∀ (Λ' : AddSubgroup ℂ) [DiscreteTopology Λ']
      [IsZLattice ℝ Λ'.toIntSubmodule], Λ' ≤ Λ →
      ∀ (A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') ℂ (Trivial (ℂ ⧸ Λ') ℂ)) {ν' μ' : ℂ ⧸ Λ' → ℂ}
        (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ'),
        (∀ z : ℂ, ν' z = ν z) → (∀ z : ℂ, μ' z = μ z + t) →
        ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (χ : Λ' →+ ZMod 2),
          torusTwistSign A' hν' hμ' hp hp_top χ ≠ 0 := by
  obtain ⟨t, ht, h0t, htε⟩ :=
    ((countable_exists_signTwisted_inf_contDiffCauchyRiemannKernel_add_ne_bot hν hμ).dense_compl
      ℝ).exists_between hε
  refine ⟨t, h0t, htε, fun Λ' _ _ hΛ A' ν' μ' hν' hμ' hν'_eq hμ'_eq p _ hp hp_top χ hs ↦ ?_⟩
  rw [torusTwistSign_eq_zero_iff, funext hν'_eq, funext hμ'_eq] at hs
  exact ht ⟨Λ', hΛ, IsZLattice.relIndex_ne_zero_of_le (L₁ := Λ'.toIntSubmodule)
    (L₂ := Λ.toIntSubmodule) hΛ, χ, hs⟩

end Covers

end TauCeti
