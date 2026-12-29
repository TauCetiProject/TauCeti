/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.TwistSign
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.ConstantShift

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

**One torus.** On a single torus only finitely many real `t` make `D_t = ∂bar + ν + (μ + t) conj`
degenerate on periodic functions
(`ContMDiff.finite_signTwisted_zero_inf_contDiffCauchyRiemannKernel_add_ne_bot`).

**All covers.** A function twisted by a sign character along a sublattice `Λ'` of index `d` in `Λ`
is periodic under `2 d Λ` (`TauCeti.signTwisted_le_signTwisted_zero_of_dvd`). So the solutions on
all covers of degree at most `N`, with all twists, are periodic under the one lattice `2 N! Λ`, and
the previous step for the torus `ℂ ⧸ 2 N! Λ` leaves finitely many degenerate `t`
(`ContMDiff.finite_exists_relIndex_le_signTwisted_inf_contDiffCauchyRiemannKernel_add_ne_bot`).
Taking the union over `N` leaves countably many for all finite covers.

The change of `D` is a constant, so its derivatives vanish and it is as small as `t` in every `Cᵏ`
norm. It is realized by a change of the almost complex structure near an embedded torus in
`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.Realization`.

## Main results

* `ContMDiff.eventually_forall_relIndex_le_signTwisted_inf_contDiffCauchyRiemannKernel_add_eq_bot`:
  every sufficiently small nonzero `t` makes all twists on all covers of degree at most `N`
  nondegenerate.
* `ContMDiff.countable_exists_signTwisted_inf_contDiffCauchyRiemannKernel_add_ne_bot`: all `t`
  outside a countable set make all twists on all finite covers nondegenerate.
* `ContMDiff.exists_pos_lt_forall_torusTwistSign_ne_zero`: there are arbitrarily small `t > 0` for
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

open TauCeti

namespace ContMDiff

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule]
  {ν μ : ℂ ⧸ Λ → ℂ}

/-- **Degenerate constants for the covers of bounded degree are finite in number.** For smooth
coefficients `ν μ` on a torus `ℂ ⧸ Λ`, only finitely many real constants `t` make the
operator `∂bar + ν + (μ + t) conj`, pulled back to some cover `ℂ ⧸ Λ'` of degree at most `N` and
twisted by some sign character of `Λ'`, have a nonzero `C¹` solution. -/
theorem finite_exists_relIndex_le_signTwisted_inf_contDiffCauchyRiemannKernel_add_ne_bot
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ) (N : ℕ) :
    {t : ℝ | ∃ Λ' ≤ Λ, Λ'.relIndex Λ ≠ 0 ∧ Λ'.relIndex Λ ≤ N ∧ ∃ χ : Λ' →+ ZMod 2,
      signTwisted ℝ Λ'.subtype χ ⊓
        contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z + t) ≠ ⊥}.Finite := by
  -- All these twisted solutions are periodic under the single lattice `Γ = n Λ`, `n = 2 N!`.
  set n : ℕ := 2 * N.factorial
  have : NeZero (n : ℝ) := ⟨by positivity⟩
  let Γ : AddSubgroup ℂ := ((n : ℝ) • Λ.toIntSubmodule).toAddSubgroup
  have hΓ (g : ℂ) (hg : g ∈ Γ) : ∃ w ∈ Λ, n • w = g := by
    obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hg
    exact ⟨w, hw, (Nat.cast_smul_eq_nsmul ℝ n w).symm⟩
  have hΓΛ : Γ ≤ Λ := Submodule.toAddSubgroup_mono (ZLattice.natCast_smul_le Λ.toIntSubmodule n)
  have : DiscreteTopology Γ := .of_subset ‹DiscreteTopology Λ› hΓΛ
  have : IsZLattice ℝ Γ.toIntSubmodule := by
    simp only [Γ, Submodule.toAddSubgroup_toIntSubmodule]
    infer_instance
  have hq : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (AddSubgroup.quotientMapOfLE hΓΛ) :=
    (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Γ hΓΛ).contMDiff
  refine ((hν.comp hq).finite_signTwisted_zero_inf_contDiffCauchyRiemannKernel_add_ne_bot
    (hμ.comp hq)).subset ?_
  rintro t ⟨Λ', -, h0, hN, χ, hχ⟩ h
  simp only [Function.comp_apply, AddSubgroup.quotientMapOfLE_apply_mk] at h
  exact hχ (eq_bot_mono (inf_le_inf_right _ (signTwisted_le_signTwisted_zero_of_dvd
    (mul_dvd_mul_left 2 (Nat.dvd_factorial (Nat.pos_of_ne_zero h0) hN)) hΓ χ)) h)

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
    hν.finite_exists_relIndex_le_signTwisted_inf_contDiffCauchyRiemannKernel_add_ne_bot hμ N
  filter_upwards [hS.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite 0)]
    with t ht Λ' hΛ' h0 hN χ
  by_contra h
  exact ht ⟨Λ', hΛ', h0, hN, χ, h⟩

/-- **Degenerate constants for all finite covers are countable in number.** For smooth coefficients
`ν μ` on a torus `ℂ ⧸ Λ`, for all real constants `t` outside a countable set the operator
`∂bar + ν + (μ + t) conj`, pulled back to any finite cover `ℂ ⧸ Λ'` and twisted by any sign
character of `Λ'`, has no nonzero `C¹` solution. -/
theorem countable_exists_signTwisted_inf_contDiffCauchyRiemannKernel_add_ne_bot
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ) :
    {t : ℝ | ∃ Λ' ≤ Λ, Λ'.relIndex Λ ≠ 0 ∧ ∃ χ : Λ' →+ ZMod 2, signTwisted ℝ Λ'.subtype χ ⊓
      contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z + t) ≠ ⊥}.Countable := by
  refine (countable_iUnion fun N : ℕ ↦
    (hν.finite_exists_relIndex_le_signTwisted_inf_contDiffCauchyRiemannKernel_add_ne_bot
      hμ N).countable).mono ?_
  rintro t ⟨Λ', hΛ', h0, χ, hχ⟩
  exact mem_iUnion.2 ⟨Λ'.relIndex Λ, Λ', hΛ', h0, le_rfl, χ, hχ⟩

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
    ((hν.countable_exists_signTwisted_inf_contDiffCauchyRiemannKernel_add_ne_bot hμ).dense_compl
      ℝ).exists_between hε
  refine ⟨t, h0t, htε, fun Λ' _ _ hΛ A' ν' μ' hν' hμ' hν'_eq hμ'_eq p _ hp hp_top χ hs ↦ ?_⟩
  rw [torusTwistSign_eq_zero_iff, funext hν'_eq, funext hμ'_eq] at hs
  have h0 : Λ'.relIndex Λ ≠ 0 := by
    simpa only [AddSubgroup.toIntSubmodule_toAddSubgroup] using
      IsZLattice.relIndex_ne_zero_of_le ℝ (AddSubgroup.toIntSubmodule.monotone hΛ)
  exact ht ⟨Λ', hΛ, h0, χ, hs⟩

end ContMDiff
