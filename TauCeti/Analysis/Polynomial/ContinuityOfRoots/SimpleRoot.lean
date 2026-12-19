/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import TauCeti.Analysis.Polynomial.SimpleRoots.Basic

/-!
# Simple roots move Lipschitz continuously

The roots of a monic polynomial depend continuously on its coefficients
(`Polynomial.Monic.exists_rel_roots_norm_sub_lt`), in general only in a Hölder way: under a
perturbation of size `η` of the coefficients of a polynomial of degree `n`, the roots move by at
most a constant times `η ^ (1 / n)` (`Polynomial.Monic.rel_roots_norm_sub_le`), and a root of
multiplicity `k` can split into roots at distance of order `η ^ (1 / k)`, as `X ^ 2 - η` shows for
`k = 2`. A **simple** root moves linearly. This file proves this in a quantitative form over a
complete nontrivially normed field, `ℂ` being the case of interest.

Let `w₀` be a simple root of a monic polynomial `f` of degree `n`. By the implicit function theorem
(`TauCeti.Polynomial.exists_analyticAt_isRoot_monicOfCoeff`), a root of the monic polynomial with
lower coefficients `c` is given near the coefficients of `f` by a function of `c` that is analytic,
hence locally Lipschitz. So a root of `g` lies within `C η` of `w₀` when `g` is monic of degree `n`
with coefficients within `η` of those of `f`
(`Polynomial.Monic.exists_forall_exists_mem_roots_norm_sub_le_mul`). For a family `x ↦ F x` of
monic polynomials whose coefficients are `L`-Lipschitz at `x₀`, a simple root of `F x₀` is thus
tracked by a root of `F x` at distance at most `C' dist x x₀` for `x` near `x₀`, for some constant
`C'` (`Polynomial.exists_forall_exists_mem_roots_norm_sub_le_mul_dist`).

The Lipschitz bound is what lower density estimates for root graphs need: a root that stays within
`C' dist x x₀` of `w₀` over the base ball of radius `t / (2 C')` stays within `t / 2` of `w₀`
there, so tents of comparable base and fibre radius see it. At a multiple root no linear tracking
holds: `X ^ 2 - x` has roots `± √x`.

## Main results

* `Polynomial.Monic.exists_forall_exists_mem_roots_norm_sub_le_mul`: near a monic polynomial with a
  simple root `w₀`, every monic polynomial of the same degree with coefficients within `η` has a
  root within `C η` of `w₀`.
* `Polynomial.exists_forall_exists_mem_roots_norm_sub_le_mul_dist`: a simple root of a family of
  monic polynomials with coefficients Lipschitz at a point moves Lipschitz continuously.
-/

public section

open Filter Metric Topology

namespace Polynomial

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]

/-- **A simple root moves linearly with the coefficients.** Let `w₀` be a simple root of a monic
polynomial `f` of degree `n`. There are `δ > 0` and `C ≥ 0` such that, for `η < δ`, every monic
polynomial `g` of degree `n` with `‖g_i - f_i‖ ≤ η` for `i < n` has a root within `C η` of `w₀`. -/
theorem Monic.exists_forall_exists_mem_roots_norm_sub_le_mul {f : K[X]} (hf : f.Monic) {w₀ : K}
    (hw₀ : f.rootMultiplicity w₀ = 1) :
    ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ g : K[X], g.Monic → g.natDegree = f.natDegree → ∀ η < δ,
      (∀ i < f.natDegree, ‖g.coeff i - f.coeff i‖ ≤ η) → ∃ w ∈ g.roots, ‖w - w₀‖ ≤ C * η := by
  -- `w₀` is a root of `f` at which the derivative does not vanish.
  have hroot : f.IsRoot w₀ := (rootMultiplicity_pos hf.ne_zero).1 (hw₀ ▸ one_pos)
  have hsimple : (derivative f).eval w₀ ≠ 0 := fun h ↦ by
    have := (one_lt_rootMultiplicity_iff_isRoot hf.ne_zero).2 ⟨hroot, h⟩
    omega
  -- `f` has positive degree, since it has a root.
  have hn : 0 < f.natDegree := hf.natDegree_pos.2 fun h ↦ by simp [h] at hroot
  -- The root `ψ c` of the monic polynomial with lower coefficients `c` is analytic at the
  -- coefficients of `f`, hence Lipschitz on a ball around them.
  set c₀ : Fin f.natDegree → K := fun i ↦ f.coeff i
  have hc₀ : TauCeti.Polynomial.monicOfCoeff c₀ = f := TauCeti.Polynomial.monicOfCoeff_coeff hf rfl
  obtain ⟨ψ, hψ₀, hψa, hψr⟩ := TauCeti.Polynomial.exists_analyticAt_isRoot_monicOfCoeff
    (c₀ := c₀) (by rwa [hc₀]) (by rwa [hc₀])
  obtain ⟨C, s, hs, hψL⟩ := hψa.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hs hψr)
  refine ⟨δ, hδ, C, C.coe_nonneg, fun g hg hdeg η hη hcoeff ↦ ?_⟩
  set c : Fin f.natDegree → K := fun i ↦ g.coeff i
  have hc : TauCeti.Polynomial.monicOfCoeff c = g := TauCeti.Polynomial.monicOfCoeff_coeff hg hdeg
  -- The coefficient tuple of `g` is within `η` of that of `f`.
  have hcη : ‖c - c₀‖ ≤ η :=
    (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hcoeff 0 hn))).2 fun i ↦ hcoeff i i.isLt
  obtain ⟨hcs, hcr⟩ := hball (mem_ball_iff_norm.2 (hcη.trans_lt hη))
  refine ⟨ψ c, (mem_roots hg.ne_zero).2 (hc ▸ hcr), ?_⟩
  rw [← hψ₀]
  exact (hψL.norm_sub_le hcs (mem_of_mem_nhds hs)).trans (by gcongr)

/-- **A simple root of a family with Lipschitz coefficients moves Lipschitz continuously.** Let
`F x` be polynomials, indexed by a pseudometric space, that near `x₀` are monic of the degree of
`F x₀`, with lower coefficients satisfying `‖(F x)_i - (F x₀)_i‖ ≤ L dist x x₀`. For a simple root
`w₀` of `F x₀` there are `ρ > 0` and `C ≥ 0` such that, whenever `dist x x₀ < ρ`, the polynomial
`F x` has a root within `C dist x x₀` of `w₀`. -/
theorem exists_forall_exists_mem_roots_norm_sub_le_mul_dist {B : Type*} [PseudoMetricSpace B]
    {F : B → K[X]} {x₀ : B} {L : ℝ} (hF : ∀ᶠ x in 𝓝 x₀, (F x).Monic)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).natDegree = (F x₀).natDegree)
    (hL : ∀ᶠ x in 𝓝 x₀, ∀ i < (F x₀).natDegree,
      ‖(F x).coeff i - (F x₀).coeff i‖ ≤ L * dist x x₀)
    {w₀ : K} (hw₀ : (F x₀).rootMultiplicity w₀ = 1) :
    ∃ ρ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, dist x x₀ < ρ →
      ∃ w ∈ (F x).roots, ‖w - w₀‖ ≤ C * dist x x₀ := by
  obtain ⟨δ, hδ, C, hC, h⟩ :=
    (hF.self_of_nhds).exists_forall_exists_mem_roots_norm_sub_le_mul hw₀
  obtain ⟨ρ', hρ', hnear⟩ := Metric.eventually_nhds_iff.1 (hF.and (hdeg.and hL))
  set L' := max L 1
  have hL' : 0 < L' := lt_max_of_lt_right one_pos
  refine ⟨min ρ' (δ / L'), lt_min hρ' (div_pos hδ hL'), C * L', by positivity, fun x hx ↦ ?_⟩
  obtain ⟨hFx, hdegx, hLx⟩ := hnear (lt_min_iff.1 hx).1
  have hη : L' * dist x x₀ < δ := by rw [← lt_div_iff₀' hL']; exact (lt_min_iff.1 hx).2
  obtain ⟨w, hw, hww⟩ := h (F x) hFx hdegx _ hη fun i hi ↦
    (hLx i hi).trans (by gcongr; exact le_max_left L 1)
  exact ⟨w, hw, hww.trans_eq (mul_assoc _ _ _).symm⟩

end Polynomial
