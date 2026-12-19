/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic

/-!
# Simple roots move Lipschitz continuously

The roots of a monic polynomial depend continuously on its coefficients
(`Polynomial.Monic.exists_rel_roots_norm_sub_lt`), in general only in a Hölder way: under a
perturbation of size `η` of the coefficients of a polynomial of degree `n`, the roots move by at
most a constant times `η ^ (1 / n)` (`Polynomial.Monic.rel_roots_norm_sub_le`), and a root of
multiplicity `k` can split into roots at distance of order `η ^ (1 / k)`, as `X ^ 2 - η` shows for
`k = 2`. A **simple** root moves linearly. This file proves this in a quantitative form over a
proper algebraically closed normed field, `ℂ` being the case of interest.

Let `w₀` be a simple root of a monic polynomial `f`. Continuity of roots matches the roots of every
monic `g` of the same degree with coefficients close to those of `f` with the roots of `f`, matched
roots being closer than a fixed `ε`. Choose `ε` at most half the distance from `w₀` to the other
roots of `f`. Then exactly one root `w` of `g` is matched with `w₀`, and the other roots of `g` stay
at distance more than `ε` from `w₀`. Writing `g (w₀)` as the product of the differences of `w₀` with
the roots of `g` gives `‖w - w₀‖ ε ^ (n - 1) ≤ ‖g (w₀)‖`, so

`‖w - w₀‖ ≤ C ‖g (w₀)‖`

(`Polynomial.Monic.exists_forall_exists_mem_roots_norm_sub_le_mul_norm_eval`). Since `f (w₀) = 0`,
the value `g (w₀)` is bounded by the defects of the coefficients
(`Polynomial.Monic.norm_eval_sub_eval_le`), so a root of `g` lies within `C η` of `w₀` when the
coefficients of `g` are within `η` of those of `f`
(`Polynomial.Monic.exists_forall_exists_mem_roots_norm_sub_le_mul`). For a family `x ↦ F x` of
monic polynomials whose coefficients are `L`-Lipschitz at `x₀`, a simple root of `F x₀` is thus
tracked by a root of `F x` at distance at most `C' dist x x₀` for `x` near `x₀`, for some constant
`C'` (`Polynomial.exists_forall_exists_mem_roots_norm_sub_le_mul_dist`).

The Lipschitz bound is what lower density estimates for root graphs need: a root that stays within
`C' dist x x₀` of `w₀` over the base ball of radius `t / (2 C')` stays within `t / 2` of `w₀`
there, so tents of comparable base and fibre radius see it. At a multiple root no linear tracking
holds: `X ^ 2 - x` has roots `± √x`.

## Main results

* `Polynomial.Monic.exists_forall_exists_mem_roots_norm_sub_le_mul_norm_eval`: near a monic
  polynomial with a simple root `w₀`, every monic polynomial `g` of the same degree has a root
  within `C ‖g (w₀)‖` of `w₀`.
* `Polynomial.Monic.norm_eval_sub_eval_le`: the difference of the values of two monic polynomials
  of the same degree is bounded by the differences of their lower coefficients.
* `Polynomial.Monic.exists_forall_exists_mem_roots_norm_sub_le_mul`: the same with `C η` for
  coefficients within `η` of those of `f`.
* `Polynomial.exists_forall_exists_mem_roots_norm_sub_le_mul_dist`: a simple root of a family of
  monic polynomials with coefficients Lipschitz at a point moves Lipschitz continuously.

## References

* A. M. Ostrowski, *Solution of Equations in Euclidean and Banach Spaces*, Academic Press, 1973,
  Appendix A.
-/

public section

open Filter Metric Topology

namespace Polynomial

variable {K : Type*} [NormedField K]

/-- **The values of two monic polynomials of the same degree.** For monic `f` and `g` of degree `n`
and every `x`, `‖g (x) - f (x)‖ ≤ ∑_{i < n} ‖g_i - f_i‖ ‖x‖ ^ i`: the leading coefficients
cancel. -/
theorem Monic.norm_eval_sub_eval_le {f g : K[X]} (hf : f.Monic) (hg : g.Monic)
    (hdeg : g.natDegree = f.natDegree) (x : K) :
    ‖g.eval x - f.eval x‖ ≤
      ∑ i ∈ Finset.range f.natDegree, ‖g.coeff i - f.coeff i‖ * ‖x‖ ^ i := by
  -- Expand both values over `range (n + 1)`; the leading terms are both `x ^ n` and cancel.
  have hg₁ : g.coeff f.natDegree = 1 := hdeg ▸ hg.coeff_natDegree
  have hsum : g.eval x - f.eval x =
      ∑ i ∈ Finset.range f.natDegree, (g.coeff i - f.coeff i) * x ^ i := by
    rw [eval_eq_sum_range' (n := f.natDegree + 1) (by omega),
      eval_eq_sum_range' (n := f.natDegree + 1) (by omega)]
    simp [Finset.sum_range_succ, hg₁, hf.coeff_natDegree, sub_mul]
  rw [hsum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [norm_mul, norm_pow])

variable [IsAlgClosed K] [ProperSpace K]

/-- **A simple root has a nearby root of every nearby monic polynomial, at a distance linear in
the value there.** Let `w₀` be a simple root of a monic polynomial `f`. There are `δ > 0` and
`C ≥ 0` such that every monic polynomial `g` of the degree of `f` whose lower coefficients are
`δ`-close to those of `f` has a root `w` with `‖w - w₀‖ ≤ C ‖g (w₀)‖`. -/
theorem Monic.exists_forall_exists_mem_roots_norm_sub_le_mul_norm_eval {f : K[X]} (hf : f.Monic)
    {w₀ : K} (hw₀ : f.rootMultiplicity w₀ = 1) :
    ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ g : K[X], g.Monic → g.natDegree = f.natDegree →
      (∀ i < f.natDegree, ‖g.coeff i - f.coeff i‖ < δ) →
      ∃ w ∈ g.roots, ‖w - w₀‖ ≤ C * ‖g.eval w₀‖ := by
  classical
  -- The root multiset of `f` is `w₀ ::ₘ t`, with `w₀ ∉ t` since `w₀` is simple.
  have hcount : f.roots.count w₀ = 1 := by rw [count_roots, hw₀]
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.1 (hcount ▸ one_pos))
  have hwt : w₀ ∉ t := by
    rw [ht, Multiset.count_cons_self, add_eq_right] at hcount
    exact Multiset.count_eq_zero.1 hcount
  -- Choose `ε > 0` at most half the distance from `w₀` to the other roots of `f`.
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ t, 2 * ε ≤ ‖z - w₀‖ := by
    refine (t.toFinset.eventually_all.2 fun z hz ↦ ?_).filter_mono nhdsWithin_le_nhds |>.mono
      fun ε h z hz ↦ h z (Multiset.mem_toFinset.2 hz)
    have hpos : 0 < ‖z - w₀‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hwt (h ▸ Multiset.mem_toFinset.1 hz))
    exact ((continuous_const_mul 2).tendsto 0).eventually_le_const (by simpa using hpos)
  obtain ⟨ε, hεt, hε⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨δ, hδ, hrel⟩ := hf.exists_rel_roots_norm_sub_lt hε
  refine ⟨δ, hδ, (ε ^ Multiset.card t)⁻¹, by positivity, fun g hg hdeg hcoeff ↦ ?_⟩
  -- Continuity of roots matches `w₀` with a root `w` of `g` and `t` with the other roots `t'`.
  obtain ⟨w, t', -, htt', hg'⟩ := Multiset.rel_cons_left.1 (ht ▸ hrel g hg hdeg hcoeff)
  refine ⟨w, hg' ▸ Multiset.mem_cons_self w t', ?_⟩
  -- The other roots of `g` stay at distance more than `ε` from `w₀`.
  have hfar : ∀ v ∈ t', ε ≤ ‖w₀ - v‖ := fun v hv ↦ by
    obtain ⟨z, hz, hzv⟩ := Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.2 htt') hv
    have h₁ := hεt z hz
    have h₂ : ‖z - w₀‖ ≤ ‖z - v‖ + ‖v - w₀‖ := norm_sub_le_norm_sub_add_norm_sub z v w₀
    have h₃ : ‖z - v‖ < ε := hzv
    have h₄ : ‖v - w₀‖ = ‖w₀ - v‖ := norm_sub_rev v w₀
    linarith
  -- Hence `‖w₀ - w‖ ε ^ (n - 1) ≤ ‖g (w₀)‖`.
  have hprod : ε ^ Multiset.card t ≤ (t'.map fun v ↦ ‖w₀ - v‖).prod := by
    rw [Multiset.card_eq_card_of_rel htt']
    calc ε ^ Multiset.card t' = (t'.map fun _ ↦ ε).prod := by
          rw [Multiset.map_const', Multiset.prod_replicate]
      _ ≤ (t'.map fun v ↦ ‖w₀ - v‖).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ (hε : 0 < ε).le) hfar
  have heval : ‖w₀ - w‖ * (t'.map fun v ↦ ‖w₀ - v‖).prod = ‖g.eval w₀‖ := by
    rw [(IsAlgClosed.splits g).eval_eq_prod_roots_of_monic hg, hg', Multiset.map_cons,
      Multiset.prod_cons, norm_mul, Multiset.norm_prod_map]
  have hεpos : 0 < ε ^ Multiset.card t := pow_pos hε _
  rw [norm_sub_rev, le_inv_mul_iff₀' hεpos]
  calc ‖w₀ - w‖ * ε ^ Multiset.card t ≤ ‖w₀ - w‖ * (t'.map fun v ↦ ‖w₀ - v‖).prod := by gcongr
    _ = ‖g.eval w₀‖ := heval

/-- **A simple root moves linearly with the coefficients.** Let `w₀` be a simple root of a monic
polynomial `f` of degree `n`. There are `δ > 0` and `C ≥ 0` such that, for `0 ≤ η < δ`, every monic
polynomial `g` of degree `n` with `‖g_i - f_i‖ ≤ η` for `i < n` has a root within `C η` of `w₀`. -/
theorem Monic.exists_forall_exists_mem_roots_norm_sub_le_mul {f : K[X]} (hf : f.Monic) {w₀ : K}
    (hw₀ : f.rootMultiplicity w₀ = 1) :
    ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ g : K[X], g.Monic → g.natDegree = f.natDegree → ∀ η < δ,
      (∀ i < f.natDegree, ‖g.coeff i - f.coeff i‖ ≤ η) → ∃ w ∈ g.roots, ‖w - w₀‖ ≤ C * η := by
  obtain ⟨δ, hδ, C, hC, h⟩ := hf.exists_forall_exists_mem_roots_norm_sub_le_mul_norm_eval hw₀
  have hroot : f.eval w₀ = 0 := (rootMultiplicity_pos (hf.ne_zero)).1 (hw₀ ▸ one_pos)
  set S := ∑ i ∈ Finset.range f.natDegree, ‖w₀‖ ^ i
  refine ⟨δ, hδ, C * S, by positivity, fun g hg hdeg η hη hcoeff ↦ ?_⟩
  obtain ⟨w, hw, hww⟩ := h g hg hdeg fun i hi ↦ (hcoeff i hi).trans_lt hη
  refine ⟨w, hw, hww.trans ?_⟩
  have hval : ‖g.eval w₀‖ ≤ η * S := by
    calc ‖g.eval w₀‖ = ‖g.eval w₀ - f.eval w₀‖ := by rw [hroot, sub_zero]
      _ ≤ ∑ i ∈ Finset.range f.natDegree, ‖g.coeff i - f.coeff i‖ * ‖w₀‖ ^ i :=
          hf.norm_eval_sub_eval_le hg hdeg w₀
      _ ≤ ∑ i ∈ Finset.range f.natDegree, η * ‖w₀‖ ^ i :=
          Finset.sum_le_sum fun i hi ↦ by gcongr; exact hcoeff i (Finset.mem_range.1 hi)
      _ = η * S := by rw [Finset.mul_sum]
  calc C * ‖g.eval w₀‖ ≤ C * (η * S) := by gcongr
    _ = C * S * η := by ring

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
