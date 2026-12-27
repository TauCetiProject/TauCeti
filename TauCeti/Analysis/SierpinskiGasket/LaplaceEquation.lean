/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Harmonic
public import TauCeti.Analysis.SierpinskiGasket.Laplacian
import TauCeti.Analysis.SierpinskiGasket.LevelForm
import TauCeti.Analysis.SierpinskiGasket.Neighbors

/-!
# Laplace's equation on the Sierpiński gasket

A function continuous on a set `K`, in applications the gasket, solves `Δf = 0` exactly when it is
harmonic (`isLaplacianOn_zero_iff`). Harmonicity requires the Laplacian `L_m f` of every level
network to vanish at the non-corner vertices, while `Δf = 0` only requires `3^m L_m f` to tend to
`0` uniformly there, so the content is that the limit forces every level to vanish.

The reason is the estimate `abs_levelNetwork_laplacian_mulVec_le_sum`: for `m ≤ n`, the absolute
value of `L_m f` at a non-corner vertex `x` of level `m` is at most the sum of `|L_n f|` over the
non-corner vertices of level `n`. Indeed `(L_m f)(x) = ∑ ψ(y) (L_n f)(y)` over the vertices `y` of
level `n`, where `ψ` is the tent function at `x`, the extension of the indicator of `x` by the
`(2/5, 2/5, 1/5)` rule, which has values in `[0, 1]` and vanishes at the corners. When `Δf = 0`
the right side tends to `0` as `n → ∞`, since `V_n` has at most `3 · 3^n` points.

Consequently, if `Δf = φ`, then the continuous solutions `g` of `Δg = φ` are those for which `g - f`
is harmonic (`IsLaplacianOn.isLaplacianOn_iff_isHarmonic_sub`), and on the gasket Poisson's
equation `Δf = φ` has at most one solution with given corner values
(`IsLaplacianOn.eqOn_of_forall_corner_eq`).

## Main results

* `TauCeti.SierpinskiGasket.isLaplacianOn_zero_iff`: `Δf = 0` exactly when `f` is harmonic.
* `TauCeti.SierpinskiGasket.IsLaplacianOn.eqOn_of_forall_corner_eq`: uniqueness in the Dirichlet
  problem for Poisson's equation on the gasket.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Theorem 6.9 and Corollary 6.10. The proof here compares levels directly and
  does not use Kigami's Green operator.
-/

public section

open Set
open scoped Matrix

namespace TauCeti.SierpinskiGasket

variable {K : Set Plane} {f g φ : Plane → ℝ}

open Classical in
/-- **The level Laplacians are controlled by those of finer levels.** For `m ≤ n`, the Laplacian of
level `m` of `f` at a vertex outside the corners is bounded by the sum of the absolute values of
its Laplacian of level `n` over the vertices of level `n` outside the corners. -/
theorem abs_levelNetwork_laplacian_mulVec_le_sum {m n : ℕ} (hmn : m ≤ n) (f : Plane → ℝ)
    {x : ↥(vertices m)} (hx : x.val ∉ vertices 0) :
    |((levelNetwork m).laplacian *ᵥ fun y ↦ f y) x| ≤
      ∑ y : ↥(vertices n) with y.val ∉ vertices 0,
        |((levelNetwork n).laplacian *ᵥ fun y ↦ f y) y| := by
  -- `h` is the tent function at `x`: the indicator of `x` extended by the rule up to level `n`.
  obtain ⟨h, hu, hs, hE⟩ := exists_eqOn_mapsTo_energyForm_eq hmn (u := Pi.single x.val 1)
    (convex_Icc (0 : ℝ) 1) fun y _ ↦ by by_cases hy : y = x.val <;> simp [hy]
  rw [← energyForm_single_left_of_mem x.property, ← hE, energyForm_apply, dotProduct,
    ← Finset.sum_filter_of_ne (p := fun y : ↥(vertices n) ↦ y.val ∉ vertices 0)]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
    obtain ⟨h₀, h₁⟩ := hs y.property
    rw [abs_mul, abs_of_nonneg h₀]
    exact mul_le_of_le_one_left (abs_nonneg _) h₁
  · intro y _ hy hy₀
    refine hy ?_
    rw [hu (monotone_vertices (Nat.zero_le m) hy₀), Pi.single_eq_of_ne, zero_mul]
    exact fun hyx ↦ hx (hyx ▸ hy₀)

/-- A harmonic function continuous on `K` satisfies `Δf = 0` on `K`. -/
theorem IsHarmonic.isLaplacianOn_zero (hf : IsHarmonic f) (hc : ContinuousOn f K) :
    IsLaplacianOn K f 0 := by
  refine isLaplacianOn_def.2 ⟨hc, continuousOn_const, fun ε hε ↦ ⟨0, fun m _ x hx ↦ ?_⟩⟩
  rw [(ElectricalNetwork.harmonicAt_iff_laplacian_mulVec_apply_eq_zero _).1
    (isHarmonic_def.1 hf m x hx)]
  simpa using hε.le

/-- A function with `Δf = 0` on some set `K` is harmonic: its level Laplacians vanish at the
non-corner vertices of every level. -/
theorem IsLaplacianOn.isHarmonic (hf : IsLaplacianOn K f 0) : IsHarmonic f := by
  classical
  refine isHarmonic_def.2 fun m x hx ↦ ?_
  rw [ElectricalNetwork.harmonicAt_iff_laplacian_mulVec_apply_eq_zero, ← abs_nonpos_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨M, hM⟩ := (isLaplacianOn_def.1 hf).2.2 (ε / 2) (half_pos hε)
  set n := max m M
  have hle (y : ↥(vertices n)) (hy : y.val ∉ vertices 0) :
      |((levelNetwork n).laplacian *ᵥ fun y ↦ f y) y| ≤ ε / (3 * 3 ^ n) := by
    have h := hM n (le_max_right _ _) y hy
    rw [Pi.zero_apply, sub_zero, abs_mul, abs_neg, abs_of_pos (by positivity)] at h
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hcard : ((vertices n).card : ℝ) ≤ 3 * 3 ^ n := by
    have h : 2 * ((vertices n).card : ℝ) = 3 ^ (n + 1) + 3 := by
      exact_mod_cast two_mul_card_vertices n
    linarith [one_le_pow₀ (n := n) (show (1 : ℝ) ≤ 3 by norm_num), pow_succ (3 : ℝ) n]
  calc _ ≤ _ := abs_levelNetwork_laplacian_mulVec_le_sum (le_max_left m M) f hx
    _ ≤ ∑ _y : ↥(vertices n), ε / (3 * 3 ^ n) :=
        (Finset.sum_le_sum fun y hy ↦ hle y (Finset.mem_filter.1 hy).2).trans
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity)
    _ = (vertices n).card * (ε / (3 * 3 ^ n)) := by simp
    _ ≤ 3 * 3 ^ n * (ε / (3 * 3 ^ n)) := by gcongr
    _ = 0 + ε := by field_simp; ring

/-- **Harmonic functions are the solutions of Laplace's equation.** For `f` continuous on a set
`K`, in applications the gasket, `Δf = 0` on `K` exactly when `f` is harmonic (Kigami,
Corollary 6.10). -/
theorem isLaplacianOn_zero_iff (hc : ContinuousOn f K) : IsLaplacianOn K f 0 ↔ IsHarmonic f :=
  ⟨IsLaplacianOn.isHarmonic, fun hf ↦ hf.isLaplacianOn_zero hc⟩

/-- If `Δf = φ` on `K`, then a function `g` continuous on `K` satisfies `Δg = φ` on `K` exactly
when `g - f` is harmonic: the solutions of Poisson's equation are the translates of one solution
by the harmonic functions. -/
theorem IsLaplacianOn.isLaplacianOn_iff_isHarmonic_sub (hf : IsLaplacianOn K f φ)
    (hg : ContinuousOn g K) : IsLaplacianOn K g φ ↔ IsHarmonic (g - f) := by
  rw [← isLaplacianOn_zero_iff (hg.sub hf.continuousOn)]
  exact ⟨fun h ↦ by simpa using h.sub hf, fun h ↦ by simpa using h.add hf⟩

/-- **Uniqueness in the Dirichlet problem for Poisson's equation.** On an attractor `K` of the
Sierpiński system, two functions with the same Laplacian and the same values at the three corners
agree on `K` (Kigami, Theorem 6.9). -/
theorem IsLaplacianOn.eqOn_of_forall_corner_eq (hK : sierpinskiIFS.IsAttractor K)
    (hf : IsLaplacianOn K f φ) (hg : IsLaplacianOn K g φ)
    (h : ∀ i, f (corner i) = g (corner i)) : EqOn f g K := by
  have hd := ((hg.isLaplacianOn_iff_isHarmonic_sub hf.continuousOn).1 hf).eqOn_of_isAttractor hK
    (isHarmonic_const 0) (hf.continuousOn.sub hg.continuousOn) continuousOn_const
    fun i ↦ by simp [h i]
  exact fun x hx ↦ sub_eq_zero.1 (hd hx)

end TauCeti.SierpinskiGasket
