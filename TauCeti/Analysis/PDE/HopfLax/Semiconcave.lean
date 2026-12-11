/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, PDEAtlas Team
-/
module

public import Mathlib.Analysis.Convex.Strong
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.PDE.HopfLax.Basic
import Mathlib.Tactic.Module
import TauCeti.Analysis.Convex.Semiconcave
import TauCeti.Analysis.Convex.Strong

/-!
# Semiconcavity of the Hopf–Lax formula

For a Lagrangian `L` and an initial datum `g`, the Hopf–Lax value
`u (t, x) = inf_y (g y + t L (t⁻¹ (x - y)))` is semiconcave in `x` in two ways, which are
Lemmas 3 and 4 of Evans §3.3.3. Semiconcavity with constant `C` is signed strong concavity
`StrongConcaveOn univ (-C)`, as explained in `TauCeti.Analysis.Convex.Semiconcave`, and both
statements hold for any uniform concavity modulus `ψ`.

* Semiconcavity of the datum passes to `u (t, ·)`. Writing `y = x - z`, the value is the infimum
  over `z` of the translates `x ↦ g (x - z) + t L (t⁻¹ z)` of `g`, which keep its modulus.
* Semiconcavity of the Lagrangian with modulus `ψ` passes to `u (t, ·)` with modulus
  `r ↦ t ψ (t⁻¹ r)`, for every datum: each penalty `x ↦ g y + t L (t⁻¹ (x - y))` has it. For the
  Legendre transform `L = H*` of a `θ`-strongly convex Hamiltonian, which is semiconcave with
  constant `θ⁻¹`, this makes `u (t, ·)` semiconcave with constant `(θ t)⁻¹` for every Lipschitz
  datum.

Both need the infimum to be finite. For a Lipschitz datum it is finite at every point or at none,
and in the second case `TauCeti.hopfLax` takes the value `0` everywhere, which is semiconcave
with every nonnegative constant. So the statements for Lipschitz data need no hypothesis on the
Lagrangian, the Hamiltonian, or the space.

## Main results

* `UniformConcaveOn.hopfLax`: a uniform concavity modulus of the datum is one of `u (t, ·)`,
  whenever the infimum is finite.
* `UniformConcaveOn.hopfLax_of_lipschitzWith`: Lemma 3, a uniform concavity modulus of a Lipschitz
  datum is one of `u (t, ·)`, for every Lagrangian and every `t`.
* `UniformConcaveOn.hopfLax_of_lagrangian`: a modulus `ψ` of the Lagrangian gives the modulus
  `r ↦ t ψ (t⁻¹ r)` of `u (t, ·)`, `t ≥ 0`, whenever the infimum is finite.
* `StrongConvexOn.strongConcaveOn_hopfLax_legendreTransformToReal`: Lemma 4, for a `θ`-strongly
  convex Hamiltonian and any Lipschitz datum, `u (t, ·)` is semiconcave with constant `(θ t)⁻¹`.

## Provenance

Lemmas 3 and 4 are ported, with their authors' agreement, from PDEAtlas
(https://github.com/lean-dojo/PDEAtlas, commit 69b65dd,
`PDE/Hyperbolic/HamiltonJacobi/HopfLax/Semiconcavity.lean` and
`PDE/Hyperbolic/HamiltonJacobi/HopfLax/Semiconcavity/Hamiltonian.lean`), where they are proved as
bounds on second differences, Lemma 3 in a proper space and Lemma 4 in finite dimensions. Here
they are restated on `TauCeti.hopfLax` and proved for every convex combination.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §3.3.3, Lemmas 3 and 4.
-/

public section

noncomputable section

open Set
open scoped NNReal

namespace TauCeti

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L g : E → ℝ} {ψ : ℝ → ℝ} {t : ℝ}
  {K : ℝ≥0}

/-- Adding a constant preserves a uniform concavity modulus. -/
private theorem uniformConcaveOn_const_add {s : Set E} {f : E → ℝ}
    (hf : UniformConcaveOn s ψ f) (c : ℝ) : UniformConcaveOn s ψ fun x ↦ c + f x := by
  simpa only [zero_add, Pi.add_def] using
    (concaveOn_const c hf.1).uniformConcaveOn_zero.add hf

/-- The penalty `x ↦ t L (t⁻¹ (x - y))` of a Lagrangian with modulus `ψ` has modulus
`r ↦ t ψ (t⁻¹ r)` for `t ≥ 0`. -/
private theorem uniformConcaveOn_mul_comp_inv_smul_sub (hL : UniformConcaveOn univ ψ L)
    (ht : 0 ≤ t) (y : E) :
    UniformConcaveOn univ (fun r ↦ t * ψ (t⁻¹ * r)) fun x ↦ t * L (t⁻¹ • (x - y)) := by
  refine ⟨convex_univ, fun x _ x' _ a b ha hb hab ↦ ?_⟩
  have h := hL.2 (mem_univ (t⁻¹ • (x - y))) (mem_univ (t⁻¹ • (x' - y))) ha hb hab
  have hcomb : a • t⁻¹ • (x - y) + b • t⁻¹ • (x' - y) = t⁻¹ • (a • x + b • x' - y) := by
    obtain rfl : b = 1 - a := by linarith
    module
  have hnorm : ‖t⁻¹ • (x - y) - t⁻¹ • (x' - y)‖ = t⁻¹ * ‖x - x'‖ := by
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht)]
  rw [hcomb, hnorm] at h
  have h' := mul_le_mul_of_nonneg_left h ht
  simp only [smul_eq_mul] at h' ⊢
  linarith

/-- For a Lipschitz datum, the infimum defining the Hopf–Lax value is bounded below at every point
as soon as it is bounded below at one: translating `y` by `x₀ - x` changes `g y` by at most
`K ‖x₀ - x‖`. -/
private theorem bddBelow_range_hopfLax_of_lipschitzWith (hg : LipschitzWith K g) {x₀ : E}
    (h : BddBelow (range fun y ↦ g y + t * L (t⁻¹ • (x₀ - y)))) (x : E) :
    BddBelow (range fun y ↦ g y + t * L (t⁻¹ • (x - y))) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m - K * ‖x₀ - x‖, ?_⟩
  rintro _ ⟨y, rfl⟩
  have h₁ := hm ⟨y + (x₀ - x), rfl⟩
  have he : x₀ - (y + (x₀ - x)) = x - y := by abel
  have h₂ := hg.dist_le_mul (y + (x₀ - x)) y
  rw [dist_self_add_left, Real.dist_eq] at h₂
  simp only [he] at h₁
  dsimp only
  linarith [le_abs_self (g (y + (x₀ - x)) - g y)]

/-- If the infimum defining the Hopf–Lax value of a Lipschitz datum is unbounded below at one
point, the value is `0` everywhere. -/
private theorem hopfLax_eq_zero_of_lipschitzWith (hg : LipschitzWith K g) {x₀ : E}
    (h : ¬BddBelow (range fun y ↦ g y + t * L (t⁻¹ • (x₀ - y)))) : hopfLax L g t = 0 :=
  funext fun x ↦ by
    rw [hopfLax_def, Pi.zero_apply]
    exact Real.iInf_of_not_bddBelow fun hb ↦
      h (bddBelow_range_hopfLax_of_lipschitzWith hg hb x₀)

/-- A Lipschitz function on the whole space has no positive uniform concavity modulus. With
`w = (y - x) / 2` and `φ k = g (x + k w)`, the modulus bounds the second differences of `φ` by
`-ψ ‖x - y‖ / 2`, and the first differences of `φ` are bounded by `K ‖w‖`. -/
private theorem apply_norm_sub_nonpos_of_lipschitzWith (hgc : UniformConcaveOn univ ψ g)
    (hg : LipschitzWith K g) (x y : E) : ψ ‖x - y‖ ≤ 0 := by
  set w : E := (2⁻¹ : ℝ) • (y - x) with hw
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℝ, ∀ k, φ k = g (x + (k : ℝ) • w) := ⟨_, fun _ ↦ rfl⟩
  have hgap (k : ℕ) : φ (k + 1 + 1) - 2 * φ (k + 1) + φ k ≤ -(ψ ‖x - y‖ / 2) := by
    have h := hgc.2 (mem_univ (x + (k : ℝ) • w)) (mem_univ (x + ((k + 1 + 1 : ℕ) : ℝ) • w))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hm : (1 / 2 : ℝ) • (x + (k : ℝ) • w) + (1 / 2 : ℝ) • (x + ((k + 1 + 1 : ℕ) : ℝ) • w) =
        x + ((k + 1 : ℕ) : ℝ) • w := by
      push_cast
      module
    have hd : x + (k : ℝ) • w - (x + ((k + 1 + 1 : ℕ) : ℝ) • w) = x - y := by
      rw [hw]
      push_cast
      module
    rw [hm, hd] at h
    simp only [smul_eq_mul] at h
    rw [hφ, hφ, hφ]
    linarith
  have hdiff (n : ℕ) : φ (n + 1) - φ n ≤ φ 1 - φ 0 - n * (ψ ‖x - y‖ / 2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith [hgap n]
  have hlip (k : ℕ) : |φ (k + 1) - φ k| ≤ K * ‖w‖ := by
    have h := hg.dist_le_mul (x + ((k + 1 : ℕ) : ℝ) • w) (x + (k : ℝ) • w)
    rw [Real.dist_eq, dist_add_left, dist_eq_norm, ← sub_smul, Nat.cast_succ,
      add_sub_cancel_left, one_smul] at h
    rwa [hφ, hφ, Nat.cast_succ]
  have h₀ := hlip 0
  rw [zero_add] at h₀
  by_contra! hpos
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * K * ‖w‖ / ψ ‖x - y‖)
  rw [div_lt_iff₀ hpos] at hn
  linarith [hdiff n, (abs_le.1 (hlip n)).1, (abs_le.1 h₀).2]

/-- A uniform concavity modulus of the datum `g` is one of the Hopf–Lax value `u (t, ·)`, whenever
the infimum defining it is finite. Semiconcavity with constant `C` is the modulus
`r ↦ -C / 2 * r ^ 2`. -/
theorem _root_.UniformConcaveOn.hopfLax (hg : UniformConcaveOn univ ψ g)
    (hb : ∀ x, BddBelow (range fun y ↦ g y + t * L (t⁻¹ • (x - y)))) :
    UniformConcaveOn univ ψ (TauCeti.hopfLax L g t) := by
  -- With `y = x - z`, the value is an infimum of translates of `g` plus constants.
  have hre (x : E) : TauCeti.hopfLax L g t x = ⨅ z, g (x - z) + t * L (t⁻¹ • z) := by
    rw [hopfLax_def]
    exact ((Equiv.subLeft x).iInf_congr fun z ↦ by rw [Equiv.subLeft_apply, sub_sub_cancel]).symm
  have hbz (x : E) : BddBelow (range fun z ↦ g (x - z) + t * L (t⁻¹ • z)) := by
    refine (hb x).mono ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨x - z, by simp only [sub_sub_cancel]⟩
  have hf (z : E) : UniformConcaveOn univ ψ fun x ↦ g (x - z) + t * L (t⁻¹ • z) := by
    simpa only [add_comm (t * L (t⁻¹ • z))] using
      uniformConcaveOn_const_add (hg.comp_sub convex_univ z fun _ _ ↦ mem_univ _)
        (t * L (t⁻¹ • z))
  exact (uniformConcaveOn_ciInf hf fun x _ ↦ hbz x).congr fun x _ ↦ (hre x).symm

/-- **Lemma 3 of Evans §3.3.3.** A uniform concavity modulus of a Lipschitz datum `g` is one of the
Hopf–Lax value `u (t, ·)`, for every Lagrangian and every `t`; in particular, if `g` is
semiconcave with constant `C`, so is `u (t, ·)`. -/
theorem _root_.UniformConcaveOn.hopfLax_of_lipschitzWith (hgc : UniformConcaveOn univ ψ g)
    (hg : LipschitzWith K g) : UniformConcaveOn univ ψ (TauCeti.hopfLax L g t) := by
  by_cases hb : ∀ x, BddBelow (range fun y ↦ g y + t * L (t⁻¹ • (x - y)))
  · exact hgc.hopfLax hb
  obtain ⟨x₀, h₀⟩ := not_forall.1 hb
  rw [hopfLax_eq_zero_of_lipschitzWith hg h₀]
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [Pi.zero_apply, smul_zero, zero_add]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hb)
    (apply_norm_sub_nonpos_of_lipschitzWith hgc hg x y)

/-- **Semiconcavity from the Lagrangian.** If the Lagrangian has a uniform concavity modulus `ψ`,
then for `t ≥ 0` the Hopf–Lax value `u (t, ·)` of every datum has modulus `r ↦ t ψ (t⁻¹ r)`,
whenever the infimum defining it is finite. -/
theorem _root_.UniformConcaveOn.hopfLax_of_lagrangian (hL : UniformConcaveOn univ ψ L)
    (ht : 0 ≤ t) (hb : ∀ x, BddBelow (range fun y ↦ g y + t * L (t⁻¹ • (x - y)))) :
    UniformConcaveOn univ (fun r ↦ t * ψ (t⁻¹ * r)) (TauCeti.hopfLax L g t) :=
  (uniformConcaveOn_ciInf
    (fun y ↦ uniformConcaveOn_const_add (uniformConcaveOn_mul_comp_inv_smul_sub hL ht y) (g y))
    fun x _ ↦ hb x).congr fun x _ ↦ (hopfLax_def L g t x).symm

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {g H : E → ℝ} {K : ℝ≥0}
  {t θ : ℝ}

/-- **Lemma 4 of Evans §3.3.3.** Let `H` be a `θ`-strongly convex Hamiltonian on a real inner
product space, `θ > 0`, and `g` a Lipschitz datum. Then for every `t ≥ 0` the Hopf–Lax value
`u (t, ·)` of `g` for the Lagrangian `H*` is semiconcave with constant `(θ t)⁻¹`. -/
theorem _root_.StrongConvexOn.strongConcaveOn_hopfLax_legendreTransformToReal
    (hH : StrongConvexOn univ θ H) (hθ : 0 < θ) (hg : LipschitzWith K g) (ht : 0 ≤ t) :
    StrongConcaveOn univ (-(θ * t)⁻¹) (hopfLax (legendreTransformToReal H) g t) := by
  by_cases hb : ∀ x, BddBelow (range fun y ↦ g y + t * legendreTransformToReal H (t⁻¹ • (x - y)))
  · have hψ : (fun r ↦ t * (-θ⁻¹ / 2 * (t⁻¹ * r) ^ 2)) = fun r ↦ -(θ * t)⁻¹ / 2 * r ^ 2 := by
      funext r
      rcases eq_or_ne t 0 with rfl | ht₀
      · simp
      have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht₀
      rw [mul_inv]
      linear_combination (-θ⁻¹ / 2 * t⁻¹ * r ^ 2) * htt
    rw [strongConcaveOn_iff_uniformConcaveOn, ← hψ]
    exact (hH.strongConcaveOn_legendreTransformToReal hθ).hopfLax_of_lagrangian ht hb
  obtain ⟨x₀, h₀⟩ := not_forall.1 hb
  rw [hopfLax_eq_zero_of_lipschitzWith hg h₀]
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [Pi.zero_apply, smul_zero, zero_add]
  have := mul_nonneg (mul_nonneg ha hb) (mul_nonneg
    (div_nonneg (inv_nonneg.2 (mul_nonneg hθ.le ht)) zero_le_two) (sq_nonneg ‖x - y‖))
  linarith

end InnerProduct

end TauCeti
