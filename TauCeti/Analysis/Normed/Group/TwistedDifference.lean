/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Surjectivity of a twisted difference `φ - c • ρ` between two spaces

Let `φ, ρ : V → W` be continuous additive maps from a complete normed group `V` to a normed group
`W`, and let `μ` be an automorphism of `V` and `W`, compatible with `φ` and `ρ`, which scales the
norm of `V` by a factor `0 < r < 1`. The equation `φ x - ρ (μ x) = y` is solved by two series.

* If `y = φ (a 0)` and `φ (a (j + 1)) = ρ (a j)` for a bounded sequence `a` in `V`, a solution is
  `∑ μ ^ j (a j)`.
* If `y = ρ (b 0)` and `ρ (b (j + 1)) = φ (b j)` for a sequence `b` in `V` with
  `‖b j‖ ≤ C * t ^ j` and `t < r`, a solution is `-∑ μ ^ (-j - 1) (b j)`.

If `ρ` is an inclusion, `a j` is `φ ^ (-j - 1)` of the first part of `y`, and `b j` is `φ ^ j` of
the second part. The maps `φ` and `ρ` have the same source and the same target, but these are
different spaces, so `φ` need not be an endomorphism of a normed space.

## The example of the Fargues–Fontaine curve

Let `S = Spa(R, R⁺)` be an affinoid perfectoid space over `𝔽_q` with a pseudouniformizer `ϖ`, and
let `B_I` be the Banach algebra of functions on the annulus `Y_{S,I}` for a compact interval
`I ⊆ (0, ∞)`. The Frobenius changes the radius, so it is no endomorphism of `B_I`. The curve is
glued from `Y_{S,[1,q]}` along `φ : Y_{S,[1,1]} ≅ Y_{S,[q,q]}`. So the spaces are `V = B_{[1,q]}`
and `W = B_{[1,1]}`, the map `ρ` is the restriction, `φ` is the Frobenius `B_{[1,q]} → B_{[1,1]}`,
and `μ` is multiplication by `π ^ n` with `n > 0`. The surjectivity of `φ - π ^ n • ρ` gives
`H¹(X_S, 𝒪(n)) = 0`. In the cited proof, `y` is a sum of an element of `B_{[0,1]}[1/π]`, which has
the bounded sequence `a`, and an element of `[ϖ] B_{[1,∞]}`, which has the decaying sequence `b`.
Here `B_{[0,1]}` and `B_{[1,∞]}` are the functions on the affinoid subsets `|π| ≤ |[ϖ]| ≠ 0` and
`|[ϖ]| ≤ |π| ≠ 0` of `Spa W_{𝒪_E}(R⁺)`.

This file contains only the summation of the two series. It does not construct the rings `B_I`,
and it does not prove the decomposition of `y`.

## Main results

* `TauCeti.surjective_sub_of_norm_eq_mul`: surjectivity of `x ↦ φ x - ρ (μ x)` for additive maps.
* `TauCeti.surjective_sub_smul_of_norm_lt_one`: surjectivity of `x ↦ φ x - c • ρ x` for continuous
  linear maps between normed spaces and a scalar `c` with `0 < ‖c‖ < 1`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), proof of Proposition II.2.5 (iii).
-/

public section

namespace TauCeti

/-- One of the two series: if `φ (a (j + 1)) = ρ (a j)` and `‖a j‖ ≤ C * t ^ j`, where `μ` scales
the norm by `r` and `r * t < 1`, then `x = ∑ μ ^ j (a j)` solves `φ x - ρ (μ x) = φ (a 0)`. -/
private lemma exists_sub_eq_of_norm_le {V W : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    [NormedAddCommGroup W] (φ ρ : V →+ W) (hφ : Continuous φ) (hρ : Continuous ρ)
    (μ : V ≃+ V) (ν : W ≃+ W) (hφμ : Function.Semiconj φ μ ν) (hρμ : Function.Semiconj ρ μ ν)
    {r t C : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hrt : r * t < 1) (hμ : ∀ x, ‖μ x‖ = r * ‖x‖)
    (a : ℕ → V) (ha : ∀ j, φ (a (j + 1)) = ρ (a j)) (haC : ∀ j, ‖a j‖ ≤ C * t ^ j) :
    ∃ x, φ x - ρ (μ x) = φ (a 0) := by
  have hpow : ∀ (j : ℕ) (x : V), ‖μ^[j] x‖ = r ^ j * ‖x‖ := by
    intro j x
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', hμ, ih, pow_succ', mul_assoc]
  let f : ℕ → V := fun j => μ^[j] (a j)
  have hf : Summable f := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (mul_nonneg hr ht) hrt).mul_left C) fun j => ?_
    calc ‖f j‖ = r ^ j * ‖a j‖ := hpow _ _
      _ ≤ r ^ j * (C * t ^ j) := by gcongr; exact haC j
      _ = C * (r * t) ^ j := by rw [mul_pow]; ring
  have hstep : ∀ j, φ (f (j + 1)) = ρ (μ (f j)) := fun j => by
    simp only [f]
    rw [(hφμ.iterate_right (j + 1)).eq, ha, ← (hρμ.iterate_right (j + 1)).eq,
      Function.iterate_succ_apply']
  have hρμcont : Continuous (ρ.comp μ.toAddMonoidHom) :=
    hρ.comp (AddMonoidHomClass.continuous_of_bound μ r fun x => (hμ x).le)
  refine ⟨∑' j, f j, sub_eq_of_eq_add ?_⟩
  refine (hf.map_tsum φ hφ).trans ((hf.map φ hφ).tsum_eq_zero_add.trans ?_)
  exact congrArg (φ (a 0) + ·)
    ((tsum_congr hstep).trans (hf.map_tsum (ρ.comp μ.toAddMonoidHom) hρμcont).symm)

/-- Let `φ, ρ : V → W` be continuous additive maps of normed groups with `V` complete. Let `μ` and
`ν` be additive automorphisms of `V` and `W` with `φ ∘ μ = ν ∘ φ` and `ρ ∘ μ = ν ∘ ρ`, and suppose
that `‖μ x‖ = r * ‖x‖` on `V`, where `0 < r < 1`. If every `y : W` is a sum `φ (a 0) + ρ (b 0)` for
a bounded sequence `a` with `φ (a (j + 1)) = ρ (a j)` and a sequence `b` with
`ρ (b (j + 1)) = φ (b j)` and `‖b j‖ ≤ C * t ^ j` for some `0 ≤ t < r`, then
`x ↦ φ x - ρ (μ x)` is surjective. -/
theorem surjective_sub_of_norm_eq_mul {V W : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    [NormedAddCommGroup W] (φ ρ : V →+ W) (hφ : Continuous φ) (hρ : Continuous ρ)
    (μ : V ≃+ V) (ν : W ≃+ W) (hφμ : Function.Semiconj φ μ ν) (hρμ : Function.Semiconj ρ μ ν)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hμ : ∀ x, ‖μ x‖ = r * ‖x‖)
    (h : ∀ y : W, ∃ (a b : ℕ → V) (C t : ℝ), y = φ (a 0) + ρ (b 0) ∧ 0 ≤ t ∧ t < r ∧
      (∀ j, φ (a (j + 1)) = ρ (a j)) ∧ (∀ j, ‖a j‖ ≤ C) ∧
      (∀ j, ρ (b (j + 1)) = φ (b j)) ∧ ∀ j, ‖b j‖ ≤ C * t ^ j) :
    Function.Surjective fun x => φ x - ρ (μ x) := by
  intro y
  obtain ⟨a, b, C, t, rfl, ht0, htr, ha, haC, hb, hbC⟩ := h y
  obtain ⟨x, hx⟩ := exists_sub_eq_of_norm_le φ ρ hφ hρ μ ν hφμ hρμ hr0.le zero_le_one
    (by rwa [mul_one]) hμ a ha (by simpa using haC)
  -- the second part is the first one for `ρ`, `φ` and `μ.symm`
  obtain ⟨z, hz⟩ := exists_sub_eq_of_norm_le ρ φ hρ hφ μ.symm ν.symm
    (hρμ.inverses_right μ.apply_symm_apply ν.symm_apply_apply)
    (hφμ.inverses_right μ.apply_symm_apply ν.symm_apply_apply) (inv_nonneg.2 hr0.le) ht0
    ((inv_mul_lt_one₀ hr0).2 htr)
    (fun x => by rw [eq_inv_mul_iff_mul_eq₀ hr0.ne', ← hμ, μ.apply_symm_apply]) b hb hbC
  refine ⟨x - μ.symm z, ?_⟩
  simp only [map_sub, μ.apply_symm_apply, ← hx, ← hz]
  abel

/-- Let `φ, ρ : V → W` be continuous linear maps of normed spaces over a normed field `E` with `V`
complete, and let `c : E` with `0 < ‖c‖ < 1`. If every `y : W` is a sum `φ (a 0) + ρ (b 0)` for a
bounded sequence `a` with `φ (a (j + 1)) = ρ (a j)` and a sequence `b` with
`ρ (b (j + 1)) = φ (b j)` and `‖b j‖ ≤ C * t ^ j` for some `0 ≤ t < ‖c‖`, then
`x ↦ φ x - c • ρ x` is surjective. -/
theorem surjective_sub_smul_of_norm_lt_one {E V W : Type*} [NormedField E] [NormedAddCommGroup V]
    [NormedSpace E V] [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace E W]
    (φ ρ : V →L[E] W) {c : E} (hc0 : c ≠ 0) (hc1 : ‖c‖ < 1)
    (h : ∀ y : W, ∃ (a b : ℕ → V) (C t : ℝ), y = φ (a 0) + ρ (b 0) ∧ 0 ≤ t ∧ t < ‖c‖ ∧
      (∀ j, φ (a (j + 1)) = ρ (a j)) ∧ (∀ j, ‖a j‖ ≤ C) ∧
      (∀ j, ρ (b (j + 1)) = φ (b j)) ∧ ∀ j, ‖b j‖ ≤ C * t ^ j) :
    Function.Surjective fun x => φ x - c • ρ x := by
  have := surjective_sub_of_norm_eq_mul (φ : V →+ W) (ρ : V →+ W) φ.continuous ρ.continuous
    (DistribMulAction.toAddEquiv V (Units.mk0 c hc0))
    (DistribMulAction.toAddEquiv W (Units.mk0 c hc0)) (fun x => φ.map_smul c x)
    (fun x => ρ.map_smul c x) (norm_pos_iff.2 hc0) hc1 (fun x => norm_smul c x) h
  intro y
  obtain ⟨x, hx⟩ := this y
  exact ⟨x, by simpa [Units.smul_def] using hx⟩

end TauCeti
