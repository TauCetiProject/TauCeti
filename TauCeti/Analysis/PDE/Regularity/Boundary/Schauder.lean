/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.FlatBoundary
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.MetricSpace.Holder

/-!
# Schauder estimates on half-balls for divergence-form equations

Let `H = {x | c₀ < ⟪x, ν⟫}` be an open half-space in `ℝ^{n+1}`, let `z₀` be a point, in the main
case on the boundary hyperplane `∂H`, and let `u ∈ H¹(U)`, `B(z₀, R) ⊆ U`, vanish on `U ∖ H` and
solve

`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly on `U ∩ H`,

that is `∫ ⟨a ∇u, ∇φ⟩ = ∫ ⟨G, ∇φ⟩ + ∫ f φ` for every test function `φ` on `U ∩ H`. So `u` has zero
boundary values on the flat part `B(z₀, R) ∩ ∂H` of the boundary. Suppose that `a` is uniformly
elliptic with constants `λ`, `Λ` on `B(z₀, R)`, that `a` and `G` are `α`-Hölder there with
constants `K_a` and `K_G`, where `K_a R^α ≤ M`, and that `f ∈ L^q(B(z₀, R) ∩ H)`. This file proves
the `C^{1,γ}` estimate on the half-ball: for `0 < γ < 1` with `γ ≤ α` and `γ ≤ 1 - (n + 1) / q`, the
precise representative of `∇u` for the Lebesgue measure on `H` is `γ`-Hölder on
`B(z₀, R / 4) ∩ closure H` with constant

`C (K_G R^{α-γ} + R^{1-(n+1)/q-γ} ‖f‖_{L^q(B_R⁺)} + R^{-(n+1)/2-γ} ‖∇u‖_{L²(B_R⁺)})`,

with `B_R⁺ = B(z₀, R) ∩ H`, where `C` depends only on `n`, `α`, `γ`, `q`, `λ`, `Λ` and `M`
(`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_restrict_gradient_of_holderOnWith`).

It is the estimate of `TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.FlatBoundary` on a
subset `S` of the closed half-space, applied to the restriction of `u` to `B(z₀, R)` with
`S = B(z₀, R / 4) ∩ closure H`, whose thickening of radius `3 R / 4` lies in `B(z₀, R)`. The energy
is that of `∇u` on the half-ball alone, since `∇u = 0` almost everywhere where `u = 0`.

## Main declarations

All in the `TauCeti.PDE` namespace.

* `exists_holderOnWith_preciseRepresentative_restrict_gradient_of_holderOnWith`: the `C^{1,γ}`
  estimate on a half-ball.

## References

* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Chapter 5.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.33.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace TauCeti.MeasureTheory
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti

namespace PDE

variable {n : ℕ}

/-- If `u ∈ H¹(U)` vanishes on `U ∖ H` and `B ⊆ U`, then the `L²` norm of the gradient of the
restriction of `u` to `B` is the `L²` norm of `∇u` over `B ∩ H`. -/
private theorem norm_gradient_restrictL_eq_sqrt_setIntegral_inter
    {U H B : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hB : B ≤ U) {u : W1p volume U 2}
    (hvan : ∀ᵐ x ∂volume.restrict U, x ∉ H → W1p.value u x = 0) :
    ‖W1p.gradient (W1p.restrictL hB u)‖ =
      √(∫ x in (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ H, ‖W1p.gradient u x‖ ^ 2) := by
  have hzero : ∀ᵐ x ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      x ∉ H → W1p.gradient u x = 0 := by
    refine ae_restrict_of_ae_restrict_of_subset hB ?_
    filter_upwards [hvan, W1p.gradient_ae_eq_zero_on_level_set ENNReal.ofNat_ne_top u 0]
      with x hx h0 hxH using h0 (hx hxH)
  rw [← Real.sqrt_sq (norm_nonneg (W1p.gradient _)),
    Lp.norm_sq_eq_integral_of_ae_eq (W1p.gradient_restrictL_ae hB u)]
  congr 1
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    B.isOpen.measurableSet.nullMeasurableSet inter_subset_left ?_
  filter_upwards [(ae_restrict_iff' B.isOpen.measurableSet).1 hzero] with x hx hxd
  simp [hx hxd.1 fun hxH => hxd.2 ⟨hxd.1, hxH⟩]

/-- **The `C^{1,γ}` estimate up to a flat boundary for divergence-form equations.** Let `0 < γ < 1`
with `γ ≤ α`, let `0 < q ≤ ∞` and `γ ≤ 1 - (n + 1) / q`, where `(n + 1) / ∞ = 0`. There is a
constant `C`, depending only on `n`, `α`, `γ`, `q`, `λ`, `Λ` and `M`, such that the following holds.
Let `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, let `z₀` be any point, in the main case on `∂H`, and let
`u ∈ H¹(U)`, `B(z₀, R) ⊆ U`, vanish on `U ∖ H` and solve `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly on
`U ∩ H`, that is `∫ ⟨a ∇u, ∇φ⟩ = ∫ ⟨G, ∇φ⟩ + ∫ f φ` for every test function `φ` on `U ∩ H`. Let `a`
be uniformly elliptic with constants `λ`, `Λ` on `B(z₀, R)`, let `a` and `G` be `α`-Hölder there
with constants `K_a` and `K_G`, the oscillation of `a` measured in the operator norm of the attached
bilinear forms, where `K_a R^α ≤ M`, and let `f ∈ L^q(B(z₀, R) ∩ H)`. Then the precise
representative of `∇u` for the Lebesgue measure on `H` is `γ`-Hölder on
`B(z₀, R / 4) ∩ closure H`, the part of the ball in the closed half-space, with constant

`C (K_G R^{α-γ} + R^{1-(n+1)/q-γ} ‖f‖_{L^q(B_R⁺)} + R^{-(n+1)/2-γ} ‖∇u‖_{L²(B_R⁺)})`,

where `B_R⁺ = B(z₀, R) ∩ H`.

Every term scales like `[∇u]_γ`, so the estimate is invariant under dilations. The coefficients
need no symmetry. At the points of `B(z₀, R) ∩ H` the precise representative is the limit of the
averages of `∇u` over small balls, which is `∇u` almost everywhere by Lebesgue's differentiation
theorem, so `∇u` extends `γ`-Hölder continuously up to the flat part of the boundary. The largest
admissible exponent is `γ = min α (1 - (n + 1) / q)` when this is less than `1`. The hypotheses
force `q > n + 1`. -/
theorem exists_holderOnWith_preciseRepresentative_restrict_gradient_of_holderOnWith
    {α γ : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1) (hγα : γ ≤ α) {q : ℝ≥0∞} (hq : q ≠ 0)
    (hγq : (γ : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal) {lam Lam M : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {U H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
      {u : W1p volume U 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {ν z₀ : EuclideanSpace ℝ (Fin (n + 1))}
      {c₀ R : ℝ} {Ka KG : ℝ≥0},
      ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      UniformlyEllipticOn (ball z₀ R) a lam Lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (ball z₀ R) →
      HolderOnWith KG α G (ball z₀ R) → (Ka : ℝ) * R ^ (α : ℝ) ≤ M →
      MemLp f q (volume.restrict (ball z₀ R ∩ H)) →
      (∀ᵐ x ∂volume.restrict U, x ∉ H → W1p.value u x = 0) →
      (∀ φ : 𝓓(U ⊓ H, ℝ), energyFormH1 a 0 0 (W1p.restrictL inf_le_left u)
          (W1p.ofTestFunctionₗ volume (U ⊓ H) 2 φ) =
        (∫ x in U ⊓ H, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in U ⊓ H, f x * φ x) →
      ball z₀ R ⊆ U → 0 < R →
      HolderOnWith (C * (KG * R ^ ((α : ℝ) - γ) +
          R ^ (1 - ((n : ℝ) + 1) / q.toReal - γ) *
            (eLpNorm f q (volume.restrict (ball z₀ R ∩ H))).toReal +
          R ^ (-(((n : ℝ) + 1) / 2 + γ)) *
            √(∫ x in ball z₀ R ∩ H, ‖W1p.gradient u x‖ ^ 2))).toNNReal γ
        (preciseRepresentative (volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))))
          (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))))
        (ball z₀ (R / 4) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) := by
  obtain ⟨C, hC, h⟩ :=
    exists_holderOnWith_preciseRepresentative_restrict_gradient_of_holderOnWith_of_memLp (n := n)
      hγ hγ1 hγα hq hγq (lam := lam) (Lam := Lam) (M := M)
  -- The estimate is applied with the radius `3 R / 4`; `k` is the loss in the energy term.
  set k : ℝ := (3 / 4) ^ (-(((n : ℝ) + 1) / 2 + γ))
  have hk1 : 1 ≤ k := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num)
    (neg_nonpos.2 (by positivity))
  refine ⟨C * k, by positivity, ?_⟩
  intro U H u a G f ν z₀ c₀ R Ka KG hν hH hell haK hGK hM hf hvan hu hU hR
  set S := ball z₀ (R / 4) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}
  have hth : thickening (3 / 4 * R) S ⊆ ball z₀ R :=
    (thickening_subset_of_subset _ inter_subset_left).trans
      ((thickening_ball z₀ _ _).trans_eq (by ring_nf))
  let B : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball z₀ R, isOpen_ball⟩
  have hB : B ≤ U := hU
  have hR' : 3 / 4 * R ≤ R := by linarith
  have hthH := inter_subset_inter_left (H : Set (EuclideanSpace ℝ (Fin (n + 1)))) hth
  have key := h (U := B) (u := W1p.restrictL hB u) (S := S) (R := 3 / 4 * R) hν hH
    (fun _ hx => hx.2) (hell.mono_set hth) (haK.mono hth) (hGK.mono hth)
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hR' α.coe_nonneg)
      Ka.coe_nonneg).trans hM)
    (hf.mono_measure (Measure.restrict_mono hthH le_rfl))
    (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hB hvan, W1p.value_restrictL_ae hB u]
        with x hx hx' hxH using hx'.trans (hx hxH))
    (fun φ => by
      rw [W1p.restrictL_restrictL, ← W1p.restrictL_restrictL (inf_le_left : U ⊓ H ≤ U)
        (inf_le_inf_right H hB)]
      exact energyFormH1_restrictL_ofTestFunctionₗ_eq_setIntegral_inner_add_setIntegral _ hu φ)
    (by positivity) hth
  refine (key.mono_const (Real.toNNReal_le_toNNReal ?_)).congr fun x hx => ?_
  · -- Every term is monotone in the radius, except for the energy, which loses the factor `k`.
    refine (mul_le_mul_of_nonneg_left ?_ hC).trans_eq (mul_assoc _ _ _).symm
    have hE : (3 / 4 * R) ^ (-(((n : ℝ) + 1) / 2 + γ)) =
        k * R ^ (-(((n : ℝ) + 1) / 2 + γ)) := Real.mul_rpow (by norm_num) hR.le
    rw [norm_gradient_restrictL_eq_sqrt_setIntegral_inter hB hvan, hE, mul_add, mul_add,
      ← mul_assoc k (R ^ _) √_]
    refine add_le_add (add_le_add ?_ ?_) le_rfl
    · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hR'
        (sub_nonneg.2 (by exact_mod_cast hγα))) KG.coe_nonneg).trans
          (le_mul_of_one_le_left (by positivity) hk1)
    · refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hk1)
      exact mul_le_mul (Real.rpow_le_rpow (by positivity) hR' (sub_nonneg.2 hγq))
        (ENNReal.toReal_mono hf.eLpNorm_ne_top
          (eLpNorm_mono_measure f (Measure.restrict_mono hthH le_rfl)))
        ENNReal.toReal_nonneg (by positivity)
  · -- Near the points of `S` the restriction of `u` to the ball is `u`.
    refine preciseRepresentative_congr_ae_nhds
      (isOpen_ball.mem_nhds (ball_subset_ball (by linarith : R / 4 ≤ R) hx.1)) ?_
    rw [Measure.restrict_restrict isOpen_ball.measurableSet]
    exact ae_restrict_of_ae_restrict_of_subset inter_subset_left (W1p.gradient_restrictL_ae hB u)

end PDE

end TauCeti
