/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.IntervalDomain
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.FrozenCoefficient
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.LpSeminorm.HolderOnWith

/-!
# Moving an `L^q` datum into the field on the Euclidean line

Let `u ∈ H¹(Ω)` be a weak solution of `-(a u')' = f - G'` in an open set `Ω` of the Euclidean line
`EuclideanSpace ℝ (Fin 1)`, with `B(x₀, 2r) ⊆ Ω`, `a` and `G` `α`-Hölder on `B(x₀, 2r)` and
`f ∈ L^q(B(x₀, 2r))`, `q ≥ 1`. In dimension one a datum in `L^q` is the derivative of its
primitive: writing `B(x₀, 2r) = (s₀, s₁)` and `Φ(x) = ∫_{s₀}^{x} f`, regarded as a vector field on
the line, integration by parts (`TauCeti.PDE.setIntegral_mul_eq_neg_setIntegral_inner_primitive`)
gives `∫ f φ = -∫ ⟨Φ, ∇φ⟩` for every test function `φ` on `B(x₀, 2r)`. So the restriction of `u` to
`B(x₀, 2r)` solves `-(a u')' = -(G - Φ)'`, with no zeroth-order datum. By Hölder's inequality `Φ`
is `(1 - 1/q)`-Hölder with constant `‖f‖_q` (`TauCeti.PDE.holderOnWith_lineEquiv_primitive`), and
on the ball of diameter `4r` the Hölder exponents of `a`, `G` and `Φ` can all be lowered to any
`β ≤ min α (1 - 1/q)` (`HolderOnWith.of_le`), at the cost of the factors `(4r)^{α-β}` and
`(4r)^{1-1/q-β}`. The lowered constants scale back exactly:
`r^{1+β} (4r)^{α-β} K_G = 4^{α-β} r^{1+α} K_G` and
`r^{1+β} (4r)^{1-1/q-β} ‖f‖_q = 4^{1-1/q-β} r^{2-1/q} ‖f‖_q`.

The scaled divergence-form Schauder estimate on the line goes through this reduction for every
admissible `q`, that is `q > 1`, since a positive `β` with `β ≤ 1 - 1/q` needs it: the reduced
equation has no datum, and the estimate with a bounded datum applies to it; see
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le`.

## Main declarations

* `TauCeti.PDE.exists_forall_energyFormH1_restrictL_eq_and_holderOnWith`: the reduction to an
  equation with no zeroth-order datum and `β`-Hölder coefficient and field.
* `TauCeti.PDE.exists_holderOnWith_closure_and_setIntegral_mul_eq_neg_setIntegral_inner`: on a
  bounded open set `Ω` of the line, a datum in `L^q(Ω)` is minus the divergence, in the weak sense,
  of a field that is `(1 - 1/q)`-Hölder on `closure Ω`. This is the form used up to the boundary.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti

namespace PDE

/-- For `f ∈ L^q(S)`, `q ≥ 1`, where `S` is the interval domain `(s₀, s₁)`, `f` is integrable
along `(s₀, s₁)` and its primitive `Φ(x) = ∫_{s₀}^{x} f` along the unit vector of the line is
`(1 - 1/q)`-Hölder on `S` with constant `‖f‖_{L^q(S)}`. -/
private theorem intervalIntegrable_and_holderOnWith_primitive {s₀ s₁ : ℝ} (hs : s₀ < s₁)
    {S : Set (EuclideanSpace ℝ (Fin 1))} (hS : (intervalDomain s₀ s₁ : Set _) = S)
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hf : MemLp f q (volume.restrict S)) :
    IntervalIntegrable (fun t => f (lineEquiv t)) volume s₀ s₁ ∧
    HolderOnWith (eLpNorm f q (volume.restrict S)).toNNReal (1 - 1 / q.toReal).toNNReal
      (fun x => lineEquiv (∫ t in s₀..x 0, f (lineEquiv t))) S := by
  subst hS
  have hg : MemLp (fun t => f (lineEquiv t)) q (volume.restrict (Ioo s₀ s₁)) :=
    hf.comp_measurePreserving measurePreserving_lineEquiv_restrict
  have : IsFiniteMeasure (volume.restrict (Ioo s₀ s₁)) := Real.isFiniteMeasure_restrict_Ioo s₀ s₁
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le).2 (hg.integrable hq), ?_⟩
  rw [← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
    measurePreserving_lineEquiv_restrict]
  exact holderOnWith_lineEquiv_primitive hs hq hg

/-- The weak equation `-(a u')' = f - G'` on `Ω`, tested against test functions, holds for the
restriction of `u` to an interval domain `(s₀, s₁) ⊆ Ω`, tested against test functions there, in
the form `-(a u')' = -(G - Φ)'` with `Φ(x) = ∫_{s₀}^{x} f`, provided `f` is integrable along
`(s₀, s₁)`, the coefficient is essentially bounded and `G` and `Φ` are square integrable up to
constants on `(s₀, s₁)`. -/
private theorem energyFormH1_restrictL_eq_setIntegral_inner_sub_primitive
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    (hB : intervalDomain s₀ s₁ ≤ Omega)
    {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (intervalDomain s₀ s₁ : Set (EuclideanSpace ℝ (Fin 1)))))
    {u : W1p volume Omega 2} {G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      (∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) +
        ∫ x in Omega, f x * φ x)
    (hf : IntervalIntegrable (fun t => f (lineEquiv t)) volume s₀ s₁)
    {c c' : EuclideanSpace ℝ (Fin 1)}
    (hGc : MemLp (fun x => G x - c) 2
      (volume.restrict (intervalDomain s₀ s₁ : Set (EuclideanSpace ℝ (Fin 1)))))
    (hΦc : MemLp (fun x => lineEquiv (∫ t in s₀..x 0, f (lineEquiv t)) - c') 2
      (volume.restrict (intervalDomain s₀ s₁ : Set (EuclideanSpace ℝ (Fin 1)))))
    (φ : 𝓓(intervalDomain s₀ s₁, ℝ)) :
    energyFormH1 a 0 0 (W1p.restrictL hB u)
        (W1p.ofTestFunctionₗ volume (intervalDomain s₀ s₁) 2 φ) =
      (∫ x in intervalDomain s₀ s₁, ⟪G x - lineEquiv (∫ t in s₀..x 0, f (lineEquiv t)),
        ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) +
        ∫ x in intervalDomain s₀ s₁, (0 : EuclideanSpace ℝ (Fin 1) → ℝ) x * φ x := by
  set Φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x => lineEquiv (∫ t in s₀..x 0, f (lineEquiv t))
  have hfun : ((fun x => G x - c) - fun x => Φ x - c') = fun x => G x - Φ x - (c - c') := by
    funext x
    simp only [Pi.sub_apply]
    abel
  have hGΦ : MemLp (fun x => G x - Φ x - (c - c')) 2
      (volume.restrict (intervalDomain s₀ s₁ : Set (EuclideanSpace ℝ (Fin 1)))) :=
    hfun ▸ hGc.sub hΦc
  have htoLp : hGΦ.toLp = hGc.toLp - hΦc.toLp := by
    rw [← MemLp.toLp_sub]
    exact MemLp.toLp_congr _ _ (by rw [hfun])
  -- A test function on an open set `U` vanishes off `U`, so `∫_U f χ = ∫ f χ`.
  have hfint {U : Opens (EuclideanSpace ℝ (Fin 1))} (χ : 𝓓(U, ℝ)) :
      ∫ x in U, f x * χ x = ∫ x, f x * χ x := by
    simpa only [smul_eq_mul, mul_comm] using
      setIntegral_smul_eq_integral_smul (μ := volume) (w := f) χ
  -- The functional `v ↦ ∫ ⟨G - Φ, ∇v⟩` agrees with `a(u, ·)` on test functions on `(s₀, s₁)`.
  let ℓ : W1p volume (intervalDomain s₀ s₁) 2 →L[ℝ] ℝ := (innerSL ℝ hGΦ.toLp).comp W1p.gradient
  have hℓ : ∀ (φ : 𝓓(intervalDomain s₀ s₁, ℝ)) (ψ : 𝓓(Omega, ℝ)),
      (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) = φ →
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 ψ) =
        ℓ (W1p.ofTestFunctionₗ volume (intervalDomain s₀ s₁) 2 φ) := by
    intro φ ψ hψ
    simp only [ℓ, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    calc energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 ψ)
        -- The equation, with both integrals moved to the whole line.
        _ = (∫ x, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) + ∫ x, f x * ψ x := by
          rw [hu ψ, hfint ψ,
            ψ.setIntegral_inner_gradient_eq_integral_inner_gradient G ψ.tsupport_subset]
        -- Since `ψ = φ`, both integrals live on `(s₀, s₁)`.
        _ = (∫ x in intervalDomain s₀ s₁, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) +
            ∫ x in intervalDomain s₀ s₁, f x * φ x := by
          rw [hψ, ← hfint φ,
            φ.setIntegral_inner_gradient_eq_integral_inner_gradient G φ.tsupport_subset]
        -- Integration by parts against the primitive `Φ`.
        _ = (∫ x in intervalDomain s₀ s₁, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) -
            ∫ x in intervalDomain s₀ s₁, ⟪Φ x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ := by
          rw [setIntegral_mul_eq_neg_setIntegral_inner_primitive hs hf φ, ← sub_eq_add_neg]
        -- The pairing of `G - Φ` with `∇φ`, up to the constants `c` and `c'`.
        _ = ⟪hGΦ.toLp, W1p.gradient (W1p.ofTestFunctionₗ volume (intervalDomain s₀ s₁) 2 φ)⟫_ℝ := by
          rw [htoLp, inner_sub_left, inner_toLp_gradient_ofTestFunctionₗ hGc φ,
            inner_toLp_gradient_ofTestFunctionₗ hΦc φ]
  refine (energyFormH1_restrictL_eq_of_forall_testFunction hB ha ℓ hℓ
    ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩).trans ?_
  simp only [ℓ, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [inner_toLp_gradient_ofTestFunctionₗ hGΦ φ]
  simp [Φ]

/-- The scaling of the lowered Hölder constants: with `γ = 1 - 1/q`,
`r^{1+β} (K (4r)^{α-β} + N (4r)^{γ-β}) = 4^{α-β} r^{1+α} K + 4^{γ-β} r^{1+γ} N`. -/
private theorem rpow_mul_mul_rpow_add_mul_rpow {r : ℝ} (hr : 0 < r) (α β γ K N : ℝ) :
    r ^ (1 + β) * (K * (4 * r) ^ (α - β) + N * (4 * r) ^ (γ - β)) =
      4 ^ (α - β) * (r ^ (1 + α) * K) + 4 ^ (γ - β) * (r ^ (1 + γ) * N) := by
  rw [Real.mul_rpow (by norm_num) hr.le, Real.mul_rpow (by norm_num) hr.le]
  have h₁ : r ^ (1 + β) * r ^ (α - β) = r ^ (1 + α) := by
    rw [← Real.rpow_add hr]
    ring_nf
  have h₂ : r ^ (1 + β) * r ^ (γ - β) = r ^ (1 + γ) := by
    rw [← Real.rpow_add hr]
    ring_nf
  linear_combination (4 ^ (α - β) * K) * h₁ + (4 ^ (γ - β) * N) * h₂

/-- The scaling of the lowered Hölder constant of the coefficient: if `K r^α ≤ M`, then
`K (4r)^{α-β} r^β = 4^{α-β} K r^α ≤ 4^{α-β} M`. -/
private theorem mul_mul_rpow_sub_mul_rpow_le {r K M α β : ℝ} (hr : 0 < r)
    (hM : K * r ^ α ≤ M) : K * (4 * r) ^ (α - β) * r ^ β ≤ 4 ^ (α - β) * M := by
  have h₁ : r ^ (α - β) * r ^ β = r ^ α := by rw [← Real.rpow_add hr, sub_add_cancel]
  calc K * (4 * r) ^ (α - β) * r ^ β = 4 ^ (α - β) * (K * r ^ α) := by
        rw [Real.mul_rpow (by norm_num) hr.le, ← h₁]
        ring
    _ ≤ 4 ^ (α - β) * M := mul_le_mul_of_nonneg_left hM (by positivity)

/-- **The reduction to an equation with no datum.** Let `0 < β ≤ α`, `1 ≤ q` and
`β ≤ 1 - 1/q`. Let `Ω` be an open set of the Euclidean line, let `r > 0` with `B(x₀, 2r) ⊆ Ω`, and
let `u ∈ H¹(Ω)` solve `-(a u')' = f - G'` weakly in `Ω`, that is
`∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩ + ∫_Ω f φ` for every test function `φ` on `Ω`. Suppose that `a` is
uniformly elliptic with constants `λ`, `Λ` on `B(x₀, 2r)`, that `a` (through its bilinear forms)
and `G` are `α`-Hölder on `B(x₀, 2r)` with constants `K_a` and `K_G`, where `K_a r^α ≤ M`, and
that `f ∈ L^q(B(x₀, 2r))`. Then the interval domain `(x₀ 0 - 2r, x₀ 0 + 2r)` equals
`B(x₀, 2r)`, it lies in `Ω`, and there are a field `G'` and constants `Ka'`, `KG'` with:

* `a` is `β`-Hölder on `B(x₀, 2r)` with constant `Ka'`, and `Ka' r^β ≤ 4^{α-β} M`;
* `G'` is `β`-Hölder on `B(x₀, 2r)` with constant `KG'`, and
  `r^{1+β} KG' = 4^{α-β} r^{1+α} K_G + 4^{1-1/q-β} r^{2-1/q} ‖f‖_{L^q(B(x₀, 2r))}`;
* the restriction of `u` to the interval domain solves `-(a u')' = -(G')'` there, with zero datum:
  `∫ ⟨a ∇u, ∇φ⟩ = ∫ ⟨G', ∇φ⟩ + ∫ 0 · φ` over it for every test function `φ` on it.

The proof takes `G' = G - Φ`, where `Φ(x) = ∫_{x₀ 0 - 2r}^{x 0} f` along the line. -/
theorem exists_forall_energyFormH1_restrictL_eq_and_holderOnWith
    {α β : ℝ≥0} (hβ : 0 < β) (hβα : β ≤ α) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hβq : (β : ℝ) ≤ 1 - 1 / q.toReal) {lam Lam M : ℝ}
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} {u : W1p volume Omega 2}
    {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    {G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} {Ka KG : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin 1)} {r : ℝ}
    (h : UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam)
    (haK : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (ball x₀ (2 * r)))
    (hGK : HolderOnWith KG α G (ball x₀ (2 * r))) (hM : (Ka : ℝ) * r ^ (α : ℝ) ≤ M)
    (hf : MemLp f q (volume.restrict (ball x₀ (2 * r))))
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      (∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) +
        ∫ x in Omega, f x * φ x)
    (hr : 0 < r) (hball : ball x₀ (2 * r) ⊆ Omega) :
    (intervalDomain (x₀ 0 - 2 * r) (x₀ 0 + 2 * r) : Set (EuclideanSpace ℝ (Fin 1))) =
      ball x₀ (2 * r) ∧
    ∃ (hB : intervalDomain (x₀ 0 - 2 * r) (x₀ 0 + 2 * r) ≤ Omega)
      (G' : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (Ka' KG' : ℝ≥0),
      HolderOnWith Ka' β (fun x => matrixBilinearForm (a x)) (ball x₀ (2 * r)) ∧
      (Ka' : ℝ) * r ^ (β : ℝ) ≤ 4 ^ ((α : ℝ) - β) * M ∧
      HolderOnWith KG' β G' (ball x₀ (2 * r)) ∧
      r ^ (1 + (β : ℝ)) * KG' = 4 ^ ((α : ℝ) - β) * (r ^ (1 + (α : ℝ)) * KG) +
        4 ^ (1 - 1 / q.toReal - β) * (r ^ (2 - 1 / q.toReal) *
          (eLpNorm f q (volume.restrict (ball x₀ (2 * r)))).toReal) ∧
      ∀ φ : 𝓓(intervalDomain (x₀ 0 - 2 * r) (x₀ 0 + 2 * r), ℝ),
        energyFormH1 a 0 0 (W1p.restrictL hB u)
            (W1p.ofTestFunctionₗ volume (intervalDomain (x₀ 0 - 2 * r) (x₀ 0 + 2 * r)) 2 φ) =
          (∫ x in intervalDomain (x₀ 0 - 2 * r) (x₀ 0 + 2 * r),
            ⟪G' x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) +
            ∫ x in intervalDomain (x₀ 0 - 2 * r) (x₀ 0 + 2 * r),
              (0 : EuclideanSpace ℝ (Fin 1) → ℝ) x * φ x := by
  set s₀ := x₀ 0 - 2 * r
  set s₁ := x₀ 0 + 2 * r
  have hs : s₀ < s₁ := by simp only [s₀, s₁]; linarith
  have hα : 0 < α := hβ.trans_le hβα
  have hγ : 0 ≤ 1 - 1 / q.toReal := ENNReal.one_sub_one_div_toReal_nonneg hq
  have hID : (intervalDomain s₀ s₁ : Set (EuclideanSpace ℝ (Fin 1))) = ball x₀ (2 * r) := by
    rw [coe_intervalDomain_eq_ball, show (s₀ + s₁) / 2 = x₀ 0 by simp only [s₀, s₁]; ring,
      show (s₁ - s₀) / 2 = 2 * r by simp only [s₀, s₁]; ring, lineEquiv_ofLp_zero]
  have hB : intervalDomain s₀ s₁ ≤ Omega := by
    rw [← SetLike.coe_subset_coe, hID]
    exact hball
  refine ⟨hID, hB, ?_⟩
  -- The ball `B(x₀, 2r)` has diameter at most `4r`, so Hölder exponents can be lowered to `β`.
  have hdiam : ∀ x ∈ ball x₀ (2 * r), ∀ y ∈ ball x₀ (2 * r), edist x y ≤ (4 * r).toNNReal :=
    fun x hx y hy => by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (by
        linarith [dist_triangle_right x y x₀, mem_ball.1 hx, mem_ball.1 hy])
  have h4r : ((4 * r).toNNReal : ℝ) = 4 * r := Real.coe_toNNReal _ (by positivity)
  -- The primitive `Φ` of `f` along the line.
  obtain ⟨hgi, hΦ⟩ := intervalIntegrable_and_holderOnWith_primitive hs hID hq hf
  have hΦβ := hΦ.of_le hdiam ((Real.le_toNNReal_iff_coe_le hγ).2 hβq)
  have hGβ := (hGK.of_le hdiam hβα).sub hΦβ
  refine ⟨fun x => G x - lineEquiv (∫ t in s₀..x 0, f (lineEquiv t)),
    Ka * (4 * r).toNNReal ^ ((α : ℝ) - β), _, haK.of_le hdiam hβα, ?_, hGβ, ?_, fun φ => ?_⟩
  · push_cast [NNReal.coe_rpow, h4r]
    exact mul_mul_rpow_sub_mul_rpow_le hr hM
  · push_cast [NNReal.coe_rpow, h4r, Real.coe_toNNReal _ hγ, ENNReal.coe_toNNReal_eq_toReal]
    rw [rpow_mul_mul_rpow_add_mul_rpow hr, show 1 + (1 - 1 / q.toReal) = 2 - 1 / q.toReal by ring]
  · -- The equation with the datum moved into the field.
    have hGc := memLp_sub_of_holderOnWith (μ := volume) (p := 2)
      (intervalDomain s₀ s₁).isOpen.measurableSet hID.le hα hGK
    have hΦc := memLp_sub_of_holderOnWith (μ := volume) (p := 2)
      (intervalDomain s₀ s₁).isOpen.measurableSet hID.le hβ hΦβ
    exact energyFormH1_restrictL_eq_setIntegral_inner_sub_primitive hs.le hB
      (memLp_energyIntegrand_of_holderOnWith (mu := volume) hID.le (h.mono_set hID.le) hα haK)
      hu hgi hGc hΦc φ

/-- **An `L^q` datum on a bounded open set of the line is a divergence.** Let `Ω` be a bounded open
subset of the Euclidean line and let `f ∈ L^q(Ω)`, `q ≥ 1`. There is a field `Φ`, a primitive of `f`
extended by zero, that is `(1 - 1/q)`-Hölder on `closure Ω` with constant `‖f‖_{L^q(Ω)}` and
satisfies `∫_Ω f φ = -∫_Ω ⟨Φ, ∇φ⟩` for every test function `φ` on `Ω`. -/
theorem exists_holderOnWith_closure_and_setIntegral_mul_eq_neg_setIntegral_inner
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1)))) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} (hf : MemLp f q (volume.restrict Ω)) :
    ∃ Φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
      HolderOnWith (eLpNorm f q (volume.restrict Ω)).toNNReal (1 - 1 / q.toReal).toNNReal Φ
        (closure Ω) ∧
      ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, f x * φ x =
        -∫ x in Ω, ⟪Φ x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ := by
  -- The interval domain `S = (-R, R)` contains `closure Ω`.
  obtain ⟨R, hR0, hR⟩ := hΩ.closure.subset_ball_lt 0 0
  have hS : (intervalDomain (-R) R : Set (EuclideanSpace ℝ (Fin 1))) = ball 0 R := by
    simpa using coe_intervalDomain_sub_add_eq_ball 0 R
  have hsub : (Ω : Set (EuclideanSpace ℝ (Fin 1))) ⊆ intervalDomain (-R) R :=
    hS ▸ subset_closure.trans hR
  have hΩm := Ω.isOpen.measurableSet
  have hres : (volume.restrict (intervalDomain (-R) R : Set (EuclideanSpace ℝ (Fin 1)))).restrict
      (Ω : Set (EuclideanSpace ℝ (Fin 1))) = volume.restrict Ω := by
    rw [Measure.restrict_restrict hΩm, inter_eq_left.2 hsub]
  -- The zero extension of `f` lies in `L^q(S)`, with the same norm.
  have hf' : MemLp ((Ω : Set (EuclideanSpace ℝ (Fin 1))).indicator f) q
      (volume.restrict (intervalDomain (-R) R : Set (EuclideanSpace ℝ (Fin 1)))) := by
    rwa [memLp_indicator_iff_restrict hΩm.nullMeasurableSet, hres]
  obtain ⟨hfi, hΦ⟩ := intervalIntegrable_and_holderOnWith_primitive (by linarith) rfl hq hf'
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hΩm.nullMeasurableSet, hres] at hΦ
  refine ⟨_, hΦ.mono (hS ▸ hR), fun φ => ?_⟩
  -- Integrate by parts on `S`, where `φ` is also a test function.
  set ψ : 𝓓(intervalDomain (-R) R, ℝ) :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hsub⟩
  have hψ := setIntegral_mul_eq_neg_setIntegral_inner_primitive (by linarith) hfi ψ
  rw [ψ.setIntegral_inner_gradient_eq_integral_inner_gradient _ ψ.tsupport_subset] at hψ
  rw [φ.setIntegral_inner_gradient_eq_integral_inner_gradient _ φ.tsupport_subset]
  refine Eq.trans ?_ hψ
  rw [← hres, ← integral_indicator hΩm]
  exact integral_congr_ae (ae_of_all _ fun x => indicator_mul_left _ f φ)

end PDE

end TauCeti
