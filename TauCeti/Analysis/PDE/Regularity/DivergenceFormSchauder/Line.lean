/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Scaled
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.IntervalDomain
import TauCeti.Analysis.PDE.Regularity.FrozenCoefficient
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.HolderOnWith
import TauCeti.MeasureTheory.Function.PreciseRepresentative
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.Topology.MetricSpace.Holder

/-!
# The scaled divergence-form Schauder estimate on the line for every `q > 1`

Let `u ∈ H¹(Ω)` be a weak solution of `-(a u')' = f - G'` in an open set `Ω` of the Euclidean
line `EuclideanSpace ℝ (Fin 1)`, and let `B(x₀, 2r) ⊆ Ω`. Suppose that `a` is uniformly elliptic
with constants `λ`, `Λ` on `B(x₀, 2r)`, that `a` and `G` are `α`-Hölder there with constants `K_a`
and `K_G`, where `r^α K_a ≤ M`, and that `f ∈ L^q(B(x₀, 2r))` with `q ≥ 1`. For `0 < β < 1` with
`β ≤ α` and `β ≤ 1 - 1/q`, this file proves the interior `C^{1,β}` estimate in scaled form,

`r^{1+β} [u']_{β; B(x₀, r)} + r ‖u'‖_{∞; B(x₀, r)}`
`  ≤ C (r^{-1/2} ‖u‖_{L²(B(x₀, 2r))} + r^{2-1/q} ‖f‖_{L^q(B(x₀, 2r))} + r^{1+α} K_G)`,

for the precise representative of `u'`
(`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_one_le`),
with `C` depending only on `α`, `β`, `q`, `λ`, `Λ` and `M`, and the same with the essential
supremum of `|u|` on `B(x₀, 2r)` in place of the `L²` term
(`exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le_of_one_le`).

The estimates of `TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Scaled` hold in every
dimension `d` for `q ≥ 2`; in dimension `d = 1` the exponent `1 - d/q` is positive for every
`q > 1`, and these theorems cover the remaining range `1 < q < 2` there.

## The argument

On the line a datum `f ∈ L^q` is the derivative of its primitive. Write `B(x₀, 2r) = (s₀, s₁)`
and `Φ(x) = ∫_{s₀}^{x} f`, regarded as a vector field on the line. Integration by parts
(`TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le`) gives
`∫ f φ = -∫ ⟨Φ, ∇φ⟩` for every test function `φ` on `B(x₀, 2r)`, so the restriction of `u` to
`B(x₀, 2r)` solves `-(a u')' = -(G - Φ)'` with no zeroth-order datum. By Hölder's inequality
`Φ` is `(1 - 1/q)`-Hölder with constant `‖f‖_q`
(`TauCeti.HasWeakLineDerivOn.norm_sub_le_rpow_mul_eLpNorm`). On the ball of diameter `4r` the
Hölder exponents of `a`, `G` and `Φ` can all be lowered to `β` (`HolderOnWith.of_le`), at the cost
of the factors `(4r)^{α-β}` and `(4r)^{1-1/q-β}`, and the estimate with a bounded datum, `q = ∞`,
applies. The lowered constants scale back exactly: `r^{1+β} (4r)^{α-β} K_G = 4^{α-β} r^{1+α} K_G`
and `r^{1+β} (4r)^{1-1/q-β} ‖f‖_q = 4^{1-1/q-β} r^{2-1/q} ‖f‖_q`.

## Main declarations

All in the `TauCeti.PDE` namespace.

* `exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_one_le`: the scaled
  interior `C^{1,β}` estimate on the line with the `L²` norm of `u`, for every `q ≥ 1`.
* `exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le_of_one_le`:
  the same with the essential supremum of `|u|`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.32 (the interior `C^{1,α}` estimate with `sup |u|` on the right-hand side).
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Chapter 5 (data in `L^q` and the exponent
  `1 - n / q`).
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti

namespace PDE

/-- **Integration by parts against a primitive on the line.** For a test function `φ` on the
interval domain `(s₀, s₁)` and `f` integrable along it, `∫ f φ = -∫ ⟨Φ, ∇φ⟩`, where
`Φ(x) = ∫_{s₀}^{x} f` along the unit vector. -/
private theorem setIntegral_mul_eq_neg_setIntegral_inner_primitive {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : IntervalIntegrable (fun t => f (lineEquiv t)) volume s₀ s₁)
    (φ : 𝓓(intervalDomain s₀ s₁, ℝ)) :
    ∫ x in intervalDomain s₀ s₁, f x * φ x =
      -∫ x in intervalDomain s₀ s₁, ⟪lineEquiv (∫ t in s₀..x 0, f (lineEquiv t)),
        ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ := by
  set ψ : ℝ → ℝ := fun t => φ (lineEquiv t) with hψ
  have hψd : ContDiff ℝ 1 ψ := (φ.contDiff.of_le (by simp)).comp lineEquiv.contDiff
  have hφ : (φ : EuclideanSpace ℝ (Fin 1) → ℝ) = ψ ∘ lineEquiv.symm := by
    funext x
    simp [hψ]
  have hgrad : ∀ x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x = lineEquiv (deriv ψ (x 0)) :=
    fun x => by
      rw [hφ, gradient_comp_linearIsometryEquiv_right, LinearIsometryEquiv.symm_symm,
        gradient_eq_deriv', lineEquiv_symm_apply]
  -- `φ` vanishes at the right endpoint, which lies outside the interval domain.
  have hψ₁ : ψ s₁ = 0 :=
    image_eq_zero_of_notMem_tsupport (f := (φ : EuclideanSpace ℝ (Fin 1) → ℝ)) fun h => by
      simpa using φ.tsupport_subset h
  have key := TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le hs hψd hf
  rw [hψ₁, zero_smul, zero_sub] at key
  have hIoo {g : ℝ → ℝ} : ∫ t in Ioo s₀ s₁, g t = ∫ t in s₀..s₁, g t := by
    rw [intervalIntegral.integral_of_le hs, integral_Ioc_eq_integral_Ioo]
  calc ∫ x in intervalDomain s₀ s₁, f x * φ x
      = ∫ (x : EuclideanSpace ℝ (Fin 1)) in intervalDomain s₀ s₁,
          (fun t => ψ t • f (lineEquiv t)) (x 0) :=
        setIntegral_congr_fun (intervalDomain s₀ s₁).isOpen.measurableSet fun x _ => by
          simp [hψ, mul_comm]
    _ = -∫ t in s₀..s₁, deriv ψ t • ∫ s in s₀..t, f (lineEquiv s) := by
        rw [key, neg_neg, ← hIoo]
        exact setIntegral_intervalDomain fun t => ψ t • f (lineEquiv t)
    _ = -∫ (x : EuclideanSpace ℝ (Fin 1)) in intervalDomain s₀ s₁,
          (fun t => deriv ψ t • ∫ s in s₀..t, f (lineEquiv s)) (x 0) := by
        rw [← hIoo]
        exact congrArg Neg.neg
          (setIntegral_intervalDomain fun t => deriv ψ t • ∫ s in s₀..t, f (lineEquiv s)).symm
    _ = _ := by
        congr 1
        refine setIntegral_congr_fun (intervalDomain s₀ s₁).isOpen.measurableSet fun x _ => ?_
        simp only [hgrad, LinearIsometryEquiv.inner_map_map, smul_eq_mul]
        simp [mul_comm]

/-- The primitive `Φ(x) = ∫_{s₀}^{x} g` of `g ∈ L^q(s₀, s₁)`, `q ≥ 1`, along the unit vector of
the line is `(1 - 1/q)`-Hölder on the interval domain `(s₀, s₁)` with constant `‖g‖_q`. -/
private theorem holderOnWith_lineEquiv_primitive {s₀ s₁ : ℝ} (hs : s₀ < s₁) {g : ℝ → ℝ}
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hg : MemLp g q (volume.restrict (Ioo s₀ s₁))) :
    HolderOnWith (eLpNorm g q (volume.restrict (Ioo s₀ s₁))).toNNReal
      (1 - 1 / q.toReal).toNNReal
      (fun x : EuclideanSpace ℝ (Fin 1) => lineEquiv (∫ t in s₀..x 0, g t))
      (intervalDomain s₀ s₁) := by
  have : IsFiniteMeasure (volume.restrict (Ioo s₀ s₁)) := Real.isFiniteMeasure_restrict_Ioo s₀ s₁
  have hgi : IntegrableOn g (Ioo s₀ s₁) := hg.integrable hq
  have hγ : 0 ≤ 1 - 1 / q.toReal := ENNReal.one_sub_one_div_toReal_nonneg hq
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  have hd : dist x y = |x 0 - y 0| := by
    rw [← lineEquiv.symm.dist_map, lineEquiv_symm_apply, lineEquiv_symm_apply, Real.dist_eq]
  rw [LinearIsometryEquiv.dist_map, dist_eq_norm, Real.coe_toNNReal _ hγ,
    ENNReal.coe_toNNReal_eq_toReal, hd, mul_comm]
  exact (hasWeakLineDerivOn_intervalIntegral_left hgi).norm_sub_le_rpow_mul_eLpNorm hq hg
    (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hgi
      (left_mem_Icc.2 hs.le)) Filter.EventuallyEq.rfl
    (Ioo_subset_Icc_self (mem_intervalDomain.1 hy)) (Ioo_subset_Icc_self (mem_intervalDomain.1 hx))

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
    rw [htoLp, inner_sub_left, inner_toLp_gradient_ofTestFunctionₗ hGc φ,
      inner_toLp_gradient_ofTestFunctionₗ hΦc φ, hu ψ, hfint ψ,
      ψ.setIntegral_inner_gradient_eq_integral_inner_gradient G ψ.tsupport_subset, hψ,
      ← hfint φ, ← φ.setIntegral_inner_gradient_eq_integral_inner_gradient G φ.tsupport_subset,
      setIntegral_mul_eq_neg_setIntegral_inner_primitive hs hf φ, sub_eq_add_neg]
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

/-- **The reduction to a bounded datum.** Under the hypotheses of the scaled estimate on the
line, with `(s₀, s₁) = B(x₀, 2r)`, the restriction of `u` to `(s₀, s₁)` solves an equation
`-(a u')' = -G₁'` with no zeroth-order datum, where `a` and `G₁` are `β`-Hölder on `B(x₀, 2r)`
with constants `K₁`, `K₂` satisfying `r^β K₁ ≤ 4^{α-β} M` and
`r^{1+β} K₂ = 4^{α-β} r^{1+α} K_G + 4^{1-1/q-β} r^{2-1/q} ‖f‖_q`. -/
private theorem exists_forall_energyFormH1_restrictL_eq_and_holderOnWith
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
  set g : ℝ → ℝ := fun t => f (lineEquiv t)
  have hfID : MemLp f q
      (volume.restrict (intervalDomain s₀ s₁ : Set (EuclideanSpace ℝ (Fin 1)))) := by
    rw [hID]
    exact hf
  have hg : MemLp g q (volume.restrict (Ioo s₀ s₁)) :=
    hfID.comp_measurePreserving measurePreserving_lineEquiv_restrict
  have hgN : eLpNorm g q (volume.restrict (Ioo s₀ s₁)) =
      eLpNorm f q (volume.restrict (ball x₀ (2 * r))) := by
    rw [← hID]
    exact eLpNorm_comp_measurePreserving hfID.aestronglyMeasurable
      measurePreserving_lineEquiv_restrict
  have : IsFiniteMeasure (volume.restrict (Ioo s₀ s₁)) := Real.isFiniteMeasure_restrict_Ioo s₀ s₁
  have hgi : IntervalIntegrable g volume s₀ s₁ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le).2 (hg.integrable hq)
  have hΦ := holderOnWith_lineEquiv_primitive hs hq hg
  rw [hID, hgN] at hΦ
  have hΦβ := hΦ.of_le hdiam ((Real.le_toNNReal_iff_coe_le hγ).2 hβq)
  have hGβ := (hGK.of_le hdiam hβα).sub hΦβ
  refine ⟨fun x => G x - lineEquiv (∫ t in s₀..x 0, g t), Ka * (4 * r).toNNReal ^ ((α : ℝ) - β),
    _, haK.of_le hdiam hβα, ?_, hGβ, ?_, fun φ => ?_⟩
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

/-- The data term of the reduced estimate is at most `1 + 4^{α-β} + 4^{γ-β}` times the original
one: `U + (A Y + B X) ≤ (1 + A + B) (U + X + Y)` for nonnegative `U, X, Y, A, B`. -/
private theorem add_mul_add_mul_le {U X Y A B : ℝ} (hU : 0 ≤ U) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hA : 0 ≤ A) (hB : 0 ≤ B) : U + (A * Y + B * X) ≤ (1 + A + B) * (U + X + Y) := by
  nlinarith [mul_nonneg hA hU, mul_nonneg hA hX, mul_nonneg hB hU, mul_nonneg hB hY]

/-- **The interior Schauder estimate for divergence-form equations on the line, in scaled
form, for every `q ≥ 1`.** Let `0 < β < 1`, `β ≤ α`, `1 ≤ q ≤ ∞` and `β ≤ 1 - 1/q`. There is a
constant `C`, depending only on `α`, `β`, `q`, `λ`, `Λ` and `M`, with the following property. Let
`u ∈ H¹(Ω)` solve `-(a u')' = f - G'` weakly in an open set `Ω` of the line, tested against test
functions, let `r > 0` with `B(x₀, 2r) ⊆ Ω`, let `a` be uniformly elliptic with constants `λ`,
`Λ` on `B(x₀, 2r)`, let `a` and `G` be `α`-Hölder there with constants `K_a` and `K_G`, where
`r^α K_a ≤ M`, and let `f ∈ L^q(B(x₀, 2r))`. Write

`Q = r^{-1/2} ‖u‖_{L²(B(x₀, 2r))} + r^{2-1/q} ‖f‖_{L^q(B(x₀, 2r))} + r^{1+α} K_G`.

Then the precise representative of `u'` is `β`-Hölder on `B(x₀, r)` with constant
`C r^{-(1+β)} Q`, and `r ‖u'(x)‖ ≤ C Q` for every `x ∈ B(x₀, r)`. This is
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le` in dimension
one without the restriction `q ≥ 2`; the largest admissible exponent is `β = min α (1 - 1/q)`
when this is less than `1`, which is positive for every `q > 1`. -/
theorem exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_one_le
    {α β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hβq : (β : ℝ) ≤ 1 - 1 / q.toReal) {lam Lam M : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ (Fin 1))}
      {u : W1p volume Omega 2}
      {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
      {G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
      {f : EuclideanSpace ℝ (Fin 1) → ℝ} {Ka KG : ℝ≥0}
      {x₀ : EuclideanSpace ℝ (Fin 1)} {r : ℝ},
      UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (ball x₀ (2 * r)) →
      HolderOnWith KG α G (ball x₀ (2 * r)) → (Ka : ℝ) * r ^ (α : ℝ) ≤ M →
      MemLp f q (volume.restrict (ball x₀ (2 * r))) →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        (∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) +
          ∫ x in Omega, f x * φ x) →
      0 < r → ball x₀ (2 * r) ⊆ Omega →
      HolderOnWith (C * r ^ (-(1 + (β : ℝ))) * (r ^ (-(1 / 2 : ℝ)) *
            √(∫ x in ball x₀ (2 * r), W1p.value u x ^ 2) +
          r ^ (2 - 1 / q.toReal) * (eLpNorm f q (volume.restrict (ball x₀ (2 * r)))).toReal +
          r ^ (1 + (α : ℝ)) * KG)).toNNReal β
        (preciseRepresentative volume
          (W1p.gradient u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)))
        (ball x₀ r) ∧
      ∀ x ∈ ball x₀ r, r * ‖preciseRepresentative volume
          (W1p.gradient u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x‖ ≤
        C * (r ^ (-(1 / 2 : ℝ)) * √(∫ x in ball x₀ (2 * r), W1p.value u x ^ 2) +
          r ^ (2 - 1 / q.toReal) * (eLpNorm f q (volume.restrict (ball x₀ (2 * r)))).toReal +
          r ^ (1 + (α : ℝ)) * KG) := by
  obtain ⟨C₀, hC₀, hS⟩ := exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le
    (n := 0) hβ hβ1 le_rfl (q := ⊤) le_top (by simpa using hβ1.le) (lam := lam) (Lam := Lam)
    (M := 4 ^ ((α : ℝ) - β) * M)
  refine ⟨C₀ * (1 + 4 ^ ((α : ℝ) - β) + 4 ^ (1 - 1 / q.toReal - β)), by positivity, ?_⟩
  intro Omega u a G f Ka KG x₀ r h haK hGK hM hf hu hr hball
  obtain ⟨hID, hB, G', Ka', KG', haK', hM', hGK', hKG', hu'⟩ :=
    exists_forall_energyFormH1_restrictL_eq_and_holderOnWith hβ hβα hq hβq h haK hGK hM hf hu hr
      hball
  obtain ⟨hH, hsup⟩ := hS (u := W1p.restrictL hB u) (f := 0) h haK' hGK' hM' MemLp.zero hu' hr
    hID.ge
  -- The restriction has the same gradient near `B(x₀, r)` and the same values on `B(x₀, 2r)`.
  have hpr : EqOn (preciseRepresentative volume (W1p.gradient (W1p.restrictL hB u) :
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)))
      (preciseRepresentative volume (W1p.gradient u :
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))) (ball x₀ r) := fun x hx =>
    preciseRepresentative_congr_ae_nhds
      ((intervalDomain _ _).isOpen.mem_nhds (hID.ge (ball_subset_ball (by linarith) hx)))
      (W1p.gradient_restrictL_ae hB u)
  have hval := W1p.value_restrictL_ae_of_subset hB hID.ge u
  have hint : ∫ x in ball x₀ (2 * r), W1p.value (W1p.restrictL hB u) x ^ 2 =
      ∫ x in ball x₀ (2 * r), W1p.value u x ^ 2 :=
    integral_congr_ae (hval.mono fun x hx => by simp only [hx])
  -- The data term of the reduced estimate is controlled by that of the original one.
  have hQ : r ^ (-((((0 : ℕ) : ℝ) + 1) / 2)) *
        √(∫ x in ball x₀ (2 * r), W1p.value (W1p.restrictL hB u) x ^ 2) +
      r ^ (2 - (((0 : ℕ) : ℝ) + 1) / (⊤ : ℝ≥0∞).toReal) *
        (eLpNorm (0 : EuclideanSpace ℝ (Fin 1) → ℝ) ⊤
          (volume.restrict (ball x₀ (2 * r)))).toReal +
      r ^ (1 + (β : ℝ)) * KG' ≤
      (1 + 4 ^ ((α : ℝ) - β) + 4 ^ (1 - 1 / q.toReal - β)) *
        (r ^ (-(1 / 2 : ℝ)) * √(∫ x in ball x₀ (2 * r), W1p.value u x ^ 2) +
          r ^ (2 - 1 / q.toReal) * (eLpNorm f q (volume.restrict (ball x₀ (2 * r)))).toReal +
          r ^ (1 + (α : ℝ)) * KG) := by
    rw [hint, hKG']
    simpa [neg_div] using add_mul_add_mul_le (by positivity) (by positivity) (by positivity)
      (by positivity : (0 : ℝ) ≤ 4 ^ ((α : ℝ) - β))
      (by positivity : (0 : ℝ) ≤ 4 ^ (1 - 1 / q.toReal - β))
  refine ⟨(hH.congr hpr).mono_const (Real.toNNReal_le_toNNReal ?_), fun x hx => ?_⟩
  · calc _ ≤ C₀ * r ^ (-(1 + (β : ℝ))) * _ :=
          mul_le_mul_of_nonneg_left hQ (mul_nonneg hC₀ (by positivity))
      _ = _ := by ring
  · rw [← hpr hx]
    calc _ ≤ _ := hsup x hx
      _ ≤ C₀ * _ := mul_le_mul_of_nonneg_left hQ hC₀
      _ = _ := by ring

/-- **The interior Schauder estimate for divergence-form equations on the line, in scaled form
with the supremum of `|u|`, for every `q ≥ 1`.** This is
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_one_le`
with the scaled `L²` norm of `u` replaced by a bound `M_u` for `|u|` almost everywhere on
`B(x₀, 2r)`: with the hypotheses there, the precise representative of `u'` is `β`-Hölder on
`B(x₀, r)` with constant `C r^{-(1+β)} Q`, and `r ‖u'(x)‖ ≤ C Q` on `B(x₀, r)`, where

`Q = M_u + r^{2-1/q} ‖f‖_{L^q(B(x₀, 2r))} + r^{1+α} K_G`,

and `C` depends only on `α`, `β`, `q`, `λ`, `Λ` and `M`. This is the form

`r^{1+β} [u']_{β; B_r} + r ‖u'‖_{∞; B_r}`
`  ≲ ‖u‖_{∞; B_{2r}} + r^{2-1/q} ‖f‖_{L^q(B_{2r})} + r^{1+α} [G]_{α; B_{2r}}`

of the interior `C^{1,β}` estimate (Gilbarg–Trudinger, Theorem 8.32, for the `sup |u|` form). -/
theorem
    exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le_of_one_le
    {α β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hβq : (β : ℝ) ≤ 1 - 1 / q.toReal) {lam Lam M : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ (Fin 1))}
      {u : W1p volume Omega 2}
      {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
      {G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
      {f : EuclideanSpace ℝ (Fin 1) → ℝ} {Ka KG : ℝ≥0}
      {x₀ : EuclideanSpace ℝ (Fin 1)} {r Mu : ℝ},
      UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (ball x₀ (2 * r)) →
      HolderOnWith KG α G (ball x₀ (2 * r)) → (Ka : ℝ) * r ^ (α : ℝ) ≤ M →
      MemLp f q (volume.restrict (ball x₀ (2 * r))) →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        (∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) +
          ∫ x in Omega, f x * φ x) →
      (∀ᵐ x ∂volume.restrict (ball x₀ (2 * r)), |W1p.value u x| ≤ Mu) →
      0 < r → ball x₀ (2 * r) ⊆ Omega →
      HolderOnWith (C * r ^ (-(1 + (β : ℝ))) * (Mu +
          r ^ (2 - 1 / q.toReal) * (eLpNorm f q (volume.restrict (ball x₀ (2 * r)))).toReal +
          r ^ (1 + (α : ℝ)) * KG)).toNNReal β
        (preciseRepresentative volume
          (W1p.gradient u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)))
        (ball x₀ r) ∧
      ∀ x ∈ ball x₀ r, r * ‖preciseRepresentative volume
          (W1p.gradient u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x‖ ≤
        C * (Mu + r ^ (2 - 1 / q.toReal) *
            (eLpNorm f q (volume.restrict (ball x₀ (2 * r)))).toReal +
          r ^ (1 + (α : ℝ)) * KG) := by
  obtain ⟨C₀, hC₀, hS⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le
      (n := 0) hβ hβ1 le_rfl (q := ⊤) le_top (by simpa using hβ1.le) (lam := lam) (Lam := Lam)
      (M := 4 ^ ((α : ℝ) - β) * M)
  refine ⟨C₀ * (1 + 4 ^ ((α : ℝ) - β) + 4 ^ (1 - 1 / q.toReal - β)), by positivity, ?_⟩
  intro Omega u a G f Ka KG x₀ r Mu h haK hGK hM hf hu hMu hr hball
  obtain ⟨hID, hB, G', Ka', KG', haK', hM', hGK', hKG', hu'⟩ :=
    exists_forall_energyFormH1_restrictL_eq_and_holderOnWith hβ hβα hq hβq h haK hGK hM hf hu hr
      hball
  have hval := W1p.value_restrictL_ae_of_subset hB hID.ge u
  have hMu' : ∀ᵐ x ∂volume.restrict (ball x₀ (2 * r)), |W1p.value (W1p.restrictL hB u) x| ≤ Mu :=
    (hval.and hMu).mono fun x hx => hx.1 ▸ hx.2
  obtain ⟨hH, hsup⟩ := hS (u := W1p.restrictL hB u) (f := 0) h haK' hGK' hM' MemLp.zero hu' hMu'
    hr hID.ge
  have hpr : EqOn (preciseRepresentative volume (W1p.gradient (W1p.restrictL hB u) :
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)))
      (preciseRepresentative volume (W1p.gradient u :
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))) (ball x₀ r) := fun x hx =>
    preciseRepresentative_congr_ae_nhds
      ((intervalDomain _ _).isOpen.mem_nhds (hID.ge (ball_subset_ball (by linarith) hx)))
      (W1p.gradient_restrictL_ae hB u)
  have hMu0 : 0 ≤ Mu :=
    nonneg_of_ae_restrict_abs_le (measure_ball_pos volume x₀ (by positivity)).ne' hMu
  have hQ : Mu + r ^ (2 - (((0 : ℕ) : ℝ) + 1) / (⊤ : ℝ≥0∞).toReal) *
        (eLpNorm (0 : EuclideanSpace ℝ (Fin 1) → ℝ) ⊤
          (volume.restrict (ball x₀ (2 * r)))).toReal +
      r ^ (1 + (β : ℝ)) * KG' ≤
      (1 + 4 ^ ((α : ℝ) - β) + 4 ^ (1 - 1 / q.toReal - β)) *
        (Mu + r ^ (2 - 1 / q.toReal) * (eLpNorm f q (volume.restrict (ball x₀ (2 * r)))).toReal +
          r ^ (1 + (α : ℝ)) * KG) := by
    rw [hKG']
    simpa using add_mul_add_mul_le hMu0 (by positivity) (by positivity)
      (by positivity : (0 : ℝ) ≤ 4 ^ ((α : ℝ) - β))
      (by positivity : (0 : ℝ) ≤ 4 ^ (1 - 1 / q.toReal - β))
  refine ⟨(hH.congr hpr).mono_const (Real.toNNReal_le_toNNReal ?_), fun x hx => ?_⟩
  · calc _ ≤ C₀ * r ^ (-(1 + (β : ℝ))) * _ :=
          mul_le_mul_of_nonneg_left hQ (mul_nonneg hC₀ (by positivity))
      _ = _ := by ring
  · rw [← hpr hx]
    calc _ ≤ _ := hsup x hx
      _ ≤ C₀ * _ := mul_le_mul_of_nonneg_left hQ hC₀
      _ = _ := by ring

end PDE

end TauCeti
