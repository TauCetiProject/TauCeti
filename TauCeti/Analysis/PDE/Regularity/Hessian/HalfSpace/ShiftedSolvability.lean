/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.ZeroOrderShift
public import TauCeti.Analysis.Sobolev.Wkp.FirstOrderZero
import TauCeti.Analysis.Matrix.Contraction.LpNorm
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.Resolvent
import TauCeti.Analysis.PDE.Regularity.Hessian.ShiftedSolvability
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Trace

/-!
# Krylov's shifted equation on a half-space: solvability and regularity in `W^{2,p}`

Let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `0 < λ ≤ Λ`,
neither symmetric nor continuous in general, whose operators `a(x)` have vanishing mean
oscillation, and let `2 < p < ∞`. Let `H = {x | c₀ < ⟪x, ν⟫}`, `ν ≠ 0`, be a half-space. This file
proves that there is `λ₀ > 0`, not depending on `H`, such that for every `μ ≥ λ₀` and every
`f ∈ Lᵖ(H)` the Dirichlet problem

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere in `H`, `u = 0` on `∂H`,

has exactly one strong solution `u ∈ W^{2,p}(H)`, the boundary condition meaning that the
first-order part of `u` lies in `W^{1,p}_0(H)` (in the `TauCeti.PDE` namespace,
`exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt`). With the a priori
estimate
`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt`
this is Krylov's theorem on a half-space: the shifted operator is an isomorphism from
`W^{2,p}(H) ∩ W^{1,p}_0(H)` onto `Lᵖ(H)`.

The solutions agree across exponents: for `2 < p, r < ∞` and `μ` above a threshold, solutions
`u ∈ W^{2,p}(H)` and `w ∈ W^{2,r}(H)`, both vanishing on `∂H`, of the same equation are equal
almost everywhere
(`exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO_of_inner_lt`). So the
equation improves integrability up to the boundary: a solution `u ∈ W^{2,p}(H)` vanishing on `∂H`
whose right-hand side lies in `L^r(H)` lies in `W^{2,r}(H)`
(`exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt`), and
without the shift, a solution of `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` with `u, f ∈ L^r(H)` lies in `W^{2,r}(H)`
(`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO_of_inner_lt`). This is the
half-space counterpart of the whole-space integrability gain
`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO`. Localized by a cutoff, it
gives Gilbarg–Trudinger's Lemma 9.16 near a flat boundary portion for coefficients of vanishing
mean oscillation, as the whole-space statement gives the interior form.

The exponents are restricted to `p > 2` because the half-space a priori estimate is.

## The argument

* **The segment.** The coefficients `aₜ = t a + (1 - t) I`, `t ∈ [0, 1]`, are uniformly elliptic
  with the constants `min λ 1` and `max Λ 1` and have vanishing mean oscillation
  (`TauCeti.PDE.uniformlyEllipticOn_smul_add_one_sub_smul_one`,
  `TauCeti.PDE.memVMO_smul_add_one_sub_smul_one`), so the half-space estimate holds for each of
  them with one constant `C`, above a threshold `λ₀(t)`. The operators `Lₜ u - μ u` differ by
  `(t - s) ∑ᵢⱼ (aᵢⱼ - δᵢⱼ) ∂ᵢ∂ⱼu`, which is at most `K |t - s| ‖D²u‖`, and the estimate controls
  `‖D²u‖` with no factor of `μ`; so the estimate passes from `t` to its neighbours with the
  constant `2 C`, and by compactness one threshold serves the whole segment.
* **Solvability.** At `t = 0` the operator is `Δ - μ`, which maps the functions vanishing on `∂H`
  onto `Lᵖ(H)`: the solution is the restriction of the whole-space solution with the odd extension
  of the datum
  (`TauCeti.Wkp.exists_firstOrder_mem_w1p0Submodule_and_smul_value_sub_trace_ae_eq_of_inner_lt`).
  The method of continuity on `W^{2,p}(H) ∩ W^{1,p}_0(H)`
  (`TauCeti.Wkp.existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap`)
  carries surjectivity to `t = 1`, and the estimate gives injectivity.
* **Agreement across exponents.** At `t = 0`, solutions in `W^{2,p}(H)` and in `W^{2,r}(H)` are
  both the convolution of the heat resolvent kernel with the odd extension of the datum, since they
  are unique. Along the segment, agreement passes from one parameter to the next by a contraction
  whose iterates agree in both spaces
  (`TauCeti.Wkp.value_ae_eq_of_coeFn_ae_eq_of_forall_norm_le_lineMap`).

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475, Theorem 2.6 and its half-space counterpart.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 5.2 (the method of continuity) and Lemma 9.16.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal InnerProductSpace Convolution

namespace TauCeti

namespace PDE

open Matrix

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-! ### The operators of the segment on an open set -/

/-- **The shifted operator is bounded.** For a uniformly elliptic, almost everywhere strongly
measurable coefficient field `a`, an open set `Ω` and `μ ∈ ℝ`,
`u ↦ ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u` is a bounded operator from `W^{2,p}(Ω)` to `Lᵖ(Ω)`. -/
private theorem exists_continuousLinearMap_contraction_sub_mul {lam Lam : ℝ}
    (ha : AEStronglyMeasurable a volume) (hell : UniformlyEllipticOn univ a lam Lam)
    (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (μ : ℝ) :
    ∃ L : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω p 2 →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω),
      ∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω,
        L u x = contraction (a x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x := by
  obtain ⟨R, hR⟩ := exists_continuousLinearMap_traceCLM_comp (p := p)
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω)
    (A := fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) (Λ := Lam)
    (aestronglyMeasurable_toEuclideanCLM_iff.2 ha).restrict
    (ae_of_all _ fun x => by
      rw [← norm_matrixBilinearForm_eq_norm_toEuclideanCLM]
      exact hell.opNorm_matrixBilinearForm_le (mem_univ x))
  refine ⟨R.comp (Wkp.iteratedGradientL 1) - μ • Wkp.valueL 2, fun u => ?_⟩
  have hL : (R.comp (Wkp.iteratedGradientL 1) - μ • Wkp.valueL 2 :
      Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω p 2 →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω)) u =
      R (Wkp.iteratedGradient 1 u) - μ • Wkp.value 2 u := by
    rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply,
      Wkp.iteratedGradientL_apply, Wkp.valueL_apply]
  filter_upwards [hR (Wkp.iteratedGradient 1 u),
    Lp.coeFn_sub (R (Wkp.iteratedGradient 1 u)) (μ • Wkp.value 2 u),
    Lp.coeFn_smul μ (Wkp.value 2 u)] with x h₁ h₂ h₃
  rw [hL, h₂, Pi.sub_apply, h₁, h₃, Pi.smul_apply, smul_eq_mul, contraction_apply_eq_traceCLM]

/-- **The perturbation of the segment.** For a uniformly elliptic coefficient field `a` with upper
constant `Λ`, the contraction of the weak Hessian of `u ∈ W^{2,p}(Ω)` with `a - I` is an `Lᵖ(Ω)`
function of norm at most `(n + 1)² (Λ + 1) ‖D²u‖`. -/
private theorem exists_lp_contraction_sub_one {lam Lam : ℝ} (ha : AEStronglyMeasurable a volume)
    (hell : UniformlyEllipticOn univ a lam Lam) {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω p 2) :
    ∃ g : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω),
      (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω]
          (fun x => contraction (a x - 1) (Wkp.iteratedGradient 1 u x)) ∧
      ‖g‖ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (Lam + 1) * ‖Wkp.iteratedGradient 1 u‖ := by
  have hbd : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω,
      ∀ i j, |(a x - 1) i j| ≤ Lam + 1 := ae_of_all _ fun x i j => by
    rw [Matrix.sub_apply]
    refine (abs_sub _ _).trans (add_le_add (hell.abs_apply_le (mem_univ x) i j) ?_)
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have ha' : AEStronglyMeasurable (fun x => a x - 1)
      ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω) :=
    (ha.sub aestronglyMeasurable_const).restrict
  obtain ⟨hm, hle⟩ := Matrix.memLp_contraction_and_lpNorm_le ha' hbd
    (Lp.memLp (Wkp.iteratedGradient 1 u))
  refine ⟨hm.toLp _, hm.coeFn_toLp, ?_⟩
  rw [Lp.norm_eq_lpNorm_of_ae_eq hm.coeFn_toLp,
    Lp.norm_eq_lpNorm_of_ae_eq EventuallyEq.rfl]
  exact hle

/-- Along the segment, `t a + (1 - t) I = (s a + (1 - s) I) + (t - s) (a - I)`. -/
private theorem contraction_smul_add_one_sub_smul_one (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (s t : ℝ) (G : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    contraction (t • A + (1 - t) • 1) G =
      contraction (s • A + (1 - s) • 1) G + (t - s) * contraction (A - 1) G := by
  have h : t • A + (1 - t) • 1 = (s • A + (1 - s) • 1) + (t - s) • (A - 1) := by
    simp only [smul_sub, sub_smul, one_smul]
    abel
  rw [h, contraction_add, contraction_smul]
  rfl

/-- **The estimate passes along the segment.** Suppose that `u ∈ W^{2,p}(Ω)` satisfies the shifted
estimate `μ ‖u‖ + √μ ‖∇u‖ + ‖D²u‖ ≤ C ‖f'‖` whenever `∑ᵢⱼ (aₜ)ᵢⱼ ∂ᵢ∂ⱼu - μ u = f'`, for the
coefficients `aₜ = t a + (1 - t) I`. If the contraction of `D²u` with `a - I` has norm at most
`K ‖D²u‖` and `C K |t - s| ≤ 1 / 2`, then the estimate holds for `aₛ` with the constant `2 C`: the
change of coefficients is absorbed by the Hessian term. -/
private theorem mul_norm_add_le_two_mul_of_abs_sub_le {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω p 2} {μ C K s t : ℝ}
    (hμ : 0 ≤ μ) (hC : 0 ≤ C)
    {g : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω)}
    (hg : (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω]
        (fun x => contraction (a x - 1) (Wkp.iteratedGradient 1 u x)))
    (hgK : ‖g‖ ≤ K * ‖Wkp.iteratedGradient 1 u‖) (hst : C * K * |t - s| ≤ 1 / 2)
    (hest : ∀ f' : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω),
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω,
        contraction (t • a x + (1 - t) • 1) (Wkp.iteratedGradient 1 u x) -
          μ * Wkp.value 2 u x = f' x) →
      μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
        ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f'‖)
    {f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω)}
    (heq : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω,
      contraction (s • a x + (1 - s) • 1) (Wkp.iteratedGradient 1 u x) -
        μ * Wkp.value 2 u x = f x) :
    μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
      ‖Wkp.iteratedGradient 1 u‖ ≤ 2 * C * ‖f‖ := by
  set X := μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
    ‖Wkp.iteratedGradient 1 u‖
  have hDX : ‖Wkp.iteratedGradient 1 u‖ ≤ X := by
    have := mul_nonneg hμ (norm_nonneg (Wkp.value 2 u))
    have := mul_nonneg (Real.sqrt_nonneg μ)
      (norm_nonneg (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)))
    linarith
  -- At `t` the right-hand side is `f + (t - s) g`.
  have hX := hest (f + (t - s) • g) (by
    filter_upwards [heq, hg, Lp.coeFn_add f ((t - s) • g), Lp.coeFn_smul (t - s) g]
      with x hx h₁ h₂ h₃
    rw [h₂, Pi.add_apply, h₃, Pi.smul_apply, h₁, ← hx, smul_eq_mul,
      contraction_smul_add_one_sub_smul_one (a x) s t]
    ring)
  have htri : ‖f + (t - s) • g‖ ≤ ‖f‖ + |t - s| * (K * ‖Wkp.iteratedGradient 1 u‖) := by
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hgK (abs_nonneg _)
  have hsmall : C * (|t - s| * (K * ‖Wkp.iteratedGradient 1 u‖)) ≤ X / 2 := by
    calc C * (|t - s| * (K * ‖Wkp.iteratedGradient 1 u‖))
        = C * K * |t - s| * ‖Wkp.iteratedGradient 1 u‖ := by ring
      _ ≤ 1 / 2 * X := mul_le_mul hst hDX (norm_nonneg _) (by norm_num)
      _ = X / 2 := by ring
  have := hX.trans (mul_le_mul_of_nonneg_left htri hC)
  linarith

/-! ### One threshold for the whole segment -/

/-- **The estimate along the segment with one threshold.** Let `C` be the constant of the
half-space estimate for the ellipticity constants `min λ 1` and `max Λ 1`. Then one threshold
`λ₀` serves every coefficient field `t a + (1 - t) I`, `t ∈ [0, 1]`, with the constant `2 C`. -/
private theorem exists_forall_mul_norm_add_le_of_memVMO_of_inner_lt {lam Lam : ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) {C : ℝ≥0}
    (hC : ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a (min lam 1) (max Lam 1) →
      ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2,
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
      ∀ f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H),
        (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖) :
    ∃ lam₀ : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2,
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
      ∀ f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H),
        (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          contraction (t • a x + (1 - t) • 1) (Wkp.iteratedGradient 1 u x) -
            μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.iteratedGradient 1 u‖ ≤ 2 * C * ‖f‖ := by
  have ha : AEStronglyMeasurable a volume := aestronglyMeasurable_toEuclideanCLM_iff.1
    hvmo.memBMO.locallyIntegrable.aestronglyMeasurable
  set K : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2 * (Lam + 1)
  have hK0 : 0 ≤ K := by
    have := hell.pos.le.trans hell.le
    positivity
  refine isCompact_Icc.induction_on (p := fun S => ∃ lam₀ : ℝ, ∀ t ∈ S, ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2,
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
      ∀ f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H),
        (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          contraction (t • a x + (1 - t) • 1) (Wkp.iteratedGradient 1 u x) -
            μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.iteratedGradient 1 u‖ ≤ 2 * C * ‖f‖)
    ⟨0, fun _ h => h.elim⟩ (fun _ _ hST ⟨lam₀, h⟩ => ⟨lam₀, fun t ht => h t (hST ht)⟩)
    (fun _ _ ⟨lam₁, h₁⟩ ⟨lam₂, h₂⟩ => ⟨max lam₁ lam₂, fun t ht μ hμ => ht.elim
      (fun ht => h₁ t ht μ ((le_max_left _ _).trans hμ))
      (fun ht => h₂ t ht μ ((le_max_right _ _).trans hμ))⟩) fun t ht => ?_
  obtain ⟨lam₁, -, hest⟩ := hC (memVMO_smul_add_one_sub_smul_one hvmo t)
    (uniformlyEllipticOn_smul_add_one_sub_smul_one hell ht)
  -- Within `1 / (2 (C K + 1))` of `t`, the change of coefficients is absorbed by the Hessian term.
  set ε := (2 * (C * K + 1))⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  have hCKε : C * K * ε ≤ 1 / 2 := by
    rw [hε, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg C.coe_nonneg hK0]
  refine ⟨Metric.ball t ε, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hε0), max lam₁ 0,
    fun s hs μ hμ H ν c₀ hν hH u hu f heq => ?_⟩
  obtain ⟨g, hg, hgK⟩ := exists_lp_contraction_sub_one ha hell u
  have hst : C * K * |t - s| ≤ 1 / 2 := by
    refine hCKε.trans' (mul_le_mul_of_nonneg_left ?_ (mul_nonneg C.coe_nonneg hK0))
    rw [abs_sub_comm]
    exact (Metric.mem_ball.1 hs).le
  exact mul_norm_add_le_two_mul_of_abs_sub_le ((le_max_right _ _).trans hμ) C.coe_nonneg hg hgK
    hst (fun f' hf' => hest μ ((le_max_left _ _).trans hμ) hν hH u hu f' (by
      filter_upwards [hf'] with x hx
      rwa [← contraction_apply])) heq

/-- **The segment with one bound.** For `2 < p < ∞` and `a` uniformly elliptic with vanishing mean
oscillation there are constants `K, C ≥ 0` and `λ₀ ≥ 1` such that for every `μ ≥ λ₀` and every
half-space `H = {x | c₀ < ⟪x, ν⟫}` the operators `L₀ u = tr D²u - μ u` and
`L₁ u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u` from `W^{2,p}(H)` to `Lᵖ(H)` satisfy `‖(L₁ - L₀) u‖ ≤ K ‖u‖`, and
`‖u‖ ≤ C ‖(1 - t) L₀ u + t L₁ u‖` for every `t ∈ [0, 1]` and every `u` vanishing on `∂H`. -/
private theorem exists_segment_of_memVMO_of_inner_lt (hp : 2 < p) (hp_top : p ≠ ⊤)
    {lam Lam : ℝ} (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ K C lam₀ : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ 1 ≤ lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∃ L₀ L₁ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2 →L[ℝ]
          Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H),
        (∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H,
          L₀ u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
            (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) ∧
        (∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H,
          L₁ u x = contraction (a x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) ∧
        (∀ u, ‖(L₁ - L₀) u‖ ≤ K * ‖u‖) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
          ‖u‖ ≤ C * ‖AffineMap.lineMap L₀ L₁ t u‖ := by
  have ha : AEStronglyMeasurable a volume := aestronglyMeasurable_toEuclideanCLM_iff.1
    hvmo.memBMO.locallyIntegrable.aestronglyMeasurable
  obtain ⟨C, hC⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt
      (n := n) hp hp_top (min lam 1) (max Lam 1)
  obtain ⟨lam₁, hest⟩ := exists_forall_mul_norm_add_le_of_memVMO_of_inner_lt hvmo hell hC
  have hLam : 0 ≤ Lam + 1 := by linarith [hell.pos.le.trans hell.le]
  refine ⟨((n + 1 : ℕ) : ℝ) ^ 2 * (Lam + 1), 2 * C, max lam₁ 1, by positivity, by positivity,
    le_max_right _ _, fun μ hμ H ν c₀ hν hH => ?_⟩
  obtain ⟨L₀, hL₀⟩ := exists_continuousLinearMap_contraction_sub_mul (p := p)
    aestronglyMeasurable_const
    (uniformlyEllipticOn_const_one_one (n := Fin (n + 1)) univ) H μ
  obtain ⟨L₁, hL₁⟩ := exists_continuousLinearMap_contraction_sub_mul (p := p) ha hell H μ
  refine ⟨L₀, L₁, fun u => ?_, hL₁, fun u => ?_, fun t ht u hu => ?_⟩
  · filter_upwards [hL₀ u] with x hx
    rw [hx, contraction_one, traceCLM_apply]
  · obtain ⟨g, hg, hgK⟩ := exists_lp_contraction_sub_one ha hell u
    have hgL : (L₁ - L₀) u = g := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (L₁ u) (L₀ u), hL₀ u, hL₁ u, hg] with x h₁ h₂ h₃ h₄
      rw [_root_.sub_apply, h₁, Pi.sub_apply, h₂, h₃, h₄, contraction_sub]
      simp only [_root_.sub_apply]
      ring
    rw [hgL]
    exact hgK.trans (mul_le_mul_of_nonneg_left (Wkp.norm_iteratedGradient_le 1 u) (by positivity))
  · -- `(1 - t) L₀ + t L₁` is the shifted operator with the coefficients `t a + (1 - t) I`.
    refine (norm_le_mul_norm_value_add_sqrt_mul_norm_add_norm ((le_max_right _ _).trans hμ)
      u).trans (hest t ht μ ((le_max_left _ _).trans hμ) hν hH u hu _ ?_)
    rw [AffineMap.lineMap_apply_module]
    filter_upwards [Lp.coeFn_add (((1 - t) • L₀) u) ((t • L₁) u),
      Lp.coeFn_smul (1 - t) (L₀ u), Lp.coeFn_smul t (L₁ u), hL₀ u, hL₁ u] with x h₁ h₂ h₃ h₄ h₅
    rw [_root_.add_apply, h₁, Pi.add_apply, _root_.smul_apply, _root_.smul_apply, h₂, h₃,
      Pi.smul_apply, Pi.smul_apply, h₄, h₅, smul_eq_mul, smul_eq_mul, contraction_add,
      contraction_smul, contraction_smul]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring

/-! ### The operator `Δ - μ` at the start of the segment -/

/-- **`Δ - μ` is onto on a half-space.** If `L₀ u = tr D²u - μ u` on `H = {x | c₀ < ⟪x, ν⟫}`,
`μ > 0`, then every `g ∈ Lᵖ(H)` is `L₀ u` for some `u ∈ W^{2,p}(H)` vanishing on `∂H`. -/
private theorem surjective_trace_sub_mul_of_inner_lt (hp : 1 < p) (hp_top : p ≠ ⊤) {μ : ℝ}
    (hμ : 0 < μ) {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {ν : EuclideanSpace ℝ (Fin (n + 1))}
    {c₀ : ℝ} (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    {L₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2 →L[ℝ]
      Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H)}
    (hL₀ : ∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H,
      L₀ u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) (g) :
    ∃ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p ∧ L₀ u = g := by
  obtain ⟨u, hu0, hu, -⟩ :=
    Wkp.exists_firstOrder_mem_w1p0Submodule_and_smul_value_sub_trace_ae_eq_of_inner_lt hp hp_top
      hμ hν hH (Lp.memLp (-g))
  refine ⟨u, hu0, Lp.ext ?_⟩
  filter_upwards [hu, hL₀ u, Lp.coeFn_neg g] with x h₁ h₂ h₃
  rw [h₃, Pi.neg_apply] at h₁
  rw [h₂]
  linarith

/-- **Agreement across exponents for `Δ - μ` on a half-space.** Let `L₀ u = tr D²u - μ u` on
`W^{2,p}(H)` and `L₀' w = tr D²w - μ w` on `W^{2,r}(H)`, `μ > 0`, both injective on the functions
vanishing on `∂H`. If `L₀ v = L₀' w` almost everywhere on `H` for such `v` and `w`, then `v = w`
almost everywhere on `H`: both are the convolution of the heat resolvent kernel with the odd
extension of the common right-hand side. -/
private theorem value_ae_eq_of_trace_sub_mul_ae_eq_of_inner_lt (hp : 1 < p) (hp_top : p ≠ ⊤)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤) {μ : ℝ} (hμ : 0 < μ)
    {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}
    (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    {L₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2 →L[ℝ]
      Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H)}
    {L₀' : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H r 2 →L[ℝ]
      Lp ℝ r ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H)}
    (hL₀ : ∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H,
      L₀ u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x)
    (hL₀' : ∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H,
      L₀' u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x)
    (hinj : ∀ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p → L₀ u = 0 → u = 0)
    (hinj' : ∀ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H r → L₀' u = 0 → u = 0)
    {v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2}
    {w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H r 2}
    (hv : Wkp.firstOrder 1 v ∈ w1p0Submodule volume H p)
    (hw : Wkp.firstOrder 1 w ∈ w1p0Submodule volume H r)
    (h : (L₀ v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H] L₀' w) :
    (Wkp.value 2 v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H] Wkp.value 2 w := by
  -- The solution in `W^{2,q}` with datum `L₀ u` is `u` itself, with the explicit value.
  have hsol : ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)], 1 < q → q ≠ ⊤ →
      ∀ {L : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H q 2 →L[ℝ]
        Lp ℝ q ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H)},
      (∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H,
        L u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
          (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) →
      (∀ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H q → L u = 0 → u = 0) →
      ∀ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H q →
        (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
          =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H]
          heatResolventKernel μ ⋆ fun x => (H : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (⇑(-L u)) x - (H : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (⇑(-L u))
              (hyperplaneReflection ν c₀ x) := by
    intro q _ hq hq_top L hL hLinj u hu
    obtain ⟨u', hu'0, hu', hval⟩ :=
      Wkp.exists_firstOrder_mem_w1p0Submodule_and_smul_value_sub_trace_ae_eq_of_inner_lt hq hq_top
        hμ hν hH (Lp.memLp (-L u))
    have hLu : L (u' - u) = 0 := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (L u') (L u), hL u', hu', Lp.coeFn_neg (L u),
        Lp.coeFn_zero ℝ q ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H)]
        with x h₁ h₂ h₃ h₄ h₅
      rw [map_sub, h₁, Pi.sub_apply, h₂, h₅, Pi.zero_apply]
      rw [h₄, Pi.neg_apply] at h₃
      linarith
    have hm : Wkp.firstOrder 1 (u' - u) ∈ w1p0Submodule volume H q := by
      rw [Wkp.firstOrder_sub, ← ClosedSubmodule.mem_toSubmodule_iff]
      exact Submodule.sub_mem _ hu'0 hu
    rw [sub_eq_zero.1 (hLinj _ hm hLu)] at hval
    exact hval
  have hHm : MeasurableSet (H : Set (EuclideanSpace ℝ (Fin (n + 1)))) := H.isOpen.measurableSet
  have hρm : MeasurePreserving (hyperplaneReflection ν c₀) volume volume :=
    measurePreserving_hyperplaneReflection volume ν c₀
  -- The odd extensions of the two data agree almost everywhere.
  have hI := (ae_eq_restrict_iff_indicator_ae_eq hHm).1
    (((Lp.coeFn_neg (L₀ v)).trans (h.neg)).trans (Lp.coeFn_neg (L₀' w)).symm)
  have hF : (fun x => (H : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (⇑(-L₀ v)) x -
      (H : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (⇑(-L₀ v))
        (hyperplaneReflection ν c₀ x)) =ᵐ[volume]
      fun x => (H : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (⇑(-L₀' w)) x -
        (H : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (⇑(-L₀' w))
          (hyperplaneReflection ν c₀ x) := by
    filter_upwards [hI, hρm.quasiMeasurePreserving.ae_eq_comp hI] with x h₁ h₂
    simp only [Function.comp_apply] at h₂
    rw [h₁, h₂]
  refine (hsol hp hp_top hL₀ hinj v hv).trans ?_
  rw [convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (EventuallyEq.refl _ _) hF]
  exact (hsol hr hr_top hL₀' hinj' w hw).symm

/-! ### Solvability -/

/-- The equation `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` holds almost everywhere on `H` exactly when `L₁ u = f`,
for an operator `L₁` given by the left-hand side. -/
private theorem forall_sum_mul_inner_sub_mul_eq_iff {q : ℝ≥0∞} [Fact (1 ≤ q)] {μ : ℝ}
    {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {L₁ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H q 2 →L[ℝ]
      Lp ℝ q ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H)}
    (hL₁ : ∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H,
      L₁ u x = contraction (a x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H q 2)
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) ↔
      (L₁ u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H] f := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> filter_upwards [h, hL₁ u] with x hx hx'
  · rw [hx', contraction_apply, hx]
  · rw [← hx, hx', contraction_apply]

/-- **Krylov's shifted equation on a half-space is uniquely solvable in `W^{2,p}`.** Let
`2 < p < ∞`, and let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants
`λ, Λ`, whose operators `a(x)` have vanishing mean oscillation. Then there is `λ₀ > 0` such that
for every `μ ≥ λ₀`, every half-space `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0` and every
`f ∈ Lᵖ(H)` there is exactly one `u ∈ W^{2,p}(H)` whose first-order part lies in `W^{1,p}_0(H)`
with

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere on `H`.

The threshold does not depend on `H`. This is the half-space counterpart of
`TauCeti.PDE.exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO`. -/
theorem exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt (hp : 2 < p)
    (hp_top : p ≠ ⊤) {lam Lam : ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H),
        ∃! u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2,
          Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p ∧
          ∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
              EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x := by
  obtain ⟨K, C, lam₀, -, -, hlam₀, hseg⟩ :=
    exists_segment_of_memVMO_of_inner_lt hp hp_top hvmo hell
  refine ⟨lam₀, zero_lt_one.trans_le hlam₀, fun μ hμ H ν c₀ hν hH f => ?_⟩
  obtain ⟨L₀, L₁, hL₀, hL₁, -, hnorm⟩ := hseg μ hμ hν hH
  have hiff : ∀ v, (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 v x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 v x = f x) ↔ L₁ v = f := fun v => by
    rw [forall_sum_mul_inner_sub_mul_eq_iff hL₁, Lp.ext_iff]
  obtain ⟨u, ⟨hu0, hu⟩, huniq⟩ :=
    Wkp.existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap
      (fun t ht => ⟨C, hnorm t ht⟩)
      (surjective_trace_sub_mul_of_inner_lt (ENNReal.one_lt_two.trans hp) hp_top
        (zero_lt_one.trans_le (hlam₀.trans hμ)) hν hH hL₀) f
  exact ⟨u, ⟨hu0, (hiff u).2 hu⟩, fun v ⟨hv0, hv⟩ => huniq v ⟨hv0, (hiff v).1 hv⟩⟩

/-! ### Agreement of solutions across exponents -/

/-- `(L₁ - L₀) z` is the contraction of `D²z` with `a - I`, for `L₀ = Δ - μ` and
`L₁ = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ - μ`. -/
private theorem coeFn_sub_ae_eq_contraction_sub_one {q : ℝ≥0∞} [Fact (1 ≤ q)] {μ : ℝ}
    {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {L₀ L₁ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H q 2 →L[ℝ]
      Lp ℝ q ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H)}
    (hL₀ : ∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H,
      L₀ u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x)
    (hL₁ : ∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H,
      L₁ u x = contraction (a x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x)
    (z : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H q 2) :
    ((L₁ - L₀) z : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H]
        fun x => contraction (a x - 1) (Wkp.iteratedGradient 1 z x) := by
  filter_upwards [Lp.coeFn_sub (L₁ z) (L₀ z), hL₀ z, hL₁ z] with x h₁ h₂ h₃
  rw [_root_.sub_apply, h₁, Pi.sub_apply, h₂, h₃, contraction_sub, _root_.sub_apply,
    contraction_one, traceCLM_apply]
  ring

/-- An operator `T₀` at the start of a segment along which `‖u‖ ≤ C ‖T_t u‖` on the functions
vanishing on `∂H` is injective on them. -/
private theorem eq_zero_of_lineMap_zero {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {T₀ T₁ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H q 2 →L[ℝ]
      Lp ℝ q ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H)} {C : ℝ}
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H q →
      ‖u‖ ≤ C * ‖AffineMap.lineMap T₀ T₁ t u‖) :
    ∀ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H q → T₀ u = 0 → u = 0 := by
  intro u hu hT
  have h0 := hn 0 (left_mem_Icc.2 zero_le_one) u hu
  rw [AffineMap.lineMap_apply_zero, hT, norm_zero, mul_zero] at h0
  exact norm_le_zero_iff.1 h0

/-- **Solutions of Krylov's shifted equation on a half-space agree across exponents.** Let
`2 < p, r < ∞`, and let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with
constants `λ, Λ`, whose operators `a(x)` have vanishing mean oscillation. Then there is `λ₀ > 0`
such that for `μ ≥ λ₀` and every half-space `H = {x | c₀ < ⟪x, ν⟫}`, `ν ≠ 0`, if
`u ∈ W^{2,p}(H)` and `w ∈ W^{2,r}(H)` have first-order parts in `W^{1,p}_0(H)` and `W^{1,r}_0(H)`
and satisfy

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼw - μ w` almost everywhere on `H`,

then `u = w` almost everywhere on `H`. This is the half-space counterpart of
`TauCeti.PDE.exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO`. -/
theorem exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO_of_inner_lt
    (hp : 2 < p) (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 2 < r) (hr_top : r ≠ ⊤)
    {lam Lam : ℝ} (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2)
        (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H r 2),
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
        Wkp.firstOrder 1 w ∈ w1p0Submodule volume H r →
        (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x =
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 w x) →
        (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
          =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H] Wkp.value 2 w := by
  obtain ⟨K₁, C₁, lam₁, hK₁, hC₁, hlam₁, hseg₁⟩ :=
    exists_segment_of_memVMO_of_inner_lt hp hp_top hvmo hell
  obtain ⟨K₂, C₂, lam₂, hK₂, hC₂, -, hseg₂⟩ :=
    exists_segment_of_memVMO_of_inner_lt hr hr_top hvmo hell
  refine ⟨max lam₁ lam₂, zero_lt_one.trans_le (hlam₁.trans (le_max_left _ _)),
    fun μ hμ H ν c₀ hν hH u w hu hw h => ?_⟩
  have hμ0 : 0 < μ := zero_lt_one.trans_le (hlam₁.trans ((le_max_left _ _).trans hμ))
  obtain ⟨L₀, L₁, hL₀, hL₁, hLK, hnorm⟩ := hseg₁ μ ((le_max_left _ _).trans hμ) hν hH
  obtain ⟨L₀', L₁', hL₀', hL₁', hLK', hnorm'⟩ := hseg₂ μ ((le_max_right _ _).trans hμ) hν hH
  have hn := fun t ht u hu => (hnorm t ht u hu).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂) (norm_nonneg _))
  have hn' := fun t ht u hu => (hnorm' t ht u hu).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) (norm_nonneg _))
  have hcompat : ∀ z z', (Wkp.value 2 z : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H] Wkp.value 2 z' →
      ((L₁ - L₀) z : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H] (L₁' - L₀') z' :=
    fun z z' hz => by
      filter_upwards [coeFn_sub_ae_eq_contraction_sub_one hL₀ hL₁ z,
        coeFn_sub_ae_eq_contraction_sub_one hL₀' hL₁' z',
        Wkp.iteratedGradient_ae_eq_of_value_ae_eq 1 hz] with x h₁ h₂ h₃
      rw [h₁, h₂, h₃]
  have h₀ := fun v w hv hw h₀ => value_ae_eq_of_trace_sub_mul_ae_eq_of_inner_lt
    (ENNReal.one_lt_two.trans hp) hp_top (ENNReal.one_lt_two.trans hr) hr_top hμ0 hν hH hL₀ hL₀'
    (eq_zero_of_lineMap_zero hn) (eq_zero_of_lineMap_zero hn') (v := v) (w := w) hv hw h₀
  refine Wkp.value_ae_eq_of_coeFn_ae_eq_of_forall_norm_le_lineMap (add_nonneg hC₁ hC₂)
    (add_nonneg hK₁ hK₂) hn hn'
    (surjective_trace_sub_mul_of_inner_lt (ENNReal.one_lt_two.trans hp) hp_top hμ0 hν hH hL₀)
    (surjective_trace_sub_mul_of_inner_lt (ENNReal.one_lt_two.trans hr) hr_top hμ0 hν hH hL₀')
    (fun z => (hLK z).trans (by gcongr; linarith)) (fun z => (hLK' z).trans (by gcongr; linarith))
    hcompat h₀ hu hw ?_
  filter_upwards [h, hL₁ u, hL₁' w] with x hx h₁ h₂
  rw [h₁, h₂, contraction_apply, contraction_apply, hx]

/-- **`W^{2,r}` regularity for Krylov's shifted equation on a half-space.** Let `2 < p, r < ∞`,
and let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, whose
operators `a(x)` have vanishing mean oscillation. Then there is `λ₀ > 0` such that for `μ ≥ λ₀`
and every half-space `H = {x | c₀ < ⟪x, ν⟫}`, `ν ≠ 0`, if `u ∈ W^{2,p}(H)` has first-order part
in `W^{1,p}_0(H)` and satisfies `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere on `H` with
`f ∈ L^r(H)`, then `u ∈ W^{2,r}(H)` with first-order part in `W^{1,r}_0(H)`: some such
`w ∈ W^{2,r}(H)` equals `u` almost everywhere on `H`. -/
theorem exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt
    (hp : 2 < p) (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 2 < r) (hr_top : r ≠ ⊤)
    {lam Lam : ℝ} (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2)
        (f : Lp ℝ r ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H)),
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
        (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H r 2,
          Wkp.firstOrder 1 w ∈ w1p0Submodule volume H r ∧
          (Wkp.value 2 w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
            =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H] Wkp.value 2 u := by
  obtain ⟨lam₁, hlam₁, h₁⟩ :=
    exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO_of_inner_lt hp hp_top hr
      hr_top hvmo hell
  obtain ⟨lam₂, -, h₂⟩ :=
    exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt hr hr_top hvmo hell
  refine ⟨max lam₁ lam₂, lt_max_of_lt_left hlam₁, fun μ hμ H ν c₀ hν hH u f hu heq => ?_⟩
  obtain ⟨w, ⟨hw0, hw⟩, -⟩ := h₂ μ ((le_max_right _ _).trans hμ) hν hH f
  refine ⟨w, hw0, (h₁ μ ((le_max_left _ _).trans hμ) hν hH u w hu hw0 ?_).symm⟩
  filter_upwards [heq, hw] with x hx hx'
  rw [hx, hx']

/-- **Integrability gain on a half-space for coefficients of vanishing mean oscillation** (the
counterpart of Gilbarg–Trudinger, Lemma 9.16, near a flat boundary). Let `2 < p, r < ∞` and let
`a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, neither
symmetric nor continuous in general, whose operators `a(x)` have vanishing mean oscillation. Let
`H = {x | c₀ < ⟪x, ν⟫}`, `ν ≠ 0`, and let `u ∈ W^{2,p}(H)` have first-order part in
`W^{1,p}_0(H)` and solve

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on `H`, where `u, f ∈ Lʳ(H)`.

Then `u ∈ W^{2,r}(H)` with first-order part in `W^{1,r}_0(H)`: its value is the value of such an
element `v` of `W^{2,r}(H)`, and the weak Hessians of `u` and `v` agree almost everywhere. This is
the half-space counterpart of `TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO`.
-/
theorem exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO_of_inner_lt (hp : 2 < p)
    (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 2 < r) (hr_top : r ≠ ⊤) {lam Lam : ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ} (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2)
    (hu : Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : MemLp f r ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H))
    (hur : MemLp (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) r
      ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H))
    (heq : ∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ = f x) :
    ∃ v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H r 2,
      Wkp.firstOrder 1 v ∈ w1p0Submodule volume H r ∧
      (Wkp.value 2 v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H] Wkp.value 2 u ∧
      (Wkp.iteratedGradient 1 v : EuclideanSpace ℝ (Fin (n + 1)) →
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
        =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H]
          Wkp.iteratedGradient 1 u := by
  obtain ⟨lam₀, -, h⟩ :=
    exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt hp hp_top
      hr hr_top hvmo hell
  have hg := hf.sub (hur.const_mul lam₀)
  obtain ⟨v, hv0, hv⟩ := h lam₀ le_rfl hν hH u (hg.toLp _) hu (by
    filter_upwards [heq, hg.coeFn_toLp] with x hx hx'
    rw [hx, hx', Pi.sub_apply])
  exact ⟨v, hv0, hv, Wkp.iteratedGradient_ae_eq_of_value_ae_eq 1 hv⟩

end PDE

end TauCeti
