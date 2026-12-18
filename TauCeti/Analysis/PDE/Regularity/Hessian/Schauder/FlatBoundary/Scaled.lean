/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.FlatBoundary.LowerOrder
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.InnerProductSpace.HalfSpace
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecificLimits.Absorption

/-!
# The Schauder estimate at a flat boundary in scaled form

Let `H = {x | c₀ < ⟪x, ν⟫}` be an open half-space of `ℝ^{n+1}`, `ν ≠ 0`, with closure
`closure H = {x | c₀ ≤ ⟪x, ν⟫}`, let `0 < α < 1`, and let
`L u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + b · ∇u + c u` be a non-divergence-form operator whose principal part is
uniformly elliptic and bounded with constants `0 < λ ≤ Λ` on `S_{2r} = B(x₀, 2r) ∩ closure H`.
This file proves the `C^{2,α}` estimate up to the flat boundary
`∂H` in scaled form, in the `TauCeti.PDE` namespace,
`exists_holderOnWith_iteratedFDeriv_two_closedBall_of_add_fderiv_add_mul_of_halfSpace`:
for every bound `M` there is a constant `C`, depending only on `n`, `α`, `λ`, `Λ` and `M`, such
that whenever the dimensionless coefficient quantities

`r^α [a]_α`, `r ‖b‖_∞`, `r^{1+α} [b]_α`, `r² ‖c‖_∞`, `r^{2+α} [c]_α`

are at most `M`, every `u` which is `C²` near `S_{2r}`, vanishes on `B(x₀, 2r) ∩ ∂H` and has
`α`-Hölder Hessian on `S_{2r}` satisfies

`[D²u]_{α; closedBall x₀ r ∩ closure H} ≤ C (r^{-2-α} sup_{S_{2r}} |u| + [L u]_{α; B(x₀, 2r) ∩ H})`.

Both sides scale in the same way under `u ↦ u(x₀ + r ·)`, and `C` depends neither on `r`, nor on
the centre, nor on the half-space. Unlike the estimate on small half-balls, in the
`TauCeti.PDE` namespace
`exists_holderOnWith_iteratedFDeriv_two_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul_of_halfSpace`,
whose constant depends on the radii and which needs bounds on `u`, `Du` and `D²u` on the right,
only the supremum of `|u|` remains among the lower-order terms. The Hölder constant of `D²u` on
`S_{2r}` is assumed finite, with any value, and does not enter the estimate. This is the boundary
counterpart of the interior estimate in scaled form, in the `TauCeti.PDE` namespace
`exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul`.

Dividing `a`, `b` and `c` by `λ` divides `L u` by `λ` and normalizes the ellipticity constants to
`1` and `Λ / λ`. So the estimate also holds with a constant depending only on `n`, `α`, a bound for
the ratio `Λ / λ` and a bound `M` for the dimensionless coefficient quantities divided by `λ`, with
`[L u]_α / λ` in place of `[L u]_α`
(`exists_holderOnWith_iteratedFDeriv_two_closedBall_of_add_fderiv_add_mul_of_halfSpace_of_le_mul`).

## The argument

The estimate on small half-balls applies at every centre of `closure H`, whether or not the ball
meets `∂H`. Dilating it by `y ↦ δ y`, at radius `1` and with the bound `M` on the dilated
lower-order coefficients, gives it on every ball `B(y, δ)` with `[a]_α δ^α` below a threshold
depending only on `n`, `α`, `λ` and `Λ`: there `[D²u]_α` on `closedBall y (δ / 2) ∩ closure H`
is at most a constant times
`[L u]_α + δ^{-2-α} sup |u| + δ^{-1-α} sup ‖Du‖ + δ^{-α} sup ‖D²u‖`.

For `r ≤ s < t` with `t - s` small compared with `r`, put `δ = (t - s) / 2`. A point `z` of
`closure H` is the end of a segment of length `2 ε` normal to `∂H` whose other end `z'` is the
centre of a closed ball of radius `2 ε` in `closure H`. The local interpolation inequalities at
`z'` (`HolderOnWith.norm_fderiv_le_of_contDiffOn`,
`HolderOnWith.norm_iteratedFDeriv_two_le_of_contDiffOn`), together with the Hölder bound for
`D²u` and the mean value inequality along the segment, give
`‖Du(z)‖ ≤ 5 M_u / ε + 11 H ε^{1+α}` and `‖D²u(z)‖ ≤ 2 M_u / ε² + 5 H ε^α`, where `H` is the
Hölder constant of `D²u` on `closedBall x₀ t ∩ closure H`. At the scale `ε = κ δ`, with a small
fixed `κ`, covering `closedBall x₀ s ∩ closure H` by the sets `closedBall y (δ / 2) ∩ closure H`
(`HolderOnWith.of_dist_lt_of_dist_le`) gives

`Φ(s) ≤ Φ(t) / 2 + A (t - s)^{-2-α} + C [L u]_α`

for the Hölder constant `Φ(s)` of `D²u` on `closedBall x₀ s ∩ closure H`, with `A` a multiple of
`sup |u|`, and the absorption lemma (`TauCeti.exists_le_mul_mul_rpow_add_of_le_mul_add`) bounds
`Φ(r)`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 6.5 and Lemma 6.35 (the boundary estimate on half-balls, and interpolation up to a flat
  boundary).
* M. Giaquinta, *Multiple Integrals in the Calculus of Variations and Nonlinear Elliptic
  Systems*, Chapter V, Lemma 3.1 (the absorption lemma).
-/

public section

noncomputable section

open Metric Set
open scoped InnerProductSpace NNReal

namespace TauCeti.PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- Under a dilation `e y = δ y`, the operator `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ + b · ∇ + c` at a point, applied to
`u ∘ e` with the coefficients `a`, `δ b`, `δ² c`, is `δ²` times the operator applied to `u` at
`e y`. -/
private theorem operator_comp_dilation (e : E ≃L[ℝ] E) {δ : ℝ} (he : ∀ y, e y = δ • y)
    (a : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (b : E) (c : ℝ) (u : E → ℝ) (y : E) :
    ∑ i, ∑ j, a i j • fderiv ℝ (fderiv ℝ (u ∘ e)) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (u ∘ e) y (δ • b) + δ ^ 2 * c * (u ∘ e) y =
      δ ^ 2 * (∑ i, ∑ j, a i j • fderiv ℝ (fderiv ℝ u) (e y)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u (e y) b +
          c * u (e y)) := by
  rw [e.comp_right_fderiv]
  simp only [e.fderiv_fderiv_comp_right_apply_apply, he, map_smul, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    Finset.mul_sum, mul_add]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · ring
  · ring

/-- **The estimate on small half-balls at every radius.** Dilating the estimate on small
half-balls with lower-order terms by `y ↦ δ y` gives a threshold `c₁` and a constant `C`,
depending only on `n`, `α`, `λ`, `Λ` and `M`, such that on every ball `B(x₀, δ)` centred in
`closure H` with `[a]_α δ^α ≤ c₁`, and with `δ ‖b‖`, `δ^{1+α} [b]_α`, `δ² ‖c‖` and `δ^{2+α} [c]_α`
at most `M`, the Hölder constant of `D²u` on `closedBall x₀ (δ / 2) ∩ closure H` is at most
`C (δ^{2+α} K + N₀ + δ N₁ + δ² N₂) δ^{-2-α}`, where `K` bounds `[L u]_α` and `N₀`, `N₁`, `N₂`
bound `|u|`, `‖Du‖` and `‖D²u‖` on `B(x₀, δ) ∩ closure H`. -/
private theorem exists_holderOnWith_iteratedFDeriv_two_closedBall_half_inter_of_mul_rpow_le
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) (M : ℝ≥0) :
    ∃ c₁ : ℝ≥0, 0 < c₁ ∧ ∃ C : ℝ≥0,
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : E → E} {c : E → ℝ} {x₀ ν : E}
        {c₀ : ℝ} {δ Ka Kb Mb Kc Mc : ℝ≥0}, ν ≠ 0 → c₀ ≤ ⟪x₀, ν⟫_ℝ → 0 < δ →
      Ka * δ ^ (α : ℝ) ≤ c₁ → Mb * δ ≤ M → Kb * δ ^ (1 + (α : ℝ)) ≤ M → Mc * δ ^ 2 ≤ M →
      Kc * δ ^ (2 + (α : ℝ)) ≤ M →
      (∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ (a x₀).toQuadraticForm' ξ) →
      (∀ ξ : E, (a x₀).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
      (∀ i j, HolderOnWith Ka α (fun x => a x i j) (closedBall x₀ δ ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ})) →
      (∀ x ∈ ball x₀ δ ∩ {x | c₀ < ⟪x, ν⟫_ℝ}, ∀ i j, |a x i j| ≤ Lam) →
      HolderOnWith Kb α b (ball x₀ δ ∩ {x | c₀ < ⟪x, ν⟫_ℝ}) →
      (∀ x ∈ ball x₀ δ ∩ {x | c₀ < ⟪x, ν⟫_ℝ}, ‖b x‖ ≤ Mb) →
      HolderOnWith Kc α c (ball x₀ δ ∩ {x | c₀ < ⟪x, ν⟫_ℝ}) →
      (∀ x ∈ ball x₀ δ ∩ {x | c₀ < ⟪x, ν⟫_ℝ}, |c x| ≤ Mc) →
      ∀ {U : Set E} {u : E → ℝ} {N₀ N₁ N₂ K V : ℝ≥0}, IsOpen U →
        ball x₀ δ ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ} ⊆ U → ContDiffOn ℝ 2 u U →
        (∀ x ∈ ball x₀ δ, ⟪x, ν⟫_ℝ = c₀ → u x = 0) →
        (∀ x ∈ ball x₀ δ ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}, |u x| ≤ N₀) →
        (∀ x ∈ ball x₀ δ ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}, ‖fderiv ℝ u x‖ ≤ N₁) →
        (∀ x ∈ ball x₀ δ ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}, ‖iteratedFDeriv ℝ 2 u x‖ ≤ N₂) →
        HolderOnWith V α (iteratedFDeriv ℝ 2 u) (ball x₀ δ ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) →
        HolderOnWith K α (fun x => ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u x (b x) +
            c x * u x) (ball x₀ δ ∩ {x | c₀ < ⟪x, ν⟫_ℝ}) →
        HolderOnWith (C * (δ ^ 2 * (K * δ ^ (α : ℝ)) + (N₀ + δ * N₁ + δ ^ 2 * N₂)) *
          δ⁻¹ ^ 2 * δ⁻¹ ^ (α : ℝ)) α (iteratedFDeriv ℝ 2 u)
          (closedBall x₀ (δ / 2) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) := by
  obtain ⟨C₀, -, hhalf⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul_of_halfSpace
      hα hα1 (n := n)
  -- The threshold `c₁` makes the scale condition of the half-ball estimate hold at radius `1`.
  set D : ℝ := 2 * (C₀ * (Lam / lam) ^ (1 + ((n : ℝ) + 1) / 4 + α / 2)) * ((n : ℝ) + 1) ^ 2 *
    (1 + 2 ^ (α : ℝ))
  obtain ⟨c, hc, hDc⟩ := exists_pos_mul_lt hlam D
  set c₁ : ℝ≥0 := c.toNNReal
  have hcc : (c₁ : ℝ) = c := Real.coe_toNNReal c hc.le
  have hc₁ : 2 * (C₀ * (Lam / lam) ^ (1 + ((n : ℝ) + 1) / 4 + α / 2)) * ((n : ℝ) + 1) ^ 2 *
      ((1 + 2 ^ (α : ℝ)) * c₁ * (1 : ℝ) ^ (α : ℝ)) ≤ lam := by
    calc _ = D * c := by rw [Real.one_rpow, mul_one, hcc]; ring
      _ ≤ lam := hDc.le
  obtain ⟨C₁, hC₁⟩ := hhalf (L := c₁) (M := Lam.toNNReal) hlam hc₁ (ρ := 1 / 2) (by norm_num) M
  refine ⟨c₁, Real.toNNReal_pos.2 hc, C₁, ?_⟩
  intro a b c x₀ ν c₀ δ Ka Kb Mb Kc Mc hν hx₀ hδ hKa hMbM hKbM hMcM hKcM hlo hup hhol hent hb hbM
    hc hcM U u N₀ N₁ N₂ K V hU hBU hu hu0 hN₀ hN₁ hN₂ hV hK
  -- The dilation `e y = δ y` maps `B(x₁, ρ) ∩ {c₀ / δ ≤ ⟪·, ν⟫}` onto
  -- `B(x₀, δ ρ) ∩ {c₀ ≤ ⟪·, ν⟫}`, where `x₁ = δ⁻¹ x₀`.
  have hδ' : (0 : ℝ) < δ := hδ
  set e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 (δ : ℝ) hδ'.ne')
  have he : ∀ y, e y = (δ : ℝ) • y := fun y => by simp [e, Units.smul_def]
  have hnorm : ‖(e : E →L[ℝ] E)‖ ≤ δ :=
    ContinuousLinearMap.opNorm_le_bound _ δ.coe_nonneg fun y => by
      rw [ContinuousLinearEquiv.coe_coe, he, norm_smul, Real.norm_of_nonneg δ.coe_nonneg]
  have hnorms : ‖(e.symm : E →L[ℝ] E)‖₊ ≤ δ⁻¹ := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_inv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    rw [ContinuousLinearEquiv.coe_coe, show e.symm y = (δ : ℝ)⁻¹ • y by
      rw [e.symm_apply_eq, he, smul_inv_smul₀ hδ'.ne'], norm_smul,
      Real.norm_of_nonneg (by positivity)]
  set x₁ : E := (δ : ℝ)⁻¹ • x₀
  set c₂ : ℝ := c₀ / δ
  have hx₁ : e x₁ = x₀ := by rw [he, smul_inv_smul₀ hδ'.ne']
  have hdist : ∀ y z, dist (e y) (e z) = δ * dist y z := fun y z => by
    rw [he, he, dist_smul₀, Real.norm_of_nonneg δ.coe_nonneg]
  have hinner : ∀ y, ⟪e y, ν⟫_ℝ = δ * ⟪y, ν⟫_ℝ := fun y => by rw [he, real_inner_smul_left]
  have hle : ∀ y, c₀ ≤ ⟪e y, ν⟫_ℝ ↔ c₂ ≤ ⟪y, ν⟫_ℝ := fun y => by
    rw [hinner, div_le_iff₀' hδ']
  have hlt : ∀ y, c₀ < ⟪e y, ν⟫_ℝ ↔ c₂ < ⟪y, ν⟫_ℝ := fun y => by
    rw [hinner, div_lt_iff₀' hδ']
  have hlip : LipschitzWith δ e := LipschitzWith.of_dist_le_mul fun y z => (hdist y z).le
  have hmB : ∀ {ρ : ℝ} {y : E}, y ∈ ball x₁ ρ → e y ∈ ball x₀ (δ * ρ) := fun {ρ y} hy => by
    rw [mem_ball, ← hx₁, hdist]
    rw [mem_ball] at hy
    exact mul_lt_mul_of_pos_left hy hδ'
  have hmBle : MapsTo e (ball x₁ 1 ∩ {y | c₂ ≤ ⟪y, ν⟫_ℝ}) (ball x₀ δ ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) :=
    fun y hy => ⟨by simpa using hmB hy.1, (hle y).2 hy.2⟩
  have hmBlt : MapsTo e (ball x₁ 1 ∩ {y | c₂ < ⟪y, ν⟫_ℝ}) (ball x₀ δ ∩ {x | c₀ < ⟪x, ν⟫_ℝ}) :=
    fun y hy => ⟨by simpa using hmB hy.1, (hlt y).2 hy.2⟩
  have hmC : MapsTo e (closedBall x₁ 1 ∩ {y | c₂ ≤ ⟪y, ν⟫_ℝ})
      (closedBall x₀ δ ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) := fun y hy => by
    refine ⟨?_, (hle y).2 hy.2⟩
    rw [mem_closedBall, ← hx₁, hdist]
    have := mem_closedBall.1 hy.1
    nlinarith
  have hpre : e ⁻¹' (closedBall x₀ (δ / 2) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) =
      closedBall x₁ (1 / 2) ∩ {y | c₂ ≤ ⟪y, ν⟫_ℝ} := by
    ext y
    simp only [mem_preimage, mem_inter_iff, mem_closedBall, mem_ofPred_eq, ← hx₁, hdist, hle y]
    constructor <;> rintro ⟨h, h'⟩ <;> refine ⟨?_, h'⟩ <;> nlinarith
  -- The bounds for `v = u ∘ e`, which scale with `δ`.
  set Nv : ℝ≥0 := N₀ + δ * N₁ + δ ^ 2 * N₂
  have hNv : (N₀ : ℝ) ≤ Nv ∧ (δ : ℝ) * N₁ ≤ Nv ∧ (δ : ℝ) ^ 2 * N₂ ≤ Nv := by
    have h0 : (0 : ℝ) ≤ δ * N₁ := by positivity
    have h1 : (0 : ℝ) ≤ δ ^ 2 * N₂ := by positivity
    simp only [Nv, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow]
    exact ⟨by linarith [N₀.coe_nonneg], by linarith [N₀.coe_nonneg], by linarith [N₀.coe_nonneg]⟩
  have hb1 : ∀ y ∈ ball x₁ 1 ∩ {y | c₂ ≤ ⟪y, ν⟫_ℝ}, ‖fderiv ℝ (u ∘ e) y‖ ≤ Nv := fun y hy => by
    rw [← norm_iteratedFDeriv_one]
    refine (e.norm_iteratedFDeriv_comp_right_le u y 1).trans ?_
    rw [pow_one, norm_iteratedFDeriv_one]
    exact (mul_le_mul hnorm (hN₁ _ (hmBle hy)) (norm_nonneg _) δ.coe_nonneg).trans hNv.2.1
  have hb2 : ∀ y ∈ ball x₁ 1 ∩ {y | c₂ ≤ ⟪y, ν⟫_ℝ}, ‖iteratedFDeriv ℝ 2 (u ∘ e) y‖ ≤ Nv :=
    fun y hy => by
      refine (e.norm_iteratedFDeriv_comp_right_le u y 2).trans ?_
      exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (hN₂ _ (hmBle hy))
        (norm_nonneg _) (by positivity)).trans hNv.2.2
  -- The Hessian of `v` is Hölder on `B(x₁, 1) ∩ {c₂ ≤ ⟪·, ν⟫}`, with some constant.
  set Lm := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
    fun _ : Fin 2 => (e : E →L[ℝ] E)
  have hVv := Lm.lipschitzWith.holderWith.comp_holderOnWith
    (hV.comp (hlip.holderWith.holderOnWith (ball x₁ 1 ∩ {y | c₂ ≤ ⟪y, ν⟫_ℝ})) hmBle)
  rw [mul_one, one_mul] at hVv
  have hD2 : iteratedFDeriv ℝ 2 (u ∘ e) = Lm ∘ iteratedFDeriv ℝ 2 u ∘ e := by
    funext y
    simpa [Lm] using e.iteratedFDeriv_comp_right u y 2
  -- The dilated coefficients `b ∘ e` scaled by `δ` and `c ∘ e` scaled by `δ²`.
  have hδn : ‖(δ : ℝ)‖ = δ := Real.norm_of_nonneg δ.coe_nonneg
  have hδ2n : ‖(δ : ℝ) ^ 2‖ = (δ : ℝ) ^ 2 := Real.norm_of_nonneg (by positivity)
  have hbv : HolderOnWith M α (fun y => (δ : ℝ) • b (e y)) (ball x₁ 1 ∩ {y | c₂ < ⟪y, ν⟫_ℝ}) := by
    have h := (hb.comp (hlip.holderWith.holderOnWith _) hmBlt).smul (δ : ℝ)
    rw [mul_one] at h
    refine h.mono_const ?_
    rw [← NNReal.coe_le_coe]
    have hKbM' : (Kb : ℝ) * δ ^ (1 + (α : ℝ)) ≤ M := by exact_mod_cast hKbM
    push_cast
    rw [hδn, Real.rpow_add hδ', Real.rpow_one] at *
    linarith [hKbM']
  have hcv : HolderOnWith M α (fun y => (δ : ℝ) ^ 2 * c (e y))
      (ball x₁ 1 ∩ {y | c₂ < ⟪y, ν⟫_ℝ}) := by
    have h := (hc.comp (hlip.holderWith.holderOnWith _) hmBlt).smul ((δ : ℝ) ^ 2)
    rw [mul_one] at h
    refine h.mono_const ?_
    rw [← NNReal.coe_le_coe]
    have hKcM' : (Kc : ℝ) * δ ^ (2 + (α : ℝ)) ≤ M := by exact_mod_cast hKcM
    push_cast
    rw [hδ2n]
    rw [Real.rpow_add hδ', Real.rpow_two] at hKcM'
    linarith [hKcM']
  -- The operator applied to `v` is `δ²` times the operator applied to `u`, at `e y`.
  have hKv : HolderOnWith (δ ^ 2 * (K * δ ^ (α : ℝ))) α (fun y => ∑ i, ∑ j, a (e y) i j •
      fderiv ℝ (fderiv ℝ (u ∘ e)) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (u ∘ e) y ((δ : ℝ) • b (e y)) + (δ : ℝ) ^ 2 * c (e y) * (u ∘ e) y)
      (ball x₁ 1 ∩ {y | c₂ < ⟪y, ν⟫_ℝ}) := by
    refine HolderOnWith.of_dist_le fun y hy z hz => ?_
    rw [operator_comp_dilation e he, operator_comp_dilation e he, Real.dist_eq, ← mul_sub,
      abs_mul, abs_of_nonneg (by positivity), ← Real.dist_eq]
    have h := hK.dist_le (hmBlt hy) (hmBlt hz)
    rw [hdist, Real.mul_rpow δ.coe_nonneg dist_nonneg] at h
    push_cast
    calc (δ : ℝ) ^ 2 * dist _ _ ≤ δ ^ 2 * (K * (δ ^ (α : ℝ) * dist y z ^ (α : ℝ))) := by gcongr
      _ = _ := by ring
  have hres := hC₁ (a := fun y => a (e y)) (b := fun y => (δ : ℝ) • b (e y))
    (c := fun y => (δ : ℝ) ^ 2 * c (e y)) (x₀ := x₁) (ν := ν) (c₀ := c₂) hν
    (by rw [← hle, hx₁]; exact hx₀) (by simpa only [hx₁] using hlo) (by simpa only [hx₁] using hup)
    (fun i j => by
      have h := (hhol i j).comp (hlip.holderWith.holderOnWith _) hmC
      rw [mul_one] at h
      exact h.mono_const hKa)
    (fun y hy i j => (hent (e y) (hmBlt hy) i j).trans (Real.le_coe_toNNReal _))
    hbv
    (fun y hy => by
      rw [norm_smul, hδn]
      calc (δ : ℝ) * ‖b (e y)‖ ≤ δ * Mb := by gcongr; exact hbM _ (hmBlt hy)
        _ = Mb * δ := mul_comm _ _
        _ ≤ M := by exact_mod_cast hMbM)
    hcv
    (fun y hy => by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (δ : ℝ) ^ 2 * |c (e y)| ≤ (δ : ℝ) ^ 2 * Mc := by gcongr; exact hcM _ (hmBlt hy)
        _ = Mc * (δ : ℝ) ^ 2 := mul_comm _ _
        _ ≤ (M : ℝ) := by exact_mod_cast hMcM)
    (U := e ⁻¹' U) (u := u ∘ e) (N := Nv) (hU.preimage e.continuous)
    (fun y hy => hBU (hmBle hy)) (hu.comp e.contDiff.contDiffOn (mapsTo_preimage e U))
    (fun y hy hyν => hu0 (e y) (by simpa using hmB hy)
      (by rw [hinner, hyν]; simp only [c₂]; field_simp))
    (fun y hy => (hN₀ (e y) (hmBle hy)).trans hNv.1) hb1 hb2 (hD2 ▸ hVv) hKv
  -- Back to `u`: precompose with `e⁻¹`, which costs `δ^{-2-α}`.
  have hu' := e.holderOnWith_iteratedFDeriv_of_comp_right
    (s := closedBall x₀ (δ / 2) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) (by rw [hpre]; exact hres)
  refine hu'.mono_const ?_
  gcongr

/-- **Interpolation near a flat boundary.** Let `u` be `C²` on an open set `U ⊇ T`, with `D²u`
`α`-Hölder with constant `H` on `T` and `|u| ≤ M_u` there. If `z` lies on the sphere of radius
`2 ε` about the centre `z'` of a closed ball of radius `2 ε` in `T`, then
`‖Du(z)‖ ≤ 5 M_u / ε + 11 H ε^{1+α}` and `‖D²u(z)‖ ≤ 2 M_u / ε² + 5 H ε^α`. -/
private theorem norm_fderiv_le_and_norm_iteratedFDeriv_two_le_of_closedBall_subset {U T : Set E}
    {u : E → ℝ} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hTU : T ⊆ U) {H α : ℝ≥0}
    (hα1 : α ≤ 1) (hH : HolderOnWith H α (iteratedFDeriv ℝ 2 u) T) {Mu : ℝ}
    (hMu : ∀ y ∈ T, |u y| ≤ Mu) {z z' : E} {ε : ℝ} (hε : 0 < ε)
    (hT : closedBall z' (2 * ε) ⊆ T) (hz : dist z z' = 2 * ε) :
    ‖fderiv ℝ u z‖ ≤ 5 * Mu / ε + 11 * H * ε ^ (1 + (α : ℝ)) ∧
      ‖iteratedFDeriv ℝ 2 u z‖ ≤ 2 * Mu / ε ^ 2 + 5 * H * ε ^ (α : ℝ) := by
  have hM : ∀ y ∈ T, ‖u y‖ ≤ Mu := fun y hy => by rw [Real.norm_eq_abs]; exact hMu y hy
  have hzB : z ∈ closedBall z' (2 * ε) := mem_closedBall.2 hz.le
  have hseg : segment ℝ z z' ⊆ T :=
    ((convex_closedBall z' _).segment_subset hzB (mem_closedBall_self (by positivity))).trans hT
  have h2 := hH.norm_iteratedFDeriv_two_le_of_contDiffOn_of_mem hU hu hTU hM (hT hzB) hε hT
  have h1 := hH.norm_fderiv_le_of_contDiffOn_of_segment_subset hU hu hTU hM hseg hε hT
  -- `(2 ε)^α ≤ 2 ε^α` and `ε ε^α = ε^{1+α}`.
  have hpow : (2 * ε) ^ (α : ℝ) ≤ 2 * ε ^ (α : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hε.le]
    gcongr
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1
  have hpow1 : ε ^ (1 + (α : ℝ)) = ε * ε ^ (α : ℝ) := by
    rw [Real.rpow_add hε, Real.rpow_one]
  have hHp : (H : ℝ) * (2 * ε) ^ (α : ℝ) ≤ 2 * H * ε ^ (α : ℝ) := by
    nlinarith [H.coe_nonneg]
  rw [hz] at h1 h2
  have hB : 2 * Mu / ε ^ 2 + 3 * H * ε ^ (α : ℝ) + H * (2 * ε) ^ (α : ℝ) ≤
      2 * Mu / ε ^ 2 + 5 * H * ε ^ (α : ℝ) := by linarith
  refine ⟨h1.trans ?_, h2.trans hB⟩
  have e : 2 * ε * (2 * Mu / ε ^ 2 + 5 * H * ε ^ (α : ℝ)) =
      4 * Mu / ε + 10 * H * (ε * ε ^ (α : ℝ)) := by
    field_simp
    ring
  calc _ ≤ Mu / ε + H * ε ^ (1 + (α : ℝ)) +
        2 * ε * (2 * Mu / ε ^ 2 + 5 * H * ε ^ (α : ℝ)) := by gcongr
    _ = _ := by
        rw [e, hpow1]
        field_simp
        ring

/-- **Interpolation up to a flat boundary.** Let `u` be `C²` on an open set `U ⊇ T`, with `D²u`
`α`-Hölder with constant `H` on `T` and `|u| ≤ M_u` there. If `z ∈ closure H` and the part of the
closed ball of radius `4 ε` about `z` in `closure H` lies in `T`, then
`‖Du(z)‖ ≤ 5 M_u / ε + 11 H ε^{1+α}` and `‖D²u(z)‖ ≤ 2 M_u / ε² + 5 H ε^α`: the ball of radius
`2 ε` about `z + (2 ε / ‖ν‖) ν` lies there. -/
private theorem norm_fderiv_le_and_norm_iteratedFDeriv_two_le_of_halfSpace {U T : Set E}
    {u : E → ℝ} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hTU : T ⊆ U) {H α : ℝ≥0}
    (hα1 : α ≤ 1) (hH : HolderOnWith H α (iteratedFDeriv ℝ 2 u) T) {Mu : ℝ}
    (hMu : ∀ y ∈ T, |u y| ≤ Mu) {ν z : E} {c₀ ε : ℝ} (hν : ν ≠ 0) (hzν : c₀ ≤ ⟪z, ν⟫_ℝ)
    (hε : 0 < ε) (hT : closedBall z (4 * ε) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ} ⊆ T) :
    ‖fderiv ℝ u z‖ ≤ 5 * Mu / ε + 11 * H * ε ^ (1 + (α : ℝ)) ∧
      ‖iteratedFDeriv ℝ 2 u z‖ ≤ 2 * Mu / ε ^ 2 + 5 * H * ε ^ (α : ℝ) := by
  have hνn : 0 < ‖ν‖ := norm_pos_iff.2 hν
  set z' : E := z + (2 * ε / ‖ν‖) • ν
  have hzz' : dist z z' = 2 * ε := by
    rw [dist_eq_norm, show z - z' = -((2 * ε / ‖ν‖) • ν) by simp [z'], norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hνn.ne']
  have hz'ν : ⟪z', ν⟫_ℝ = ⟪z, ν⟫_ℝ + 2 * ε * ‖ν‖ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  refine norm_fderiv_le_and_norm_iteratedFDeriv_two_le_of_closedBall_subset hU hu hTU hα1 hH hMu
    hε (fun w hw => hT ⟨?_, ?_⟩) hzz'
  · have hw' : dist w z' ≤ 2 * ε := mem_closedBall.1 hw
    rw [mem_closedBall]
    linarith [dist_triangle w z' z, dist_comm z z']
  · have h := real_inner_le_norm (z' - w) ν
    rw [inner_sub_left, ← dist_eq_norm, dist_comm] at h
    have h' : dist w z' * ‖ν‖ ≤ 2 * ε * ‖ν‖ :=
      mul_le_mul_of_nonneg_right (mem_closedBall.1 hw) hνn.le
    exact mem_ofPred.2 (by linarith)

/-- The arithmetic of one covering step: the constant of the estimate on a half-ball of radius
`δ`, with `‖Du‖` and `‖D²u‖` interpolated near the boundary at scale `κ δ`, plus the contribution
of points at distance at least `δ / 2`. -/
private theorem covering_step_le {C₁ K Mu H δ κ α : ℝ} (hC₁ : 0 ≤ C₁)
    (hMu : 0 ≤ Mu) (hH : 0 ≤ H) (hδ : 0 < δ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    C₁ * (δ ^ 2 * (K * δ ^ α) + (Mu + δ * (5 * Mu / (κ * δ) + 11 * H * (κ * δ) ^ (1 + α)) +
        δ ^ 2 * (2 * Mu / (κ * δ) ^ 2 + 5 * H * (κ * δ) ^ α))) * δ⁻¹ ^ 2 * δ⁻¹ ^ α +
      2 * (2 * Mu / (κ * δ) ^ 2 + 5 * H * (κ * δ) ^ α) * (δ / 2) ^ (-α) ≤
    C₁ * K + (8 * C₁ + 8) * κ⁻¹ ^ 2 * δ ^ (-(2 + α)) * Mu + (16 * C₁ + 20) * κ ^ α * H := by
  have hk0 : 0 ≤ κ ^ α := (Real.rpow_pos_of_pos hκ α).le
  have h2α : (2 : ℝ) ^ α ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1
  have hkδ : (κ * δ) ^ α = κ ^ α * δ ^ α := Real.mul_rpow hκ.le hδ.le
  have hkδ1 : (κ * δ) ^ (1 + α) = κ * δ * (κ ^ α * δ ^ α) := by
    rw [Real.rpow_add' (by positivity) (by linarith), Real.rpow_one, hkδ]
  have hδinv : δ⁻¹ ^ α = (δ ^ α)⁻¹ := Real.inv_rpow hδ.le α
  have hδneg : δ ^ (-(2 + α)) = (δ ^ 2 * δ ^ α)⁻¹ := by
    rw [Real.rpow_neg hδ.le, Real.rpow_add hδ, Real.rpow_two]
  have hhalf : (δ / 2) ^ (-α) = 2 ^ α * (δ ^ α)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.div_rpow hδ.le (by norm_num), inv_div,
      div_eq_mul_inv]
  rw [hkδ, hkδ1, hδinv, hδneg, hhalf]
  -- With `Y = Mu / (κ² δ² δ^α)`, both sides are linear in `Y` and in `κ^α H`.
  set Y := Mu / (κ ^ 2 * δ ^ 2 * δ ^ α)
  have hY : 0 ≤ Y := by positivity
  have e1 : C₁ * (δ ^ 2 * (K * δ ^ α) + (Mu + δ * (5 * Mu / (κ * δ) +
        11 * H * (κ * δ * (κ ^ α * δ ^ α))) +
        δ ^ 2 * (2 * Mu / (κ * δ) ^ 2 + 5 * H * (κ ^ α * δ ^ α)))) * δ⁻¹ ^ 2 * (δ ^ α)⁻¹ +
      2 * (2 * Mu / (κ * δ) ^ 2 + 5 * H * (κ ^ α * δ ^ α)) * (2 ^ α * (δ ^ α)⁻¹) =
      C₁ * K + C₁ * κ ^ 2 * Y + 5 * C₁ * κ * Y + 2 * C₁ * Y + 4 * 2 ^ α * Y +
        11 * C₁ * κ * (κ ^ α * H) + 5 * C₁ * (κ ^ α * H) + 10 * 2 ^ α * (κ ^ α * H) := by
    simp only [Y]
    field_simp
    ring
  have e2 : C₁ * K + (8 * C₁ + 8) * κ⁻¹ ^ 2 * (δ ^ 2 * δ ^ α)⁻¹ * Mu +
      (16 * C₁ + 20) * κ ^ α * H = C₁ * K + (8 * C₁ + 8) * Y + (16 * C₁ + 20) * (κ ^ α * H) := by
    simp only [Y]
    field_simp
  rw [e1, e2]
  have hkH : 0 ≤ κ ^ α * H := mul_nonneg hk0 hH
  have hκ2 : κ ^ 2 ≤ 1 := pow_le_one₀ hκ.le hκ1
  nlinarith [mul_nonneg (mul_nonneg hC₁ hY) (sub_nonneg.2 hκ2),
    mul_nonneg (mul_nonneg hC₁ hY) (sub_nonneg.2 hκ1), mul_nonneg hY (sub_nonneg.2 h2α),
    mul_nonneg (mul_nonneg hC₁ hkH) (sub_nonneg.2 hκ1), mul_nonneg hkH (sub_nonneg.2 h2α)]

/-- **One covering step.** There are a threshold `c₁ > 0` and a constant `C₁`, depending only on
`n`, `α`, `λ`, `Λ` and `M`, with the following property. Let `0 < κ ≤ 1 / 4` with
`(16 C₁ + 20) κ^α ≤ 1 / 2`. Let `S_R = B(x₀, R) ∩ closure H` and `S_R⁰ = B(x₀, R) ∩ H`, let `a` be
uniformly elliptic and bounded on `S_R` with entrywise Hölder constant `[a]_α`, let `b` and `c`
be bounded and `α`-Hölder on `S_R⁰`, and let `u` be `C²` near `S_R`, vanishing on
`B(x₀, R) ∩ ∂H`, with `|u| ≤ M_u` on `S_R` and `[L u]_α ≤ K` on `S_R⁰`, where
`L u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + b · ∇u + c u`. Let `s < t < R` and `δ = (t - s) / 2`, with
`[a]_α δ^α ≤ c₁` and with `δ ‖b‖`, `δ^{1+α} [b]_α`, `δ² ‖c‖` and `δ^{2+α} [c]_α` at most `M`. If
`D²u` is `α`-Hölder on `closedBall x₀ t ∩ closure H` with constant `H`, then the Hölder constant
of `D²u` on `closedBall x₀ s ∩ closure H` is at most
`H / 2 + (8 C₁ + 8) κ⁻² 2^{2+α} M_u (t - s)^{-2-α} + C₁ K`. -/
private theorem exists_nnHolderNorm_closedBall_inter_le_of_lt
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) (M : ℝ≥0) :
    ∃ c₁ : ℝ≥0, 0 < c₁ ∧ ∃ C₁ : ℝ≥0, ∀ {κ : ℝ}, 0 < κ → 4 * κ ≤ 1 →
      (16 * C₁ + 20) * κ ^ (α : ℝ) ≤ 1 / 2 →
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : E → E} {c : E → ℝ} {x₀ ν : E}
        {c₀ R s t : ℝ} {Ka Kb Mb Kc Mc Mu K H : ℝ≥0} {U : Set E} {u : E → ℝ}, ν ≠ 0 →
      UniformlyEllipticOn (ball x₀ R ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) a lam Lam →
      (∀ i j, HolderOnWith Ka α (fun x => a x i j) (ball x₀ R ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ})) →
      HolderOnWith Kb α b (ball x₀ R ∩ {x | c₀ < ⟪x, ν⟫_ℝ}) →
      (∀ x ∈ ball x₀ R ∩ {x | c₀ < ⟪x, ν⟫_ℝ}, ‖b x‖ ≤ Mb) →
      HolderOnWith Kc α c (ball x₀ R ∩ {x | c₀ < ⟪x, ν⟫_ℝ}) →
      (∀ x ∈ ball x₀ R ∩ {x | c₀ < ⟪x, ν⟫_ℝ}, |c x| ≤ Mc) →
      IsOpen U → ball x₀ R ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ} ⊆ U → ContDiffOn ℝ 2 u U →
      (∀ x ∈ ball x₀ R, ⟪x, ν⟫_ℝ = c₀ → u x = 0) →
      (∀ x ∈ ball x₀ R ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}, |u x| ≤ Mu) →
      HolderOnWith K α (fun x => ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u x (b x) +
          c x * u x) (ball x₀ R ∩ {x | c₀ < ⟪x, ν⟫_ℝ}) →
      s < t → t < R → Ka * ((t - s) / 2) ^ (α : ℝ) ≤ c₁ → Mb * ((t - s) / 2) ≤ M →
      Kb * ((t - s) / 2) ^ (1 + (α : ℝ)) ≤ M → Mc * ((t - s) / 2) ^ 2 ≤ M →
      Kc * ((t - s) / 2) ^ (2 + (α : ℝ)) ≤ M →
      HolderOnWith H α (iteratedFDeriv ℝ 2 u) (closedBall x₀ t ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) →
      (nnHolderNorm α ((closedBall x₀ s ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}).domRestrict
          (iteratedFDeriv ℝ 2 u)) : ℝ) ≤
        1 / 2 * H + (8 * C₁ + 8) * κ⁻¹ ^ 2 * 2 ^ (2 + (α : ℝ)) * Mu *
          (t - s) ^ (-(2 + (α : ℝ))) + C₁ * K := by
  obtain ⟨c₁, hc₁, C₁, hC₁⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_half_inter_of_mul_rpow_le hα hα1 hlam Lam M
      (n := n)
  refine ⟨c₁, hc₁, C₁, ?_⟩
  intro κ hκ hκ4 hκα a b c x₀ ν c₀ R s t Ka Kb Mb Kc Mc Mu K H U u hν hA hKa hKb hMb hKc hMc hU
    hBU hu hu0 hMu hK hst ht hscale hMbs hKbs hMcs hKcs hH
  set δ : ℝ≥0 := ⟨(t - s) / 2, by linarith⟩
  have hδ : (δ : ℝ) = (t - s) / 2 := NNReal.coe_mk _ _
  have hδ0 : 0 < δ := by rw [← NNReal.coe_pos, hδ]; linarith
  have hδ0' : (0 : ℝ) < δ := hδ0
  set ε : ℝ := κ * δ
  have hε : 0 < ε := by positivity
  set T : Set E := closedBall x₀ t ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}
  have hTR : T ⊆ ball x₀ R ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ} :=
    inter_subset_inter_left _ (closedBall_subset_ball ht)
  -- At every point of `closure H` within `s + δ` of `x₀`, the closed `4 ε`-ball meets
  -- `closure H` inside `T`, where the interpolation inequalities bound `‖Du‖` and `‖D²u‖`.
  have hint : ∀ z, c₀ ≤ ⟪z, ν⟫_ℝ → dist z x₀ ≤ s + δ →
      ‖fderiv ℝ u z‖ ≤ 5 * Mu / ε + 11 * H * ε ^ (1 + (α : ℝ)) ∧
        ‖iteratedFDeriv ℝ 2 u z‖ ≤ 2 * Mu / ε ^ 2 + 5 * H * ε ^ (α : ℝ) := fun z hzν hz =>
    norm_fderiv_le_and_norm_iteratedFDeriv_two_le_of_halfSpace hU hu (hTR.trans hBU) hα1.le hH
      (fun y hy => hMu y (hTR hy)) hν hzν hε (inter_subset_inter_left _ fun w hw => by
        rw [mem_closedBall] at hw ⊢
        have : 4 * ε ≤ δ := by simp only [ε]; nlinarith
        linarith [dist_triangle w z x₀])
  set N₁ : ℝ≥0 := (5 * Mu / ε + 11 * H * ε ^ (1 + (α : ℝ))).toNNReal
  set N₂ : ℝ≥0 := (2 * Mu / ε ^ 2 + 5 * H * ε ^ (α : ℝ)).toNNReal
  have hN₁ : (N₁ : ℝ) = 5 * Mu / ε + 11 * H * ε ^ (1 + (α : ℝ)) :=
    Real.coe_toNNReal _ (by positivity)
  have hN₂ : (N₂ : ℝ) = 2 * Mu / ε ^ 2 + 5 * H * ε ^ (α : ℝ) :=
    Real.coe_toNNReal _ (by positivity)
  have hscale' : Ka * δ ^ (α : ℝ) ≤ c₁ := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rwa [hδ]
  have hMbs' : Mb * δ ≤ M := by rw [← NNReal.coe_le_coe]; push_cast; rwa [hδ]
  have hKbs' : Kb * δ ^ (1 + (α : ℝ)) ≤ M := by rw [← NNReal.coe_le_coe]; push_cast; rwa [hδ]
  have hMcs' : Mc * δ ^ 2 ≤ M := by rw [← NNReal.coe_le_coe]; push_cast; rwa [hδ]
  have hKcs' : Kc * δ ^ (2 + (α : ℝ)) ≤ M := by rw [← NNReal.coe_le_coe]; push_cast; rwa [hδ]
  -- The estimate on the half-ball about each `y ∈ closedBall x₀ s ∩ closure H`.
  have hloc : ∀ y ∈ closedBall x₀ s ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ},
      HolderOnWith (C₁ * (δ ^ 2 * (K * δ ^ (α : ℝ)) + (Mu + δ * N₁ + δ ^ 2 * N₂)) *
        δ⁻¹ ^ 2 * δ⁻¹ ^ (α : ℝ)) α (iteratedFDeriv ℝ 2 u)
        (closedBall y (δ / 2) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) := fun y hy => by
    have hy' : dist y x₀ ≤ s := mem_closedBall.1 hy.1
    have hyν : c₀ ≤ ⟪y, ν⟫_ℝ := mem_ofPred.1 hy.2
    have hCB : closedBall y δ ⊆ ball x₀ R := fun w hw => by
      rw [mem_ball]
      rw [mem_closedBall] at hw
      linarith [dist_triangle w y x₀]
    have hBR : ball y δ ⊆ ball x₀ R := ball_subset_closedBall.trans hCB
    have hB : ball y δ ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ} ⊆ T := fun w hw => by
      refine ⟨?_, hw.2⟩
      rw [mem_closedBall]
      have := mem_ball.1 hw.1
      linarith [dist_triangle w y x₀]
    have hBs : ∀ w ∈ ball y δ, dist w x₀ ≤ s + δ := fun w hw => by
      rw [mem_ball] at hw
      linarith [dist_triangle w y x₀]
    have hyS : y ∈ ball x₀ R ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ} :=
      ⟨hCB (mem_closedBall_self δ.coe_nonneg), hyν⟩
    have hlt : ∀ w ∈ ball y δ ∩ {x | c₀ < ⟪x, ν⟫_ℝ}, w ∈ ball x₀ R ∩ {x | c₀ < ⟪x, ν⟫_ℝ} :=
      fun w hw => ⟨hBR hw.1, hw.2⟩
    exact hC₁ hν hyν hδ0 hscale' hMbs' hKbs' hMcs' hKcs' (hA.lower_bound hyS)
      (hA.toQuadraticForm'_le hyS) (fun i j => (hKa i j).mono (inter_subset_inter_left _ hCB))
      (fun w hw i j => hA.abs_apply_le ⟨hBR hw.1, mem_ofPred.2 (mem_ofPred.1 hw.2).le⟩ i j)
      (hKb.mono hlt) (fun w hw => hMb w (hlt w hw)) (hKc.mono hlt) (fun w hw => hMc w (hlt w hw))
      hU ((inter_subset_inter_left _ hBR).trans hBU) hu (fun w hw hwν => hu0 w (hBR hw) hwν)
      (fun w hw => hMu w ⟨hBR hw.1, hw.2⟩)
      (fun w hw => hN₁ ▸ (hint w hw.2 (hBs w hw.1)).1)
      (fun w hw => hN₂ ▸ (hint w hw.2 (hBs w hw.1)).2) (hH.mono hB) (hK.mono hlt)
  -- Distant points are compared through the bound on `‖D²u‖`.
  have hfar : ∀ x ∈ closedBall x₀ s ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ},
      ∀ y ∈ closedBall x₀ s ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ},
      dist (iteratedFDeriv ℝ 2 u x) (iteratedFDeriv ℝ 2 u y) ≤ ((2 * N₂ : ℝ≥0) : ℝ) :=
    fun x hx y hy => by
      refine (dist_le_norm_add_norm _ _).trans ?_
      have h1 := (hint x hx.2 (by linarith [mem_closedBall.1 hx.1])).2
      have h2 := (hint y hy.2 (by linarith [mem_closedBall.1 hy.1])).2
      push_cast
      rw [hN₂]
      linarith
  have hcov := HolderOnWith.of_dist_lt_of_dist_le (half_pos hδ0)
    (fun x hx y hy hxy => (hloc x hx).dist_le ⟨mem_closedBall_self (by positivity), hx.2⟩
      ⟨by rw [mem_closedBall, dist_comm]; exact_mod_cast hxy.le, hy.2⟩) hfar
  have hΦs := NNReal.coe_le_coe.2 hcov.holderWith.nnholderNorm_le
  push_cast at hΦs
  rw [hN₁, hN₂] at hΦs
  have harith := covering_step_le (K := K) (H := H) C₁.coe_nonneg Mu.coe_nonneg H.coe_nonneg
    hδ0' hκ (by linarith) α.coe_nonneg hα1.le
  -- `(16 C₁ + 20) κ^α ≤ 1 / 2` and `δ^{-2-α} = 2^{2+α} (t - s)^{-2-α}`.
  have hδp : (δ : ℝ) ^ (-(2 + (α : ℝ))) = 2 ^ (2 + (α : ℝ)) * (t - s) ^ (-(2 + (α : ℝ))) := by
    rw [hδ, Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, mul_comm]
  calc _ ≤ C₁ * K + (8 * C₁ + 8) * κ⁻¹ ^ 2 * δ ^ (-(2 + (α : ℝ))) * Mu +
        (16 * C₁ + 20) * κ ^ (α : ℝ) * H := hΦs.trans harith
    _ ≤ C₁ * K + (8 * C₁ + 8) * κ⁻¹ ^ 2 * δ ^ (-(2 + (α : ℝ))) * Mu + 1 / 2 * H := by
        gcongr
    _ = _ := by
        rw [hδp]
        ring

/-- **The Schauder estimate at a flat boundary in scaled form, with lower-order terms.** Let
`0 < α < 1`, and let `λ`, `Λ` and `M` be given. Then there is a constant `C ≥ 0`, depending only on
`n`, `α`, `λ`, `Λ` and `M`, with the following property. Let `H = {x | c₀ < ⟪x, ν⟫}`, `ν ≠ 0`, let
`x₀` be a point and `r` a radius, and put `S_{2r} = B(x₀, 2r) ∩ closure H` and
`S_{2r}⁰ = B(x₀, 2r) ∩ H`. Let `a` be a matrix-valued coefficient which is uniformly elliptic and
bounded with constants `0 < λ ≤ Λ` on `S_{2r}` and `α`-Hölder there entrywise with constant
`[a]_α`, let `b` be a vector field and `c` a function, `α`-Hölder on `S_{2r}⁰` with constants
`[b]_α`, `[c]_α` and bounded there by `‖b‖`, `‖c‖`, and suppose that the dimensionless quantities

`r^α [a]_α`, `r ‖b‖`, `r^{1+α} [b]_α`, `r² ‖c‖`, `r^{2+α} [c]_α`

are at most `M`. Put `L u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + b · ∇u + c u`. Let `u` be `C²` on an open set
containing `S_{2r}`, vanishing on `B(x₀, 2r) ∩ ∂H`, with `|u| ≤ M_u` on `S_{2r}` and with `D²u`
`α`-Hölder on `S_{2r}` (with any constant). If `L u` is `α`-Hölder on `S_{2r}⁰` with constant
`K`, then `D²u` is `α`-Hölder on `closedBall x₀ r ∩ closure H` with constant
`C (r^{-2-α} M_u + K)`.

The constant is independent of `r`, `x₀`, the half-space and `u`. The centre need not lie in
`closure H`, for `r ≤ 0` the statement concerns at most one point, and no sign condition on `c`
is needed (Gilbarg–Trudinger, Lemma 6.5, in scaled form). -/
theorem exists_holderOnWith_iteratedFDeriv_two_closedBall_of_add_fderiv_add_mul_of_halfSpace
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (lam Lam : ℝ) (M : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : E → E} {c : E → ℝ}
      {x₀ ν : E} {c₀ r : ℝ} {Ka Kb Mb Kc Mc Mu K V : ℝ≥0} {U : Set E} {u : E → ℝ}, ν ≠ 0 →
      UniformlyEllipticOn (ball x₀ (2 * r) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) a lam Lam →
      (∀ i j, HolderOnWith Ka α (fun x => a x i j) (ball x₀ (2 * r) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ})) →
      Ka * r ^ (α : ℝ) ≤ M →
      HolderOnWith Kb α b (ball x₀ (2 * r) ∩ {x | c₀ < ⟪x, ν⟫_ℝ}) →
      (∀ x ∈ ball x₀ (2 * r) ∩ {x | c₀ < ⟪x, ν⟫_ℝ}, ‖b x‖ ≤ Mb) →
      Mb * r ≤ M → Kb * r ^ (1 + (α : ℝ)) ≤ M →
      HolderOnWith Kc α c (ball x₀ (2 * r) ∩ {x | c₀ < ⟪x, ν⟫_ℝ}) →
      (∀ x ∈ ball x₀ (2 * r) ∩ {x | c₀ < ⟪x, ν⟫_ℝ}, |c x| ≤ Mc) →
      Mc * r ^ 2 ≤ M → Kc * r ^ (2 + (α : ℝ)) ≤ M →
      IsOpen U → ball x₀ (2 * r) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ} ⊆ U → ContDiffOn ℝ 2 u U →
      (∀ x ∈ ball x₀ (2 * r), ⟪x, ν⟫_ℝ = c₀ → u x = 0) →
      (∀ x ∈ ball x₀ (2 * r) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}, |u x| ≤ Mu) →
      HolderOnWith V α (iteratedFDeriv ℝ 2 u) (ball x₀ (2 * r) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) →
      HolderOnWith K α (fun x => ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u x (b x) +
          c x * u x) (ball x₀ (2 * r) ∩ {x | c₀ < ⟪x, ν⟫_ℝ}) →
      HolderOnWith (C * (r ^ (-(2 + (α : ℝ))) * Mu + K)).toNNReal α
        (iteratedFDeriv ℝ 2 u) (closedBall x₀ r ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) := by
  -- Without `0 < λ` no coefficient field is uniformly elliptic.
  rcases le_or_gt lam 0 with hlam | hlam
  · exact ⟨0, le_rfl, fun _ hA => absurd hA.pos (not_lt.2 hlam)⟩
  obtain ⟨c₁, hc₁, C₁, hstep₀⟩ :=
    exists_nnHolderNorm_closedBall_inter_le_of_lt hα hα1 hlam Lam M (n := n)
  have hα' : (0 : ℝ) < α := hα
  -- The relative radius `θ` below which the estimate on small half-balls applies, and the ratio
  -- `κ` of the interpolation scale to the radius, small enough to absorb the Hölder constant.
  obtain ⟨θ₀, hθ₀, hθ₀1, hθ₀M⟩ :=
    Real.exists_pos_le_one_mul_rpow_le (M : ℝ) hα' (NNReal.coe_pos.2 hc₁)
  obtain ⟨κ₀, hκ₀, hκ₀1, hκ₀C⟩ :=
    Real.exists_pos_le_one_mul_rpow_le (16 * C₁ + 20) hα' (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨C₃, hC₃, habs⟩ := exists_le_mul_mul_rpow_add_of_le_mul_add (θ := 1 / 2)
    (by norm_num) (by norm_num) (2 + (α : ℝ))
  set θ := θ₀ / 4
  set κ := κ₀ / 4
  set A₀ : ℝ := (8 * C₁ + 8) * κ⁻¹ ^ 2 * 2 ^ (2 + (α : ℝ))
  have hθ : 0 < θ := by positivity
  have hκ : 0 < κ := by positivity
  refine ⟨C₃ * (A₀ * (2 * θ) ^ (-(2 + (α : ℝ))) + C₁), by positivity, ?_⟩
  intro a b c x₀ ν c₀ r Ka Kb Mb Kc Mc Mu K V U u hν hA hKa hKaM hKb hMb hMbr hKbr hKc hMc hMcr
    hKcr hU hBU hu hu0 hMu hV hK
  -- For `r ≤ 0` the set `closedBall x₀ r ∩ closure H` has at most one point.
  rcases le_or_gt r 0 with hr | hr
  · exact ((subsingleton_closedBall x₀ hr).anti inter_subset_left).holderOnWith _ _ _
  set r₁ := r + 2 * θ * r
  have hr₁ : r₁ < 2 * r := by simp only [r₁, θ]; nlinarith
  have hrr₁ : r < r₁ := by simp only [r₁]; nlinarith
  -- `ΦN s` is the Hölder constant of `D²u` on `closedBall x₀ s ∩ closure H`.
  set ΦN : ℝ → ℝ≥0 := fun s => nnHolderNorm α
    ((closedBall x₀ s ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}).domRestrict (iteratedFDeriv ℝ 2 u))
  have hsub : ∀ s < 2 * r, closedBall x₀ s ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ} ⊆
      ball x₀ (2 * r) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ} := fun s hs =>
    inter_subset_inter_left _ (closedBall_subset_ball hs)
  have hΦhol : ∀ s < 2 * r, HolderOnWith (ΦN s) α (iteratedFDeriv ℝ 2 u)
      (closedBall x₀ s ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) := fun s hs =>
    HolderWith.restrict_iff.1 (hV.mono (hsub s hs)).holderWith.memHolder.holderWith
  have hΦle : ∀ s (W : ℝ≥0), HolderOnWith W α (iteratedFDeriv ℝ 2 u)
      (closedBall x₀ s ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) → (ΦN s : ℝ) ≤ W := fun s W h =>
    NNReal.coe_le_coe.2 h.holderWith.nnholderNorm_le
  set A : ℝ := A₀ * Mu
  -- The covering step: `Φ(s) ≤ Φ(t) / 2 + A (t - s)^{-2-α} + C₁ K` for `r ≤ s < t ≤ r₁`.
  have hstep : ∀ s t, r ≤ s → s < t → t ≤ r₁ →
      (ΦN s : ℝ) ≤ 1 / 2 * ΦN t + A * (t - s) ^ (-(2 + (α : ℝ))) + C₁ * K := by
    intro s t hrs hst ht
    have ht2 : t < 2 * r := ht.trans_lt hr₁
    -- The scale conditions hold at radius `(t - s) / 2 ≤ θ₀ r ≤ r`.
    have hδθ : (t - s) / 2 ≤ θ₀ * r := by simp only [r₁, θ] at ht; nlinarith
    have hδ0 : 0 ≤ (t - s) / 2 := by linarith
    have hδr : (t - s) / 2 ≤ r := hδθ.trans (mul_le_of_le_one_left hr.le hθ₀1)
    have hscale : (Ka : ℝ) * ((t - s) / 2) ^ (α : ℝ) ≤ c₁ := by
      calc (Ka : ℝ) * ((t - s) / 2) ^ (α : ℝ) ≤ Ka * (θ₀ * r) ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hδθ α.coe_nonneg)
              Ka.coe_nonneg
        _ = θ₀ ^ (α : ℝ) * (Ka * r ^ (α : ℝ)) := by rw [Real.mul_rpow hθ₀.le hr.le]; ring
        _ ≤ θ₀ ^ (α : ℝ) * M := by gcongr
        _ ≤ c₁ := by linarith
    have hκα : (16 * C₁ + 20) * κ ^ (α : ℝ) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hκ.le (by simp only [κ]; linarith)
        α.coe_nonneg) (by positivity)).trans hκ₀C
    exact hstep₀ hκ (by simp only [κ]; linarith) hκα hν hA hKa hKb hMb hKc hMc hU hBU hu hu0 hMu
      hK hst ht2 hscale ((mul_le_mul_of_nonneg_left hδr Mb.coe_nonneg).trans hMbr)
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ0 hδr (by positivity))
        Kb.coe_nonneg).trans hKbr)
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0 hδr 2) Mc.coe_nonneg).trans hMcr)
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ0 hδr (by positivity))
        Kc.coe_nonneg).trans hKcr) (hΦhol t ht2)
  -- The absorption lemma on `[r, r₁]`, where `r₁ - r = 2 θ r`.
  have hbdd : BddAbove ((fun s => (ΦN s : ℝ)) '' Icc r r₁) := by
    refine ⟨ΦN r₁, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hΦle s _ ((hΦhol r₁ hr₁).mono
      (inter_subset_inter_left _ (closedBall_subset_closedBall hs.2)))
  have hΦr := habs (f := fun s => (ΦN s : ℝ)) hrr₁ (by positivity) (by positivity) hbdd hstep
  have hr₁r : r₁ - r = 2 * θ * r := by simp only [r₁]; ring
  rw [hr₁r, Real.mul_rpow (by positivity) hr.le] at hΦr
  refine (hΦhol r (by linarith)).mono_const ?_
  rw [Real.le_toNNReal_iff_coe_le (by positivity)]
  refine hΦr.trans ?_
  simp only [A]
  have h1 : 0 ≤ (C₃ : ℝ) * (A₀ * (2 * θ) ^ (-(2 + (α : ℝ))) * K) := by positivity
  have h2 : 0 ≤ (C₃ : ℝ) * (C₁ * (r ^ (-(2 + (α : ℝ))) * Mu)) := by positivity
  nlinarith

/-! ### Normalizing the ellipticity constant

Dividing the coefficients `a`, `b`, `c` of `L` by `λ > 0` divides `L u` by `λ` and turns the
ellipticity constants `λ`, `Λ` into `1`, `Λ / λ`, without changing `u` or the boundary condition.
The scaled boundary estimate therefore holds with a constant depending on `λ` and `Λ` only through
the ratio `Λ / λ`, once the Hölder constant of `L u` and the dimensionless coefficient quantities
are measured relative to `λ`. -/

/-- **The Schauder estimate at a flat boundary in scaled form, normalized by the ellipticity
constant.** Let `0 < α < 1`. For every bound `ratio` of the ellipticity ratio `Λ / λ` and every
bound `M` there is a constant `C`, depending only on `n`, `α`, `ratio` and `M`, with the following
property. Let `H = {x | c₀ < ⟪x, ν⟫}`, `ν ≠ 0`, let `x₀` be a point and `r` a radius, and put
`S_{2r} = B(x₀, 2r) ∩ closure H` and `S_{2r}⁰ = B(x₀, 2r) ∩ H`. Let `a` be uniformly elliptic and
bounded with constants `λ ≤ Λ ≤ ratio · λ` on `S_{2r}` and `α`-Hölder there entrywise with
constant `[a]_α`; let `b` be a vector field and `c` a function, `α`-Hölder on `S_{2r}⁰` with
constants `[b]_α`, `[c]_α` and bounded there by `‖b‖`, `‖c‖`, and suppose that the dimensionless
quantities

`r^α [a]_α`, `r ‖b‖`, `r^{1+α} [b]_α`, `r² ‖c‖`, `r^{2+α} [c]_α`

are at most `M λ`. Put `L u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + b · ∇u + c u`. Let `u` be `C²` on an open set
containing `S_{2r}`, vanishing on `B(x₀, 2r) ∩ ∂H`, with `|u| ≤ M_u` on `S_{2r}` and with `D²u`
`α`-Hölder on `S_{2r}` (with any constant). If `L u` is `α`-Hölder on `S_{2r}⁰` with constant
`K`, then `D²u` is `α`-Hölder on `closedBall x₀ r ∩ closure H` with constant
`C (r^{-2-α} M_u + K / λ)`.

Compare
`exists_holderOnWith_iteratedFDeriv_two_closedBall_of_add_fderiv_add_mul_of_halfSpace`,
whose constant depends on `λ`, `Λ` and `M` separately. -/
theorem
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_add_fderiv_add_mul_of_halfSpace_of_le_mul
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (ratio : ℝ) (M : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : E → E} {c : E → ℝ}
      {x₀ ν : E} {c₀ r lam Lam : ℝ} {Ka Kb Mb Kc Mc Mu K V : ℝ≥0} {U : Set E} {u : E → ℝ},
      ν ≠ 0 →
      UniformlyEllipticOn (ball x₀ (2 * r) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) a lam Lam →
      Lam ≤ ratio * lam →
      (∀ i j, HolderOnWith Ka α (fun x => a x i j) (ball x₀ (2 * r) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ})) →
      Ka * r ^ (α : ℝ) ≤ M * lam →
      HolderOnWith Kb α b (ball x₀ (2 * r) ∩ {x | c₀ < ⟪x, ν⟫_ℝ}) →
      (∀ x ∈ ball x₀ (2 * r) ∩ {x | c₀ < ⟪x, ν⟫_ℝ}, ‖b x‖ ≤ Mb) →
      Mb * r ≤ M * lam → Kb * r ^ (1 + (α : ℝ)) ≤ M * lam →
      HolderOnWith Kc α c (ball x₀ (2 * r) ∩ {x | c₀ < ⟪x, ν⟫_ℝ}) →
      (∀ x ∈ ball x₀ (2 * r) ∩ {x | c₀ < ⟪x, ν⟫_ℝ}, |c x| ≤ Mc) →
      Mc * r ^ 2 ≤ M * lam → Kc * r ^ (2 + (α : ℝ)) ≤ M * lam →
      IsOpen U → ball x₀ (2 * r) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ} ⊆ U → ContDiffOn ℝ 2 u U →
      (∀ x ∈ ball x₀ (2 * r), ⟪x, ν⟫_ℝ = c₀ → u x = 0) →
      (∀ x ∈ ball x₀ (2 * r) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}, |u x| ≤ Mu) →
      HolderOnWith V α (iteratedFDeriv ℝ 2 u) (ball x₀ (2 * r) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) →
      HolderOnWith K α (fun x => ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u x (b x) +
          c x * u x) (ball x₀ (2 * r) ∩ {x | c₀ < ⟪x, ν⟫_ℝ}) →
      HolderOnWith (C * (r ^ (-(2 + (α : ℝ))) * Mu + K / lam)).toNNReal α
        (iteratedFDeriv ℝ 2 u) (closedBall x₀ r ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) := by
  obtain ⟨C, hC, hmain⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_add_fderiv_add_mul_of_halfSpace
      (n := n) hα hα1 1 ratio M
  refine ⟨C, hC, ?_⟩
  intro a b c x₀ ν c₀ r lam Lam Ka Kb Mb Kc Mc Mu K V U u hν hA hratio hKa hKaM hKb hMb
    hMbr hKbr hKc hMc hMcr hKcr hU hBU hu hu0 hMu hV hK
  have hlam := hA.pos
  have hnorm : ‖lam⁻¹‖ = lam⁻¹ := Real.norm_of_nonneg (inv_nonneg.2 hlam.le)
  have hK' := hK.smul lam⁻¹
  rw [← sum_smul_fderiv_fderiv_add_fderiv_add_mul_smul_coefficients] at hK'
  have h := hmain hν (hA.inv_smul_of_le_mul hratio) (fun i j => (hKa i j).smul lam⁻¹)
    (coe_mul_nnnorm_inv_mul_le_of_le_mul hlam hKaM) (hKb.smul lam⁻¹)
    (fun x hx => by
      simp only [Pi.smul_apply, norm_smul, NNReal.coe_mul, coe_nnNorm, mul_comm ‖lam⁻¹‖]
      gcongr
      exact hMb x hx)
    (coe_mul_nnnorm_inv_mul_le_of_le_mul hlam hMbr) (coe_mul_nnnorm_inv_mul_le_of_le_mul hlam hKbr)
    (hKc.smul lam⁻¹)
    (fun x hx => by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs,
        mul_comm |lam⁻¹|]
      gcongr
      exact hMc x hx)
    (coe_mul_nnnorm_inv_mul_le_of_le_mul hlam hMcr) (coe_mul_nnnorm_inv_mul_le_of_le_mul hlam hKcr)
    hU hBU hu hu0 hMu hV hK'
  simpa only [NNReal.coe_mul, coe_nnNorm, hnorm, div_eq_mul_inv] using h

end TauCeti.PDE
