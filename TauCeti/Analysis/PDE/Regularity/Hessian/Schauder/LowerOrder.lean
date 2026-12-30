/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.HolderCoefficient
public import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.WholeSpace
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Holder.Coefficient
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.Holder.MeanValue
import TauCeti.Analysis.Matrix.Contraction
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.Analysis.Normed.Module.Ball.Rescale.Basic
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Topology.MetricSpace.Holder

/-!
# Schauder estimates with lower-order terms

Let `0 < α < 1`. This file extends the interior and the whole-space Schauder estimates for
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu` to the general second-order operator in non-divergence form

`L u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + b · ∇u + c u`,

with a drift `b : ℝ^{n+1} → ℝ^{n+1}` and a potential `c`, both `α`-Hölder. The drift term is
written `fderiv ℝ u x (b x)`, as in the maximum principles for operators with lower-order terms.
No sign condition on `c` is needed for the estimates.

* The interior estimate,
  `exists_holderOnWith_iteratedFDeriv_two_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul`,
  on a compact set `K` inside an open set `Ω`. If `a`, `b` and `c` are `α`-Hölder on a ball
  around each point of `K` and `a` is elliptic at each point of `K`, there is a constant `C` such
  that every `u` that is `C²` on `Ω` satisfies `[D²u]_{α; K} ≤ C ([L u]_{α; Ω} + N)`, where `N`
  bounds `|u|`, `‖Du‖` and `‖D²u‖` on `Ω`.
* The global estimate,
  `exists_holderWith_iteratedFDeriv_two_and_norm_le_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul`,
  on the whole space. For uniformly elliptic `a` and globally Hölder and bounded `a`, `b` and `c`,
  the Hölder constant of `D²u` and the bounds of `Du` and `D²u` are at most
  `C ([L u]_α + ‖u‖_∞)`, with `C` depending only on `n`, `α`, the ellipticity constants and the
  bounds on the coefficients.
* The same global estimate normalized by the ellipticity constant,
  `exists_holderWith_iteratedFDeriv_two_and_norm_le_of_add_fderiv_add_mul_of_le_mul`: with the
  Hölder constants and bounds of the coefficients at most `M λ`, the right side is
  `C ([L u]_α / λ + ‖u‖_∞)` with `C` depending only on `n`, `α`, `M` and a bound for `Λ / λ`.

The file also records bounds for the operator itself on a set: the pointwise bound
(`TauCeti.PDE.abs_sum_smul_fderiv_fderiv_add_fderiv_add_mul_le`) and the Hölder constant
(`TauCeti.PDE.holderOnWith_sum_smul_fderiv_fderiv_add_fderiv_add_mul`) of `L φ`, in terms of those
of the coefficients and of `φ`, `Dφ` and `D²φ`, the subtraction rule `L (u - φ) = L u - L φ`
(`TauCeti.PDE.sum_smul_fderiv_fderiv_add_fderiv_add_mul_sub`), and the homogeneity of `L` in its
coefficients (`TauCeti.PDE.sum_smul_fderiv_fderiv_add_fderiv_add_mul_smul_coefficients`), which
lets the estimates be normalized by the ellipticity constant, and its behaviour under a dilation
`y ↦ δ y`, which turns `a`, `b`, `c` into `a`, `δ b`, `δ² c` and multiplies `L u` by `δ²`
(`TauCeti.PDE.sum_smul_fderiv_fderiv_add_fderiv_add_mul_comp_dilation`,
`TauCeti.PDE.holderOnWith_sum_smul_fderiv_fderiv_add_fderiv_add_mul_comp_dilation`); the latter
reduces scaled estimates to estimates at a fixed radius. The docstrings of these lemmas
write the operator as `𝓛`, since `L` there names the Hölder constant of `a`.

## The argument

The lower-order part `b · ∇u + c u` is moved to the right side: `u` solves
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = L u - b · ∇u - c u`, and the Hölder constant of `b · ∇u + c u` is bounded by
products of the sup norms and the Hölder constants of the factors
(`ContinuousLinearMap.holderOnWith_comp₂`). The functions `u` and `Du` are bounded, with
derivatives bounded by the bounds on `Du` and `D²u`, so they are `α`-Hölder
(`TauCeti.holderOnWith_thickening_of_norm_fderiv_le`,
`TauCeti.holderWith_of_norm_le_of_norm_fderiv_le`).

In the interior estimate the principal-part estimate
(`TauCeti.PDE.exists_holderOnWith_iteratedFDeriv_two_of_sum_smul_fderiv_fderiv_of_holderOnWith`)
is applied on a thickening `U` of `K`. It is chosen so thin that the ball of the same radius about
each point of `U` stays in `Ω`, which makes `u` and `Du` Lipschitz between nearby points of `U`,
and so that the local Hölder bounds on `b` and `c` become uniform on `U`
(`IsCompact.exists_holderOnWith_thickening_and_norm_le`). All lower-order quantities are then
bounded by multiples of `N`.

On the whole space only `‖u‖_∞` is allowed on the right, so the bounds of `Du` and `D²u` entering
through the lower-order terms are removed by the interpolation inequalities
`‖Du‖_∞, ‖D²u‖_∞ ≤ C_ε ‖u‖_∞ + 2 ε^α [D²u]_α`
(`HolderWith.norm_fderiv_le_and_norm_iteratedFDeriv_two_le`), and the resulting
multiple of
`[D²u]_α` is absorbed into the global principal-part estimate
(`TauCeti.PDE.exists_holderWith_iteratedFDeriv_two_and_norm_le_of_sum_smul_fderiv_fderiv`) for
small `ε`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Chapter 6, Theorem 6.2 and the proof of Theorem 6.6 (lower-order terms by interpolation).
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, Graduate Studies
  in Mathematics 12, AMS, 1996, Chapter 4 (a priori estimates in the whole space).
-/

public section

noncomputable section

open Metric Set Filter Topology
open scoped NNReal

namespace TauCeti.PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- The Hölder constant of the lower-order part `b · ∇u + c u` on a set `s`, in terms of the
Hölder constants and bounds of `u`, `Du`, `b` and `c` on `s`. -/
theorem holderOnWith_fderiv_apply_add_mul {s : Set E} {u : E → ℝ} {b : E → E}
    {c : E → ℝ} {α H₀ H₁ N₀ N₁ Lb Mb Lc Mc : ℝ≥0} (hu : HolderOnWith H₀ α u s)
    (hDu : HolderOnWith H₁ α (fderiv ℝ u) s) (hu0 : ∀ x ∈ s, |u x| ≤ N₀)
    (hDu0 : ∀ x ∈ s, ‖fderiv ℝ u x‖ ≤ N₁) (hb : HolderOnWith Lb α b s)
    (hbM : ∀ x ∈ s, ‖b x‖ ≤ Mb) (hc : HolderOnWith Lc α c s) (hcM : ∀ x ∈ s, |c x| ≤ Mc) :
    HolderOnWith (N₁ * Lb + Mb * H₁ + (Mc * H₀ + N₀ * Lc)) α
      (fun x => fderiv ℝ u x (b x) + c x * u x) s := by
  have h₁ := (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).holderOnWith_comp₂ hDu hb hDu0 hbM
  have h₂ := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).holderOnWith_comp₂ hc hu
    (fun x hx => by simpa only [Real.norm_eq_abs] using hcM x hx)
    (fun x hx => by simpa only [Real.norm_eq_abs] using hu0 x hx)
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul] at h₁ h₂
  refine (h₁.add h₂).mono_const (add_le_add ?_ ?_)
  · exact mul_le_of_le_one_left zero_le (by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]; exact ContinuousLinearMap.norm_id_le)
  · exact mul_le_of_le_one_left zero_le ContinuousLinearMap.opNNNorm_lsmul_le

/-- **The pointwise bound for `𝓛 φ`.** If at a point `z` the entries of `a` are bounded by `M`,
`‖b z‖` and `|c z|` by `B`, and `|φ z|`, `‖Dφ z‖` and `‖D²φ z‖` by `N`, then
`|∑ᵢⱼ aᵢⱼ ∂ᵢⱼφ + b · ∇φ + c φ| ≤ N ((n + 1)² M + 2 B)` at `z`. -/
theorem abs_sum_smul_fderiv_fderiv_add_fderiv_add_mul_le
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : E → E} {c φ : E → ℝ} {z : E}
    {M B N : ℝ} (hM : ∀ i j, |a z i j| ≤ M) (hb : ‖b z‖ ≤ B) (hc : |c z| ≤ B)
    (h0 : |φ z| ≤ N) (h1 : ‖fderiv ℝ φ z‖ ≤ N) (h2 : ‖iteratedFDeriv ℝ 2 φ z‖ ≤ N) :
    |∑ i, ∑ j, a z i j • fderiv ℝ (fderiv ℝ φ) z (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) + fderiv ℝ φ z (b z) + c z * φ z| ≤
        N * ((n + 1) ^ 2 * M + 2 * B) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  have hN0 : 0 ≤ N := (abs_nonneg _).trans h0
  -- The principal part is bounded through `‖D²φ‖ ≤ N`.
  have hsum : |∑ i, ∑ j, a z i j • fderiv ℝ (fderiv ℝ φ) z (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)| ≤ (n + 1) ^ 2 * M * N := by
    have hP := Matrix.abs_sum_sum_mul_apply_single_single_le hM (fderiv ℝ (fderiv ℝ φ) z)
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hP
    simp only [smul_eq_mul]
    refine hP.trans ?_
    gcongr
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact h2
  have hb1 : |fderiv ℝ φ z (b z)| ≤ N * B := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ φ z).le_opNorm _).trans (mul_le_mul h1 hb (norm_nonneg _) hN0)
  have hc1 : |c z * φ z| ≤ B * N := by
    rw [abs_mul]
    exact mul_le_mul hc h0 (abs_nonneg _) ((abs_nonneg _).trans hc)
  calc _ ≤ |∑ i, ∑ j, a z i j • fderiv ℝ (fderiv ℝ φ) z (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ φ z (b z)| + |c z * φ z| := abs_add_le _ _
    _ ≤ _ := by linarith [abs_add_le (∑ i, ∑ j, a z i j • fderiv ℝ (fderiv ℝ φ) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (fderiv ℝ φ z (b z))]

/-- **The Hölder bound for `𝓛 φ` on a set.** If on a set `s` the entries of `a` are `α`-Hölder
with constant `L` and bounded by `M`, `b` and `c` are `α`-Hölder with constant `B` and bounded by
`B`, `φ` and `Dφ` are `α`-Hölder with constant `H`, `D²φ` is `α`-Hölder with constant `Q`, and
`|φ|`, `‖Dφ‖` and `‖D²φ‖` are bounded by `N`, then `𝓛 φ = ∑ᵢⱼ aᵢⱼ ∂ᵢⱼφ + b · ∇φ + c φ` is
`α`-Hölder on `s` with constant `(n + 1)² (M Q + N L) + 2 B (N + H)`. -/
theorem holderOnWith_sum_smul_fderiv_fderiv_add_fderiv_add_mul {α L M B H Q N : ℝ≥0} {s : Set E}
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : E → E} {c φ : E → ℝ}
    (hL : ∀ i j, HolderOnWith L α (fun z => a z i j) s) (hM : ∀ z ∈ s, ∀ i j, |a z i j| ≤ M)
    (hHb : HolderOnWith B α b s) (hb : ∀ z ∈ s, ‖b z‖ ≤ B) (hHc : HolderOnWith B α c s)
    (hc : ∀ z ∈ s, |c z| ≤ B) (hH0 : HolderOnWith H α φ s) (hH1 : HolderOnWith H α (fderiv ℝ φ) s)
    (hQ : HolderOnWith Q α (iteratedFDeriv ℝ 2 φ) s) (h0 : ∀ z ∈ s, |φ z| ≤ N)
    (h1 : ∀ z ∈ s, ‖fderiv ℝ φ z‖ ≤ N) (h2 : ∀ z ∈ s, ‖iteratedFDeriv ℝ 2 φ z‖ ≤ N) :
    HolderOnWith ((n + 1) ^ 2 * (M * Q + N * L) + 2 * B * (N + H)) α
      (fun z => ∑ i, ∑ j, a z i j • fderiv ℝ (fderiv ℝ φ) z (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ φ z (b z) + c z * φ z) s := by
  have hprin : HolderOnWith ((n + 1) ^ 2 * (M * Q + N * L)) α (fun z => ∑ i, ∑ j, a z i j •
      fderiv ℝ (fderiv ℝ φ) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) s := by
    simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
      holderOnWith_sum_sum_mul_apply_single hL hM hQ h2
  refine ((hprin.add (holderOnWith_fderiv_apply_add_mul hH0 hH1 h0 h1 hHb hb hHc hc)).congr
    fun z _ => by simp only [Pi.add_apply, add_assoc]).mono_const (le_of_eq ?_)
  ring

/-- **Linearity of the operator under subtraction.** For `u` and `φ` that are `C²` near a point `z`,
the operator `𝓛 u = ∑ᵢⱼ aᵢⱼ ∂ᵢⱼu + b · ∇u + c u` applied to `u - φ` at `z` is `𝓛 u - 𝓛 φ`. This
reduces the Dirichlet problem with boundary values `φ` to the one for `w = u - φ`, which vanishes on
the boundary. -/
theorem sum_smul_fderiv_fderiv_add_fderiv_add_mul_sub
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : E → E} {c : E → ℝ} {u φ : E → ℝ} {z : E}
    (hu : ContDiffAt ℝ 2 u z) (hφ : ContDiffAt ℝ 2 φ z) :
    ∑ i, ∑ j, a z i j • fderiv ℝ (fderiv ℝ (u - φ)) z (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (u - φ) z (b z) +
          c z * (u - φ) z =
      (∑ i, ∑ j, a z i j • fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) + fderiv ℝ u z (b z) + c z * u z) -
        (∑ i, ∑ j, a z i j • fderiv ℝ (fderiv ℝ φ) z (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) + fderiv ℝ φ z (b z) + c z * φ z) := by
  have h1 : fderiv ℝ (u - φ) z = fderiv ℝ u z - fderiv ℝ φ z :=
    fderiv_sub (hu.differentiableAt (by norm_num)) (hφ.differentiableAt (by norm_num))
  simp only [fderiv_fderiv_sub hu hφ, h1, sub_apply, Pi.sub_apply, smul_sub,
    Finset.sum_sub_distrib]
  ring

/-- **Homogeneity of the operator in its coefficients.** Multiplying all coefficients `a`, `b`,
`c` of `𝓛 u = ∑ᵢⱼ aᵢⱼ ∂ᵢⱼu + b · ∇u + c u` by a scalar `t` multiplies `𝓛 u` by `t`. Dividing the
coefficients by the ellipticity constant `λ` in this way normalizes it to `1`. -/
theorem sum_smul_fderiv_fderiv_add_fderiv_add_mul_smul_coefficients (t : ℝ)
    (a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (b : E → E) (c u : E → ℝ) :
    (fun z => ∑ i, ∑ j, (t • a) z i j • fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ u z ((t • b) z) + (t • c) z * u z) =
      t • fun z => ∑ i, ∑ j, a z i j • fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ u z (b z) + c z * u z := by
  ext z
  simp only [Pi.smul_apply, Matrix.smul_apply, map_smul, smul_eq_mul, mul_add, Finset.mul_sum,
    mul_assoc]

/-- **The operator under a dilation.** Under a dilation `e y = δ y`, the operator
`𝓛 = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ + b · ∇ + c` with constant coefficients, applied to `u ∘ e` at `y` with the
coefficients `a`, `δ b`, `δ² c`, is `δ²` times `𝓛 u` at `e y`. -/
theorem sum_smul_fderiv_fderiv_add_fderiv_add_mul_comp_dilation (e : E ≃L[ℝ] E) {δ : ℝ}
    (he : ∀ y, e y = δ • y) (a : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (b : E) (c : ℝ)
    (u : E → ℝ) (y : E) :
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

/-- **Hölder continuity of the operator under a dilation.** Let `e y = δ y` with `δ ≥ 0` map `s`
into `t`. If `𝓛 u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + b · ∇u + c u` is `α`-Hölder on `t` with constant `K`, then the
operator with the dilated coefficients `a ∘ e`, `δ (b ∘ e)` and `δ² (c ∘ e)`, applied to `u ∘ e`,
is `α`-Hölder on `s` with constant `δ² K δ^α`. -/
theorem holderOnWith_sum_smul_fderiv_fderiv_add_fderiv_add_mul_comp_dilation {e : E ≃L[ℝ] E}
    {δ : ℝ≥0} (he : ∀ y, e y = (δ : ℝ) • y) {s t : Set E} (hst : MapsTo e s t)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : E → E} {c u : E → ℝ} {K α : ℝ≥0}
    (hK : HolderOnWith K α (fun x => ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u x (b x) +
        c x * u x) t) :
    HolderOnWith (δ ^ 2 * (K * δ ^ (α : ℝ))) α (fun y => ∑ i, ∑ j, a (e y) i j •
      fderiv ℝ (fderiv ℝ (u ∘ e)) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (u ∘ e) y ((δ : ℝ) • b (e y)) + (δ : ℝ) ^ 2 * c (e y) * (u ∘ e) y) s := by
  refine HolderOnWith.of_dist_le fun y hy z hz => ?_
  rw [sum_smul_fderiv_fderiv_add_fderiv_add_mul_comp_dilation e he,
    sum_smul_fderiv_fderiv_add_fderiv_add_mul_comp_dilation e he, Real.dist_eq, ← mul_sub,
    abs_mul, abs_of_nonneg (by positivity), ← Real.dist_eq]
  have h := hK.dist_le (hst hy) (hst hz)
  rw [dist_dilation he, Real.mul_rpow δ.coe_nonneg dist_nonneg] at h
  push_cast
  calc (δ : ℝ) ^ 2 * dist _ _ ≤ δ ^ 2 * (K * (δ ^ (α : ℝ) * dist y z ^ (α : ℝ))) := by gcongr
    _ = _ := by ring

/-- **The interior Schauder estimate with lower-order terms.** Let `0 < α < 1`, let
`Ω ⊆ ℝ^{n+1}` be open and `K ⊆ Ω` compact. Let `a` be a matrix-valued coefficient, `b` a
vector field and `c` a function, each `α`-Hölder on a ball around each `x ∈ K`, with `a x`
elliptic at each `x ∈ K`, that is, `λₓ ‖ξ‖² ≤ ξᵀ a(x) ξ` for some `λₓ > 0`. Put
`L u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + b · ∇u + c u`. Then there is a constant `C`, depending on `a`, `b`, `c`,
`K` and `Ω` but not on `u`, with the following property. Let `u` be `C²` on `Ω`, with `|u|`, `‖Du‖`
and `‖D²u‖` bounded by `N` on `Ω` and with `D²u` `α`-Hölder on every compact subset of `Ω` (with
any constants). If `L u` is `α`-Hölder on `Ω` with constant `M`, then `D²u` is `α`-Hölder on `K`
with constant `C (M + N)`. -/
theorem exists_holderOnWith_iteratedFDeriv_two_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : E → E} {c : E → ℝ}
    (ha : ∀ x ∈ K, ∃ r > 0, ∃ L : ℝ≥0, ∀ i j, HolderOnWith L α (fun y => a y i j) (ball x r))
    (hb : ∀ x ∈ K, ∃ r > 0, ∃ L : ℝ≥0, HolderOnWith L α b (ball x r))
    (hc : ∀ x ∈ K, ∃ r > 0, ∃ L : ℝ≥0, HolderOnWith L α c (ball x r))
    (hell : ∀ x ∈ K, ∃ lam : ℝ, 0 < lam ∧ ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ) :
    ∃ C : ℝ≥0, ∀ {u : E → ℝ} {N M : ℝ≥0}, ContDiffOn ℝ 2 u Ω →
      (∀ x ∈ Ω, |u x| ≤ N) → (∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ N) →
      (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ ≤ N) →
      (∀ S ⊆ Ω, IsCompact S → ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 u) S) →
      HolderOnWith M α (fun x => ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u x (b x) +
          c x * u x) Ω →
      HolderOnWith (C * (M + N)) α (iteratedFDeriv ℝ 2 u) K := by
  obtain ⟨δΩ, hδΩ, hΩδ⟩ := hK.exists_thickening_subset_open hΩ hKΩ
  obtain ⟨δb, hδb, Lb, Mb, hLb, hMb⟩ := hK.exists_holderOnWith_thickening_and_norm_le hb
  obtain ⟨δc, hδc, Lc, Mc, hLc, hMc⟩ := hK.exists_holderOnWith_thickening_and_norm_le hc
  -- The thickening `U = K_δ`, on which `b` and `c` are Hölder and bounded, with `K_{2δ} ⊆ Ω`.
  set δ : ℝ≥0 := ⟨min (δΩ / 2) (min δb δc), by positivity⟩
  have hδ : 0 < δ := by
    rw [← NNReal.coe_pos]
    exact lt_min (half_pos hδΩ) (lt_min hδb hδc)
  have hδΩ' : (δ : ℝ) ≤ δΩ / 2 := min_le_left _ _
  have hδb' : (δ : ℝ) ≤ δb := (min_le_right _ _).trans (min_le_left _ _)
  have hδc' : (δ : ℝ) ≤ δc := (min_le_right _ _).trans (min_le_right _ _)
  set U := thickening (δ : ℝ) K
  have h2U : thickening (2 * δ) K ⊆ Ω := (thickening_mono (by linarith) K).trans hΩδ
  have hUΩ : U ⊆ Ω := (thickening_mono (by linarith [δ.coe_nonneg]) K).trans h2U
  have hUb : U ⊆ thickening δb K := thickening_mono hδb' K
  have hUc : U ⊆ thickening δc K := thickening_mono hδc' K
  obtain ⟨C₀, hC₀⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_of_sum_smul_fderiv_fderiv_of_holderOnWith hα hα1
      isOpen_thickening hK (self_subset_thickening (by exact_mod_cast hδ) K) ha hell
  set Q : ℝ≥0 := δ ^ (1 - (α : ℝ)) + 2 * δ ^ (-(α : ℝ))
  set P : ℝ≥0 := Mb * Q + Lb + (Mc * Q + Lc)
  refine ⟨C₀ * (1 + P), fun {u N M} hu hN₀ hN₁ hN₂ hV hM => ?_⟩
  -- `u` and `Du` are `α`-Hölder on `U` with constant `N Q`.
  have hHu : HolderOnWith (N * Q) α u U := by
    refine (holderOnWith_thickening_of_norm_fderiv_le (N₀ := N) (N₁ := N) hδ hα1.le hΩ h2U
      (hu.differentiableOn (by norm_num)) (fun x hx => ?_) hN₁).mono_const (le_of_eq (by ring))
    rw [Real.norm_eq_abs]
    exact hN₀ x hx
  have hHDu : HolderOnWith (N * Q) α (fderiv ℝ u) U := by
    refine (holderOnWith_thickening_of_norm_fderiv_le (N₀ := N) (N₁ := N) hδ hα1.le hΩ h2U
      ((hu.fderiv_of_isOpen hΩ (m := 1) (by norm_num)).differentiableOn (by norm_num)) hN₁
      fun x hx => ?_).mono_const (le_of_eq (by ring))
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hN₂ x hx
  -- The principal part `L u - (b · ∇u + c u)` is `α`-Hölder on `U` with constant `M + N P`.
  have hlow := holderOnWith_fderiv_apply_add_mul hHu hHDu (fun x hx => hN₀ x (hUΩ hx))
    (fun x hx => hN₁ x (hUΩ hx)) (hLb.mono hUb) (fun x hx => hMb x (hUb hx)) (hLc.mono hUc)
    (fun x hx => by simpa only [Real.norm_eq_abs] using hMc x (hUc hx))
  have hprin : HolderOnWith (M + N * P) α (fun x => ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) U := by
    have h := (hM.mono hUΩ).sub hlow
    simp only [Pi.sub_def, add_sub_add_right_eq_sub, add_sub_cancel_right] at h
    exact h.mono_const (le_of_eq (by ring))
  have key := hC₀ (hu.mono hUΩ) (fun x hx => hN₀ x (hUΩ hx)) (fun x hx => hN₁ x (hUΩ hx))
    (fun x hx => hN₂ x (hUΩ hx)) (fun S hS hSc => hV S (hS.trans hUΩ) hSc) hprin
  exact key.mono_const (mul_add_mul_add_le_mul_one_add_mul_add zero_le zero_le zero_le)

/-- **The global Schauder estimate with lower-order terms on the whole space.** Let `0 < α < 1`,
and let `λ`, `Λ`, `L` and `B` be given. Then there is a constant `C`, depending only on `n`, `α`,
`λ`, `Λ`, `L` and `B`, with the following property. Let `a` be a matrix-valued coefficient on
`ℝ^{n+1}` which is uniformly elliptic and bounded with constants `0 < λ ≤ Λ`
(`UniformlyEllipticOn univ a λ Λ`) and globally `α`-Hölder entrywise with constant `L`, and let `b`
be a vector field and `c` a function, both globally `α`-Hölder with constant `L` and bounded by
`B`. Put `L u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + b · ∇u + c u`. Let `u` be `C²` with `|u| ≤ N`, and with `D²u`
globally `α`-Hölder (with any constant). If `L u` is globally `α`-Hölder with constant `K`, then
`D²u` is globally `α`-Hölder with constant `C (K + N)`, and `‖Du‖` and `‖D²u‖` are bounded by
`C (K + N)`. -/
theorem
    exists_holderWith_iteratedFDeriv_two_and_norm_le_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (lam Lam : ℝ) (L B : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : E → E} {c : E → ℝ},
      UniformlyEllipticOn univ a lam Lam → (∀ i j, HolderWith L α (fun x => a x i j)) →
      HolderWith L α b → (∀ x, ‖b x‖ ≤ B) → HolderWith L α c → (∀ x, |c x| ≤ B) →
      ∀ {u : E → ℝ} {N K : ℝ≥0}, ContDiff ℝ 2 u → (∀ x, |u x| ≤ N) →
      MemHolder α (iteratedFDeriv ℝ 2 u) →
      HolderWith K α (fun x => ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u x (b x) +
          c x * u x) →
      HolderWith (C * (K + N)) α (iteratedFDeriv ℝ 2 u) ∧
        (∀ x, ‖fderiv ℝ u x‖ ≤ C * (K + N)) ∧ ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (K + N) := by
  obtain ⟨C₀, hC₀⟩ :=
    exists_holderWith_iteratedFDeriv_two_and_norm_le_of_sum_smul_fderiv_fderiv hα hα1 lam Lam L
  -- `β` is the coefficient of the bound `P` of `Du` and `D²u` in the Hölder constant of
  -- `b · ∇u + c u`, and `ε` is an interpolation scale small enough to absorb `[D²u]_α`.
  set β : ℝ := 4 * B + L
  obtain ⟨ε, hε, hε1, hεC⟩ :=
    Real.exists_pos_le_one_mul_rpow_le (2 * C₀ * β) (NNReal.coe_pos.2 hα)
      (by norm_num : (0 : ℝ) < 1 / 2)
  set e : ℝ := ε ^ (α : ℝ)
  set c' : ℝ := 34 / ε + 32 / ε ^ 2
  set γ : ℝ := β * c' + 2 * B + L + 1
  have hγ : 0 ≤ γ := by positivity
  refine ⟨(2 * C₀ * (1 + γ)).toNNReal,
    fun {a b c} hEll hLa hLb hBb hLc hBc {u N K} hu hN hmem hK => ?_⟩
  -- The Hölder norm `H` of `D²u`, and the bound `P = c' N + 2 H ε^α` of `Du` and `D²u` given by
  -- the interpolation inequalities at scale `ε`.
  set H := nnHolderNorm α (iteratedFDeriv ℝ 2 u)
  have hH : HolderWith H α (iteratedFDeriv ℝ 2 u) := hmem.holderWith
  set P : ℝ := c' * N + 2 * H * e
  have hP : 0 ≤ P := by positivity
  obtain ⟨h1, h2⟩ := hH.norm_fderiv_le_and_norm_iteratedFDeriv_two_le hu
    (fun y => by simpa only [Real.norm_eq_abs] using hN y) hε hε1
  set P' : ℝ≥0 := P.toNNReal
  have hPP' : (P' : ℝ) = P := Real.coe_toNNReal _ hP
  -- `u` and `Du` are bounded by `N` and `P'`, with derivatives bounded by `P'`, hence `α`-Hölder.
  have hHu := holderWith_of_norm_le_of_norm_fderiv_le hα1.le (hu.differentiable (by norm_num))
    (fun x => by simpa only [Real.norm_eq_abs] using hN x) fun x => (h1 x).trans hPP'.ge
  have hHDu := holderWith_of_norm_le_of_norm_fderiv_le hα1.le
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
    (fun x => (h1 x).trans hPP'.ge) fun x => by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact (h2 x).trans hPP'.ge
  replace hHu := hHu.holderOnWith univ
  replace hHDu := hHDu.holderOnWith univ
  -- The principal part `L u - (b · ∇u + c u)` is globally `α`-Hölder with constant `K₀`.
  have hlow := holderOnWith_fderiv_apply_add_mul hHu hHDu (fun x _ => hN x)
    (fun x _ => (h1 x).trans hPP'.ge) (hLb.holderOnWith univ) (fun x _ => hBb x)
    (hLc.holderOnWith univ) (fun x _ => hBc x)
  set K₀ : ℝ≥0 := K + (P' * L + B * (P' + 2 * P') + (B * (P' + 2 * N) + N * L))
  have hprin : HolderWith K₀ α (fun x => ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    have h := (hK.holderOnWith univ).sub hlow
    simp only [Pi.sub_def, add_sub_add_right_eq_sub, add_sub_cancel_right] at h
    exact holderOnWith_univ.1 h
  obtain ⟨hH₀, h₁, h₂⟩ := hC₀ hEll hLa hu hN hmem hprin
  -- Absorption: `C₀ (K₀ + N) = C₀ (K + γ N) + 2 C₀ β ε^α H` and `2 C₀ β ε^α ≤ 1 / 2`.
  have hK₀ : ((K₀ : ℝ) + N) = K + γ * N + 2 * β * e * H := by
    push_cast [K₀, γ, β, hPP', P]
    ring
  have hHle : (H : ℝ) ≤ C₀ * (K₀ + N) := by exact_mod_cast hH₀.nnholderNorm_le
  have habs : 2 * C₀ * β * e * H ≤ 1 / 2 * H := mul_le_mul_of_nonneg_right hεC H.coe_nonneg
  have hbound : (C₀ : ℝ) * (K₀ + N) ≤ 2 * C₀ * (1 + γ) * (K + N) :=
    mul_add_le_two_mul_one_add_mul_add C₀.coe_nonneg K.coe_nonneg N.coe_nonneg hγ hK₀
      hHle habs
  have hC : (2 * C₀ * (1 + γ)) * (K + N) ≤ (((2 * C₀ * (1 + γ)).toNNReal : ℝ≥0) : ℝ) * (K + N) :=
    mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (by positivity)
  refine ⟨hH.mono ?_, fun x => (h₁ x).trans ?_, fun x => (h₂ x).trans ?_⟩
  · rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  · linarith
  · linarith

/-- **The global Schauder estimate with lower-order terms on the whole space, normalized by the
ellipticity constant.** Let `0 < α < 1`. For every bound `ratio` of the ellipticity ratio `Λ / λ`
and every bound `M` there is a constant `C`, depending only on `n`, `α`, `ratio` and `M`, with the
following property. Let `a` be a matrix-valued coefficient on `ℝ^{n+1}` which is uniformly
elliptic and bounded with constants `λ ≤ Λ ≤ ratio · λ` (`UniformlyEllipticOn univ a λ Λ`) and
globally `α`-Hölder entrywise with constant `L`, and let `b` be a vector field and `c` a function,
both globally `α`-Hölder with constant `L` and bounded by `B`, where `L ≤ M λ` and `B ≤ M λ`. Put
`𝓛 u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + b · ∇u + c u`. Let `u` be `C²` with `|u| ≤ N`, and with `D²u` globally
`α`-Hölder (with any constant). If `𝓛 u` is globally `α`-Hölder with constant `K`, then `D²u` is
globally `α`-Hölder with constant `C (K / λ + N)`, and `‖Du‖` and `‖D²u‖` are bounded by
`C (K / λ + N)`.

Replacing `(a, b, c)` by `(a / λ, b / λ, c / λ)` divides `𝓛 u` by `λ`, so the estimate is invariant
under this normalization. Compare
`exists_holderWith_iteratedFDeriv_two_and_norm_le_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul`,
whose constant depends on `λ`, `Λ`, `L` and `B` separately. -/
theorem exists_holderWith_iteratedFDeriv_two_and_norm_le_of_add_fderiv_add_mul_of_le_mul
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (ratio : ℝ) (M : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : E → E} {c : E → ℝ}
      {lam Lam : ℝ} {L B : ℝ≥0},
      UniformlyEllipticOn univ a lam Lam → Lam ≤ ratio * lam →
      (∀ i j, HolderWith L α (fun x => a x i j)) →
      HolderWith L α b → (∀ x, ‖b x‖ ≤ B) → HolderWith L α c → (∀ x, |c x| ≤ B) →
      (L : ℝ) ≤ M * lam → (B : ℝ) ≤ M * lam →
      ∀ {u : E → ℝ} {N K : ℝ≥0}, ContDiff ℝ 2 u → (∀ x, |u x| ≤ N) →
      MemHolder α (iteratedFDeriv ℝ 2 u) →
      HolderWith K α (fun x => ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u x (b x) +
          c x * u x) →
      HolderWith (C * (K / lam + N)).toNNReal α (iteratedFDeriv ℝ 2 u) ∧
        (∀ x, ‖fderiv ℝ u x‖ ≤ C * (K / lam + N)) ∧
          ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (K / lam + N) := by
  obtain ⟨C, hC⟩ :=
    exists_holderWith_iteratedFDeriv_two_and_norm_le_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul
      (n := n) hα hα1 1 ratio M M
  refine ⟨C, C.coe_nonneg, fun {a b c lam Lam L B} hEll hratio hLa hLb hBb hLc hBc hLM hBM
    {u N K} hu hN hmem hK => ?_⟩
  have hlam := hEll.pos
  have hnorm : ‖lam⁻¹‖ = lam⁻¹ := Real.norm_of_nonneg (inv_nonneg.2 hlam.le)
  have hLM' := mul_nnnorm_inv_le_of_le_mul hLM
  have hB : lam⁻¹ * B ≤ M := (inv_mul_le_iff₀ hlam).2 (by linarith)
  have hK' := hK.smul lam⁻¹
  rw [← sum_smul_fderiv_fderiv_add_fderiv_add_mul_smul_coefficients] at hK'
  rw [← coe_mul_nnnorm_inv_eq_div hlam.le K, ← NNReal.coe_add, ← NNReal.coe_mul,
    Real.toNNReal_coe]
  exact hC (hEll.inv_smul_of_le_mul hratio)
    (fun i j => ((hLa i j).smul lam⁻¹).mono hLM') ((hLb.smul lam⁻¹).mono hLM')
    (fun x => by
      rw [Pi.smul_apply, norm_smul, hnorm]
      exact (mul_le_mul_of_nonneg_left (hBb x) (inv_nonneg.2 hlam.le)).trans hB)
    ((hLc.smul lam⁻¹).mono hLM')
    (fun x => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hlam)]
      exact (mul_le_mul_of_nonneg_left (hBc x) (inv_nonneg.2 hlam.le)).trans hB)
    hu hN hmem hK'

end TauCeti.PDE
