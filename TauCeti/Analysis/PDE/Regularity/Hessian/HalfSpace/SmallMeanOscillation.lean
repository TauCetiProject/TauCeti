/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.OscillationDecay
import TauCeti.Analysis.InnerProductSpace.Orthonormal.TangentialPart
import TauCeti.Analysis.InnerProductSpace.UnitVector
import TauCeti.Analysis.Matrix.Contraction.LpNorm
import TauCeti.Analysis.MeanInequalities.Pow
import TauCeti.Analysis.PDE.Ellipticity.Contraction
import TauCeti.Analysis.PDE.Regularity.Boundary.SharpFunctionMethod
import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.Ball
import TauCeti.Analysis.PDE.Regularity.Hessian.OscillationDecay
import TauCeti.Analysis.PDE.Regularity.Hessian.OneBall
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Average.Comparison
import TauCeti.MeasureTheory.Integral.Average.ContinuousLinearMap
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import TauCeti.MeasureTheory.Integral.MeanInequalities

/-!
# The `W^{2,p}` estimate up to a flat boundary for coefficients of small mean oscillation

Let `H = {x | c₀ < ⟪x, ν⟫}` be an open half-space of `ℝ^{n+1}` and let `u ∈ W^{2,s}(H)`,
`1 < s < ∞`, have zero boundary values, in the sense that its first-order part lies in
`W^{1,s}_0(H)`, and solve the non-divergence-form equation

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere in `H`.

Suppose that `a` is measurable and uniformly elliptic with constants `0 < λ ≤ Λ` on `H`, neither
continuous nor symmetric in general, and has small mean oscillation on the half-balls: for every
ball `B` centred in the closed half-space, some constant matrix `A`, uniformly elliptic with
constants `λ, Λ` and not assumed invariant under the reflection in the hyperplane, has
`⨍_{B ∩ H} ‖a - A‖ ≤ δ`, in the operator norm of the attached bilinear forms. This file proves the
a priori estimate

`‖D²u‖_{Lᵖ(H)} ≤ C ‖f‖_{Lᵖ(H)}`, `1 < p < ∞`,

for every such `u` whose weak Hessian lies in `Lᵖ(H)`, with `C` and the threshold `δ` depending
only on `n`, `p`, `s`, `λ` and `Λ`
(`TauCeti.PDE.exists_eLpNorm_iteratedGradient_le_of_setAverage_inter_le`). It is the boundary
counterpart of the whole-space estimate
`TauCeti.PDE.exists_eLpNorm_iteratedGradient_le_of_sum_mul_inner_eq_of_setAverage_le`, and the
flat-boundary model of the global `W^{2,p}` estimate for the Dirichlet problem with coefficients of
vanishing mean oscillation, after flattening the boundary of a `C^{1,1}` domain in charts.

## The argument

Fix an exponent `1 < γ < p` with `γ ≤ s`, let `w = ν / ‖ν‖` and let `τⱼ = eⱼ - ⟪eⱼ, w⟫ w` be the
tangential parts of the coordinate vectors.

* **The tangential columns.** The field `g` with components `D²u τⱼ` on `H`, extended to the whole
  space by the odd reflection `g ∘ σ = -R g` with `R` the reflection in `ν^⊥` applied to each
  component (`TauCeti.exists_eqOn_and_comp_hyperplaneReflection_eq_neg_and_memLp`), is the
  field the sharp function method controls.
* **The normal-normal entry.** The entry `⟪D²u w, w⟫`, which the columns `D²u τⱼ` do not see, is
  recovered pointwise from the equation, since `⟪a w, w⟫ ≥ λ`
  (`TauCeti.PDE.norm_le_sum_norm_apply_add_abs_contraction`): `‖D²u‖ ≤ κ ‖g‖ + λ⁻¹ |f|` on `H`.
  With the coefficients frozen at `A`, this also bounds the frozen right-hand side
  `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = f + ∑ᵢⱼ (A - a)ᵢⱼ ∂ᵢ∂ⱼu` by `f`, the deviation `‖a - A‖` and `g`, and Hölder's
  inequality turns the coefficient term into a mean deviation of `a`.
* **Half-balls centred on the hyperplane.** The columns `D²u τⱼ` are close in mean, in `L^γ`, to
  multiples of `ν`, by the decay estimate for the frozen problem with a right-hand side,
  `exists_setAverage_ball_inter_norm_iteratedGradient_apply_sub_smul_rpow_le_of_sum_mul_inner_eq`
  in the `TauCeti.PDE` namespace, and `R` sends these multiples to their negatives.
* **Balls inside `H`.** On a ball `B_t ⊆ H` the Hessian splits as `D²h + D²v`, where `h` solves the
  frozen homogeneous equation and `v` the Dirichlet problem on `B_t` with the frozen right-hand
  side (`TauCeti.PDE.exists_iteratedGradient_ae_eq_add`). The mean oscillation of `D²h` decays
  relative to its deviation from any constant (in the `TauCeti.PDE` namespace,
  `setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_of_sum_mul_inner_eq_zero`).
  Measured from the average `M` of `D²u` over `B_t`, which is symmetric, that deviation is
  controlled by the oscillation of `g` and of the frozen right-hand side, again by recovering the
  normal-normal entry.
* **The sharp function method.** The two families of mean oscillation estimates are the hypotheses
  of Krylov's sharp function method at a flat boundary
  (`TauCeti.PDE.exists_eLpNorm_le_of_forall_setAverage_ball_inter_norm_sub_rpow_le`), which bounds
  `‖g‖_{Lᵖ}` by the `Lᵖ` norm of the odd reflection of `f`.

Taking `γ` close to `1` is what reaches `p ≤ 2`.

## Main declarations

* `TauCeti.PDE.exists_eLpNorm_iteratedGradient_le_of_setAverage_inter_le`: the `W^{2,p}` estimate
  up to a flat boundary for coefficients of small mean oscillation on the half-balls.

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate Studies
  in Mathematics **96**, AMS, 2008 (the sharp function method, and estimates near a flat boundary
  through the tangential derivatives).
* H. Dong, D. Kim, *On the `Lₚ`-solvability of higher order parabolic and elliptic systems with
  BMO coefficients*, Arch. Ration. Mech. Anal. **199** (2011), 889–941 (mean oscillation estimates
  of the frozen problem in `L^γ`, `γ > 1`).
* F. Chiarenza, M. Frasca, P. Longo, *`W^{2,p}`-solvability of the Dirichlet problem for
  nondivergence elliptic equations with VMO coefficients*, Trans. Amer. Math. Soc. **336** (1993),
  841–853.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

local notation "V" => PiLp 2 (fun _ : Fin (n + 1) => EuclideanSpace ℝ (Fin (n + 1)))

/-- The tangential columns `S ↦ (S τⱼ)ⱼ` of an endomorphism, with values in `ℓ²`. -/
private def columnsL (τ : Fin (n + 1) → E) : (E →L[ℝ] E) →L[ℝ] V :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (n + 1) => E).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => ContinuousLinearMap.apply ℝ E (τ j))

private theorem columnsL_apply (τ : Fin (n + 1) → E) (S : E →L[ℝ] E) (j : Fin (n + 1)) :
    columnsL τ S j = S (τ j) := by
  simp [columnsL]

/-- The `ℓ²` norm is at most the sum of the norms of the components. -/
private theorem norm_le_sum_norm_apply (v : V) : ‖v‖ ≤ ∑ j, ‖v j‖ := by
  have h0 : 0 ≤ ∑ j, ‖v j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine (sq_le_sq₀ (norm_nonneg _) h0).1 ?_
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg (v j)

/-- The `ℓ²` norm of the columns is at most the sum of their norms. -/
private theorem norm_columnsL_le_sum (τ : Fin (n + 1) → E) (S : E →L[ℝ] E) :
    ‖columnsL τ S‖ ≤ ∑ j, ‖S (τ j)‖ := by
  simpa only [columnsL_apply] using norm_le_sum_norm_apply (columnsL τ S)

/-- With `‖τⱼ‖ ≤ 2`, the columns have norm at most `2 (n + 1) ‖S‖`. -/
private theorem norm_columnsL_le {τ : Fin (n + 1) → E} (hτ2 : ∀ j, ‖τ j‖ ≤ 2) (S : E →L[ℝ] E) :
    ‖columnsL τ S‖ ≤ 2 * (n + 1) * ‖S‖ := by
  refine (norm_columnsL_le_sum τ S).trans ?_
  calc ∑ j, ‖S (τ j)‖ ≤ ∑ _j : Fin (n + 1), 2 * ‖S‖ := Finset.sum_le_sum fun j _ =>
        (S.le_opNorm (τ j)).trans (by nlinarith [hτ2 j, norm_nonneg S])
    _ = 2 * (n + 1) * ‖S‖ := by simp; ring

/-- **An endomorphism is controlled by its tangential columns and one contraction.** If `S` is
symmetric between `w` and each `τⱼ`, and `A` has `λ ≤ ⟪A w, w⟫` and form norm at most `Λ`, then
`‖S‖ ≤ (2 + 2 (n + 1) Λ / λ) (n + 1) ‖(S τⱼ)ⱼ‖ + |∑ᵢⱼ Aᵢⱼ ⟪S eᵢ, eⱼ⟫| / λ`. -/
private theorem norm_le_mul_norm_columnsL_add {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam Lam : ℝ} (hlam : 0 < lam) (hAΛ : ‖matrixBilinearForm A‖ ≤ Lam) {w : E} (hw : ‖w‖ = 1)
    (hAw : lam ≤ matrixBilinearForm A w w) {τ : Fin (n + 1) → E}
    (hτ : ∀ j, τ j = EuclideanSpace.single j 1 - ⟪EuclideanSpace.single j 1, w⟫_ℝ • w)
    (S : E →L[ℝ] E) (hS : ∀ j, ⟪S w, τ j⟫_ℝ = ⟪S (τ j), w⟫_ℝ) :
    ‖S‖ ≤ (2 + 2 * (n + 1) * Lam / lam) * (n + 1) * ‖columnsL τ S‖ +
      |Matrix.contraction A S| / lam := by
  have key := norm_le_sum_norm_apply_add_abs_contraction hlam hw hAw hτ S hS
  have hsum : ∑ j, ‖S (τ j)‖ ≤ (n + 1) * ‖columnsL τ S‖ := by
    calc ∑ j, ‖S (τ j)‖ = ∑ j, ‖columnsL τ S j‖ := by simp only [columnsL_apply]
      _ ≤ ∑ _j : Fin (n + 1), ‖columnsL τ S‖ :=
          Finset.sum_le_sum fun j _ => PiLp.norm_apply_le _ j
      _ = (n + 1) * ‖columnsL τ S‖ := by simp
  have hc : 2 + 2 * ((n + 1 : ℕ) : ℝ) * ‖matrixBilinearForm A‖ / lam ≤
      2 + 2 * (n + 1) * Lam / lam := by
    push_cast
    gcongr
  have hc0 : 0 ≤ 2 + 2 * ((n + 1 : ℕ) : ℝ) * ‖matrixBilinearForm A‖ / lam := by positivity
  refine key.trans (add_le_add_left ?_ _)
  calc _ ≤ (2 + 2 * (n + 1) * Lam / lam) * ∑ j, ‖S (τ j)‖ :=
        mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    _ ≤ (2 + 2 * (n + 1) * Lam / lam) * ((n + 1) * ‖columnsL τ S‖) :=
        mul_le_mul_of_nonneg_left hsum (hc0.trans hc)
    _ = _ := by ring

/-- **The Hessian is controlled by its tangential columns and the equation.** Let `w` be a unit
vector, `τⱼ = eⱼ - ⟪eⱼ, w⟫ w`, and let `a` be uniformly elliptic on `H`. Almost everywhere on `H`
where `u ∈ W^{2,s}(H)` solves `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f`, the weak Hessian satisfies
`‖D²u‖ ≤ (2 + 2 (n + 1) Λ / λ) (n + 1) ‖(D²u τⱼ)ⱼ‖ + |f| / λ`. -/
private theorem ae_norm_iteratedGradient_le {s : ℝ≥0∞} [Fact (1 ≤ s)] {H : Opens E}
    (u : Wkp volume H s 2) {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {f : E → ℝ}
    {lam Lam : ℝ} (ha : UniformlyEllipticOn H a lam Lam)
    (heq : ∀ᵐ x ∂volume.restrict H, ∑ i, ∑ j, a x i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        f x)
    {w : E} (hw : ‖w‖ = 1) {τ : Fin (n + 1) → E}
    (hτ : ∀ j, τ j = EuclideanSpace.single j 1 - ⟪EuclideanSpace.single j 1, w⟫_ℝ • w) :
    ∀ᵐ x ∂volume.restrict H, ‖Wkp.iteratedGradient 1 u x‖ ≤
      (2 + 2 * (n + 1) * Lam / lam) * (n + 1) * ‖columnsL τ (Wkp.iteratedGradient 1 u x)‖ +
        ‖f x‖ / lam := by
  have hsym := ae_all_iff.2 fun j => Wkp.inner_iteratedGradient_one_apply_ae_eq u w (τ j)
  filter_upwards [heq, hsym, ae_restrict_mem H.isOpen.measurableSet] with x hx hxs hxH
  have key := norm_le_mul_norm_columnsL_add ha.pos (ha.opNorm_matrixBilinearForm_le hxH) hw
    (ha.le_matrixBilinearForm_of_norm_eq_one hxH hw) hτ (Wkp.iteratedGradient 1 u x) hxs
  rwa [Matrix.contraction_apply, hx, ← Real.norm_eq_abs] at key

/-- The constant of the frozen right-hand side in
`setAverage_norm_contraction_rpow_le_of_columns`. -/
private noncomputable def frozenConst (n : ℕ) (lam Lam γ : ℝ) : ℝ :=
  2 ^ (γ - 1) * ((1 + (n + 1) * (2 * Lam) / lam) ^ γ +
    ((n + 1) * ((2 + 2 * (n + 1) * Lam / lam) * (n + 1))) ^ γ)

private theorem frozenConst_nonneg (n : ℕ) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : 0 ≤ Lam)
    (γ : ℝ) : 0 ≤ frozenConst n lam Lam γ := by
  unfold frozenConst
  positivity

/-- The forcing term `⨍ ‖G‖^γ + ((2Λ)^(γq' - 1) δ)^(1/q') (⨍ ‖g‖^(γq))^(1/q)` of the mean
oscillation estimates is nonnegative. -/
private theorem forcing_nonneg {S : Set E} {G : E → ℝ} {g : E → V} {Lam γ δ q q' : ℝ}
    (hLam : 0 ≤ Lam) (hδ : 0 ≤ δ) :
    0 ≤ (⨍ x in S, ‖G x‖ ^ γ) +
      ((2 * Lam) ^ (γ * q' - 1) * δ) ^ q'⁻¹ * (⨍ x in S, ‖g x‖ ^ (γ * q)) ^ q⁻¹ :=
  add_nonneg (average_nonneg fun x => by positivity) (mul_nonneg (Real.rpow_nonneg
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) hδ) _)
    (Real.rpow_nonneg (average_nonneg fun x => by positivity) _))

/-- Collecting two nonnegative constants into one: `X ≤ K₁ (a b) + K₂ (c d)` gives
`X ≤ (K₁ + K₂ + 1) a b + (K₁ + K₂ + 1) c d` when all factors are nonnegative. -/
private theorem le_add_add_one_mul {X K₁ K₂ a b c d : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (h : X ≤ K₁ * (a * b) + K₂ * (c * d)) :
    X ≤ (K₁ + K₂ + 1) * a * b + (K₁ + K₂ + 1) * c * d := by
  nlinarith [mul_nonneg ha hb, mul_nonneg hc hd, mul_nonneg hK₂ (mul_nonneg ha hb),
    mul_nonneg hK₁ (mul_nonneg hc hd)]

/-- **The frozen right-hand side, pointwise.** If `∑ᵢⱼ aᵢⱼ Xᵢⱼ = f`, `‖a - A‖ = θ ≤ 2Λ` and
`‖X‖ ≤ κ ‖(X τⱼ)ⱼ‖ + |f| / λ`, then
`|∑ᵢⱼ Aᵢⱼ Xᵢⱼ|^γ ≤ 2^(γ - 1) ((1 + 2 (n + 1) Λ / λ)^γ |f|^γ + ((n + 1) κ)^γ θ^γ ‖(X τⱼ)ⱼ‖^γ)`. -/
private theorem norm_contraction_rpow_le_of_columns {a A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {X : E →L[ℝ] E} {τ : Fin (n + 1) → E} {f lam Lam γ κ : ℝ} (hγ : 1 ≤ γ) (hlam : 0 < lam)
    (hLam : 0 ≤ Lam) (hκ : 0 ≤ κ) (hx : Matrix.contraction a X = f)
    (hθ : ‖matrixBilinearForm a - matrixBilinearForm A‖ ≤ 2 * Lam)
    (hD : ‖X‖ ≤ κ * ‖columnsL τ X‖ + ‖f‖ / lam) :
    ‖Matrix.contraction A X‖ ^ γ ≤ 2 ^ (γ - 1) * ((1 + (n + 1) * (2 * Lam) / lam) ^ γ * ‖f‖ ^ γ +
      ((n + 1) * κ) ^ γ * (‖matrixBilinearForm a - matrixBilinearForm A‖ ^ γ *
        ‖columnsL τ X‖ ^ γ)) := by
  set θ := ‖matrixBilinearForm a - matrixBilinearForm A‖
  have hθ0 : 0 ≤ θ := norm_nonneg (matrixBilinearForm a - matrixBilinearForm A)
  have hfr : |Matrix.contraction A X - f| ≤ (n + 1) * θ * ‖X‖ := by
    rw [← hx]
    exact_mod_cast
      Matrix.abs_contraction_sub_contraction_le_mul_norm_matrixBilinearForm_sub_mul_norm A a X
  have h1 : ‖Matrix.contraction A X‖ ≤ ‖f‖ + (n + 1) * θ * ‖X‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (Matrix.contraction A X) f]
  have h2 : (n + 1) * θ * ‖X‖ ≤ (n + 1) * θ * (κ * ‖columnsL τ X‖ + ‖f‖ / lam) :=
    mul_le_mul_of_nonneg_left hD (by positivity)
  have h3 : (n + 1) * θ * (‖f‖ / lam) ≤ (n + 1) * (2 * Lam) * (‖f‖ / lam) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ (by positivity)) (by positivity)
  have e1 : (1 + (n + 1) * (2 * Lam) / lam) * ‖f‖ = ‖f‖ + (n + 1) * (2 * Lam) * (‖f‖ / lam) := by
    field_simp
  have hle : ‖Matrix.contraction A X‖ ≤
      (1 + (n + 1) * (2 * Lam) / lam) * ‖f‖ + (n + 1) * κ * (θ * ‖columnsL τ X‖) := by
    nlinarith
  calc _ ≤ ((1 + (n + 1) * (2 * Lam) / lam) * ‖f‖ + (n + 1) * κ * (θ * ‖columnsL τ X‖)) ^ γ :=
        Real.rpow_le_rpow (norm_nonneg _) hle (zero_le_one.trans hγ)
    _ ≤ 2 ^ (γ - 1) * (((1 + (n + 1) * (2 * Lam) / lam) * ‖f‖) ^ γ +
          ((n + 1) * κ * (θ * ‖columnsL τ X‖)) ^ γ) :=
        Real.rpow_add_le_mul_rpow_add_rpow (by positivity) (by positivity) hγ
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (norm_nonneg _), Real.mul_rpow (by positivity)
          (by positivity), Real.mul_rpow hθ0 (norm_nonneg _)]

/-- **The frozen right-hand side in `L^γ`.** Let `u ∈ W^{2,s}(H)` solve `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` on `H`,
with `a` uniformly elliptic, let `g` be its tangential columns on `H` and `G = f` on `H`, and let
`S ⊆ H` have finite measure. If `A` is uniformly elliptic on a set containing `S` and
`⨍_S ‖a - A‖ ≤ δ`, then for Hölder conjugate exponents `q, q'` the frozen right-hand side satisfies

`⨍_S |∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu| ^ γ ≤ c (⨍_S |G| ^ γ + ((2Λ)^(γq' - 1) δ)^(1/q') (⨍_S ‖g‖^(γq))^(1/q))`

with `c = frozenConst n λ Λ γ`. -/
private theorem setAverage_norm_contraction_rpow_le_of_columns {s : ℝ≥0∞} [Fact (1 ≤ s)]
    {H : Opens E} (u : Wkp volume H s 2) {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {f G : E → ℝ} {g : E → V}
    {lam Lam γ q q' δ : ℝ} {w : E} {τ : Fin (n + 1) → E} {S T : Set E} (hγ : 1 ≤ γ)
    (ha : UniformlyEllipticOn H a lam Lam)
    (heq : ∀ᵐ x ∂volume.restrict H, ∑ i, ∑ j, a x i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        f x)
    (hw : ‖w‖ = 1)
    (hτ : ∀ j, τ j = EuclideanSpace.single j 1 - ⟪EuclideanSpace.single j 1, w⟫_ℝ • w)
    (hgH : ∀ x ∈ H, g x = columnsL τ (Wkp.iteratedGradient 1 u x)) (hGH : ∀ x ∈ H, G x = f x)
    (hSH : S ⊆ H) (hST : S ⊆ T) (hSm : MeasurableSet S) (hSf : volume S ≠ ⊤)
    (ham : AEStronglyMeasurable a (volume.restrict S))
    (hA : UniformlyEllipticOn T (fun _ => A) lam Lam) (hq : q.HolderConjugate q')
    (hg : MemLp g (ENNReal.ofReal (γ * q)) (volume.restrict S))
    (hG : MemLp G (ENNReal.ofReal γ) (volume.restrict S))
    (hδ : ⨍ x in S, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) :
    ⨍ x in S, ‖Matrix.contraction A (Wkp.iteratedGradient 1 u x)‖ ^ γ ≤
      frozenConst n lam Lam γ * ((⨍ x in S, ‖G x‖ ^ γ) +
        ((2 * Lam) ^ (γ * q' - 1) * δ) ^ q'⁻¹ * (⨍ x in S, ‖g x‖ ^ (γ * q)) ^ q⁻¹) := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hlam := ha.pos
  have hLam : 0 ≤ Lam := ha.pos.le.trans ha.le
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSf
  set c₁ : ℝ := (1 + (n + 1) * (2 * Lam) / lam) ^ γ
  set c₂ : ℝ := ((n + 1) * ((2 + 2 * (n + 1) * Lam / lam) * (n + 1))) ^ γ
  set θ : E → ℝ := fun x => ‖matrixBilinearForm (a x) - matrixBilinearForm A‖
  have hθ' : ∀ x, 0 ≤ θ x := fun x =>
    norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A)
  have hθm : AEStronglyMeasurable θ (volume.restrict S) :=
    aestronglyMeasurable_norm_matrixBilinearForm_sub ham A
  have hθ : ∀ᵐ x ∂volume.restrict S, 0 ≤ θ x ∧ θ x ≤ 2 * Lam :=
    (ae_restrict_mem hSm).mono fun x hx => ⟨hθ' x, hA.norm_matrixBilinearForm_sub_le_two_mul
      (hST hx) (ha.opNorm_matrixBilinearForm_le (hSH hx))⟩
  have hgγ : MemLp g (ENNReal.ofReal γ) (volume.restrict S) :=
    hg.mono_exponent (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hγ0.le hq.lt.le))
  have hgint : Integrable (fun x => ‖g x‖ ^ γ) (volume.restrict S) :=
    (memLp_ofReal_iff_integrable_norm_rpow hγ0 hgγ.aestronglyMeasurable).1 hgγ
  have hθg : Integrable (fun x => θ x ^ γ * ‖g x‖ ^ γ) (volume.restrict S) := by
    refine (hgint.const_mul ((2 * Lam) ^ γ)).mono'
      ((hθm.aemeasurable.pow_const γ).mul
        (hgγ.aestronglyMeasurable.norm.aemeasurable.pow_const γ)).aestronglyMeasurable ?_
    filter_upwards [hθ] with x hx
    rw [Real.norm_of_nonneg (by have := hx.1; positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.1 hx.2 hγ0.le) (by positivity)
  -- Pointwise, freeze the coefficients and recover `D²u` from `g` and `G = f`.
  have hpt : ∀ᵐ x ∂volume.restrict S,
      ‖Matrix.contraction A (Wkp.iteratedGradient 1 u x)‖ ^ γ ≤
        2 ^ (γ - 1) * (c₁ * ‖G x‖ ^ γ + c₂ * (θ x ^ γ * ‖g x‖ ^ γ)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSH heq,
      ae_restrict_of_ae_restrict_of_subset hSH (ae_norm_iteratedGradient_le u ha heq hw hτ),
      ae_restrict_mem hSm] with x hx hD hxS
    rw [hgH x (hSH hxS), hGH x (hSH hxS)]
    rw [← Matrix.contraction_apply] at hx
    exact norm_contraction_rpow_le_of_columns hγ hlam hLam (by positivity) hx
      (hA.norm_matrixBilinearForm_sub_le_two_mul (hST hxS)
        (ha.opNorm_matrixBilinearForm_le (hSH hxS))) hD
  -- Average, then Hölder's inequality for the coefficient term.
  have hstep := setAverage_le_mul_add_of_ae_le (k := 2 ^ (γ - 1))
    (((memLp_ofReal_iff_integrable_norm_rpow hγ0 hG.aestronglyMeasurable).1 hG).const_mul c₁)
    (hθg.const_mul c₂) (ae_of_all _ fun x => by positivity) hpt
  rw [average_const_mul, average_const_mul] at hstep
  have hHo : ⨍ x in S, θ x ^ γ * ‖g x‖ ^ γ ≤
      ((2 * Lam) ^ (γ * q' - 1) * δ) ^ q'⁻¹ * (⨍ x in S, ‖g x‖ ^ (γ * q)) ^ q⁻¹ := by
    refine (setAverage_rpow_mul_norm_rpow_le_of_ae_le hγ hq hθm hθ hg).trans ?_
    gcongr
    · exact Real.rpow_nonneg (average_nonneg fun x => by positivity) _
    · exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (average_nonneg hθ')
    · exact inv_nonneg.2 hq.symm.pos.le
  have hY : 0 ≤ ⨍ x in S, ‖G x‖ ^ γ := average_nonneg fun x => by positivity
  have hD : 0 ≤ ((2 * Lam) ^ (γ * q' - 1) * δ) ^ q'⁻¹ * (⨍ x in S, ‖g x‖ ^ (γ * q)) ^ q⁻¹ :=
    (average_nonneg fun x => by positivity).trans hHo
  have hc₁ : 0 ≤ c₁ := Real.rpow_nonneg (by positivity) _
  have hc₂ : 0 ≤ c₂ := Real.rpow_nonneg (by positivity) _
  have h2 : 0 ≤ (2 : ℝ) ^ (γ - 1) := by positivity
  refine hstep.trans ?_
  have := mul_le_mul_of_nonneg_left hHo hc₂
  rw [show frozenConst n lam Lam γ = 2 ^ (γ - 1) * (c₁ + c₂) from rfl]
  nlinarith [mul_nonneg h2 (mul_nonneg hc₂ hY), mul_nonneg h2 (mul_nonneg hc₁ hD)]

/-- **The average of the Hessian is symmetric**: `⟪(⨍_S D²u) v, w⟫ = ⟪(⨍_S D²u) w, v⟫` on every
`S ⊆ H` on which `D²u` is integrable. -/
private theorem inner_setAverage_iteratedGradient_apply_comm {s : ℝ≥0∞} [Fact (1 ≤ s)]
    {H : Opens E} (u : Wkp volume H s 2) {S : Set E} (hSH : S ⊆ H)
    (hint : IntegrableOn (Wkp.iteratedGradient 1 u : E → E →L[ℝ] E) S) (v w : E) :
    ⟪(⨍ x in S, Wkp.iteratedGradient 1 u x) v, w⟫_ℝ =
      ⟪(⨍ x in S, Wkp.iteratedGradient 1 u x) w, v⟫_ℝ := by
  have e1 := ((innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ E v)).average_comp_comm hint
  have e2 := ((innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ E w)).average_comp_comm hint
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply] at e1 e2
  calc _ = ⟪w, (⨍ x in S, Wkp.iteratedGradient 1 u x) v⟫_ℝ := real_inner_comm _ _
    _ = ⨍ x in S, ⟪w, Wkp.iteratedGradient 1 u x v⟫_ℝ := e1.symm
    _ = ⨍ x in S, ⟪v, Wkp.iteratedGradient 1 u x w⟫_ℝ := by
        refine average_congr ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hSH
          (Wkp.inner_iteratedGradient_one_apply_ae_eq u v w)] with x hx
        rw [real_inner_comm, hx, real_inner_comm]
    _ = ⟪v, (⨍ x in S, Wkp.iteratedGradient 1 u x) w⟫_ℝ := e2
    _ = _ := real_inner_comm _ _

/-- The average of the tangential columns over `S ⊆ H` is the field of columns of the average of
the Hessian. -/
private theorem setAverage_columns_eq {s : ℝ≥0∞} [Fact (1 ≤ s)] {H : Opens E}
    (u : Wkp volume H s 2) {g : E → V} {τ : Fin (n + 1) → E}
    (hgH : ∀ x ∈ H, g x = columnsL τ (Wkp.iteratedGradient 1 u x)) {S : Set E} (hSH : S ⊆ H)
    (hSm : MeasurableSet S) (hint : IntegrableOn (Wkp.iteratedGradient 1 u : E → E →L[ℝ] E) S) :
    ⨍ y in S, g y = columnsL τ (⨍ y in S, Wkp.iteratedGradient 1 u y) := by
  rw [← (columnsL τ).average_comp_comm hint]
  exact setAverage_congr_fun hSm (ae_of_all _ fun x hx => hgH x (hSH hx))

/-- The tangential columns lie in `L^γ` on `S ⊆ H` when the Hessian does. -/
private theorem memLp_columns {s : ℝ≥0∞} [Fact (1 ≤ s)] {H : Opens E} (u : Wkp volume H s 2)
    {g : E → V} {τ : Fin (n + 1) → E}
    (hgH : ∀ x ∈ H, g x = columnsL τ (Wkp.iteratedGradient 1 u x)) {S : Set E} (hSH : S ⊆ H)
    (hSm : MeasurableSet S) {q : ℝ≥0∞}
    (hX : MemLp (Wkp.iteratedGradient 1 u : E → E →L[ℝ] E) q (volume.restrict S)) :
    MemLp g q (volume.restrict S) :=
  ((columnsL τ).comp_memLp' hX).ae_eq
    ((ae_restrict_mem hSm).mono fun x hx => (hgH x (hSH hx)).symm)

/-- **The deviation of the Hessian from its average.** On `S ⊆ H` of finite measure, with `A`
elliptic, the deviation of `D²u` from its average over `S` is controlled by the oscillation of the
tangential columns and by the size of the frozen right-hand side:
`⨍_S ‖D²u - (D²u)_S‖^γ ≤ 2^(γ - 1) (κ^γ ⨍_S ‖g - g_S‖^γ + λ^(-γ) 2^γ ⨍_S |∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu|^γ)`
with `κ = (2 + 2 (n + 1) Λ / λ) (n + 1)`. -/
private theorem setAverage_norm_iteratedGradient_sub_setAverage_rpow_le {s : ℝ≥0∞}
    [Fact (1 ≤ s)] {H : Opens E} (u : Wkp volume H s 2) {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {g : E → V} {lam Lam γ : ℝ} {w : E} {τ : Fin (n + 1) → E} {S : Set E} (hγ : 1 ≤ γ)
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hAΛ : ‖matrixBilinearForm A‖ ≤ Lam)
    (hAw : lam ≤ matrixBilinearForm A w w) (hw : ‖w‖ = 1)
    (hτ : ∀ j, τ j = EuclideanSpace.single j 1 - ⟪EuclideanSpace.single j 1, w⟫_ℝ • w)
    (hgH : ∀ x ∈ H, g x = columnsL τ (Wkp.iteratedGradient 1 u x)) (hSH : S ⊆ H)
    (hSm : MeasurableSet S) (hSf : volume S ≠ ⊤)
    (hX : MemLp (Wkp.iteratedGradient 1 u : E → E →L[ℝ] E) (ENNReal.ofReal γ)
      (volume.restrict S)) :
    ⨍ x in S, ‖Wkp.iteratedGradient 1 u x - ⨍ y in S, Wkp.iteratedGradient 1 u y‖ ^ γ ≤
      2 ^ (γ - 1) * (((2 + 2 * (n + 1) * Lam / lam) * (n + 1)) ^ γ *
        (⨍ x in S, ‖g x - ⨍ y in S, g y‖ ^ γ) + lam⁻¹ ^ γ *
          (2 ^ γ * ⨍ x in S, ‖Matrix.contraction A (Wkp.iteratedGradient 1 u x)‖ ^ γ)) := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSf
  have hXint : IntegrableOn (Wkp.iteratedGradient 1 u : E → E →L[ℝ] E) S :=
    hX.integrable (ENNReal.one_le_ofReal.2 hγ)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (2 + 2 * (n + 1) * Lam / lam) * (n + 1) := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := hκ ▸ by positivity
  rw [← hκ]
  have hgS := setAverage_columns_eq u hgH hSH hSm hXint
  have hFS : ⨍ y in S, Matrix.contraction A (Wkp.iteratedGradient 1 u y) =
      Matrix.contraction A (⨍ y in S, Wkp.iteratedGradient 1 u y) :=
    (Matrix.contraction A).average_comp_comm hXint
  have hF : MemLp (fun x => Matrix.contraction A (Wkp.iteratedGradient 1 u x)) (ENNReal.ofReal γ)
      (volume.restrict S) :=
    (Matrix.contraction A).comp_memLp' hX
  -- Pointwise, `‖D²u - M‖ ≤ κ ‖g - g_S‖ + |F - F_S| / λ` for the frozen right-hand side `F`.
  have hpt : ∀ᵐ x ∂volume.restrict S,
      ‖Wkp.iteratedGradient 1 u x - ⨍ y in S, Wkp.iteratedGradient 1 u y‖ ^ γ ≤
        2 ^ (γ - 1) * (κ ^ γ * ‖g x - ⨍ y in S, g y‖ ^ γ + lam⁻¹ ^ γ *
          ‖Matrix.contraction A (Wkp.iteratedGradient 1 u x) -
            ⨍ y in S, Matrix.contraction A (Wkp.iteratedGradient 1 u y)‖ ^ γ) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSH
      (ae_all_iff.2 fun j => Wkp.inner_iteratedGradient_one_apply_ae_eq u w (τ j)),
      ae_restrict_mem hSm] with x hxs hx
    have key := norm_le_mul_norm_columnsL_add hlam hAΛ hw hAw hτ
      (Wkp.iteratedGradient 1 u x - ⨍ y in S, Wkp.iteratedGradient 1 u y) fun j => by
        simp only [sub_apply, inner_sub_left]
        rw [hxs j, inner_setAverage_iteratedGradient_apply_comm u hSH hXint w (τ j)]
    rw [map_sub, map_sub, ← hgH x (hSH hx), ← hgS, ← hFS, ← hκ, ← Real.norm_eq_abs,
      div_eq_inv_mul] at key
    calc _ ≤ _ := Real.rpow_le_rpow (norm_nonneg _) key hγ0.le
      _ ≤ _ := Real.rpow_add_le_mul_rpow_add_rpow (by positivity) (by positivity) hγ
      _ = _ := by
          rw [Real.mul_rpow hκ0 (norm_nonneg _), Real.mul_rpow (inv_nonneg.2 hlam.le)
            (norm_nonneg _)]
  have hg := memLp_columns u hgH hSH hSm hX
  have hXMavg := setAverage_le_mul_add_of_ae_le
    ((hg.integrableOn_norm_sub_rpow_of_subset hγ0 le_rfl subset_rfl hSf _).const_mul (κ ^ γ))
    ((hF.integrableOn_norm_sub_rpow_of_subset hγ0 le_rfl subset_rfl hSf _).const_mul
      (lam⁻¹ ^ γ)) (ae_of_all _ fun x => by positivity) hpt
  rw [average_const_mul, average_const_mul] at hXMavg
  -- The oscillation of the frozen right-hand side is at most `2^γ` times its size.
  have hFosc := setAverage_norm_sub_setAverage_rpow_le ((Matrix.contraction A).integrable_comp
    hXint) hγ (c := 0) (hF.integrableOn_norm_sub_rpow_of_subset hγ0 le_rfl subset_rfl hSf 0)
  simp only [sub_zero] at hFosc
  refine hXMavg.trans ?_
  gcongr

/-- **The columns oscillate at most `2 (n + 1)` times as much as the Hessian**, in `L^γ` on a set
`S ⊆ H` of finite measure on which `D²u` lies in `L^γ`. -/
private theorem setAverage_norm_columns_sub_setAverage_rpow_le {s : ℝ≥0∞} [Fact (1 ≤ s)]
    {H : Opens E} (u : Wkp volume H s 2) {g : E → V} {τ : Fin (n + 1) → E}
    (hτ2 : ∀ j, ‖τ j‖ ≤ 2) {γ : ℝ} (hγ : 1 ≤ γ)
    (hgH : ∀ x ∈ H, g x = columnsL τ (Wkp.iteratedGradient 1 u x)) {S : Set E} (hSH : S ⊆ H)
    (hSm : MeasurableSet S) (hSf : volume S ≠ ⊤)
    (hX : MemLp (Wkp.iteratedGradient 1 u : E → E →L[ℝ] E) (ENNReal.ofReal γ)
      (volume.restrict S)) :
    ⨍ x in S, ‖g x - ⨍ y in S, g y‖ ^ γ ≤ (2 * (n + 1)) ^ γ *
      ⨍ x in S, ‖Wkp.iteratedGradient 1 u x - ⨍ y in S, Wkp.iteratedGradient 1 u y‖ ^ γ := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSf
  have hgS := setAverage_columns_eq u hgH hSH hSm (hX.integrable (ENNReal.one_le_ofReal.2 hγ))
  rw [← average_const_mul]
  refine average_mono_ae ((memLp_columns u hgH hSH hSm hX).integrableOn_norm_sub_rpow_of_subset
    hγ0 le_rfl subset_rfl hSf _) ((hX.integrableOn_norm_sub_rpow_of_subset hγ0 le_rfl subset_rfl
      hSf _).const_mul _) ?_
  filter_upwards [ae_restrict_mem hSm] with x hx
  rw [hgS, hgH x (hSH hx), ← map_sub, ← Real.mul_rpow (by positivity) (norm_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_columnsL_le hτ2 _) hγ0.le

/-- **The size of the Hessian, from its columns and the equation**, in `L^γ` on `S ⊆ H`:
`⨍_S ‖D²u‖^γ ≤ 2^(γ - 1) (κ^γ ⨍_S ‖g‖^γ + λ^(-γ) ⨍_S |G|^γ)` with
`κ = (2 + 2 (n + 1) Λ / λ) (n + 1)`, where `G = f` on `H`. -/
private theorem setAverage_norm_iteratedGradient_rpow_le {s : ℝ≥0∞} [Fact (1 ≤ s)]
    {H : Opens E} (u : Wkp volume H s 2) {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {f G : E → ℝ} {g : E → V} {lam Lam γ : ℝ} {w : E} {τ : Fin (n + 1) → E} {S : Set E}
    (hγ : 1 ≤ γ) (ha : UniformlyEllipticOn H a lam Lam)
    (heq : ∀ᵐ x ∂volume.restrict H, ∑ i, ∑ j, a x i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        f x)
    (hw : ‖w‖ = 1)
    (hτ : ∀ j, τ j = EuclideanSpace.single j 1 - ⟪EuclideanSpace.single j 1, w⟫_ℝ • w)
    (hgH : ∀ x ∈ H, g x = columnsL τ (Wkp.iteratedGradient 1 u x)) (hGH : ∀ x ∈ H, G x = f x)
    (hSH : S ⊆ H) (hSm : MeasurableSet S) (hSf : volume S ≠ ⊤)
    (hg : MemLp g (ENNReal.ofReal γ) (volume.restrict S))
    (hG : MemLp G (ENNReal.ofReal γ) (volume.restrict S)) :
    ⨍ x in S, ‖Wkp.iteratedGradient 1 u x‖ ^ γ ≤
      2 ^ (γ - 1) * (((2 + 2 * (n + 1) * Lam / lam) * (n + 1)) ^ γ * (⨍ x in S, ‖g x‖ ^ γ) +
        lam⁻¹ ^ γ * ⨍ x in S, ‖G x‖ ^ γ) := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hlam := ha.pos
  have hLam : 0 ≤ Lam := ha.pos.le.trans ha.le
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (2 + 2 * (n + 1) * Lam / lam) * (n + 1) := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := hκ ▸ by positivity
  rw [← hκ]
  have h := setAverage_le_mul_add_of_ae_le (k := 2 ^ (γ - 1))
    ((hg.integrableOn_norm_rpow_of_subset hγ0 le_rfl subset_rfl hSf).const_mul (κ ^ γ))
    ((hG.integrableOn_norm_rpow_of_subset hγ0 le_rfl subset_rfl hSf).const_mul (lam⁻¹ ^ γ))
    (ae_of_all _ fun x => by positivity) (f := fun x => ‖Wkp.iteratedGradient 1 u x‖ ^ γ) (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hSH
        (ae_norm_iteratedGradient_le u ha heq hw hτ), ae_restrict_mem hSm] with x hD hx
      rw [← hκ, ← hgH x (hSH hx), ← hGH x (hSH hx), div_eq_inv_mul ‖G x‖] at hD
      calc _ ≤ _ := Real.rpow_le_rpow (norm_nonneg _) hD hγ0.le
        _ ≤ _ := Real.rpow_add_le_mul_rpow_add_rpow (by positivity) (by positivity) hγ
        _ = _ := by
            rw [Real.mul_rpow hκ0 (norm_nonneg _),
              Real.mul_rpow (inv_nonneg.2 hlam.le) (norm_nonneg _)])
  rwa [average_const_mul, average_const_mul] at h

/-- **The column estimates add up**: on `S ⊆ H` of finite measure, for `P = (tⱼ ν)ⱼ`,
`⨍_S ‖g - P‖^γ ≤ (n + 1)^(γ - 1) ∑ⱼ ⨍_S ‖D²u τⱼ - tⱼ ν‖^γ`. -/
private theorem setAverage_norm_sub_rpow_le_sum {s : ℝ≥0∞} [Fact (1 ≤ s)] {H : Opens E}
    (u : Wkp volume H s 2) {g : E → V} {τ : Fin (n + 1) → E} (ν : E) (t : Fin (n + 1) → ℝ)
    {γ : ℝ} (hγ : 1 ≤ γ) (hgH : ∀ x ∈ H, g x = columnsL τ (Wkp.iteratedGradient 1 u x))
    {S : Set E} (hSH : S ⊆ H) (hSm : MeasurableSet S) (hSf : volume S ≠ ⊤)
    (hX : MemLp (Wkp.iteratedGradient 1 u : E → E →L[ℝ] E) (ENNReal.ofReal γ)
      (volume.restrict S)) :
    ⨍ x in S, ‖g x - WithLp.toLp 2 fun j => t j • ν‖ ^ γ ≤
      (n + 1 : ℝ) ^ (γ - 1) * ∑ j, ⨍ x in S, ‖Wkp.iteratedGradient 1 u x (τ j) - t j • ν‖ ^ γ := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hcolint (j : Fin (n + 1)) : IntegrableOn
      (fun x => ‖Wkp.iteratedGradient 1 u x (τ j) - t j • ν‖ ^ γ) S := by
    have hc := (ContinuousLinearMap.apply ℝ E (τ j)).comp_memLp' hX
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
      hc.integrableOn_norm_sub_rpow_of_subset hγ0 le_rfl subset_rfl hSf (t j • ν)
  have e : ⨍ x in S, ∑ j, ‖Wkp.iteratedGradient 1 u x (τ j) - t j • ν‖ ^ γ =
      ∑ j, ⨍ x in S, ‖Wkp.iteratedGradient 1 u x (τ j) - t j • ν‖ ^ γ := by
    simp only [average_eq, integral_finsetSum _ fun j _ => hcolint j, Finset.smul_sum]
  rw [← e, ← average_const_mul]
  refine average_mono_ae ((memLp_columns u hgH hSH hSm hX).integrableOn_norm_sub_rpow_of_subset
    hγ0 le_rfl subset_rfl hSf _) ((integrable_finsetSum _ fun j _ => hcolint j).const_mul _) ?_
  filter_upwards [ae_restrict_mem hSm] with x hx
  have hle : ‖g x - WithLp.toLp 2 fun j => t j • ν‖ ≤
      ∑ j, ‖Wkp.iteratedGradient 1 u x (τ j) - t j • ν‖ := by
    refine (norm_le_sum_norm_apply _).trans_eq ?_
    simp [hgH x (hSH hx), columnsL_apply]
  have hpow := Real.rpow_sum_le_const_mul_sum_rpow (s := Finset.univ)
    (f := fun j => ‖Wkp.iteratedGradient 1 u x (τ j) - t j • ν‖) hγ
  simp only [abs_norm, Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hpow
  exact (Real.rpow_le_rpow (norm_nonneg _) hle hγ0.le).trans hpow

/-- The arithmetic of the interior step: the chain of estimates collapses into a decaying term in
the oscillation `O_g` of the columns and a forcing term `Φ`, using `r^γ ≤ R`. -/
private theorem interior_arith {L Q Pd W Hm Xm Og Fγ Φ rγ R c₀ a b O κ l Cb cF : ℝ}
    (hc₀ : 0 ≤ c₀) (ha : 0 ≤ a) (hb : 0 ≤ b) (hO : 0 ≤ O) (hl : 0 ≤ l) (hCb : 0 ≤ Cb)
    (hcF : 0 ≤ cF) (hrγ : 0 ≤ rγ) (hrR : rγ ≤ R) (hΦ : 0 ≤ Φ)
    (h1 : L ≤ c₀ * Q) (h2 : Q ≤ a * (b * (Pd + R * W))) (h3 : Pd ≤ O * rγ * Hm)
    (h4 : Hm ≤ b * (Xm + W)) (h5 : Xm ≤ b * (κ * Og + l * (a * Fγ))) (h7 : W ≤ Cb * Fγ)
    (h8 : Fγ ≤ cF * Φ) :
    L ≤ c₀ * a * b * O * b * b * κ * (rγ * Og) +
      c₀ * a * b * (O * b * (b * l * a + Cb) + Cb) * cF * (R * Φ) := by
  have hW : W ≤ Cb * (cF * Φ) := h7.trans (mul_le_mul_of_nonneg_left h8 hCb)
  have hXm : Xm ≤ b * (κ * Og + l * (a * (cF * Φ))) := h5.trans (by gcongr)
  have hHm : Hm ≤ b * (b * (κ * Og + l * (a * (cF * Φ))) + Cb * (cF * Φ)) :=
    h4.trans (by gcongr)
  have hPd : Pd ≤ O * rγ * (b * (b * (κ * Og + l * (a * (cF * Φ))) + Cb * (cF * Φ))) :=
    h3.trans (by gcongr)
  have hR : 0 ≤ R := hrγ.trans hrR
  have hQ : Q ≤ a * (b * (O * rγ * (b * (b * (κ * Og + l * (a * (cF * Φ))) + Cb * (cF * Φ))) +
      R * (Cb * (cF * Φ)))) :=
    h2.trans (by gcongr)
  have hmid : c₀ * a * b * O * b * (b * l * a + Cb) * cF * Φ * rγ ≤
      c₀ * a * b * O * b * (b * l * a + Cb) * cF * Φ * R :=
    mul_le_mul_of_nonneg_left hrR (by positivity)
  have hL := h1.trans (mul_le_mul_of_nonneg_left hQ hc₀)
  nlinarith [hL, hmid]

/-- **The interior step.** On a ball `B(c, t) ⊆ H`, the mean oscillation in `L^γ` of the
tangential columns `g` of `D²u` decays, in the form the boundary sharp function method consumes,
with a field `G` agreeing with `f` on `H` and the coefficients frozen at a uniformly elliptic
matrix `A` of mean deviation at most `δ` from `a` on `B(c, t)`. -/
private theorem exists_interior_step {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) {γ : ℝ} (hγ : 1 < γ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {s : ℝ≥0∞} [Fact (1 ≤ s)] {H : Opens E} {u : Wkp volume H s 2}
      {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {f G : E → ℝ} {g : E → V} {w : E} {τ : Fin (n + 1) → E} {p : ℝ≥0∞} {c : E}
      {ρ t δ q q' : ℝ},
      ENNReal.ofReal γ ≤ s → UniformlyEllipticOn H a lam Lam →
      AEStronglyMeasurable a (volume.restrict H) →
      (∀ᵐ x ∂volume.restrict H, ∑ i, ∑ j, a x i j *
        ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
          f x) →
      ‖w‖ = 1 → (∀ j, τ j = EuclideanSpace.single j 1 - ⟪EuclideanSpace.single j 1, w⟫_ℝ • w) →
      (∀ j, ‖τ j‖ ≤ 2) → (∀ x ∈ H, g x = columnsL τ (Wkp.iteratedGradient 1 u x)) →
      (∀ x ∈ H, G x = f x) → MemLp g p volume → MemLp G p volume →
      q.HolderConjugate q' → ENNReal.ofReal (γ * q) ≤ p → 0 < ρ → ρ ≤ t → ball c t ⊆ H →
      UniformlyEllipticOn (ball c t) (fun _ => A) lam Lam →
      ⨍ x in ball c t, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ →
      ⨍ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ γ ≤
        C * (ρ / t) ^ γ * (⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y‖ ^ γ) +
          C * (t / ρ) ^ (n + 1) * ((⨍ x in ball c t, ‖G x‖ ^ γ) +
            ((2 * Lam) ^ (γ * q' - 1) * δ) ^ q'⁻¹ * (⨍ x in ball c t, ‖g x‖ ^ (γ * q)) ^ q⁻¹) := by
  -- For `Λ < 0` no matrix is uniformly elliptic with constants `λ, Λ`.
  rcases lt_or_ge Lam 0 with hLam | hLam
  · exact ⟨1, one_pos, fun _ ha => absurd (ha.pos.le.trans ha.le) hLam.not_ge⟩
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have : Fact (1 ≤ ENNReal.ofReal γ) := ⟨ENNReal.one_le_ofReal.2 hγ.le⟩
  -- The constant of the `W^{2,γ}` estimate on balls and that of the decay of the Hessian.
  obtain ⟨Cb, hCb0, hCb⟩ :=
    exists_forall_exists_sum_mul_inner_iteratedGradient_eq_and_norm_le_of_ball (n := n)
      (ENNReal.one_lt_ofReal.2 hγ) ENNReal.ofReal_ne_top hlam Lam
  obtain ⟨O, hO⟩ : ∃ O : ℝ,
      O = 2 ^ (3 * (n + 1) + 4) * (((n + 1 : ℕ) : ℝ) + 1) * √(Lam / lam) ^ (n + 1 + 1) :=
    ⟨_, rfl⟩
  have hO0 : 0 ≤ O := hO ▸ by positivity
  set K₁ : ℝ := (2 * (n + 1)) ^ γ * 2 ^ γ * 2 ^ (γ - 1) * O ^ γ * 2 ^ (γ - 1) * 2 ^ (γ - 1) *
    ((2 + 2 * (n + 1) * Lam / lam) * (n + 1)) ^ γ
  set K₂ : ℝ := (2 * (n + 1)) ^ γ * 2 ^ γ * 2 ^ (γ - 1) *
    (O ^ γ * 2 ^ (γ - 1) * (2 ^ (γ - 1) * lam⁻¹ ^ γ * 2 ^ γ + Cb ^ γ) + Cb ^ γ) *
      frozenConst n lam Lam γ
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := mul_nonneg (by positivity) (frozenConst_nonneg n hlam hLam γ)
  refine ⟨K₁ + K₂ + 1, by positivity, ?_⟩
  intro s _ H u a A f G g w τ p c ρ t δ q q' hγs ha ham heq hw hτ hτ2 hgH hGH hgp hGp hq hqp hρ
    hρt hball hA hδ
  have ht : 0 < t := hρ.trans_le hρt
  have hct : c ∈ ball c t := mem_ball_self ht
  have hAΛ : ‖matrixBilinearForm A‖ ≤ Lam := hA.opNorm_matrixBilinearForm_le hct
  have : IsFiniteMeasure (volume.restrict (ball c t)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hρt' : ball c ρ ⊆ ball c t := ball_subset_ball hρt
  have hγp : ENNReal.ofReal γ ≤ p :=
    (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hγ0.le hq.lt.le)).trans hqp
  have hX : MemLp (Wkp.iteratedGradient 1 u : E → E →L[ℝ] E) (ENNReal.ofReal γ)
      (volume.restrict (ball c t)) :=
    ((Lp.memLp (Wkp.iteratedGradient 1 u)).mono_measure
      (Measure.restrict_mono hball le_rfl)).mono_exponent hγs
  -- Split `D²u = D²h + D²v` on `B_t`, with `h` homogeneous and `v` the frozen Dirichlet solution.
  obtain ⟨h, v, hsplit, heqh, hv⟩ :=
    exists_iteratedGradient_ae_eq_add hCb0 hγ hCb hγs u (hA.lower_bound hct) hAΛ c ht hball
  set M := ⨍ y in ball c t, Wkp.iteratedGradient 1 u y
  -- The deviation of `D²u` from its average `M`, then that of `D²h`.
  have hXM := setAverage_norm_iteratedGradient_sub_setAverage_rpow_le u hγ.le hlam hLam hAΛ
    (hA.le_matrixBilinearForm_of_norm_eq_one hct hw) hw hτ hgH hball measurableSet_ball
    measure_ball_lt_top.ne hX
  obtain ⟨-, hhM⟩ := setAverage_norm_sub_setAverage_rpow_le_of_ae_eq_add hγ.le ht le_rfl
    (H := fun x => Wkp.iteratedGradient 1 u x - M) (Hh := fun x => Wkp.iteratedGradient 1 h x - M)
    (Hw := fun x => Wkp.iteratedGradient 1 v x) (hX.sub (memLp_const M))
    ((Lp.memLp (Wkp.iteratedGradient 1 h)).sub (memLp_const M))
    (Lp.memLp (Wkp.iteratedGradient 1 v)) (hsplit.mono fun x hx => by simp only [hx]; abel)
  -- The mean oscillation of `D²h` decays, measured from `M`.
  have hdec := setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_of_sum_mul_inner_eq_zero
    (ι := Fin (n + 1)) (Lam := Lam) hlam (hA.lower_bound hct)
    (fun ξ => (toQuadraticForm'_le_norm_matrixBilinearForm_mul_sq A ξ).trans (by gcongr))
    h subset_rfl heqh hγ.le
    ((Lp.memLp (Wkp.iteratedGradient 1 h)).integrableOn_norm_sub_rpow_of_subset hγ0 le_rfl
      subset_rfl measure_ball_lt_top.ne M) hρ.le hρt
  simp only [Fintype.card_fin] at hdec
  rw [← hO, Real.mul_rpow hO0 (div_nonneg hρ.le ht.le)] at hdec
  -- The oscillation of `D²u` on `B_ρ`, from the splitting, and that of the columns.
  obtain ⟨hT1, -⟩ := setAverage_norm_sub_setAverage_rpow_le_of_ae_eq_add hγ.le hρ hρt hX
    (Lp.memLp _) (Lp.memLp _) hsplit
  rw [finrank_euclideanSpace_fin] at hT1
  have hcol := setAverage_norm_columns_sub_setAverage_rpow_le u hτ2 hγ.le hgH (hρt'.trans hball)
    measurableSet_ball measure_ball_lt_top.ne (hX.mono_measure (Measure.restrict_mono hρt' le_rfl))
  -- The frozen right-hand side.
  have hFr := setAverage_norm_contraction_rpow_le_of_columns u hγ.le ha heq hw hτ hgH hGH hball
    subset_rfl measurableSet_ball measure_ball_lt_top.ne (ham.mono_set hball) hA hq
    ((hgp.restrict _).mono_exponent hqp) ((hGp.restrict _).mono_exponent hγp) hδ
  have hrγ : (ρ / t) ^ γ ≤ 1 :=
    Real.rpow_le_one (div_nonneg hρ.le ht.le) ((div_le_one ht).2 hρt) hγ0.le
  have hR : 1 ≤ (t / ρ) ^ (n + 1) := one_le_pow₀ ((one_le_div hρ).2 hρt)
  have hΦ := forcing_nonneg (S := ball c t) (G := G) (g := g) (γ := γ) (q := q) (q' := q') hLam
    ((average_nonneg fun x =>
      norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A)).trans hδ)
  exact le_add_add_one_mul hK₁ hK₂ (Real.rpow_nonneg (div_nonneg hρ.le ht.le) _)
    (average_nonneg fun x => by positivity) (by positivity) hΦ
    (interior_arith (Real.rpow_nonneg (by positivity) _) (by positivity) (by positivity)
      (Real.rpow_nonneg hO0 _) (Real.rpow_nonneg (inv_nonneg.2 hlam.le) _)
      (Real.rpow_nonneg hCb0 _) (frozenConst_nonneg n hlam hLam γ)
      (Real.rpow_nonneg (div_nonneg hρ.le ht.le) _) (hrγ.trans hR) hΦ hcol hT1 hdec hhM hXM hv hFr)

/-- The arithmetic of the boundary step: with `r^γ ≤ R` and `Y ≤ Φ`, the estimate in terms of
`X_r = ⨍ ‖D²u‖^γ` and `F_r = ⨍ |F|^γ` becomes one in terms of `⨍ ‖g‖^γ` and `Φ`. -/
private theorem boundary_arith {L B₀ Xr Fr Gg Y Φ rγ R b κ l cF : ℝ} (hB₀ : 0 ≤ B₀)
    (hb : 0 ≤ b) (hl : 0 ≤ l) (hrγ : 0 ≤ rγ) (hrR : rγ ≤ R)
    (h0 : L ≤ B₀ * (rγ * Xr + R * Fr)) (hX : Xr ≤ b * (κ * Gg + l * Y)) (hF : Fr ≤ cF * Φ)
    (hY : Y ≤ Φ) (hY0 : 0 ≤ Y) :
    L ≤ B₀ * b * κ * (rγ * Gg) + B₀ * (b * l + cF) * (R * Φ) := by
  have hR : 0 ≤ R := hrγ.trans hrR
  have h1 : rγ * Xr ≤ rγ * (b * (κ * Gg + l * Y)) := mul_le_mul_of_nonneg_left hX hrγ
  have h2 : rγ * (b * (l * Y)) ≤ R * (b * (l * Φ)) :=
    mul_le_mul hrR (by gcongr) (by positivity) hR
  have h3 : R * Fr ≤ R * (cF * Φ) := mul_le_mul_of_nonneg_left hF hR
  have h4 : rγ * Xr + R * Fr ≤ rγ * (b * (κ * Gg)) + R * (b * (l * Φ)) + R * (cF * Φ) := by
    nlinarith
  calc L ≤ B₀ * (rγ * (b * (κ * Gg)) + R * (b * (l * Φ)) + R * (cF * Φ)) :=
        h0.trans (mul_le_mul_of_nonneg_left h4 hB₀)
    _ = _ := by ring

/-- Summing the column estimates: if `Bⱼ ≤ C x ‖τⱼ‖^γ X + C y ‖τⱼ‖^γ F` with `‖τⱼ‖ ≤ 2` and
`x X + y F ≥ 0`, then `∑ⱼ Bⱼ ≤ (n + 1) (C 2^γ (x X + y F))`. -/
private theorem sum_le_of_le_mul_rpow {τ : Fin (n + 1) → E} {B : Fin (n + 1) → ℝ}
    {C γ x X y F : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) (hτ2 : ∀ j, ‖τ j‖ ≤ 2) (hS : 0 ≤ x * X + y * F)
    (hB : ∀ j, B j ≤ C * x * ‖τ j‖ ^ γ * X + C * y * ‖τ j‖ ^ γ * F) :
    ∑ j, B j ≤ (n + 1) * (C * 2 ^ γ * (x * X + y * F)) := by
  calc ∑ j, B j ≤ ∑ _j : Fin (n + 1), C * 2 ^ γ * (x * X + y * F) :=
        Finset.sum_le_sum fun j _ => (hB j).trans (by
          have hτγ : ‖τ j‖ ^ γ ≤ 2 ^ γ := Real.rpow_le_rpow (norm_nonneg _) (hτ2 j) hγ.le
          calc _ = C * ‖τ j‖ ^ γ * (x * X + y * F) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτγ hC) hS)
    _ = _ := by simp

/-- **The boundary step.** On a half-ball `B(z, ρ) ∩ H` centred on the boundary hyperplane, the
mean oscillation in `L^γ` of the tangential columns `g` of `D²u`, measured from a field `P` whose
components are multiples of `ν`, decays in the form the boundary sharp function method consumes.
The reflection `R` in `ν^⊥`, applied to each component, sends `P` to `-P`. -/
private theorem exists_boundary_step {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) {γ : ℝ} (hγ : 1 < γ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {s : ℝ≥0∞} [Fact (1 ≤ s)] {H : Opens E} {u : Wkp volume H s 2}
      {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {f G : E → ℝ} {g : E → V} {w ν : E} {τ : Fin (n + 1) → E} {c₀ : ℝ} {p : ℝ≥0∞} {z : E}
      {ρ r δ q q' : ℝ},
      s ≠ ⊤ → ENNReal.ofReal γ ≤ s → UniformlyEllipticOn H a lam Lam →
      AEStronglyMeasurable a (volume.restrict H) →
      (∀ᵐ x ∂volume.restrict H, ∑ i, ∑ j, a x i j *
        ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
          f x) →
      ‖w‖ = 1 → (∀ j, τ j = EuclideanSpace.single j 1 - ⟪EuclideanSpace.single j 1, w⟫_ℝ • w) →
      (∀ j, ‖τ j‖ ≤ 2) → (∀ j, ⟪τ j, ν⟫_ℝ = 0) → ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      Wkp.firstOrder 1 u ∈ w1p0Submodule volume H s →
      (∀ x ∈ H, g x = columnsL τ (Wkp.iteratedGradient 1 u x)) → (∀ x ∈ H, G x = f x) →
      MemLp g p volume → MemLp G p volume → q.HolderConjugate q' →
      ENNReal.ofReal (γ * q) ≤ p → ⟪z, ν⟫_ℝ = c₀ → 0 < ρ → ρ ≤ r →
      UniformlyEllipticOn (ball z r) (fun _ => A) lam Lam →
      ⨍ x in ball z r ∩ H, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ →
      ∃ P : V, LinearIsometryEquiv.piLpCongrRight 2 (fun _ => (ℝ ∙ ν)ᗮ.reflection) P = -P ∧
        ⨍ x in ball z ρ ∩ H, ‖g x - P‖ ^ γ ≤
          C * (ρ / r) ^ γ * (⨍ x in ball z r ∩ H, ‖g x‖ ^ γ) +
            C * (r / ρ) ^ (n + 1) * ((⨍ x in ball z r ∩ H, ‖G x‖ ^ γ) +
              ((2 * Lam) ^ (γ * q' - 1) * δ) ^ q'⁻¹ *
                (⨍ x in ball z r ∩ H, ‖g x‖ ^ (γ * q)) ^ q⁻¹) := by
  -- For `Λ < 0` no matrix is uniformly elliptic with constants `λ, Λ`.
  rcases lt_or_ge Lam 0 with hLam | hLam
  · exact ⟨1, one_pos, fun _ _ ha => absurd (ha.pos.le.trans ha.le) hLam.not_ge⟩
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  obtain ⟨C₉, hC₉, h9⟩ :=
    exists_setAverage_ball_inter_norm_iteratedGradient_apply_sub_smul_rpow_le_of_sum_mul_inner_eq
      (n := n) (lam := lam) (Lam := Lam) hγ
  set B₀ : ℝ := (n + 1 : ℝ) ^ (γ - 1) * ((n + 1) * (C₉ * 2 ^ γ))
  have hB₀ : 0 ≤ B₀ := by positivity
  set K₁ : ℝ := B₀ * 2 ^ (γ - 1) * ((2 + 2 * (n + 1) * Lam / lam) * (n + 1)) ^ γ
  set K₂ : ℝ := B₀ * (2 ^ (γ - 1) * lam⁻¹ ^ γ + frozenConst n lam Lam γ)
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := mul_nonneg hB₀ (add_nonneg (by positivity)
    (frozenConst_nonneg n hlam hLam γ))
  refine ⟨K₁ + K₂ + 1, by positivity, ?_⟩
  intro s _ H u a A f G g w ν τ c₀ p z ρ r δ q q' hs_top hγs ha ham heq hw hτ hτ2 hτν hν hH hu0
    hgH hGH hgp hGp hq hqp hz hρ hρr hA hδ
  have hr : 0 < r := hρ.trans_le hρr
  have hSf (t : ℝ) : volume (ball z t ∩ (H : Set E)) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hSm (t : ℝ) : MeasurableSet (ball z t ∩ (H : Set E)) :=
    measurableSet_ball.inter H.isOpen.measurableSet
  have : IsFiniteMeasure (volume.restrict (ball z r ∩ (H : Set E))) :=
    isFiniteMeasure_restrict.2 (hSf r)
  have hγp : ENNReal.ofReal γ ≤ p :=
    (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hγ0.le hq.lt.le)).trans hqp
  have hX (t : ℝ) : MemLp (Wkp.iteratedGradient 1 u : E → E →L[ℝ] E) (ENNReal.ofReal γ)
      (volume.restrict (ball z t ∩ (H : Set E))) :=
    have : IsFiniteMeasure (volume.restrict (ball z t ∩ (H : Set E))) :=
      isFiniteMeasure_restrict.2 (hSf t)
    ((Lp.memLp (Wkp.iteratedGradient 1 u)).mono_measure
      (Measure.restrict_mono inter_subset_right le_rfl)).mono_exponent hγs
  -- The decay of each column, measured from a multiple of `ν`.
  have hcolj (j : Fin (n + 1)) : ∃ t : ℝ,
      ⨍ x in ball z ρ ∩ H, ‖Wkp.iteratedGradient 1 u x (τ j) - t • ν‖ ^ γ ≤
        C₉ * (ρ / r) ^ γ * ‖τ j‖ ^ γ *
            (⨍ x in ball z r ∩ H, ‖Wkp.iteratedGradient 1 u x‖ ^ γ) +
          C₉ * (r / ρ) ^ (n + 1) * ‖τ j‖ ^ γ *
            ⨍ x in ball z r ∩ H, ‖Matrix.contraction A (Wkp.iteratedGradient 1 u x)‖ ^ γ :=
    h9 (F := fun x => Matrix.contraction A (Wkp.iteratedGradient 1 u x)) hs_top hγs hA hν hH hz
      (hτν j) hu0 (ae_of_all _ fun x => (Matrix.contraction_apply A _).symm) hρ hρr
  choose t ht using hcolj
  refine ⟨WithLp.toLp 2 fun j => t j • ν, ?_, ?_⟩
  · ext j
    simp [Submodule.reflection_orthogonalComplement_singleton_eq_neg]
  set Xr := ⨍ x in ball z r ∩ H, ‖Wkp.iteratedGradient 1 u x‖ ^ γ
  set Fr := ⨍ x in ball z r ∩ H, ‖Matrix.contraction A (Wkp.iteratedGradient 1 u x)‖ ^ γ
  -- The columns add up, with `‖τⱼ‖^γ ≤ 2^γ`.
  have hcols := sum_le_of_le_mul_rpow hγ0 hC₉.le hτ2
    (add_nonneg (mul_nonneg (Real.rpow_nonneg (div_nonneg hρ.le hr.le) _)
      (average_nonneg fun x => by positivity))
      (mul_nonneg (by positivity) (average_nonneg fun x => by positivity))) ht
  have h0 : ⨍ x in ball z ρ ∩ H, ‖g x - WithLp.toLp 2 fun j => t j • ν‖ ^ γ ≤
      B₀ * ((ρ / r) ^ γ * Xr + (r / ρ) ^ (n + 1) * Fr) :=
    (setAverage_norm_sub_rpow_le_sum u ν t hγ.le hgH inter_subset_right (hSm ρ) (hSf ρ)
      (hX ρ)).trans ((mul_le_mul_of_nonneg_left hcols (by positivity)).trans_eq (by ring))
  -- The Hessian and the frozen right-hand side on the half-ball.
  have hXr := setAverage_norm_iteratedGradient_rpow_le u hγ.le ha heq hw hτ hgH hGH
    inter_subset_right (hSm r) (hSf r) ((hgp.restrict _).mono_exponent hγp)
    ((hGp.restrict _).mono_exponent hγp)
  have hFr := setAverage_norm_contraction_rpow_le_of_columns u hγ.le ha heq hw hτ hgH hGH
    inter_subset_right inter_subset_left (hSm r) (hSf r) (ham.mono_set inter_subset_right) hA hq
    ((hgp.restrict _).mono_exponent hqp) ((hGp.restrict _).mono_exponent hγp) hδ
  have hrγ : (ρ / r) ^ γ ≤ 1 :=
    Real.rpow_le_one (div_nonneg hρ.le hr.le) ((div_le_one hr).2 hρr) hγ0.le
  have hR : 1 ≤ (r / ρ) ^ (n + 1) := one_le_pow₀ ((one_le_div hρ).2 hρr)
  have hδ0 : 0 ≤ δ := (average_nonneg fun x =>
    norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A)).trans hδ
  have hY0 : 0 ≤ ⨍ x in ball z r ∩ H, ‖G x‖ ^ γ := average_nonneg fun x => by positivity
  have hΦ := forcing_nonneg (S := ball z r ∩ H) (G := G) (g := g) (γ := γ) (q := q) (q' := q')
    hLam hδ0
  exact le_add_add_one_mul hK₁ hK₂ (Real.rpow_nonneg (div_nonneg hρ.le hr.le) _)
    (average_nonneg fun x => by positivity) (by positivity) hΦ
    (boundary_arith hB₀ (by positivity) (Real.rpow_nonneg (inv_nonneg.2 hlam.le) _)
      (Real.rpow_nonneg (div_nonneg hρ.le hr.le) _) (hrγ.trans hR) h0 hXr hFr
      (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (mul_nonneg
        (Real.rpow_nonneg (by positivity) _) hδ0) _)
        (Real.rpow_nonneg (average_nonneg fun x => by positivity) _))) hY0)

/-- **The odd reflection of the tangential columns.** If `D²u ∈ Lᵖ(H)`, `1 ≤ p`, there is a field
`g ∈ Lᵖ(ℝ^{n+1}; ℓ²)` which is the field of columns `(D²u τⱼ)ⱼ` on `H` and which is odd under the
reflection `σ` in the boundary hyperplane, `g ∘ σ = -T ∘ g`, for the involution `T` applying the
reflection in `ν^⊥` to each component. -/
private theorem exists_columns_reflection {s : ℝ≥0∞} [Fact (1 ≤ s)] {H : Opens E}
    (u : Wkp volume H s 2) {ν : E} {c₀ : ℝ} (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (τ : Fin (n + 1) → E) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hD2 : MemLp (Wkp.iteratedGradient 1 u : E → E →L[ℝ] E) p (volume.restrict H)) :
    ∃ g : E → V, (∀ x ∈ H, g x = columnsL τ (Wkp.iteratedGradient 1 u x)) ∧
      (∀ x, g (hyperplaneReflection ν c₀ x) =
        -LinearIsometryEquiv.piLpCongrRight 2 (fun _ => (ℝ ∙ ν)ᗮ.reflection) (g x)) ∧
      MemLp g p volume := by
  obtain ⟨g, hgH, hgσ, hgp, -⟩ := exists_eqOn_and_comp_hyperplaneReflection_eq_neg_and_memLp
    (H := (H : Set E)) hν hH
    (T := LinearIsometryEquiv.piLpCongrRight 2 fun _ => (ℝ ∙ ν)ᗮ.reflection)
    (fun v => by ext j; simp [Submodule.reflection_reflection]) hp
    ((columnsL τ).comp_memLp' hD2)
  exact ⟨g, fun x hx => hgH hx, hgσ, hgp⟩

/-- **The Hessian is dominated by the columns and the datum in `Lᵖ`.** With `g` as in
`exists_columns_reflection` and `κ = (2 + 2 (n + 1) Λ / λ) (n + 1)`,
`‖D²u‖_{Lᵖ(H)} ≤ κ ‖g‖_{Lᵖ} + λ⁻¹ ‖f‖_{Lᵖ(H)}`. -/
private theorem eLpNorm_iteratedGradient_le {s : ℝ≥0∞} [Fact (1 ≤ s)] {H : Opens E}
    (u : Wkp volume H s 2) {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {f : E → ℝ}
    {lam Lam : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (ha : UniformlyEllipticOn H a lam Lam)
    (heq : ∀ᵐ x ∂volume.restrict H, ∑ i, ∑ j, a x i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        f x)
    {w : E} (hw : ‖w‖ = 1) {τ : Fin (n + 1) → E}
    (hτ : ∀ j, τ j = EuclideanSpace.single j 1 - ⟪EuclideanSpace.single j 1, w⟫_ℝ • w)
    {g : E → V} (hgH : ∀ x ∈ H, g x = columnsL τ (Wkp.iteratedGradient 1 u x))
    (hgp : MemLp g p volume) (hfp : MemLp f p (volume.restrict H))
    (hD2 : MemLp (Wkp.iteratedGradient 1 u : E → E →L[ℝ] E) p (volume.restrict H)) :
    eLpNorm (Wkp.iteratedGradient 1 u : E → E →L[ℝ] E) p (volume.restrict H) ≤
      ‖(2 + 2 * (n + 1) * Lam / lam) * (n + 1)‖ₑ * eLpNorm g p volume +
        ‖lam⁻¹‖ₑ * eLpNorm f p (volume.restrict H) := by
  have hdom : ∀ᵐ x ∂volume.restrict H, ‖Wkp.iteratedGradient 1 u x‖ ≤
      (((2 + 2 * (n + 1) * Lam / lam) * (n + 1)) • (fun x => ‖g x‖) +
        lam⁻¹ • fun x => ‖f x‖) x := by
    filter_upwards [ae_norm_iteratedGradient_le u ha heq hw hτ,
      ae_restrict_mem H.isOpen.measurableSet] with x hx hxH
    rw [← hgH x hxH, div_eq_inv_mul ‖f x‖] at hx
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hx
  refine (eLpNorm_mono_ae_real hD2.aestronglyMeasurable hdom).trans
    ((eLpNorm_add_le hp).trans ?_)
  rw [eLpNorm_const_smul, eLpNorm_const_smul, eLpNorm_norm _ hfp.aestronglyMeasurable,
    eLpNorm_norm _ hgp.aestronglyMeasurable.restrict]
  gcongr
  exact Measure.restrict_le_self

/-- **The `W^{2,p}` estimate up to a flat boundary for coefficients of small mean oscillation.**
Let `1 < p < ∞`, `1 < s < ∞` and `0 < λ ≤ Λ`. There are constants `C` and `δ > 0`, depending only
on `n`, `p`, `s`, `λ` and `Λ`, with the following property. Let `H = {x | c₀ < ⟪x, ν⟫}` with
`ν ≠ 0`, and let `a` be a measurable coefficient matrix, uniformly elliptic with constants `λ, Λ`
on `H`, of small mean oscillation on the half-balls: for every ball `B` centred in the closed
half-space `{c₀ ≤ ⟪x, ν⟫}`, some constant matrix `A`, uniformly elliptic with constants `λ, Λ`, has
`⨍_{B ∩ H} ‖a - A‖ ≤ δ`. Let `u ∈ W^{2,s}(H)` have zero boundary values, in the sense that its
first-order part lies in `W^{1,s}_0(H)`, and solve `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere in `H`,
with `D²u ∈ Lᵖ(H)`. Then

`‖D²u‖_{Lᵖ(H)} ≤ C ‖f‖_{Lᵖ(H)}`.

Neither continuity nor symmetry of `a` is assumed, and the frozen matrices `A` need not be
invariant under the reflection in the boundary hyperplane. For `u ∈ W^{2,p}(H)` take `s = p`. -/
theorem exists_eLpNorm_iteratedGradient_le_of_setAverage_inter_le {p s : ℝ≥0∞} [Fact (1 ≤ s)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (hs : 1 < s) (hs_top : s ≠ ∞) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
        AEStronglyMeasurable a (volume.restrict H) → UniformlyEllipticOn H a lam Lam →
        (∀ (c : E) (r : ℝ), c₀ ≤ ⟪c, ν⟫_ℝ → 0 < r →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r ∩ H, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
        ∀ (u : Wkp volume H s 2) (f : E → ℝ),
          Wkp.firstOrder 1 u ∈ w1p0Submodule volume H s →
          (∀ᵐ x ∂volume.restrict H, ∑ i, ∑ j, a x i j *
            ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
              f x) →
          MemLp (Wkp.iteratedGradient 1 u : E → E →L[ℝ] E) p (volume.restrict H) →
          eLpNorm (Wkp.iteratedGradient 1 u : E → E →L[ℝ] E) p (volume.restrict H) ≤
            C * eLpNorm f p (volume.restrict H) := by
  -- Without ellipticity constants `0 < λ ≤ Λ` no coefficient is uniformly elliptic.
  by_cases hlL : 0 < lam ∧ lam ≤ Lam
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ ha => absurd ⟨ha.pos, ha.le⟩ hlL⟩
  obtain ⟨hlam, hlLam⟩ := hlL
  -- An exponent `1 < γ` with `γ < p` and `γ ≤ s`, for the mean oscillation in `L^γ`.
  obtain ⟨γ, -, h1γ, hγps⟩ := ENNReal.lt_iff_exists_real_btwn.1 (lt_min hp hs)
  have hγ : 1 < γ := ENNReal.one_lt_ofReal.1 h1γ
  have hγp : ENNReal.ofReal γ < p := hγps.trans_le (min_le_left _ _)
  have hγs : ENNReal.ofReal γ ≤ s := hγps.le.trans (min_le_right _ _)
  obtain ⟨CI, hCI, hint⟩ := exists_interior_step (n := n) hlam Lam hγ
  obtain ⟨CB, hCB, hbdry⟩ := exists_boundary_step (n := n) hlam Lam hγ
  obtain ⟨C, δ, hδ, h⟩ := exists_eLpNorm_le_of_forall_setAverage_ball_inter_norm_sub_rpow_le
    (n := n) («V» := V) (W := ℝ) hγ.le hγp hp_top hCI hCB (by linarith : (0 : ℝ) ≤ 2 * Lam)
  set κ : ℝ := (2 + 2 * (n + 1) * Lam / lam) * (n + 1)
  refine ⟨(‖κ‖ₑ * (2 * C) + ‖lam⁻¹‖ₑ).toNNReal, δ, hδ, ?_⟩
  intro H ν c₀ a hν hH ham ha hosc u f hu0 heq hD2
  have hp1 : 1 ≤ p := hp.le
  -- `f ∈ Lᵖ(H)`, since `|∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu| ≤ (n + 1)² Λ ‖D²u‖`.
  have hfp : MemLp f p (volume.restrict H) :=
    (Matrix.memLp_contraction_and_lpNorm_le ham ((ae_restrict_iff' H.isOpen.measurableSet).2
      (.of_forall fun x hx i j => ha.abs_apply_le hx i j)) hD2).1.ae_eq
        (by filter_upwards [heq] with x hx; rw [Matrix.contraction_apply, hx])
  -- The unit normal `w` and the tangential parts `τⱼ = eⱼ - ⟪eⱼ, w⟫ w` of the coordinate vectors.
  set w := ‖ν‖⁻¹ • ν
  have hw : ‖w‖ = 1 := norm_smul_inv_norm hν
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin (n + 1) → E, ∀ j,
      τ j = EuclideanSpace.single j 1 - ⟪EuclideanSpace.single j 1, w⟫_ℝ • w := ⟨_, fun _ => rfl⟩
  have hτν : ∀ j, ⟪τ j, ν⟫_ℝ = 0 := fun j => hτ j ▸ inner_sub_inner_smul_eq_zero ν _
  have hτ2 : ∀ j, ‖τ j‖ ≤ 2 := fun j => hτ j ▸ (norm_sub_inner_smul_le _ hw.le).trans
    (by rw [PiLp.norm_single, norm_one]; norm_num)
  -- The odd reflections `g` of the tangential columns and `G` of `f`.
  obtain ⟨g, hgH, hgσ, hgp⟩ := exists_columns_reflection u hν hH τ hp1 hD2
  obtain ⟨G, hGH, hGσ, hGp, hGle⟩ := exists_eqOn_and_comp_hyperplaneReflection_eq_neg_and_memLp
    (H := (H : Set E)) hν hH (T := LinearIsometryEquiv.refl ℝ ℝ) (fun _ => rfl) hp1 hfp
  -- The boundary sharp function method applies to `g`, by the interior and boundary steps.
  have hg := h (H := (H : Set E)) hν hH (fun v => by ext j; simp [Submodule.reflection_reflection])
    hgσ (fun x => by rw [hGσ, norm_neg, LinearIsometryEquiv.norm_map]) hgp hGp
    (fun q q' hq hqp c ρ t hρ hρt hball => by
      obtain ⟨A, hA, hδA⟩ :=
        hosc c t ((hH c).1 (hball (mem_ball_self (hρ.trans_le hρt)))).le (hρ.trans_le hρt)
      rw [inter_eq_left.2 hball] at hδA
      exact hint hγs ha ham heq hw hτ hτ2 hgH (fun x hx => hGH hx) hgp hGp hq hqp hρ hρt hball
        hA hδA)
    (fun q q' hq hqp z ρ r hz hρ hρr => by
      obtain ⟨A, hA, hδA⟩ := hosc z r hz.ge (hρ.trans_le hρr)
      exact hbdry hs_top hγs ha ham heq hw hτ hτ2 hτν hν hH hu0 hgH (fun x hx => hGH hx) hgp hGp
        hq hqp hz hρ hρr hA hδA)
  have hD := eLpNorm_iteratedGradient_le u hp1 ha heq hw hτ hgH hgp hfp hD2
  have hfin : ‖κ‖ₑ * (2 * C) + ‖lam⁻¹‖ₑ ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top eNorm_ne_top
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top), eNorm_ne_top⟩
  calc eLpNorm (Wkp.iteratedGradient 1 u : E → E →L[ℝ] E) p (volume.restrict H)
      ≤ ‖κ‖ₑ * (C * (2 * eLpNorm f p (volume.restrict H))) +
          ‖lam⁻¹‖ₑ * eLpNorm f p (volume.restrict H) :=
        hD.trans (by gcongr; exact hg.trans (by gcongr))
    _ = _ := by rw [ENNReal.coe_toNNReal hfin]; ring

end PDE

end TauCeti
