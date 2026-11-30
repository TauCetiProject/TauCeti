/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.MeanOscillation
import TauCeti.Analysis.PDE.Ellipticity.Contraction
import TauCeti.Analysis.PDE.Regularity.Boundary.SharpFunctionMethod
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Measure.Haar.HalfSpace

/-!
# The `W^{2,p}` estimate up to a flat boundary for coefficients of small mean oscillation

Let `H = {x | c₀ < ⟪x, ν⟫}` be an open half-space of `ℝ^{n+1}` and let `u ∈ W^{2,2}(H)` have zero
boundary values, in the sense that its first-order part lies in `H¹₀(H)`, and solve the
non-divergence-form equation

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere in `H`.

Suppose that `a` is measurable and uniformly elliptic with constants `0 < λ ≤ Λ` on `H`, neither
continuous nor symmetric in general, and has small mean oscillation on the half-balls: for every
ball `B` centred in the closed half-space, some constant matrix `A`, uniformly elliptic with
constants `λ, Λ` and not assumed invariant under the reflection in the hyperplane, has
`⨍_{B ∩ H} ‖a - A‖ ≤ δ`, in the operator norm of the attached bilinear forms. This file proves the
a priori estimate

`‖D²u‖_{Lᵖ(H)} ≤ C ‖f‖_{Lᵖ(H)}`, `2 < p < ∞`,

for every such `u` whose weak Hessian lies in `Lᵖ(H)`, with `C` and the threshold `δ` depending
only on `n`, `p`, `λ` and `Λ`
(`TauCeti.PDE.exists_eLpNorm_iteratedGradient_le_of_setAverage_inter_le`). It is the boundary
counterpart of the whole-space estimate
`TauCeti.PDE.exists_eLpNorm_iteratedGradient_le_of_sum_mul_inner_eq_of_setAverage_le`, and the
flat-boundary model of the global `W^{2,p}` estimate for the Dirichlet problem with coefficients of
vanishing mean oscillation, after flattening the boundary of a `C^{1,1}` domain in charts.

## The argument

Let `w = ν / ‖ν‖` and let `τⱼ = eⱼ - ⟪eⱼ, w⟫ w` be the tangential parts of the coordinate vectors.

* **The tangential columns.** The field `g` with components `D²u τⱼ` on `H`, extended to the whole
  space by the odd reflection `g ∘ σ = -R g` with `R` the reflection in `ν^⊥` applied to each
  component (`TauCeti.exists_eqOn_and_comp_hyperplaneReflection_eq_neg_and_memLp`), is the
  field the sharp function method controls. On half-balls centred on the hyperplane, the columns
  `D²u τⱼ` are close in mean to multiples of `ν`, by the tangential estimate of
  `TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.MeanOscillation`, and `R` sends these
  multiples to their negatives. Inside `H`, each column `D²u τⱼ`, the gradient of `∂_{τⱼ}u`,
  satisfies Krylov's interior mean oscillation estimate for divergence-form equations.
* **The normal-normal entry.** The entry `⟪D²u w, w⟫`, which the columns `D²u τⱼ` do not see, is
  recovered pointwise from the equation, since `⟪a w, w⟫ ≥ λ`
  (`TauCeti.PDE.norm_le_sum_norm_apply_add_abs_contraction`): `‖D²u‖ ≤ κ ‖g‖ + λ⁻¹ |f|` on `H`. This
  also controls the coefficient error `∫ ‖a - A‖² ‖D²u‖²` of both mean oscillation estimates by
  `g` and `f`.
* **The sharp function method.** The two families of mean oscillation estimates are the hypotheses
  of Krylov's sharp function method at a flat boundary
  (`TauCeti.PDE.exists_eLpNorm_le_of_forall_setAverage_ball_inter_norm_sub_sq_le`), which bounds
  `‖g‖_{Lᵖ}` by the `Lᵖ` norm of the odd reflection of `f`.

The mean oscillation estimates are in `L²`, which is why the range is `2 < p < ∞`.

## Main declarations

* `TauCeti.PDE.exists_eLpNorm_iteratedGradient_le_of_setAverage_inter_le`: the `W^{2,p}` estimate
  up to a flat boundary for coefficients of small mean oscillation on the half-balls.

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate Studies
  in Mathematics **96**, AMS, 2008 (the sharp function method, and estimates near a flat boundary
  through the tangential derivatives).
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

/-- **The Hessian is controlled by its tangential columns and the equation.** Let `w` be a unit
vector, `τⱼ = eⱼ - ⟪eⱼ, w⟫ w`, and let `a` be uniformly elliptic on `H`. Almost everywhere on `H`
where `u ∈ W^{2,2}(H)` solves `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f`, the weak Hessian satisfies
`‖D²u‖² ≤ 2 (n + 1) (2 + 2 (n + 1) Λ / λ)² ∑ⱼ ‖D²u τⱼ‖² + (2 / λ²) f²`. -/
private theorem ae_norm_iteratedGradient_sq_le {H : Opens E} (u : Wkp volume H 2 2)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {f : E → ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn H a lam Lam)
    (heq : ∀ᵐ x ∂volume.restrict H, ∑ i, ∑ j, a x i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        f x)
    {w : E} (hw : ‖w‖ = 1) {τ : Fin (n + 1) → E}
    (hτ : ∀ j, τ j = EuclideanSpace.single j 1 - ⟪EuclideanSpace.single j 1, w⟫_ℝ • w) :
    ∀ᵐ x ∂volume.restrict H, ‖Wkp.iteratedGradient 1 u x‖ ^ 2 ≤
      2 * (n + 1) * (2 + 2 * (n + 1) * Lam / lam) ^ 2 *
        ∑ j, ‖Wkp.iteratedGradient 1 u x (τ j)‖ ^ 2 + 2 / lam ^ 2 * f x ^ 2 := by
  have hsym := ae_all_iff.2 fun j => Wkp.inner_iteratedGradient_one_apply_ae_eq u w (τ j)
  filter_upwards [heq, hsym, ae_restrict_mem H.isOpen.measurableSet] with x hx hxs hxH
  have hAw : lam ≤ matrixBilinearForm (a x) w w := by
    have := ha.lower_bound hxH w
    rwa [← matrixBilinearForm_self, hw, one_pow, mul_one] at this
  have key := norm_sq_le_sum_norm_apply_sq_add_contraction_sq ha.pos
    (ha.opNorm_matrixBilinearForm_le hxH) hw hAw hτ (Wkp.iteratedGradient 1 u x) hxs
  rw [Matrix.contraction_apply, hx] at key
  simpa only [Nat.cast_add, Nat.cast_one] using key

/-- **The norm of the Hessian, unsquared.** In the setting of `ae_norm_iteratedGradient_sq_le`,
almost everywhere on `H`, `‖D²u‖ ≤ (2 + 2 (n + 1) Λ / λ) ∑ⱼ ‖D²u τⱼ‖ + |f| / λ`. -/
private theorem ae_norm_iteratedGradient_le {H : Opens E} (u : Wkp volume H 2 2)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {f : E → ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn H a lam Lam)
    (heq : ∀ᵐ x ∂volume.restrict H, ∑ i, ∑ j, a x i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        f x)
    {w : E} (hw : ‖w‖ = 1) {τ : Fin (n + 1) → E}
    (hτ : ∀ j, τ j = EuclideanSpace.single j 1 - ⟪EuclideanSpace.single j 1, w⟫_ℝ • w) :
    ∀ᵐ x ∂volume.restrict H, ‖Wkp.iteratedGradient 1 u x‖ ≤
      (2 + 2 * (n + 1) * Lam / lam) * ∑ j, ‖Wkp.iteratedGradient 1 u x (τ j)‖ + |f x| / lam := by
  have hsym := ae_all_iff.2 fun j => Wkp.inner_iteratedGradient_one_apply_ae_eq u w (τ j)
  filter_upwards [heq, hsym, ae_restrict_mem H.isOpen.measurableSet] with x hx hxs hxH
  have hAw : lam ≤ matrixBilinearForm (a x) w w := by
    have := ha.lower_bound hxH w
    rwa [← matrixBilinearForm_self, hw, one_pow, mul_one] at this
  have key := norm_le_sum_norm_apply_add_abs_contraction ha.pos hw hAw hτ
    (Wkp.iteratedGradient 1 u x) hxs
  rw [Matrix.contraction_apply, hx] at key
  refine key.trans (add_le_add_left (mul_le_mul_of_nonneg_right ?_ ?_) _)
  · have := ha.opNorm_matrixBilinearForm_le hxH
    have hl := ha.pos
    push_cast
    gcongr
  · exact Finset.sum_nonneg fun j _ => norm_nonneg _

/-- **Integrals of `‖g - m‖²` column by column.** If the `j`-th component of `g` is the column
`D²u τⱼ` on `H`, then on every set `S ⊆ H` of finite measure
`∫_S ‖g - m‖² = ∑ⱼ ∫_S ‖D²u τⱼ - mⱼ‖²`. -/
private theorem setIntegral_norm_sub_sq_eq_sum {H : Opens E} (u : Wkp volume H 2 2)
    {τ : Fin (n + 1) → E} {g : E → V}
    (hgH : ∀ x ∈ H, ∀ j, g x j = Wkp.iteratedGradient 1 u x (τ j)) {S : Set E} (hSH : S ⊆ H)
    (hSm : MeasurableSet S) (hSf : volume S ≠ ⊤) (m : V) :
    ∫ x in S, ‖g x - m‖ ^ 2 = ∑ j, ∫ x in S, ‖Wkp.iteratedGradient 1 u x (τ j) - m j‖ ^ 2 := by
  have hT : MemLp (fun x => Wkp.iteratedGradient 1 u x) 2 (volume.restrict (H : Set E)) :=
    Lp.memLp _
  have hint : ∀ j ∈ Finset.univ, IntegrableOn
      (fun x => ‖Wkp.iteratedGradient 1 u x (τ j) - m j‖ ^ 2) S := fun j _ => by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
      ((ContinuousLinearMap.apply ℝ E (τ j)).comp_memLp' hT).integrableOn_norm_sub_sq_of_subset
        hSH hSf (m j)
  rw [← integral_finsetSum _ hint]
  refine setIntegral_congr_fun hSm fun x hx => ?_
  simp only [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply, hgH x (hSH hx)]

/-- **The interior estimate for one column.** Let `u ∈ W^{2,2}(H)` and let `A` be a constant
matrix, uniformly elliptic on `B(c, t) ⊆ H` with constants `λ, Λ`. For every direction `τ` and
`0 < ρ ≤ t`, the square mean oscillation of the column `D²u τ` decays from `B(c, t)` to `B(c, ρ)`
like that of a solution of the homogeneous equation, up to the `L²` norm of
`g = ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu`: with `D = 2^(3n + 13) (n + 2)² (Λ / λ)^((n + 3) / 2)`,

`∫_{B_ρ} ‖D²u τ - (D²u τ)_{B_ρ}‖² ≤ 4 D (ρ / t)^(n + 3) ∫_{B_t} ‖D²u τ - (D²u τ)_{B_t}‖²`
`  + ((4 D + 2) / λ²) ‖τ‖² ∫_{B_t} g²`. -/
private theorem setIntegral_ball_norm_apply_sub_setAverage_sq_le {H : Opens E}
    (u : Wkp volume H 2 2) {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ} {c : E}
    {ρ t : ℝ} (hA : UniformlyEllipticOn (ball c t) (fun _ => A) lam Lam) (hball : ball c t ⊆ H)
    (hρ : 0 < ρ) (hρt : ρ ≤ t) (τ : E) :
    ∫ x in ball c ρ, ‖Wkp.iteratedGradient 1 u x τ -
        ⨍ y in ball c ρ, Wkp.iteratedGradient 1 u y τ‖ ^ 2 ≤
      4 * (2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3)) * (ρ / t) ^ (n + 3) *
          (∫ x in ball c t, ‖Wkp.iteratedGradient 1 u x τ -
            ⨍ y in ball c t, Wkp.iteratedGradient 1 u y τ‖ ^ 2) +
        (4 * (2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3)) + 2) / lam ^ 2 *
          ‖τ‖ ^ 2 * ∫ x in ball c t, Matrix.contraction A (Wkp.iteratedGradient 1 u x) ^ 2 := by
  -- The derivative `d = ∂_τ u ∈ H¹(H)` solves `-div(A ∇d) = -div(g τ)`, and `∇d = D²u τ`.
  obtain ⟨d, hd, -⟩ := Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq u τ
  obtain ⟨hcol, hdeq⟩ :=
    gradient_ae_eq_iteratedGradient_apply_and_energyFormH1_eq_of_hasWeakLineDerivOn u hd
  have hT : MemLp (fun x => Wkp.iteratedGradient 1 u x) 2 (volume.restrict (H : Set E)) :=
    Lp.memLp _
  have hGc : MemLp (fun x => (∑ i, ∑ j, A i j * ⟪Wkp.iteratedGradient 1 u x
      (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ) • τ - 0) 2
      (volume.restrict (ball c t)) := by
    simpa only [sub_zero, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, Matrix.contraction_apply] using
      (((ContinuousLinearMap.toSpanSingleton ℝ τ).comp (Matrix.contraction A)).comp_memLp'
        hT).mono_measure (Measure.restrict_mono hball le_rfl)
  have h := setIntegral_ball_norm_gradient_sub_setAverage_sq_le_add_of_forall_energyFormH1_eq hA
    (hdeq A) hball hGc hρ hρt
  -- Replace `∇d` by the column `D²u τ` on the balls.
  have hosc (s : ℝ) (hs : s ≤ t) :
      ∫ x in ball c s, ‖W1p.gradient d x - ⨍ y in ball c s, W1p.gradient d y‖ ^ 2 =
        ∫ x in ball c s, ‖Wkp.iteratedGradient 1 u x τ -
          ⨍ y in ball c s, Wkp.iteratedGradient 1 u y τ‖ ^ 2 := by
    have hcs := ae_restrict_of_ae_restrict_of_subset ((ball_subset_ball hs).trans hball) hcol
    rw [average_congr hcs]
    exact integral_congr_ae (hcs.mono fun x hx => by simp only [hx])
  rw [hosc ρ hρt, hosc t le_rfl] at h
  refine h.trans_eq ?_
  have hG (x : E) : ‖(∑ i, ∑ j, A i j * ⟪Wkp.iteratedGradient 1 u x
      (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ) • τ - 0‖ ^ 2 =
        ‖τ‖ ^ 2 * Matrix.contraction A (Wkp.iteratedGradient 1 u x) ^ 2 := by
    rw [sub_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Matrix.contraction_apply,
      mul_comm]
  simp only [hG, integral_const_mul]
  ring

/-- **The interior estimate for the tangential columns.** There are `K₁, K₂ ≥ 0`, depending only
on `n`, `λ` and `Λ`, with the following property. Let `g` be a field whose components are the
columns `D²u τⱼ` on `H`, `‖τⱼ‖ ≤ 2`, and let `A` be uniformly elliptic on `B(c, t) ⊆ H`. For
`0 < ρ ≤ t`, `∫_{B_ρ} ‖g - g_{B_ρ}‖² ≤ K₁ (ρ / t)^(n + 3) ∫_{B_t} ‖g - g_{B_t}‖² + K₂ ∫_{B_t} G²`,
with `G = ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu`. -/
private theorem exists_setIntegral_ball_norm_sub_setAverage_sq_le (lam Lam : ℝ) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ ∀ {H : Opens E} (u : Wkp volume H 2 2)
      {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {τ : Fin (n + 1) → E} {g : E → V} {c : E}
      {ρ t : ℝ}, (∀ j, ‖τ j‖ ≤ 2) → (∀ x ∈ H, ∀ j, g x j = Wkp.iteratedGradient 1 u x (τ j)) →
      UniformlyEllipticOn (ball c t) (fun _ => A) lam Lam → ball c t ⊆ H → 0 < ρ → ρ ≤ t →
      MemLp g 2 (volume.restrict (ball c t)) →
      ∫ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ 2 ≤
        K₁ * (ρ / t) ^ (n + 3) * (∫ x in ball c t, ‖g x - ⨍ y in ball c t, g y‖ ^ 2) +
          K₂ * ∫ x in ball c t, Matrix.contraction A (Wkp.iteratedGradient 1 u x) ^ 2 := by
  set D : ℝ := 2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3)
  refine ⟨4 * D, 4 * (n + 1) * ((4 * D + 2) / lam ^ 2), by positivity, by positivity, ?_⟩
  intro H u A τ g c ρ t hτ2 hgH hA hball hρ hρt hg
  have hρB : ball c ρ ⊆ ball c t := ball_subset_ball hρt
  have : IsFiniteMeasure (volume.restrict (ball c ρ)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (ball c t)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hT : MemLp (fun x => Wkp.iteratedGradient 1 u x) 2 (volume.restrict (H : Set E)) :=
    Lp.memLp _
  have hcol (v : E) : MemLp (fun x => Wkp.iteratedGradient 1 u x v) 2
      (volume.restrict (ball c t)) :=
    ((ContinuousLinearMap.apply ℝ E v).comp_memLp' hT).mono_measure
      (Measure.restrict_mono hball le_rfl)
  -- The oscillation of `g` on `B_ρ` is at most its deviation from the column averages.
  set m : V := WithLp.toLp 2 fun j => ⨍ y in ball c ρ, Wkp.iteratedGradient 1 u y (τ j)
  have h1 := setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq
    measure_ball_lt_top.ne ((hg.mono_measure (Measure.restrict_mono hρB le_rfl)).integrable
      one_le_two) (hg.integrableOn_norm_sub_sq_of_subset hρB measure_ball_lt_top.ne m)
  rw [setIntegral_norm_sub_sq_eq_sum u hgH (hρB.trans hball) measurableSet_ball
    measure_ball_lt_top.ne m] at h1
  -- On `B_t`, the oscillation of each column is at most its deviation from `(g_{B_t})ⱼ`.
  set mt := ⨍ y in ball c t, g y
  have h2 (j : Fin (n + 1)) : ∫ x in ball c t, ‖Wkp.iteratedGradient 1 u x (τ j) -
      ⨍ y in ball c t, Wkp.iteratedGradient 1 u y (τ j)‖ ^ 2 ≤
        ∫ x in ball c t, ‖Wkp.iteratedGradient 1 u x (τ j) - mt j‖ ^ 2 :=
    setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq measure_ball_lt_top.ne
      ((hcol (τ j)).integrable one_le_two)
      ((hcol (τ j)).integrableOn_norm_sub_sq_of_subset subset_rfl measure_ball_lt_top.ne _)
  have h3 := setIntegral_norm_sub_sq_eq_sum u hgH hball measurableSet_ball
    measure_ball_lt_top.ne mt
  have hG0 : 0 ≤ ∫ x in ball c t, Matrix.contraction A (Wkp.iteratedGradient 1 u x) ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
  have hK : 0 ≤ 4 * D * (ρ / t) ^ (n + 3) :=
    mul_nonneg (by positivity) (pow_nonneg (div_nonneg hρ.le (hρ.trans_le hρt).le) _)
  calc _ ≤ _ := h1
    _ ≤ ∑ j : Fin (n + 1), (4 * D * (ρ / t) ^ (n + 3) *
          (∫ x in ball c t, ‖Wkp.iteratedGradient 1 u x (τ j) - mt j‖ ^ 2) +
          (4 * D + 2) / lam ^ 2 * 4 *
            ∫ x in ball c t, Matrix.contraction A (Wkp.iteratedGradient 1 u x) ^ 2) := by
        refine Finset.sum_le_sum fun j _ =>
          (setIntegral_ball_norm_apply_sub_setAverage_sq_le u hA hball hρ hρt (τ j)).trans ?_
        have hτ4 : ‖τ j‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (τ j), hτ2 j]
        exact add_le_add (mul_le_mul_of_nonneg_left (h2 j) hK)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ4 (by positivity)) hG0)
    _ = _ := by
        rw [h3, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **The Hessian on a subset, in terms of the tangential columns.** In the setting of
`ae_norm_iteratedGradient_sq_le`, if the components of `g` are the columns `D²u τⱼ` on `H`, then on
every measurable `S ⊆ H`, almost everywhere,
`‖D²u‖² ≤ 2 (n + 1) (2 + 2 (n + 1) Λ / λ)² ‖g‖² + (2 / λ²) f²`. -/
private theorem ae_restrict_norm_iteratedGradient_sq_le {H : Opens E} (u : Wkp volume H 2 2)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {f : E → ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn H a lam Lam)
    (heq : ∀ᵐ x ∂volume.restrict H, ∑ i, ∑ j, a x i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        f x)
    {w : E} (hw : ‖w‖ = 1) {τ : Fin (n + 1) → E}
    (hτ : ∀ j, τ j = EuclideanSpace.single j 1 - ⟪EuclideanSpace.single j 1, w⟫_ℝ • w)
    {g : E → V} (hgH : ∀ x ∈ H, ∀ j, g x j = Wkp.iteratedGradient 1 u x (τ j)) {S : Set E}
    (hSH : S ⊆ H) (hSm : MeasurableSet S) :
    ∀ᵐ x ∂volume.restrict S, ‖Wkp.iteratedGradient 1 u x‖ ^ 2 ≤
      2 * (n + 1) * (2 + 2 * (n + 1) * Lam / lam) ^ 2 * ‖g x‖ ^ 2 + 2 / lam ^ 2 * f x ^ 2 := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hSH
    (ae_norm_iteratedGradient_sq_le u ha heq hw hτ), ae_restrict_mem hSm] with x hx hxS
  rw [PiLp.norm_sq_eq_of_L2]
  simpa only [hgH x (hSH hxS)] using hx

/-- Two coefficient matrices bounded by `Λ` at `x` are at distance at most `2Λ` there. -/
private theorem norm_matrixBilinearForm_sub_le_two_mul
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam Lam : ℝ} {S T : Set E} (ha : UniformlyEllipticOn S a lam Lam)
    (hA : UniformlyEllipticOn T (fun _ => A) lam Lam) {x : E} (hxS : x ∈ S) (hxT : x ∈ T) :
    ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ 2 * Lam :=
  (norm_sub_le (matrixBilinearForm (a x)) (matrixBilinearForm A)).trans (by
    linarith [ha.opNorm_matrixBilinearForm_le hxS, hA.opNorm_matrixBilinearForm_le hxT])

/-- Collecting two nonnegative constants into one: `X ≤ K a O + M b W` gives
`X ≤ (K + M + 1) a O + (K + M + 1) b W` when all factors are nonnegative. -/
private theorem le_add_add_one_mul {X K M a b O W : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hO : 0 ≤ O) (hW : 0 ≤ W) (h : X ≤ K * a * O + M * b * W) :
    X ≤ (K + M + 1) * a * O + (K + M + 1) * b * W := by
  have e1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : K ≤ K + M + 1) ha) hO
  have e2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : M ≤ K + M + 1) hb) hW
  linarith

/-- The forcing term of the mean oscillation estimates is nonnegative. -/
private theorem add_mul_rpow_setAverage_nonneg {s : Set E} {G : E → ℝ} {g : E → V}
    {Lam δ q q' : ℝ} (hLam : 0 ≤ Lam) (hδ : 0 ≤ δ) :
    0 ≤ (⨍ x in s, ‖G x‖ ^ 2) +
      ((2 * Lam) ^ (2 * q' - 1) * δ) ^ q'⁻¹ * (⨍ x in s, ‖g x‖ ^ (2 * q)) ^ q⁻¹ := by
  have : 0 ≤ ⨍ x in s, ‖G x‖ ^ 2 := average_nonneg fun x => by positivity
  have : 0 ≤ ((2 * Lam) ^ (2 * q' - 1) * δ) ^ q'⁻¹ :=
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) hδ) _
  have : 0 ≤ (⨍ x in s, ‖g x‖ ^ (2 * q)) ^ q⁻¹ :=
    Real.rpow_nonneg (average_nonneg fun x => by positivity) _
  positivity

/-- **The coefficient term.** On `s ⊆ H` of finite measure, if `θ = ‖a - A‖ ≤ 2Λ` and
`‖D²u‖² ≤ c₁ ‖g‖² + c₂ f²` almost everywhere, then
`∫_s θ² ‖D²u‖² ≤ c₁ ∫_s θ² ‖g‖² + 4 Λ² c₂ ∫_s f²`. -/
private theorem setIntegral_sq_mul_norm_iteratedGradient_sq_le {H : Opens E}
    (u : Wkp volume H 2 2) {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {f : E → ℝ} {g : E → V} {Lam c₁ c₂ : ℝ}
    {s : Set E} (hsH : s ⊆ H) (hsm : MeasurableSet s) (hsf : volume s ≠ ⊤) (hc₂ : 0 ≤ c₂)
    (ham : AEStronglyMeasurable a (volume.restrict s))
    (haK : ∀ x ∈ s, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ 2 * Lam)
    (hpt : ∀ᵐ x ∂volume.restrict s,
      ‖Wkp.iteratedGradient 1 u x‖ ^ 2 ≤ c₁ * ‖g x‖ ^ 2 + c₂ * f x ^ 2)
    (hg2 : MemLp g 2 (volume.restrict s))
    (hf2 : Integrable (fun x => f x ^ 2) (volume.restrict s)) :
    ∫ x in s, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ^ 2 *
        ‖Wkp.iteratedGradient 1 u x‖ ^ 2 ≤
      c₁ * (∫ x in s, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ^ 2 * ‖g x‖ ^ 2) +
        4 * Lam ^ 2 * c₂ * ∫ x in s, f x ^ 2 := by
  have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.2 hsf
  set θ : E → ℝ := fun x => ‖matrixBilinearForm (a x) - matrixBilinearForm A‖
  have hθm : AEStronglyMeasurable θ (volume.restrict s) :=
    aestronglyMeasurable_norm_matrixBilinearForm_sub ham A
  have hθ2 : ∀ᵐ x ∂volume.restrict s, θ x ^ 2 ≤ 4 * Lam ^ 2 :=
    (ae_restrict_mem hsm).mono fun x hx => by
      have h0 := norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A)
      nlinarith [haK x hx]
  have hT : MemLp (fun x => Wkp.iteratedGradient 1 u x) 2 (volume.restrict s) :=
    (Lp.memLp (Wkp.iteratedGradient 1 u)).mono_measure (Measure.restrict_mono hsH le_rfl)
  -- The coefficient terms are integrable, since `θ` is bounded.
  have hint {F : Type} [NormedAddCommGroup F] {k : E → F} (hk : MemLp k 2 (volume.restrict s)) :
      Integrable (fun x => θ x ^ 2 * ‖k x‖ ^ 2) (volume.restrict s) := by
    refine (hk.norm.integrable_sq.const_mul (4 * Lam ^ 2)).mono'
      ((hθm.pow 2).mul (hk.aestronglyMeasurable.norm.pow 2)) ?_
    filter_upwards [hθ2] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hint hg2).const_mul _)
    (hf2.const_mul _)]
  refine integral_mono_ae (hint hT) (((hint hg2).const_mul _).add (hf2.const_mul _)) ?_
  filter_upwards [hpt, hθ2] with x hx hθ2x
  calc θ x ^ 2 * ‖Wkp.iteratedGradient 1 u x‖ ^ 2 ≤ θ x ^ 2 * (c₁ * ‖g x‖ ^ 2 + c₂ * f x ^ 2) :=
        mul_le_mul_of_nonneg_left hx (sq_nonneg _)
    _ ≤ c₁ * (θ x ^ 2 * ‖g x‖ ^ 2) + 4 * Lam ^ 2 * c₂ * f x ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hθ2x (mul_nonneg hc₂ (sq_nonneg (f x)))]

/-- **The forcing averages.** If `G = f` on `s`, `0 ≤ Θ ≤ δ` and the constants are nonnegative,
then `c₁ ((2Λ)^(2q' - 1) Θ)^(1/q') Z + ⨍_s (1 + 4 Λ² c₂) f²` is at most
`(c₁ + 1 + 4 Λ² c₂) (⨍_s ‖G‖² + ((2Λ)^(2q' - 1) δ)^(1/q') Z)`, with `Z = (⨍_s ‖g‖^(2q))^(1/q)`. -/
private theorem mul_rpow_add_setAverage_le {s : Set E} {f G : E → ℝ} {g : E → V}
    {Lam c₁ c₂ δ Θ q q' : ℝ} (hsm : MeasurableSet s) (hLam : 0 ≤ Lam) (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (hGs : ∀ x ∈ s, G x = f x) (hq : q.HolderConjugate q') (hΘ0 : 0 ≤ Θ)
    (hΘ : Θ ≤ δ) :
    c₁ * (((2 * Lam) ^ (2 * q' - 1) * Θ) ^ q'⁻¹ * (⨍ x in s, ‖g x‖ ^ (2 * q)) ^ q⁻¹) +
        ⨍ x in s, (1 + 4 * Lam ^ 2 * c₂) * f x ^ 2 ≤
      (c₁ + 1 + 4 * Lam ^ 2 * c₂) * ((⨍ x in s, ‖G x‖ ^ 2) +
        ((2 * Lam) ^ (2 * q' - 1) * δ) ^ q'⁻¹ * (⨍ x in s, ‖g x‖ ^ (2 * q)) ^ q⁻¹) := by
  have hGavg : ⨍ x in s, (1 + 4 * Lam ^ 2 * c₂) * f x ^ 2 =
      (1 + 4 * Lam ^ 2 * c₂) * ⨍ x in s, ‖G x‖ ^ 2 := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, integral_const_mul,
      setIntegral_congr_fun hsm (fun x hx => by simp only [Real.norm_eq_abs, sq_abs, hGs x hx] :
        EqOn (fun x => ‖G x‖ ^ 2) (fun x => f x ^ 2) s)]
    ring
  have hdev : ((2 * Lam) ^ (2 * q' - 1) * Θ) ^ q'⁻¹ ≤ ((2 * Lam) ^ (2 * q' - 1) * δ) ^ q'⁻¹ :=
    Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (by linarith) _) hΘ0)
      (mul_le_mul_of_nonneg_left hΘ (Real.rpow_nonneg (by linarith) _))
      (inv_nonneg.2 hq.symm.pos.le)
  have hY0 : 0 ≤ ⨍ x in s, ‖G x‖ ^ 2 := average_nonneg fun x => by positivity
  have hZ0 : 0 ≤ (⨍ x in s, ‖g x‖ ^ (2 * q)) ^ q⁻¹ :=
    Real.rpow_nonneg (average_nonneg fun x => by positivity) _
  have hD0 : 0 ≤ ((2 * Lam) ^ (2 * q' - 1) * Θ) ^ q'⁻¹ :=
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) hΘ0) _
  have hc : 0 ≤ 4 * Lam ^ 2 * c₂ := by positivity
  rw [hGavg]
  have h4 := mul_le_mul_of_nonneg_right hdev hZ0
  nlinarith [mul_le_mul_of_nonneg_left h4 hc₁, mul_nonneg hc₁ hY0,
    mul_nonneg (by linarith : 0 ≤ 1 + 4 * Lam ^ 2 * c₂) (mul_nonneg (le_trans hD0 hdev) hZ0)]

/-- **From an integral estimate with the full Hessian to an averaged one with the columns.** Let
`s ⊆ H` have positive finite measure and `|t| = r^N |s|`. Suppose that on `s`,
`‖D²u‖² ≤ c₁ ‖g‖² + c₂ f²`, that `θ = ‖a - A‖ ≤ 2Λ` with mean `⨍_s θ ≤ δ`, and that `G = f`. An
estimate `∫_t X ≤ K₁ r^(N + 2) ∫_s Y + K₂ (∫_s f² + ∫_s θ² ‖D²u‖²)` then passes to averages:
`⨍_t X ≤ K₁ r² ⨍_s Y + K₂ (c₁ + 1 + 4 Λ² c₂) r^(-N) (⨍_s ‖G‖² + D (⨍_s ‖g‖^(2q))^(1/q))`, with
`D = ((2Λ)^(2q' - 1) δ)^(1/q')`. -/
private theorem setAverage_le_of_setIntegral_le_add {H : Opens E} (u : Wkp volume H 2 2)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {f G : E → ℝ} {g : E → V} {p : ℝ≥0∞} {Lam c₁ c₂ K₁ K₂ δ q q' r : ℝ} {N : ℕ} {s t : Set E}
    {X Y : E → ℝ} (hs : 0 < volume.real s) (hr : 0 < r) (ht : volume.real t = r ^ N * volume.real s)
    (hsH : s ⊆ H) (hsm : MeasurableSet s) (hsf : volume s ≠ ⊤) (hLam : 0 ≤ Lam) (hK₂ : 0 ≤ K₂)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (ham : AEStronglyMeasurable a (volume.restrict s))
    (haK : ∀ x ∈ s, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ 2 * Lam)
    (hpt : ∀ᵐ x ∂volume.restrict s,
      ‖Wkp.iteratedGradient 1 u x‖ ^ 2 ≤ c₁ * ‖g x‖ ^ 2 + c₂ * f x ^ 2)
    (h2p : 2 ≤ p) (hgp : MemLp g p volume) (hGp : MemLp G p volume) (hGs : ∀ x ∈ s, G x = f x)
    (hq : q.HolderConjugate q') (hqp : ENNReal.ofReal (2 * q) ≤ p)
    (hδ : ⨍ x in s, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ)
    (h : ∫ x in t, X x ≤ K₁ * r ^ (N + 2) * (∫ x in s, Y x) +
      K₂ * ((∫ x in s, f x ^ 2) + ∫ x in s, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ^ 2 *
        ‖Wkp.iteratedGradient 1 u x‖ ^ 2)) :
    ⨍ x in t, X x ≤ K₁ * r ^ 2 * (⨍ x in s, Y x) +
      K₂ * (c₁ + 1 + 4 * Lam ^ 2 * c₂) * r⁻¹ ^ N * ((⨍ x in s, ‖G x‖ ^ 2) +
        ((2 * Lam) ^ (2 * q' - 1) * δ) ^ q'⁻¹ * (⨍ x in s, ‖g x‖ ^ (2 * q)) ^ q⁻¹) := by
  have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.2 hsf
  set θ : E → ℝ := fun x => ‖matrixBilinearForm (a x) - matrixBilinearForm A‖
  have hθ : ∀ᵐ x ∂volume.restrict s, 0 ≤ θ x ∧ θ x ≤ 2 * Lam :=
    (ae_restrict_mem hsm).mono fun x hx =>
      ⟨norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A), haK x hx⟩
  have hf2 : Integrable (fun x => f x ^ 2) (volume.restrict s) :=
    ((hGp.restrict s).mono_exponent h2p).integrable_sq.congr
      ((ae_restrict_mem hsm).mono fun x hx => by simp only [hGs x hx])
  have hΘ := setIntegral_sq_mul_norm_iteratedGradient_sq_le u hsH hsm hsf hc₂ ham haK hpt
    ((hgp.restrict s).mono_exponent h2p) hf2
  have h' : ∫ x in t, X x ≤ K₁ * r ^ (N + 2) * (∫ x in s, Y x) +
      K₂ * (c₁ * (∫ x in s, θ x ^ 2 * ‖g x‖ ^ 2) +
        ∫ x in s, (1 + 4 * Lam ^ 2 * c₂) * f x ^ 2) := by
    refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hK₂))
    rw [integral_const_mul]
    linarith
  have key := setAverage_le_of_setIntegral_le_add_sq_mul_norm_sq hs hr ht hK₂ hc₁ hq
    (aestronglyMeasurable_norm_matrixBilinearForm_sub ham A) hθ
    ((hgp.restrict s).mono_exponent hqp) h'
  refine key.trans ?_
  have hfin := mul_rpow_add_setAverage_le (g := g) hsm hLam hc₁ hc₂ hGs hq
    (average_nonneg fun x => norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A)) hδ
  calc K₁ * r ^ 2 * (⨍ x in s, Y x) + K₂ * r⁻¹ ^ N * (c₁ * (((2 * Lam) ^ (2 * q' - 1) *
        ⨍ x in s, θ x) ^ q'⁻¹ * (⨍ x in s, ‖g x‖ ^ (2 * q)) ^ q⁻¹) +
        ⨍ x in s, (1 + 4 * Lam ^ 2 * c₂) * f x ^ 2)
      ≤ K₁ * r ^ 2 * (⨍ x in s, Y x) + K₂ * r⁻¹ ^ N * ((c₁ + 1 + 4 * Lam ^ 2 * c₂) *
        ((⨍ x in s, ‖G x‖ ^ 2) + ((2 * Lam) ^ (2 * q' - 1) * δ) ^ q'⁻¹ *
          (⨍ x in s, ‖g x‖ ^ (2 * q)) ^ q⁻¹)) := by
        gcongr
    _ = _ := by ring

/-- **The interior step.** On a ball `B(c, t) ⊆ H`, the square mean oscillation of a field `g`
whose components are the tangential columns `D²u τⱼ` on `H` decays, in the form the boundary
sharp function method consumes, with a field `G` agreeing with `f` on `H` and the coefficients
frozen at a uniformly elliptic matrix `A` of mean deviation at most `δ` from `a` on `B(c, t)`. -/
private theorem exists_interior_step {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {H : Opens E} {u : Wkp volume H 2 2} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {f G : E → ℝ} {g : E → V} {w : E}
      {τ : Fin (n + 1) → E} {p : ℝ≥0∞} {c : E} {ρ t δ q q' : ℝ},
      UniformlyEllipticOn H a lam Lam → AEStronglyMeasurable a (volume.restrict H) →
      (∀ᵐ x ∂volume.restrict H, ∑ i, ∑ j, a x i j *
        ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
          f x) →
      ‖w‖ = 1 → (∀ j, τ j = EuclideanSpace.single j 1 - ⟪EuclideanSpace.single j 1, w⟫_ℝ • w) →
      (∀ j, ‖τ j‖ ≤ 2) → (∀ x ∈ H, ∀ j, g x j = Wkp.iteratedGradient 1 u x (τ j)) →
      (∀ x ∈ H, G x = f x) → 2 ≤ p → MemLp g p volume → MemLp G p volume →
      q.HolderConjugate q' → ENNReal.ofReal (2 * q) ≤ p → 0 < ρ → ρ ≤ t → ball c t ⊆ H →
      UniformlyEllipticOn (ball c t) (fun _ => A) lam Lam →
      ⨍ x in ball c t, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ →
      ⨍ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ 2 ≤
        C * (ρ / t) ^ 2 * (⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y‖ ^ 2) +
          C * (t / ρ) ^ (n + 1) * ((⨍ x in ball c t, ‖G x‖ ^ 2) +
            ((2 * Lam) ^ (2 * q' - 1) * δ) ^ q'⁻¹ * (⨍ x in ball c t, ‖g x‖ ^ (2 * q)) ^ q⁻¹) := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hest⟩ := exists_setIntegral_ball_norm_sub_setAverage_sq_le (n := n)
    lam Lam
  set c₁ : ℝ := 2 * (n + 1) * (2 + 2 * (n + 1) * Lam / lam) ^ 2
  set c₂ : ℝ := 2 / lam ^ 2
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  set K₂' : ℝ := 2 * (n + 1) ^ 2 * K₂
  have hK₂' : 0 ≤ K₂' := by positivity
  refine ⟨K₁ + K₂' * (c₁ + 1 + 4 * Lam ^ 2 * c₂) + 1, by positivity, ?_⟩
  intro H u a A f G g w τ p c ρ t δ q q' ha ham heq hw hτ hτ2 hgH hGH h2p hgp hGp hq hqp hρ hρt
    hball hA hδ
  have ht : 0 < t := hρ.trans_le hρt
  have hLam : 0 ≤ Lam := hA.pos.le.trans hA.le
  have haK : ∀ x ∈ ball c t, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ 2 * Lam :=
    fun x hx => norm_matrixBilinearForm_sub_le_two_mul ha hA (hball hx) hx
  have : IsFiniteMeasure (volume.restrict (ball c t)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  -- The integral estimate, with the frozen right-hand side controlled by the equation.
  have hcon := setIntegral_contraction_sq_le measurableSet_ball (ham.mono_set hball) haK u hball
    (ae_restrict_of_ae_restrict_of_subset hball heq)
  have hF : 0 ≤ ∫ x in ball c t, f x ^ 2 := setIntegral_nonneg measurableSet_ball fun _ _ => by
    positivity
  have hI : ∫ x in ball c ρ, ‖g x - ⨍ y in ball c ρ, g y‖ ^ 2 ≤
      K₁ * (ρ / t) ^ (n + 1 + 2) * (∫ x in ball c t, ‖g x - ⨍ y in ball c t, g y‖ ^ 2) +
        K₂' * ((∫ x in ball c t, f x ^ 2) + ∫ x in ball c t,
          ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ^ 2 *
            ‖Wkp.iteratedGradient 1 u x‖ ^ 2) := by
    refine (hest u hτ2 hgH hA hball hρ hρt ((hgp.restrict _).mono_exponent h2p)).trans
      (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hcon hK₂).trans ?_))
    have hn : (1 : ℝ) ≤ (n + 1) ^ 2 := one_le_pow₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    simp only [K₂']
    nlinarith [mul_le_mul_of_nonneg_left hn (mul_nonneg hK₂ hF)]
  -- Pass to averages.
  have hV : 0 < volume.real (ball c t) :=
    ENNReal.toReal_pos (measure_ball_pos volume c ht).ne' measure_ball_lt_top.ne
  have hVρ : volume.real (ball c ρ) = (ρ / t) ^ (n + 1) * volume.real (ball c t) := by
    simp only [Measure.addHaar_real_ball_of_pos _ _ hρ, Measure.addHaar_real_ball_of_pos _ _ ht,
      finrank_euclideanSpace_fin, div_pow]
    field_simp
  have key := setAverage_le_of_setIntegral_le_add u hV (div_pos hρ ht) hVρ hball
    measurableSet_ball measure_ball_lt_top.ne hLam hK₂' hc₁ hc₂ (ham.mono_set hball) haK
    (ae_restrict_norm_iteratedGradient_sq_le u ha heq hw hτ hgH hball measurableSet_ball) h2p
    hgp hGp (fun x hx => hGH x (hball hx)) hq hqp hδ hI
  rw [inv_div] at key
  exact le_add_add_one_mul hK₁ (by positivity) (sq_nonneg _)
    (pow_nonneg (div_nonneg ht.le hρ.le) (n + 1)) (average_nonneg fun x => by positivity)
    (add_mul_rpow_setAverage_nonneg hLam ((average_nonneg fun x =>
      norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A)).trans hδ)) key

/-- **The column estimates add up.** If the components of `g` are the columns `D²u τⱼ` on `H`,
`‖τⱼ‖ ≤ 2`, and each column satisfies
`∫_S ‖D²u τⱼ - Pⱼ‖² ≤ C₀ k ∫_{S'} ‖D²u τⱼ‖² + C₀ ‖τⱼ‖² B` for sets `S, S' ⊆ H` of finite measure,
then `∫_S ‖g - P‖² ≤ C₀ k ∫_{S'} ‖g‖² + 4 (n + 1) C₀ B`. -/
private theorem setIntegral_norm_sub_sq_le_of_columns {H : Opens E} (u : Wkp volume H 2 2)
    {τ : Fin (n + 1) → E} (hτ2 : ∀ j, ‖τ j‖ ≤ 2) {g : E → V}
    (hgH : ∀ x ∈ H, ∀ j, g x j = Wkp.iteratedGradient 1 u x (τ j)) {S S' : Set E} (hSH : S ⊆ H)
    (hS'H : S' ⊆ H) (hSm : MeasurableSet S) (hS'm : MeasurableSet S') (hSf : volume S ≠ ⊤)
    (hS'f : volume S' ≠ ⊤) {P : V} {C₀ k B : ℝ} (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B)
    (hcol : ∀ j, ∫ x in S, ‖Wkp.iteratedGradient 1 u x (τ j) - P j‖ ^ 2 ≤
      C₀ * k * (∫ x in S', ‖Wkp.iteratedGradient 1 u x (τ j)‖ ^ 2) + C₀ * ‖τ j‖ ^ 2 * B) :
    ∫ x in S, ‖g x - P‖ ^ 2 ≤ C₀ * k * (∫ x in S', ‖g x‖ ^ 2) + 4 * (n + 1) * C₀ * B := by
  have hg0 := setIntegral_norm_sub_sq_eq_sum u hgH hS'H hS'm hS'f 0
  simp only [sub_zero, PiLp.zero_apply] at hg0
  rw [setIntegral_norm_sub_sq_eq_sum u hgH hSH hSm hSf P, hg0, Finset.mul_sum]
  calc _ ≤ ∑ j : Fin (n + 1), (C₀ * k * (∫ x in S', ‖Wkp.iteratedGradient 1 u x (τ j)‖ ^ 2) +
        4 * C₀ * B) := by
        refine Finset.sum_le_sum fun j _ => (hcol j).trans (add_le_add le_rfl ?_)
        have hτ4 : ‖τ j‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (τ j), hτ2 j]
        rw [mul_assoc C₀]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hτ4 hB) hC₀).trans_eq
          (by ring)
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

/-- **The boundary step.** On a half-ball `B(z, s) ∩ H` centred on the boundary hyperplane, the
square mean oscillation of a field `g` whose components are the tangential columns `D²u τⱼ` on
`H`, measured from a field `P` whose components are multiples of `ν`, decays in the form the
boundary sharp function method consumes. The reflection `R` in `ν^⊥`, applied to each component,
sends `P` to `-P`. -/
private theorem exists_boundary_step {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {H : Opens E} {u : Wkp volume H 2 2} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {f G : E → ℝ} {g : E → V} {w ν : E}
      {τ : Fin (n + 1) → E} {c₀ : ℝ} {p : ℝ≥0∞} {z : E} {s r δ q q' : ℝ},
      UniformlyEllipticOn H a lam Lam → AEStronglyMeasurable a (volume.restrict H) →
      (∀ᵐ x ∂volume.restrict H, ∑ i, ∑ j, a x i j *
        ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
          f x) →
      ‖w‖ = 1 → (∀ j, τ j = EuclideanSpace.single j 1 - ⟪EuclideanSpace.single j 1, w⟫_ℝ • w) →
      (∀ j, ‖τ j‖ ≤ 2) → (∀ j, ⟪τ j, ν⟫_ℝ = 0) → ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      Wkp.firstOrder 1 u ∈ w1p0Submodule volume H 2 →
      (∀ x ∈ H, ∀ j, g x j = Wkp.iteratedGradient 1 u x (τ j)) → (∀ x ∈ H, G x = f x) →
      2 ≤ p → MemLp g p volume → MemLp G p volume → q.HolderConjugate q' →
      ENNReal.ofReal (2 * q) ≤ p → ⟪z, ν⟫_ℝ = c₀ → 0 < s → s ≤ r →
      UniformlyEllipticOn (ball z r) (fun _ => A) lam Lam →
      ⨍ x in ball z r ∩ H, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ →
      ∃ P : V, LinearIsometryEquiv.piLpCongrRight 2 (fun _ => (ℝ ∙ ν)ᗮ.reflection) P = -P ∧
        ⨍ x in ball z s ∩ H, ‖g x - P‖ ^ 2 ≤
          C * (s / r) ^ 2 * (⨍ x in ball z r ∩ H, ‖g x‖ ^ 2) +
            C * (r / s) ^ (n + 1) * ((⨍ x in ball z r ∩ H, ‖G x‖ ^ 2) +
              ((2 * Lam) ^ (2 * q' - 1) * δ) ^ q'⁻¹ *
                (⨍ x in ball z r ∩ H, ‖g x‖ ^ (2 * q)) ^ q⁻¹) := by
  obtain ⟨C₀, hC₀, hcol⟩ :=
  exists_setIntegral_ball_inter_norm_iteratedGradient_apply_sub_inner_setAverage_div_smul_sq_le_add
      (n := n) (Lam := Lam) hlam
  set c₁ : ℝ := 2 * (n + 1) * (2 + 2 * (n + 1) * Lam / lam) ^ 2
  set c₂ : ℝ := 2 / lam ^ 2
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  set K₂ : ℝ := 4 * (n + 1) * C₀
  have hK₂ : 0 ≤ K₂ := by positivity
  refine ⟨C₀ + K₂ * (c₁ + 1 + 4 * Lam ^ 2 * c₂) + 1, by positivity, ?_⟩
  intro H u a A f G g w ν τ c₀ p z s r δ q q' ha ham heq hw hτ hτ2 hτν hν hH hu0 hgH hGH h2p hgp
    hGp hq hqp hz hs hsr hA hδ
  have hr : 0 < r := hs.trans_le hsr
  have hLam : 0 ≤ Lam := hA.pos.le.trans hA.le
  set Sr := ball z r ∩ (H : Set E)
  have hSrm : MeasurableSet Sr := measurableSet_ball.inter H.isOpen.measurableSet
  have hSf (t : ℝ) : volume (ball z t ∩ (H : Set E)) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  have haK : ∀ x ∈ Sr, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ 2 * Lam :=
    fun x hx => norm_matrixBilinearForm_sub_le_two_mul ha hA hx.2 hx.1
  set P : V := WithLp.toLp 2 fun j =>
    (⟪⨍ y in ball z s ∩ H, Wkp.iteratedGradient 1 u y (τ j), ν⟫_ℝ / ‖ν‖ ^ 2) • ν
  refine ⟨P, ?_, ?_⟩
  · ext j
    simp [P, Submodule.reflection_orthogonalComplement_singleton_eq_neg]
  -- The integral estimate, column by column.
  have hI := setIntegral_norm_sub_sq_le_of_columns u hτ2 hgH inter_subset_right inter_subset_right
    (measurableSet_ball.inter H.isOpen.measurableSet) hSrm (hSf s) (hSf r) (P := P)
    (k := (s / r) ^ (n + 3)) (B := (∫ x in Sr, f x ^ 2) + ∫ x in Sr,
      ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ^ 2 * ‖Wkp.iteratedGradient 1 u x‖ ^ 2)
    hC₀.le (add_nonneg (setIntegral_nonneg hSrm fun _ _ => by positivity)
      (setIntegral_nonneg hSrm fun _ _ => by positivity)) fun j => by
      simpa only [zero_smul, sub_zero] using hcol hA (ham.mono_set inter_subset_right) haK hν hH
        hz (hτν j) hu0 (ae_restrict_of_ae_restrict_of_subset inter_subset_right heq) hs hsr 0
  -- Pass to averages over the half-balls.
  have hHs (t : ℝ) : {y | c₀ < ⟪y, ν⟫_ℝ} ∩ ball z t = ball z t ∩ H := by
    ext; simp [hH, and_comm]
  have hV := volume.addHaar_real_setOf_lt_inner_inter_ball_pos hν hz hr
  have hVs := volume.addHaar_real_setOf_lt_inner_inter_ball_eq_div_pow_mul hν hz hs.le hr
  simp only [hHs, finrank_euclideanSpace_fin] at hV hVs
  have key := setAverage_le_of_setIntegral_le_add u hV (div_pos hs hr) hVs inter_subset_right hSrm
    (hSf r) hLam hK₂ hc₁ hc₂ (ham.mono_set inter_subset_right) haK
    (ae_restrict_norm_iteratedGradient_sq_le u ha heq hw hτ hgH inter_subset_right hSrm) h2p hgp
    hGp (fun x hx => hGH x hx.2) hq hqp hδ hI
  rw [inv_div] at key
  exact le_add_add_one_mul hC₀.le (by positivity) (sq_nonneg _)
    (pow_nonneg (div_nonneg hr.le hs.le) (n + 1))
    (average_nonneg fun x => by positivity)
    (add_mul_rpow_setAverage_nonneg hLam ((average_nonneg fun x =>
      norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A)).trans hδ)) key

/-- **The right-hand side is in `Lᵖ` with the Hessian.** If `u ∈ W^{2,2}(H)` solves
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on `H`, with `a` measurable and uniformly elliptic there and
`D²u ∈ Lᵖ(H)`, then `f ∈ Lᵖ(H)`, since `|∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu| ≤ (n + 1) Λ ‖D²u‖`. -/
private theorem memLp_of_sum_mul_inner_eq {H : Opens E} (u : Wkp volume H 2 2)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {f : E → ℝ} {lam Lam : ℝ} {p : ℝ≥0∞}
    (ham : AEStronglyMeasurable a (volume.restrict H)) (ha : UniformlyEllipticOn H a lam Lam)
    (heq : ∀ᵐ x ∂volume.restrict H, ∑ i, ∑ j, a x i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        f x)
    (hD2 : MemLp (Wkp.iteratedGradient 1 u : E → E →L[ℝ] E) p (volume.restrict H)) :
    MemLp f p (volume.restrict H) := by
  have hm : AEStronglyMeasurable (fun x => ∑ i, ∑ j, a x i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ)
      (volume.restrict H) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _
      fun j _ => ((by fun_prop : Continuous fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ =>
        M i j).comp_aestronglyMeasurable ham).mul ((by fun_prop : Continuous fun S : E →L[ℝ] E =>
          ⟪S (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ).comp_aestronglyMeasurable
            hD2.aestronglyMeasurable)
  refine hD2.of_le_mul (c := (n + 1) * Lam) (hm.congr heq) ?_
  filter_upwards [heq, ae_restrict_mem H.isOpen.measurableSet] with x hx hxH
  rw [← hx, ← Matrix.contraction_apply, Real.norm_eq_abs]
  have h := Matrix.abs_contraction_le_mul_norm_matrixBilinearForm_mul_norm (a x)
    (Wkp.iteratedGradient 1 u x)
  push_cast at h
  exact h.trans (by gcongr; exact ha.opNorm_matrixBilinearForm_le hxH)

/-- **The odd reflection of the tangential columns.** If `D²u ∈ Lᵖ(H)`, `1 ≤ p`, there is a field
`g ∈ Lᵖ(ℝ^{n+1}; ℓ²)` whose components are the columns `D²u τⱼ` on `H` and which is odd under the
reflection `σ` in the boundary hyperplane, `g ∘ σ = -T ∘ g`, for the involution `T` applying the
reflection in `ν^⊥` to each component. -/
private theorem exists_columns_reflection {H : Opens E} (u : Wkp volume H 2 2) {ν : E} {c₀ : ℝ}
    (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (τ : Fin (n + 1) → E) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hD2 : MemLp (Wkp.iteratedGradient 1 u : E → E →L[ℝ] E) p (volume.restrict H)) :
    ∃ g : E → V, (∀ x ∈ H, ∀ j, g x j = Wkp.iteratedGradient 1 u x (τ j)) ∧
      (∀ x, g (hyperplaneReflection ν c₀ x) =
        -LinearIsometryEquiv.piLpCongrRight 2 (fun _ => (ℝ ∙ ν)ᗮ.reflection) (g x)) ∧
      MemLp g p volume := by
  set colL : (E →L[ℝ] E) →L[ℝ] V :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (n + 1) => E).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j => ContinuousLinearMap.apply ℝ E (τ j))
  obtain ⟨g, hgH, hgσ, hgp, -⟩ := exists_eqOn_and_comp_hyperplaneReflection_eq_neg_and_memLp
    (H := (H : Set E)) hν hH
    (T := LinearIsometryEquiv.piLpCongrRight 2 fun _ => (ℝ ∙ ν)ᗮ.reflection)
    (fun v => by ext j; simp [Submodule.reflection_reflection]) hp (colL.comp_memLp' hD2)
  refine ⟨g, fun x hx j => ?_, hgσ, hgp⟩
  rw [hgH hx]
  rfl

/-- **The Hessian is dominated by the columns and the datum in `Lᵖ`.** With `g` as in
`exists_columns_reflection` and `κ = (2 + 2 (n + 1) Λ / λ) (n + 1)`,
`‖D²u‖_{Lᵖ(H)} ≤ κ ‖g‖_{Lᵖ} + λ⁻¹ ‖f‖_{Lᵖ(H)}`. -/
private theorem eLpNorm_iteratedGradient_le {H : Opens E} (u : Wkp volume H 2 2)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {f : E → ℝ} {lam Lam : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (ha : UniformlyEllipticOn H a lam Lam)
    (heq : ∀ᵐ x ∂volume.restrict H, ∑ i, ∑ j, a x i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        f x)
    {w : E} (hw : ‖w‖ = 1) {τ : Fin (n + 1) → E}
    (hτ : ∀ j, τ j = EuclideanSpace.single j 1 - ⟪EuclideanSpace.single j 1, w⟫_ℝ • w)
    {g : E → V} (hgH : ∀ x ∈ H, ∀ j, g x j = Wkp.iteratedGradient 1 u x (τ j))
    (hgp : MemLp g p volume) (hfp : MemLp f p (volume.restrict H))
    (hD2 : MemLp (Wkp.iteratedGradient 1 u : E → E →L[ℝ] E) p (volume.restrict H)) :
    eLpNorm (Wkp.iteratedGradient 1 u : E → E →L[ℝ] E) p (volume.restrict H) ≤
      ‖(2 + 2 * (n + 1) * Lam / lam) * (n + 1)‖ₑ * eLpNorm g p volume +
        ‖lam⁻¹‖ₑ * eLpNorm f p (volume.restrict H) := by
  have hc : 0 ≤ 2 + 2 * (n + 1) * Lam / lam :=
    have := ha.pos
    have : 0 ≤ Lam := ha.pos.le.trans ha.le
    by positivity
  have hdom : ∀ᵐ x ∂volume.restrict H, ‖Wkp.iteratedGradient 1 u x‖ ≤
      (((2 + 2 * (n + 1) * Lam / lam) * (n + 1)) • (fun x => ‖g x‖) +
        lam⁻¹ • fun x => ‖f x‖) x := by
    filter_upwards [ae_norm_iteratedGradient_le u ha heq hw hτ,
      ae_restrict_mem H.isOpen.measurableSet] with x hx hxH
    have hsum : ∑ j, ‖Wkp.iteratedGradient 1 u x (τ j)‖ ≤ (n + 1) * ‖g x‖ := by
      calc ∑ j, ‖Wkp.iteratedGradient 1 u x (τ j)‖ = ∑ j, ‖g x j‖ := by
            simp only [hgH x hxH]
        _ ≤ ∑ _j : Fin (n + 1), ‖g x‖ := Finset.sum_le_sum fun j _ => PiLp.norm_apply_le _ j
        _ = (n + 1) * ‖g x‖ := by simp
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_left hsum hc, div_eq_inv_mul (|f x|) lam]
  refine (eLpNorm_mono_ae_real hD2.aestronglyMeasurable hdom).trans
    ((eLpNorm_add_le hp).trans ?_)
  rw [eLpNorm_const_smul, eLpNorm_const_smul, eLpNorm_norm _ hfp.aestronglyMeasurable,
    eLpNorm_norm _ hgp.aestronglyMeasurable.restrict]
  gcongr
  exact Measure.restrict_le_self

/-- **The `W^{2,p}` estimate up to a flat boundary for coefficients of small mean oscillation.**
Let `2 < p < ∞` and `0 < λ ≤ Λ`. There are constants `C` and `δ > 0`, depending only on `n`, `p`,
`λ` and `Λ`, with the following property. Let `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, and let `a` be
a measurable coefficient matrix, uniformly elliptic with constants `λ, Λ` on `H`, of small mean
oscillation on the half-balls: for every ball `B` centred in the closed half-space
`{c₀ ≤ ⟪x, ν⟫}`, some constant matrix `A`, uniformly elliptic with constants `λ, Λ`, has
`⨍_{B ∩ H} ‖a - A‖ ≤ δ`. Let `u ∈ W^{2,2}(H)` have zero boundary values, in the sense that its
first-order part lies in `H¹₀(H)`, and solve `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere in `H`, with
`D²u ∈ Lᵖ(H)`. Then `f ∈ Lᵖ(H)`, and

`‖D²u‖_{Lᵖ(H)} ≤ C ‖f‖_{Lᵖ(H)}`.

Neither continuity nor symmetry of `a` is assumed, and the frozen matrices `A` need not be
invariant under the reflection in the boundary hyperplane. -/
theorem exists_eLpNorm_iteratedGradient_le_of_setAverage_inter_le {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ∞) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
        AEStronglyMeasurable a (volume.restrict H) → UniformlyEllipticOn H a lam Lam →
        (∀ (c : E) (r : ℝ), c₀ ≤ ⟪c, ν⟫_ℝ → 0 < r →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r ∩ H, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
        ∀ (u : Wkp volume H 2 2) (f : E → ℝ),
          Wkp.firstOrder 1 u ∈ w1p0Submodule volume H 2 →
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
  obtain ⟨CI, hCI, hint⟩ := exists_interior_step (n := n) hlam Lam
  obtain ⟨CB, hCB, hbdry⟩ := exists_boundary_step (n := n) hlam Lam
  obtain ⟨C, δ, hδ, h⟩ := exists_eLpNorm_le_of_forall_setAverage_ball_inter_norm_sub_sq_le
    (n := n) («V» := V) (W := ℝ) hp hp_top hCI hCB (by linarith : (0 : ℝ) ≤ 2 * Lam)
  set κ : ℝ := (2 + 2 * (n + 1) * Lam / lam) * (n + 1)
  refine ⟨(‖κ‖ₑ * (2 * C) + ‖lam⁻¹‖ₑ).toNNReal, δ, hδ, ?_⟩
  intro H ν c₀ a hν hH ham ha hosc u f hu0 heq hD2
  have hfp := memLp_of_sum_mul_inner_eq u ham ha heq hD2
  -- The unit normal `w` and the tangential parts `τⱼ = eⱼ - ⟪eⱼ, w⟫ w` of the coordinate vectors.
  set w := ‖ν‖⁻¹ • ν
  have hw : ‖w‖ = 1 := norm_smul_inv_norm hν
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin (n + 1) → E, ∀ j,
      τ j = EuclideanSpace.single j 1 - ⟪EuclideanSpace.single j 1, w⟫_ℝ • w := ⟨_, fun _ => rfl⟩
  have hτν : ∀ j, ⟪τ j, ν⟫_ℝ = 0 := fun j => hτ j ▸ inner_single_sub_inner_smul_eq_zero hν j
  have hτ2 : ∀ j, ‖τ j‖ ≤ 2 := fun j => hτ j ▸ norm_single_sub_inner_smul_le_two hw j
  -- The odd reflections `g` of the tangential columns and `G` of `f`.
  obtain ⟨g, hgH', hgσ, hgp⟩ := exists_columns_reflection u hν hH τ (one_le_two.trans hp.le) hD2
  obtain ⟨G, hGH, hGσ, hGp, hGle⟩ := exists_eqOn_and_comp_hyperplaneReflection_eq_neg_and_memLp
    (H := (H : Set E)) hν hH (T := LinearIsometryEquiv.refl ℝ ℝ) (fun _ => rfl)
    (one_le_two.trans hp.le) hfp
  -- The boundary sharp function method applies to `g`, by the interior and boundary steps.
  have hg := h (H := (H : Set E)) hν hH (fun v => by ext j; simp [Submodule.reflection_reflection])
    hgσ (fun x => by rw [hGσ, norm_neg, LinearIsometryEquiv.norm_map]) hgp hGp
    (fun q q' hq hqp c ρ t hρ hρt hball => by
      obtain ⟨A, hA, hδA⟩ :=
        hosc c t ((hH c).1 (hball (mem_ball_self (hρ.trans_le hρt)))).le (hρ.trans_le hρt)
      rw [inter_eq_left.2 hball] at hδA
      exact hint ha ham heq hw hτ hτ2 hgH' (fun x hx => hGH hx) hp.le hgp hGp hq hqp hρ hρt
        hball hA hδA)
    (fun q q' hq hqp z s r hz hs hsr => by
      obtain ⟨A, hA, hδA⟩ := hosc z r hz.ge (hs.trans_le hsr)
      exact hbdry ha ham heq hw hτ hτ2 hτν hν hH hu0 hgH' (fun x hx => hGH hx) hp.le hgp hGp hq
        hqp hz hs hsr hA hδA)
  have hD := eLpNorm_iteratedGradient_le u (one_le_two.trans hp.le) ha heq hw hτ hgH' hgp hfp hD2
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
