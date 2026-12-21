/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic
public import TauCeti.Analysis.Sobolev.W1p.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Complex divergence-form elliptic operators and Kato's first representation theorem

Let `ι` be a finite index type and `A : ℝ^ι → Matrix ι ι ℂ` a bounded measurable matrix-valued
function satisfying the uniform ellipticity (accretivity) and boundedness conditions

`λ ‖ξ‖² ≤ Re ⟪A(x) ξ, ξ⟫_ℂ`  and  `‖⟪A(x) ξ, ζ⟫_ℂ‖ ≤ Λ ‖ξ‖ ‖ζ‖`

for almost every `x ∈ ℝ^ι` and all `ξ, ζ ∈ ℂ^ι`, where `0 < λ ≤ Λ`.

This file constructs the complex divergence-form operator `L = -div(A ∇)` on `L²(ℝ^ι; ℂ)`,
proves Kato's first representation theorem for its sesquilinear form, and establishes the uniform
`L²` bounds and operator identities for the scaled resolvent `(1 + t² L)⁻¹`, the divergence
resolvent `(1 + t² L)⁻¹ (t div)`, and the Kato reduction operator `θ_t = -(1 + t² L)⁻¹ (t div A)`.

## Main declarations

* `TauCeti.PDE.IsUniformlyEllipticComplex`: the uniform ellipticity and boundedness predicate on
  `A`, closed under pointwise conjugate transpose `Aᴴ`
  (`IsUniformlyEllipticComplex.conjTranspose`).
* `TauCeti.PDE.katoForm`: the bounded accretive sesquilinear form
  `J_A(u, v) = ∫ ⟪A(x) ∇u(x), ∇v(x)⟫_ℂ dx` on `ComplexW12 volume ⊤`, with sectorial numerical
  range `|arg J_A(u, u)| ≤ arccos(λ / Λ) < π / 2`.
* `TauCeti.PDE.katoOperator`: Kato's first representation theorem for `J_A`, realizing
  `L = -div(A ∇)` as a closed, densely defined, accretive, injective (when `Nonempty ι`)
  unbounded operator on `L²(ℝ^ι; ℂ)` via `ContinuousLinearMap.closedFormOperator`, with
  resolvent `(s + L)⁻¹` of norm at most `s⁻¹` for every `s > 0`.
* `TauCeti.PDE.scaledResolventW12` and `TauCeti.PDE.scaledResolvent`: the scaled resolvent
  `(1 + t² L)⁻¹` for `t > 0`, with uniform bounds `‖(1 + t² L)⁻¹‖ ≤ 1` and
  `‖t ∇(1 + t² L)⁻¹‖ ≤ λ⁻¹/²`, and adjoint reciprocity
  `⟪(1 + t² L_A)⁻¹ f, g⟫ = ⟪f, (1 + t² L_{Aᴴ})⁻¹ g⟫`.
* `TauCeti.PDE.divResolventW12` and `TauCeti.PDE.divResolvent`: the divergence resolvent
  `(1 + t² L)⁻¹ (t div)` for `t > 0`, with uniform bounds `‖(1 + t² L)⁻¹ (t div)‖ ≤ (2 √λ)⁻¹`
  and `‖t ∇(1 + t² L)⁻¹ (t div)‖ ≤ λ⁻¹`.
* `TauCeti.PDE.thetaOp`: the Kato reduction operator `θ_t = -(1 + t² L)⁻¹ (t div A)` with the
  identity `θ_t (∇u) = t⁻¹ (u - (1 + t² L)⁻¹ u)` for all `u ∈ W^{1,2}(ℝ^ι)`
  (`TauCeti.PDE.thetaOp_gradient`).

## References

* P. Auscher, S. Hofmann, M. Lacey, A. McIntosh, Ph. Tchamitchian, *The solution of the Kato
  square root problem for second order elliptic operators on `ℝⁿ`*, Ann. of Math. 156 (2002),
  633–654.
* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter VI.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Shorthand for the whole-space measure `volume.restrict (⊤ : Opens (EuclideanSpace ℝ ι))`. -/
abbrev wholeSpaceMeasure (ι : Type*) [Fintype ι] : Measure (EuclideanSpace ℝ ι) :=
  volume.restrict (⊤ : Opens (EuclideanSpace ℝ ι))

/-- The whole-space restricted measure equals Lebesgue `volume`. -/
@[simp]
theorem wholeSpaceMeasure_eq_volume (ι : Type*) [Fintype ι] :
    wholeSpaceMeasure ι = (volume : Measure (EuclideanSpace ℝ ι)) := by
  rw [wholeSpaceMeasure, Opens.coe_top, Measure.restrict_univ]

/-- Uniform ellipticity (accretivity) and boundedness of a measurable complex matrix-valued
coefficient function `A : ℝ^ι → Matrix ι ι ℂ` with constants `0 < lam ≤ Lam`. -/
structure IsUniformlyEllipticComplex (A : EuclideanSpace ℝ ι → Matrix ι ι ℂ) (lam Lam : ℝ) :
    Prop where
  /-- Each matrix entry `x ↦ A x i j` is a.e. measurable with respect to Lebesgue measure. -/
  aemeasurable : ∀ i j, AEMeasurable (fun x => A x i j) volume
  /-- The ellipticity constant `lam` is strictly positive. -/
  lam_pos : 0 < lam
  /-- The ellipticity constant does not exceed the upper bound `Lam`. -/
  lam_le_Lam : lam ≤ Lam
  /-- Pointwise a.e. uniform accretivity `lam ‖ξ‖² ≤ Re ⟪A(x) ξ, ξ⟫`. -/
  accretive : ∀ᵐ x ∂volume, ∀ ξ : EuclideanSpace ℂ ι,
    lam * ‖ξ‖ ^ 2 ≤ (⟪Matrix.toEuclideanLin (A x) ξ, ξ⟫_ℂ).re
  /-- Pointwise a.e. uniform boundedness `‖⟪A(x) ξ, ζ⟫‖ ≤ Lam ‖ξ‖ ‖ζ‖`. -/
  bounded : ∀ᵐ x ∂volume, ∀ ξ ζ : EuclideanSpace ℂ ι,
    ‖⟪Matrix.toEuclideanLin (A x) ξ, ζ⟫_ℂ‖ ≤ Lam * ‖ξ‖ * ‖ζ‖

namespace IsUniformlyEllipticComplex

variable {A : EuclideanSpace ℝ ι → Matrix ι ι ℂ} {lam Lam : ℝ}

/-- `Lam` is positive. -/
theorem Lam_pos (hA : IsUniformlyEllipticComplex A lam Lam) : 0 < Lam :=
  lt_of_lt_of_le hA.lam_pos hA.lam_le_Lam

/-- Pointwise operator norm bound `‖A(x) ξ‖ ≤ Λ ‖ξ‖` almost everywhere. -/
theorem norm_toEuclideanLin_ae (hA : IsUniformlyEllipticComplex A lam Lam) :
    ∀ᵐ x ∂volume, ∀ ξ : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanLin (A x) ξ‖ ≤ Lam * ‖ξ‖ := by
  filter_upwards [hA.bounded] with x hx ξ
  by_cases h0 : Matrix.toEuclideanLin (A x) ξ = 0
  · rw [h0, norm_zero]
    exact mul_nonneg hA.Lam_pos.le (norm_nonneg _)
  · have hpos : 0 < ‖Matrix.toEuclideanLin (A x) ξ‖ := norm_pos_iff.mpr h0
    have hsq : ‖Matrix.toEuclideanLin (A x) ξ‖ ^ 2 ≤
        Lam * ‖ξ‖ * ‖Matrix.toEuclideanLin (A x) ξ‖ := by
      have h := hx ξ (Matrix.toEuclideanLin (A x) ξ)
      rwa [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _)] at h
    nlinarith

/-- Inner product adjoint identity for `Matrix.toEuclideanLin`. -/
theorem inner_toEuclideanLin_conjTranspose (M : Matrix ι ι ℂ)
    (ξ ζ : EuclideanSpace ℂ ι) :
    ⟪Matrix.toEuclideanLin Mᴴ ξ, ζ⟫_ℂ = ⟪ξ, Matrix.toEuclideanLin M ζ⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Pi.star_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
    star_star,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The pointwise conjugate transpose `Aᴴ` is uniformly elliptic with the same constants
`lam` and `Lam`. -/
theorem conjTranspose (hA : IsUniformlyEllipticComplex A lam Lam) :
    IsUniformlyEllipticComplex (fun x => (A x)ᴴ) lam Lam where
  aemeasurable := fun i j =>
    Complex.continuous_conj.measurable.comp_aemeasurable (hA.aemeasurable j i)
  lam_pos := hA.lam_pos
  lam_le_Lam := hA.lam_le_Lam
  accretive := by
    filter_upwards [hA.accretive] with x hx ξ
    rw [inner_toEuclideanLin_conjTranspose, ← inner_conj_symm, Complex.conj_re]
    exact hx ξ
  bounded := by
    filter_upwards [hA.bounded] with x hx ξ ζ
    rw [inner_toEuclideanLin_conjTranspose, ← inner_conj_symm, Complex.norm_conj]
    have h := hx ζ ξ
    linarith

/-- Pointwise multiplication by `A` preserves `MemLp · 2`. -/
private theorem memLp_toEuclideanLin (hA : IsUniformlyEllipticComplex A lam Lam)
    (F : Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι)) :
    MemLp (fun x => Matrix.toEuclideanLin (A x) (F x)) 2 (wholeSpaceMeasure ι) := by
  have hmeas : AEStronglyMeasurable
      (fun x => Matrix.toEuclideanLin (A x) (F x)) (wholeSpaceMeasure ι) := by
    have hcoord : ∀ i : ι, AEStronglyMeasurable
        (fun x => (Matrix.toEuclideanLin (A x) (F x)).ofLp i) (wholeSpaceMeasure ι) := by
      intro i
      have heq : (fun x => (Matrix.toEuclideanLin (A x) (F x)).ofLp i) =
          fun x => ∑ j : ι, A x i j * (F x).ofLp j := by
        ext x
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [heq]
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
      have hAij : AEStronglyMeasurable (fun x => A x i j) (wholeSpaceMeasure ι) := by
        rw [wholeSpaceMeasure_eq_volume]
        exact (hA.aemeasurable i j).aestronglyMeasurable
      have hFj : AEStronglyMeasurable (fun x => (F x).ofLp j) (wholeSpaceMeasure ι) :=
        (PiLp.continuous_apply 2 (fun _ : ι => ℂ) j).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable F)
      exact hAij.mul hFj
    exact (PiLp.continuous_toLp 2 (fun _ : ι => ℂ)).comp_aestronglyMeasurable
      (aemeasurable_pi_iff.mpr fun i => (hcoord i).aemeasurable).aestronglyMeasurable
  have hacc : ∀ᵐ x ∂wholeSpaceMeasure ι,
      ∀ ξ : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanLin (A x) ξ‖ ≤ Lam * ‖ξ‖ := by
    simpa only [wholeSpaceMeasure_eq_volume] using hA.norm_toEuclideanLin_ae
  exact ((Lp.memLp F).norm.const_mul Lam).mono' hmeas (by
    filter_upwards [hacc] with x hx
    exact hx (F x))

/-- Pointwise multiplication by `A` preserves `L²(ℝ^ι; ℂ^ι)` and has norm at most `Λ`. -/
def mulLpL (hA : IsUniformlyEllipticComplex A lam Lam) :
    Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι) →L[ℂ]
      Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι) :=
  LinearMap.mkContinuous
    { toFun F := (hA.memLp_toEuclideanLin F).toLp _
      map_add' F G := by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hA.memLp_toEuclideanLin (F + G)),
          MemLp.coeFn_toLp (hA.memLp_toEuclideanLin F),
          MemLp.coeFn_toLp (hA.memLp_toEuclideanLin G),
          Lp.coeFn_add F G,
          Lp.coeFn_add ((hA.memLp_toEuclideanLin F).toLp _)
            ((hA.memLp_toEuclideanLin G).toLp _)] with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, map_add]
      map_smul' c F := by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hA.memLp_toEuclideanLin (c • F)),
          MemLp.coeFn_toLp (hA.memLp_toEuclideanLin F),
          Lp.coeFn_smul c F,
          Lp.coeFn_smul c ((hA.memLp_toEuclideanLin F).toLp _)] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, map_smul] }
    Lam (fun F => by
      -- Unfold LinearMap.mkContinuous application to bound the L² norm by Λ ‖F‖.
      change ‖(hA.memLp_toEuclideanLin F).toLp _‖ ≤ Lam * ‖F‖
      have hacc : ∀ᵐ x ∂wholeSpaceMeasure ι,
          ∀ ξ : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanLin (A x) ξ‖ ≤ Lam * ‖ξ‖ := by
        simpa only [wholeSpaceMeasure_eq_volume] using hA.norm_toEuclideanLin_ae
      have hsq : ‖(hA.memLp_toEuclideanLin F).toLp _‖ ^ 2 ≤ (Lam * ‖F‖) ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq, mul_pow, ← Lp.integral_norm_sq_eq_norm_sq F,
          ← integral_const_mul]
        refine integral_mono_ae ((Lp.memLp _).norm.integrable_sq)
          (((Lp.memLp F).norm.integrable_sq).const_mul _) ?_
        filter_upwards [MemLp.coeFn_toLp (hA.memLp_toEuclideanLin F), hacc] with x h1 hx
        rw [h1]
        have h2 := hx (F x)
        have hneg : -(Lam * ‖F x‖) ≤ ‖Matrix.toEuclideanLin (A x) (F x)‖ := by
          linarith [norm_nonneg (Matrix.toEuclideanLin (A x) (F x)),
            mul_nonneg hA.Lam_pos.le (norm_nonneg (F x))]
        have h := sq_le_sq' hneg h2
        linarith [mul_pow Lam ‖F x‖ 2]
      nlinarith [norm_nonneg ((hA.memLp_toEuclideanLin F).toLp _),
        mul_nonneg hA.Lam_pos.le (norm_nonneg F)])

/-- Pointwise a.e. formula for `hA.mulLpL F`. -/
theorem mulLpL_apply_ae (hA : IsUniformlyEllipticComplex A lam Lam)
    (F : Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι)) :
    ∀ᵐ x ∂wholeSpaceMeasure ι, hA.mulLpL F x = Matrix.toEuclideanLin (A x) (F x) :=
  MemLp.coeFn_toLp (hA.memLp_toEuclideanLin F)

/-- Operator norm bound `‖hA.mulLpL F‖ ≤ Λ ‖F‖`. -/
theorem norm_mulLpL_apply_le (hA : IsUniformlyEllipticComplex A lam Lam)
    (F : Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι)) :
    ‖hA.mulLpL F‖ ≤ Lam * ‖F‖ := by
  have hnorm : ‖hA.mulLpL‖ ≤ Lam := by
    unfold mulLpL
    exact LinearMap.mkContinuous_norm_le _ hA.Lam_pos.le _
  exact (hA.mulLpL.le_opNorm F).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg F))

/-- Adjoint identity for `mulLpL`: `⟪hA.mulLpL F, G⟫ = ⟪F, hA.conjTranspose.mulLpL G⟫`. -/
theorem inner_mulLpL (hA : IsUniformlyEllipticComplex A lam Lam)
    (F G : Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι)) :
    ⟪hA.mulLpL F, G⟫_ℂ = ⟪F, hA.conjTranspose.mulLpL G⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hA.mulLpL_apply_ae F, hA.conjTranspose.mulLpL_apply_ae G] with x h1 h2
  rw [h1, h2, ← inner_toEuclideanLin_conjTranspose, Matrix.conjTranspose_conjTranspose]

end IsUniformlyEllipticComplex

/-! ### The sesquilinear form `J_A` -/

section Form

variable {A : EuclideanSpace ℝ ι → Matrix ι ι ℂ} {lam Lam : ℝ}

/-- The sesquilinear form `J_A(u, v) = ⟪A ∇u, ∇v⟫_{L²}` on `ComplexW12 volume ⊤`,
conjugate-linear in `u` and linear in `v`. -/
def katoForm (hA : IsUniformlyEllipticComplex A lam Lam) :
    ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤ →L⋆[ℂ]
      ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤ →L[ℂ] ℂ :=
  ((ContinuousLinearMap.compL ℂ _ _ ℂ).flip ComplexW12.gradient).comp
    ((innerSL ℂ (E := Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι))).comp
      (hA.mulLpL.comp ComplexW12.gradient))

/-- Evaluation of `katoForm` as the `L²` inner product `⟪A ∇u, ∇v⟫`. -/
theorem katoForm_apply (hA : IsUniformlyEllipticComplex A lam Lam)
    (u v : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    katoForm hA u v = ⟪hA.mulLpL (ComplexW12.gradient u), ComplexW12.gradient v⟫_ℂ :=
  (rfl)

/-- Integral formula `J_A(u, v) = ∫ ⟪A(x) ∇u(x), ∇v(x)⟫_ℂ dx`. -/
theorem katoForm_eq_integral (hA : IsUniformlyEllipticComplex A lam Lam)
    (u v : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    katoForm hA u v =
      ∫ x, ⟪Matrix.toEuclideanLin (A x) (ComplexW12.gradient u x),
        ComplexW12.gradient v x⟫_ℂ ∂wholeSpaceMeasure ι := by
  rw [katoForm_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hA.mulLpL_apply_ae (ComplexW12.gradient u)] with x hx
  rw [hx]

/-- Upper bound `‖J_A(u, v)‖ ≤ Λ ‖∇u‖₂ ‖∇v‖₂`. -/
theorem norm_katoForm_apply_le (hA : IsUniformlyEllipticComplex A lam Lam)
    (u v : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    ‖katoForm hA u v‖ ≤ Lam * ‖ComplexW12.gradient u‖ * ‖ComplexW12.gradient v‖ := by
  rw [katoForm_apply]
  calc
    ‖⟪hA.mulLpL (ComplexW12.gradient u), ComplexW12.gradient v⟫_ℂ‖
        ≤ ‖hA.mulLpL (ComplexW12.gradient u)‖ * ‖ComplexW12.gradient v‖ := norm_inner_le_norm _ _
    _ ≤ Lam * ‖ComplexW12.gradient u‖ * ‖ComplexW12.gradient v‖ := by
      gcongr
      exact hA.norm_mulLpL_apply_le _

/-- Accretivity lower bound `λ ‖∇u‖₂² ≤ Re J_A(u, u)`. -/
theorem mul_norm_gradient_sq_le_re_katoForm (hA : IsUniformlyEllipticComplex A lam Lam)
    (u : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    lam * ‖ComplexW12.gradient u‖ ^ 2 ≤ (katoForm hA u u).re := by
  rw [katoForm_eq_integral, ← Lp.integral_norm_sq_eq_norm_sq (ComplexW12.gradient u),
    ← integral_const_mul]
  have hint : Integrable
      (fun x => ⟪Matrix.toEuclideanLin (A x) (ComplexW12.gradient u x),
        ComplexW12.gradient u x⟫_ℂ) (wholeSpaceMeasure ι) := by
    have h := L2.integrable_inner (𝕜 := ℂ) (hA.mulLpL (ComplexW12.gradient u))
      (ComplexW12.gradient u)
    refine h.congr ?_
    filter_upwards [hA.mulLpL_apply_ae (ComplexW12.gradient u)] with x hx
    rw [hx]
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  refine integral_mono_ae (((Lp.memLp _).norm.integrable_sq).const_mul lam)
    (Complex.reCLM.integrable_comp hint) ?_
  have hacc : ∀ᵐ x ∂volume.restrict (⊤ : Opens (EuclideanSpace ℝ ι)),
      ∀ ξ : EuclideanSpace ℂ ι, lam * ‖ξ‖ ^ 2 ≤ (⟪Matrix.toEuclideanLin (A x) ξ, ξ⟫_ℂ).re := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hA.accretive
  filter_upwards [hacc] with x hx
  exact hx (ComplexW12.gradient u x)

/-- Nonnegativity of `Re J_A(u, u)`. -/
theorem re_katoForm_nonneg (hA : IsUniformlyEllipticComplex A lam Lam)
    (u : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    0 ≤ (katoForm hA u u).re :=
  le_trans (mul_nonneg hA.lam_pos.le (sq_nonneg _)) (mul_norm_gradient_sq_le_re_katoForm hA u)

/-- Sectorial ratio bound `λ ‖J_A(u, u)‖ ≤ Λ Re J_A(u, u)`. -/
theorem mul_norm_katoForm_self_le_mul_re (hA : IsUniformlyEllipticComplex A lam Lam)
    (u : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    lam * ‖katoForm hA u u‖ ≤ Lam * (katoForm hA u u).re := by
  calc
    lam * ‖katoForm hA u u‖
        ≤ lam * (Lam * ‖ComplexW12.gradient u‖ * ‖ComplexW12.gradient u‖) :=
          mul_le_mul_of_nonneg_left (norm_katoForm_apply_le hA u u) hA.lam_pos.le
    _ = Lam * (lam * ‖ComplexW12.gradient u‖ ^ 2) := by ring
    _ ≤ Lam * (katoForm hA u u).re :=
          mul_le_mul_of_nonneg_left (mul_norm_gradient_sq_le_re_katoForm hA u) hA.Lam_pos.le

/-- The numerical range of `J_A` lies in the closed sector `S_ω` with
`ω = arccos(λ / Λ) < π / 2`. -/
theorem abs_arg_katoForm_self_le (hA : IsUniformlyEllipticComplex A lam Lam)
    (u : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    |Complex.arg (katoForm hA u u)| ≤ Real.arccos (lam / Lam) := by
  by_cases h0 : katoForm hA u u = 0
  · rw [h0, Complex.arg_zero, abs_zero]
    exact Real.arccos_nonneg _
  · have hpos : 0 < ‖katoForm hA u u‖ := norm_pos_iff.mpr h0
    have hcos : lam / Lam ≤ Real.cos (Complex.arg (katoForm hA u u)) := by
      rw [Complex.cos_arg h0, div_le_div_iff₀ hA.Lam_pos hpos]
      linarith [mul_norm_katoForm_self_le_mul_re hA u]
    have hcos' : lam / Lam ≤ Real.cos |Complex.arg (katoForm hA u u)| := by
      rwa [Real.cos_abs]
    have habs_le_pi : |Complex.arg (katoForm hA u u)| ≤ Real.pi :=
      abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
    rw [← Real.arccos_cos (abs_nonneg _) habs_le_pi]
    exact Real.arccos_le_arccos hcos'

/-- The sector angle `ω = arccos(λ / Λ)` is strictly less than `π / 2`. -/
theorem arccos_div_lt_pi_div_two (hA : IsUniformlyEllipticComplex A lam Lam) :
    Real.arccos (lam / Lam) < Real.pi / 2 := by
  rw [← Real.arccos_zero]
  exact Real.arccos_lt_arccos (by linarith [div_pos hA.lam_pos hA.Lam_pos])
    (div_pos hA.lam_pos hA.Lam_pos) ((div_le_one hA.Lam_pos).mpr hA.lam_le_Lam)

/-- Adjoint form identity: `J_{Aᴴ}(v, u) = star (J_A(u, v))`. -/
theorem katoForm_conjTranspose (hA : IsUniformlyEllipticComplex A lam Lam)
    (u v : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    katoForm hA.conjTranspose v u = star (katoForm hA u v) := by
  rw [katoForm_apply, katoForm_apply, ← inner_conj_symm, hA.inner_mulLpL]
  rfl

/-- Shifted coercivity of `J_A` for any shift `s > 0`:
`min λ s * ‖u‖² ≤ Re (J_A(u, u) + s ‖u‖₂²)`. -/
theorem shifted_coercive_katoForm (hA : IsUniformlyEllipticComplex A lam Lam)
    {s : ℝ} (_hs : 0 < s) (u : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    min lam s * ‖u‖ ^ 2 ≤ (katoForm hA u u).re + s * ‖ComplexW12.value u‖ ^ 2 := by
  rw [ComplexW12.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, mul_add]
  have h1 : min lam s * ‖ComplexW12.value u‖ ^ 2 ≤ s * ‖ComplexW12.value u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have h2 : min lam s * ‖ComplexW12.gradient u‖ ^ 2 ≤ lam * ‖ComplexW12.gradient u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  linarith [mul_norm_gradient_sq_le_re_katoForm hA u]

end Form

/-! ### Kato's first representation theorem: `L = -div(A ∇)` -/

section Operator

variable {A : EuclideanSpace ℝ ι → Matrix ι ι ℂ} {lam Lam : ℝ}

/-- **Kato's first representation theorem for `J_A`.** The closed, densely defined, maximal
accretive operator `L = -div(A ∇)` on `L²(ℝ^ι; ℂ)` associated with `J_A`, constructed via
`ContinuousLinearMap.closedFormOperator`. -/
def katoOperator (hA : IsUniformlyEllipticComplex A lam Lam) :
    Lp ℂ 2 (wholeSpaceMeasure ι) →ₗ.[ℂ] Lp ℂ 2 (wholeSpaceMeasure ι) :=
  ComplexW12.value.closedFormOperator ComplexW12.value_injective ComplexW12.denseRange_value
    (katoForm hA)

/-- Definitional formula for `katoOperator`. -/
theorem katoOperator_def (hA : IsUniformlyEllipticComplex A lam Lam) :
    katoOperator hA =
      ComplexW12.value.closedFormOperator ComplexW12.value_injective ComplexW12.denseRange_value
        (katoForm hA) :=
  (rfl)

/-- Variational identity `⟪L x, value v⟫ = J_A(u, v)` for `x = value u ∈ D(L)`. -/
theorem inner_katoOperator (hA : IsUniformlyEllipticComplex A lam Lam)
    {x : (katoOperator hA).domain}
    {u : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤}
    (hx : ComplexW12.value u = x)
    (v : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    ⟪katoOperator hA x, ComplexW12.value v⟫_ℂ = katoForm hA u v :=
  ContinuousLinearMap.inner_closedFormOperator ComplexW12.value ComplexW12.value_injective
    ComplexW12.denseRange_value (katoForm hA) hx v

/-- Accretivity of `L`: `0 ≤ Re ⟪L x, x⟫` for every `x ∈ D(L)`. -/
theorem re_inner_katoOperator_nonneg (hA : IsUniformlyEllipticComplex A lam Lam)
    (x : (katoOperator hA).domain) :
    0 ≤ (⟪katoOperator hA x, (x : Lp ℂ 2 (wholeSpaceMeasure ι))⟫_ℂ).re :=
  ContinuousLinearMap.re_inner_closedFormOperator_nonneg ComplexW12.value
    ComplexW12.value_injective ComplexW12.denseRange_value (katoForm hA)
    (re_katoForm_nonneg hA) x

/-- The numerical range of `L` lies in the sector `S_ω` with `ω = arccos(λ / Λ)`. -/
theorem abs_arg_inner_katoOperator_le (hA : IsUniformlyEllipticComplex A lam Lam)
    (x : (katoOperator hA).domain) :
    |Complex.arg ⟪katoOperator hA x, (x : Lp ℂ 2 (wholeSpaceMeasure ι))⟫_ℂ| ≤
      Real.arccos (lam / Lam) := by
  have hmem : (x : Lp ℂ 2 (wholeSpaceMeasure ι)) ∈
      ContinuousLinearMap.closedFormDomain
        (ComplexW12.value (μ := (volume : Measure (EuclideanSpace ℝ ι))) (Ω := ⊤))
        (katoForm hA) := by
    simpa only [katoOperator, ContinuousLinearMap.domain_closedFormOperator] using x.property
  rw [ContinuousLinearMap.mem_closedFormDomain_iff] at hmem
  obtain ⟨u, hx, _⟩ := hmem
  rw [← hx, inner_katoOperator hA hx u]
  exact abs_arg_katoForm_self_le hA u

/-- For `Nonempty ι`, `L` is injective. -/
theorem ker_katoOperator_eq_bot [Nonempty ι] (hA : IsUniformlyEllipticComplex A lam Lam) :
    (katoOperator hA).ker = ⊥ :=
  ContinuousLinearMap.ker_closedFormOperator_eq_bot
    (ComplexW12.value (μ := (volume : Measure (EuclideanSpace ℝ ι))) (Ω := ⊤))
    ComplexW12.value_injective ComplexW12.denseRange_value (katoForm hA) fun u hu => by
      have h0 : lam * ‖ComplexW12.gradient u‖ ^ 2 ≤ 0 := by
        simpa [hu] using mul_norm_gradient_sq_le_re_katoForm hA u
      have hg0 : ComplexW12.gradient u = 0 := by
        have h : ‖ComplexW12.gradient u‖ ^ 2 = 0 := by
          nlinarith [hA.lam_pos, sq_nonneg ‖ComplexW12.gradient u‖]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
      exact ComplexW12.eq_zero_of_gradient_eq_zero hg0

/-- Invertibility of the shifted form `J_A + s ⟪·, ·⟫` for every `s > 0`. -/
theorem isUnit_shiftedForm_katoForm (hA : IsUniformlyEllipticComplex A lam Lam)
    {s : ℝ} (hs : 0 < s) :
    IsUnit (InnerProductSpace.continuousLinearMapOfBilin
      (ContinuousLinearMap.shiftedForm ComplexW12.value (katoForm hA) s)) :=
  ContinuousLinearMap.isUnit_continuousLinearMapOfBilin_shiftedForm
    (ComplexW12.value (μ := (volume : Measure (EuclideanSpace ℝ ι))) (Ω := ⊤))
    (lt_min hA.lam_pos hs) le_rfl (shifted_coercive_katoForm hA hs)

/-- `L` is a closed operator on `L²(ℝ^ι; ℂ)`. -/
theorem isClosed_katoOperator (hA : IsUniformlyEllipticComplex A lam Lam) :
    (katoOperator hA).IsClosed :=
  ContinuousLinearMap.isClosed_closedFormOperator
    (ComplexW12.value (μ := (volume : Measure (EuclideanSpace ℝ ι))) (Ω := ⊤))
    ComplexW12.value_injective ComplexW12.denseRange_value (katoForm hA)
    (isUnit_shiftedForm_katoForm hA zero_lt_one)

/-- `L` is densely defined on `L²(ℝ^ι; ℂ)`. -/
theorem dense_domain_katoOperator (hA : IsUniformlyEllipticComplex A lam Lam) :
    Dense ((katoOperator hA).domain : Set (Lp ℂ 2 (wholeSpaceMeasure ι))) :=
  ContinuousLinearMap.dense_domain_closedFormOperator
    (ComplexW12.value (μ := (volume : Measure (EuclideanSpace ℝ ι))) (Ω := ⊤))
    ComplexW12.value_injective ComplexW12.denseRange_value (katoForm hA)
    (isUnit_shiftedForm_katoForm hA zero_lt_one)

/-- For every `s > 0`, `-s` lies in the continuous resolvent set of `L`. -/
theorem neg_ofReal_mem_continuousResolventSet_katoOperator
    (hA : IsUniformlyEllipticComplex A lam Lam) {s : ℝ} (hs : 0 < s) :
    -(s : ℂ) ∈ (katoOperator hA).continuousResolventSet :=
  ContinuousLinearMap.neg_ofReal_mem_continuousResolventSet_closedFormOperator
    (ComplexW12.value (μ := (volume : Measure (EuclideanSpace ℝ ι))) (Ω := ⊤))
    ComplexW12.value_injective ComplexW12.denseRange_value (katoForm hA)
    (isUnit_shiftedForm_katoForm hA hs)

/-- Resolvent bound `‖(L + s I)⁻¹‖ ≤ s⁻¹` for every `s > 0`. -/
theorem norm_resolvent_katoOperator_neg_ofReal_le
    (hA : IsUniformlyEllipticComplex A lam Lam) {s : ℝ} (hs : 0 < s) :
    ‖(katoOperator hA).resolvent (-(s : ℂ))‖ ≤ s⁻¹ := by
  have hres := ContinuousLinearMap.resolvent_closedFormOperator_neg_ofReal
    (ComplexW12.value (μ := (volume : Measure (EuclideanSpace ℝ ι))) (Ω := ⊤))
    ComplexW12.value_injective ComplexW12.denseRange_value (katoForm hA)
    (isUnit_shiftedForm_katoForm hA hs)
  rw [show (katoOperator hA).resolvent (-(s : ℂ)) =
    -InnerProductSpace.formSolutionOperator
      (ContinuousLinearMap.shiftedForm
        (ComplexW12.value (μ := (volume : Measure (EuclideanSpace ℝ ι))) (Ω := ⊤))
        (katoForm hA) s)
      (isUnit_shiftedForm_katoForm hA hs)
      (ComplexW12.value (μ := (volume : Measure (EuclideanSpace ℝ ι))) (Ω := ⊤)) from hres,
    norm_neg]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hs.le) fun f => ?_
  set u := InnerProductSpace.formSolutionMap
    (ContinuousLinearMap.shiftedForm ComplexW12.value (katoForm hA) s)
    (isUnit_shiftedForm_katoForm hA hs) ComplexW12.value f
  have hval : InnerProductSpace.formSolutionOperator
      (ContinuousLinearMap.shiftedForm ComplexW12.value (katoForm hA) s)
      (isUnit_shiftedForm_katoForm hA hs) ComplexW12.value f = ComplexW12.value u :=
    InnerProductSpace.formSolutionOperator_apply _ _ _ f
  rw [hval]
  have heq : ContinuousLinearMap.shiftedForm ComplexW12.value (katoForm hA) s u u =
      ⟪f, ComplexW12.value u⟫_ℂ :=
    InnerProductSpace.apply_formSolutionMap _ _ _ f u
  have hre : s * ‖ComplexW12.value u‖ ^ 2 ≤ ‖f‖ * ‖ComplexW12.value u‖ := by
    have h1 : (ContinuousLinearMap.shiftedForm ComplexW12.value (katoForm hA) s u u).re ≤
        ‖f‖ * ‖ComplexW12.value u‖ := by
      rw [heq]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    rw [ContinuousLinearMap.shiftedForm_apply, Complex.add_re, inner_self_eq_norm_sq_to_K] at h1
    have hmul_re :
        ((s : ℂ) * (‖ComplexW12.value u‖ : ℂ) ^ 2).re = s * ‖ComplexW12.value u‖ ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    -- Coerce RCLike.ofReal to Complex.ofReal in the shifted-form real part.
    change (((katoForm hA) u) u).re + ((s : ℂ) * (‖ComplexW12.value u‖ : ℂ) ^ 2).re ≤ _ at h1
    rw [hmul_re] at h1
    linarith [re_katoForm_nonneg hA u]
  by_cases h0 : ‖ComplexW12.value u‖ = 0
  · rw [h0]; exact mul_nonneg (inv_nonneg.mpr hs.le) (norm_nonneg f)
  · have hpos : 0 < ‖ComplexW12.value u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hle : s * ‖ComplexW12.value u‖ ≤ ‖f‖ :=
      le_of_mul_le_mul_right (by linarith [sq ‖ComplexW12.value u‖]) hpos
    rw [inv_mul_eq_div, le_div_iff₀' hs]
    exact hle

end Operator

/-! ### Scaled resolvent `(1 + t² L)⁻¹`, divergence resolvent `(1 + t² L)⁻¹ (t div)`, and `θ_t` -/

section Resolvents

variable {A : EuclideanSpace ℝ ι → Matrix ι ι ℂ} {lam Lam : ℝ}

/-- The scaled sesquilinear form `B_t(u, v) = ⟪value u, value v⟫ + t² J_A(u, v)` on `W^{1,2}`. -/
def scaledForm (hA : IsUniformlyEllipticComplex A lam Lam) (t : ℝ) :
    ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤ →L⋆[ℂ]
      ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤ →L[ℂ] ℂ :=
  ContinuousLinearMap.shiftedForm ComplexW12.value ((t ^ 2 : ℂ) • katoForm hA) 1

/-- Evaluation formula for `scaledForm`. -/
theorem scaledForm_apply (hA : IsUniformlyEllipticComplex A lam Lam) (t : ℝ)
    (u v : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    scaledForm hA t u v =
      (t ^ 2 : ℂ) * katoForm hA u v + ⟪ComplexW12.value u, ComplexW12.value v⟫_ℂ := by
  simp [scaledForm, ContinuousLinearMap.shiftedForm_apply]

/-- Real part of `((t : ℝ) ^ 2 : ℂ) * z`. -/
private theorem re_ofReal_sq_mul (t : ℝ) (z : ℂ) :
    ((t ^ 2 : ℂ) * z).re = t ^ 2 * z.re := by
  have h : (t ^ 2 : ℂ) = ((t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.re_ofReal_mul]

/-- Coercivity of `scaledForm hA t` for `t > 0`:
`min 1 (t² λ) * ‖u‖² ≤ Re (scaledForm hA t u u)`. -/
theorem coercive_scaledForm (hA : IsUniformlyEllipticComplex A lam Lam) {t : ℝ} (_ht : 0 < t)
    (u : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    min 1 (t ^ 2 * lam) * ‖u‖ ^ 2 ≤ (scaledForm hA t u u).re := by
  have hval_re : (⟪ComplexW12.value u, ComplexW12.value u⟫_ℂ).re = ‖ComplexW12.value u‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [scaledForm_apply, Complex.add_re, re_ofReal_sq_mul, hval_re,
    ComplexW12.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, mul_add]
  have h1 : min 1 (t ^ 2 * lam) * ‖ComplexW12.value u‖ ^ 2 ≤ ‖ComplexW12.value u‖ ^ 2 := by
    calc min 1 (t ^ 2 * lam) * ‖ComplexW12.value u‖ ^ 2
        ≤ 1 * ‖ComplexW12.value u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ = ‖ComplexW12.value u‖ ^ 2 := one_mul _
  have h2 : min 1 (t ^ 2 * lam) * ‖ComplexW12.gradient u‖ ^ 2 ≤
      t ^ 2 * (katoForm hA u u).re := by
    calc min 1 (t ^ 2 * lam) * ‖ComplexW12.gradient u‖ ^ 2
        ≤ (t ^ 2 * lam) * ‖ComplexW12.gradient u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ = t ^ 2 * (lam * ‖ComplexW12.gradient u‖ ^ 2) := by ring
      _ ≤ t ^ 2 * (katoForm hA u u).re :=
          mul_le_mul_of_nonneg_left (mul_norm_gradient_sq_le_re_katoForm hA u) (sq_nonneg t)
  linarith

/-- Invertibility of the Fréchet–Riesz operator of `scaledForm hA t` for `t > 0`. -/
theorem isUnit_scaledForm (hA : IsUniformlyEllipticComplex A lam Lam) {t : ℝ} (ht : 0 < t) :
    IsUnit (InnerProductSpace.continuousLinearMapOfBilin (scaledForm hA t)) :=
  InnerProductSpace.isUnit_continuousLinearMapOfBilin_of_coercive (scaledForm hA t)
    (lt_min zero_lt_one (mul_pos (sq_pos_of_pos ht) hA.lam_pos)) (coercive_scaledForm hA ht)

/-- The scaled resolvent `(1 + t² L)⁻¹ : L²(ℝ^ι; ℂ) →L[ℂ] W^{1,2}(ℝ^ι)` for `t > 0`. -/
def scaledResolventW12 (hA : IsUniformlyEllipticComplex A lam Lam) {t : ℝ} (ht : 0 < t) :
    Lp ℂ 2 (wholeSpaceMeasure ι) →L[ℂ]
      ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤ :=
  InnerProductSpace.formSolutionMap (scaledForm hA t) (isUnit_scaledForm hA ht) ComplexW12.value

/-- Definitional formula for `scaledResolventW12`. -/
theorem scaledResolventW12_def (hA : IsUniformlyEllipticComplex A lam Lam) {t : ℝ} (ht : 0 < t) :
    scaledResolventW12 hA ht =
      InnerProductSpace.formSolutionMap (scaledForm hA t) (isUnit_scaledForm hA ht)
        ComplexW12.value :=
  (rfl)

/-- The scaled resolvent `(1 + t² L)⁻¹ : L²(ℝ^ι; ℂ) →L[ℂ] L²(ℝ^ι; ℂ)` for `t > 0`. -/
def scaledResolvent (hA : IsUniformlyEllipticComplex A lam Lam) {t : ℝ} (ht : 0 < t) :
    Lp ℂ 2 (wholeSpaceMeasure ι) →L[ℂ] Lp ℂ 2 (wholeSpaceMeasure ι) :=
  ComplexW12.value.comp (scaledResolventW12 hA ht)

/-- Definitional formula for `scaledResolvent`. -/
theorem scaledResolvent_apply (hA : IsUniformlyEllipticComplex A lam Lam) {t : ℝ} (ht : 0 < t)
    (f : Lp ℂ 2 (wholeSpaceMeasure ι)) :
    scaledResolvent hA ht f = ComplexW12.value (scaledResolventW12 hA ht f) :=
  (rfl)

/-- Variational equation of `scaledResolventW12`:
`t² J_A(u, v) + ⟪value u, value v⟫ = ⟪f, value v⟫` for all `v ∈ W^{1,2}`. -/
theorem scaledForm_scaledResolventW12 (hA : IsUniformlyEllipticComplex A lam Lam)
    {t : ℝ} (ht : 0 < t) (f : Lp ℂ 2 (wholeSpaceMeasure ι))
    (v : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    scaledForm hA t (scaledResolventW12 hA ht f) v = ⟪f, ComplexW12.value v⟫_ℂ :=
  InnerProductSpace.apply_formSolutionMap (scaledForm hA t) (isUnit_scaledForm hA ht)
    ComplexW12.value f v

/-- Energy inequality for `scaledResolventW12`:
`‖(1 + t² L)⁻¹ f‖₂² + λ t² ‖∇(1 + t² L)⁻¹ f‖₂² ≤ ‖f‖₂ ‖(1 + t² L)⁻¹ f‖₂`. -/
theorem energy_scaledResolventW12 (hA : IsUniformlyEllipticComplex A lam Lam)
    {t : ℝ} (ht : 0 < t) (f : Lp ℂ 2 (wholeSpaceMeasure ι)) :
    ‖scaledResolvent hA ht f‖ ^ 2 +
        lam * (t * ‖ComplexW12.gradient (scaledResolventW12 hA ht f)‖) ^ 2 ≤
      ‖f‖ * ‖scaledResolvent hA ht f‖ := by
  set u := scaledResolventW12 hA ht f
  have heq := scaledForm_scaledResolventW12 hA ht f u
  have hre : (scaledForm hA t u u).re ≤ ‖f‖ * ‖ComplexW12.value u‖ := by
    rw [heq]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm f (ComplexW12.value u))
  have hval_re : (⟪ComplexW12.value u, ComplexW12.value u⟫_ℂ).re = ‖ComplexW12.value u‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [scaledForm_apply, Complex.add_re, re_ofReal_sq_mul, hval_re] at hre
  have hacc := mul_le_mul_of_nonneg_left (mul_norm_gradient_sq_le_re_katoForm hA u) (sq_nonneg t)
  rw [scaledResolvent_apply]
  nlinarith [mul_pow t ‖ComplexW12.gradient u‖ 2]

/-- Uniform `L²` bound `‖(1 + t² L)⁻¹ f‖₂ ≤ ‖f‖₂`. -/
theorem norm_scaledResolvent_le (hA : IsUniformlyEllipticComplex A lam Lam)
    {t : ℝ} (ht : 0 < t) (f : Lp ℂ 2 (wholeSpaceMeasure ι)) :
    ‖scaledResolvent hA ht f‖ ≤ ‖f‖ := by
  have h := energy_scaledResolventW12 hA ht f
  have h2 : 0 ≤ lam * (t * ‖ComplexW12.gradient (scaledResolventW12 hA ht f)‖) ^ 2 :=
    mul_nonneg hA.lam_pos.le (sq_nonneg _)
  by_cases h0 : ‖scaledResolvent hA ht f‖ = 0
  · rw [h0]; exact norm_nonneg f
  · have hpos : 0 < ‖scaledResolvent hA ht f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Uniform gradient bound `t ‖∇(1 + t² L)⁻¹ f‖₂ ≤ (1 / √λ) ‖f‖₂`. -/
theorem mul_norm_gradient_scaledResolventW12_le (hA : IsUniformlyEllipticComplex A lam Lam)
    {t : ℝ} (ht : 0 < t) (f : Lp ℂ 2 (wholeSpaceMeasure ι)) :
    t * ‖ComplexW12.gradient (scaledResolventW12 hA ht f)‖ ≤ (Real.sqrt lam)⁻¹ * ‖f‖ := by
  have h := energy_scaledResolventW12 hA ht f
  have h1 := norm_scaledResolvent_le hA ht f
  have hsq : lam * (t * ‖ComplexW12.gradient (scaledResolventW12 hA ht f)‖) ^ 2 ≤ ‖f‖ ^ 2 := by
    nlinarith [sq_nonneg ‖scaledResolvent hA ht f‖]
  have hsq' : (Real.sqrt lam * (t * ‖ComplexW12.gradient (scaledResolventW12 hA ht f)‖)) ^ 2 ≤
      ‖f‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hA.lam_pos.le]
    exact hsq
  have hle : Real.sqrt lam * (t * ‖ComplexW12.gradient (scaledResolventW12 hA ht f)‖) ≤ ‖f‖ := by
    have hnn : 0 ≤ Real.sqrt lam * (t * ‖ComplexW12.gradient (scaledResolventW12 hA ht f)‖) :=
      mul_nonneg (Real.sqrt_nonneg lam) (mul_nonneg ht.le (norm_nonneg _))
    nlinarith [hnn, norm_nonneg f]
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hA.lam_pos
  rw [inv_mul_eq_div, le_div_iff₀' hsqrt_pos]
  exact hle

/-- Adjoint reciprocity of the scaled resolvent:
`⟪(1 + t² L_A)⁻¹ f, g⟫ = ⟪f, (1 + t² L_{Aᴴ})⁻¹ g⟫`. -/
theorem inner_scaledResolvent_eq (hA : IsUniformlyEllipticComplex A lam Lam)
    {t : ℝ} (ht : 0 < t) (f g : Lp ℂ 2 (wholeSpaceMeasure ι)) :
    ⟪scaledResolvent hA ht f, g⟫_ℂ = ⟪f, scaledResolvent hA.conjTranspose ht g⟫_ℂ := by
  set u := scaledResolventW12 hA ht f
  set v := scaledResolventW12 hA.conjTranspose ht g
  have h1 : scaledForm hA t u v = ⟪f, ComplexW12.value v⟫_ℂ :=
    scaledForm_scaledResolventW12 hA ht f v
  have h2 : scaledForm hA.conjTranspose t v u = ⟪g, ComplexW12.value u⟫_ℂ :=
    scaledForm_scaledResolventW12 hA.conjTranspose ht g u
  have h3 : scaledForm hA.conjTranspose t v u = star (scaledForm hA t u v) := by
    rw [scaledForm_apply, scaledForm_apply, katoForm_conjTranspose hA u v]
    simp [inner_conj_symm]
  have h4 : ⟪ComplexW12.value u, g⟫_ℂ = star ⟪g, ComplexW12.value u⟫_ℂ :=
    by simp
  rw [scaledResolvent_apply, scaledResolvent_apply, h4, ← h2, h3, h1, star_star]

/-- The divergence forcing functional `v ↦ -t ⟪G, ∇v⟫`, conjugate-linear in `G`. -/
def divForcing (t : ℝ) :
    Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι) →L⋆[ℂ]
      StrongDual ℂ (ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :=
  (-(t : ℂ)) • (((ContinuousLinearMap.compL ℂ
      (ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤)
      (Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι)) ℂ).flip
      (ComplexW12.gradient (μ := (volume : Measure (EuclideanSpace ℝ ι))) (Ω := ⊤))).comp
    (innerSL ℂ (E := Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι))))

omit [DecidableEq ι] in
/-- Evaluation formula for `divForcing`. -/
theorem divForcing_apply (t : ℝ) (G : Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι))
    (v : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    divForcing (ι := ι) t G v = -(t : ℂ) * ⟪G, ComplexW12.gradient v⟫_ℂ :=
  (rfl)

/-- The divergence resolvent `(1 + t² L)⁻¹ (t div) : L²(ℝ^ι; ℂ^ι) →L[ℂ] W^{1,2}(ℝ^ι)`
for `t > 0`. -/
def divResolventW12 (hA : IsUniformlyEllipticComplex A lam Lam) {t : ℝ} (ht : 0 < t) :
    Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι) →L[ℂ]
      ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤ :=
  (InnerProductSpace.solutionOfFunctional (scaledForm hA t) (isUnit_scaledForm hA ht)).comp
    (divForcing t)

/-- Definitional formula for `divResolventW12`. -/
theorem divResolventW12_def (hA : IsUniformlyEllipticComplex A lam Lam) {t : ℝ} (ht : 0 < t) :
    divResolventW12 hA ht =
      (InnerProductSpace.solutionOfFunctional (scaledForm hA t) (isUnit_scaledForm hA ht)).comp
        (divForcing t) :=
  (rfl)

/-- The divergence resolvent `(1 + t² L)⁻¹ (t div) : L²(ℝ^ι; ℂ^ι) →L[ℂ] L²(ℝ^ι; ℂ)`
for `t > 0`. -/
def divResolvent (hA : IsUniformlyEllipticComplex A lam Lam) {t : ℝ} (ht : 0 < t) :
    Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι) →L[ℂ] Lp ℂ 2 (wholeSpaceMeasure ι) :=
  ComplexW12.value.comp (divResolventW12 hA ht)

/-- Evaluation formula for `divResolvent`. -/
theorem divResolvent_apply (hA : IsUniformlyEllipticComplex A lam Lam) {t : ℝ} (ht : 0 < t)
    (G : Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι)) :
    divResolvent hA ht G = ComplexW12.value (divResolventW12 hA ht G) :=
  (rfl)

/-- Variational equation of `divResolventW12`:
`t² J_A(u, v) + ⟪value u, value v⟫ = -t ⟪G, ∇v⟫` for all `v ∈ W^{1,2}`. -/
theorem scaledForm_divResolventW12 (hA : IsUniformlyEllipticComplex A lam Lam)
    {t : ℝ} (ht : 0 < t) (G : Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι))
    (v : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    scaledForm hA t (divResolventW12 hA ht G) v = -(t : ℂ) * ⟪G, ComplexW12.gradient v⟫_ℂ := by
  rw [divResolventW12, ContinuousLinearMap.comp_apply,
    InnerProductSpace.apply_solutionOfFunctional_eq, divForcing_apply]

/-- Energy inequality for `divResolventW12`:
`‖(1 + t² L)⁻¹ (t div G)‖₂² + λ t² ‖∇(1 + t² L)⁻¹ (t div G)‖₂² ≤
  ‖G‖₂ (t ‖∇(1 + t² L)⁻¹ (t div G)‖₂)`. -/
theorem energy_divResolventW12 (hA : IsUniformlyEllipticComplex A lam Lam)
    {t : ℝ} (ht : 0 < t) (G : Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι)) :
    ‖divResolvent hA ht G‖ ^ 2 +
        lam * (t * ‖ComplexW12.gradient (divResolventW12 hA ht G)‖) ^ 2 ≤
      ‖G‖ * (t * ‖ComplexW12.gradient (divResolventW12 hA ht G)‖) := by
  set u := divResolventW12 hA ht G
  have heq := scaledForm_divResolventW12 hA ht G u
  have hre : (scaledForm hA t u u).re ≤ ‖G‖ * (t * ‖ComplexW12.gradient u‖) := by
    rw [heq]
    calc (-(t : ℂ) * ⟪G, ComplexW12.gradient u⟫_ℂ).re
        ≤ ‖-(t : ℂ) * ⟪G, ComplexW12.gradient u⟫_ℂ‖ := Complex.re_le_norm _
      _ = t * ‖⟪G, ComplexW12.gradient u⟫_ℂ‖ := by
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      _ ≤ t * (‖G‖ * ‖ComplexW12.gradient u‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) ht.le
      _ = ‖G‖ * (t * ‖ComplexW12.gradient u‖) := by ring
  have hval_re : (⟪ComplexW12.value u, ComplexW12.value u⟫_ℂ).re = ‖ComplexW12.value u‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [scaledForm_apply, Complex.add_re, re_ofReal_sq_mul, hval_re] at hre
  have hacc := mul_le_mul_of_nonneg_left (mul_norm_gradient_sq_le_re_katoForm hA u) (sq_nonneg t)
  rw [divResolvent_apply]
  nlinarith [mul_pow t ‖ComplexW12.gradient u‖ 2]

/-- Uniform gradient bound `t ‖∇(1 + t² L)⁻¹ (t div G)‖₂ ≤ λ⁻¹ ‖G‖₂`. -/
theorem mul_norm_gradient_divResolventW12_le (hA : IsUniformlyEllipticComplex A lam Lam)
    {t : ℝ} (ht : 0 < t) (G : Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι)) :
    t * ‖ComplexW12.gradient (divResolventW12 hA ht G)‖ ≤ lam⁻¹ * ‖G‖ := by
  have h := energy_divResolventW12 hA ht G
  have h1 : lam * (t * ‖ComplexW12.gradient (divResolventW12 hA ht G)‖) ≤ ‖G‖ := by
    by_cases h0 : t * ‖ComplexW12.gradient (divResolventW12 hA ht G)‖ = 0
    · rw [h0, mul_zero]; exact norm_nonneg G
    · have hpos : 0 < t * ‖ComplexW12.gradient (divResolventW12 hA ht G)‖ :=
        lt_of_le_of_ne (mul_nonneg ht.le (norm_nonneg _)) (Ne.symm h0)
      nlinarith [sq_nonneg ‖divResolvent hA ht G‖]
  rw [inv_mul_eq_div, le_div_iff₀' hA.lam_pos]
  exact h1

/-- Uniform `L²` bound `‖(1 + t² L)⁻¹ (t div G)‖₂ ≤ (2 √λ)⁻¹ ‖G‖₂`. -/
theorem norm_divResolvent_le (hA : IsUniformlyEllipticComplex A lam Lam)
    {t : ℝ} (ht : 0 < t) (G : Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι)) :
    ‖divResolvent hA ht G‖ ≤ (2 * Real.sqrt lam)⁻¹ * ‖G‖ := by
  have h := energy_divResolventW12 hA ht G
  set y := t * ‖ComplexW12.gradient (divResolventW12 hA ht G)‖
  have hsq : ‖divResolvent hA ht G‖ ^ 2 ≤ (‖G‖ / (2 * Real.sqrt lam)) ^ 2 := by
    have hcomp : 0 ≤ (Real.sqrt lam * y - ‖G‖ / (2 * Real.sqrt lam)) ^ 2 := sq_nonneg _
    have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hA.lam_pos
    have hsq_lam : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hA.lam_pos.le
    have hcross : Real.sqrt lam * y * (‖G‖ / (2 * Real.sqrt lam)) = ‖G‖ * y / 2 := by
      field_simp [hsqrt_pos.ne']
    nlinarith [hcomp, hsq_lam, hcross]
  have hpos : 0 ≤ ‖G‖ / (2 * Real.sqrt lam) :=
    div_nonneg (norm_nonneg G) (by positivity)
  rw [inv_mul_eq_div]
  nlinarith [norm_nonneg (divResolvent hA ht G), hpos]

/-- The Kato reduction operator
`θ_t = -(1 + t² L)⁻¹ (t div A) : L²(ℝ^ι; ℂ^ι) →L[ℂ] L²(ℝ^ι; ℂ)`. -/
def thetaOp (hA : IsUniformlyEllipticComplex A lam Lam) {t : ℝ} (ht : 0 < t) :
    Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι) →L[ℂ] Lp ℂ 2 (wholeSpaceMeasure ι) :=
  -(divResolvent hA ht).comp hA.mulLpL

/-- Evaluation formula for `thetaOp`. -/
theorem thetaOp_apply (hA : IsUniformlyEllipticComplex A lam Lam) {t : ℝ} (ht : 0 < t)
    (G : Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι)) :
    thetaOp hA ht G = -divResolvent hA ht (hA.mulLpL G) :=
  (rfl)

/-- Uniform `L²` bound `‖θ_t G‖₂ ≤ (Λ / (2 √λ)) ‖G‖₂`. -/
theorem norm_thetaOp_apply_le (hA : IsUniformlyEllipticComplex A lam Lam)
    {t : ℝ} (ht : 0 < t) (G : Lp (EuclideanSpace ℂ ι) 2 (wholeSpaceMeasure ι)) :
    ‖thetaOp hA ht G‖ ≤ (Lam / (2 * Real.sqrt lam)) * ‖G‖ := by
  rw [thetaOp_apply, norm_neg]
  calc ‖divResolvent hA ht (hA.mulLpL G)‖
      ≤ (2 * Real.sqrt lam)⁻¹ * ‖hA.mulLpL G‖ := norm_divResolvent_le hA ht _
    _ ≤ (2 * Real.sqrt lam)⁻¹ * (Lam * ‖G‖) :=
        mul_le_mul_of_nonneg_left (hA.norm_mulLpL_apply_le G) (by positivity)
    _ = (Lam / (2 * Real.sqrt lam)) * ‖G‖ := by ring

/-- **The Kato reduction identity:** for every `u ∈ W^{1,2}(ℝ^ι)` and `t > 0`,
`θ_t (∇u) = t⁻¹ (u - (1 + t² L)⁻¹ u)`. -/
theorem thetaOp_gradient (hA : IsUniformlyEllipticComplex A lam Lam)
    {t : ℝ} (ht : 0 < t) (u : ComplexW12 (volume : Measure (EuclideanSpace ℝ ι)) ⊤) :
    thetaOp hA ht (ComplexW12.gradient u) =
      (t⁻¹ : ℂ) • (ComplexW12.value u - scaledResolvent hA ht (ComplexW12.value u)) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  set w := u - scaledResolventW12 hA ht (ComplexW12.value u)
  set z := -divResolventW12 hA ht (hA.mulLpL (ComplexW12.gradient u))
  have hwz : w = (t : ℂ) • z := by
    have hsol : (t⁻¹ : ℂ) • w = z := by
      have hneg : -((t⁻¹ : ℂ) • w) = divResolventW12 hA ht (hA.mulLpL (ComplexW12.gradient u)) := by
        refine InnerProductSpace.eq_solutionOfFunctional (scaledForm hA t)
          (isUnit_scaledForm hA ht) (u := -((t⁻¹ : ℂ) • w)) fun v => ?_
        have hwv : scaledForm hA t w v = (t ^ 2 : ℂ) * katoForm hA u v := by
          have hsub : scaledForm hA t w v =
              scaledForm hA t u v -
                scaledForm hA t (scaledResolventW12 hA ht (ComplexW12.value u)) v := by
            -- Expand `w = u - (1 + t² L)⁻¹ u` by additivity in the first slot of `scaledForm`.
            change scaledForm hA t (u - scaledResolventW12 hA ht (ComplexW12.value u)) v = _
            rw [map_sub]
            rfl
          rw [hsub, scaledForm_scaledResolventW12 hA ht, scaledForm_apply]
          ring
        have hlin : scaledForm hA t (-((t⁻¹ : ℂ) • w)) v = -(t⁻¹ : ℂ) * scaledForm hA t w v := by
          rw [map_neg, map_smulₛₗ]
          -- Unfold neg and smul on `StrongDual ℂ` to act pointwise on `v`.
          change -((starRingEnd ℂ (t⁻¹ : ℂ)) • scaledForm hA t w v) = _
          simp [smul_eq_mul]
        rw [hlin, hwv, katoForm_apply, ContinuousLinearMap.coe_coe, divForcing_apply]
        field_simp [ht0]
      simpa [z] using congrArg Neg.neg hneg
    calc w = (t : ℂ) • ((t⁻¹ : ℂ) • w) := by rw [smul_smul, mul_inv_cancel₀ ht0, one_smul]
      _ = (t : ℂ) • z := by rw [hsol]
  have hval : ComplexW12.value z = thetaOp hA ht (ComplexW12.gradient u) := by
    simp [z, thetaOp_apply, divResolvent_apply]
  rw [← hval]
  have hvalw : ComplexW12.value w =
      ComplexW12.value u - scaledResolvent hA ht (ComplexW12.value u) := by
    simp [w, scaledResolvent_apply]
  rw [← hvalw, hwz, map_smul, smul_smul, inv_mul_cancel₀ ht0, one_smul]

end Resolvents

end TauCeti.PDE
