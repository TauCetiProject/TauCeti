/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.GraphFlattening.Direction
public import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables
import TauCeti.Analysis.Calculus.FDeriv.EuclideanMatrix
import TauCeti.Analysis.Calculus.GraphFlattening.Volume
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Operator.Bilinear

/-!
# Pullback of elliptic coefficients and mean oscillation under a flattening shear

Let `ν` be a vector of `ℝ^{n+1}` with `‖ν‖ ≤ 1` (usually a unit vector) and let `γ : ℝ^{n+1} → ℝ`
be differentiable, invariant under translation along `ν`, with `‖Dγ‖ ≤ K`. The flattening shear
`Φ = TauCeti.shearAlong γ ν`, `Φ y = y + γ y ν`, has inverse the shear `Ψ` by `-γ`, Jacobian
determinant one (`TauCeti.abs_det_fderiv_shearAlong`), and derivatives `DΦ`, `DΨ` bounded in
operator norm by `1 + K`. Under `Φ`, a divergence-form principal coefficient `a` pulls back to
`a'(y) = DΨ(Φ y) a(Φ y) DΨ(Φ y)ᵀ` (`TauCeti.PDE.pullbackPrincipal`).

This file collects the coefficient-level properties of `pullbackPrincipal (shearAlong γ ν) a`
used to transfer `W^{1,p}` estimates from a flat boundary to a differentiable graph:

* `TauCeti.PDE.aestronglyMeasurable_pullbackPrincipal_shearAlong`: measurability of `a'` on a set
  mapped measure-preservingly to `Ω` by `Φ`.
* `TauCeti.PDE.uniformlyEllipticOn_pullbackPrincipal_shearAlong_const`: uniform ellipticity of a
  constant coefficient matrix transformed at a point `z`, with constants `λ / (1 + K)²` and
  `(1 + K)^(n + 1) (1 + K)² Λ`.
* `TauCeti.PDE.norm_matrixBilinearForm_pullbackPrincipal_sub_le`: pointwise operator-norm
  comparison between `a'(y)` and the transform of a constant matrix `A` at `Ψ x₀`, controlled by
  `‖a(Φ y) - A‖` and `‖Dγ(Φ y) - Dγ(x₀)‖`.
* `TauCeti.PDE.exists_eqOn_pullbackPrincipal_and_norm_sub_le`: modifying `a'` off `Φ⁻¹(s)` by
  freezing `DΨ` at `x₀` produces a measurable, bounded coefficient `b` agreeing with `a'` on
  `Φ⁻¹(s)` whose distance from every frozen constant matrix is controlled globally.
* `TauCeti.PDE.uniformlyEllipticOn_pullbackPrincipal_and_setAverage_le_of_shearAlong`: transfer
  of small mean oscillation on balls or half-balls through `Φ`, using that `Φ` preserves volume
  and carries `B(c, r) ∩ H` into `B(Φ c, (1 + K) r) ∩ Ω`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 6.2 (flattening the boundary).
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate Studies
  in Mathematics 96, American Mathematical Society, 2008.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

section ShearCoefficients

variable {γ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {ν : EuclideanSpace ℝ (Fin (n + 1))} {K : ℝ≥0}

/-- The principal coefficient transformed by the shear `Φ = shearAlong γ ν` is measurable on a set
`H` mapped measure-preservingly to `Ω` by `Φ` when the coefficient is measurable on `Ω`. -/
theorem aestronglyMeasurable_pullbackPrincipal_shearAlong (hγ : Differentiable ℝ γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) {Ω H : Set E}
    (hmp : MeasurePreserving (shearAlong γ ν) (volume.restrict H) (volume.restrict Ω))
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict Ω)) :
    AEStronglyMeasurable (pullbackPrincipal (shearAlong γ ν) a) (volume.restrict H) := by
  have hΦd := differentiable_shearAlong (ν := ν) hγ
  have hΨd := differentiable_shearAlong (ν := ν) hγ.neg
  set S : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun y =>
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ (shearAlong (-γ) ν) (shearAlong γ ν y))
  have hS : AEStronglyMeasurable S (volume.restrict H) :=
    Matrix.continuous_toEuclideanCLM_symm.comp_aestronglyMeasurable ((measurable_fderiv ℝ _).comp
      hΦd.continuous.measurable).aestronglyMeasurable
  -- Since `|det DΦ| = 1`, the transformed coefficient is `S (a ∘ Φ) Sᵀ`.
  refine ((hS.mul (ha.comp_measurePreserving hmp)).mul
    ((Continuous.matrix_transpose continuous_id).comp_aestronglyMeasurable hS)).congr
    (Filter.Eventually.of_forall fun y => ?_)
  -- The inverse Jacobian matrix of `Φ` at `y` is the Jacobian matrix of `Ψ` at `Φ y`.
  have hinv : ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ (shearAlong γ ν) y))⁻¹ = S y := by
    simp only [S]
    rw [← toEuclideanCLM_inv_fderiv_of_invOn (U := ⊤) (V := ⊤) hΦd.differentiableOn
      (mapsTo_univ _ _) hΨd.differentiableOn (fun x _ => shearAlong_shearAlong_neg hγν x)
      (fun x _ => shearAlong_neg_shearAlong hγν x) (mem_univ y), StarAlgEquiv.symm_apply_apply]
  simp only [pullbackPrincipal_apply, abs_det_fderiv_shearAlong hγ hγν y, one_smul, hinv,
    Function.comp_apply, Pi.mul_apply, id_eq]

/-- **The flattened constant coefficient is elliptic.** For a constant matrix `A`, uniformly
elliptic with constants `λ, Λ`, and a shear `Φ = shearAlong γ ν` with `‖ν‖ ≤ 1` by a function with
derivative bounded by `K`, the constant matrix `A' = DΦ(z)⁻¹ A DΦ(z)⁻ᵀ` is uniformly elliptic with
constants `λ / (1 + K)²` and `(1 + K)^(n + 1) (1 + K)² Λ`. -/
theorem uniformlyEllipticOn_pullbackPrincipal_shearAlong_const (hν : ‖ν‖ ≤ 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (hA : UniformlyEllipticOn univ (fun _ : E => A) lam Lam) (z : E) :
    UniformlyEllipticOn univ (fun _ : E => pullbackPrincipal (shearAlong γ ν) (fun _ => A) z)
      (1 * lam / (1 + K) ^ 2) ((1 + K) ^ Fintype.card (Fin (n + 1)) * (1 + K) ^ 2 * Lam) := by
  have h := hA.pullbackPrincipal (Φ := shearAlong γ ν) (L' := 1 + K) (s := {z}) (mapsTo_univ _ _)
    (singleton_nonempty z) (fun y _ => norm_fderiv_shearAlong_le hν (hγ y) (hK y))
    (fun y _ w => ?_) one_pos (fun y _ => (abs_det_fderiv_shearAlong hγ hγν y).ge)
  · obtain ⟨h1, h2, h3⟩ := uniformlyEllipticOn_iff.1 h
    exact uniformlyEllipticOn_iff.2 ⟨h1, h2, fun _ _ => h3 (mem_singleton z)⟩
  · -- `w = DΨ(Φ y) (DΦ(y) w)` with `‖DΨ‖ ≤ 1 + K`.
    calc ‖w‖ = ‖fderiv ℝ (shearAlong (-γ) ν) (shearAlong γ ν y)
          (fderiv ℝ (shearAlong γ ν) y w)‖ := by
          rw [← ContinuousLinearMap.comp_apply, fderiv_shearAlong_neg_comp_fderiv hγν (hγ _) (hγ _),
            ContinuousLinearMap.id_apply]
      _ ≤ (1 + K) * ‖fderiv ℝ (shearAlong γ ν) y w‖ :=
          ContinuousLinearMap.le_of_opNorm_le _
            (norm_fderiv_shearAlong_neg_le hν (hγ _) (hK _)) _

/-- **Flattened constant coefficients.** Let `Φ = shearAlong γ ν` and `Ψ = shearAlong (-γ) ν`,
with `‖ν‖ ≤ 1` and `‖Dγ‖ ≤ K`. The constant coefficients `B` and `A`, transformed by `Φ` at the
points `y` and `z`, have bilinear forms `B (DΨ(Φ y)ᵀ ·, DΨ(Φ y)ᵀ ·)` and
`A (DΨ(Φ z)ᵀ ·, DΨ(Φ z)ᵀ ·)`, which differ in operator norm by at most
`(1 + K)² ‖B - A‖ + 2 M (1 + K) ‖Dγ(Φ y) - Dγ(Φ z)‖`, where `M` bounds the form of `A`. -/
private theorem norm_matrixBilinearForm_pullbackPrincipal_const_sub_le (hν : ‖ν‖ ≤ 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {M : ℝ}
    (hA : ‖matrixBilinearForm A‖ ≤ M) (y z : E) :
    ‖matrixBilinearForm (pullbackPrincipal (shearAlong γ ν) (fun _ => B) y) -
        matrixBilinearForm (pullbackPrincipal (shearAlong γ ν) (fun _ => A) z)‖ ≤
      (1 + K) ^ 2 * ‖matrixBilinearForm B - matrixBilinearForm A‖ +
        2 * M * (1 + K) * ‖fderiv ℝ γ (shearAlong γ ν y) - fderiv ℝ γ (shearAlong γ ν z)‖ := by
  set T := fderiv ℝ (shearAlong (-γ) ν) (shearAlong γ ν y)
  set T₀ := fderiv ℝ (shearAlong (-γ) ν) (shearAlong γ ν z)
  set d := ‖fderiv ℝ γ (shearAlong γ ν y) - fderiv ℝ γ (shearAlong γ ν z)‖
  rw [matrixBilinearForm_pullbackPrincipal_eq_bilinearComp (fun _ => B)
      (fderiv_shearAlong_neg_comp_fderiv hγν (hγ y) (hγ _)),
    matrixBilinearForm_pullbackPrincipal_eq_bilinearComp (fun _ => A)
      (fderiv_shearAlong_neg_comp_fderiv hγν (hγ z) (hγ _)),
    abs_det_fderiv_shearAlong hγ hγν, abs_det_fderiv_shearAlong hγ hγν, one_smul, one_smul]
  -- `T - T₀ = (Dγ(Φ z) - Dγ(Φ y)) ν`, of norm at most `d`.
  have hdiff : T - T₀ =
      (fderiv ℝ γ (shearAlong γ ν z) - fderiv ℝ γ (shearAlong γ ν y)).smulRight ν := by
    ext w
    simp only [T, T₀, fderiv_shearAlong (hγ.neg _), fderiv_neg, add_sub_add_left_eq_sub, sub_apply,
      ContinuousLinearMap.smulRight_apply, neg_apply, neg_smul, sub_neg_eq_add, PiLp.add_apply,
      PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, sub_smul, PiLp.sub_apply]
    abel
  have hTT : ‖T.adjoint - T₀.adjoint‖ ≤ d := by
    rw [← map_sub, LinearIsometryEquiv.norm_map, hdiff, ContinuousLinearMap.norm_smulRight_apply,
      norm_sub_rev]
    exact mul_le_of_le_one_right (norm_nonneg _) hν
  have hT (w : E) : ‖(fderiv ℝ (shearAlong (-γ) ν) w).adjoint‖ ≤ 1 + K :=
    (LinearIsometryEquiv.norm_map _ _).trans_le (norm_fderiv_shearAlong_neg_le hν (hγ _) (hK _))
  have hM : 0 ≤ M := (norm_nonneg (matrixBilinearForm A)).trans hA
  -- Split the difference into three terms, each bounded by
  -- `ContinuousLinearMap.norm_bilinearComp_le`.
  set B₁ := matrixBilinearForm B
  set B₀ := matrixBilinearForm A
  have hsplit : B₁.bilinearComp T.adjoint T.adjoint - B₀.bilinearComp T₀.adjoint T₀.adjoint =
      (B₁ - B₀).bilinearComp T.adjoint T.adjoint +
        B₀.bilinearComp (T.adjoint - T₀.adjoint) T.adjoint +
        B₀.bilinearComp T₀.adjoint (T.adjoint - T₀.adjoint) := by
    ext ξ η
    simp [map_sub]
  rw [hsplit]
  refine le_trans (@norm_add₃_le (E →L[ℝ] E →L[ℝ] ℝ) _ _ _ _) (le_trans
    (add_le_add_three (ContinuousLinearMap.norm_bilinearComp_le _ _ _)
      (ContinuousLinearMap.norm_bilinearComp_le _ _ _)
      (ContinuousLinearMap.norm_bilinearComp_le _ _ _)) ?_)
  calc _ ≤ ‖B₁ - B₀‖ * (1 + K) * (1 + K) + M * d * (1 + K) + M * (1 + K) * d := by
        gcongr <;> exact hT _
    _ = (1 + K) ^ 2 * ‖B₁ - B₀‖ + 2 * M * (1 + K) * d := by ring

/-- **Flattened constant coefficients are bounded.** For the shear `Φ = shearAlong γ ν` with
`‖ν‖ ≤ 1` and `‖Dγ‖ ≤ K`, the constant coefficient `B` transformed by `Φ` at any point has a
bilinear form of norm at most `(1 + K)² ‖B‖`. -/
private theorem norm_matrixBilinearForm_pullbackPrincipal_const_le (hν : ‖ν‖ ≤ 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (y : E) :
    ‖matrixBilinearForm (pullbackPrincipal (shearAlong γ ν) (fun _ => B) y)‖ ≤
      (1 + K) ^ 2 * ‖matrixBilinearForm B‖ := by
  have hT : ‖(fderiv ℝ (shearAlong (-γ) ν) (shearAlong γ ν y)).adjoint‖ ≤ 1 + K :=
    (LinearIsometryEquiv.norm_map _ _).trans_le (norm_fderiv_shearAlong_neg_le hν (hγ _) (hK _))
  rw [matrixBilinearForm_pullbackPrincipal_eq_bilinearComp (fun _ => B)
      (fderiv_shearAlong_neg_comp_fderiv hγν (hγ y) (hγ _)), abs_det_fderiv_shearAlong hγ hγν,
    one_smul]
  refine (ContinuousLinearMap.norm_bilinearComp_le _ _ _).trans ?_
  calc _ ≤ ‖matrixBilinearForm B‖ * (1 + K) * (1 + K) := by gcongr
    _ = (1 + K) ^ 2 * ‖matrixBilinearForm B‖ := by ring

/-- **The flattened coefficient is close to the flattened constant.** Let `Φ = shearAlong γ ν`
and `Ψ = shearAlong (-γ) ν`, with `‖ν‖ ≤ 1` and `‖Dγ‖ ≤ K`. If at the point `Φ y` the coefficient
`a` is within `δ` of the constant `A`, whose bilinear form has norm at most `M`, and `Dγ` is
within `δ` of `Dγ(x₀)`, then the transformed coefficient `a'(y)` is within
`δ ((1 + K)² + 2 M (1 + K))` of the constant `A' = DΨ(x₀) A DΨ(x₀)ᵀ`. -/
theorem norm_matrixBilinearForm_pullbackPrincipal_sub_le (hν : ‖ν‖ ≤ 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {M δ : ℝ} {x₀ y : E}
    (hA : ‖matrixBilinearForm A‖ ≤ M)
    (ha : ‖matrixBilinearForm (a (shearAlong γ ν y)) - matrixBilinearForm A‖ ≤ δ)
    (hγx₀ : ‖fderiv ℝ γ (shearAlong γ ν y) - fderiv ℝ γ x₀‖ ≤ δ) :
    ‖matrixBilinearForm (pullbackPrincipal (shearAlong γ ν) a y) -
        matrixBilinearForm (pullbackPrincipal (shearAlong γ ν) (fun _ => A)
          (shearAlong (-γ) ν x₀))‖ ≤ δ * ((1 + K) ^ 2 + 2 * M * (1 + K)) := by
  have hM : 0 ≤ M := (norm_nonneg (matrixBilinearForm A)).trans hA
  -- At `y` the transformed coefficient only sees the value `a (Φ y)`.
  have hpp : pullbackPrincipal (shearAlong γ ν) a y =
      pullbackPrincipal (shearAlong γ ν) (fun _ => a (shearAlong γ ν y)) y := by
    simp only [pullbackPrincipal_apply]
  have h := norm_matrixBilinearForm_pullbackPrincipal_const_sub_le hν hγ hγν hK
    (B := a (shearAlong γ ν y)) hA y (shearAlong (-γ) ν x₀)
  rw [shearAlong_shearAlong_neg hγν, ← hpp] at h
  refine h.trans ?_
  calc _ ≤ (1 + K) ^ 2 * δ + 2 * M * (1 + K) * δ := by gcongr
    _ = δ * ((1 + K) ^ 2 + 2 * M * (1 + K)) := by ring

/-- **The frozen flattened coefficient.** Let `Φ = shearAlong γ ν` (with `‖ν‖ ≤ 1`) carry
`H = Φ⁻¹(Ω)` onto `Ω`, with inverse `Ψ = shearAlong (-γ) ν`, and `a' = pullbackPrincipal Φ a` for
`a` measurable on `Ω` with `‖a‖ ≤ Lam`. If `‖Dγ‖ ≤ K` and `Dγ` is within `ε` of `Dγ(x₀)` on a
measurable `s`, some `b` equal to `a'` on `Φ⁻¹(s)` is measurable and bounded by
`(1 + K)ⁿ⁺¹ (1 + K)² Lam` on `H`, within `(1 + K)² ‖a ∘ Φ - A‖ + 2 M (1 + K) ε` of the transform
at `Ψ x₀` of each `A` with `‖A‖ ≤ M`. -/
theorem exists_eqOn_pullbackPrincipal_and_norm_sub_le (hν : ‖ν‖ ≤ 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {Ω H : Opens E} (hpre : shearAlong γ ν ⁻¹' (Ω : Set E) = H)
    (hmpH : MeasurePreserving (shearAlong γ ν) (volume.restrict H) (volume.restrict Ω))
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict Ω))
    {Lam : ℝ} (hbd : ∀ x ∈ Ω, ‖matrixBilinearForm (a x)‖ ≤ Lam) {s : Set E} (hs : MeasurableSet s)
    {x₀ : E} {ε : ℝ} (hε : 0 ≤ ε) (hγs : ∀ x ∈ s, ‖fderiv ℝ γ x - fderiv ℝ γ x₀‖ ≤ ε) :
    ∃ b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      EqOn b (pullbackPrincipal (shearAlong γ ν) a) (shearAlong γ ν ⁻¹' s) ∧
      AEStronglyMeasurable b (volume.restrict H) ∧
      (∀ y ∈ H, ‖matrixBilinearForm (b y)‖ ≤
        (1 + K) ^ Fintype.card (Fin (n + 1)) * (1 + K) ^ 2 * Lam) ∧
      ∀ {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {M : ℝ}, ‖matrixBilinearForm A‖ ≤ M → ∀ y,
        ‖matrixBilinearForm (b y) - matrixBilinearForm
            (pullbackPrincipal (shearAlong γ ν) (fun _ => A) (shearAlong (-γ) ν x₀))‖ ≤
          (1 + K) ^ 2 * ‖matrixBilinearForm (a (shearAlong γ ν y)) - matrixBilinearForm A‖ +
            2 * M * (1 + K) * ε := by
  classical
  set z₀ := shearAlong (-γ) ν x₀
  have hz₀ : shearAlong γ ν z₀ = x₀ := shearAlong_shearAlong_neg hγν x₀
  set b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := (shearAlong γ ν ⁻¹' s).piecewise
    (pullbackPrincipal (shearAlong γ ν) a)
    (fun y => pullbackPrincipal (shearAlong γ ν) (fun _ => a (shearAlong γ ν y)) z₀) with hbdef
  -- Each `b y` is `a (Φ y)` transformed at a point `w` with `Dγ(Φ w)` within `ε` of `Dγ(x₀)`.
  have hbform (y : E) : ∃ w, b y = pullbackPrincipal (shearAlong γ ν)
      (fun _ => a (shearAlong γ ν y)) w ∧
        ‖fderiv ℝ γ (shearAlong γ ν w) - fderiv ℝ γ x₀‖ ≤ ε := by
    by_cases hy : y ∈ shearAlong γ ν ⁻¹' s
    · refine ⟨y, ?_, hγs _ hy⟩
      rw [hbdef, piecewise_eq_of_mem _ _ _ hy]
      simp only [pullbackPrincipal_apply]
    · refine ⟨z₀, by rw [hbdef, piecewise_eq_of_notMem _ _ _ hy], ?_⟩
      rwa [hz₀, sub_self, norm_zero]
  have hcont : Continuous fun B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ =>
      pullbackPrincipal (shearAlong γ ν) (fun _ => B) z₀ := by
    simp only [pullbackPrincipal_apply]
    fun_prop
  refine ⟨b, fun y hy => by rw [hbdef, piecewise_eq_of_mem _ _ _ hy],
    (aestronglyMeasurable_pullbackPrincipal_shearAlong hγ hγν hmpH ha).restrict.piecewise
      (hs.preimage (differentiable_shearAlong hγ).continuous.measurable).nullMeasurableSet
      (hcont.comp_aestronglyMeasurable (ha.comp_measurePreserving hmpH)).restrict,
    fun y hy => ?_, fun {A M} hA y => ?_⟩
  · -- The bound: `‖b y‖ ≤ (1 + K)² ‖a (Φ y)‖`, with `Φ y ∈ Ω`.
    have hyΩ : shearAlong γ ν y ∈ Ω := (Set.ext_iff.1 hpre y).2 hy
    have hL : 0 ≤ Lam :=
      (norm_nonneg (matrixBilinearForm (a (shearAlong γ ν y)))).trans (hbd _ hyΩ)
    obtain ⟨w, hw, -⟩ := hbform y
    rw [hw]
    calc _ ≤ (1 + K) ^ 2 * ‖matrixBilinearForm (a (shearAlong γ ν y))‖ :=
          norm_matrixBilinearForm_pullbackPrincipal_const_le hν hγ hγν hK _ w
      _ ≤ (1 + K) ^ 2 * Lam := by gcongr; exact hbd _ hyΩ
      _ ≤ (1 + K) ^ Fintype.card (Fin (n + 1)) * (1 + K) ^ 2 * Lam := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity)
          (one_le_pow₀ (le_add_of_nonneg_right K.coe_nonneg))
  · -- The comparison with the transformed constant.
    have hM : 0 ≤ M := (norm_nonneg (matrixBilinearForm A)).trans hA
    obtain ⟨w, hw, hwε⟩ := hbform y
    rw [hw]
    refine (norm_matrixBilinearForm_pullbackPrincipal_const_sub_le hν hγ hγν hK hA w z₀).trans ?_
    rw [hz₀]
    gcongr

open Metric in
/-- **Small mean oscillation after flattening.** Let the shear `Φ = shearAlong γ ν`, with
`‖ν‖ ≤ 1` and `‖Dγ‖ ≤ K`, carry `H = Φ⁻¹(Ω)` onto `Ω`, and let `B(c, r) ∩ H` have at least half
the measure of `B(c, r)`. If `A` is uniformly elliptic with constants `λ, Λ` and `a` has mean
deviation at most `δ` from `A` on `B(Φ c, (1 + K) r) ∩ Ω`, and `b` is within
`(1 + K)² ‖a ∘ Φ - A‖ + 2 M (1 + K) ε` of every constant `A` with `‖A‖ ≤ M` transformed at `z₀`,
then `b` has mean deviation at most `2 (1 + K)^(n+3) δ + 2 |Λ| (1 + K) ε` on `B(c, r) ∩ H` from
the transform of `A` at `z₀`, which is uniformly elliptic with constants `λ / (1 + K)²` and
`(1 + K)^(n+3) Λ`. -/
theorem uniformlyEllipticOn_pullbackPrincipal_and_setAverage_le_of_shearAlong (hν : ‖ν‖ ≤ 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {Ω H : Set E} (hpre : shearAlong γ ν ⁻¹' Ω = H)
    (hΩ : MeasurableSet Ω) {a b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict Ω)) {lam Lam : ℝ}
    (hbd : ∀ x ∈ Ω, ‖matrixBilinearForm (a x)‖ ≤ Lam) {z₀ : E} {ε δ : ℝ}
    (hbA : ∀ {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {M : ℝ}, ‖matrixBilinearForm A‖ ≤ M →
      ∀ y, ‖matrixBilinearForm (b y) -
          matrixBilinearForm (pullbackPrincipal (shearAlong γ ν) (fun _ => A) z₀)‖ ≤
        (1 + K) ^ 2 * ‖matrixBilinearForm (a (shearAlong γ ν y)) - matrixBilinearForm A‖ +
          2 * M * (1 + K) * ε)
    {c : E} {r : ℝ} (hr : 0 < r) (hhalf : volume.real (ball c r) ≤ 2 * volume.real (ball c r ∩ H))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : UniformlyEllipticOn (ball (shearAlong γ ν c) ((1 + K) * r)) (fun _ => A) lam Lam)
    (havg : ⨍ x in ball (shearAlong γ ν c) ((1 + K) * r) ∩ Ω,
      ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) :
    UniformlyEllipticOn (ball c r)
        (fun _ => pullbackPrincipal (shearAlong γ ν) (fun _ => A) z₀) (1 * lam / (1 + K) ^ 2)
        ((1 + K) ^ Fintype.card (Fin (n + 1)) * (1 + K) ^ 2 * Lam) ∧
      ⨍ y in ball c r ∩ H, ‖matrixBilinearForm (b y) -
          matrixBilinearForm (pullbackPrincipal (shearAlong γ ν) (fun _ => A) z₀)‖ ≤
        2 * (1 + K) ^ 2 * (1 + K) ^ (n + 1) * δ + 2 * |Lam| * (1 + K) * ε := by
  obtain ⟨hlam, hlL, hAx⟩ := uniformlyEllipticOn_iff.1 hA
  have hAu : UniformlyEllipticOn univ (fun _ : E => A) lam Lam :=
    uniformlyEllipticOn_iff.2 ⟨hlam, hlL, fun _ _ => hAx (mem_ball_self (by positivity))⟩
  have hAM : ‖matrixBilinearForm A‖ ≤ |Lam| :=
    (hAu.opNorm_matrixBilinearForm_le (mem_univ c)).trans (le_abs_self _)
  refine ⟨(uniformlyEllipticOn_pullbackPrincipal_shearAlong_const hν hγ hγν hK hAu
    z₀).mono_set (subset_univ _), ?_⟩
  have hfi : IntegrableOn (fun x => ‖matrixBilinearForm (a x) - matrixBilinearForm A‖)
      (ball (shearAlong γ ν c) ((1 + K) * r) ∩ Ω) :=
    IntegrableOn.of_bound ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top)
      (aestronglyMeasurable_norm_matrixBilinearForm_sub
        (ha.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)) A) (Lam + |Lam|)
      ((ae_restrict_iff' (measurableSet_ball.inter hΩ)).2
        (Filter.Eventually.of_forall fun x hx => by
          rw [norm_norm (matrixBilinearForm (a x) - matrixBilinearForm A)]
          exact (norm_sub_le (matrixBilinearForm (a x)) (matrixBilinearForm A)).trans
            (add_le_add (hbd x hx.2) hAM)))
  have hLip : LipschitzWith K γ :=
    lipschitzWith_of_norm_hasFDerivAt_le (fun x ↦ (hγ x).hasFDerivAt) hK
  have hset := setAverage_le_of_le_mul_comp_shearAlong_add hν hLip hγν hpre.ge hr hhalf
    (f := fun x => ‖matrixBilinearForm (a x) - matrixBilinearForm A‖)
    (g := fun y => ‖matrixBilinearForm (b y) -
      matrixBilinearForm (pullbackPrincipal (shearAlong γ ν) (fun _ => A) z₀)‖)
    (α := (1 + K) ^ 2) (κ := 2 * |Lam| * (1 + K) * ε)
    (Filter.Eventually.of_forall fun x =>
      norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A)) hfi
    (Filter.Eventually.of_forall fun y => norm_nonneg (matrixBilinearForm (b y) -
      matrixBilinearForm (pullbackPrincipal (shearAlong γ ν) (fun _ => A) z₀)))
    (by positivity) (Filter.Eventually.of_forall fun y => hbA hAM y)
  rw [finrank_euclideanSpace_fin] at hset
  refine hset.trans ?_
  gcongr

end ShearCoefficients

end PDE

end TauCeti
