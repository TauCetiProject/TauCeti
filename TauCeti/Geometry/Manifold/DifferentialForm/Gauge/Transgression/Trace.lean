/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Transgression
import TauCeti.Geometry.Lie.Adjoint.OperatorExponential
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Algebra

/-!
# The transgression form of a trace

Let `L : 𝔨 → 𝔸` be a representation of a Lie algebra `𝔨` in a normed algebra `𝔸`, such as the
inclusion of a matrix Lie algebra in the matrices, and let `τ` be a trace on `𝔸`, a continuous
linear map with `τ(xy) = τ(yx)`. The transgression form (`TauCeti.gaugeTransgression`) of a
`𝔨`-valued one-form `A`, for the trace form `f(X, Y) = τ(L X * L Y)`, is the Chern–Simons form

`T_f(A) = τ(a ∧ da + ⅔ a ∧ a ∧ a)`, `a = L ∘ A`

(`TauCeti.gaugeTransgression_eq_mapCoeff_trace`), where the wedges are taken along the
multiplication of `𝔸`. If `A` is flat, then `da = -a ∧ a` and this is `-⅓ τ(a ∧ a ∧ a)`
(`TauCeti.gaugeTransgression_eq_mapCoeff_trace_of_gaugeCurvature_eq_zero`).

## References

* S.-J. Oh, D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604 (the transgression form
  `T_f(A)` of a potential).
-/

public section

noncomputable section

open ContinuousMultilinearMap (symmetric)
open scoped Manifold ContDiff

namespace TauCeti

open Lie (continuousCommutator continuousCommutator_apply)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔨 : Type*} [NormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨} (L : 𝔨 →L[ℝ] 𝔸) (hL : ∀ x y, L (β x y) = L x * L y - L y * L x)
  (τ : 𝔸 →L[ℝ] W) (hτ : ∀ x y, τ (x * y) = τ (y * x)) {f : 𝔨 [×2]→L[ℝ] W}
  (hf : ∀ v, f v = τ (L (v 0) * L (v 1)))

include hτ in
omit [CompleteSpace W] in
/-- A two-form commutes with a one-form under the trace. -/
private theorem mapCoeff_trace_wedgeWith_comm (φ : SmoothForm I M 𝔸 2) (ψ : SmoothForm I M 𝔸 1) :
    SmoothForm.mapCoeff (k := 3) τ (SmoothForm.wedgeWith (k := 2) (l := 1) (.mul ℝ 𝔸) φ ψ) =
      SmoothForm.mapCoeff (k := 3) τ (SmoothForm.wedgeWith (k := 1) (l := 2) (.mul ℝ 𝔸) ψ φ) := by
  refine SmoothBundleForm.ext fun x v ↦ ?_
  have h := SmoothForm.mapCoeff_wedgeWith_mul_comm_apply (k := 2) (l := 1) τ hτ φ ψ x v
  -- The indices `Fin (1 + 2)` and `Fin (2 + 1)` are both `Fin 3`, and the cast is the identity.
  have hcast : v ∘ Fin.cast (Nat.add_comm 1 2) = v := funext fun i ↦ congrArg v (Fin.cast_eq_self i)
  rwa [mul_one, neg_one_sq, one_smul, hcast] at h

include hL hτ hf

/-- **The transgression form of a trace** is the Chern–Simons form
`T_f(A) = τ(a ∧ da + ⅔ a ∧ a ∧ a)`, for `a = L ∘ A` and `f(X, Y) = τ(L X * L Y)`. -/
theorem gaugeTransgression_eq_mapCoeff_trace (A : SmoothForm I M 𝔨 1) :
    gaugeTransgression (k := 1) β f A =
      SmoothForm.mapCoeff (k := 3) τ
        (SmoothForm.wedgeWith (k := 1) (l := 2) (.mul ℝ 𝔸) (SmoothForm.mapCoeff L A)
            (mextDerivₗ I 1 (SmoothForm.mapCoeff L A)) +
          (2 / 3 : ℝ) • SmoothForm.wedgeWith (k := 2) (l := 1) (.mul ℝ 𝔸)
            (SmoothForm.wedgeWith (.mul ℝ 𝔸) (SmoothForm.mapCoeff L A) (SmoothForm.mapCoeff L A))
            (SmoothForm.mapCoeff L A)) := by
  -- The trace form as a bilinear map, and the wedges along it.
  let μ : 𝔸 →L[ℝ] 𝔸 →L[ℝ] W := (ContinuousLinearMap.postcomp 𝔸 τ).comp (.mul ℝ 𝔸)
  have hsymm : f ∈ symmetric ℝ 𝔨 W (Fin 2) := by
    refine ContinuousMultilinearMap.mem_symmetric.2 fun v σ ↦ ?_
    rw [hf, hf]
    obtain rfl | rfl : σ = 1 ∨ σ = Equiv.swap 0 1 := by decide +revert
    · rfl
    · simp [hτ (L (v 1))]
  have hwedge {k l : ℕ} (φ : SmoothForm I M 𝔨 k) (ψ : SmoothForm I M 𝔨 l) :
      SmoothForm.wedgeWith (μ.bilinearComp L L) φ ψ =
        SmoothForm.mapCoeff τ (SmoothForm.wedgeWith (.mul ℝ 𝔸) (SmoothForm.mapCoeff L φ)
          (SmoothForm.mapCoeff L ψ)) := by
    rw [SmoothForm.mapCoeff_wedgeWith_eq_postcomp, SmoothForm.mapCoeff_wedgeWith_mapCoeff]
  -- `L` carries the bracket to the commutator, and `[a ∧ a] = 2 a ∧ a`.
  have hbr : SmoothForm.mapCoeff L (SmoothForm.wedgeWith β A A) =
      (2 : ℝ) • SmoothForm.wedgeWith (.mul ℝ 𝔸) (SmoothForm.mapCoeff L A)
        (SmoothForm.mapCoeff L A) := by
    rw [SmoothForm.mapCoeff_wedgeWith β (continuousCommutator ℝ) L L L fun x y ↦ by
      rw [hL, continuousCommutator_apply],
      SmoothForm.wedgeWith_commutator_self_of_odd (continuousCommutator_apply ℝ) odd_one]
  rw [gaugeTransgression_eq_of_bilinear β hsymm (B := μ.bilinearComp L L) (fun v ↦ hf v) A,
    hwedge, hwedge, hbr, ← SmoothForm.mextDerivₗ_mapCoeff, map_smul, LinearMap.smul_apply,
    map_smul, smul_smul, map_add, map_smul]
  refine congrArg₂ (· + ·) (mapCoeff_trace_wedgeWith_comm τ hτ _ _) ?_
  exact congrArg (· • _) (by norm_num)

/-- **The transgression form of a flat potential for a trace** is `T_f(A) = -⅓ τ(a ∧ a ∧ a)`, for
`a = L ∘ A` and `f(X, Y) = τ(L X * L Y)`. -/
theorem gaugeTransgression_eq_mapCoeff_trace_of_gaugeCurvature_eq_zero {A : SmoothForm I M 𝔨 1}
    (hA : gaugeCurvature β A = 0) :
    gaugeTransgression (k := 1) β f A =
      -(3 : ℝ)⁻¹ • SmoothForm.mapCoeff (k := 3) τ
        (SmoothForm.wedgeWith (k := 2) (l := 1) (.mul ℝ 𝔸)
          (SmoothForm.wedgeWith (.mul ℝ 𝔸) (SmoothForm.mapCoeff L A) (SmoothForm.mapCoeff L A))
          (SmoothForm.mapCoeff L A)) := by
  -- The structure equation `da = -a ∧ a`.
  have hd : mextDerivₗ I 1 (SmoothForm.mapCoeff L A) =
      -SmoothForm.wedgeWith (.mul ℝ 𝔸) (SmoothForm.mapCoeff L A) (SmoothForm.mapCoeff L A) := by
    have hA' := congrArg (SmoothForm.mapCoeff L) hA
    rw [mapCoeff_gaugeCurvature β (continuousCommutator ℝ) L fun x y ↦ by
      rw [hL, continuousCommutator_apply], gaugeCurvature_def,
      SmoothForm.wedgeWith_commutator_self_of_odd (continuousCommutator_apply ℝ) odd_one,
      smul_smul, map_zero] at hA'
    simpa using eq_neg_of_add_eq_zero_left hA'
  rw [gaugeTransgression_eq_mapCoeff_trace L hL τ hτ hf, hd, map_neg, map_add, map_neg,
    ← mapCoeff_trace_wedgeWith_comm τ hτ, map_smul]
  module

end TauCeti
