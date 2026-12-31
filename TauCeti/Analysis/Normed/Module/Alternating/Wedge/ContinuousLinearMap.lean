/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Alternating.Wedge
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic

/-!
# The paired wedge as a continuous trilinear map

The paired wedge depends continuously and linearly on each of its three inputs: the bilinear
pairing and the two alternating maps. `pairedWedgeCLM` bundles this dependence, with the binomial
operator-norm bound. This permits applying the usual calculus of continuous linear maps to
families of forms, including pairings that vary with the base point. For a fixed pairing `μ`,
`pairedWedgeApplyCLM μ v` bundles the evaluation `(ψ, φ) ↦ (φ ∧ ψ) v` of the wedge on a fixed family
of vectors as a continuous bilinear map, the form used to integrate wedges against test forms;
`wedgeApplyCLM v` is its case of real-valued forms. As a consequence, the wedge powers `ψ ↦ ψ ^ m`
of real forms are continuous (`continuous_wedgePow`).

The construction uses `ContinuousAlternatingMap.pairedWedge` and its norm bound, together with
Mathlib's `LinearMap.mkContinuous₂`. The normalization follows John M. Lee, *Introduction to Smooth
Manifolds*, second edition, Chapter 14.
-/

public section

noncomputable section

namespace ContinuousAlternatingMap

variable {E F₁ F₂ F₃ : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [SeminormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [SeminormedAddCommGroup F₃] [NormedSpace ℝ F₃] {k l : ℕ}

/-- The paired wedge, bundled as a continuous linear map in the pairing with values in
continuous bilinear maps of alternating maps. -/
def pairedWedgeCLM : (F₁ →L[ℝ] F₂ →L[ℝ] F₃) →L[ℝ]
    (E [⋀^Fin k]→L[ℝ] F₁) →L[ℝ] (E [⋀^Fin l]→L[ℝ] F₂) →L[ℝ]
      E [⋀^Fin (k + l)]→L[ℝ] F₃ := by
  -- Cache the canonical inner operator-space instances to keep typeclass synthesis shallow.
  letI : SeminormedAddCommGroup
      ((E [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] (E [⋀^Fin (k + l)]→L[ℝ] F₃)) := inferInstance
  letI : NormedSpace ℝ
      ((E [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] (E [⋀^Fin (k + l)]→L[ℝ] F₃)) := inferInstance
  letI : SeminormedAddCommGroup
      ((E [⋀^Fin k]→L[ℝ] F₁) →L[ℝ] (E [⋀^Fin l]→L[ℝ] F₂) →L[ℝ]
        E [⋀^Fin (k + l)]→L[ℝ] F₃) := inferInstance
  letI : NormedSpace ℝ
      ((E [⋀^Fin k]→L[ℝ] F₁) →L[ℝ] (E [⋀^Fin l]→L[ℝ] F₂) →L[ℝ]
        E [⋀^Fin (k + l)]→L[ℝ] F₃) := inferInstance
  let B (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) :
      (E [⋀^Fin k]→L[ℝ] F₁) →L[ℝ] (E [⋀^Fin l]→L[ℝ] F₂) →L[ℝ]
        E [⋀^Fin (k + l)]→L[ℝ] F₃ :=
    (LinearMap.mk₂ ℝ (pairedWedge μ μ.continuous₂)
      (pairedWedge_add_left μ μ.continuous₂) (pairedWedge_smul_left μ μ.continuous₂)
      (pairedWedge_add_right μ μ.continuous₂)
      (pairedWedge_smul_right μ μ.continuous₂)).mkContinuous₂
        ((k + l).choose k * ‖μ‖) (norm_pairedWedge_le μ)
  have hB (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
      (φ : E [⋀^Fin k]→L[ℝ] F₁) (ψ : E [⋀^Fin l]→L[ℝ] F₂) :
      B μ φ ψ = pairedWedge μ μ.continuous₂ φ ψ := by
    dsimp only [B]
    exact (LinearMap.mkContinuous₂_apply _ _ φ ψ).trans (LinearMap.mk₂_apply ℝ _ φ ψ)
  have hnorm (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) :
      ‖B μ‖ ≤ (k + l).choose k * ‖μ‖ :=
    LinearMap.mkContinuous₂_norm_le _ (by positivity) _
  exact LinearMap.mkContinuous
    { toFun := B
      map_add' := fun μ ν ↦ by
        apply ContinuousLinearMap.ext
        intro φ
        apply ContinuousLinearMap.ext
        intro ψ
        simpa only [hB, _root_.add_apply] using
          pairedWedge_add_pairing μ ν μ.continuous₂ ν.continuous₂ φ ψ
      map_smul' := fun c μ ↦ by
        apply ContinuousLinearMap.ext
        intro φ
        apply ContinuousLinearMap.ext
        intro ψ
        simpa only [hB, _root_.smul_apply, RingHom.id_apply] using
          pairedWedge_smul_pairing c μ μ.continuous₂ φ ψ }
    ((k + l).choose k) hnorm

/-- Evaluation of the bundled paired wedge recovers `ContinuousAlternatingMap.pairedWedge`. -/
@[simp] theorem pairedWedgeCLM_apply (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (φ : E [⋀^Fin k]→L[ℝ] F₁) (ψ : E [⋀^Fin l]→L[ℝ] F₂) :
    pairedWedgeCLM μ φ ψ = pairedWedge μ μ.continuous₂ φ ψ := by
  -- Evaluate the outer bounded linear map, then the bounded bilinear map and its algebraic map.
  simp only [pairedWedgeCLM, LinearMap.mkContinuous_apply]
  exact (LinearMap.mkContinuous₂_apply _ (norm_pairedWedge_le μ) φ ψ).trans
    (LinearMap.mk₂_apply ℝ _ φ ψ)

/-- The operator norm of the bundled paired wedge is bounded by the binomial coefficient. -/
theorem norm_pairedWedgeCLM_le :
    @norm _ (by
      let : SeminormedAddCommGroup
          ((E [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] (E [⋀^Fin (k + l)]→L[ℝ] F₃)) := inferInstance
      let : NormedSpace ℝ
          ((E [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] (E [⋀^Fin (k + l)]→L[ℝ] F₃)) := inferInstance
      let : SeminormedAddCommGroup
          ((E [⋀^Fin k]→L[ℝ] F₁) →L[ℝ] (E [⋀^Fin l]→L[ℝ] F₂) →L[ℝ]
            E [⋀^Fin (k + l)]→L[ℝ] F₃) := inferInstance
      let : NormedSpace ℝ
          ((E [⋀^Fin k]→L[ℝ] F₁) →L[ℝ] (E [⋀^Fin l]→L[ℝ] F₂) →L[ℝ]
            E [⋀^Fin (k + l)]→L[ℝ] F₃) := inferInstance
      let : SeminormedAddCommGroup (F₁ →L[ℝ] F₂ →L[ℝ] F₃) := inferInstance
      let : NormedSpace ℝ (F₁ →L[ℝ] F₂ →L[ℝ] F₃) := inferInstance
      infer_instance)
      (pairedWedgeCLM (E := E) (F₁ := F₁) (F₂ := F₂) (F₃ := F₃) (k := k) (l := l)) ≤
      (k + l).choose k := by
  let : SeminormedAddCommGroup
      ((E [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] (E [⋀^Fin (k + l)]→L[ℝ] F₃)) := inferInstance
  let : NormedSpace ℝ
      ((E [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] (E [⋀^Fin (k + l)]→L[ℝ] F₃)) := inferInstance
  let : SeminormedAddCommGroup
      ((E [⋀^Fin k]→L[ℝ] F₁) →L[ℝ] (E [⋀^Fin l]→L[ℝ] F₂) →L[ℝ]
        E [⋀^Fin (k + l)]→L[ℝ] F₃) := inferInstance
  let : NormedSpace ℝ
      ((E [⋀^Fin k]→L[ℝ] F₁) →L[ℝ] (E [⋀^Fin l]→L[ℝ] F₂) →L[ℝ]
        E [⋀^Fin (k + l)]→L[ℝ] F₃) := inferInstance
  let : SeminormedAddCommGroup (F₁ →L[ℝ] F₂ →L[ℝ] F₃) := inferInstance
  let : NormedSpace ℝ (F₁ →L[ℝ] F₂ →L[ℝ] F₃) := inferInstance
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro μ
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
  intro φ ψ
  simpa only [pairedWedgeCLM_apply] using norm_pairedWedge_le μ φ ψ

/-- The paired wedge evaluated on a family `v` of `k + l` vectors, as the continuous bilinear map
`(ψ, φ) ↦ (φ ∧ ψ) v` of an `l`-form `ψ` and a `k`-form `φ`, for a fixed pairing `μ` of their
coefficients. -/
def pairedWedgeApplyCLM (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (v : Fin (k + l) → E) :
    (E [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] (E [⋀^Fin k]→L[ℝ] F₁) →L[ℝ] F₃ :=
  ContinuousLinearMap.compL ℝ _ _ F₃ (ContinuousAlternatingMap.apply ℝ E F₃ v) ∘L
    (pairedWedgeCLM μ).flip

/-- Evaluation of `pairedWedgeApplyCLM μ v` is the paired wedge evaluated on `v`. -/
@[simp] theorem pairedWedgeApplyCLM_apply (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (v : Fin (k + l) → E)
    (ψ : E [⋀^Fin l]→L[ℝ] F₂) (φ : E [⋀^Fin k]→L[ℝ] F₁) :
    pairedWedgeApplyCLM μ v ψ φ = pairedWedge μ μ.continuous₂ φ ψ v := by
  simp [pairedWedgeApplyCLM]

/-- The real wedge evaluated on a family `v` of `k + l` vectors, as the continuous bilinear map
`(ψ, φ) ↦ (φ ∧ ψ) v` of an `l`-form `ψ` and a `k`-form `φ`. -/
def wedgeApplyCLM (v : Fin (k + l) → E) :
    (E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  pairedWedgeApplyCLM (ContinuousLinearMap.mul ℝ ℝ) v

/-- Evaluation of `wedgeApplyCLM v` is the wedge evaluated on `v`. -/
@[simp] theorem wedgeApplyCLM_apply (v : Fin (k + l) → E) (ψ : E [⋀^Fin l]→L[ℝ] ℝ)
    (φ : E [⋀^Fin k]→L[ℝ] ℝ) : wedgeApplyCLM v ψ φ = wedge φ ψ v := by
  simp [wedgeApplyCLM, wedge_def]

/-- The wedge powers of a real form depend continuously on the form. -/
theorem continuous_wedgePow (m : ℕ) : Continuous fun ψ : E [⋀^Fin k]→L[ℝ] ℝ ↦ ψ.wedgePow m := by
  induction m with
  | zero =>
    have h (ψ : E [⋀^Fin k]→L[ℝ] ℝ) : ψ.wedgePow 0 = (0 : E [⋀^Fin k]→L[ℝ] ℝ).wedgePow 0 := by
      ext v
      rw [wedgePow_zero_apply, wedgePow_zero_apply]
    exact continuous_const.congr fun ψ ↦ (h ψ).symm
  | succ m ih =>
    simp only [wedgePow_succ, ← pairedWedgeCLM_apply]
    exact (pairedWedgeCLM (ContinuousLinearMap.mul ℝ ℝ)).continuous₂.comp
      (ih.prodMk continuous_id)

end ContinuousAlternatingMap
