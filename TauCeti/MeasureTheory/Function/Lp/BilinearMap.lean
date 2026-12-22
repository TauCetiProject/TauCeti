/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Bilinear maps with `L∞` coefficients on `Lᵖ` spaces

An essentially bounded field of continuous bilinear maps acts on an `Lᵖ` function and an `Lᵠ`
function, for Hölder conjugate exponents `p` and `q`, by pointwise evaluation and integration.
The integrated bilinear map depends continuously and linearly on the coefficient field.
The construction uses Mathlib's Hölder multiplication and `Lᵖ` pairing. The motivating case
is a field of bilinear forms acting on two square-integrable functions.

The integrability of the pointwise action, for functions rather than `Lᵖ` classes, is
`MeasureTheory.MemLp.integrable_bilinear_apply` in `TauCeti.MeasureTheory.Function.Holder`.

## Main declarations

* `TauCeti.lpBilinearMap`: the continuous linear map from `L∞` fields to integrated bilinear maps.
* `TauCeti.lpBilinearMap_apply`: its integral characterization.
* `TauCeti.norm_lpBilinearMap_le`: the operator norm bound `‖lpBilinearMap μ B‖ ≤ ‖B‖`.
* `TauCeti.mul_norm_sq_le_lpBilinearMap`: a pointwise coercivity bound integrates on `L²`.
* `MeasureTheory.MemLp.smul_mul`: an essentially bounded function `V` gives the essentially
  bounded field `z ↦ V z • (s, t) ↦ s t` of bilinear forms on `ℝ`.
-/

public section

noncomputable section

namespace TauCeti

open ENNReal MeasureTheory

variable {X 𝕜 E F G : Type*} [MeasurableSpace X] [NontriviallyNormedField 𝕜]
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedSpace ℝ G] [SMulCommClass ℝ 𝕜 G]
  [CompleteSpace G]
variable {p q : ℝ≥0∞} [HolderConjugate p q] [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The continuous linear map sending an `L∞` field of bilinear maps to its integrated
continuous bilinear map on `Lᵖ × Lᵠ`, for Hölder conjugate exponents `p` and `q`. -/
noncomputable def lpBilinearMap (μ : Measure X) :
    Lp (E →L[𝕜] F →L[𝕜] G) ⊤ μ →L[𝕜] Lp E p μ →L[𝕜] Lp F q μ →L[𝕜] G :=
  (ContinuousLinearMap.compL 𝕜 (Lp E p μ) (Lp (F →L[𝕜] G) p μ) (Lp F q μ →L[𝕜] G)
    ((ContinuousLinearMap.id 𝕜 (F →L[𝕜] G)).lpPairing μ p q)).comp
      ((ContinuousLinearMap.id 𝕜 (E →L[𝕜] F →L[𝕜] G)).holderL μ ⊤ p p)

/-- The bilinear map with `L∞` coefficients is the integral of its pointwise action. -/
@[simp]
theorem lpBilinearMap_apply (μ : Measure X) (B : Lp (E →L[𝕜] F →L[𝕜] G) ⊤ μ) (U : Lp E p μ)
    (V : Lp F q μ) : lpBilinearMap μ B U V = ∫ x, B x (U x) (V x) ∂μ := by
  rw [lpBilinearMap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(ContinuousLinearMap.id 𝕜 (E →L[𝕜] F →L[𝕜] G)).coeFn_holder
    (𝕜 := 𝕜) (r := p) B U] with x hx
  simp [hx]

/-- The operator norm of the integrated form is bounded by the essential supremum of the
coefficient norm. -/
theorem norm_lpBilinearMap_le (μ : Measure X) (B : Lp (E →L[𝕜] F →L[𝕜] G) ⊤ μ) :
    ‖lpBilinearMap (p := p) (q := q) μ B‖ ≤ ‖B‖ := by
  let P := (ContinuousLinearMap.id 𝕜 (F →L[𝕜] G)).lpPairing μ p q
  let H : Lp (E →L[𝕜] F →L[𝕜] G) ⊤ μ →L[𝕜]
      Lp E p μ →L[𝕜] Lp (F →L[𝕜] G) p μ :=
    (ContinuousLinearMap.id 𝕜 (E →L[𝕜] F →L[𝕜] G)).holderL μ ⊤ p p
  have hP : ‖P‖ ≤ 1 :=
    (ContinuousLinearMap.norm_lpPairing_le _).trans ContinuousLinearMap.norm_id_le
  have hH : ‖H‖ ≤ 1 :=
    (ContinuousLinearMap.norm_holderL_le _).trans ContinuousLinearMap.norm_id_le
  calc
    ‖lpBilinearMap (p := p) (q := q) μ B‖ ≤ ‖P‖ * ‖H B‖ :=
      by simpa only [lpBilinearMap, P, H, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.compL_apply] using ContinuousLinearMap.opNorm_comp_le P (H B)
    _ ≤ 1 * ‖B‖ :=
      mul_le_mul hP ((H.le_opNorm B).trans (mul_le_of_le_one_left (norm_nonneg _) hH))
        (norm_nonneg _) zero_le_one
    _ = ‖B‖ := one_mul _

end TauCeti

namespace TauCeti

open MeasureTheory

/-- A uniform pointwise lower bound for an essentially bounded bilinear field gives the same
diagonal lower bound for its integrated form on `L²`. -/
theorem mul_norm_sq_le_lpBilinearMap {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Lp (E →L[ℝ] E →L[ℝ] ℝ) ⊤ μ) {c : ℝ}
    (hB : ∀ᵐ x ∂μ, ∀ v, c * ‖v‖ ^ 2 ≤ B x v v) (u : Lp E 2 μ) :
    c * ‖u‖ ^ 2 ≤ lpBilinearMap μ B u u := by
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul, lpBilinearMap_apply]
  refine integral_mono_ae (((Lp.memLp u).integrable_norm_pow two_ne_zero).const_mul c)
    (MemLp.integrable_bilinear_apply (𝕜 := ℝ) (p := 2) (q := 2)
      (Lp.memLp B) (Lp.memLp u) (Lp.memLp u)) ?_
  filter_upwards [hB] with x hx using hx _

end TauCeti

namespace MeasureTheory

/-- An essentially bounded function `V` gives the essentially bounded field
`z ↦ V z • (s, t) ↦ s t` of bilinear forms on `ℝ`, the coefficient field of the bilinear form
`(u, v) ↦ ∫ V u v`. -/
theorem MemLp.smul_mul {X : Type*} [MeasurableSpace X] {μ : Measure X} {V : X → ℝ}
    (hV : MemLp V ⊤ μ) : MemLp (fun z ↦ V z • ContinuousLinearMap.mul ℝ ℝ) ⊤ μ := by
  -- The source and target of the composed map are named explicitly: unification does not
  -- recover them from the expected type.
  convert ContinuousLinearMap.comp_memLp' (𝕜 := ℝ) (𝕜' := ℝ) (σ := RingHom.id ℝ)
    (F := ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.mul ℝ ℝ) :
      ℝ →L[ℝ] ℝ →L[ℝ] ℝ →L[ℝ] ℝ) hV using 1
  ext z
  simp

end MeasureTheory

end
