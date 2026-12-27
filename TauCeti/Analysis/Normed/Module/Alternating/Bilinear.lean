/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-!
# Alternatization of a continuous bilinear map

A continuous bilinear map `B : E →L[𝕜] E →L[𝕜] F` has the alternatization
`(v₀, v₁) ↦ B v₀ v₁ - B v₁ v₀`, a continuous alternating map in two arguments. This file packages
that operation as the continuous linear map `ContinuousAlternatingMap.alternatizeBilinCLM 𝕜 E F`
from bilinear maps to alternating two-forms: `E →L[𝕜] F` is identified with the continuous
alternating maps in one argument and Mathlib's `ContinuousAlternatingMap.alternatizeUncurryFinCLM`
is applied. Being a continuous linear map, the operator transports smoothness, so a smooth family
of bilinear maps has a smooth alternatization. As in Mathlib's `alternatizeUncurryFin`, no factor
`2⁻¹` is built in, so the construction is available over every normed field.

## Main declarations

* `TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM`: the alternatization of continuous
  bilinear maps, as a continuous linear map into the continuous alternating two-forms.
* `TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM_apply`: it evaluates to
  `B (v 0) (v 1) - B (v 1) (v 0)`.
* `TauCeti.ContinuousAlternatingMap.inv_two_smul_alternatizeBilinCLM_apply_of_skew`: for a skew `B`,
  half the alternatization evaluates to `B (v 0) (v 1)`.
* `TauCeti.ContinuousAlternatingMap.norm_alternatizeBilinCLM_apply_le`: the alternatization of `B`
  has norm at most `2 ‖B‖`.
* `TauCeti.ContinuousAlternatingMap.norm_inv_two_smul_alternatizeBilinCLM_apply_le`: half the
  alternatization of `B` has norm at most `‖B‖`.
* `ContinuousAlternatingMap.compContinuousLinearMap_apply_vecCons_two`: the pullback of a
  two-form along a continuous linear map, evaluated on `(u, w)`, is the form evaluated on
  `(L u, L w)`.
* `ContinuousAlternatingMap.nondegenerate_compContinuousLinearEquiv`: a two-form with trivial left
  kernel keeps a trivial left kernel when pulled back along a continuous linear equivalence.
-/

public section

namespace TauCeti

namespace ContinuousAlternatingMap

variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The alternatization `B ↦ ((v₀, v₁) ↦ B v₀ v₁ - B v₁ v₀)` of a continuous bilinear map, as a
continuous linear map into the continuous alternating two-forms. It is Mathlib's
`ContinuousAlternatingMap.alternatizeUncurryFinCLM` in one alternating argument, precomposed with
the identification of `E →L[𝕜] F` with the continuous alternating maps in one argument. -/
noncomputable def alternatizeBilinCLM : (E →L[𝕜] E →L[𝕜] F) →L[𝕜] E [⋀^Fin 2]→L[𝕜] F :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM 𝕜 E F).comp
    (ContinuousLinearMap.compL 𝕜 E (E →L[𝕜] F) (E [⋀^Fin 1]→L[𝕜] F)
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := 𝕜) (E := E) (F := F)
        (0 : Fin 1)).toContinuousLinearEquiv : (E →L[𝕜] F) →L[𝕜] E [⋀^Fin 1]→L[𝕜] F))

variable {𝕜 E F}

/-- The alternatization of a continuous bilinear map `B` evaluates on `v : Fin 2 → E` to
`B (v 0) (v 1) - B (v 1) (v 0)`. -/
@[simp]
lemma alternatizeBilinCLM_apply (B : E →L[𝕜] E →L[𝕜] F) (v : Fin 2 → E) :
    alternatizeBilinCLM 𝕜 E F B v = B (v 0) (v 1) - B (v 1) (v 0) := by
  simp [alternatizeBilinCLM, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_two, Fin.removeNth_apply, sub_eq_add_neg]

/-- Half the alternatization of a skew bilinear map `B` is `B`, read as an alternating map. -/
lemma inv_two_smul_alternatizeBilinCLM_apply_of_skew [NeZero (2 : 𝕜)] {B : E →L[𝕜] E →L[𝕜] F}
    (hB : ∀ v w, B w v = -B v w) (v : Fin 2 → E) :
    ((2⁻¹ : 𝕜) • alternatizeBilinCLM 𝕜 E F B) v = B (v 0) (v 1) := by
  rw [_root_.smul_apply, alternatizeBilinCLM_apply, hB (v 0) (v 1), sub_neg_eq_add, ← two_smul 𝕜,
    inv_smul_smul₀ two_ne_zero]

/-- Alternating the one-form induced by a bilinear map is its bilinear alternatization. -/
lemma alternatizeUncurryFin_ofSubsingletonLIE_comp (B : E →L[𝕜] E →L[𝕜] F) :
    ContinuousAlternatingMap.alternatizeUncurryFin
        ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := 𝕜) (E := E) (F := F)
          (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp B) =
      alternatizeBilinCLM 𝕜 E F B := by
  rfl

/-- The alternatization of a continuous bilinear map `B` has norm at most `2 ‖B‖`. -/
lemma norm_alternatizeBilinCLM_apply_le (B : E →L[𝕜] E →L[𝕜] F) :
    ‖alternatizeBilinCLM 𝕜 E F B‖ ≤ 2 * ‖B‖ := by
  rw [← alternatizeUncurryFin_ofSubsingletonLIE_comp]
  refine (ContinuousAlternatingMap.norm_alternatizeUncurryFin_le _).trans_eq ?_
  norm_num

/-- Half the alternatization of a continuous bilinear map `B` has norm at most `‖B‖`. -/
lemma norm_inv_two_smul_alternatizeBilinCLM_apply_le [NormedAlgebra ℝ 𝕜]
    (B : E →L[𝕜] E →L[𝕜] F) : ‖(2⁻¹ : 𝕜) • alternatizeBilinCLM 𝕜 E F B‖ ≤ ‖B‖ := by
  have h2 : ‖(2 : 𝕜)‖ = 2 := by
    rw [← map_ofNat (algebraMap ℝ 𝕜) 2, norm_algebraMap', Real.norm_ofNat]
  rw [norm_smul, norm_inv, h2]
  linarith [norm_alternatizeBilinCLM_apply_le B]

end ContinuousAlternatingMap

end TauCeti

namespace ContinuousAlternatingMap

section Pullback

variable {R M M' N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid M'] [Module R M'] [TopologicalSpace M'] [AddCommMonoid N] [Module R N]
  [TopologicalSpace N]

/-- The pullback of a two-form along a continuous linear map, evaluated on `(u, w)`, is the form
evaluated on `(L u, L w)`. -/
theorem compContinuousLinearMap_apply_vecCons_two (a : M [⋀^Fin 2]→L[R] N) (L : M' →L[R] M)
    (u w : M') : a.compContinuousLinearMap L ![u, w] = a ![L u, L w] := by
  rw [compContinuousLinearMap_apply]
  congr 1
  ext i
  fin_cases i <;> rfl

end Pullback

variable {𝕜 F V W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- A two-form with trivial left kernel, pulled back along a continuous linear equivalence, still
has trivial left kernel. -/
theorem nondegenerate_compContinuousLinearEquiv (a : V [⋀^Fin 2]→L[𝕜] W) (e : F ≃L[𝕜] V)
    (hnd : ∀ v, (∀ w, a ![v, w] = 0) → v = 0) :
    ∀ v, (∀ w, a.compContinuousLinearMap (e : F →L[𝕜] V) ![v, w] = 0) → v = 0 := fun v hv ↦ by
  refine e.injective ((hnd (e v) fun w ↦ ?_).trans e.map_zero.symm)
  simpa [-compContinuousLinearMap_apply, compContinuousLinearMap_apply_vecCons_two] using
    hv (e.symm w)

end ContinuousAlternatingMap

end
