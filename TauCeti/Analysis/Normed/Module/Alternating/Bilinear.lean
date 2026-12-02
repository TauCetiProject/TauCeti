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
* `ContinuousAlternatingMap.compContinuousLinearMap_apply_vecCons_two`: the pullback of a
  two-form along a continuous linear map, evaluated on `(u, w)`, is the form evaluated on
  `(L u, L w)`.
* `ContinuousAlternatingMap.nondegenerate_compContinuousLinearEquiv`: a two-form with trivial left
  kernel keeps a trivial left kernel when pulled back along a continuous linear equivalence.
* `ContinuousAlternatingMap.norm_compContinuousLinearMap_sub_compContinuousLinearMap_le`: the
  pullbacks of a continuous alternating map along two continuous linear maps `L`, `L'` differ by
  at most a multiple of `‖L - L'‖`.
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

/-- Alternating the one-form induced by a bilinear map is its bilinear alternatization. -/
lemma alternatizeUncurryFin_ofSubsingletonLIE_comp (B : E →L[𝕜] E →L[𝕜] F) :
    ContinuousAlternatingMap.alternatizeUncurryFin
        ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := 𝕜) (E := E) (F := F)
          (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp B) =
      alternatizeBilinCLM 𝕜 E F B := by
  rfl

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

/-- The pullbacks of a continuous alternating map in `n` arguments along two continuous linear maps
`L` and `L'` differ in norm by at most `‖a‖ n max (‖L‖, ‖L'‖)^(n - 1) ‖L - L'‖`. -/
theorem norm_compContinuousLinearMap_sub_compContinuousLinearMap_le {ι : Type*} [Fintype ι]
    (a : V [⋀^ι]→L[𝕜] W) (L L' : F →L[𝕜] V) :
    ‖a.compContinuousLinearMap L - a.compContinuousLinearMap L'‖ ≤
      ‖a‖ * Fintype.card ι * max ‖L‖ ‖L'‖ ^ (Fintype.card ι - 1) * ‖L - L'‖ := by
  classical
  refine opNorm_le_bound _ (by positivity) fun m ↦ ?_
  rw [sub_apply, compContinuousLinearMap_apply, compContinuousLinearMap_apply]
  refine (a.norm_image_sub_le' _ _).trans ?_
  -- Each term of the sum is at most `max (‖L‖, ‖L'‖)^(n - 1) ‖L - L'‖ ∏ⱼ ‖m j‖`.
  have hterm (i : ι) :
      ∏ j, (if j = i then ‖(L ∘ m) i - (L' ∘ m) i‖ else max ‖(L ∘ m) j‖ ‖(L' ∘ m) j‖) ≤
        max ‖L‖ ‖L'‖ ^ (Fintype.card ι - 1) * ‖L - L'‖ * ∏ j, ‖m j‖ := by
    calc ∏ j, (if j = i then ‖(L ∘ m) i - (L' ∘ m) i‖ else max ‖(L ∘ m) j‖ ‖(L' ∘ m) j‖)
        ≤ ∏ j, ((if j = i then ‖L - L'‖ else max ‖L‖ ‖L'‖) * ‖m j‖) := by
          refine Finset.prod_le_prod₀ (fun j _ ↦ by split_ifs <;> positivity) fun j _ ↦ ?_
          split_ifs with h
          · subst h
            simpa using (L - L').le_opNorm (m j)
          · exact (max_le_max (L.le_opNorm _) (L'.le_opNorm _)).trans
              (max_mul_of_nonneg _ _ (norm_nonneg _)).ge
      _ = max ‖L‖ ‖L'‖ ^ (Fintype.card ι - 1) * ‖L - L'‖ * ∏ j, ‖m j‖ := by
          have hc : ∏ j ∈ Finset.univ \ {i}, (if j = i then ‖L - L'‖ else max ‖L‖ ‖L'‖) =
              ∏ _j ∈ Finset.univ \ {i}, max ‖L‖ ‖L'‖ :=
            Finset.prod_congr rfl fun j hj ↦
              ite_eq_right fun h ↦ (Finset.mem_sdiff.1 hj).2 (Finset.mem_singleton.2 h)
          rw [Finset.prod_mul_distrib,
            Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i), hc,
            Finset.prod_const, Finset.card_sdiff_of_subset (by simp), Finset.card_singleton,
            Finset.card_univ]
          simp only [ite_true]
          ring
  calc ‖a‖ * ∑ i, ∏ j,
        (if j = i then ‖(L ∘ m) i - (L' ∘ m) i‖ else max ‖(L ∘ m) j‖ ‖(L' ∘ m) j‖)
      ≤ ‖a‖ * ∑ _i : ι, max ‖L‖ ‖L'‖ ^ (Fintype.card ι - 1) * ‖L - L'‖ * ∏ j, ‖m j‖ := by
        gcongr with i
        exact hterm i
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end ContinuousAlternatingMap

end
