/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.BaseChange
public import TauCeti.NumberTheory.NumberField.HermitianBundle.ExteriorPower

import TauCeti.LinearAlgebra.ExteriorPower.BaseChange

/-!
# Base change of hermitian exterior powers and determinants

`TauCeti.HermitianMetric.isometryEquivBaseChangeExteriorPower` lifts the algebraic
exterior-power comparison `TauCeti.exteriorPower.equivBaseChange` to an isometry, using
the Gram-determinant formula on decomposable vectors. It is natural in isometries.
`TauCeti.HermitianBundle.isometryEquivBaseChangeDet` specializes the comparison to
determinants, using preservation of rank by base change.

## References

* J.-B. Bost, *Périodes et isogénies des variétés abéliennes sur les corps de nombres*,
  Séminaire Bourbaki 795, Appendice A.2.
-/

public noncomputable section

open scoped TensorProduct

namespace TauCeti

open NumberField

namespace HermitianMetric

open TauCeti.exteriorPower (equivBaseChange_symm_tmul_ιMulti)

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {E F : Type*} [AddCommGroup E] [Module (𝓞 K) E] [AddCommGroup F] [Module (𝓞 K) F]
variable (h : HermitianMetric K E)

/-- The canonical scalar-extension map preserves the forms on integral exterior vectors. -/
private theorem baseChange_exteriorPower_form_tmul (n : ℕ) (τ : L →+* ℂ)
    (x y : 𝓞 L ⊗[𝓞 K] (⋀[𝓞 K]^n E)) :
    (h.baseChange.exteriorPower n).form τ
        (1 ⊗ₜ (TauCeti.exteriorPower.equivBaseChange (𝓞 L) n).symm x)
        (1 ⊗ₜ (TauCeti.exteriorPower.equivBaseChange (𝓞 L) n).symm y) =
      ((h.exteriorPower n).baseChange (L := L)).form τ (1 ⊗ₜ x) (1 ⊗ₜ y) := by
  let f : 𝓞 L ⊗[𝓞 K] (⋀[𝓞 K]^n E) →ₗ[𝓞 L] ⋀[𝓞 L]^n (𝓞 L ⊗[𝓞 K] E) :=
    (TauCeti.exteriorPower.equivBaseChange (𝓞 L) n).symm.toLinearMap
  refine (form_tmul_map_tmul_map_eq_mul_of_span_eq_top
    (g := (h.exteriorPower n).baseChange) (g' := h.baseChange.exteriorPower n) f f τ 1
    (span_one_tmul_eq_top (A := 𝓞 L) (exteriorPower.ιMulti_span (𝓞 K) n E)) ?_ x y).trans
      (one_mul _)
  intro a b
  simp only [f, LinearEquiv.coe_toLinearMap, equivBaseChange_symm_tmul_ιMulti, one_smul,
    exteriorPower_form_tmul_ιMulti, baseChange_form_tmul_tmul, map_one, one_mul]

/-- The canonical scalar-extension comparison is an isometry from the base change of the
`n`-th exterior power metric to the exterior power of the base-changed metric
(Bost, Appendice A.2). -/
def isometryEquivBaseChangeExteriorPower (n : ℕ) :
    IsometryEquiv ((h.exteriorPower n).baseChange (L := L)) (h.baseChange.exteriorPower n) where
  toLinearEquiv := (TauCeti.exteriorPower.equivBaseChange (𝓞 L) n).symm
  form_tmul := h.baseChange_exteriorPower_form_tmul n

/-- The underlying map is `(TauCeti.exteriorPower.equivBaseChange …).symm`, from the
base change of the exterior power to the exterior power of the base change. -/
@[simp]
theorem toLinearEquiv_isometryEquivBaseChangeExteriorPower (n : ℕ) :
    (h.isometryEquivBaseChangeExteriorPower (L := L) n).toLinearEquiv =
      (TauCeti.exteriorPower.equivBaseChange (𝓞 L) n).symm :=
  (rfl)

/-- On a scalar tensored with a decomposable vector, the isometry applies base change to each
wedge factor and multiplies by the scalar. -/
@[simp]
theorem isometryEquivBaseChangeExteriorPower_tmul_ιMulti {n : ℕ} (a : 𝓞 L) (x : Fin n → E) :
    h.isometryEquivBaseChangeExteriorPower n (a ⊗ₜ exteriorPower.ιMulti (𝓞 K) n x) =
      a • exteriorPower.ιMulti (𝓞 L) n (fun i ↦ (1 : 𝓞 L) ⊗ₜ x i) := by
  rw [← IsometryEquiv.coe_toLinearEquiv, toLinearEquiv_isometryEquivBaseChangeExteriorPower,
    equivBaseChange_symm_tmul_ιMulti]

/-- The inverse comparison sends a wedge of pure tensors to the product of their scalars
tensored with the original wedge. -/
@[simp]
theorem isometryEquivBaseChangeExteriorPower_symm_ιMulti_tmul {n : ℕ}
    (a : Fin n → 𝓞 L) (x : Fin n → E) :
    (h.isometryEquivBaseChangeExteriorPower n).symm
        (exteriorPower.ιMulti (𝓞 L) n (fun i ↦ a i ⊗ₜ x i)) =
      (∏ i, a i) ⊗ₜ exteriorPower.ιMulti (𝓞 K) n x := by
  rw [← IsometryEquiv.coe_toLinearEquiv, IsometryEquiv.toLinearEquiv_symm,
    toLinearEquiv_isometryEquivBaseChangeExteriorPower, LinearEquiv.symm_symm,
    TauCeti.exteriorPower.equivBaseChange_ιMulti_tmul]

namespace IsometryEquiv

variable {h} {h' : HermitianMetric K F}

/-- The exterior-power base-change comparison commutes with the maps induced by an isometry
`e`, for any fixed exterior degree `n`. -/
theorem baseChange_exteriorPower_trans_isometryEquivBaseChangeExteriorPower
    (e : IsometryEquiv h h') (n : ℕ) :
    ((e.exteriorPower n).baseChange (L := L)).trans (h'.isometryEquivBaseChangeExteriorPower n) =
      (h.isometryEquivBaseChangeExteriorPower n).trans
        ((e.baseChange (L := L)).exteriorPower n) := by
  -- Project both compositions to apply the algebraic base-change naturality lemma.
  apply toLinearEquiv_injective
  simp only [toLinearEquiv_trans, toLinearEquiv_baseChange, toLinearEquiv_exteriorPower,
    toLinearEquiv_isometryEquivBaseChangeExteriorPower]
  apply LinearEquiv.ext
  intro x
  apply (TauCeti.exteriorPower.equivBaseChange (𝓞 L) n).injective
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  -- The algebraic naturality lemma uses linear maps rather than equivalences.
  rw [← LinearEquiv.coe_toLinearMap ((e.toLinearEquiv.exteriorPower n).baseChange _ _ _ _),
    ← LinearEquiv.coe_toLinearMap ((e.toLinearEquiv.baseChange (𝓞 K) (𝓞 L) E F).exteriorPower n)]
  simp only [LinearEquiv.coe_baseChange, LinearEquiv.exteriorPower_toLinearMap,
    TauCeti.exteriorPower.equivBaseChange_map, LinearEquiv.apply_symm_apply]

end IsometryEquiv

end HermitianMetric

namespace HermitianBundle

universe u v

variable {K : Type u} [Field K]

/-- Formation of the determinant of a hermitian bundle commutes isometrically with base
change (Bost, Appendice A.2). -/
def isometryEquivBaseChangeDet {L : Type*} [Field L] [Algebra K L] (Ē : HermitianBundle.{u, v} K) :
    HermitianMetric.IsometryEquiv (Ē.det.baseChange (L := L)).metric
      (Ē.baseChange (L := L)).det.metric :=
  (Ē.metric.isometryEquivBaseChangeExteriorPower (L := L) Ē.rank).trans
    ((Ē.metric.baseChange (L := L)).isometryEquivExteriorPowerOfEq
      (rank_baseChange (L := L) Ē).symm)

/-- The determinant comparison is the inverse exterior-power base-change equivalence followed
by the linear cast from `Ē.rank` to the rank of the base-changed bundle. -/
@[simp]
theorem toLinearEquiv_isometryEquivBaseChangeDet {L : Type*} [Field L] [Algebra K L]
    (Ē : HermitianBundle.{u, v} K) :
    (Ē.isometryEquivBaseChangeDet (L := L)).toLinearEquiv =
      (TauCeti.exteriorPower.equivBaseChange (𝓞 L) Ē.rank).symm.trans
        (LinearEquiv.ofEq _ _ (congrArg (⋀[𝓞 L]^· (𝓞 L ⊗[𝓞 K] Ē))
          (rank_baseChange (L := L) Ē).symm)) := by
  -- Read the determinant metrics as exterior powers before projecting the composition.
  change ((Ē.metric.isometryEquivBaseChangeExteriorPower (L := L) Ē.rank).trans
    ((Ē.metric.baseChange (L := L)).isometryEquivExteriorPowerOfEq
      (rank_baseChange (L := L) Ē).symm)).toLinearEquiv = _
  simp only [HermitianMetric.IsometryEquiv.toLinearEquiv_trans,
    HermitianMetric.toLinearEquiv_isometryEquivBaseChangeExteriorPower,
    HermitianMetric.toLinearEquiv_isometryEquivExteriorPowerOfEq]

/-- The determinant comparison sends a scalar tensored with a decomposable vector to that scalar
times the wedge of the base-changed factors. The factors are reindexed by `Fin.cast` along
`rank_baseChange` to the rank of the base-changed bundle. -/
@[simp]
theorem isometryEquivBaseChangeDet_tmul_ιMulti {L : Type*} [Field L] [Algebra K L]
    (Ē : HermitianBundle.{u, v} K) (a : 𝓞 L) (x : Fin Ē.rank → Ē) :
    Ē.isometryEquivBaseChangeDet (L := L) (a ⊗ₜ exteriorPower.ιMulti (𝓞 K) Ē.rank x) =
      a • exteriorPower.ιMulti (𝓞 L) (Ē.baseChange (L := L)).rank
        (fun i ↦ (1 : 𝓞 L) ⊗ₜ x (Fin.cast (rank_baseChange Ē) i)) := by
  refine (congrArg (fun e : (𝓞 L ⊗[𝓞 K] (⋀[𝓞 K]^Ē.rank Ē)) ≃ₗ[𝓞 L]
    ⋀[𝓞 L]^(Ē.baseChange (L := L)).rank (𝓞 L ⊗[𝓞 K] Ē) ↦
      e (a ⊗ₜ exteriorPower.ιMulti (𝓞 K) Ē.rank x))
    (toLinearEquiv_isometryEquivBaseChangeDet (L := L) Ē)).trans ?_
  simp only [LinearEquiv.trans_apply, TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti,
    map_smul]
  exact congrArg (a • ·) (exteriorPower.ofEq_ιMulti (rank_baseChange (L := L) Ē).symm
    (fun i ↦ (1 : 𝓞 L) ⊗ₜ x i))

/-- The inverse determinant comparison collects the scalars of a wedge of pure tensors
and transports its factors along `rank_baseChange`. -/
@[simp]
theorem isometryEquivBaseChangeDet_symm_ιMulti_tmul {L : Type*} [Field L] [Algebra K L]
    (Ē : HermitianBundle.{u, v} K)
    (a : Fin (Ē.baseChange (L := L)).rank → 𝓞 L)
    (x : Fin (Ē.baseChange (L := L)).rank → Ē) :
    (Ē.isometryEquivBaseChangeDet (L := L)).symm
        (exteriorPower.ιMulti (𝓞 L) (Ē.baseChange (L := L)).rank (fun i ↦ a i ⊗ₜ x i)) =
      ((∏ i, a i) ⊗ₜ exteriorPower.ιMulti (𝓞 K) Ē.rank
        (x ∘ Fin.cast (rank_baseChange (L := L) Ē).symm) :
          𝓞 L ⊗[𝓞 K] (⋀[𝓞 K]^Ē.rank Ē)) := by
  rw [← HermitianMetric.IsometryEquiv.coe_toLinearEquiv,
    HermitianMetric.IsometryEquiv.toLinearEquiv_symm]
  refine (congrArg (fun e : (𝓞 L ⊗[𝓞 K] (⋀[𝓞 K]^Ē.rank Ē)) ≃ₗ[𝓞 L]
    ⋀[𝓞 L]^(Ē.baseChange (L := L)).rank (𝓞 L ⊗[𝓞 K] Ē) ↦
      e.symm (exteriorPower.ιMulti (𝓞 L) (Ē.baseChange (L := L)).rank (fun i ↦ a i ⊗ₜ x i)))
    (toLinearEquiv_isometryEquivBaseChangeDet (L := L) Ē)).trans ?_
  rw [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_symm]
  rw [LinearEquiv.ofEq_symm, exteriorPower.ofEq_ιMulti (rank_baseChange (L := L) Ē)]
  simp only [Function.comp_def]
  rw [TauCeti.exteriorPower.equivBaseChange_ιMulti_tmul]
  have hprod : (∏ i, a (Fin.cast (rank_baseChange (L := L) Ē).symm i)) = ∏ i, a i :=
    (finCongr (rank_baseChange (L := L) Ē).symm).prod_comp a
  rw [hprod]

end HermitianBundle

end TauCeti
