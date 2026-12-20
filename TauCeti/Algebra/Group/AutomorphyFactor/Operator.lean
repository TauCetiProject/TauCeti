/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AutomorphyFactor.ZPowers
public import TauCeti.Analysis.Normed.Operator.PiTranspose
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.LinearAlgebra.Determinant

/-!
# Operator-valued automorphy factors

Tensor products, duals, determinants and the generator criterion for an intertwiner.
-/

public section

namespace TauCeti.AutomorphicBundles.AutomorphyFactor

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Intertwining invertible operators also intertwines their inverses. -/
theorem _root_.ContinuousLinearMap.comp_units_inv_eq_of_comp_eq {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace 𝕜 U] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    {u : (U →L[𝕜] U)ˣ} {v : (V →L[𝕜] V)ˣ}
    {H H' : U →L[𝕜] V} (h : H'.comp u.val = v.val.comp H) :
    H.comp u⁻¹.val = v⁻¹.val.comp H' := by
  have hu : u.val.comp u⁻¹.val = ContinuousLinearMap.id 𝕜 _ := Units.mul_inv u
  have hv : v⁻¹.val.comp v.val = ContinuousLinearMap.id 𝕜 _ := Units.inv_mul v
  rw [← ContinuousLinearMap.id_comp (H.comp _), ← hv, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc v.val, ← h, ContinuousLinearMap.comp_assoc, hu,
    ContinuousLinearMap.comp_id]

section ZPowers

variable {E G : Type*} [Group G] [MulAction G E] {q : G}

/-- Equivariance of an operator family for two automorphy factors on `Subgroup.zpowers q` reduces
to checking the equation at the generator `q`. -/
theorem forall_zpowers_comp_eq_iff {r s : ℕ}
    (J : AutomorphyFactor (Subgroup.zpowers q) E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (K : AutomorphyFactor (Subgroup.zpowers q) E ((Fin s → 𝕜) →L[𝕜] Fin s → 𝕜)ˣ)
    (H : E → (Fin r → 𝕜) →L[𝕜] Fin s → 𝕜) :
    (∀ (g : Subgroup.zpowers q) (y : E), (H (g • y)).comp (J g y).val = (K g y).val.comp (H y)) ↔
      ∀ y : E, (H (q • y)).comp (J ⟨q, Subgroup.mem_zpowers q⟩ y).val =
        (K ⟨q, Subgroup.mem_zpowers q⟩ y).val.comp (H y) := by
  refine ⟨fun h y ↦ by simpa [Subgroup.smul_def] using h ⟨q, Subgroup.mem_zpowers q⟩ y,
    fun h g y ↦ ?_⟩
  refine Subgroup.zpowers_induction (q := q)
    (motive := fun g ↦ ∀ y, (H (g • y)).comp (J g y).val = (K g y).val.comp (H y))
    (fun y ↦ by simpa [Subgroup.smul_def] using h y) ?_ ?_ ?_ g y
  · exact fun y ↦ by simp [ContinuousLinearMap.one_def]
  · exact fun {a b} ha hb y ↦ by
      simp only [mul_smul, AutomorphyFactor.map_mul, Units.val_mul, ContinuousLinearMap.mul_def]
      rw [← ContinuousLinearMap.comp_assoc, ha (b • y), ContinuousLinearMap.comp_assoc, hb y,
        ← ContinuousLinearMap.comp_assoc]
  · exact fun {a} ha y ↦ by
      have hstep := ha (a⁻¹ • y)
      simp only [smul_inv_smul] at hstep
      rw [J.map_inv, K.map_inv]
      exact ContinuousLinearMap.comp_units_inv_eq_of_comp_eq hstep

end ZPowers

variable {G E 𝕜 : Type*} [Monoid G] [MulAction G E] [NontriviallyNormedField 𝕜]

/-- Kronecker product of two matrix automorphy factors. -/
noncomputable def tensor {r s : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (K : AutomorphyFactor G E ((Fin s → 𝕜) →L[𝕜] Fin s → 𝕜)ˣ) :
    AutomorphyFactor G E ((Fin (r * s) → 𝕜) →L[𝕜] Fin (r * s) → 𝕜)ˣ where
  toFun g y :=
    { val := (J g y).val.kronecker (K g y).val
      inv := (J g y)⁻¹.val.kronecker (K g y)⁻¹.val
      val_inv := by
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.kronecker_comp_kronecker,
          ← ContinuousLinearMap.mul_def, Units.mul_inv, ContinuousLinearMap.one_def,
          ← ContinuousLinearMap.mul_def, Units.mul_inv, ContinuousLinearMap.one_def,
          ContinuousLinearMap.id_kronecker_id,
          ContinuousLinearMap.one_def]
      inv_val := by
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.kronecker_comp_kronecker,
          ← ContinuousLinearMap.mul_def, Units.inv_mul, ContinuousLinearMap.one_def,
          ← ContinuousLinearMap.mul_def, Units.inv_mul, ContinuousLinearMap.one_def,
          ContinuousLinearMap.id_kronecker_id,
          ContinuousLinearMap.one_def] }
  map_one' y := Units.ext (by
    simp [ContinuousLinearMap.one_def, ContinuousLinearMap.id_kronecker_id])
  map_mul' g h y := Units.ext (by
    simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.kronecker_comp_kronecker])

@[simp] theorem tensor_val {r s : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (K : AutomorphyFactor G E ((Fin s → 𝕜) →L[𝕜] Fin s → 𝕜)ˣ) (g : G) (y : E) :
    (J.tensor K g y).val = (J g y).val.kronecker (K g y).val := (rfl)

/-- Contragredient (inverse-transpose) of a matrix automorphy factor. -/
noncomputable def dual [CompleteSpace 𝕜] {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ) :
    AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ where
  toFun g y :=
    { val := (J g y)⁻¹.val.piTranspose
      inv := (J g y).val.piTranspose
      val_inv := by
        rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.piTranspose_comp,
          ← ContinuousLinearMap.mul_def, Units.mul_inv, ContinuousLinearMap.one_def,
          ContinuousLinearMap.piTranspose_id]
      inv_val := by
        rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.piTranspose_comp,
          ← ContinuousLinearMap.mul_def, Units.inv_mul, ContinuousLinearMap.one_def,
          ContinuousLinearMap.piTranspose_id] }
  map_one' y := Units.ext <| by simp [ContinuousLinearMap.one_def]
  map_mul' g h y := Units.ext <| by
    simp only [AutomorphyFactor.map_mul, mul_inv_rev, Units.val_mul,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.piTranspose_comp]

@[simp] theorem dual_val [CompleteSpace 𝕜] {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ) (g : G) (y : E) :
    (J.dual g y).val = (J g y)⁻¹.val.piTranspose := (rfl)

private noncomputable def detHom {r : ℕ} :
    ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) →* ((Fin 1 → 𝕜) →L[𝕜] Fin 1 → 𝕜) :=
  (algebraMap 𝕜 ((Fin 1 → 𝕜) →L[𝕜] Fin 1 → 𝕜)).toMonoidHom.comp
    (LinearMap.det.comp ContinuousLinearMap.toLinearMapRingHom.toMonoidHom)

/-- Determinant (rank-one) automorphy factor of a matrix automorphy factor. -/
noncomputable def det {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ) :
    AutomorphyFactor G E ((Fin 1 → 𝕜) →L[𝕜] Fin 1 → 𝕜)ˣ :=
  J.map (Units.map detHom)

@[simp] theorem det_val {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ) (g : G) (y : E) :
    (J.det g y).val = LinearMap.det ((J g y).val : (Fin r → 𝕜) →ₗ[𝕜] Fin r → 𝕜) •
      ContinuousLinearMap.id 𝕜 (Fin 1 → 𝕜) := by
  rw [det, map_apply, Units.coe_map]
  rfl

end TauCeti.AutomorphicBundles.AutomorphyFactor
