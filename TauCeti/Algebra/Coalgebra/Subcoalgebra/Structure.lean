/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.Coalgebra.CoassocSimps

/-!
# Coalgebra structures on flat subcoalgebras

A flat subcoalgebra of a flat coalgebra inherits comultiplication and counit from the ambient
coalgebra: flatness makes the inclusions of its tensor square and of its tensor cube injective. The
induced structure is supplied as a definition, with formulas relating its operations to those of the
ambient coalgebra. This construction supplies the coalgebra underlying a flat Hopf subalgebra.

Only the injectivity of the two inclusions is needed. It also holds for a subcoalgebra which is a
retract of the ambient module, flat or not.

For `D : TauCeti.Subcoalgebra R C`, the induced coalgebra has carrier `D.toSubmodule`;
use `D.coalgebra` for the structure and `D.comul_apply` and `D.counit_apply` for its operations.
Without flatness, use `D.coalgebraOfInjective` for the structure and
`D.subtypeCoalgHomOfInjective` for the inclusion.

## References

* M. E. Sweedler, *Hopf Algebras* (1969), Chapter 2.
-/

public section

open scoped TensorProduct

namespace TauCeti.Subcoalgebra

variable {R C : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable (D : Subcoalgebra R C)

local notation "D₀" => D.toSubmodule

section Injective

variable (h₂ : Function.Injective (TensorProduct.map D.toSubmodule.subtype D.toSubmodule.subtype))
  (h₃ : Function.Injective (TensorProduct.map D.toSubmodule.subtype
    (TensorProduct.map D.toSubmodule.subtype D.toSubmodule.subtype)))

/-- The comultiplication of a subcoalgebra, valued in its own tensor square, if the inclusion of the
tensor square is injective. -/
noncomputable def comulLinearMapOfInjective :
    D.toSubmodule →ₗ[R] D.toSubmodule ⊗[R] D.toSubmodule :=
  (LinearEquiv.ofInjective (TensorProduct.map D.toSubmodule.subtype D.toSubmodule.subtype)
    h₂).symm.toLinearMap ∘ₗ
    ((Coalgebra.comul (R := R) (A := C)) ∘ₗ D.toSubmodule.subtype).codRestrict _
      (fun x ↦ D.comul_mem x.property)

/-- Including the comultiplication of a subcoalgebra recovers the ambient comultiplication. -/
@[simp]
theorem map_subtype_comulLinearMapOfInjective (x : D.toSubmodule) :
    TensorProduct.map D.toSubmodule.subtype D.toSubmodule.subtype
        (D.comulLinearMapOfInjective h₂ x) =
      Coalgebra.comul (R := R) (x : C) := by
  simp only [comulLinearMapOfInjective, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.ofInjective_symm_apply]
  rfl

include h₃ in
private theorem coassoc_comulLinearMapOfInjective :
    TensorProduct.assoc R D₀ D₀ D₀ ∘ₗ (D.comulLinearMapOfInjective h₂).rTensor D₀ ∘ₗ
        D.comulLinearMapOfInjective h₂ =
      (D.comulLinearMapOfInjective h₂).lTensor D₀ ∘ₗ D.comulLinearMapOfInjective h₂ := by
  let ι := D.toSubmodule.subtype
  have hcomul : TensorProduct.map ι ι ∘ₗ D.comulLinearMapOfInjective h₂ =
      (Coalgebra.comul (R := R) (A := C)) ∘ₗ ι :=
    LinearMap.ext (D.map_subtype_comulLinearMapOfInjective h₂)
  have hleft (t : D₀ ⊗[R] D₀) :
      TensorProduct.map ι (TensorProduct.map ι ι)
          (TensorProduct.assoc R D₀ D₀ D₀ ((D.comulLinearMapOfInjective h₂).rTensor D₀ t)) =
        TensorProduct.assoc R C C C
          ((Coalgebra.comul (R := R) (A := C)).rTensor C (TensorProduct.map ι ι t)) := by
    rw [TensorProduct.map_map_assoc, LinearMap.map_rTensor, hcomul]
    simp only [LinearMap.rTensor, TensorProduct.map_map, LinearMap.id_comp]
  have hright (t : D₀ ⊗[R] D₀) :
      TensorProduct.map ι (TensorProduct.map ι ι) ((D.comulLinearMapOfInjective h₂).lTensor D₀ t) =
        (Coalgebra.comul (R := R) (A := C)).lTensor C (TensorProduct.map ι ι t) := by
    rw [LinearMap.map_lTensor, hcomul]
    simp only [LinearMap.lTensor, TensorProduct.map_map, LinearMap.id_comp]
  ext x
  apply h₃
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [hleft, hright, map_subtype_comulLinearMapOfInjective, Coalgebra.coassoc_apply]

private theorem rTensor_counit_comulLinearMapOfInjective :
    (Coalgebra.counit (R := R) (A := C) ∘ₗ D.toSubmodule.subtype).rTensor D₀ ∘ₗ
        D.comulLinearMapOfInjective h₂ = TensorProduct.mk R R D₀ 1 := by
  have h (t : D₀ ⊗[R] D₀) :
      (TensorProduct.lid R D₀
          ((Coalgebra.counit (R := R) (A := C) ∘ₗ D.toSubmodule.subtype).rTensor D₀ t) : C) =
        TensorProduct.lid R C ((Coalgebra.counit (R := R) (A := C)).rTensor C
          (TensorProduct.map D.toSubmodule.subtype D.toSubmodule.subtype t)) := by
    let ι := D.toSubmodule.subtype
    let ε := Coalgebra.counit (R := R) (A := C)
    -- `CoassocSimps.lid_comp_map` is stated for linear maps. Expose the subtype
    -- coercion as `ι` and the counit as `ε` to match its two sides.
    change ι (TensorProduct.lid R D₀ (((ε ∘ₗ ι).rTensor D₀) t)) =
      TensorProduct.lid R C (ε.rTensor C (TensorProduct.map ι ι t))
    simpa only [LinearMap.rTensor, TensorProduct.map_map, LinearMap.id_comp,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using
      (LinearMap.congr_fun (CoassocSimps.lid_comp_map (ε ∘ₗ ι) ι) t).symm
  ext x
  apply (TensorProduct.lid R D₀).injective
  apply Subtype.val_injective
  simp [h, map_subtype_comulLinearMapOfInjective]

private theorem lTensor_counit_comulLinearMapOfInjective :
    (Coalgebra.counit (R := R) (A := C) ∘ₗ D.toSubmodule.subtype).lTensor D₀ ∘ₗ
        D.comulLinearMapOfInjective h₂ = (TensorProduct.mk R D₀ R).flip 1 := by
  have h (t : D₀ ⊗[R] D₀) :
      (TensorProduct.rid R D₀
          ((Coalgebra.counit (R := R) (A := C) ∘ₗ D.toSubmodule.subtype).lTensor D₀ t) : C) =
        TensorProduct.rid R C ((Coalgebra.counit (R := R) (A := C)).lTensor C
          (TensorProduct.map D.toSubmodule.subtype D.toSubmodule.subtype t)) := by
    let ι := D.toSubmodule.subtype
    let ε := Coalgebra.counit (R := R) (A := C)
    -- `CoassocSimps.rid_comp_map` likewise uses linear maps; identify the subtype
    -- coercion with `ι` before applying that lemma to the right counit law.
    change ι (TensorProduct.rid R D₀ (((ε ∘ₗ ι).lTensor D₀) t)) =
      TensorProduct.rid R C (ε.lTensor C (TensorProduct.map ι ι t))
    simpa only [LinearMap.lTensor, TensorProduct.map_map, LinearMap.id_comp,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using
      (LinearMap.congr_fun (CoassocSimps.rid_comp_map ι (ε ∘ₗ ι)) t).symm
  ext x
  apply (TensorProduct.rid R D₀).injective
  apply Subtype.val_injective
  simp [h, map_subtype_comulLinearMapOfInjective]

/-- A subcoalgebra inherits a coalgebra structure if the inclusions of its tensor square and of its
tensor cube are injective. This is a definition rather than an instance, so the carrier remains a
submodule. -/
@[instance_reducible]
noncomputable def coalgebraOfInjective : Coalgebra R D.toSubmodule where
  comul := D.comulLinearMapOfInjective h₂
  counit := Coalgebra.counit (R := R) (A := C) ∘ₗ D.toSubmodule.subtype
  coassoc := D.coassoc_comulLinearMapOfInjective h₂ h₃
  rTensor_counit_comp_comul := D.rTensor_counit_comulLinearMapOfInjective h₂
  lTensor_counit_comp_comul := D.lTensor_counit_comulLinearMapOfInjective h₂

/-- The comultiplication of the induced coalgebra is the restricted linear map. -/
@[simp]
theorem coalgebraOfInjective_comul_apply (x : D.toSubmodule) :
    letI : Coalgebra R D.toSubmodule := D.coalgebraOfInjective h₂ h₃
    Coalgebra.comul (R := R) x = D.comulLinearMapOfInjective h₂ x :=
  (rfl)

/-- The counit of the induced coalgebra is the ambient counit. -/
@[simp]
theorem coalgebraOfInjective_counit_apply (x : D.toSubmodule) :
    letI : Coalgebra R D.toSubmodule := D.coalgebraOfInjective h₂ h₃
    Coalgebra.counit (R := R) x = Coalgebra.counit (R := R) (x : C) :=
  (rfl)

/-- The inclusion of a subcoalgebra with the structure `coalgebraOfInjective`, as a coalgebra
homomorphism. -/
noncomputable def subtypeCoalgHomOfInjective :
    letI := D.coalgebraOfInjective h₂ h₃
    D.toSubmodule →ₗc[R] C :=
  letI := D.coalgebraOfInjective h₂ h₃
  { D.toSubmodule.subtype with
    counit_comp := rfl
    map_comp_comul := LinearMap.ext (D.map_subtype_comulLinearMapOfInjective h₂) }

/-- The coalgebra homomorphism `subtypeCoalgHomOfInjective` is the underlying subtype inclusion. -/
@[simp]
theorem subtypeCoalgHomOfInjective_apply (x : D.toSubmodule) :
    D.subtypeCoalgHomOfInjective h₂ h₃ x = (x : C) :=
  (rfl)

/-- The linear map underlying `subtypeCoalgHomOfInjective` is the inclusion of the submodule. -/
-- Not `simp`, since `simp` rewrites `CoalgHom.toLinearMap` to the coercion.
theorem subtypeCoalgHomOfInjective_toLinearMap :
    letI := D.coalgebraOfInjective h₂ h₃
    (D.subtypeCoalgHomOfInjective h₂ h₃).toLinearMap = D.toSubmodule.subtype :=
  (rfl)

/-- The coalgebra homomorphism `subtypeCoalgHomOfInjective` is injective. -/
theorem subtypeCoalgHomOfInjective_injective :
    Function.Injective (D.subtypeCoalgHomOfInjective h₂ h₃) :=
  fun _ _ h ↦ Subtype.ext (by simpa only [subtypeCoalgHomOfInjective_apply] using h)

end Injective

variable [Module.Flat R C] [Module.Flat R D.toSubmodule]

private theorem map_subtype_injective :
    Function.Injective (TensorProduct.map D.toSubmodule.subtype D.toSubmodule.subtype) :=
  TensorProduct.map_injective_of_flat_flat _ _ Subtype.val_injective Subtype.val_injective

private theorem map_subtype_map_subtype_injective :
    Function.Injective (TensorProduct.map D.toSubmodule.subtype
      (TensorProduct.map D.toSubmodule.subtype D.toSubmodule.subtype)) :=
  TensorProduct.map_injective_of_flat_flat _ _ Subtype.val_injective D.map_subtype_injective

/-- The comultiplication of a flat subcoalgebra, valued in its own tensor square. -/
noncomputable def comulLinearMap : D.toSubmodule →ₗ[R] D.toSubmodule ⊗[R] D.toSubmodule :=
  D.comulLinearMapOfInjective D.map_subtype_injective

/-- Including the comultiplication of a subcoalgebra recovers the ambient comultiplication. -/
@[simp]
theorem map_subtype_comulLinearMap (x : D.toSubmodule) :
    TensorProduct.map D.toSubmodule.subtype D.toSubmodule.subtype (D.comulLinearMap x) =
      Coalgebra.comul (R := R) (x : C) :=
  D.map_subtype_comulLinearMapOfInjective _ x

/-- A flat subcoalgebra of a flat coalgebra inherits a coalgebra structure.
This is a definition rather than a global instance, so its carrier remains a submodule. -/
@[instance_reducible]
noncomputable def coalgebra : Coalgebra R D.toSubmodule where
  -- This is `coalgebraOfInjective`, with the comultiplication in the form `comulLinearMap`.
  __ := D.coalgebraOfInjective D.map_subtype_injective D.map_subtype_map_subtype_injective
  comul := D.comulLinearMap

/-- The comultiplication of the induced coalgebra is the restricted linear map. -/
@[simp]
theorem comul_apply (x : D.toSubmodule) :
    letI : Coalgebra R D.toSubmodule := D.coalgebra
    Coalgebra.comul (R := R) x = D.comulLinearMap x :=
  (rfl)

/-- The counit of the induced coalgebra is the ambient counit. -/
@[simp]
theorem counit_apply (x : D.toSubmodule) :
    letI : Coalgebra R D.toSubmodule := D.coalgebra
    Coalgebra.counit (R := R) x = Coalgebra.counit (R := R) (x : C) :=
  (rfl)

/-- The inclusion of a flat subcoalgebra, as a coalgebra homomorphism. -/
noncomputable def subtypeCoalgHom :
    letI := D.coalgebra
    D.toSubmodule →ₗc[R] C :=
  D.subtypeCoalgHomOfInjective D.map_subtype_injective D.map_subtype_map_subtype_injective

/-- The subcoalgebra inclusion is the underlying subtype inclusion. -/
@[simp]
theorem subtypeCoalgHom_apply (x : D.toSubmodule) :
    D.subtypeCoalgHom x = (x : C) := (rfl)

/-- The coalgebra map from a subcoalgebra to its ambient coalgebra is injective. -/
theorem subtypeCoalgHom_injective : Function.Injective D.subtypeCoalgHom :=
  D.subtypeCoalgHomOfInjective_injective D.map_subtype_injective D.map_subtype_map_subtype_injective

end TauCeti.Subcoalgebra
