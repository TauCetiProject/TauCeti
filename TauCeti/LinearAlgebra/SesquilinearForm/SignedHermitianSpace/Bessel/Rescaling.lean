/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Bessel.Transport
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.RelevantPair.Rescaling

/-!
# Simultaneous rescaling of the forms in a Bessel datum

Multiplying both forms by a unit leaves the action of the Bessel subgroup on the two
spaces unchanged. The dual vectors of the rescaled frame absorb the scalar in the
pairing, so even the additive coordinate stays fixed. Thus one may normalize the
line norm without changing the additive character.

We use the frame rescaling of `RelevantFrame.rescale` and the semidirect product
description of `RelevantFrame.besselEmbedding`. The construction follows the Bessel
data of Gan, Gross and Prasad, *Symplectic local root numbers, central critical
L-values, and restriction problems in the representation theory of classical groups*,
§§12 and 18 (arXiv:0909.2999v1).

`besselUnipotent_rescale` and `range_besselEmbedding_rescale` identify the unipotent group
and the embedded subgroup under the identity on linear maps.
The equivalence `RelevantFrame.besselSubgroupRescale` specializes
`RelevantFrame.besselSubgroupCongr` to the identity maps. Its embedding and character
equations identify the embedded data, and `besselSubgroupRescale_one` and
`besselSubgroupRescale_trans` compare transports by identity maps on both spaces.
-/

public section

namespace TauCeti.SignedHermitianSpace

variable {K W V : Type*} [CommRing K] {σ : K →+* K}
  [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
  {HW HW' HW'' : SignedHermitianSpace K W σ 1} {HV HV' HV'' : SignedHermitianSpace K V σ 1}
  {i : W →ₗ[K] V} {r : ℕ}

namespace RelevantFrame

variable (f : RelevantFrame HW HV i r) (c : Kˣ)
  (hW : ∀ w w', HW'.form w w' = c * HW.form w w')
  (hV : ∀ v v', HV'.form v v' = c * HV.form v v')

/-- Rescaling preserves the flag parabolic under the identity on linear maps. -/
theorem flagStabilizer_rescale :
    (f.rescale c hW hV).flagStabilizer =
      f.flagStabilizer.map (MulEquiv.subgroupCongr
        (HV.isometryGroup_eq_of_form_eq_mul c hV)).toMonoidHom := by
  rw [f.flagStabilizer_eq_map (f.rescale c hW hV) (LinearEquiv.refl K V) c
    (fun x y ↦ by simp [hV]) (by simp)]
  rw [LinearEquiv.isometryGroupCongrOfSMul_refl_eq_subgroupCongr]

/-- Rescaling preserves the Bessel unipotent group under the identity on linear maps. -/
theorem besselUnipotent_rescale :
    (f.rescale c hW hV).besselUnipotent =
      f.besselUnipotent.map (MulEquiv.subgroupCongr
        (HV.isometryGroup_eq_of_form_eq_mul c hV)).toMonoidHom := by
  rw [f.besselUnipotent_eq_map (f.rescale c hW hV) (LinearEquiv.refl K V) c
    (fun x y ↦ by simp [hV]) (by simp)]
  rw [LinearEquiv.isometryGroupCongrOfSMul_refl_eq_subgroupCongr]

variable [RingHomInvPair σ σ]

/-- Simultaneous rescaling identifies the Bessel subgroups by the identity on the
underlying linear maps in both factors. -/
noncomputable def besselSubgroupRescale :
    f.besselUnipotent ⋊[f.besselAction] HW.form.isometryGroup ≃*
      (f.rescale c hW hV).besselUnipotent ⋊[(f.rescale c hW hV).besselAction]
        HW'.form.isometryGroup :=
  f.besselSubgroupCongr (f.rescale c hW hV) (LinearEquiv.refl K W) (LinearEquiv.refl K V)
    c (fun x y ↦ by simp [hW]) (fun x y ↦ by simp [hV]) (by simp) (by simp)

/-- Simultaneous rescaling is transport by the two identity equivalences. -/
theorem besselSubgroupRescale_def :
    f.besselSubgroupRescale c hW hV =
      f.besselSubgroupCongr (f.rescale c hW hV) (LinearEquiv.refl K W) (LinearEquiv.refl K V)
        c (fun x y ↦ by simp [hW]) (fun x y ↦ by simp [hV]) (by simp) (by simp) :=
  (rfl)

variable (p : f.besselUnipotent ⋊[f.besselAction] HW.form.isometryGroup)

/-- Rescaling preserves the linear map of the left factor. -/
@[simp]
theorem coe_besselSubgroupRescale_left :
    ((f.besselSubgroupRescale c hW hV p).left : V ≃ₗ[K] V) = (p.left : V ≃ₗ[K] V) := by
  ext
  simp [besselSubgroupRescale_def]

/-- Rescaling preserves the linear map of the right factor. -/
@[simp]
theorem coe_besselSubgroupRescale_right :
    ((f.besselSubgroupRescale c hW hV p).right : W ≃ₗ[K] W) = (p.right : W ≃ₗ[K] W) := by
  ext
  simp [besselSubgroupRescale_def]

variable (p' : (f.rescale c hW hV).besselUnipotent ⋊[(f.rescale c hW hV).besselAction]
  HW'.form.isometryGroup)

/-- Inverse rescaling preserves the linear map of the left factor. -/
@[simp]
theorem coe_besselSubgroupRescale_symm_left :
    (((f.besselSubgroupRescale c hW hV).symm p').left : V ≃ₗ[K] V) = (p'.left : V ≃ₗ[K] V) := by
  ext
  simp [besselSubgroupRescale_def]

/-- Inverse rescaling preserves the linear map of the right factor. -/
@[simp]
theorem coe_besselSubgroupRescale_symm_right :
    (((f.besselSubgroupRescale c hW hV).symm p').right : W ≃ₗ[K] W) = (p'.right : W ≃ₗ[K] W) := by
  ext
  simp [besselSubgroupRescale_def]

/-- The embedding into the product of unitary groups commutes with rescaling. -/
theorem besselEmbedding_besselSubgroupRescale :
    (f.rescale c hW hV).besselEmbedding (f.besselSubgroupRescale c hW hV p) =
      Prod.map (MulEquiv.subgroupCongr (HV.isometryGroup_eq_of_form_eq_mul c hV))
        (MulEquiv.subgroupCongr (HW.isometryGroup_eq_of_form_eq_mul c hW))
        (f.besselEmbedding p) := by
  rw [besselSubgroupRescale_def, besselEmbedding_besselSubgroupCongr,
    LinearEquiv.isometryGroupCongrOfSMul_refl_eq_subgroupCongr,
    LinearEquiv.isometryGroupCongrOfSMul_refl_eq_subgroupCongr]

/-- Rescaling identifies the embedded Bessel subgroups by reindexing both factors. -/
theorem range_besselEmbedding_rescale :
    (f.rescale c hW hV).besselEmbedding.range = f.besselEmbedding.range.map
      ((MulEquiv.subgroupCongr (HV.isometryGroup_eq_of_form_eq_mul c hV)).toMonoidHom.prodMap
        (MulEquiv.subgroupCongr (HW.isometryGroup_eq_of_form_eq_mul c hW)).toMonoidHom) := by
  rw [f.range_besselEmbedding_eq_map (f.rescale c hW hV) (LinearEquiv.refl K W)
    (LinearEquiv.refl K V) c (fun x y ↦ by simp [hW]) (fun x y ↦ by simp [hV])
    (by simp) (by simp), LinearEquiv.isometryGroupCongrOfSMul_refl_eq_subgroupCongr,
    LinearEquiv.isometryGroupCongrOfSMul_refl_eq_subgroupCongr]

/-- The rescaled character pulls back to the original character for the same `ψ`. -/
@[simp]
theorem besselCharacter_besselSubgroupRescale {A : Type*} [Monoid A] (ψ : AddChar K A) :
    (f.rescale c hW hV).besselCharacter ψ (f.besselSubgroupRescale c hW hV p) =
      f.besselCharacter ψ p := by
  rw [besselSubgroupRescale_def, besselCharacter_besselSubgroupCongr]
  simp

/-- Rescaling by one followed by identity transport back to the original frame is trivial. -/
@[simp]
theorem besselSubgroupRescale_one :
    (f.besselSubgroupRescale (HW' := HW) (HV' := HV) 1 (by simp) (by simp)).trans
      ((f.rescale (HW' := HW) (HV' := HV) 1 (by simp) (by simp)).besselSubgroupCongr f
        (LinearEquiv.refl K W) (LinearEquiv.refl K V) 1
        (by simp) (by simp) (by simp) (by simp)) = MulEquiv.refl _ :=
  MulEquiv.ext fun p ↦ SemidirectProduct.ext
    (Subtype.ext (Subtype.ext (LinearEquiv.ext fun _ ↦ by simp)))
    (Subtype.ext (LinearEquiv.ext fun _ ↦ by simp))

/-- Two rescalings followed by identity transport to the product frame act by the product. -/
theorem besselSubgroupRescale_trans (d : Kˣ)
    (hW' : ∀ w w', HW''.form w w' = d * HW'.form w w')
    (hV' : ∀ v v', HV''.form v v' = d * HV'.form v v') :
    let hWdc : ∀ w w', HW''.form w w' = ↑(d * c) * HW.form w w' :=
      fun w w' ↦ by rw [hW', hW, Units.val_mul, mul_assoc]
    let hVdc : ∀ v v', HV''.form v v' = ↑(d * c) * HV.form v v' :=
      fun v v' ↦ by rw [hV', hV, Units.val_mul, mul_assoc]
    ((f.besselSubgroupRescale c hW hV).trans
      ((f.rescale c hW hV).besselSubgroupRescale d hW' hV')).trans
        (((f.rescale c hW hV).rescale d hW' hV').besselSubgroupCongr (f.rescale (d * c) hWdc hVdc)
          (LinearEquiv.refl K W) (LinearEquiv.refl K V) 1
          (by simp) (by simp) (by simp) (by simp)) =
      f.besselSubgroupRescale (d * c) hWdc hVdc :=
  MulEquiv.ext fun p ↦ SemidirectProduct.ext
    (Subtype.ext (Subtype.ext (LinearEquiv.ext fun _ ↦ by simp)))
    (Subtype.ext (LinearEquiv.ext fun _ ↦ by simp))

end RelevantFrame

end TauCeti.SignedHermitianSpace
