/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Pullback.OpenImmersion
import Mathlib.RingTheory.Flat.Localization
import TauCeti.Algebra.Category.Ring.Pushout

/-!
# Flat base change of sections along a localization

Let `f : X ⟶ S` be quasi-compact and quasi-separated and `g : Y ⟶ S` any morphism. Let `U ⊆ S`
and `V ⊆ g⁻¹ U` be affine opens such that `Γ(Y, V)` is the localization of `Γ(S, U)` at a submonoid
`M`. Then `Γ(S, U) ⟶ Γ(Y, V)` is flat, which is all that flat base change of sections needs: the
argument of Mathlib's `AlgebraicGeometry.isIso_pushoutSection_of_isQuasiSeparated_of_flat_right`,
run with this ring-level flatness in place of flatness of `g`, identifies the sections of `X ×_S Y`
over the preimage of `V` with `Γ(X, f⁻¹ U) ⊗_{Γ(S, U)} Γ(Y, V)`. This tensor product is the
localization of `Γ(X, f⁻¹ U)` at the image of `M` (`CommRingCat.isLocalization_of_isPushout`).

## Main results

* `AlgebraicGeometry.Scheme.Hom.isLocalization_appLE_pullbackFst`: the sections of `X ×_S Y` over
  the preimage of `V` are the localization of `Γ(X, f⁻¹ U)` at the image of `M`.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S Y : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] (g : Y ⟶ S)

/-- Over affine opens `V ⊆ g⁻¹ U` with `Γ(Y, V)` a localization of `Γ(S, U)` at `M`, the sections of
`X ×_S Y` over the preimage of `V` are the localization of `Γ(X, f⁻¹ U)` at the image of `M`. -/
theorem isLocalization_appLE_pullbackFst {U : S.Opens} (hU : IsAffineOpen U)
    {V : Y.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U) (M : Submonoid Γ(S, U))
    (hM : letI := (g.appLE U V hVU).hom.toAlgebra; IsLocalization M Γ(Y, V)) :
    letI := (f.app U).hom.toAlgebra
    letI := ((pullback.fst f g).appLE _ _
      (Scheme.Pullback.snd_preimage_le_fst_preimage f g hVU)).hom.toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid Γ(X, f ⁻¹ᵁ U) M)
      Γ(pullback f g, pullback.snd f g ⁻¹ᵁ V) := by
  have h := Scheme.Pullback.snd_preimage_le_fst_preimage f g hVU
  have H := IsPullback.of_hasPullback f g
  -- Flat base change of sections only needs `Γ(S, U) ⟶ Γ(Y, V)` flat, which a localization is.
  have hT : (g.appLE U V hVU).hom.Flat := by
    let := (g.appLE U V hVU).hom.toAlgebra
    exact IsLocalization.flat _ M
  have hmono {W : X.Opens} (hW : IsCompact (W : Set X)) (hWU : W ≤ f ⁻¹ᵁ U) :
      Mono (pushoutSection H hVU hWU rfl) := by
    obtain ⟨J, hJ, e⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp hW
    have := hJ.to_subtype
    exact mono_pushoutSection_of_iSup_eq H hVU hWU rfl (fun j : J ↦ j)
      (by rwa [iSup_subtype, eq_comm]) (fun j ↦
        have := isIso_pushoutSection_of_isAffineOpen H hVU _ rfl hU hV j.val.property
        inferInstance) hT
  obtain ⟨I, hI, e⟩ :=
    isCompact_iff_finite_and_eq_biUnion_affineOpens.mp (f.isCompact_preimage hU.isCompact)
  have hIU (i : I) : i.val ≤ f ⁻¹ᵁ U := by rw [e]; intro i; aesop
  have := hI.to_subtype
  have hP := (isIso_pushoutSection_iff H hVU le_rfl (UY := pullback.snd f g ⁻¹ᵁ V)
    (inf_eq_right.mpr h).symm).mp
    (isIso_pushoutSection_of_iSup_eq H hVU le_rfl _ (fun i : I ↦ i)
      (by rwa [iSup_subtype, eq_comm])
      (fun i ↦ isIso_pushoutSection_of_isAffineOpen H hVU _ rfl hU hV i.val.property)
      (fun i j ↦ hmono (f.isQuasiSeparated_preimage hU.isQuasiSeparated _ _ (hIU _)
        i.val.val.is_open' i.val.property.isCompact (hIU _) j.val.val.is_open'
        j.val.property.isCompact) _) hT)
  rw [← app_eq_appLE] at hP
  exact CommRingCat.isLocalization_of_isPushout hP M hM

end AlgebraicGeometry.Scheme.Hom
