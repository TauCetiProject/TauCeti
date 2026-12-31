/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Pullback.OpenImmersion
import TauCeti.Algebra.Category.Ring.Pushout

/-!
# Flat base change of sections along a localization

Let `f : X ⟶ S` be quasi-compact and quasi-separated and `g : Y ⟶ S` flat. For affine opens
`U ⊆ S` and `V ⊆ g⁻¹ U`, flat base change of sections (Mathlib's
`AlgebraicGeometry.isIso_pushoutSection_of_isQuasiSeparated_of_flat_right`) identifies the sections
of `X ×_S Y` over the preimage of `V` with `Γ(X, f⁻¹ U) ⊗_{Γ(S, U)} Γ(Y, V)`. When `Γ(Y, V)` is the
localization of `Γ(S, U)` at a submonoid `M`, this tensor product is the localization of
`Γ(X, f⁻¹ U)` at the image of `M` (`CommRingCat.isLocalization_of_isPushout`).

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
theorem isLocalization_appLE_pullbackFst [Flat g] {U : S.Opens} (hU : IsAffineOpen U)
    {V : Y.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U) (M : Submonoid Γ(S, U))
    (hM : letI := (g.appLE U V hVU).hom.toAlgebra; IsLocalization M Γ(Y, V)) :
    letI := (f.app U).hom.toAlgebra
    letI := ((pullback.fst f g).appLE _ _
      (Scheme.Pullback.snd_preimage_le_fst_preimage f g hVU)).hom.toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid Γ(X, f ⁻¹ᵁ U) M)
      Γ(pullback f g, pullback.snd f g ⁻¹ᵁ V) := by
  have h := Scheme.Pullback.snd_preimage_le_fst_preimage f g hVU
  have hP := (isIso_pushoutSection_iff (IsPullback.of_hasPullback f g) hVU le_rfl
    (UY := pullback.snd f g ⁻¹ᵁ V) (inf_eq_right.mpr h).symm).mp
    (isIso_pushoutSection_of_isQuasiSeparated_of_flat_right _ _ _ _ hU hV
      (f.isCompact_preimage hU.isCompact) (f.isQuasiSeparated_preimage hU.isQuasiSeparated))
  rw [← app_eq_appLE] at hP
  exact CommRingCat.isLocalization_of_isPushout hP M hM

end AlgebraicGeometry.Scheme.Hom
