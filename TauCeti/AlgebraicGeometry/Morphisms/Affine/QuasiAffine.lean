/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Finite.TargetLocal

/-!
# Affine morphisms from quasi-affine schemes

A universally closed morphism from a quasi-affine scheme is affine. Its graph in the product of
the target and the spectrum of the source's global sections is a closed immersion.

A quasi-affine scheme `X` whose ring of global functions is Artinian is affine: it is an open
subscheme of the spectrum of that ring, which is finite and discrete. So a quasi-affine scheme over
a field is finite as soon as its global functions form a finite-dimensional vector space.

The characterization of quasi-affineness via global sections is
[Stacks Project, Tag 01P9](https://stacks.math.columbia.edu/tag/01P9).
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- A quasi-affine scheme whose ring of global functions is Artinian is affine. -/
theorem Scheme.IsQuasiAffine.isAffine_of_isArtinianRing {X : Scheme.{u}} [X.IsQuasiAffine]
    [IsArtinianRing Γ(X, ⊤)] : IsAffine X := by
  have : IsArtinianScheme X := { IsLocallyArtinian.of_isImmersion X.toSpecΓ with }
  infer_instance

/-- A morphism from a quasi-affine scheme to a scheme with Artinian ring of global functions, for
instance the spectrum of a field, is finite if it makes the global functions of the source a finite
module over those of the target. -/
theorem IsFinite.of_isQuasiAffine_of_finite_appTop {X Y : Scheme.{u}} [X.IsQuasiAffine]
    [IsArtinianRing Γ(Y, ⊤)] (f : X ⟶ Y) (hf : f.appTop.hom.Finite) : IsFinite f := by
  algebraize [f.appTop.hom]
  have : IsArtinianRing Γ(X, ⊤) := .of_finite Γ(Y, ⊤) _
  have : IsAffine X := Scheme.IsQuasiAffine.isAffine_of_isArtinianRing
  have : IsLocallyArtinian X := .of_isImmersion X.toSpecΓ
  have : IsFinite (Spec.map f.appTop) := (IsFinite.SpecMap_iff _).mpr hf
  have : IsFinite (f ≫ Y.toSpecΓ) := by
    rw [Scheme.toSpecΓ_naturality]
    infer_instance
  -- Over an affine open `V` of `Y`, the restriction of `f` is finite because its composite with the
  -- separated morphism `V ⟶ Spec Γ(Y, ⊤)` is. Open immersions into `X` are finite.
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsFinite) _
    (iSup_affineOpens_eq_top Y)).mpr fun V ↦ ?_
  have : IsAffine V := V.property
  have : IsFinite (f ⁻¹ᵁ V.val).ι := .of_locallyQuasiFinite _
  have : IsFinite (f ∣_ V.val ≫ V.val.ι ≫ Y.toSpecΓ) := by
    rw [morphismRestrict_ι_assoc]
    infer_instance
  exact .of_comp _ (V.val.ι ≫ Y.toSpecΓ)

end AlgebraicGeometry

namespace AlgebraicGeometry.IsAffineHom

/-- A universally closed morphism from a quasi-affine scheme is affine. -/
theorem of_universallyClosed_of_isQuasiAffine {X Y : Scheme.{u}} (f : X ⟶ Y)
    [UniversallyClosed f] [X.IsQuasiAffine] : IsAffineHom f := by
  let affinization := Spec Γ(X, ⊤)
  let graph : X ⟶ Y ⨯ affinization := prod.lift f X.toSpecΓ
  have : IsAffineHom (prod.fst : Y ⨯ affinization ⟶ Y) :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasBinaryProduct' Y affinization).flip (by
        dsimp [affinization]
        infer_instance)
  have : UniversallyClosed (graph ≫ prod.fst) := by
    simpa [graph] using (inferInstance : UniversallyClosed f)
  have : UniversallyClosed graph := UniversallyClosed.of_comp_of_isSeparated graph prod.fst
  have : IsImmersion (graph ≫ prod.snd) := by
    simpa [graph] using (inferInstance : IsImmersion X.toSpecΓ)
  have : IsImmersion graph := IsImmersion.of_comp graph prod.snd
  have : IsClosedImmersion graph := .of_isPreimmersion graph graph.isClosedMap.isClosed_range
  simpa [graph] using (inferInstance : IsAffineHom (graph ≫ prod.fst))

end AlgebraicGeometry.IsAffineHom
