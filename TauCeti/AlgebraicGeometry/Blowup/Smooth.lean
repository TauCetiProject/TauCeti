/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import TauCeti.AlgebraicGeometry.IdealSheaf.Regular
public import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.Blowup.CenterFiber
import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Smooth
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth

/-!
# Smoothness of blowups along regular centers

Blowing up a smooth scheme over a field along a smooth regular closed subscheme yields another
smooth scheme of the same relative dimension. Over an affine chart on which the center is cut out
by a regular sequence of length `c`, the exceptional divisor is the projective bundle of a free
module of rank `c`, so its projection to the center is smooth of relative dimension `c - 1`.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.preimage_compl_support_blowupToBase_eq_top`:
  if `I` is regular of codimension zero, then `I.blowupToBase` factors through the complement of
  `V(I)`.
* `AlgebraicGeometry.Scheme.IdealSheafData.smoothOfRelativeDimension_subschemeMap_exceptional`:
  for a locally regular ideal sheaf of codimension `c`, the projection from the exceptional divisor
  to the center is smooth of relative dimension `c - 1`.
* `AlgebraicGeometry.Scheme.IdealSheafData.smoothOfRelativeDimension_blowupToBase_comp`:
  blowing up a smooth scheme of relative dimension `n` over a field along a smooth locally regular
  center of codimension `c` and relative dimension `m` with `m + c = n` is smooth of relative
  dimension `n`.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- If an ideal sheaf `I` is regular of codimension zero, then the preimage of `V(I)ᶜ` under the
blowup morphism is all of `Bl_I X`. -/
theorem preimage_compl_support_blowupToBase_eq_top (hI : I.IsLocallyRegular 0) :
    I.blowupToBase ⁻¹ᵁ I.support.compl = ⊤ := by
  refine top_unique fun z _ ↦ ?_
  by_contra hz
  have hzS : I.blowupToBase z ∈ I.support := by
    by_contra h
    exact hz (I.blowupToBase.mem_preimage.mpr h)
  obtain ⟨U, hzU, rs, hlen, -, hIU⟩ := (isLocallyRegular_iff.mp hI) (I.blowupToBase z) hzS
  obtain rfl : rs = [] := List.length_eq_zero_iff.mp hlen
  have hU : IsAffineOpen U.val := U.property
  have hz' : z ∈ (I.blowupChart hU).opensRange := by
    rw [I.opensRange_blowupChart]
    exact I.blowupToBase.mem_preimage.mpr hzU
  obtain ⟨q, rfl⟩ := hz'
  have hspan : Ideal.span (Set.range (Fin.elim0 : Fin 0 → Γ(X, U))) = I.ideal U := by
    simpa [Ideal.ofList] using hIU.symm
  have hq := (iSup_opensRange_affineBlowupι hspan).symm ▸
    (Opens.mem_top q : q ∈ (⊤ : (Proj (reesAlgebra.grade (I.ideal U))).Opens))
  obtain ⟨i, -⟩ := Opens.mem_iSup.mp hq
  exact i.elim0

/-- For a locally regular ideal sheaf `I` of codimension `c`, the projection from the exceptional
divisor `E = I.comap I.blowupToBase` to `V(I)` is smooth of relative dimension `c - 1`. -/
theorem smoothOfRelativeDimension_subschemeMap_exceptional {c : ℕ} (hI : I.IsLocallyRegular c) :
    SmoothOfRelativeDimension (c - 1)
      (subschemeMap (I.comap I.blowupToBase) I I.blowupToBase (I.le_map_comap I.blowupToBase)) := by
  let π := I.blowupToBase
  let E := I.comap π
  let p := subschemeMap E I π (I.le_map_comap π)
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := @SmoothOfRelativeDimension (c - 1)) fun z ↦ ?_
  have hzS : I.subschemeι z ∈ I.support := I.range_subschemeι.subset ⟨z, rfl⟩
  obtain ⟨U, hzU, rs, hlen, hreg, hIU⟩ := (isLocallyRegular_iff.mp hI) (I.subschemeι z) hzS
  let hU : IsAffineOpen U.val := U.property
  let fU := I.subschemeCover.f U
  have : IsOpenImmersion fU := I.subschemeCover.map_prop U
  refine ⟨fU.opensRange, ?_, ?_⟩
  · rw [I.opensRange_subschemeCover_map]
    exact hzU
  · have hsub : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))) ≫ hU.fromSpec =
        fU ≫ I.subschemeι := by
      dsimp only [fU]
      rw [subschemeCover_map_subschemeι]
      change _ = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))) ≫ hU.isoSpec.inv) ≫
        U.val.ι
      rw [Category.assoc, IsAffineOpen.isoSpec_inv_ι]
    have hs := I.isPullback_blowupChart_projSymmetricAlgebra hU hreg.toIsWeaklyRegular hIU.symm
    rw [hsub] at hs
    have hpb : IsPullback _ (Proj.toSpecCoeff _) p fU :=
      IsPullback.of_right' hs (I.isPullback_comap_subschemeι π)
    let P := TauCeti.SymmetricAlgebra.homogeneousSubmodule (Γ(X, U) ⧸ I.ideal ⟨U.val, hU⟩)
      (Fin rs.length → Γ(X, U) ⧸ I.ideal ⟨U.val, hU⟩)
    have hproj : SmoothOfRelativeDimension (c - 1) (Proj.toSpecCoeff P) := by
      rw [Proj.toSpecCoeff_def, ← TauCeti.SymmetricAlgebra.projToSpec_def]
      have hs' := TauCeti.SymmetricAlgebra.smoothOfRelativeDimension_projToSpec
        (Γ(X, U) ⧸ I.ideal ⟨U.val, hU⟩) (Pi.basisFun (Γ(X, U) ⧸ I.ideal ⟨U.val, hU⟩)
          (Fin rs.length))
      simpa only [Nat.card_fin, hlen] using hs'
    let iso : Arrow.mk (p ∣_ fU.opensRange) ≅ Arrow.mk (Proj.toSpecCoeff P) :=
      (morphismRestrictOpensRange p fU) ≪≫ Arrow.isoMk hpb.isoPullback.symm (Iso.refl _) (by
        change hpb.isoPullback.inv ≫ Proj.toSpecCoeff P = pullback.snd p fU ≫ 𝟙 _
        rw [Category.comp_id]
        exact hpb.isoPullback_inv_snd)
    exact (MorphismProperty.arrow_mk_iso_iff (P := @SmoothOfRelativeDimension (c - 1)) iso).mpr
      hproj

/-- **Smoothness of a blowup along a smooth regular center.** Let `f : X ⟶ Spec k` be smooth of
relative dimension `n` over a field `k`. If `I` is a locally regular ideal sheaf of codimension `c`
whose closed subscheme is smooth of relative dimension `m` over `Spec k` with `m + c = n`, then
`Bl_I X ⟶ Spec k` is also smooth of relative dimension `n`. -/
theorem smoothOfRelativeDimension_blowupToBase_comp
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    {c m n : ℕ} [SmoothOfRelativeDimension n f] {I : X.IdealSheafData}
    (hI : I.IsLocallyRegular c) [SmoothOfRelativeDimension m (I.subschemeι ≫ f)]
    (hc : m + c = n) :
    SmoothOfRelativeDimension n (I.blowupToBase ≫ f) := by
  let π := I.blowupToBase
  let U : X.Opens := I.support.compl
  cases c with
  | zero =>
    have htop : π ⁻¹ᵁ U = ⊤ := I.preimage_compl_support_blowupToBase_eq_top hI
    have : IsIso (Scheme.Opens.ι (π ⁻¹ᵁ U)) := by
      rw [htop, ← Scheme.topIso_hom]
      infer_instance
    rw [← MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension n)
      (Scheme.Opens.ι (π ⁻¹ᵁ U)), ← morphismRestrict_ι_assoc]
    have : Smooth f := SmoothOfRelativeDimension.smooth n f
    have : SmoothOfRelativeDimension n (U.ι ≫ f) :=
      IsZariskiLocalAtSource.comp ‹SmoothOfRelativeDimension n f› U.ι
    simpa only [Nat.zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + n) ((π ∣_ U) ≫ U.ι ≫ f))
  | succ c' =>
    subst hc
    let E := I.comap π
    let p := subschemeMap E I π (I.le_map_comap π)
    have hp : SmoothOfRelativeDimension c' p := by
      simpa only [Nat.add_sub_cancel] using I.smoothOfRelativeDimension_subschemeMap_exceptional hI
    have : SmoothOfRelativeDimension (c' + m) (E.subschemeι ≫ π ≫ f) := by
      rw [← subschemeMap_subschemeι_assoc E I π (I.le_map_comap π)]
      exact inferInstance
    have : Smooth f := SmoothOfRelativeDimension.smooth (m + (c' + 1)) f
    have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    have : LocallyOfFiniteType (π ≫ f) := inferInstance
    have hU : E.support.compl = π ⁻¹ᵁ U := I.compl_support_comap π
    have : SmoothOfRelativeDimension (c' + m + 1)
        (Scheme.Opens.ι E.support.compl ≫ π ≫ f) := by
      rw [hU, ← morphismRestrict_ι_assoc]
      have : SmoothOfRelativeDimension (m + (c' + 1)) (U.ι ≫ f) :=
        IsZariskiLocalAtSource.comp ‹SmoothOfRelativeDimension (m + (c' + 1)) f› U.ι
      have hs : SmoothOfRelativeDimension (0 + (m + (c' + 1))) ((π ∣_ U) ≫ U.ι ≫ f) :=
        inferInstance
      simpa only [Nat.zero_add, Nat.add_comm c' m, Nat.add_assoc] using hs
    simpa only [Nat.add_comm c' m, Nat.add_assoc] using
      I.isEffectiveCartier_comap_blowupToBase.smoothOfRelativeDimension_succ (n := c' + m) (π ≫ f)

end AlgebraicGeometry.Scheme.IdealSheafData
