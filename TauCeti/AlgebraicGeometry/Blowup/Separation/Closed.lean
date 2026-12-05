/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Separation.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.IdealSheaf.FiniteType
import TauCeti.AlgebraicGeometry.IdealSheaf.Extension
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.FinitePresentation
import TauCeti.Topology.Spectral.ProConstructible

/-!
# Separating closed subsets by a blowup

Disjoint constructible closed subsets of a quasi-compact open of a qcqs scheme have disjoint
closures after a proper blowup with finite-type centre avoiding that open. The finite-type
ideals defining the subsets extend to the ambient scheme before taking their sum. On a
locally Noetherian scheme, arbitrary disjoint closed subsets of any open can be separated
in the same way. The closures are taken in the whole blowup.

## References

* The Stacks Project, Lemma 38.33.2, *Nagata compactification*, Tag 0F3V.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Opens

open Scheme.IdealSheafData

variable {X : Scheme.{u}}

private theorem exists_blowup_separating_of_support_preimage (U : X.Opens)
    (Z₁ Z₂ : Closeds U.toScheme) (hZ : Disjoint Z₁ Z₂) (I J : X.IdealSheafData)
    (hfg : ∀ V : X.affineOpens, ((I ⊔ J).ideal V).FG)
    (hI : (I.comap U.ι).support = Z₁)
    (hJ : (J.comap U.ι).support = Z₂) :
    ∃ K : X.IdealSheafData, (∀ V : X.affineOpens, (K.ideal V).FG) ∧
      IsProper K.blowupToBase ∧ Disjoint (U : Set X) (K.support : Set X) ∧
      IsIso (K.blowupToBase ∣_ U) ∧
      Disjoint
        (closure (K.blowupToBase ⁻¹' (U.ι '' (Z₁ : Set U.toScheme))))
        (closure (K.blowupToBase ⁻¹' (U.ι '' (Z₂ : Set U.toScheme)))) := by
  have hsupport (L : X.IdealSheafData) (Z : Closeds U.toScheme)
      (h : (L.comap U.ι).support = Z) : U.ι ⁻¹' (L.support : Set X) = Z := by
    simpa only [h, Closeds.coe_preimage] using
      (congrArg (fun W : Closeds U.toScheme ↦ (W : Set U.toScheme))
        (L.support_comap U.ι)).symm
  have hI := hsupport I Z₁ hI
  have hJ := hsupport J Z₂ hJ
  have hpre : U.ι ⁻¹' ((I ⊔ J).support : Set X) = ∅ := by
    rw [support_sup, Closeds.coe_inf, Set.preimage_inter, hI, hJ]
    exact congrArg (fun Z : Closeds U.toScheme ↦ (Z : Set U.toScheme)) (disjoint_iff.mp hZ)
  have hcentre : Disjoint (U : Set X) ((I ⊔ J).support : Set X) := by
    simpa only [Scheme.Opens.range_ι] using (Set.preimage_eq_empty_iff.mp hpre).symm
  obtain ⟨hp, hiso, hsep⟩ := U.blowup_separating_of_fg I J hfg hcentre
  refine ⟨I ⊔ J, hfg, hp, hcentre, hiso, ?_⟩
  simpa only [← hI, ← hJ, Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι] using hsep

/-- Disjoint constructible closed subsets of a quasi-compact open in a qcqs scheme have
disjoint closures after a proper blowup with finite-type centre avoiding that open.
This is [Stacks, Lemma 38.33.2 (2)](https://stacks.math.columbia.edu/tag/0F3V). -/
theorem exists_blowup_separating_of_isConstructible (U : X.Opens)
    [CompactSpace X] [QuasiSeparatedSpace X] (hU : IsCompact (U : Set X))
    (Z₁ Z₂ : Closeds U.toScheme) (hZ : Disjoint Z₁ Z₂)
    (hZ₁ : Topology.IsConstructible (Z₁ : Set U.toScheme))
    (hZ₂ : Topology.IsConstructible (Z₂ : Set U.toScheme)) :
    ∃ K : X.IdealSheafData, (∀ V : X.affineOpens, (K.ideal V).FG) ∧
      IsProper K.blowupToBase ∧ Disjoint (U : Set X) (K.support : Set X) ∧
      IsIso (K.blowupToBase ∣_ U) ∧
      Disjoint
        (closure (K.blowupToBase ⁻¹' (U.ι '' (Z₁ : Set U.toScheme))))
        (closure (K.blowupToBase ⁻¹' (U.ι '' (Z₂ : Set U.toScheme)))) := by
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hU
  have : QuasiSeparatedSpace U.toScheme := U.ι.isOpenEmbedding.quasiSeparatedSpace
  have hext (Z : Closeds U.toScheme)
      (hZ : Topology.IsConstructible (Z : Set U.toScheme)) :
      ∃ I : X.IdealSheafData, (∀ V : X.affineOpens, (I.ideal V).FG) ∧
        (I.comap U.ι).support = Z := by
    obtain ⟨I₀, hI₀, hIs⟩ :=
      Z.exists_idealSheafData_fg_support_eq hZ.compl.isProConstructible.isCompact
    obtain ⟨I, hI, hIr⟩ := I₀.exists_fg_comap_eq U.ι hI₀
    refine ⟨I, hI, ?_⟩
    rw [hIr, hIs]
  obtain ⟨I, hI, hpreI⟩ := hext Z₁ hZ₁
  obtain ⟨J, hJ, hpreJ⟩ := hext Z₂ hZ₂
  exact U.exists_blowup_separating_of_support_preimage Z₁ Z₂ hZ I J
    (fun V ↦ by
      rw [ideal_sup, Pi.sup_apply]
      exact Submodule.FG.sup (hI V) (hJ V)) hpreI hpreJ

/-- Two disjoint closed subsets of an open subscheme of a locally Noetherian scheme can
be separated by a proper blowup whose centre misses that open. The closures upstairs
are taken in the whole blowup, not merely in its unchanged open subscheme. -/
theorem exists_blowup_separating (U : X.Opens) [IsLocallyNoetherian X]
    (Z₁ Z₂ : Closeds U.toScheme) (hZ : Disjoint Z₁ Z₂) :
    ∃ I : X.IdealSheafData,
      IsProper I.blowupToBase ∧
      Disjoint (U : Set X) (I.support : Set X) ∧
      IsIso (I.blowupToBase ∣_ U) ∧
      Disjoint
        (closure (I.blowupToBase ⁻¹' (U.ι '' (Z₁ : Set U.toScheme))))
        (closure (I.blowupToBase ⁻¹' (U.ι '' (Z₂ : Set U.toScheme)))) := by
  let I := (vanishingIdeal Z₁).map U.ι
  let J := (vanishingIdeal Z₂).map U.ι
  obtain ⟨K, -, hp, hdisj, hiso, hsep⟩ :=
    U.exists_blowup_separating_of_support_preimage Z₁ Z₂ hZ I J (I ⊔ J).fg_ideal
      (by simpa only [I, comap_map_of_isOpenImmersion] using
        (SetLike.coe_injective (coe_support_vanishingIdeal Z₁) :
          (vanishingIdeal Z₁).support = Z₁))
      (by simpa only [J, comap_map_of_isOpenImmersion] using
        (SetLike.coe_injective (coe_support_vanishingIdeal Z₂) :
          (vanishingIdeal Z₂).support = Z₂))
  exact ⟨K, hp, hdisj, hiso, hsep⟩

end AlgebraicGeometry.Scheme.Opens
