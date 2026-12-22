/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import TauCeti.AlgebraicGeometry.IdealSheaf.Regular
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Ramification
public import TauCeti.RingTheory.Regular.RegularSequence

import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.Data.List.OfFn
import TauCeti.RingTheory.Ideal.AffineBlowup.Jacobian

/-!
# The ramification ideal of a blowup

For an ideal sheaf `I` of a scheme `X` over `Spec R` whose blowup morphism `Bl_I X ⟶ X` has a
cotangent cokernel of finite type, we compare the ramification ideal of the blowup morphism with a
power of the exceptional ideal `I.comap I.blowupToBase`.

* `comap_ramificationIdealSheaf_affineBlowupι_blowupChart`: if `I` is generated on an affine
  open `U` by a weakly regular sequence `a, g₀, …, g_{m-1}`, then on the chart of `a` the
  ramification ideal agrees with the `m`-th power of the exceptional ideal.
* `comap_ramificationIdealSheaf_of_subset_compl_support`: on an open of the blowup lying over the
  complement of the center, both the ramification ideal and any power of the exceptional ideal are
  the unit ideal.
* `exists_comap_ramificationIdealSheaf_eq_of_isWeaklyRegular`: if `m + 1` generators of `I(U)`
  remain weakly regular when any entry is moved to the front, then the ramification ideal agrees
  with `(I.comap I.blowupToBase) ^ m` on an affine chart through the given blowup point.
* `ramificationIdealSheaf_blowupToBase_of_isLocallyRegular`: on a locally Noetherian scheme, if
  `I` is locally regular of codimension `c`, then
  `ramificationIdealSheaf R I.blowupToBase = (I.comap I.blowupToBase) ^ (c - 1)`.

Adapted from [QPainleve (Apache-2.0)][QPainleve].

[QPainleve]: https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Blowup/Ramification.lean
-/

public section

open CategoryTheory Limits RingTheory.Sequence reesAlgebra TopologicalSpace
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}} (R : Type u) [CommRing R] [X.Over (Spec (.of R))]

variable (I : X.IdealSheafData)
  [I.blowup.Over (Spec (.of R))] [I.blowupToBase.IsOver (Spec (.of R))]

section Charts

variable [(cokernel (cotangentMap R I.blowupToBase)).IsFiniteType]

/-- On the blowup chart of the first generator of a weakly regular sequence of length `m + 1`,
the ramification ideal coincides with the `m`-th power of the exceptional ideal. -/
theorem comap_ramificationIdealSheaf_affineBlowupι_blowupChart {U : X.Opens}
    (hU : IsAffineOpen U) {m : ℕ} {a : Γ(X, U)} {g : Fin m → Γ(X, U)}
    (hI : Ideal.ofList (a :: List.ofFn g) = I.ideal ⟨U, hU⟩)
    (h : IsWeaklyRegular Γ(X, U) (a :: List.ofFn g)) :
    haveI ha : a ∈ I.ideal ⟨U, hU⟩ := hI ▸ Ideal.mem_ofList_cons_self a _
    (ramificationIdealSheaf R I.blowupToBase).comap
        (affineBlowupι (Localization.Away a) ha ≫ I.blowupChart hU) =
      ((I.comap I.blowupToBase) ^ m).comap
        (affineBlowupι (Localization.Away a) ha ≫ I.blowupChart hU) := by
  have ha : a ∈ I.ideal ⟨U, hU⟩ := hI ▸ Ideal.mem_ofList_cons_self a _
  let S := Localization.Away a
  let j := affineBlowupι S ha ≫ I.blowupChart hU
  have : IsOpenImmersion j := IsOpenImmersion.comp _ _
  have : Algebra.FiniteType Γ(X, U) ((I.ideal ⟨U, hU⟩).affineBlowup a S) :=
    Ideal.finiteType_affineBlowup_of_span_eq (List.finite_toSet (a :: List.ofFn g))
      ((Ideal.ofList_eq_span _).symm.trans hI)
  have hj : j ≫ I.blowupToBase = Spec.map (CommRingCat.ofHom
      (algebraMap Γ(X, U) ((I.ideal ⟨U, hU⟩).affineBlowup a S))) ≫ hU.fromSpec := by
    rw [Category.assoc, blowupChart_blowupToBase, affineBlowupι_toSpecCoeff_assoc]
  rw [comap_ramificationIdealSheaf_eq_ofIdealTop_fittingIdeal R I.blowupToBase ⟨U, hU⟩ j hj,
    (I.ideal ⟨U, hU⟩).fittingIdeal_kaehlerDifferential_affineBlowup_eq_map_pow S hI h]
  simp only [comap_pow, Ideal.map_pow, ofIdealTop_pow]
  rw [comap_affineBlowupι_blowupChart (I := I) (L := I) hU S ha]

/-- On an open of the blowup lying over the complement of the center, the ramification ideal
coincides with every power of the exceptional ideal: both are the unit ideal there. -/
theorem comap_ramificationIdealSheaf_of_subset_compl_support (k : ℕ)
    {Z : Scheme.{u}} (j : Z ⟶ I.blowup) [IsOpenImmersion j]
    (hj : j.opensRange ≤ I.blowupToBase ⁻¹ᵁ I.support.compl) :
    (ramificationIdealSheaf R I.blowupToBase).comap j =
      ((I.comap I.blowupToBase) ^ k).comap j := by
  let W := I.blowupToBase ⁻¹ᵁ I.support.compl
  have hRange : Set.range j ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    exact hj
  let l := IsOpenImmersion.lift W.ι j hRange
  have : IsOpenImmersion l := IsOpenImmersion.of_comp l W.ι
  have : IsOpenImmersion (j ≫ I.blowupToBase) := by
    rw [← IsOpenImmersion.lift_fac W.ι j hRange, Category.assoc, ← morphismRestrict_ι]
    exact IsOpenImmersion.comp _ _
  rw [comap_ramificationIdealSheaf_eq_top_of_isOpenImmersion_comp R I.blowupToBase j]
  symm
  rw [comap_pow, (comap_eq_top_iff _ _).mpr (by
    rw [compl_support_comap]
    exact top_unique (j.preimage_opensRange.symm.le.trans (j.preimage_mono hj))),
    ← one_eq_top, one_pow]

/-- Suppose `s : Fin (m + 1) → Γ(X, U)` generates `I(U)` and remains weakly regular
when any entry is moved to the front, with the other entries in their original order.
On an affine chart through the given blowup point over `U`, the ramification ideal agrees with
`(I.comap I.blowupToBase) ^ m`. -/
theorem exists_comap_ramificationIdealSheaf_eq_of_isWeaklyRegular
    {m : ℕ} {y : I.blowup} (U : X.affineOpens) (hfyU : I.blowupToBase y ∈ U.val)
    (s : Fin (m + 1) → Γ(X, U)) (hof : Ideal.ofList (List.ofFn s) = I.ideal U)
    (hreg : ∀ i : Fin (m + 1), IsWeaklyRegular Γ(X, U) (s i :: List.ofFn (s ∘ i.succAbove))) :
    ∃ (B : CommRingCat.{u}) (g : Spec B ⟶ I.blowup),
      IsOpenImmersion g ∧ y ∈ Set.range g ∧
        (ramificationIdealSheaf R I.blowupToBase).comap g =
          ((I.comap I.blowupToBase) ^ m).comap g := by
  have hU : IsAffineOpen U.val := U.property
  have hs : Ideal.span (Set.range s) = I.ideal U := by rwa [← Ideal.ofList_ofFn]
  obtain ⟨i, hy⟩ := I.exists_mem_range_affineBlowupι_blowupChart hU hs hfyU
  have hperm := List.ofFn_perm_cons_succAbove s i
  exact ⟨_, _, IsOpenImmersion.comp _ _, hy,
    I.comap_ramificationIdealSheaf_affineBlowupι_blowupChart R hU
      (hperm.symm.ideal_ofList_eq.trans hof) (hreg i)⟩

end Charts

private lemma ramificationIdealSheaf_blowupToBase_succ_chart [IsLocallyNoetherian X] {m : ℕ}
    (hI : I.IsLocallyRegular (m + 1)) {y : I.blowup} (hfy : I.blowupToBase y ∈ I.support) :
    ∃ (B : CommRingCat.{u}) (g : Spec B ⟶ I.blowup),
      IsOpenImmersion g ∧ y ∈ Set.range g ∧
        (ramificationIdealSheaf R I.blowupToBase).comap g =
          ((I.comap I.blowupToBase) ^ m).comap g := by
  obtain ⟨U, hfyU, s, hof, hreg⟩ := hI.exists_ofList_eq_ideal hfy
  exact I.exists_comap_ramificationIdealSheaf_eq_of_isWeaklyRegular R U hfyU s hof hreg

/-- On a locally Noetherian scheme, the ramification ideal of the blowup along a locally regular
ideal sheaf of codimension `c` is the `(c - 1)`-st power of the exceptional ideal. -/
theorem ramificationIdealSheaf_blowupToBase_of_isLocallyRegular [IsLocallyNoetherian X]
    {c : ℕ} (hI : I.IsLocallyRegular c) :
    ramificationIdealSheaf R I.blowupToBase = (I.comap I.blowupToBase) ^ (c - 1) := by
  classical
  let f := I.blowupToBase
  let W := f ⁻¹ᵁ I.support.compl
  have hcover (y : I.blowup) : ∃ (B : CommRingCat.{u}) (g : Spec B ⟶ I.blowup),
      IsOpenImmersion g ∧ y ∈ Set.range g ∧
        (ramificationIdealSheaf R f).comap g = ((I.comap f) ^ (c - 1)).comap g := by
    by_cases hy : y ∈ W
    · obtain ⟨V, hV, hyV, hVW⟩ := exists_isAffineOpen_mem_and_subset hy
      exact ⟨Γ(I.blowup, V), hV.fromSpec, inferInstance, hV.range_fromSpec.symm ▸ hyV,
        I.comap_ramificationIdealSheaf_of_subset_compl_support R (c - 1) hV.fromSpec
          (hV.opensRange_fromSpec.symm ▸ hVW)⟩
    · cases c with
      | zero =>
        have htop : y ∈ I.blowupToBase ⁻¹ᵁ I.support.compl :=
          I.preimage_compl_support_blowupToBase_eq_top hI ▸ Opens.mem_top y
        exact absurd htop hy
      | succ m =>
        exact I.ramificationIdealSheaf_blowupToBase_succ_chart R hI
          (by by_contra h; exact hy (f.mem_preimage.mpr h))
  choose B g hg hy hJ using hcover
  let cov : I.blowup.OpenCover := Scheme.Cover.mkOfCovers I.blowup
    (fun y ↦ Spec (B y)) g (fun y ↦ (hy y).elim fun z hz ↦ ⟨y, z, hz⟩) hg
  exact ext_of_comap_openCover cov hJ

end AlgebraicGeometry.Scheme.IdealSheafData
