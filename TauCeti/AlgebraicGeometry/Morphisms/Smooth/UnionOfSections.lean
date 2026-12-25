/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Flat
import TauCeti.AlgebraicGeometry.IdealSheaf.SupportInf
import TauCeti.AlgebraicGeometry.Morphisms.Etale.QuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Connected
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# The union of two sections

Let `p : X ⟶ S` be a separated morphism with two sections `σ` and `τ`. They are closed immersions,
and their union is the closed subscheme `Z = V(σ.ker ⊓ τ.ker)` of `X`. This file determines where
`Z` is smooth over `S`.

* If `σ s ≠ τ s`, then `Z` is smooth over `S` at the points over `s`: near them `Z` is one of the
  two sections (`AlgebraicGeometry.Scheme.Hom.preimage_subset_smoothLocus_of_apply_ne`).
* Conversely, let `S` be integral and `σ ≠ τ`. If `σ s = τ s`, then `Z` is not smooth over `S` at
  the points over `s`. Indeed `Z` is quasi-finite over `S`, so where it is smooth it is étale, and
  two sections of a separated étale morphism over a connected base are equal once they meet.

Together these are
`AlgebraicGeometry.Scheme.Hom.preimage_subset_smoothLocus_ker_inf_ker_iff_apply_ne`.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {p : X ⟶ S} {σ τ : S ⟶ X}

/-- A section of `p` maps `s` to a point over `s`. -/
private theorem apply_apply_of_comp_eq_id (hσ : σ ≫ p = 𝟙 S) (s : S) : p (σ s) = s := by
  rw [← Hom.comp_apply, hσ]
  simp

/-- The points of the union of two sections are the values of the sections. -/
theorem range_subschemeι_ker_inf_ker [IsClosedImmersion σ] [IsClosedImmersion τ] :
    Set.range (σ.ker ⊓ τ.ker).subschemeι = Set.range σ ∪ Set.range τ := by
  rw [IdealSheafData.range_subschemeι, IdealSheafData.support_inf, TopologicalSpace.Closeds.coe_sup,
    Hom.support_ker, Hom.support_ker, σ.isClosedEmbedding.isClosed_range.closure_eq,
    τ.isClosedEmbedding.isClosed_range.closure_eq]

/-- Away from `τ`, the union of the sections `σ` and `τ` is `σ`, hence smooth over the base. The
union is given as an ideal sheaf `I` with an equation, so that the statement applies to both
sections. -/
private theorem mem_smoothLocus_of_notMem_range [IsClosedImmersion σ] [IsClosedImmersion τ]
    (hσ : σ ≫ p = 𝟙 S) {I : X.IdealSheafData} (hI : I = σ.ker ⊓ τ.ker)
    [LocallyOfFinitePresentation (I.subschemeι ≫ p)]
    (z : I.subscheme) (hz : I.subschemeι z ∉ Set.range τ) :
    z ∈ (I.subschemeι ≫ p).smoothLocus := by
  let U : X.Opens := ⟨(Set.range τ)ᶜ, τ.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let i := I.subschemeι
  let σ' : S ⟶ I.subscheme := IsClosedImmersion.lift i σ (by simp [i, hI])
  have hσ' : σ' ≫ i = σ := IsClosedImmersion.lift_fac _ _ _
  -- on `U` the ideal of `τ` is the unit ideal
  have hτU : τ.ker.comap U.ι = ⊤ := by
    rw [IdealSheafData.comap_eq_top_iff, eq_top_iff]
    rintro x -
    have hx : U.ι x ∉ Set.range τ := x.property
    simpa [TopologicalSpace.Closeds.compl, ← SetLike.mem_coe, Hom.support_ker,
      τ.isClosedEmbedding.isClosed_range.closure_eq] using hx
  have : IsIso (σ' ∣_ i ⁻¹ᵁ U) := σ'.isIso_morphismRestrict_of_comap_eq σ i hσ' U (by
    rw [IdealSheafData.ker_subschemeι, hI, IdealSheafData.comap_inf_of_flat, hτU, inf_top_eq])
  have h : (i ⁻¹ᵁ U).ι ≫ i ≫ p = inv (σ' ∣_ i ⁻¹ᵁ U) ≫ (σ' ⁻¹ᵁ i ⁻¹ᵁ U).ι := by
    rw [IsIso.eq_inv_comp, morphismRestrict_ι_assoc, reassoc_of% hσ', hσ, Category.comp_id]
  have hsm : Smooth ((i ⁻¹ᵁ U).ι ≫ i ≫ p) := h ▸ inferInstance
  exact (Scheme.Hom.smooth_ι_comp_iff_le_smoothLocus (i ≫ p) _).mp hsm hz

/-- A closed subscheme `V(I)` of the union of two sections meets the fibre over `s` at most in the
values of the sections at `s`. -/
theorem subschemeι_apply_eq_or_eq_of_ker_inf_ker_le [IsClosedImmersion σ] [IsClosedImmersion τ]
    (hσ : σ ≫ p = 𝟙 S) (hτ : τ ≫ p = 𝟙 S) {I : X.IdealSheafData} (hI : σ.ker ⊓ τ.ker ≤ I)
    {s : S} {z : I.subscheme} (hz : p (I.subschemeι z) = s) :
    I.subschemeι z = σ s ∨ I.subschemeι z = τ s := by
  have hmem : I.subschemeι z ∈ Set.range σ ∪ Set.range τ := by
    have h := Set.mem_range_self (f := I.subschemeι) z
    rw [IdealSheafData.range_subschemeι] at h
    rw [← range_subschemeι_ker_inf_ker, IdealSheafData.range_subschemeι]
    exact IdealSheafData.support_antitone hI h
  subst hz
  obtain ⟨t, ht⟩ | ⟨t, ht⟩ := hmem
  · exact .inl (by rw [← ht, apply_apply_of_comp_eq_id hσ])
  · exact .inr (by rw [← ht, apply_apply_of_comp_eq_id hτ])

/-- A closed subscheme `V(I)` of the union of two sections, for instance the union itself, is
quasi-finite over the base: its fibre over `s` contains at most the values of the sections at
`s`. -/
theorem locallyQuasiFinite_subschemeι_comp_of_ker_inf_ker_le [IsClosedImmersion σ]
    [IsClosedImmersion τ] (hσ : σ ≫ p = 𝟙 S) (hτ : τ ≫ p = 𝟙 S) {I : X.IdealSheafData}
    (hI : σ.ker ⊓ τ.ker ≤ I) [LocallyOfFiniteType (I.subschemeι ≫ p)] :
    LocallyQuasiFinite (I.subschemeι ≫ p) := by
  refine .of_finite_preimage_singleton _ fun t ↦ ?_
  refine Set.Finite.of_finite_image (f := I.subschemeι) ((Set.toFinite {σ t, τ t}).subset ?_)
    I.subschemeι.isEmbedding.injective.injOn
  rintro _ ⟨z, hz, rfl⟩
  exact subschemeι_apply_eq_or_eq_of_ker_inf_ker_le hσ hτ hI hz

/-- **The union of two sections is smooth where they are disjoint.** If two sections `σ` and `τ`
of a separated morphism `p : X ⟶ S` have different values at `s`, their union is smooth over `S`
at all points over `s`. -/
theorem preimage_subset_smoothLocus_of_apply_ne [IsSeparated p]
    (hσ : σ ≫ p = 𝟙 S) (hτ : τ ≫ p = 𝟙 S)
    [LocallyOfFinitePresentation ((σ.ker ⊓ τ.ker).subschemeι ≫ p)] {s : S} (hs : σ s ≠ τ s) :
    ((σ.ker ⊓ τ.ker).subschemeι ≫ p) ⁻¹' {s} ⊆
      ((σ.ker ⊓ τ.ker).subschemeι ≫ p).smoothLocus := by
  have := σ.isClosedImmersion_of_comp_eq_id hσ
  have := τ.isClosedImmersion_of_comp_eq_id hτ
  -- a value of one section is never a value of the other over `s`
  have key {ρ ρ' : S ⟶ X} (hρ' : ρ' ≫ p = 𝟙 S) (h : ρ s ≠ ρ' s) (hρ : ρ ≫ p = 𝟙 S) :
      ρ s ∉ Set.range ρ' := by
    rintro ⟨t, ht⟩
    have hts : t = s := by
      rw [← apply_apply_of_comp_eq_id hρ' t, ht, apply_apply_of_comp_eq_id hρ]
    exact h (hts ▸ ht.symm)
  intro z hz
  obtain h | h := subschemeι_apply_eq_or_eq_of_ker_inf_ker_le hσ hτ le_rfl hz
  · exact mem_smoothLocus_of_notMem_range hσ rfl z (h ▸ key hτ hs hσ)
  · exact mem_smoothLocus_of_notMem_range hτ (inf_comm _ _) z (h ▸ key hσ hs.symm hτ)

/-- **The union of two sections of a separated morphism over an integral base is smooth over `s`
exactly when the sections do not meet over `s`**, provided that they are different. -/
theorem preimage_subset_smoothLocus_ker_inf_ker_iff_apply_ne [IsSeparated p] [IsIntegral S]
    (hσ : σ ≫ p = 𝟙 S) (hτ : τ ≫ p = 𝟙 S) (hne : σ ≠ τ)
    [LocallyOfFinitePresentation ((σ.ker ⊓ τ.ker).subschemeι ≫ p)] {s : S} :
    ((σ.ker ⊓ τ.ker).subschemeι ≫ p) ⁻¹' {s} ⊆
      ((σ.ker ⊓ τ.ker).subschemeι ≫ p).smoothLocus ↔ σ s ≠ τ s := by
  refine ⟨fun h hs ↦ hne ?_, fun hs ↦ preimage_subset_smoothLocus_of_apply_ne hσ hτ hs⟩
  have := σ.isClosedImmersion_of_comp_eq_id hσ
  have := τ.isClosedImmersion_of_comp_eq_id hτ
  let i := (σ.ker ⊓ τ.ker).subschemeι
  let U : (σ.ker ⊓ τ.ker).subscheme.Opens := (i ≫ p).smoothLocus
  let σ' : S ⟶ (σ.ker ⊓ τ.ker).subscheme := IsClosedImmersion.lift i σ (by simp [i])
  let τ' : S ⟶ (σ.ker ⊓ τ.ker).subscheme := IsClosedImmersion.lift i τ (by simp [i])
  have hσ' : σ' ≫ i = σ := IsClosedImmersion.lift_fac _ _ _
  have hτ' : τ' ≫ i = τ := IsClosedImmersion.lift_fac _ _ _
  -- the union of the sections is quasi-finite, so its smooth locus is étale over the base
  have : LocallyQuasiFinite (i ≫ p) :=
    locallyQuasiFinite_subschemeι_comp_of_ker_inf_ker_le hσ hτ le_rfl
  have : Etale (U.ι ≫ i ≫ p) := etale_of_smooth_of_locallyQuasiFinite _
  -- both sections map a neighbourhood `V` of `s` into the smooth locus
  let V : S.Opens := σ' ⁻¹ᵁ U ⊓ τ' ⁻¹ᵁ U
  have hsV : s ∈ V :=
    ⟨h (apply_apply_of_comp_eq_id (by rw [reassoc_of% hσ', hσ]) s),
      h (apply_apply_of_comp_eq_id (by rw [reassoc_of% hτ', hτ]) s)⟩
  let f : V.toScheme ⟶ U := IsOpenImmersion.lift U.ι (V.ι ≫ σ') (by
    rintro _ ⟨v, rfl⟩
    exact Scheme.Opens.range_ι U ▸ v.property.1)
  let g : V.toScheme ⟶ U := IsOpenImmersion.lift U.ι (V.ι ≫ τ') (by
    rintro _ ⟨v, rfl⟩
    exact Scheme.Opens.range_ι U ▸ v.property.2)
  have hf : f ≫ U.ι = V.ι ≫ σ' := IsOpenImmersion.lift_fac _ _ _
  have hg : g ≫ U.ι = V.ι ≫ τ' := IsOpenImmersion.lift_fac _ _ _
  have hf' : f ≫ U.ι ≫ i = V.ι ≫ σ := by rw [reassoc_of% hf, hσ']
  have hg' : g ≫ U.ι ≫ i = V.ι ≫ τ := by rw [reassoc_of% hg, hτ']
  let v : V.toScheme := ⟨s, hsV⟩
  have : Nonempty V.toScheme := ⟨v⟩
  have hfg : f = g := by
    refine ext_of_preconnectedSpace_of_formallyUnramified (U.ι ≫ i ≫ p) ?_
      (V.toScheme.fromSpecResidueField v) ?_
    · simp only [← Category.assoc] at hf' hg' ⊢
      rw [hf', hg']
      simp [hσ, hτ]
    · rw [← cancel_mono (U.ι ≫ i)]
      simp only [Category.assoc, hf', hg']
      let x : Spec (V.toScheme.residueField v) := IsLocalRing.closedPoint _
      simp only [← Category.assoc]
      refine (comp_eq_comp_iff_of_section hσ hτ _ x).mpr ?_
      have hx : (V.toScheme.fromSpecResidueField v ≫ V.ι) x = s := by
        rw [Hom.comp_apply, Scheme.fromSpecResidueField_apply, Scheme.Opens.ι_apply]
      exact ((congrArg σ hx).trans hs).trans (congrArg τ hx).symm
  have hV : V.ι ≫ σ = V.ι ≫ τ := by rw [← hf', ← hg', hfg]
  exact ext_of_isDominant_of_isSeparated p (hσ.trans hτ.symm) V.ι hV

end AlgebraicGeometry.Scheme.Hom
