/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Fiber.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Embedding
import Mathlib.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Projective maps over the fibrewise generation locus

When the section nonvanishing loci cover the preimage of a base open, the restricted
section family gives a projective map whose coordinate opens pull back to the corresponding
nonvanishing loci. This applies in particular to any open in the fibrewise generation locus.
For a proper morphism and a family whose nonvanishing opens are affine over the
base, the restricted source is projective over the ring of functions on an affine open.
At each point of the locus, a finite subfamily generates on an affine neighbourhood.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def restrictedSections {X S : Scheme.{u}} {ι : Type*}
    (L : InvertibleSheaf X) (σ : ι → Γ(L.obj, ⊤)) (f : X ⟶ S) (U : S.Opens) :
    ι → Γ(((pullback (f ⁻¹ᵁ U).ι).obj L).obj, ⊤) :=
  fun i ↦ (f ⁻¹ᵁ U).ι.pullbackSectionsLE L.obj ⊤ ⊤ (f ⁻¹ᵁ U).ι.preimage_top.ge (σ i)

/-- A section cover of the preimage of a base open gives a projective map with the
restricted structure map and the prescribed nonvanishing preimages. -/
theorem exists_projectiveMap_of_preimage_le_iSup_nonvanishingLocus
    {X S : Scheme.{u}} {ι : Type u} (L : InvertibleSheaf X) (σ : ι → Γ(L.obj, ⊤))
    (f : X ⟶ S) {U : S.Opens}
    (hgen : f ⁻¹ᵁ U ≤ ⨆ i, L.obj.nonvanishingLocus (σ i)) :
    let A := Γ(U.toScheme, ⊤)
    ∃ g : (f ⁻¹ᵁ U).toScheme ⟶ Proj (MvPolynomial.homogeneousSubmodule ι A),
      g ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule ι A) =
        (f ∣_ U) ≫ U.toScheme.toSpecΓ ∧
      ∀ i, g ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι A)
        (MvPolynomial.X i) = (f ⁻¹ᵁ U).ι ⁻¹ᵁ L.obj.nonvanishingLocus (σ i) := by
  let j := (f ⁻¹ᵁ U).ι
  let L' := (pullback j).obj L
  let σ' := restrictedSections L σ f U
  have hcover : (⨆ i, L'.obj.nonvanishingLocus (σ' i)) = ⊤ :=
    L.obj.iSup_nonvanishingLocus_pullbackSectionsLE_eq_top_of_preimage_le_iSup σ f hgen
  let p := (f ∣_ U) ≫ U.toScheme.toSpecΓ
  let c := ((Scheme.ΓSpecIso Γ(U.toScheme, ⊤)).inv ≫ p.appTop).hom
  refine ⟨L'.projectiveMap σ' c hcover, L'.projectiveMap_appTop_toSpecCoeff σ' hcover p, ?_⟩
  intro i
  rw [L'.projectiveMap_preimage_basicOpen]
  exact j.nonvanishingLocus_pullbackSectionsLE_top (σ i)

/-- On an open in the fibrewise generation locus, the section family gives a projective
map with the restricted structure map and the prescribed nonvanishing preimages. -/
theorem exists_projectiveMap_of_le_fiberSectionGenerationLocus
    {X S : Scheme.{u}} {ι : Type u} (L : InvertibleSheaf X) (σ : ι → Γ(L.obj, ⊤))
    (f : X ⟶ S) [UniversallyClosed f] {U : S.Opens}
    (hgen : U ≤ L.obj.fiberSectionGenerationLocus σ f) :
    let A := Γ(U.toScheme, ⊤)
    ∃ g : (f ⁻¹ᵁ U).toScheme ⟶ Proj (MvPolynomial.homogeneousSubmodule ι A),
      g ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule ι A) =
        (f ∣_ U) ≫ U.toScheme.toSpecΓ ∧
      ∀ i, g ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι A)
        (MvPolynomial.X i) = (f ⁻¹ᵁ U).ι ⁻¹ᵁ L.obj.nonvanishingLocus (σ i) :=
  L.exists_projectiveMap_of_preimage_le_iSup_nonvanishingLocus σ f
    ((L.obj.le_fiberSectionGenerationLocus_iff σ f U).mp hgen)

/-- If the sections generate on the fibre over `s`, some finite subfamily indexed by `t`
generates over an affine neighbourhood `U` of `s`. It gives a map from the preimage of `U`
to `Proj` of the polynomial ring in variables indexed by `t` over `Γ(U.toScheme, ⊤)`.
Composing with the coefficient projection gives `(f ∣_ U) ≫ U.toScheme.toSpecΓ`. Each
coordinate open pulls back to the restriction of the corresponding nonvanishing locus. -/
theorem exists_projectiveMap_of_mem_fiberSectionGenerationLocus
    {X S : Scheme.{u}} {ι : Type u} (L : InvertibleSheaf X) (σ : ι → Γ(L.obj, ⊤))
    (f : X ⟶ S) [UniversallyClosed f]
    {s : S} (hs : s ∈ L.obj.fiberSectionGenerationLocus σ f) :
    ∃ (t : Finset ι) (U : S.Opens), IsAffineOpen U ∧ s ∈ U ∧
      U ≤ L.obj.fiberSectionGenerationLocus (fun i : t ↦ σ i) f ∧
      let A := Γ(U.toScheme, ⊤)
      ∃ g : (f ⁻¹ᵁ U).toScheme ⟶ Proj (MvPolynomial.homogeneousSubmodule t A),
        g ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule t A) =
          (f ∣_ U) ≫ U.toScheme.toSpecΓ ∧
        ∀ i : t, g ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule t A)
          (MvPolynomial.X i) = (f ⁻¹ᵁ U).ι ⁻¹ᵁ L.obj.nonvanishingLocus (σ i) := by
  obtain ⟨t, U, hU, hsU, hgen⟩ := L.obj.exists_isAffineOpen_le_fiberSectionGenerationLocus σ f hs
  exact ⟨t, U, hU, hsU, hgen,
    L.exists_projectiveMap_of_le_fiberSectionGenerationLocus (fun i : t ↦ σ i) f hgen⟩

/-- On an affine open `U` in the fibrewise generation locus, properness and nonvanishing
opens affine over the base give projectivity over the ring of functions `Γ(U.toScheme, ⊤)`.
The structure map is `(f ∣_ U) ≫ U.toScheme.toSpecΓ`. -/
theorem isProjectiveOver_of_le_fiberSectionGenerationLocus
    {X S : Scheme.{u}} {ι : Type*} (L : InvertibleSheaf X)
    (σ : ι → Γ(L.obj, ⊤)) (f : X ⟶ S) [IsProper f]
    (ha : ∀ i, IsAffineHom ((L.obj.nonvanishingLocus (σ i)).ι ≫ f))
    {U : S.Opens} (hU : IsAffineOpen U) (hgen : U ≤ L.obj.fiberSectionGenerationLocus σ f) :
    letI : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(U.toScheme, ⊤))) :=
      ⟨(f ∣_ U) ≫ U.toScheme.toSpecΓ⟩
    (f ⁻¹ᵁ U).toScheme.IsProjectiveOver Γ(U.toScheme, ⊤) := by
  have : IsAffine U.toScheme := hU
  let j := (f ⁻¹ᵁ U).ι
  let L' := (pullback j).obj L
  let σ' := restrictedSections L σ f U
  have hcover : (⨆ i, L'.obj.nonvanishingLocus (σ' i)) = ⊤ :=
    L.obj.iSup_nonvanishingLocus_pullbackSectionsLE_eq_top_of_le_fiberSectionGenerationLocus
      σ f hgen
  let _ : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(U.toScheme, ⊤))) :=
    ⟨(f ∣_ U) ≫ U.toScheme.toSpecΓ⟩
  have : IsProper ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(U.toScheme, ⊤))) :=
    inferInstanceAs (IsProper ((f ∣_ U) ≫ U.toScheme.toSpecΓ))
  refine L'.isProjectiveOver_of_isAffineOpen (Subtype.val : Set.range σ' → _)
    ?_ ((iSup_range' L'.obj.nonvanishingLocus σ').trans hcover)
  rintro ⟨_, i, rfl⟩
  let V := L.obj.nonvanishingLocus (σ i)
  have : IsAffineHom (V.ι ≫ f) := ha i
  have hV : IsAffineOpen ((V.ι ≫ f) ⁻¹ᵁ U) := hU.preimage _
  rw [Scheme.Hom.comp_preimage, Scheme.Opens.isAffineOpen_ι_preimage_iff, inf_comm] at hV
  have hpre : L'.obj.nonvanishingLocus (σ' i) = j ⁻¹ᵁ V :=
    j.nonvanishingLocus_pullbackSectionsLE_top (σ i)
  rw [hpre]
  exact (Scheme.Opens.isAffineOpen_ι_preimage_iff (f ⁻¹ᵁ U) V).2 hV

/-- A proper morphism is projective over some affine neighbourhood of a fibre covered by
nonvanishing opens that are affine over the base. -/
theorem exists_isProjectiveOver_of_mem_fiberSectionGenerationLocus
    {X S : Scheme.{u}} {ι : Type*} (L : InvertibleSheaf X) (σ : ι → Γ(L.obj, ⊤))
    (f : X ⟶ S) [IsProper f]
    (ha : ∀ i, IsAffineHom ((L.obj.nonvanishingLocus (σ i)).ι ≫ f))
    {s : S} (hs : s ∈ L.obj.fiberSectionGenerationLocus σ f) :
    ∃ (U : S.Opens), IsAffineOpen U ∧ s ∈ U ∧
      letI : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(U.toScheme, ⊤))) :=
        ⟨(f ∣_ U) ≫ U.toScheme.toSpecΓ⟩
      (f ⁻¹ᵁ U).toScheme.IsProjectiveOver Γ(U.toScheme, ⊤) := by
  obtain ⟨U, hU, hsU, hgen⟩ := exists_isAffineOpen_mem_and_subset hs
  exact ⟨U, hU, hsU, L.isProjectiveOver_of_le_fiberSectionGenerationLocus σ f ha hU hgen⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf
