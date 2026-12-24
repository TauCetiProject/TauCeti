/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.LinearEquation
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.UniversalProperty
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# Coordinate points of projective space

The coordinate hyperplanes other than a chosen one cut out a section of the structural
morphism over the coefficient ring. We compute its ideal sheaf by this intersection.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

open TauCeti.AlgebraicGeometry

variable {J : Type u}

private theorem nonvanishingLocus_indicator (S : Scheme.{u}) [DecidableEq J] (i j : J) :
    (𝟙_ (InvertibleSheaf S)).obj.nonvanishingLocus
      ((Pi.single i (1 : Γ(S, ⊤)) : J → Γ(S, ⊤)) j) = if j = i then ⊤ else ⊥ := by
  -- ObjectProperty.tensorUnit_obj identifies the unit bundle with the structure sheaf.
  rw [Pi.single_apply]
  by_cases h : j = i
  · erw [ite_eq_left h, ite_eq_left h]
    exact (Scheme.Modules.nonvanishingLocus_unit (1 : Γ(S, ⊤))).trans
      (S.basicOpen_of_isUnit isUnit_one)
  · erw [ite_eq_right h, ite_eq_right h]
    exact Scheme.Modules.nonvanishingLocus_zero _

/-- The indicator sections of the unit bundle cover the base. -/
theorem iSup_nonvanishingLocus_indicator_eq_top (S : Scheme.{u}) [DecidableEq J] (i : J) :
    ⨆ j, (𝟙_ (InvertibleSheaf S)).obj.nonvanishingLocus
      ((Pi.single i (1 : Γ(S, ⊤)) : J → Γ(S, ⊤)) j) = ⊤ := by
  let s : J → Γ((𝟙_ (InvertibleSheaf S)).obj, ⊤) := Pi.single i (1 : Γ(S, ⊤))
  refine top_unique (le_trans ?_ (le_iSup (fun j ↦
    (𝟙_ (InvertibleSheaf S)).obj.nonvanishingLocus (s j)) i))
  exact ((nonvanishingLocus_indicator S i i).trans (ite_eq_left rfl)).ge

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Proj

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.InvertibleSheaf

attribute [local instance] MvPolynomial.gradedAlgebra
variable {J R : Type u} [CommRing R]
local notation "𝒜" => MvPolynomial.homogeneousSubmodule J R
local notation "T" => Proj.twistingSheaf 𝒜 1
local notation "C" => Proj.polynomialCoordinateSection (R := R) (I := J) ⊤

-- ObjectProperty.tensorUnit_obj identifies the underlying module of the unit bundle
-- with the structure sheaf, so its sections are functions.
private theorem eq_single (i : J) [DecidableEq J] (g : X ⟶ Proj 𝒜)
    (hg : ∀ j ≠ i, (zeroIdealSheaf ⟨T, inferInstance⟩ (C j)).comap g = ⊥)
    (c : R →+* Γ(X, ⊤))
    (h : g ≫ Proj.toSpecCoeff 𝒜 = X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c)) :
    ∃ hc, g = (𝟙_ (InvertibleSheaf X)).projectiveMap
      (Pi.single i (1 : Γ(X, ⊤))) c hc := by
  let L : InvertibleSheaf X := (pullback g).obj ⟨T, inferInstance⟩
  -- The module underlying L is the module pullback by definition. Keeping the same
  -- representation avoids transporting the dependent family of sections.
  let s : J → Γ(L.obj, ⊤) := fun j ↦ g.pullbackSectionsLE T ⊤ ⊤ g.preimage_top.ge (C j)
  have hz (j : J) (hj : j ≠ i) : s j = 0 := by
    have hj' := hg j hj
    rw [← zeroIdealSheaf_pullbackSections] at hj'
    unfold s
    rw [Scheme.Hom.pullbackSectionsLE_top]
    exact (L.zeroIdealSheaf_eq_bot_iff _).mp hj'
  have hi : L.obj.nonvanishingLocus (s i) = ⊤ := by
    -- The same unfolding lets the identity iso act on the family s without a cast.
    have ht := L.iSup_nonvanishingLocus_eq_top_of_pullback s g (Iso.refl _) (fun _ ↦ rfl)
    apply top_unique
    refine ht.ge.trans (iSup_le fun j ↦ ?_)
    by_cases hj : j = i
    · exact hj ▸ le_rfl
    · rw [hz j hj, Scheme.Modules.nonvanishingLocus_zero]
      exact bot_le
  let := Scheme.Modules.isIso_unitHomEquivTop_symm_of_nonvanishingLocus_eq_top hi
  let a := asIso (L.obj.unitHomEquivTop.symm (s i))
  let e : (𝟙_ (InvertibleSheaf X)).obj ≅ L.obj :=
    eqToIso (ObjectProperty.tensorUnit_obj (SheafOfModules.isInvertible X)) ≪≫ a
  -- Here e.inv takes sections to functions, so the value at i is 1 in Γ(X, ⊤).
  have he (j : J) : e.inv.app ⊤ (s j) = (Pi.single i (1 : Γ(X, ⊤)) : J → Γ(X, ⊤)) j := by
    rw [Pi.single_apply]
    split
    · next hj =>
        subst j
        have h1 : L.obj.unitHomEquivTop a.hom = s i :=
          L.obj.unitHomEquivTop.apply_symm_apply (s i)
        rw [Scheme.Modules.unitHomEquivTop_apply] at h1
        rw [← h1]
        -- tensorUnit_obj is rfl, so the eqToIso factor in e.inv acts as the identity.
        exact a.modules_hom_inv_id_app_apply ⊤ _
    · next hj => exact (congrArg (e.inv.app ⊤) (hz j hj)).trans (map_zero _)
  -- Here e.symm has the module pullback as domain by the same unfolding of L.
  exact ⟨_, (𝟙_ (InvertibleSheaf X)).eq_projectiveMap_of_pullback _ c g h e.symm he⟩

/-- The section of projective space with coordinate `i` equal to one and all others zero. -/
noncomputable def coordinatePoint (i : J) : Spec (.of R) ⟶ Proj 𝒜 := by
  classical
  let S := Spec (.of R)
  exact (𝟙_ (InvertibleSheaf S)).projectiveMap
    (Pi.single i (1 : Γ(S, ⊤)))
    ((Scheme.ΓSpecIso (.of R)).inv ≫ Scheme.Hom.appTop (𝟙 S)).hom
    (Scheme.iSup_nonvanishingLocus_indicator_eq_top S i)

/-- The coordinate point is the projective map of the indicator sections. -/
theorem coordinatePoint_def [dec : DecidableEq J] (i : J) :
    coordinatePoint (R := R) i = (𝟙_ (InvertibleSheaf (Spec (.of R)))).projectiveMap
      (Pi.single i (1 : Γ(Spec (.of R), ⊤)))
      ((Scheme.ΓSpecIso (.of R)).inv ≫ Scheme.Hom.appTop (𝟙 (Spec (.of R)))).hom
      (Scheme.iSup_nonvanishingLocus_indicator_eq_top _ i) := by
  rw [Subsingleton.elim dec (Classical.typeDecidableEq J)]
  rfl

/-- The coordinate point is a section of the structure morphism to the coefficient scheme. -/
@[reassoc (attr := simp)]
theorem coordinatePoint_toSpecCoeff (i : J) :
    coordinatePoint (R := R) i ≫ Proj.toSpecCoeff 𝒜 = 𝟙 _ := by
  classical
  rw [coordinatePoint_def]
  exact projectiveMap_appTop_toSpecCoeff _ _ _ (𝟙 _)

instance (i : J) : IsClosedImmersion (coordinatePoint (R := R) i) :=
  (coordinatePoint (R := R) i).isClosedImmersion_of_comp_eq_id (coordinatePoint_toSpecCoeff i)

/-- The coordinate point belongs to its own standard chart. -/
@[simp] theorem coordinatePoint_preimage_basicOpen_self (i : J) :
    coordinatePoint (R := R) i ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X i) = ⊤ := by
  classical
  -- By tensorUnit_obj the indicator in the structure sheaf is a section of the unit bundle.
  erw [coordinatePoint_def, projectiveMap_preimage_basicOpen]
  exact (Scheme.nonvanishingLocus_indicator _ i i).trans (ite_eq_left rfl)

/-- The coordinate point misses every other standard chart. -/
@[simp] theorem coordinatePoint_preimage_basicOpen_of_ne {i j : J} (hj : j ≠ i) :
    coordinatePoint (R := R) i ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X j) = ⊥ := by
  classical
  -- By tensorUnit_obj the indicator in the structure sheaf is a section of the unit bundle.
  erw [coordinatePoint_def, projectiveMap_preimage_basicOpen]
  exact (Scheme.nonvanishingLocus_indicator _ i j).trans (ite_eq_right hj)

/-- The pullback of the hyperplane of the distinguished coordinate is empty. -/
@[simp]
theorem comap_zeroIdealSheaf_coordinatePoint_self (i : J) :
    (zeroIdealSheaf ⟨T, inferInstance⟩ (C i)).comap (coordinatePoint (R := R) i) = ⊤ := by
  classical
  -- tensorUnit_obj identifies the coordinate sections with the structure-sheaf indicators.
  erw [coordinatePoint_def, comap_zeroIdealSheaf_projectiveMap_coordinate,
    ← Scheme.IdealSheafData.support_eq_bot_iff]
  apply bot_unique
  intro x hx
  exact ((notMem_support_zeroIdealSheaf_iff _ _ x).mpr
    -- Use tensorUnit_obj again to read the section as the indicator of i.
    (by erw [Scheme.nonvanishingLocus_indicator, ite_eq_left rfl]; exact Set.mem_univ _) hx).elim

/-- Every other coordinate vanishes at the coordinate point. -/
@[simp]
theorem comap_zeroIdealSheaf_coordinatePoint_of_ne {i j : J} (hj : j ≠ i) :
    (zeroIdealSheaf ⟨T, inferInstance⟩ (C j)).comap (coordinatePoint (R := R) i) = ⊥ := by
  classical
  -- tensorUnit_obj identifies the coordinate sections with the structure-sheaf indicators.
  erw [coordinatePoint_def, comap_zeroIdealSheaf_projectiveMap_coordinate,
    zeroIdealSheaf_eq_bot_iff]
  exact Pi.single_eq_of_ne hj _

private theorem le_ker_coordinatePoint (i j : J) (hj : j ≠ i) :
    zeroIdealSheaf ⟨T, inferInstance⟩ (C j) ≤ (coordinatePoint (R := R) i).ker :=
  (Scheme.IdealSheafData.le_ker_iff_comap_eq_bot _ _).mpr
    (comap_zeroIdealSheaf_coordinatePoint_of_ne hj)

/-- A morphism with all coordinates except `i` vanishing factors through the coordinate
point via its structure morphism to the base. -/
theorem eq_comp_coordinatePoint (i : J) (g : X ⟶ Proj 𝒜)
    (hg : ∀ j ≠ i, (zeroIdealSheaf ⟨T, inferInstance⟩ (C j)).comap g = ⊥) :
    g = (g ≫ Proj.toSpecCoeff 𝒜) ≫ coordinatePoint i := by
  classical
  let σ := coordinatePoint (R := R) i
  let b := g ≫ Proj.toSpecCoeff 𝒜
  let H (j : J) := zeroIdealSheaf ⟨T, inferInstance⟩ (C j)
  have hb (j : J) (hj : j ≠ i) : (H j).comap (b ≫ σ) = ⊥ :=
    ((H j).le_ker_iff_comap_eq_bot _).mp ((le_ker_coordinatePoint i j hj).trans (b.le_ker_comp σ))
  let d := ((Scheme.ΓSpecIso (.of R)).inv ≫ b.appTop).hom
  have hd : b = X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom d) :=
    (Scheme.toSpecΓ_SpecMap_eq_iff.mpr (CommRingCat.ofHom_hom _)).symm
  obtain ⟨_, h₁⟩ := eq_single i g hg d hd
  obtain ⟨_, h₂⟩ := eq_single i (b ≫ σ) hb d
    (by unfold σ; rw [Category.assoc, coordinatePoint_toSpecCoeff, Category.comp_id]; exact hd)
  exact h₁.trans h₂.symm

/-- Vanishing of the other coordinates characterizes factorization through the point. -/
theorem comap_zeroIdealSheaf_eq_bot_iff_eq_comp_coordinatePoint (i : J) (g : X ⟶ Proj 𝒜) :
    (∀ j ≠ i, (zeroIdealSheaf ⟨T, inferInstance⟩ (C j)).comap g = ⊥) ↔
      g = (g ≫ Proj.toSpecCoeff 𝒜) ≫ coordinatePoint i := by
  refine ⟨eq_comp_coordinatePoint i g, fun he j hj ↦ ?_⟩
  rw [he, ← Scheme.IdealSheafData.le_ker_iff_comap_eq_bot]
  exact (le_ker_coordinatePoint i j hj).trans ((g ≫ Proj.toSpecCoeff 𝒜).le_ker_comp _)

/-- All other coordinate hyperplanes cut out the coordinate point scheme-theoretically. -/
theorem ker_coordinatePoint (i : J) :
    (coordinatePoint (R := R) i).ker =
      ⨆ j : {j // j ≠ i}, zeroIdealSheaf ⟨T, inferInstance⟩ (C j.val) := by
  let H (j : J) := zeroIdealSheaf ⟨T, inferInstance⟩ (C j)
  let I := ⨆ j : {j // j ≠ i}, H j.val
  refine le_antisymm ?_ (iSup_le fun j ↦ le_ker_coordinatePoint i j.val j.property)
  let g := I.subschemeι
  let b := g ≫ Proj.toSpecCoeff 𝒜
  have hg (j : J) (hj : j ≠ i) : (H j).comap g = ⊥ := by
    rw [← Scheme.IdealSheafData.le_ker_iff_comap_eq_bot, show g.ker = I from I.ker_subschemeι]
    exact le_iSup (fun j : {j // j ≠ i} ↦ H j.val) ⟨j, hj⟩
  have he := (eq_comp_coordinatePoint i g hg).symm
  exact (b.le_ker_comp _).trans_eq ((congrArg Scheme.Hom.ker he).trans I.ker_subschemeι)

/-- The first coordinate cuts out the point `[0:1]` on the projective line. -/
theorem ker_coordinatePoint_one :
    let A := MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 2)) R
    (coordinatePoint (R := R) (ULift.up 1 : ULift.{u} (Fin 2))).ker =
      zeroIdealSheaf ⟨Proj.twistingSheaf A 1, inferInstance⟩
        (Proj.polynomialCoordinateSection ⊤ ⟨0⟩) := by
  intro A
  rw [ker_coordinatePoint]
  apply le_antisymm
  · refine iSup_le fun ⟨⟨j⟩, hj⟩ ↦ ?_
    fin_cases j
    · exact le_rfl
    · exact (hj rfl).elim
  · exact le_iSup_of_le ⟨⟨0⟩, by decide⟩ le_rfl

end AlgebraicGeometry.Proj
