/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.TwistingSheaf
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.UniversalProperty
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-!
# Pulling back linear equations under a projective map

The zero ideal of a linear form pulls back to that of its evaluation on the sections.
In particular the coordinate hyperplanes other than a chosen one cut out a section
of the structural morphism over the coefficient ring.
A base-point-free pair of sections defines a morphism to the projective line.
Its scheme-theoretic fibre over the second coordinate section of the base
is the zero scheme of the first member of the pair.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} (L : InvertibleSheaf X) {J R : Type u} [CommRing R]
  (s : J → Γ(L.obj, ⊤)) (c : R →+* Γ(X, ⊤))
  (hc : ⨆ j, L.obj.nonvanishingLocus (s j) = ⊤)

local notation "𝒜" => MvPolynomial.homogeneousSubmodule J R

/-- The scheme cut out by a linear form pulls back to the zero scheme of the
corresponding linear combination of the defining sections. -/
theorem comap_zeroIdealSheaf_projectiveMap (p : 𝒜 1) :
    (zeroIdealSheaf ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩
      (Proj.toTwistingSheaf 𝒜 (n := (1 : ℤ)) (j := 1) rfl ⊤ p)).comap
        (L.projectiveMap s c hc) = L.zeroIdealSheaf (L.evalProjectiveLinearForm s c p) := by
  let T : InvertibleSheaf (Proj 𝒜) := ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩
  let g := L.projectiveMap s c hc
  rw [L.evalProjectiveLinearForm_apply s c hc, Scheme.Hom.pullbackSectionsLE_top,
    ← zeroIdealSheaf_pullbackSections]
  -- The bundled pullback unfolds to the module pullback in the domain of the iso.
  -- Rewriting the domain alone would also require transporting its dependent section.
  exact (zeroIdealSheaf_hom_app ((pullback g).obj T)
    (L.projectiveMapPullbackTwistingSheafIso s c hc) _).symm

/-- The coordinate hyperplane pulls back to the zero scheme of the indexed section. -/
@[simp]
theorem comap_zeroIdealSheaf_projectiveMap_coordinate (i : J) :
    (zeroIdealSheaf ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩
      (Proj.polynomialCoordinateSection ⊤ i)).comap (L.projectiveMap s c hc) =
      L.zeroIdealSheaf (s i) := by
  rw [Proj.polynomialCoordinateSection_def]
  simpa only [evalProjectiveLinearForm_X] using L.comap_zeroIdealSheaf_projectiveMap s c hc
    ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule _⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf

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
      (fun j ↦ if j = i then (1 : Γ(X, ⊤)) else 0) c hc := by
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
  have he (j : J) : e.inv.app ⊤ (s j) = if j = i then (1 : Γ(X, ⊤)) else 0 := by
    split
    · next hj =>
        subst j
        have h1 : L.obj.unitHomEquivTop a.hom = s i :=
          L.obj.unitHomEquivTop.apply_symm_apply (s i)
        rw [Scheme.Modules.unitHomEquivTop_apply] at h1
        rw [← h1]
        exact a.modules_hom_inv_id_app_apply ⊤ _
    · next hj => exact (congrArg (e.inv.app ⊤) (hz j hj)).trans (map_zero _)
  -- Here e.symm has the module pullback as domain by the same unfolding of L.
  exact ⟨_, (𝟙_ (InvertibleSheaf X)).eq_projectiveMap_of_pullback _ c g h e.symm he⟩

/-- The section of projective space with coordinate `i` equal to one and all others zero. -/
noncomputable def coordinatePoint (i : J) : Spec (.of R) ⟶ Proj 𝒜 := by
  classical
  let S := Spec (.of R)
  -- The unit bundle has underlying structure sheaf, with global sections Γ(S, ⊤).
  let L := 𝟙_ (InvertibleSheaf S)
  let s : J → Γ(L.obj, ⊤) := fun j ↦ if j = i then (1 : Γ(S, ⊤)) else 0
  have hc : ⨆ j, L.obj.nonvanishingLocus (s j) = ⊤ := by
    refine top_unique (le_trans ?_ (le_iSup (fun j ↦ L.obj.nonvanishingLocus (s j)) i))
    have hi : s i = (1 : Γ(S, ⊤)) := ite_eq_left rfl
    rw [hi]
    exact ((Scheme.Modules.nonvanishingLocus_unit (1 : Γ(S, ⊤))).trans
      (S.basicOpen_of_isUnit isUnit_one)).ge
  let c := ((Scheme.ΓSpecIso (.of R)).inv ≫ Scheme.Hom.appTop (𝟙 S)).hom
  exact L.projectiveMap s c hc

@[reassoc (attr := simp)]
theorem coordinatePoint_toSpecCoeff (i : J) :
    coordinatePoint (R := R) i ≫ Proj.toSpecCoeff 𝒜 = 𝟙 _ := by
  unfold coordinatePoint
  exact projectiveMap_appTop_toSpecCoeff _ _ _ (𝟙 _)

private theorem le_ker_coordinatePoint (i j : J) (hj : j ≠ i) :
    zeroIdealSheaf ⟨T, inferInstance⟩ (C j) ≤ (coordinatePoint (R := R) i).ker := by
  rw [Scheme.IdealSheafData.le_ker_iff_comap_eq_bot]
  unfold coordinatePoint
  rw [comap_zeroIdealSheaf_projectiveMap_coordinate, zeroIdealSheaf_eq_bot_iff]
  exact ite_eq_right hj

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

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} (L : InvertibleSheaf X)

/-- The pencil `[u:z]` has the zero scheme of `u` as its fibre over `[0:1]`. -/
theorem exists_projectiveMap_of_sup_eq_top (u z : Γ(L.obj, ⊤))
    (hz : L.obj.nonvanishingLocus u ⊔ L.obj.nonvanishingLocus z = ⊤)
    {R : Type u} [CommRing R] (f : X ⟶ Spec (.of R)) :
    let s : ULift.{u} (Fin 2) → Γ(L.obj, ⊤) := fun j ↦ ![u, z] j.down
    ∃ hc : ⨆ j, L.obj.nonvanishingLocus (s j) = ⊤,
      L.projectiveMap s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hc ≫
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 2)) R) = f ∧
      (Proj.coordinatePoint (R := R) (ULift.up 1 : ULift.{u} (Fin 2))).ker.comap
        (L.projectiveMap s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hc) =
          L.zeroIdealSheaf u := by
  intro s
  have hc : ⨆ j, L.obj.nonvanishingLocus (s j) = ⊤ := by
    refine top_unique (hz.ge.trans (sup_le ?_ ?_))
    · exact le_iSup (fun j ↦ L.obj.nonvanishingLocus (s j)) (ULift.up 0)
    · exact le_iSup (fun j ↦ L.obj.nonvanishingLocus (s j)) (ULift.up 1)
  refine ⟨hc, L.projectiveMap_appTop_toSpecCoeff s hc f, ?_⟩
  rw [Proj.ker_coordinatePoint_one, comap_zeroIdealSheaf_projectiveMap_coordinate]
  rfl

end TauCeti.AlgebraicGeometry.InvertibleSheaf
