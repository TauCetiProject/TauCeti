/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import Mathlib.AlgebraicGeometry.Gluing
import TauCeti.AlgebraicGeometry.Cover.Open
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.CategoryTheory.Thin
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import TauCeti.Topology.Sets.OpenCover

/-!
# Morphisms to projective space defined by sections of a line bundle

A family of global sections whose nonvanishing loci cover a scheme defines a morphism to
polynomial projective space. On the nonvanishing locus of one section, the coordinates are
the ratios of the other sections to that section.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Theorem 7.1.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

noncomputable section

universe u v

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

section Ratios

variable {X : Scheme.{u}} (L : InvertibleSheaf X) {I : Type v}
  (s : I → Γ(L.obj, ⊤))

/-- The restriction of a global section to the locus where `s i` generates. -/
def sectionOnNonvanishing (i j : I) : Γ(L.obj, L.obj.nonvanishingLocus (s i)) :=
  L.obj.presheaf.map (L.obj.nonvanishingLocus (s i)).leTop.op (s j)

/-- The section on the nonvanishing locus is the presheaf restriction of the global section. -/
theorem sectionOnNonvanishing_def (i j : I) :
    L.sectionOnNonvanishing s i j =
      L.obj.presheaf.map (L.obj.nonvanishingLocus (s i)).leTop.op (s j) := (rfl)

private theorem le_nonvanishing_sectionOnNonvanishing (i : I) :
    L.obj.nonvanishingLocus (s i) ≤
      L.obj.nonvanishingLocus (L.sectionOnNonvanishing s i i) := by
  rw [sectionOnNonvanishing, Scheme.Modules.nonvanishingLocus_map]
  exact le_inf le_rfl le_rfl

/-- The coefficient of `s j` in the basis `s i` over its nonvanishing locus. -/
def sectionRatio (i j : I) : Γ(X, L.obj.nonvanishingLocus (s i)) :=
  Classical.choose (Scheme.Modules.surjective_smul_of_le_nonvanishingLocus
    (L.le_nonvanishing_sectionOnNonvanishing s i) (L.sectionOnNonvanishing s i j))

/-- Multiplication by the coefficient recovers the restricted section. -/
theorem sectionRatio_smul (i j : I) :
    L.sectionRatio s i j • L.sectionOnNonvanishing s i i = L.sectionOnNonvanishing s i j :=
  Classical.choose_spec (Scheme.Modules.surjective_smul_of_le_nonvanishingLocus
    (L.le_nonvanishing_sectionOnNonvanishing s i) (L.sectionOnNonvanishing s i j))

/-- The coefficient equation commutes with restriction. -/
theorem map_sectionRatio_smul {U : X.Opens} (i j : I)
    (hU : U ≤ L.obj.nonvanishingLocus (s i)) :
    X.presheaf.map (homOfLE hU).op (L.sectionRatio s i j) •
        L.obj.presheaf.map U.leTop.op (s i) =
      L.obj.presheaf.map U.leTop.op (s j) := by
  have h := congrArg (L.obj.presheaf.map (homOfLE hU).op) (L.sectionRatio_smul s i j)
  simpa only [sectionOnNonvanishing, Scheme.Modules.map_smul,
    ← Functor.map_comp_apply, ← op_comp, Subsingleton.elim
      (homOfLE hU ≫ (L.obj.nonvanishingLocus (s i)).leTop) U.leTop] using h

/-- On any open inside the nonvanishing locus of the basis section, the restricted ratio
is the unique coefficient expressing the restriction of the other section in that basis. -/
theorem eq_map_sectionRatio_iff {U : X.Opens} (i j : I)
    (hU : U ≤ L.obj.nonvanishingLocus (s i)) (a : Γ(X, U)) :
    a = X.presheaf.map (homOfLE hU).op (L.sectionRatio s i j) ↔
      a • L.obj.presheaf.map U.leTop.op (s i) = L.obj.presheaf.map U.leTop.op (s j) := by
  have hgen : U ≤ L.obj.nonvanishingLocus (L.obj.presheaf.map U.leTop.op (s i)) := by
    rw [Scheme.Modules.nonvanishingLocus_map]
    exact le_inf le_rfl hU
  refine ⟨fun h ↦ h ▸ L.map_sectionRatio_smul s i j hU, fun h ↦ ?_⟩
  exact Scheme.Modules.injective_smul_of_le_nonvanishingLocus hgen
    (h.trans (L.map_sectionRatio_smul s i j hU).symm)

/-- The section ratio is the unique scalar expressing the restricted section in the chart basis. -/
theorem eq_sectionRatio_iff (i j : I) (a : Γ(X, L.obj.nonvanishingLocus (s i))) :
    a = L.sectionRatio s i j ↔
      a • L.sectionOnNonvanishing s i i = L.sectionOnNonvanishing s i j := by
  simpa only [CategoryTheory.Functor.map_apply_eq_self, sectionOnNonvanishing] using
    L.eq_map_sectionRatio_iff s i j le_rfl a

/-- A section has coefficient one in its own basis. -/
@[simp]
theorem sectionRatio_self (i : I) : L.sectionRatio s i i = 1 :=
  ((L.eq_sectionRatio_iff s i i 1).2 (one_smul _ _)).symm

/-- The coefficient of a section in its own basis is a unit. -/
theorem isUnit_sectionRatio_self (i : I) : IsUnit (L.sectionRatio s i i) :=
  (L.sectionRatio_self s i).symm ▸ isUnit_one

/-- Coordinate ratios satisfy their multiplicative cocycle equation wherever both bases exist. -/
theorem sectionRatio_mul_sectionRatio {U : X.Opens} (i j k : I)
    (hi : U ≤ L.obj.nonvanishingLocus (s i))
    (hj : U ≤ L.obj.nonvanishingLocus (s j)) :
    X.presheaf.map (homOfLE hj).op (L.sectionRatio s j i) *
        X.presheaf.map (homOfLE hi).op (L.sectionRatio s i k) =
      X.presheaf.map (homOfLE hj).op (L.sectionRatio s j k) := by
  apply (L.eq_map_sectionRatio_iff s j k hj _).2
  rw [mul_comm, mul_smul, L.map_sectionRatio_smul s j i hj,
    L.map_sectionRatio_smul s i k hi]

/-- Where the sections `s i` and `s j` both generate, their vectors of coordinate ratios differ by a
unit, also after applying a ring homomorphism `ψ`. -/
theorem exists_units_smul_map_sectionRatio {U : X.Opens} (i j : I)
    (hi : U ≤ L.obj.nonvanishingLocus (s i)) (hj : U ≤ L.obj.nonvanishingLocus (s j))
    {A : Type*} [CommRing A] (ψ : Γ(X, U) →+* A) :
    ∃ v : Aˣ, (fun k ↦ ψ (X.presheaf.map (homOfLE hj).op (L.sectionRatio s j k))) =
      v • fun k ↦ ψ (X.presheaf.map (homOfLE hi).op (L.sectionRatio s i k)) := by
  have hmul (k : I) := (map_mul ψ _ _).symm.trans
    (congrArg ψ (L.sectionRatio_mul_sectionRatio s i j k hi hj))
  have hu := IsUnit.of_mul_eq_one _ ((hmul j).trans (by simp))
  refine ⟨hu.unit, funext fun k ↦ ?_⟩
  rw [Pi.smul_apply, Units.smul_def, smul_eq_mul, hu.unit_spec, hmul k]

/-- The basic open of a coordinate ratio is the intersection of the two nonvanishing loci. -/
theorem basicOpen_sectionRatio (i j : I) :
    X.basicOpen (L.sectionRatio s i j) =
      L.obj.nonvanishingLocus (s i) ⊓ L.obj.nonvanishingLocus (s j) := by
  have h := congrArg L.obj.nonvanishingLocus (L.sectionRatio_smul s i j)
  rw [Scheme.Modules.nonvanishingLocus_smul, sectionOnNonvanishing,
    Scheme.Modules.nonvanishingLocus_map, sectionOnNonvanishing,
    Scheme.Modules.nonvanishingLocus_map] at h
  have hle := X.basicOpen_le (L.sectionRatio s i j)
  simpa only [inf_idem, inf_eq_left.mpr hle] using h

end Ratios

section Morphism

variable {X : Scheme.{u}} (L : InvertibleSheaf X) {I : Type u}
  (s : I → Γ(L.obj, ⊤))

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] (c : R →+* Γ(X, ⊤))

/-- Evaluation at the ratios in a nonvanishing chart, with coefficients pulled back from `R`. -/
def coordinateRingHom (i : I) :
    MvPolynomial I R →+* Γ((L.obj.nonvanishingLocus (s i)).toScheme, ⊤) :=
  MvPolynomial.eval₂Hom
    ((L.obj.nonvanishingLocus (s i)).topIso.inv.hom.comp
      ((X.presheaf.map (homOfLE le_top).op).hom.comp c))
    (fun j ↦ (L.obj.nonvanishingLocus (s i)).topIso.inv (L.sectionRatio s i j))

/-- The coordinate homomorphism evaluates polynomials at the ratios and restricted coefficients. -/
theorem coordinateRingHom_def (i : I) :
    L.coordinateRingHom s c i = MvPolynomial.eval₂Hom
      ((L.obj.nonvanishingLocus (s i)).topIso.inv.hom.comp
        ((X.presheaf.map (homOfLE le_top).op).hom.comp c))
      (fun j ↦ (L.obj.nonvanishingLocus (s i)).topIso.inv (L.sectionRatio s i j)) := (rfl)

/-- A coordinate evaluates to its section ratio. -/
@[simp]
theorem coordinateRingHom_X (i j : I) :
    L.coordinateRingHom s c i (MvPolynomial.X j) =
      (L.obj.nonvanishingLocus (s i)).topIso.inv (L.sectionRatio s i j) := by
  simp [coordinateRingHom]

/-- The coordinate defining the chart evaluates to one. -/
theorem coordinateRingHom_X_self (i : I) :
    L.coordinateRingHom s c i (MvPolynomial.X i) = 1 := by
  simp only [L.coordinateRingHom_X, L.sectionRatio_self, map_one]

/-- The coordinate defining the chart becomes a unit under evaluation. -/
theorem isUnit_coordinateRingHom_X (i : I) :
    IsUnit (L.coordinateRingHom s c i (MvPolynomial.X i)) :=
  (L.coordinateRingHom_X_self s c i).symm ▸ isUnit_one

/-- A constant evaluates to the restricted coefficient. -/
@[simp]
theorem coordinateRingHom_C (i : I) (r : R) :
    L.coordinateRingHom s c i (MvPolynomial.C r) =
      (L.obj.nonvanishingLocus (s i)).topIso.inv
        (X.presheaf.map (homOfLE le_top).op (c r)) := by
  simp [coordinateRingHom]

/-- On a chart whose coordinate homomorphism is surjective, every function is a polynomial in the
section ratios, with coefficients pulled back from `R`. -/
theorem exists_eq_eval₂_sectionRatio {j : I}
    (hj : Function.Surjective (L.coordinateRingHom s c j))
    (f : Γ(X, L.obj.nonvanishingLocus (s j))) :
    ∃ P : MvPolynomial I R,
      f = P.eval₂ ((X.presheaf.map (homOfLE le_top).op).hom.comp c) (L.sectionRatio s j) := by
  obtain ⟨P, hP⟩ := hj ((L.obj.nonvanishingLocus (s j)).topIso.inv f)
  refine ⟨P, ?_⟩
  have := congrArg (L.obj.nonvanishingLocus (s j)).topIso.hom hP
  rw [Iso.inv_hom_id_apply] at this
  rw [← this, coordinateRingHom_def, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.hom_eval₂ P _ (L.obj.nonvanishingLocus (s j)).topIso.hom.hom]
  congr 1
  · ext a
    simp only [RingHom.comp_apply]
    exact Iso.inv_hom_id_apply _ _
  · funext l
    exact Iso.inv_hom_id_apply _ _

/-- The irrelevant ideal generates the unit ideal under evaluation at the section ratios,
so the coordinates have no common zero on the chart. -/
theorem map_irrelevant_coordinateRingHom_eq_top (i : I) :
    (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule I R)).toIdeal.map
        (L.coordinateRingHom s c i) = ⊤ := by
  rw [MvPolynomial.irrelevant_eq_span_X, Ideal.map_span, ← Set.range_comp]
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩)
    (L.isUnit_coordinateRingHom_X s c i)

/-- The morphism to projective space on a chart is defined by its ratios. -/
def localProjectiveMap (i : I) :
    (L.obj.nonvanishingLocus (s i)).toScheme ⟶
      Proj (MvPolynomial.homogeneousSubmodule I R) :=
  Proj.fromOfGlobalSections _ (L.coordinateRingHom s c i)
    (L.map_irrelevant_coordinateRingHom_eq_top s c i)

/-- In a nonvanishing chart the projective map factors through the normalized affine chart. -/
theorem localProjectiveMap_eq (i : I) :
    L.localProjectiveMap s c i =
      (L.obj.nonvanishingLocus (s i)).toScheme.toSpecΓ ≫
        Spec.map (CommRingCat.ofHom
          (HomogeneousLocalization.Away.lift (MvPolynomial.homogeneousSubmodule I R)
            (L.coordinateRingHom s c i) (L.isUnit_coordinateRingHom_X s c i))) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule I R) (MvPolynomial.X i)
          (MvPolynomial.X_mem_homogeneousSubmodule i) one_pos :=
  Proj.fromOfGlobalSections_eq_toSpecΓ_awayLift _ _ _ _ _

/-- Pullback of a fraction in the normalized chart is evaluation at the section ratios. -/
theorem localProjectiveMap_appLE_awayToSection (i : I)
    (h : ⊤ ≤ L.localProjectiveMap s c i ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule I R) (MvPolynomial.X i))
    (a : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule I R)
      (MvPolynomial.X i)) :
    (L.localProjectiveMap s c i).appLE
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule I R) (MvPolynomial.X i)) ⊤ h
        (Proj.awayToSection (MvPolynomial.homogeneousSubmodule I R) (MvPolynomial.X i) a) =
      HomogeneousLocalization.Away.lift (MvPolynomial.homogeneousSubmodule I R)
        (L.coordinateRingHom s c i) (L.isUnit_coordinateRingHom_X s c i) a := by
  let e := (L.localProjectiveMap_eq s c i).trans (Category.assoc _ _ _).symm
  rw [Scheme.Hom.congr_appLE _ e _ _ h (e ▸ h),
    Proj.comp_awayι_appLE_awayToSection]
  let φ := CommRingCat.ofHom (HomogeneousLocalization.Away.lift
    (MvPolynomial.homogeneousSubmodule I R) (L.coordinateRingHom s c i)
      (f := MvPolynomial.X i) (L.isUnit_coordinateRingHom_X s c i))
  let U := (L.obj.nonvanishingLocus (s i)).toScheme
  have hφ : (Scheme.ΓSpecIso _).inv ≫
      (U.toSpecΓ ≫ Spec.map φ).appTop = φ := by
    rw [Scheme.Hom.comp_appTop]
    simp [Scheme.toSpecΓ_appTop]
  exact congrArg (fun f : CommRingCat.of
      (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule I R)
        (MvPolynomial.X i)) ⟶ Γ((L.obj.nonvanishingLocus (s i)).toScheme, ⊤) ↦ f a) hφ

/-- Restricting a chart's coordinate homomorphism evaluates at the restricted section ratios. -/
theorem coordinateRingHom_restrict {U : X.Opens} (i : I)
    (hU : U ≤ L.obj.nonvanishingLocus (s i)) :
    (X.homOfLE hU).appTop.hom.comp (L.coordinateRingHom s c i) =
      MvPolynomial.eval₂Hom
        (U.topIso.inv.hom.comp ((X.presheaf.map U.leTop.op).hom.comp c))
        (fun k ↦ U.topIso.inv (X.presheaf.map (homOfLE hU).op (L.sectionRatio s i k))) := by
  rw [coordinateRingHom, MvPolynomial.comp_eval₂Hom]
  congr 1
  · ext r
    simp only [RingHom.comp_apply, Scheme.homOfLE_appTop_topIso_inv,
      ← Functor.map_comp_apply, ← op_comp,
      Subsingleton.elim
        (homOfLE hU ≫ homOfLE (le_top : L.obj.nonvanishingLocus (s i) ≤ ⊤)) U.leTop]
  · funext k
    exact Scheme.homOfLE_appTop_topIso_inv _ _

/-- Projective maps defined in two nonvanishing charts agree on their overlap. -/
theorem localProjectiveMap_compat (i j : I) :
    X.homOfLE (inf_le_left : L.obj.nonvanishingLocus (s i) ⊓
        L.obj.nonvanishingLocus (s j) ≤ L.obj.nonvanishingLocus (s i)) ≫
        L.localProjectiveMap s c i =
      X.homOfLE (inf_le_right : L.obj.nonvanishingLocus (s i) ⊓
        L.obj.nonvanishingLocus (s j) ≤ L.obj.nonvanishingLocus (s j)) ≫
        L.localProjectiveMap s c j := by
  let U := L.obj.nonvanishingLocus (s i) ⊓ L.obj.nonvanishingLocus (s j)
  let p : U.toScheme ⟶ (L.obj.nonvanishingLocus (s i)).toScheme := X.homOfLE inf_le_left
  let q : U.toScheme ⟶ (L.obj.nonvanishingLocus (s j)).toScheme := X.homOfLE inf_le_right
  let a : I → Γ(U.toScheme, ⊤) := fun k ↦
    U.topIso.inv (X.presheaf.map (homOfLE inf_le_left).op (L.sectionRatio s i k))
  let b : I → Γ(U.toScheme, ⊤) := fun k ↦
    U.topIso.inv (X.presheaf.map (homOfLE inf_le_right).op (L.sectionRatio s j k))
  obtain ⟨v, hb⟩ : ∃ v : Γ(U.toScheme, ⊤)ˣ, b = v • a :=
    L.exists_units_smul_map_sectionRatio s i j inf_le_left inf_le_right U.topIso.inv.hom
  let d : R →+* Γ(U.toScheme, ⊤) :=
    U.topIso.inv.hom.comp ((X.presheaf.map U.leTop.op).hom.comp c)
  have hp : p.appTop.hom.comp (L.coordinateRingHom s c i) = MvPolynomial.eval₂Hom d a :=
    L.coordinateRingHom_restrict s c i inf_le_left
  have hq : q.appTop.hom.comp (L.coordinateRingHom s c j) = MvPolynomial.eval₂Hom d b :=
    L.coordinateRingHom_restrict s c j inf_le_right
  rw [localProjectiveMap, localProjectiveMap,
    Proj.fromOfGlobalSections_naturality, Proj.fromOfGlobalSections_naturality]
  have heval (n : ℕ) (f : MvPolynomial I R)
      (hf : f ∈ MvPolynomial.homogeneousSubmodule I R n) :
      MvPolynomial.eval₂Hom d b f = v ^ n * MvPolynomial.eval₂Hom d a f := by
    rw [hb]
    exact ((MvPolynomial.mem_homogeneousSubmodule n f).mp hf).eval₂_const_mul d a _
  symm
  exact TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling
    (MvPolynomial.homogeneousSubmodule I R) _ _ v
    (fun n f hf ↦ by rw [hp, hq]; exact heval n f hf) _

variable (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)

/-- A family of sections generating a line bundle defines a morphism to projective space. -/
def projectiveMap : X ⟶ Proj (MvPolynomial.homogeneousSubmodule I R) :=
  (X.openCoverOfIsOpenCover _ (IsOpenCover.mk hcover)).glueMorphisms
    (L.localProjectiveMap s c)
    (Scheme.openCoverOfIsOpenCover_fst_comp_eq_snd_comp _ _ (L.localProjectiveMap_compat s c))

/-- The morphism to projective space restricts to the map defined by ratios in each chart. -/
@[reassoc (attr := simp)]
theorem ι_projectiveMap (i : I) :
    (L.obj.nonvanishingLocus (s i)).ι ≫ L.projectiveMap s c hcover =
      L.localProjectiveMap s c i :=
  Scheme.Cover.ι_glueMorphisms (X.openCoverOfIsOpenCover _ (IsOpenCover.mk hcover)) _ _ i

/-- The inverse image of a coordinate open is the nonvanishing locus of that section. -/
@[simp]
theorem projectiveMap_preimage_basicOpen (j : I) :
    L.projectiveMap s c hcover ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule I R) (MvPolynomial.X j) =
      L.obj.nonvanishingLocus (s j) := by
  have hlocal (i : I) : L.obj.nonvanishingLocus (s i) ⊓
        (L.projectiveMap s c hcover ⁻¹ᵁ
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule I R) (MvPolynomial.X j)) =
      L.obj.nonvanishingLocus (s i) ⊓ L.obj.nonvanishingLocus (s j) := by
    rw [Scheme.Opens.inf_preimage_eq_ι_image, L.ι_projectiveMap, localProjectiveMap,
      Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ one_pos
        (MvPolynomial.X_mem_homogeneousSubmodule j)]
    simp only [coordinateRingHom, MvPolynomial.eval₂Hom_X']
    rw [Scheme.Opens.ι_image_basicOpen_topIso_inv, L.basicOpen_sectionRatio]
  exact (IsOpenCover.mk hcover).eq_of_forall_inf_eq hlocal

/-- On each nonvanishing locus, pullback evaluates a localized projective coordinate at
the ratios defining the map. -/
theorem projectiveMap_appLE_awayToSection (i : I)
    (a : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule I R)
      (MvPolynomial.X i)) :
    (L.projectiveMap s c hcover).appLE
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule I R) (MvPolynomial.X i))
        (L.obj.nonvanishingLocus (s i)) (L.projectiveMap_preimage_basicOpen s c hcover i).ge
        (Proj.awayToSection (MvPolynomial.homogeneousSubmodule I R) (MvPolynomial.X i) a) =
      (L.obj.nonvanishingLocus (s i)).topIso.hom
        (HomogeneousLocalization.Away.lift (MvPolynomial.homogeneousSubmodule I R)
          (L.coordinateRingHom s c i) (L.isUnit_coordinateRingHom_X s c i) a) := by
  let U := L.obj.nonvanishingLocus (s i)
  have hU : ⊤ ≤ U.ι ⁻¹ᵁ U := by simp
  have hcomp := Scheme.Hom.appLE_comp_appLE U.ι (L.projectiveMap s c hcover)
    (Proj.basicOpen (MvPolynomial.homogeneousSubmodule I R) (MvPolynomial.X i))
    U ⊤ (L.projectiveMap_preimage_basicOpen s c hcover i).ge hU
  have hι : U.ι.appLE U ⊤ hU = U.topIso.inv := by
    simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr 1
  rw [hι] at hcomp
  apply (ConcreteCategory.bijective_of_isIso U.topIso.inv).injective
  rw [Iso.hom_inv_id_apply]
  -- The affine chart comparison identifies ambient sections with sections on the open subscheme.
  change ((L.projectiveMap s c hcover).appLE _ U _ ≫ U.topIso.inv)
      (Proj.awayToSection _ _ a) = _
  have hlocal : ⊤ ≤ L.localProjectiveMap s c i ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule I R) (MvPolynomial.X i) := by
    rw [← L.ι_projectiveMap s c hcover i, Scheme.Hom.comp_preimage,
      L.projectiveMap_preimage_basicOpen]
    simp
  rw [hcomp, Scheme.Hom.congr_appLE _ (L.ι_projectiveMap s c hcover i) _ _ _ hlocal,
    L.localProjectiveMap_appLE_awayToSection]

/-- Pulling back the ratio `Xⱼ / Xᵢ` recovers the ratio of the corresponding sections. -/
@[simp]
theorem projectiveMap_appLE_awayXRatio (i j : I) :
    (L.projectiveMap s c hcover).appLE
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule I R) (MvPolynomial.X i))
        (L.obj.nonvanishingLocus (s i)) (L.projectiveMap_preimage_basicOpen s c hcover i).ge
        (Proj.awayToSection (MvPolynomial.homogeneousSubmodule I R) (MvPolynomial.X i)
          (TauCeti.MvPolynomial.awayXRatio i j)) = L.sectionRatio s i j := by
  rw [L.projectiveMap_appLE_awayToSection]
  have h := DFunLike.congr_fun
    (RingHom.lift_comp_aeval_awayXRatio (L.coordinateRingHom s c i) i
      (L.coordinateRingHom_X_self s c i))
    (MvPolynomial.X j)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
    L.coordinateRingHom_X] at h
  rw [h, Iso.inv_hom_id_apply]

/-- **The chart homomorphism through the projective map.** The homomorphism from the polynomial ring
to the functions on the nonvanishing locus `U` of `s i` that evaluates at the section ratios is a
surjection onto the functions on the standard chart `D₊(X i)`, followed by pull-back along the
projective map to `Γ(X, U)`, and by the isomorphism of `Γ(X, U)` with the global functions on
`U`. -/
theorem exists_surjective_coordinateRingHom_eq_comp (i : I) :
    ∃ σ : MvPolynomial I R →+* Γ(Proj (MvPolynomial.homogeneousSubmodule I R),
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule I R) (MvPolynomial.X i)),
      Function.Surjective σ ∧
        L.coordinateRingHom s c i = ((L.obj.nonvanishingLocus (s i)).topIso.inv.hom.comp
          ((L.projectiveMap s c hcover).appLE _ (L.obj.nonvanishingLocus (s i))
            (L.projectiveMap_preimage_basicOpen s c hcover i).ge).hom).comp σ := by
  let A := MvPolynomial.homogeneousSubmodule I R
  -- The chart is generated by the ratios of the coordinates.
  have hratio : Function.Surjective
      (MvPolynomial.aeval (R := R) (TauCeti.MvPolynomial.awayXRatio (R := R) i)) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval,
      TauCeti.MvPolynomial.adjoin_range_awayXRatio]
  have hsection : Function.Surjective (Proj.awayToSection A (MvPolynomial.X i)).hom := by
    simpa only [Proj.basicOpenIsoAway_hom] using
      (ConcreteCategory.bijective_of_isIso (Proj.basicOpenIsoAway A (MvPolynomial.X i)
        (MvPolynomial.X_mem_homogeneousSubmodule i) one_pos).hom).surjective
  refine ⟨(Proj.awayToSection A (MvPolynomial.X i)).hom.comp
    (MvPolynomial.aeval (R := R) (TauCeti.MvPolynomial.awayXRatio (R := R) i)).toRingHom,
    hsection.comp hratio, RingHom.ext fun p ↦ ?_⟩
  have h := congrArg (L.obj.nonvanishingLocus (s i)).topIso.inv
    (L.projectiveMap_appLE_awayToSection s c hcover i
      (MvPolynomial.aeval (TauCeti.MvPolynomial.awayXRatio (R := R) i) p))
  rw [Iso.hom_inv_id_apply] at h
  exact (DFunLike.congr_fun (RingHom.lift_comp_aeval_awayXRatio (L.coordinateRingHom s c i) i
    (L.coordinateRingHom_X_self s c i)) p).symm.trans h.symm

/-- A pulled back homogeneous coordinate ratio converts its denominator section into its
numerator section. -/
theorem projectiveMap_app_awayToSection_smul (i j : I) :
    (L.projectiveMap s c hcover).app
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule I R) (MvPolynomial.X i))
        (Proj.awayToSection (MvPolynomial.homogeneousSubmodule I R) (MvPolynomial.X i)
          (TauCeti.MvPolynomial.awayXRatio i j)) •
        L.obj.presheaf.map (homOfLE (le_top :
          L.projectiveMap s c hcover ⁻¹ᵁ Proj.basicOpen
            (MvPolynomial.homogeneousSubmodule I R) (MvPolynomial.X i) ≤ ⊤)).op (s i) =
      L.obj.presheaf.map (homOfLE (le_top :
        L.projectiveMap s c hcover ⁻¹ᵁ Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule I R) (MvPolynomial.X i) ≤ ⊤)).op (s j) := by
  let e := L.projectiveMap_preimage_basicOpen s c hcover i
  apply (ConcreteCategory.bijective_of_isIso (L.obj.presheaf.map (eqToHom e.symm).op)).injective
  rw [Scheme.Modules.map_smul]
  have hscalar := L.projectiveMap_appLE_awayXRatio s c hcover i j
  -- Restriction along the equality of opens is the map used by `appLE`.
  change X.presheaf.map (eqToHom e.symm).op
      ((L.projectiveMap s c hcover).app _ (Proj.awayToSection _ _
        (TauCeti.MvPolynomial.awayXRatio i j))) = _ at hscalar
  rw [hscalar]
  simpa only [sectionOnNonvanishing, ← Functor.map_comp_apply, ← op_comp, Subsingleton.elim
      (eqToHom e.symm ≫ homOfLE le_top)
      (L.obj.nonvanishingLocus (s i)).leTop] using
    L.sectionRatio_smul s i j

/-- The projective map has the supplied coefficient morphism as its structure morphism. -/
@[reassoc (attr := simp)]
theorem projectiveMap_toSpecCoeff :
    L.projectiveMap s c hcover ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule I R) =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c) := by
  refine (X.openCoverOfIsOpenCover _ (IsOpenCover.mk hcover)).hom_ext _ _ ?_
  -- The cover inclusions are the inclusions of the nonvanishing loci.
  change ∀ i : I, (L.obj.nonvanishingLocus (s i)).ι ≫ _ =
    (L.obj.nonvanishingLocus (s i)).ι ≫ _
  intro i
  rw [L.ι_projectiveMap_assoc, localProjectiveMap, Proj.fromOfGlobalSections_toSpecCoeff,
    Scheme.toSpecΓ_naturality_assoc]
  simp only [← Spec.map_comp, coordinateRingHom, MvPolynomial.algebraMap_eq]
  congr 2
  ext r
  simp only [RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    MvPolynomial.eval₂Hom_C]
  simp only [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_inv]
  exact X.presheaf.map_map_apply _ _ _ (c r)

/-- With the coefficient map induced by a morphism `f : X ⟶ Spec R`, the projective map lies
over `f`. -/
theorem projectiveMap_appTop_toSpecCoeff (f : X ⟶ Spec (.of R)) :
    L.projectiveMap s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hcover ≫
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule I R) = f := by
  simp [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]

end Morphism

end TauCeti.AlgebraicGeometry.InvertibleSheaf
