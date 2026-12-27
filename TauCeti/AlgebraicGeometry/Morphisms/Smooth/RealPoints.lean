/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Scheme.SectionValue
public import TauCeti.Geometry.RealAlgebraic.ArtinLang
import TauCeti.Algebra.Ring.Semireal
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.RingTheory.Localization.FormallyReal
import TauCeti.RingTheory.RegularLocalRing.FormallyReal

/-!
# Smooth real points from orderings of the function field

Over a real closed field, an ordering of the function field of an integral scheme locally of
finite type yields a rational point in any nonempty open subset of its smooth locus. One can
also prescribe finitely many strict positivity conditions at this point, using functions
positive at the chosen ordering. Conversely, a smooth rational point over a formally real
field gives a formally real function field, via the regular local ring at that point.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, §4.1.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

section ArtinLang

variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of R)) [LocallyOfFiniteType f]

/-- Artin–Lang on a nonempty affine open. Finitely many sections positive at an ordering of
the function field have positive values at a rational section through the affine open. -/
theorem exists_section_pos_of_isAffineOpen {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (P : TauCeti.OrderingSpace X.functionField) {ι : Type*} [Finite ι] (a : ι → Γ(X, U))
    (ha : ∀ i, X.germToFunctionField U (a i) ∈ P.cone ∧
      X.germToFunctionField U (a i) ≠ 0) :
    ∃ s : Spec (.of R) ⟶ X, s ≫ f = 𝟙 _ ∧ s default ∈ U ∧
      ∀ i, 0 < s.sectionValue (a i) := by
  let c : R →+* Γ(X, U) :=
    (f.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom
  let : Algebra R Γ(X, U) := c.toAlgebra
  let : Algebra R X.functionField := ((X.germToFunctionField U).hom.comp c).toAlgebra
  let x : Γ(X, U) →ₐ[R] X.functionField :=
    { (X.germToFunctionField U).hom with commutes' := fun _ ↦ rfl }
  have : Algebra.FiniteType R Γ(X, U) := f.finiteType_ΓSpecIso_inv_comp_appLE hU
  obtain ⟨y, hy⟩ := P.exists_algHom_pos x a ha
  let s := Spec.map (CommRingCat.ofHom y.toRingHom) ≫ hU.fromSpec
  refine ⟨s, ?_, ?_, fun i ↦ ?_⟩
  · have hc : y.toRingHom.comp c = RingHom.id R := RingHom.ext y.commutes
    rw [Category.assoc, IsAffineOpen.fromSpec_comp_eq_SpecMap f hU, ← Spec.map_comp]
    have hcomp : ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U le_top) ≫
        CommRingCat.ofHom y.toRingHom = 𝟙 _ := by
      apply CommRingCat.hom_ext
      exact hc
    rw [hcomp, Spec.map_id]
  · exact hU.range_fromSpec.subset ⟨_, rfl⟩
  · rw [sectionValue_specMap_comp_fromSpec]
    exact hy i

/-- A finite family of rational functions positive at an ordering can be realized by a
smooth rational section in any nonempty open. The functions extend to units on a common
affine neighbourhood of the section, where their values are strictly positive. -/
theorem exists_smooth_section_pos (P : TauCeti.OrderingSpace X.functionField)
    {V : X.Opens} (hV : Nonempty V) {ι : Type*} [Finite ι] (b : ι → X.functionField)
    (hb : ∀ i, b i ∈ P.cone ∧ b i ≠ 0) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U), U ≤ V ⊓ f.smoothLocus ∧
      ∃ (_ : Nonempty U) (a : ι → Γ(X, U)) (s : Spec (.of R) ⟶ X),
        s ≫ f = 𝟙 _ ∧ s default ∈ U ∧
        ∀ i, X.germToFunctionField U (a i) = b i ∧ IsUnit (a i) ∧
          0 < s.sectionValue (a i) := by
  classical
  have hex (i : ι) : ∃ (W : X.Opens) (hW : Nonempty W) (a : Γ(X, W)),
      X.germToFunctionField W a = b i ∧ IsUnit a := by
    obtain ⟨W, _, a, hW, ha⟩ := exists_isUnit_germ_eq X (b i) (hb i).2
    exact ⟨W, hW, a, ha⟩
  choose W hW a ha using hex
  let := Fintype.ofFinite ι
  let T : X.Opens := (V ⊓ f.smoothLocus) ⊓ ⨅ i, W i
  have hη (U : X.Opens) (hU : Nonempty U) : genericPoint X ∈ U :=
    (genericPoint_spec X).mem_open_set_iff U.isOpen |>.mpr (by
      simpa only [Set.univ_inter] using Set.nonempty_coe_sort.mp hU)
  have hηT : genericPoint X ∈ T := by
    refine ⟨⟨hη V hV, f.genericPoint_mem_smoothLocus_of_perfectField⟩, ?_⟩
    rw [TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
    exact fun i ↦ hη (W i) (hW i)
  obtain ⟨U, hU, hηU, hUT⟩ := exists_isAffineOpen_mem_and_subset hηT
  let : Nonempty U := ⟨⟨_, hηU⟩⟩
  let j (i : ι) : U ⟶ W i := homOfLE (hUT.trans (inf_le_right.trans (iInf_le W i)))
  let aU (i : ι) : Γ(X, U) := X.presheaf.map (j i).op (a i)
  have hres (i : ι) : X.germToFunctionField U (aU i) = b i :=
    (X.presheaf.germ_res_apply (j i) _ hηU (a i)).trans (ha i).1
  obtain ⟨s, hs, hsU, hpos⟩ := f.exists_section_pos_of_isAffineOpen hU P aU
    (fun i ↦ by rw [hres]; exact hb i)
  exact ⟨U, hU, hUT.trans inf_le_left, inferInstance, aU, s, hs, hsU, fun i ↦
    ⟨hres i, (ha i).2.map (X.presheaf.map (j i).op).hom, hpos i⟩⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Smooth rational sections are Zariski dense if the function field is formally real. -/
theorem denseRange_smoothSections_of_isSemireal (h : IsSemireal X.functionField) :
    DenseRange fun s : {s : Spec (.of R) ⟶ X // s ≫ f = 𝟙 _ ∧
      s default ∈ f.smoothLocus} ↦ s.val default := by
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := R)
  obtain ⟨P⟩ := TauCeti.OrderingSpace.nonempty_iff_isSemireal.mpr h
  refine dense_iff_inter_open.mpr fun V hV hne ↦ ?_
  obtain ⟨U, _, hUV, _, _, s, hs, hsU, _⟩ :=
    f.exists_smooth_section_pos P (V := ⟨V, hV⟩) (Set.nonempty_coe_sort.mpr hne)
      (isEmptyElim : Empty → X.functionField) (fun i ↦ i.elim)
  exact ⟨s default, (hUV hsU).1, ⟨⟨s, hs, (hUV hsU).2⟩, rfl⟩⟩

end ArtinLang

/-- An integral scheme over a formally real field has a formally real function field if there is
a point valued in that field in the smooth locus. -/
theorem isSemireal_functionField_of_mem_smoothLocus {R : Type u} [Field R] [IsSemireal R]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of R)) [LocallyOfFinitePresentation f]
    (s : Spec (.of R) ⟶ X) (hs : s default ∈ f.smoothLocus) : IsSemireal X.functionField := by
  let x := s default
  let U := f.smoothLocus
  let y : U := ⟨x, hs⟩
  have : Smooth (U.ι ≫ f) := f.smooth_smoothLocus_ι_comp
  have : IsRegularLocalRing (X.presheaf.stalk x) :=
    (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_isOpenImmersion U.ι y).mpr
      (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (U.ι ≫ f) y)
  have : IsSemireal (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    .of_ringHom ((s.residueFieldMap default ≫ (Spec.residueFieldIsoOfField default).hom).hom)
  exact isFormallyReal_iff_isSemireal.mp <|
    (IsFractionRing.isFormallyReal_iff (X.presheaf.stalk x) X.functionField).mp
      (IsRegularLocalRing.isFormallyReal_of_residueField (X.presheaf.stalk x))

variable {R : Type u} [Field R] [IsRealClosed R]
  {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of R)) [LocallyOfFiniteType f]

/-- Over a real closed field, the function field is formally real exactly when
the scheme has a smooth rational section. -/
theorem isSemireal_functionField_iff_exists_smooth_section :
    IsSemireal X.functionField ↔
      ∃ s : Spec (.of R) ⟶ X, s ≫ f = 𝟙 _ ∧ s default ∈ f.smoothLocus := by
  refine ⟨fun h ↦ ?_, fun ⟨s, _, hs⟩ ↦ f.isSemireal_functionField_of_mem_smoothLocus s hs⟩
  obtain ⟨⟨s, hs⟩⟩ := (f.denseRange_smoothSections_of_isSemireal h).nonempty
  exact ⟨s, hs⟩

/-- Over a real closed field, rational sections are Zariski dense exactly when the function
field is formally real. -/
theorem isSemireal_functionField_iff_denseRange_sections :
    IsSemireal X.functionField ↔
      DenseRange fun s : {s : Spec (.of R) ⟶ X // s ≫ f = 𝟙 _} ↦ s.val default := by
  refine ⟨fun h ↦ (f.denseRange_smoothSections_of_isSemireal h).mono ?_, fun hd ↦ ?_⟩
  · rintro _ ⟨⟨s, hs, _⟩, rfl⟩
    exact ⟨⟨s, hs⟩, rfl⟩
  · obtain ⟨s, hs⟩ := hd.exists_mem_open f.smoothLocus.isOpen
      ⟨_, f.genericPoint_mem_smoothLocus_of_perfectField⟩
    exact f.isSemireal_functionField_of_mem_smoothLocus s.val hs

end AlgebraicGeometry.Scheme.Hom
