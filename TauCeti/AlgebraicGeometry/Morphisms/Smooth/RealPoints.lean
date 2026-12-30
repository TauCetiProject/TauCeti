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
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import TauCeti.AlgebraicGeometry.Scheme.Regular.Locus
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.RingTheory.Localization.FormallyReal
import TauCeti.RingTheory.RegularLocalRing.FormallyReal

/-!
# Smooth real points from orderings of the function field

Over a real closed field, an ordering of the function field of an integral scheme locally of
finite type yields a rational point in any nonempty open subset of its smooth locus. One can
also prescribe finitely many strict positivity conditions at this point, using functions
positive at the chosen ordering. Conversely, a point of the smooth locus valued in a
formally real field gives a formally real function field, via the regular local ring at that point.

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
  let := f.sectionsAlgebra U
  let : Algebra R X.functionField :=
    ((X.germToFunctionField U).hom.comp (algebraMap R Γ(X, U))).toAlgebra
  let x : Γ(X, U) →ₐ[R] X.functionField :=
    { (X.germToFunctionField U).hom with commutes' := fun _ ↦ rfl }
  have : Algebra.FiniteType R Γ(X, U) := by
    rw [← RingHom.finiteType_algebraMap, f.algebraMap_sections U]
    exact f.finiteType_ΓSpecIso_inv_comp_appLE hU
  obtain ⟨y, hy⟩ := P.exists_algHom_pos x a ha
  let s := Spec.map (CommRingCat.ofHom y.toRingHom) ≫ hU.fromSpec
  refine ⟨s, ?_, ?_, fun i ↦ ?_⟩
  · rw [Category.assoc, f.fromSpec_toSpec hU]
    exact Spec.map_algHom_comp_map_algebraMap_self y
  · exact hU.range_fromSpec.subset ⟨_, rfl⟩
  · rw [sectionValue_specMap_comp_fromSpec]
    exact hy i

/-- A finite family of rational functions positive at an ordering can be realized by a
rational section through the smooth locus in any nonempty open. The functions extend to units
on a common affine neighbourhood and take strictly positive values at the chosen section. -/
theorem exists_section_mem_smoothLocus_pos (P : TauCeti.OrderingSpace X.functionField)
    {V : X.Opens} (hV : Nonempty V) {ι : Type*} [Finite ι] (b : ι → X.functionField)
    (hb : ∀ i, b i ∈ P.cone ∧ b i ≠ 0) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U), U ≤ V ⊓ f.smoothLocus ∧
      ∃ (_ : Nonempty U) (a : ι → Γ(X, U)) (s : Spec (.of R) ⟶ X),
        s ≫ f = 𝟙 _ ∧ s default ∈ U ∧
        ∀ i, X.germToFunctionField U (a i) = b i ∧ IsUnit (a i) ∧
          0 < s.sectionValue (a i) := by
  let : Nonempty V := hV
  have : Nonempty (V ⊓ f.smoothLocus : X.Opens) :=
    ⟨⟨genericPoint X, TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V,
      f.genericPoint_mem_smoothLocus_of_perfectField⟩⟩
  obtain ⟨U, hU, hne, hUV, a, ha⟩ :=
    X.exists_isAffineOpen_isUnit_germ_eq (V ⊓ f.smoothLocus) b (fun i ↦ (hb i).2)
  obtain ⟨s, hs, hsU, hpos⟩ := f.exists_section_pos_of_isAffineOpen hU P a
    (fun i ↦ by rw [(ha i).1]; exact hb i)
  exact ⟨U, hU, hUV, hne, a, s, hs, hsU, fun i ↦ ⟨(ha i).1, (ha i).2, hpos i⟩⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The images of rational sections through the smooth locus are Zariski dense if the function
field is formally real. -/
theorem denseRange_sections_mem_smoothLocus_of_isSemireal_functionField
    (h : IsSemireal X.functionField) :
    DenseRange fun s : {s : Spec (.of R) ⟶ X // s ≫ f = 𝟙 _ ∧
      s default ∈ f.smoothLocus} ↦ s.val default := by
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := R)
  obtain ⟨P⟩ := TauCeti.OrderingSpace.nonempty_iff_isSemireal.mpr h
  refine dense_iff_inter_open.mpr fun V hV hne ↦ ?_
  obtain ⟨U, _, hUV, _, _, s, hs, hsU, _⟩ :=
    f.exists_section_mem_smoothLocus_pos P (V := ⟨V, hV⟩) (Set.nonempty_coe_sort.mpr hne)
      (isEmptyElim : Empty → X.functionField) (fun i ↦ i.elim)
  exact ⟨s default, (hUV hsU).1, ⟨⟨s, hs, (hUV hsU).2⟩, rfl⟩⟩

end ArtinLang

/-- An integral scheme over a field has a formally real function field if there is a point
in its smooth locus valued in a formally real field. -/
theorem isSemireal_functionField_of_mem_smoothLocus {R K : Type u} [Field R] [Field K]
    [IsSemireal K] {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of R))
    [LocallyOfFinitePresentation f] (s : Spec (.of K) ⟶ X)
    (hs : s default ∈ f.smoothLocus) : IsSemireal X.functionField := by
  let x := s default
  have : IsRegularLocalRing (X.presheaf.stalk x) :=
    mem_regularLocus.mp (f.mem_regularLocus_of_mem_smoothLocus hs
      (mem_regularLocus.mpr (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_Spec _ _)))
  have : IsSemireal (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    .of_ringHom ((s.residueFieldMap default ≫ (Spec.residueFieldIsoOfField default).hom).hom)
  exact isFormallyReal_iff_isSemireal.mp <|
    (IsFractionRing.isFormallyReal_iff (X.presheaf.stalk x) X.functionField).mp
      (TauCeti.IsRegularLocalRing.isFormallyReal_of_residueField (X.presheaf.stalk x))

variable {R : Type u} [Field R] [IsRealClosed R]
  {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of R)) [LocallyOfFiniteType f]

/-- Over a real closed field, the function field is formally real exactly when
the scheme has a rational section through the smooth locus. -/
theorem isSemireal_functionField_iff_exists_section_mem_smoothLocus :
    IsSemireal X.functionField ↔
      ∃ s : Spec (.of R) ⟶ X, s ≫ f = 𝟙 _ ∧ s default ∈ f.smoothLocus := by
  refine ⟨fun h ↦ ?_, fun ⟨s, _, hs⟩ ↦ f.isSemireal_functionField_of_mem_smoothLocus s hs⟩
  obtain ⟨⟨s, hs⟩⟩ := (f.denseRange_sections_mem_smoothLocus_of_isSemireal_functionField h).nonempty
  exact ⟨s, hs⟩

/-- Over a real closed field, rational sections are Zariski dense exactly when the function
field is formally real. -/
theorem isSemireal_functionField_iff_denseRange_sections :
    IsSemireal X.functionField ↔
      DenseRange fun s : {s : Spec (.of R) ⟶ X // s ≫ f = 𝟙 _} ↦ s.val default := by
  refine ⟨fun h ↦ (f.denseRange_sections_mem_smoothLocus_of_isSemireal_functionField h).mono ?_,
    fun hd ↦ ?_⟩
  · rintro _ ⟨⟨s, hs, _⟩, rfl⟩
    exact ⟨⟨s, hs⟩, rfl⟩
  · obtain ⟨s, hs⟩ := hd.exists_mem_open f.smoothLocus.isOpen
      ⟨_, f.genericPoint_mem_smoothLocus_of_perfectField⟩
    exact f.isSemireal_functionField_of_mem_smoothLocus s.val hs

end AlgebraicGeometry.Scheme.Hom
