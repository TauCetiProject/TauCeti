/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import TauCeti.Algebra.Homology.TotallyAcyclic.Extension
public import TauCeti.Algebra.Homology.TotallyAcyclic.Stable.Equivalence
public import TauCeti.CategoryTheory.Exact.Resolution.Complete.Triangulated
public import TauCeti.CategoryTheory.Exact.Stable.Triangulated

/-!
# Triangulated equivalence by stable cycles

Taking degree-zero cycles identifies the homotopy category of totally acyclic complexes of
finite projectives with the stable category of finitely generated Gorenstein-projectives.
We compare the inverse with the complete-resolution functor for a Frobenius category.
This allows us to use Happel's triangles on the stable side while retaining the usual shifts
and mapping-cone triangles in the homotopy category of modules.

The main result is `TauCeti.TotallyAcyclicComplex.stableCyclesEquivalence_isTriangulated`.
The comparison uses `TauCeti.ExactStructure.IsFrobenius.stableToHomotopyCategory_isTriangulated`
and the transport of Happel's triangulation along an equivalence commuting with shifts.
For computations with a specified resolution, use `TauCeti.TotallyAcyclicComplex.inverseObjIso`
and `TauCeti.TotallyAcyclicComplex.inverse_map_comp_inverseObjIso_hom`.

Use the opposite ring for right modules. No noetherian hypothesis is needed.

## References

* R.-O. Buchweitz, *Maximal Cohen–Macaulay Modules and Tate Cohomology*, Section 4.
* D. Happel, *Triangulated Categories in the Representation Theory of Finite Dimensional
  Algebras*, Chapter I, Section 2.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v u

/-- A mapping cone of a map between totally acyclic complexes is totally acyclic. -/
theorem CochainComplex.IsTotallyAcyclic.mappingCone {A : Type u} [Ring A]
    {P Q : CochainComplex (ModuleCat.{v} A) ℤ} (hP : P.IsTotallyAcyclic)
    (hQ : Q.IsTotallyAcyclic) (f : P ⟶ Q) : (CochainComplex.mappingCone f).IsTotallyAcyclic :=
  of_degreewise_split (S := CochainComplex.mappingCone.triangleRotateShortComplex f)
    hQ (hP.shift 1) (CochainComplex.mappingCone.triangleRotateShortComplexSplitting f)

namespace TauCeti.TotallyAcyclicComplex

open ExactStructure

variable (A : Type u) [Ring A]

open ZeroObject in
/-- The zero complex is totally acyclic, giving zero objects both before and after
passing to homotopy classes. -/
instance : ObjectProperty.ContainsZero
    (fun P : CochainComplex (ModuleCat.{v} A) ℤ ↦ P.IsTotallyAcyclic) where
  exists_zero := by
    let Z : CochainComplex (ModuleCat.{v} A) ℤ := 0
    have hZ : IsZero Z := isZero_zero _
    have hX (i : ℤ) : IsZero (Z.X i) := (HomologicalComplex.eval _ _ i).map_isZero hZ
    refine ⟨Z, hZ, ?_, fun i ↦ (hX i).projective, HomologicalComplex.acyclic_of_isZero _ hZ, ?_⟩
    · intro i
      have := ModuleCat.subsingleton_of_isZero (hX i)
      infer_instance
    · intro i j k _ _ y
      have := ModuleCat.subsingleton_of_isZero (hX j)
      rw [Subsingleton.elim y 0]
      exact ⟨fun _ ↦ ⟨0, map_zero _⟩, fun _ ↦ map_zero _⟩

/-- The usual shift of complexes descends to homotopy classes. -/
instance : (homotopyIdeal.{v} A).rel.IsCompatibleWithShift ℤ where
  condition n _ _ f g h := by
    rw [MorphismIdeal.rel_iff, ← Functor.map_sub, shift_map_mem_homotopyIdeal_iff]
    exact (MorphismIdeal.rel_iff _).mp h

instance (n : ℤ) : (shiftFunctor (HomotopyCategory.{v} A) n).Additive := by
  have := Functor.additive_of_iso ((homotopyInclusion.{v} A).commShiftIso n).symm
  exact Functor.additive_of_comp_faithful _ (homotopyInclusion A)

variable [Small.{v} A]

local notation "hE" => GorensteinProjectiveModuleCat.exactStructure_isFrobenius (A := A)
local notation "K" => Functor.mapHomotopyCategory (ObjectProperty.ι (IsGorensteinProjective A))
  (ComplexShape.up ℤ)
local notation "Qₘ" => _root_.HomotopyCategory.quotient (ModuleCat A) (ComplexShape.up ℤ)
local notation "Qₚ" => _root_.HomotopyCategory.quotient (GorensteinProjectiveModuleCat A)
  (ComplexShape.up ℤ)

instance : (stableCyclesEquivalence.{v} A).functor.Additive := by
  rw [stableCyclesEquivalence, Functor.asEquivalence_functor]
  infer_instance

section Inverse

local notation "S" => ExactStructure.projectiveStableFunctor
  (GorensteinProjectiveModuleCat.exactStructure A)

variable {A} {P Q : TotallyAcyclicComplex.{v} A} {X Y : GorensteinProjectiveModuleCat.{v} A}

/-- Any complete resolution of `X` computes the inverse equivalence on its stable class. -/
def inverseObjIso (e : (cyclesFunctor A 0).obj P ≅ X) :
    (stableCyclesEquivalence A).inverse.obj ((S).obj X) ≅ (quotient A).obj P :=
  (stableCyclesEquivalence A).inverse.mapIso ((S).mapIso e.symm) ≪≫
    (stableCyclesEquivalence A).unitIso.symm.app ((quotient A).obj P)

/-- In the chosen resolutions the inverse on a stable morphism is the homotopy class
of the comparison map lifting a representative on degree-zero cycles. -/
@[reassoc]
theorem inverse_map_comp_inverseObjIso_hom (e : (cyclesFunctor A 0).obj P ≅ X)
    (e' : (cyclesFunctor A 0).obj Q ≅ Y) (g : X ⟶ Y) :
    (stableCyclesEquivalence A).inverse.map ((S).map g) ≫ (inverseObjIso e').hom =
      (inverseObjIso e).hom ≫ (quotient A).map (ObjectProperty.homMk
        (P.property.lift Q.property (e.hom ≫ g ≫ e'.inv).hom)) := by
  let f : P ⟶ Q := ObjectProperty.homMk
    (P.property.lift Q.property (e.hom ≫ g ≫ e'.inv).hom)
  have hf : (stableCyclesEquivalence A).functor.map ((quotient A).map f) =
      (S).map (e.hom ≫ g ≫ e'.inv) :=
    (stableCyclesFunctor_map_quotient_map A 0 f).trans
      ((S).congr_map (cyclesFunctor_map_lift A (e.hom ≫ g ≫ e'.inv)))
  have h := (stableCyclesEquivalence A).unitIso.inv.naturality ((quotient A).map f)
  rw [Functor.comp_map, hf, Functor.id_map] at h
  simp only [inverseObjIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom,
    Category.assoc]
  rw [← h]
  simp only [← Functor.map_comp_assoc, ← Functor.map_comp, Iso.inv_hom_id_assoc]

end Inverse

/-- Resolving the cycles of a totally acyclic complex recovers the original complex up to
homotopy. The comparison lifts the chosen identification of the degree-zero cycles. -/
private def resolutionIso (P : TotallyAcyclicComplex.{v} A) :
    (hE).completeResolutionFunctor.obj ((cyclesFunctor A 0).obj P) ≅
      (Qₚ).obj P.property.completeResolution.complex :=
  eqToIso ((hE).completeResolutionFunctor_obj _) ≪≫
    _root_.HomotopyCategory.isoOfHomotopyEquiv (CompleteResolution.homotopyEquiv
      _ P.property.completeResolution ((hE).completeResolutionIso ((cyclesFunctor A 0).obj P)))

private theorem resolutionIso_naturality {P Q : TotallyAcyclicComplex.{v} A}
    (g : (cyclesFunctor A 0).obj P ⟶ (cyclesFunctor A 0).obj Q) :
    (hE).completeResolutionFunctor.map g ≫ (resolutionIso A Q).hom =
      (resolutionIso A P).hom ≫ (Qₚ).map (CompleteResolution.lift
        P.property.completeResolution Q.property.completeResolution g) := by
  simp only [resolutionIso, Iso.trans_hom, eqToIso.hom,
    _root_.HomotopyCategory.isoOfHomotopyEquiv_hom, (hE).completeResolutionFunctor_map,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  congr 1
  rw [← Functor.map_comp, ← Functor.map_comp, (hE).quotient_map_eq_iff]
  simp

private theorem map_lift {P Q : TotallyAcyclicComplex.{v} A} (f : P ⟶ Q) :
    (K).map ((Qₚ).map (CompleteResolution.lift P.property.completeResolution
      Q.property.completeResolution ((cyclesFunctor A 0).map f))) ≫
        (Qₘ).map Q.property.completeResolutionComplexIso.hom =
      (Qₘ).map P.property.completeResolutionComplexIso.hom ≫ (Qₘ).map f.hom := by
  rw [Functor.mapHomotopyCategory_map, ← cancel_epi
    ((Qₘ).map P.property.completeResolutionComplexIso.inv)]
  simp only [← Functor.map_comp, Iso.inv_hom_id_assoc]
  apply _root_.HomotopyCategory.eq_of_homotopy
  apply P.property.liftHomotopy Q.property (HomologicalComplex.cyclesMap f.hom 0)
  · have h := (IsGorensteinProjective A).ι.congr_map (CompleteResolution.ι_lift_f_zero
      P.property.completeResolution Q.property.completeResolution ((cyclesFunctor A 0).map f))
    rw [Functor.map_comp, Functor.map_comp] at h
    simpa using h
  · simp

/-- In the ambient homotopy category the inverse to stable cycles is the chosen complete
resolution of a Gorenstein-projective module, with maps represented by lifts of module maps. -/
def inverseCompHomotopyInclusionIso :
    (stableCyclesEquivalence.{v} A).inverse ⋙ homotopyInclusion A ≅
      (hE).stableToHomotopyCategory ⋙ K := by
  apply Iso.inverseCompIso
  rw [stableCyclesEquivalence, Functor.asEquivalence_functor]
  symm
  apply CategoryTheory.Quotient.natIsoLift
  refine NatIso.ofComponents (fun P ↦
    (K).mapIso (resolutionIso A P) ≪≫ (Qₘ).mapIso P.property.completeResolutionComplexIso) ?_
  intro P Q f
  simp only [Functor.comp_map, stableCyclesFunctor_map_quotient_map,
    (hE).stableToHomotopyCategory_map_projectiveStableFunctor_map,
    homotopyInclusion_map_quotient_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Functor.map_comp_assoc, resolutionIso_naturality, Functor.map_comp, Category.assoc,
    map_lift]

/-- The shift comparison for the inverse of stable cycles, induced by the comparison for
complete resolutions in the Frobenius category of Gorenstein-projectives. -/
@[instance_reducible]
def inverseCommShift :
    letI := (hE).stableHasShift
    (stableCyclesEquivalence.{v} A).inverse.CommShift ℤ := by
  letI := (hE).stableHasShift
  letI := (hE).stableToHomotopyCategoryCommShift
  exact Functor.CommShift.ofComp (inverseCompHomotopyInclusionIso A) ℤ

/-- The identification with the complete-resolution functor respects all integral shifts. -/
theorem inverseCompHomotopyInclusionIso_commShift :
    letI := (hE).stableHasShift
    letI := (hE).stableToHomotopyCategoryCommShift
    letI := inverseCommShift.{v} A
    NatTrans.CommShift (inverseCompHomotopyInclusionIso A).hom ℤ := by
  let := (hE).stableHasShift
  let := (hE).stableToHomotopyCategoryCommShift
  exact Functor.CommShift.ofComp_compatibility (inverseCompHomotopyInclusionIso A) ℤ

/-- The pretriangulation transported from the stable category by complete resolutions. -/
instance homotopyCategoryPretriangulated : Pretriangulated (HomotopyCategory.{v} A) :=
  (hE).pretriangulatedOfCommShiftEquivalence (stableCyclesEquivalence A).inverse
    (inverseCommShift A)

/-- The homotopy category of totally acyclic complexes of finite projectives is triangulated. -/
instance homotopyCategoryIsTriangulated : IsTriangulated (HomotopyCategory.{v} A) :=
  (hE).isTriangulated_ofCommShiftEquivalence (stableCyclesEquivalence A).inverse
    (inverseCommShift A)

/-- **Buchweitz's triangle equivalence by cycles.** Degree-zero cycles intertwine the shift
of complexes with stable suspension and induce an equivalence of triangulated categories. -/
theorem stableCyclesEquivalence_isTriangulated :
    letI := (hE).stableHasShift
    letI := (hE).stableShiftFunctor_additive
    letI := (hE).stablePretriangulated
    letI := inverseCommShift.{v} A
    letI := (stableCyclesEquivalence A).commShiftFunctor ℤ
    letI := (stableCyclesEquivalence A).commShift_of_inverse ℤ
    (stableCyclesEquivalence A).IsTriangulated := by
  let := (hE).stableHasShift
  let := (hE).stableShiftFunctor_additive
  let := (hE).stablePretriangulated
  let := inverseCommShift.{v} A
  let := (stableCyclesEquivalence A).commShiftFunctor ℤ
  let := (stableCyclesEquivalence A).commShift_of_inverse ℤ
  exact Equivalence.IsTriangulated.mk'' _
    ((hE).isTriangulated_functor_ofCommShiftEquivalence _ (inverseCommShift A))

/-- The triangulation agrees with the ambient one. The fully faithful inclusion reflects
distinguished triangles by `Functor.map_distinguished_iff`, and Mathlib gives its essential
image the structure of a triangulated subcategory. -/
instance homotopyInclusion_isTriangulated : (homotopyInclusion.{v} A).IsTriangulated := by
  let := (hE).stableHasShift
  let := (hE).stableShiftFunctor_additive
  let := (hE).stablePretriangulated
  let := (hE).stableToHomotopyCategoryCommShift
  have := (hE).stableToHomotopyCategory_isTriangulated
  let := inverseCommShift.{v} A
  have := (hE).isTriangulated_functor_ofCommShiftEquivalence
    (stableCyclesEquivalence A).inverse (inverseCommShift A)
  have := inverseCompHomotopyInclusionIso_commShift.{v} A
  exact Functor.isTriangulated_of_precomp_iso (inverseCompHomotopyInclusionIso A)

section MappingCone

variable {A} {P Q : TotallyAcyclicComplex.{v} A} (f : P ⟶ Q)

/-- The standard mapping-cone triangle on homotopy classes. Its connecting morphism lifts
Mathlib's signed cone projection along the fully faithful inclusion. -/
-- The vertices must reduce for the statements of the three morphism formulas.
@[expose, implicit_reducible, simps! obj₁ obj₂ obj₃ mor₁ mor₂ mor₃]
def mappingConeTriangle : Triangle (HomotopyCategory.{v} A) :=
  Triangle.mk ((quotient A).map f)
    ((quotient A).map (ObjectProperty.homMk (CochainComplex.mappingCone.inr f.hom) :
      Q ⟶ ⟨CochainComplex.mappingCone f.hom, P.property.mappingCone Q.property f.hom⟩))
    ((homotopyInclusion A).preimage ((CochainComplex.mappingCone.triangleh f.hom).mor₃ ≫
      ((homotopyInclusion A).commShiftIso (1 : ℤ)).inv.app ((quotient A).obj P)))

omit [Small.{v} A] in
/-- The inclusion takes a mapping-cone triangle to the ordinary mapping-cone triangle. -/
-- Evaluate the cone before the general simplification for a mapped triangle.
@[simp↓]
theorem homotopyInclusion_mapTriangle_obj_mappingConeTriangle :
    (homotopyInclusion A).mapTriangle.obj (mappingConeTriangle f) =
      CochainComplex.mappingCone.triangleh f.hom := by
  simp only [mappingConeTriangle, Functor.mapTriangle_obj, Triangle.mk_obj₁, Triangle.mk_obj₂,
    Triangle.mk_obj₃, Triangle.mk_mor₁, Triangle.mk_mor₂, Triangle.mk_mor₃,
    homotopyInclusion_map_quotient_map, ObjectProperty.homMk_hom, Functor.map_preimage,
    Category.assoc, Iso.inv_hom_id_app]
  congr 2
  exact Category.comp_id _

/-- The mapping-cone triangle of a map of totally acyclic complexes is distinguished. -/
theorem mappingConeTriangle_distinguished :
    mappingConeTriangle f ∈ distTriang (HomotopyCategory A) := by
  rw [← (homotopyInclusion A).map_distinguished_iff,
    homotopyInclusion_mapTriangle_obj_mappingConeTriangle]
  exact _root_.HomotopyCategory.mappingCone_triangleh_distinguished f.hom

/-- Stable cycles send the mapping-cone triangle to a distinguished triangle for Happel's
triangulation of the stable category of Gorenstein-projectives. -/
theorem stableCyclesEquivalence_mapTriangle_mappingConeTriangle_distinguished :
    letI := (hE).stableHasShift
    letI := (hE).stableShiftFunctor_additive
    letI := (hE).stablePretriangulated
    letI := inverseCommShift.{v} A
    letI := (stableCyclesEquivalence A).commShiftFunctor ℤ
    (stableCyclesEquivalence A).functor.mapTriangle.obj (mappingConeTriangle f) ∈
      distTriang (GorensteinProjectiveModuleCat.exactStructure A).ProjectiveStableCategory := by
  let := (hE).stableHasShift
  let := (hE).stableShiftFunctor_additive
  let := (hE).stablePretriangulated
  let := inverseCommShift.{v} A
  let := (stableCyclesEquivalence A).commShiftFunctor ℤ
  let := (stableCyclesEquivalence A).commShift_of_inverse ℤ
  have := stableCyclesEquivalence_isTriangulated.{v} A
  exact (stableCyclesEquivalence A).functor.map_distinguished _
    (mappingConeTriangle_distinguished f)

end MappingCone

end TauCeti.TotallyAcyclicComplex
