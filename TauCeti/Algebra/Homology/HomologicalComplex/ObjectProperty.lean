/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import TauCeti.Algebra.Homology.HomologicalComplex.Double
public import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.CategoryTheory.ObjectProperty.Kernels
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Complexes with terms, or with homology, in a class of objects

A property `P` of objects of a category `C` gives two properties of homological complexes in `C`:
all the terms satisfy `P` (`HomologicalComplex.termsIn P`), or all the homology objects satisfy `P`
(`HomologicalComplex.homologyIn P`). This file proves the closure properties which these inherit
from `P`. The second is the analogue for complexes of `DerivedCategory.homologyIn`.

* If `P` is closed under finite direct sums, complexes with terms in `P` are closed under shifts,
  mapping cones and degreewise split extensions. If `P` is closed under extensions, so are they.
* If `P` is closed under kernels, cokernels and extensions, for instance if `P` is a Serre class,
  complexes with homology in `P` are closed under shifts, mapping cones and arbitrary extensions.
  They are always closed under quasi-isomorphisms.

## Main results

* `CochainComplex.IsStableUnderMappingCone`: the class of properties of cochain complexes stable
  under mapping cones, with instances for `CochainComplex.bounded`, `HomologicalComplex.termsIn P`,
  `HomologicalComplex.homologyIn P` and intersections
* `HomologicalComplex.termsIn_X₂_of_splitting`: closure under degreewise split extensions
* `HomologicalComplex.homologyIn_iff_of_quasiIso`: invariance under quasi-isomorphisms
* `HomologicalComplex.homologyIn_isZero_iff`: the complexes with zero homology are the acyclic ones
* `HomologicalComplex.termsIn_double_iff`, `HomologicalComplex.homologyIn_double_iff`: the criteria
  for a two-term complex `X₀ ⟶ X₁`, the second in terms of its kernel and cokernel

## References

* [The Stacks Project, Tag 06UP](https://stacks.math.columbia.edu/tag/06UP), for complexes with
  cohomology in a weak Serre subcategory.
-/

public section

open CategoryTheory Limits

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

/-- A property of cochain complexes is stable under mapping cones if it holds for the mapping cone
of every morphism between complexes satisfying it. -/
class IsStableUnderMappingCone (P : ObjectProperty (CochainComplex C ℤ)) : Prop where
  /-- The mapping cone of a morphism between complexes satisfying `P` satisfies `P`. -/
  prop_mappingCone {K L : CochainComplex C ℤ} (f : K ⟶ L) (hK : P K) (hL : P L) :
    P (mappingCone f)

/-- The mapping cone of a morphism between complexes satisfying a property stable under mapping
cones satisfies it. -/
theorem prop_mappingCone {P : ObjectProperty (CochainComplex C ℤ)} [IsStableUnderMappingCone P]
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (hK : P K) (hL : P L) : P (mappingCone f) :=
  IsStableUnderMappingCone.prop_mappingCone f hK hL

instance (P Q : ObjectProperty (CochainComplex C ℤ)) [IsStableUnderMappingCone P]
    [IsStableUnderMappingCone Q] : IsStableUnderMappingCone (P ⊓ Q) where
  prop_mappingCone f hK hL := ⟨prop_mappingCone f hK.1 hL.1, prop_mappingCone f hK.2 hL.2⟩

instance : IsStableUnderMappingCone (bounded C) where
  prop_mappingCone f := bounded_mappingCone f

/-- Bounded complexes in an abelian category are closed under extensions. -/
instance {A : Type u} [Category.{v} A] [Abelian A] : (bounded A).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    obtain ⟨s₁, hs₁⟩ := (bounded_iff_exists_finset_isZero_X A _).mp h₁
    obtain ⟨s₃, hs₃⟩ := (bounded_iff_exists_finset_isZero_X A _).mp h₃
    refine (bounded_iff_exists_finset_isZero_X A _).mpr ⟨s₁ ∪ s₃, fun n hn ↦ ?_⟩
    rw [Finset.notMem_union] at hn
    exact ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS n).exact
      |>.isZero_of_both_isZero (hs₁ n hn.1) (hs₃ n hn.2)

end CochainComplex

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] {ι : Type*} {c : ComplexShape ι}

section Terms

variable [HasZeroMorphisms C] (P Q : ObjectProperty C)

/-- The complexes all of whose terms satisfy `P`. -/
def termsIn (c : ComplexShape ι) : ObjectProperty (HomologicalComplex C c) :=
  fun K ↦ ∀ i, P (K.X i)

variable {P Q}

theorem termsIn_iff {K : HomologicalComplex C c} : termsIn P c K ↔ ∀ i, P (K.X i) :=
  Iff.rfl

theorem termsIn_monotone (h : P ≤ Q) : termsIn P c ≤ termsIn Q c :=
  fun _ hK i ↦ h _ (hK i)

/-- Every complex has terms in the class of all objects. -/
@[simp]
theorem termsIn_top : termsIn (⊤ : ObjectProperty C) c = ⊤ :=
  top_le_iff.mp fun _ _ _ ↦ trivial

variable (P)

instance [P.IsClosedUnderIsomorphisms] : (termsIn P c).IsClosedUnderIsomorphisms where
  of_iso e hK i := P.prop_of_iso ((eval C c i).mapIso e) (hK i)

instance [P.IsStableUnderRetracts] : (termsIn P c).IsStableUnderRetracts where
  of_retract r hK i := P.prop_of_retract (r.map (eval C c i)) (hK i)

instance [P.ContainsZero] [P.IsClosedUnderIsomorphisms] : (termsIn P c).ContainsZero where
  exists_zero := by
    obtain ⟨Z, hZ, -⟩ := P.exists_prop_of_containsZero
    have : HasZeroObject C := ⟨Z, hZ⟩
    exact ⟨_, Limits.isZero_zero _, fun i ↦
      P.prop_of_isZero ((eval C c i).map_isZero (Limits.isZero_zero _))⟩

variable {P}

/-- A complex concentrated in degree `n` has terms in `P` exactly when its degree-`n` term does. -/
@[simp]
theorem termsIn_single_iff [HasZeroObject C] [DecidableEq ι] [P.ContainsZero]
    [P.IsClosedUnderIsomorphisms] {n : ι} {X : C} : termsIn P c ((single C c n).obj X) ↔ P X := by
  refine ⟨fun h ↦ P.prop_of_iso (singleObjXSelf c n X) (h n), fun h i ↦ ?_⟩
  by_cases hi : i = n
  · subst hi
    exact P.prop_of_iso (singleObjXSelf c i X).symm h
  · exact P.prop_of_isZero (isZero_single_obj_X c n X i hi)

/-- A two-term complex `X₀ ⟶ X₁` has terms in `P` exactly when `X₀` and `X₁` satisfy `P`. -/
theorem termsIn_double_iff [HasZeroObject C] [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
    {X₀ X₁ : C} (g : X₀ ⟶ X₁) {i₀ i₁ : ι} (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁) :
    termsIn P c (double g hi₀₁) ↔ P X₀ ∧ P X₁ := by
  refine ⟨fun hg ↦ ⟨P.prop_of_iso (doubleXIso₀ g hi₀₁) (hg i₀),
    P.prop_of_iso (doubleXIso₁ g hi₀₁ h) (hg i₁)⟩, fun ⟨h₀, h₁⟩ k ↦ ?_⟩
  by_cases hk₀ : k = i₀
  · subst hk₀
    exact P.prop_of_iso (doubleXIso₀ g hi₀₁).symm h₀
  by_cases hk₁ : k = i₁
  · subst hk₁
    exact P.prop_of_iso (doubleXIso₁ g hi₀₁ h).symm h₁
  exact P.prop_of_isZero (isZero_double_X g hi₀₁ k hk₀ hk₁)

end Terms

section TermsPreadditive

variable [Preadditive C] {P : ObjectProperty C}

/-- Complexes with terms in a class closed under finite direct sums are closed under degreewise
split extensions. The splittings need not be compatible with the differentials. -/
theorem termsIn_X₂_of_splitting [P.IsClosedUnderBinaryProducts]
    {S : ShortComplex (HomologicalComplex C c)} (σ : ∀ i, (S.map (eval C c i)).Splitting)
    (h₁ : termsIn P c S.X₁) (h₃ : termsIn P c S.X₃) : termsIn P c S.X₂ := fun i ↦
  -- the splitting exhibits `S.X₂` in degree `i` as a product of the outer terms
  P.prop_of_isLimit_binaryFan (B := BinaryFan.mk (σ i).r (S.map (eval C c i)).g)
    (BinaryFan.IsLimit.mk _ (fun f g ↦ f ≫ (S.map (eval C c i)).f + g ≫ (σ i).s)
      (by simp [-ShortComplex.map_f]) (by simp [-ShortComplex.map_f, -ShortComplex.map_g])
      fun f g m hf hg ↦ by
        rw [← hf, ← hg, Category.assoc, Category.assoc, ← Preadditive.comp_add]
        exact ((congrArg (m ≫ ·) (σ i).id).trans (Category.comp_id m)).symm) (h₁ i) (h₃ i)

instance : (termsIn P (.up ℤ)).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun K hK i ↦ by
    rw [CochainComplex.shiftFunctor_obj_X']
    exact hK (i + n)⟩

/-- Complexes with terms in a class closed under finite direct sums are stable under mapping
cones. -/
instance [HasBinaryBiproducts C] [P.IsClosedUnderBinaryProducts] :
    CochainComplex.IsStableUnderMappingCone (termsIn P (.up ℤ)) where
  prop_mappingCone f hK hL :=
    termsIn_X₂_of_splitting (CochainComplex.mappingCone.triangleRotateShortComplexSplitting f) hL
      ((termsIn P _).le_shift 1 _ hK)

/-- Complexes with terms in a class closed under extensions are closed under extensions. -/
instance {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A)
    [P.IsClosedUnderExtensions] : (termsIn P c).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ i :=
    P.prop_X₂_of_shortExact ((shortExact_iff_degreewise_shortExact S).mp hS i) (h₁ i) (h₃ i)

end TermsPreadditive

section Homology

variable [Abelian C] (P Q : ObjectProperty C)

/-- The complexes all of whose homology objects satisfy `P`. -/
def homologyIn (c : ComplexShape ι) : ObjectProperty (HomologicalComplex C c) :=
  fun K ↦ ∀ i, P (K.homology i)

variable {P Q}

theorem homologyIn_iff {K : HomologicalComplex C c} : homologyIn P c K ↔ ∀ i, P (K.homology i) :=
  Iff.rfl

theorem homologyIn_monotone (h : P ≤ Q) : homologyIn P c ≤ homologyIn Q c :=
  fun _ hK i ↦ h _ (hK i)

/-- Every complex has homology in the class of all objects. -/
@[simp]
theorem homologyIn_top : homologyIn (⊤ : ObjectProperty C) c = ⊤ :=
  top_le_iff.mp fun _ _ _ ↦ trivial

/-- The complexes with zero homology are the acyclic complexes. -/
@[simp]
theorem homologyIn_isZero_iff {K : HomologicalComplex C c} :
    homologyIn (IsZero (C := C)) c K ↔ K.Acyclic :=
  forall_congr' fun i ↦ (K.exactAt_iff_isZero_homology i).symm

/-- An acyclic complex has homology in every class containing zero. -/
theorem homologyIn_of_acyclic [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
    {K : HomologicalComplex C c} (hK : K.Acyclic) : homologyIn P c K :=
  fun i ↦ P.prop_of_isZero (hK i).isZero_homology

/-- Having homology in a class of objects is invariant under quasi-isomorphisms. -/
theorem homologyIn_iff_of_quasiIso [P.IsClosedUnderIsomorphisms] {K L : HomologicalComplex C c}
    (f : K ⟶ L) [QuasiIso f] : homologyIn P c K ↔ homologyIn P c L :=
  forall_congr' fun i ↦ P.prop_iff_of_iso (isoOfQuasiIsoAt f i)

variable (P)

instance [P.IsClosedUnderIsomorphisms] : (homologyIn P c).IsClosedUnderIsomorphisms where
  of_iso e hK := (homologyIn_iff_of_quasiIso e.hom).mp hK

instance [P.IsStableUnderRetracts] : (homologyIn P c).IsStableUnderRetracts where
  of_retract r hK i := P.prop_of_retract (r.map (homologyFunctor C c i)) (hK i)

instance [P.ContainsZero] [P.IsClosedUnderIsomorphisms] : (homologyIn P c).ContainsZero where
  exists_zero := ⟨_, Limits.isZero_zero _, fun i ↦
    P.prop_of_isZero ((homologyFunctor C c i).map_isZero (Limits.isZero_zero _))⟩

/-- Complexes with homology in a weak Serre subcategory, for instance in a Serre class, are closed
under extensions. -/
instance [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels] [P.IsClosedUnderExtensions] :
    (homologyIn P c).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ j := by
    -- the object preceding `H_j(X₁)` in the homology sequence, the kernel of an identity if `j`
    -- has no predecessor
    obtain ⟨A, a, wa, ha, hA⟩ : ∃ (A : C) (a : A ⟶ S.X₁.homology j)
        (wa : a ≫ homologyMap S.f j = 0), (ShortComplex.mk _ _ wa).Exact ∧ P A := by
      by_cases hj : ∃ i, c.Rel i j
      · obtain ⟨i, hij⟩ := hj
        exact ⟨_, _, _, hS.homology_exact₁ i j hij, h₃ i⟩
      · have := hS.mono_f
        have := mono_homologyMap_of_mono_of_not_rel S.f j (by simpa using hj)
        exact ⟨_, 0, zero_comp, (ShortComplex.exact_iff_mono _ rfl).mpr this,
          P.prop_kernel (𝟙 _) (h₁ j) (h₁ j)⟩
    -- the object following `H_j(X₃)` in the homology sequence, the kernel of an identity if `j`
    -- has no successor
    obtain ⟨E, e, we, he, hE⟩ : ∃ (E : C) (e : S.X₃.homology j ⟶ E)
        (we : homologyMap S.g j ≫ e = 0), (ShortComplex.mk _ _ we).Exact ∧ P E := by
      by_cases hj : ∃ k, c.Rel j k
      · obtain ⟨k, hjk⟩ := hj
        exact ⟨_, _, _, hS.homology_exact₃ j k hjk, h₁ k⟩
      · have := hS.epi_g
        have := epi_homologyMap_of_epi_of_not_rel S.g j (by simpa using hj)
        exact ⟨_, 0, comp_zero, (ShortComplex.exact_iff_epi _ rfl).mpr this,
          P.prop_kernel (𝟙 _) (h₁ j) (h₁ j)⟩
    exact P.prop_X₂_of_exact_of_exact_of_exact (hS.homology_exact₂ j) wa we ha he hA (h₁ j)
      (h₃ j) hE

instance [P.IsClosedUnderIsomorphisms] : (homologyIn P (.up ℤ)).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun K hK i ↦
    P.prop_of_iso (((homologyFunctor C (.up ℤ) 0).shiftIso n i (n + i) rfl).app K).symm
      (hK (n + i))⟩

/-- Complexes with homology in a weak Serre subcategory, for instance in a Serre class, are stable
under mapping cones. -/
instance [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels] [P.IsClosedUnderExtensions] :
    CochainComplex.IsStableUnderMappingCone (homologyIn P (.up ℤ)) where
  prop_mappingCone f hK hL := (homologyIn P _).prop_X₂_of_shortExact
    (shortExact_of_degreewise_shortExact _ fun n ↦
      (CochainComplex.mappingCone.triangleRotateShortComplexSplitting f n).shortExact) hL
    ((homologyIn P _).le_shift 1 _ hK)

variable {P}

/-- A complex concentrated in degree `n` has homology in `P` exactly when its degree-`n` term
satisfies `P`. -/
@[simp]
theorem homologyIn_single_iff [DecidableEq ι] [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
    {n : ι} {X : C} : homologyIn P c ((single C c n).obj X) ↔ P X := by
  refine ⟨fun h ↦ P.prop_of_iso ((homologyFunctorSingleIso C c n).app X) (h n), fun h i ↦ ?_⟩
  by_cases hi : i = n
  · subst hi
    exact P.prop_of_iso ((homologyFunctorSingleIso C c i).app X).symm h
  · exact P.prop_of_isZero (isZero_single_obj_homology c n X i hi)

/-- A two-term complex `X₀ ⟶ X₁` has homology in `P` exactly when its kernel and its cokernel
satisfy `P`. -/
theorem homologyIn_double_iff [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
    {X₀ X₁ : C} (g : X₀ ⟶ X₁) {i₀ i₁ : ι} (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁) :
    homologyIn P c (double g hi₀₁) ↔ P (kernel g) ∧ P (cokernel g) := by
  let e₀ := doubleHomologyIso₀ (hi₀₁ := hi₀₁) h (kernelIsKernel g)
  let e₁ := doubleHomologyIso₁ (hi₀₁ := hi₀₁) h (cokernelIsCokernel g)
  refine ⟨fun hg ↦ ⟨P.prop_of_iso e₀ (hg i₀), P.prop_of_iso e₁ (hg i₁)⟩, fun ⟨h₀, h₁⟩ k ↦ ?_⟩
  by_cases hk₀ : k = i₀
  · subst hk₀
    exact P.prop_of_iso e₀.symm h₀
  by_cases hk₁ : k = i₁
  · subst hk₁
    exact P.prop_of_iso e₁.symm h₁
  exact P.prop_of_isZero (isZero_double_homology g hi₀₁ k hk₀ hk₁)

end Homology

end HomologicalComplex
