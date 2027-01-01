/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import TauCeti.Algebra.Homology.HomologicalComplex.Double
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.CategoryTheory.ObjectProperty.Kernels
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact
import TauCeti.Algebra.Homology.ShortComplex.Splitting
import TauCeti.CategoryTheory.ObjectProperty.ContainsZero
import TauCeti.CategoryTheory.ObjectProperty.Shift

/-!
# Complexes with terms, or with homology, in a class of objects

A property `P` of objects of a category `C` gives two properties of homological complexes in `C`:
all the terms satisfy `P` (`HomologicalComplex.termsIn P`), or all the homology objects satisfy `P`
(`HomologicalComplex.homologyIn P`). This file proves the closure properties which these inherit
from `P`. The second is the analogue for complexes of `DerivedCategory.homologyIn`.

* If `P` is closed under finite direct sums, complexes with terms in `P` are closed under direct
  sums, shifts, mapping cones and degreewise split extensions. If `P` is closed under extensions, so
  are they.
* If `P` is closed under kernels, cokernels and extensions, for instance if `P` is a Serre class,
  complexes with homology in `P` are closed under shifts, mapping cones and arbitrary extensions.
  If `P` is closed under isomorphisms, they are closed under quasi-isomorphisms.
* If `P` contains zero and is closed under cokernels, complexes with terms in `P` are closed under
  the canonical truncations `τ≥n` (`CochainComplex.termsIn_truncGE`).
* If `P` is closed under kernels of epimorphisms between its objects, the cycles in degrees `≥ n` of
  a bounded above cochain complex which is exact in degrees `> n` satisfy `P` as soon as its terms
  in degrees `≥ n` do.

## Main results

* instances of `CategoryTheory.ObjectProperty.IsStableUnderMappingCone` for
  `HomologicalComplex.termsIn P` and `HomologicalComplex.homologyIn P`
* `HomologicalComplex.termsIn_X₂_of_splitting`: closure under degreewise split extensions
* `HomologicalComplex.homologyIn_iff_of_quasiIso`: invariance under quasi-isomorphisms
* `HomologicalComplex.homologyIn_mapHomologicalComplex_iff`: the image of a complex under a functor
  which preserves homology
* `HomologicalComplex.homologyIn_isZero_iff`: the complexes with zero homology are the acyclic ones
* `HomologicalComplex.termsIn_double_iff`, `HomologicalComplex.homologyIn_double_iff`: the criteria
  for a two-term complex `X₀ ⟶ X₁`, the second in terms of its kernel and cokernel
* `CochainComplex.prop_cycles_of_exactAt_gt`: the cycles of a bounded above complex with an exact
  tail

## References

* [The Stacks Project, Tag 06UP](https://stacks.math.columbia.edu/tag/06UP), for complexes with
  cohomology in a weak Serre subcategory.
-/

public section

open CategoryTheory Limits

universe v u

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

@[gcongr]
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

/-- Complexes with terms in a class closed under limits of shape `J`, for instance under binary
products, are closed under limits of shape `J` if these are computed degreewise. -/
instance {J : Type*} [Category* J] [P.IsClosedUnderLimitsOfShape J]
    [∀ i, PreservesLimitsOfShape J (eval C c i)] :
    (termsIn P c).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le _ := fun ⟨h⟩ i ↦
    (P.inverseImage (eval C c i)).prop_of_isLimit h.isLimit fun j ↦ h.prop_diag_obj j i

variable {P}

/-- A complex concentrated in degree `n` has terms in `P` exactly when its degree-`n` term does. -/
@[simp]
theorem termsIn_single_iff [HasZeroObject C] [DecidableEq ι] [P.ContainsZero]
    [P.IsClosedUnderIsomorphisms] {n : ι} {X : C} : termsIn P c ((single C c n).obj X) ↔ P X :=
  P.forall_prop_iff_of_isZero (singleObjXSelf c n X) (isZero_single_obj_X c n X)

/-- A two-term complex `X₀ ⟶ X₁` has terms in `P` exactly when `X₀` and `X₁` satisfy `P`. -/
theorem termsIn_double_iff [HasZeroObject C] [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
    {X₀ X₁ : C} (g : X₀ ⟶ X₁) {i₀ i₁ : ι} (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁) :
    termsIn P c (double g hi₀₁) ↔ P X₀ ∧ P X₁ :=
  P.forall_prop_iff_of_isZero₂ (doubleXIso₀ g hi₀₁) (doubleXIso₁ g hi₀₁ h)
    (isZero_double_X g hi₀₁)

end Terms

section TermsPreadditive

variable [Preadditive C] {P : ObjectProperty C}

/-- Complexes with terms in a class closed under finite direct sums are closed under degreewise
split extensions. The splittings need not be compatible with the differentials. -/
theorem termsIn_X₂_of_splitting [P.IsClosedUnderBinaryProducts]
    {S : ShortComplex (HomologicalComplex C c)} (σ : ∀ i, (S.map (eval C c i)).Splitting)
    (h₁ : termsIn P c S.X₁) (h₃ : termsIn P c S.X₃) : termsIn P c S.X₂ :=
  fun i ↦ P.prop_of_isLimit_binaryFan (σ i).isLimitBinaryFan (h₁ i) (h₃ i)

instance : (termsIn P (.up ℤ)).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun K hK i ↦ by
    rw [CochainComplex.shiftFunctor_obj_X']
    exact hK (i + n)⟩

/-- Complexes with terms in a class closed under finite direct sums are stable under mapping
cones. -/
instance [HasBinaryBiproducts C] [P.IsClosedUnderBinaryProducts] :
    (termsIn P (.up ℤ)).IsStableUnderMappingCone where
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

variable [HasZeroMorphisms C] [CategoryWithHomology C] (P Q : ObjectProperty C)

/-- The complexes all of whose homology objects satisfy `P`. -/
def homologyIn (c : ComplexShape ι) : ObjectProperty (HomologicalComplex C c) :=
  fun K ↦ ∀ i, P (K.homology i)

variable {P Q}

theorem homologyIn_iff {K : HomologicalComplex C c} : homologyIn P c K ↔ ∀ i, P (K.homology i) :=
  Iff.rfl

@[gcongr]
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

/-- An acyclic complex has homology in every class containing zero and closed under
isomorphisms. -/
theorem homologyIn_of_acyclic [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
    {K : HomologicalComplex C c} (hK : K.Acyclic) : homologyIn P c K :=
  fun i ↦ P.prop_of_isZero (hK i).isZero_homology

/-- Having homology in a class of objects closed under isomorphisms is invariant under
quasi-isomorphisms. -/
theorem homologyIn_iff_of_quasiIso [P.IsClosedUnderIsomorphisms] {K L : HomologicalComplex C c}
    (f : K ⟶ L) [QuasiIso f] : homologyIn P c K ↔ homologyIn P c L :=
  forall_congr' fun i ↦ P.prop_iff_of_iso (isoOfQuasiIsoAt f i)

/-- Let `F` be a functor which preserves homology. The image of a complex `K` under `F` has homology
in `P` exactly when `F` sends the homology of `K` into `P`. -/
theorem homologyIn_mapHomologicalComplex_iff {D : Type*} [Category* D] [HasZeroMorphisms D]
    [CategoryWithHomology D] {P : ObjectProperty D} [P.IsClosedUnderIsomorphisms] (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [F.PreservesHomology] {K : HomologicalComplex C c} :
    homologyIn P c ((F.mapHomologicalComplex c).obj K) ↔ homologyIn (P.inverseImage F) c K :=
  forall_congr' fun i ↦ P.prop_iff_of_iso ((K.sc i).mapHomologyIso F)

variable (P)

instance [P.IsClosedUnderIsomorphisms] : (homologyIn P c).IsClosedUnderIsomorphisms where
  of_iso e hK := (homologyIn_iff_of_quasiIso e.hom).mp hK

instance [P.IsStableUnderRetracts] : (homologyIn P c).IsStableUnderRetracts where
  of_retract r hK i := P.prop_of_retract (r.map (homologyFunctor C c i)) (hK i)

instance [P.ContainsZero] [P.IsClosedUnderIsomorphisms] : (homologyIn P c).ContainsZero where
  exists_zero := by
    obtain ⟨K, hK, -⟩ := (termsIn P c).exists_prop_of_containsZero
    exact ⟨K, hK, fun i ↦ P.prop_of_isZero ((homologyFunctor C c i).map_isZero hK)⟩

/-- Complexes with homology in a class closed under limits of shape `J`, for instance under binary
products, are closed under limits of shape `J` if homology commutes with these. -/
instance {J : Type*} [Category* J] [P.IsClosedUnderLimitsOfShape J]
    [∀ i, PreservesLimitsOfShape J (homologyFunctor C c i)] :
    (homologyIn P c).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le _ := fun ⟨h⟩ i ↦
    (P.inverseImage (homologyFunctor C c i)).prop_of_isLimit h.isLimit fun j ↦ h.prop_diag_obj j i

variable {P}

/-- A complex concentrated in degree `n` has homology in `P` exactly when its degree-`n` term
satisfies `P`. -/
@[simp]
theorem homologyIn_single_iff [HasZeroObject C] [DecidableEq ι] [P.ContainsZero]
    [P.IsClosedUnderIsomorphisms] {n : ι} {X : C} :
    homologyIn P c ((single C c n).obj X) ↔ P X :=
  P.forall_prop_iff_of_isZero ((homologyFunctorSingleIso C c n).app X)
    (isZero_single_obj_homology c n X)

/-- A two-term complex `X₀ ⟶ X₁` has homology in `P` exactly when its kernel and its cokernel
satisfy `P`. -/
theorem homologyIn_double_iff [HasZeroObject C] [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
    {X₀ X₁ : C} (g : X₀ ⟶ X₁) [HasKernel g] [HasCokernel g] {i₀ i₁ : ι} (hi₀₁ : c.Rel i₀ i₁)
    (h : i₀ ≠ i₁) :
    homologyIn P c (double g hi₀₁) ↔ P (kernel g) ∧ P (cokernel g) := by
  let e₀ := doubleHomologyIso₀ (hi₀₁ := hi₀₁) h (kernelIsKernel g)
  let e₁ := doubleHomologyIso₁ (hi₀₁ := hi₀₁) h (cokernelIsCokernel g)
  exact P.forall_prop_iff_of_isZero₂ e₀ e₁ fun k ↦ isZero_double_homology g hi₀₁ k

end Homology

section HomologyPreadditive

variable [Preadditive C] [CategoryWithHomology C] (P : ObjectProperty C)

instance [P.IsClosedUnderIsomorphisms] : (homologyIn P (.up ℤ)).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun K hK i ↦
    ((homologyFunctor C (.up ℤ) 0).prop_shift_obj_shift_iff P rfl K).2 (hK (n + i))⟩

end HomologyPreadditive

section HomologyAbelian

variable [Abelian C] (P : ObjectProperty C)

/-- Complexes with homology in a weak Serre subcategory, for instance in a Serre class, are closed
under extensions. -/
instance [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels] [P.IsClosedUnderExtensions] :
    (homologyIn P c).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ j := by
    -- the object preceding `H_j(X₁)` in the homology sequence, or any object of `P` with the
    -- zero map if `j` has no predecessor
    obtain ⟨A, a, wa, ha, hA⟩ : ∃ (A : C) (a : A ⟶ S.X₁.homology j)
        (wa : a ≫ homologyMap S.f j = 0), (ShortComplex.mk _ _ wa).Exact ∧ P A := by
      by_cases hj : ∃ i, c.Rel i j
      · obtain ⟨i, hij⟩ := hj
        exact ⟨_, _, _, hS.homology_exact₁ i j hij, h₃ i⟩
      · have := hS.mono_f
        have := mono_homologyMap_of_mono_of_not_rel S.f j (by simpa using hj)
        exact ⟨S.X₁.homology j, 0, zero_comp, (ShortComplex.exact_iff_mono _ rfl).mpr this, h₁ j⟩
    -- the object following `H_j(X₃)` in the homology sequence, or any object of `P` with the
    -- zero map if `j` has no successor
    obtain ⟨E, e, we, he, hE⟩ : ∃ (E : C) (e : S.X₃.homology j ⟶ E)
        (we : homologyMap S.g j ≫ e = 0), (ShortComplex.mk _ _ we).Exact ∧ P E := by
      by_cases hj : ∃ k, c.Rel j k
      · obtain ⟨k, hjk⟩ := hj
        exact ⟨_, _, _, hS.homology_exact₃ j k hjk, h₁ k⟩
      · have := hS.epi_g
        have := epi_homologyMap_of_epi_of_not_rel S.g j (by simpa using hj)
        exact ⟨S.X₃.homology j, 0, comp_zero, (ShortComplex.exact_iff_epi _ rfl).mpr this, h₃ j⟩
    exact P.prop_X₂_of_exact_of_exact_of_exact (hS.homology_exact₂ j) wa we ha he hA (h₁ j)
      (h₃ j) hE

/-- Complexes with homology in a weak Serre subcategory, for instance in a Serre class, are stable
under mapping cones. -/
instance [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels] [P.IsClosedUnderExtensions] :
    (homologyIn P (.up ℤ)).IsStableUnderMappingCone where
  prop_mappingCone f hK hL := (homologyIn P _).prop_X₂_of_shortExact
    (CochainComplex.mappingCone.shortExact_triangleRotateShortComplex f) hL
    ((homologyIn P _).le_shift 1 _ hK)

end HomologyAbelian

end HomologicalComplex

/-- The canonical truncation `τ≥n K` of a complex `K` with terms in a class containing zero and
closed under cokernels has terms in that class. -/
theorem CochainComplex.termsIn_truncGE {C : Type u} [Category.{v} C] [Abelian C]
    {P : ObjectProperty C} [P.ContainsZero] [P.IsClosedUnderCokernels] {K : CochainComplex C ℤ}
    (hK : HomologicalComplex.termsIn P (.up ℤ) K) (n : ℤ) :
    HomologicalComplex.termsIn P (.up ℤ) (K.truncGE n) := fun i ↦ by
  rcases lt_trichotomy n i with h | rfl | h
  · exact P.prop_of_iso (K.truncGEXIso n i).symm (hK i)
  · exact P.prop_of_iso (K.truncGEXIsoOpcycles n).symm
      (P.prop_of_isColimit_cokernelCofork (K.opcyclesIsCokernel (n - 1) n (by simp)) (hK _) (hK _))
  · exact P.prop_of_isZero ((K.truncGE n).isZero_of_isStrictlyGE n i)

/-- Let `P` be a class of objects of an abelian category which is closed under kernels of
epimorphisms between its objects. If a bounded above cochain complex `K` is exact in degrees `> n`
and its terms in degrees `≥ n` satisfy `P`, then so do its cycles in degrees `≥ n`. -/
theorem CochainComplex.prop_cycles_of_exactAt_gt {C : Type u} [Category.{v} C] [Abelian C]
    {P : ObjectProperty C}
    (hP : ∀ S : ShortComplex C, S.ShortExact → P S.X₂ → P S.X₃ → P S.X₁)
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsStrictlyLE b] {n : ℤ} (hK : ∀ i, n ≤ i → P (K.X i))
    (hn : ∀ i, n < i → K.ExactAt i) {i : ℤ} (hi : n ≤ i) : P (K.cycles i) := by
  -- Descend from the degrees above the last term, where the terms and the cycles vanish.
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b < i + k := ⟨(b - i + 1).toNat, by lia⟩
  induction k generalizing i with
  | zero =>
    have hZ : IsZero (K.X i) := K.isZero_of_isStrictlyLE b i (by simpa using hk)
    exact hP (.mk (K.iCycles i) (0 : K.X i ⟶ K.X i) (by simp))
      { exact := ShortComplex.exact_of_isZero_X₂ _ hZ
        epi_g := ⟨fun _ _ _ ↦ hZ.eq_of_src _ _⟩ } (hK i hi) (hK i hi)
  | succ k ih =>
    exact hP _ (K.cyclesShortComplex_shortExact_of_iso (j := i + 1) rfl (hn _ (by lia))
      (Iso.refl _) (Iso.refl _)) (hK i hi) (ih (by lia) (by push_cast at hk; lia))
