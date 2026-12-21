/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.Affine.BasicOpen
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.DirectImage
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
public import TauCeti.RingTheory.KoszulComplex.SupportedGenerator
import TauCeti.Algebra.Homology.DerivedCategory.Linear
import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
import Mathlib.CategoryTheory.Adjunction.Additive
import TauCeti.CategoryTheory.ObjectProperty.Orthogonal

/-!
# The Koszul criterion for the unit of open restriction

On the spectrum of a commutative ring, the derived tilde of the Koszul complex of a finite
family is a perfect object supported on the complement of the union of its basic opens.
The object is the underlying object of the image of `koszulDerived f` under
`(DQCoh.affineEquiv A).functor`, by `DQCoh.affineEquiv_functor_obj_obj`. It detects zero objects
among complexes with quasi-coherent cohomology supported on that complement.

Consequently the unit of the adjunction between derived restriction to the union and total
direct image is an isomorphism at a complex with quasi-coherent cohomology precisely when
all maps from the integer shifts of the Koszul object to the complex vanish.

## References

* [Stacks Project, Lemma 36.15.2](https://stacks.math.columbia.edu/tag/09IR)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

namespace TauCeti.AlgebraicGeometry.Coherent

open _root_.AlgebraicGeometry

universe u w w' w''

variable {A : CommRingCat.{u}} [HasDerivedCategory.{w} (Spec A).Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} A)] {r : ℕ} (f : Fin r → A)

/-- The Koszul object on an affine scheme is perfect. -/
theorem isPerfect_tilde_koszulDerived :
    Scheme.Modules.isPerfect (Spec A)
      ((tilde.functor A).mapDerivedCategory.obj (koszulDerived f)) :=
  Scheme.Modules.isPerfect_mapDerivedCategory_tilde_obj (koszulDerived.isPerfect f)

/-- For the empty family, the Koszul object on the spectrum is the structure sheaf in degree
zero. -/
def tildeKoszulDerivedIsoSingle (f : Fin 0 → A) :
    (tilde.functor A).mapDerivedCategory.obj (koszulDerived f) ≅
      (singleFunctor (Spec A).Modules 0).obj (SheafOfModules.unit _) :=
  (tilde.functor A).mapDerivedCategory.mapIso (koszulDerived.isoSingle f) ≪≫
    ((tilde.functor A).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (singleFunctor (Spec A).Modules 0).mapIso tildeSelf

section

variable [HasDerivedCategory.{w''}
  (⨆ i, (Spec A).basicOpen ((Scheme.ΓSpecIso A).inv (f i))).toScheme.Modules]

/-- The Koszul object vanishes on the union of the basic opens of the defining family. -/
theorem isZero_derivedRestrict_tilde_koszulDerived :
    IsZero ((⨆ i, (Spec A).basicOpen ((Scheme.ΓSpecIso A).inv (f i))).ι.derivedRestrict.obj
      ((tilde.functor A).mapDerivedCategory.obj (koszulDerived f))) := by
  rw [isZero_derivedRestrict_tilde_iSup_basicOpen_iff]
  intro i n
  rw [Submodule.isTorsion'_powers_iff]
  intro x
  refine ⟨1, ?_⟩
  have h := congrArg ((homologyFunctor (ModuleCat A) n).map) (koszulDerived.smul_id f i)
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_zero] at h
  simpa using congrArg (fun k ↦ k.hom x) h

/-- The shifts of the Koszul object detect zero among objects with quasi-coherent cohomology
whose derived restriction to the union of the basic opens is zero. -/
theorem isZero_of_forall_shift_hom_eq_zero_tilde_koszulDerived
    {E : DerivedCategory (Spec A).Modules} (hE : DQCoh (Spec A) E)
    (hW : IsZero ((⨆ i, (Spec A).basicOpen
      ((Scheme.ΓSpecIso A).inv (f i))).ι.derivedRestrict.obj E))
    (h : ∀ (n : ℤ)
      (a : ((tilde.functor A).mapDerivedCategory.obj (koszulDerived f))⟦n⟧ ⟶ E), a = 0) :
    IsZero E := by
  obtain ⟨M, ⟨e⟩⟩ := (DQCoh.mem_essImage_mapDerivedCategory_tildeFunctor_iff E).2 hE
  let F := (tilde.functor A).mapDerivedCategory
  let W := ⨆ i, (Spec A).basicOpen ((Scheme.ΓSpecIso A).inv (f i))
  have hM : IsZero (W.ι.derivedRestrict.obj (F.obj M)) :=
    hW.of_iso (W.ι.derivedRestrict.mapIso e)
  have hz : IsZero M := koszulDerived.isZero_of_forall_shift_hom_eq_zero f
    ((isZero_derivedRestrict_tilde_iSup_basicOpen_iff f M).1 hM) (fun n a ↦ by
      apply F.map_injective
      rw [Functor.map_zero, ← cancel_epi ((F.commShiftIso n).inv.app (koszulDerived f)),
        comp_zero, ← cancel_mono e.hom, zero_comp]
      exact h n _)
  exact (F.map_isZero hz).of_iso e.symm

/-- The unit of restriction to the union of the basic opens is invertible at an object of
`D_QCoh(Spec A)` if and only if every map from any integer shift of the Koszul object of the
family is zero. -/
theorem isIso_derivedRestrictAdjunction_unit_app_iff_forall_shift_hom_eq_zero
    (E : DerivedCategory (Spec A).Modules) (hE : DQCoh (Spec A) E) :
    IsIso ((⨆ i, (Spec A).basicOpen
      ((Scheme.ΓSpecIso A).inv (f i))).ι.derivedRestrictAdjunction.unit.app E) ↔
      ∀ (n : ℤ)
        (a : ((tilde.functor A).mapDerivedCategory.obj (koszulDerived f))⟦n⟧ ⟶ E), a = 0 := by
  let W := ⨆ i, (Spec A).basicOpen ((Scheme.ΓSpecIso A).inv (f i))
  let j := W.ι
  let K := (tilde.functor A).mapDerivedCategory.obj (koszulDerived f)
  have hK := isZero_derivedRestrict_tilde_koszulDerived f
  have hShift (n : ℤ) : IsZero (j.derivedRestrict.obj (K⟦n⟧)) :=
    ((shiftFunctor _ n).map_isZero hK).of_iso ((j.derivedRestrict.commShiftIso n).app K)
  have hDirect (B : DerivedCategory W.toScheme.Modules) (n : ℤ)
      (a : K⟦n⟧ ⟶ j.totalDirectImage.obj B) : a = 0 := by
    apply (j.derivedRestrictAdjunction.homEquiv _ _).symm.injective
    rw [j.derivedRestrictAdjunction.homAddEquiv_symm_zero]
    exact (hShift n).eq_of_src _ _
  constructor
  · intro hη n a
    rw [← cancel_mono (j.derivedRestrictAdjunction.unit.app E), zero_comp]
    exact hDirect _ n _
  · intro h
    have hcompact : IsCompact (W : Set (Spec A)) := by
      rw [TopologicalSpace.Opens.coe_iSup]
      exact isCompact_iUnion fun i ↦ ((isAffineOpen_top (Spec A)).basicOpen _).isCompact
    let : CompactSpace W.toScheme := isCompact_iff_compactSpace.mp hcompact
    let η := j.derivedRestrictAdjunction.unit.app E
    obtain ⟨C, g, δ, hT⟩ := distinguished_cocone_triangle η
    have hC : DQCoh (Spec A) C := (DQCoh (Spec A)).ext_of_isTriangulatedClosed₃ _ hT hE
      (j.totalDirectImage_mem_DQCoh (DQCoh.restrict j hE))
    have hCZ : IsZero (j.derivedRestrict.obj C) :=
      (Triangle.isZero₃_iff_isIso₁ _ (j.derivedRestrict.map_distinguished _ hT)).2
        (j.isIso_derivedRestrict_map_unit E)
    apply (Triangle.isZero₃_iff_isIso₁ _ hT).1
    apply isZero_of_forall_shift_hom_eq_zero_tilde_koszulDerived f hC hCZ
    intro n a
    have hδ : a ≫ δ = 0 := by
      apply (forall_shift_hom_eq_zero_iff (K⟦n⟧) E (a := -1) (b := 1) (by omega)).1
      intro b
      rw [← cancel_epi ((shiftFunctorAdd _ n (-1 : ℤ)).hom.app K), comp_zero]
      exact h (n - 1) _
    obtain ⟨b, rfl⟩ := Triangle.coyoneda_exact₃ _ hT a hδ
    rw [hDirect _ n b, zero_comp]

end

omit [HasDerivedCategory (ModuleCat.{u} A)] in
/-- The structure sheaf in degree zero detects vanishing in the derived category of
quasi-coherent complexes on the spectrum. This is the case of an empty Koszul family. -/
theorem isZero_iff_forall_shift_hom_eq_zero_single_unit
    (E : DerivedCategory (Spec A).Modules) (hE : DQCoh (Spec A) E) :
    IsZero E ↔ ∀ (n : ℤ)
      (a : ((singleFunctor (Spec A).Modules 0).obj
        (SheafOfModules.unit _))⟦n⟧ ⟶ E), a = 0 := by
  refine ⟨fun hz _ a ↦ hz.eq_of_tgt a 0, fun h ↦ ?_⟩
  let := IsGrothendieckAbelian.hasDerivedCategory (ModuleCat.{u} A)
  let f : Fin 0 → A := Fin.elim0
  let W := ⨆ i, (Spec A).basicOpen ((Scheme.ΓSpecIso A).inv (f i))
  let := IsGrothendieckAbelian.hasDerivedCategory W.toScheme.Modules
  have hW : W = ⊥ := iSup_of_empty _
  have : IsEmpty W.toScheme := by
    rw [hW]
    exact ⟨fun x ↦ x.property⟩
  have hz : IsZero (W.ι.derivedRestrict.obj E) :=
    (isZero_iff_forall_isZero_homologyFunctor_obj _).2 fun n ↦
      Scheme.Modules.isZero_of_isEmpty _
  apply isZero_of_forall_shift_hom_eq_zero_tilde_koszulDerived f hE hz
  intro n a
  let e := (shiftFunctor _ n).mapIso (tildeKoszulDerivedIsoSingle f)
  rw [← cancel_epi e.inv, comp_zero]
  exact h n _

end TauCeti.AlgebraicGeometry.Coherent
