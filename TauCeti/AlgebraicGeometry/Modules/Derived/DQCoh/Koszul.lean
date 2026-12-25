/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.Affine.BasicOpen
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.DirectImage
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Generator
import TauCeti.AlgebraicGeometry.Modules.Derived.Locality
import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Monoidal
import TauCeti.AlgebraicGeometry.Modules.Tilde.Monoidal
public import TauCeti.RingTheory.KoszulComplex.SupportedGenerator
import TauCeti.Algebra.Homology.DerivedCategory.Linear
import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck

/-!
# The Koszul criterion for the unit of open restriction

On the spectrum of a commutative ring, the derived tilde of the Koszul complex of a finite
family is a perfect object supported on the complement of the union of its basic opens.
Its perfectness follows from `koszulDerived.isPerfect` and
`Scheme.Modules.isPerfect_mapDerivedCategory_tilde_obj` in
`TauCeti.AlgebraicGeometry.Modules.Perfect.Basic`.
The object is the underlying object of the image of `koszulDerived f` under
`(DQCoh.affineEquiv A).functor`, by `DQCoh.affineEquiv_functor_obj_obj`. It detects zero objects
among complexes with quasi-coherent cohomology supported on that complement.

Consequently the unit of the adjunction between derived restriction to the union and total
direct image is an isomorphism at a complex with quasi-coherent cohomology precisely when
all maps from the integer shifts of the Koszul object to the complex vanish.

Every quasi-compact open `W` of `Spec A` is such a union
(`TauCeti.AlgebraicGeometry.Coherent.exists_fin_iSup_basicOpen_eq_of_isCompact`), so some perfect
object vanishes on `W`
and detects zero among the objects of `D_QCoh(𝒪_{Spec A})` vanishing on `W`
(`TauCeti.AlgebraicGeometry.Coherent.exists_isPerfect_isZero_derivedRestrict_of_isCompact`).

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

/-- For the empty family, the Koszul object on the spectrum is the structure sheaf in degree
zero. -/
private def tildeKoszulDerivedIsoSingle (f : Fin 0 → A) :
    (tilde.functor A).mapDerivedCategory.obj (koszulDerived f) ≅
      (singleFunctor (Spec A).Modules 0).obj (SheafOfModules.unit _) :=
  (tilde.functor A).mapDerivedCategory.mapIso (koszulDerived.isoSingle f) ≪≫
    (tilde.functor A).mapDerivedUnitIso.symm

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
theorem isIso_derivedRestrictAdjunction_unit_app_iff_forall_shift_hom_eq_zero_tilde_koszulDerived
    (E : DerivedCategory (Spec A).Modules) (hE : DQCoh (Spec A) E) :
    IsIso ((⨆ i, (Spec A).basicOpen
      ((Scheme.ΓSpecIso A).inv (f i))).ι.derivedRestrictAdjunction.unit.app E) ↔
      ∀ (n : ℤ)
        (a : ((tilde.functor A).mapDerivedCategory.obj (koszulDerived f))⟦n⟧ ⟶ E), a = 0 := by
  let W := ⨆ i, (Spec A).basicOpen ((Scheme.ΓSpecIso A).inv (f i))
  have hcompact : IsCompact (W : Set (Spec A)) := by
    rw [TopologicalSpace.Opens.coe_iSup]
    exact isCompact_iUnion fun i ↦ ((isAffineOpen_top (Spec A)).basicOpen _).isCompact
  let : CompactSpace W.toScheme := isCompact_iff_compactSpace.mp hcompact
  exact W.ι.isIso_derivedRestrictAdjunction_unit_app_iff_forall_shift_hom_eq_zero
    (isZero_derivedRestrict_tilde_koszulDerived f)
    (fun _ ↦ isZero_of_forall_shift_hom_eq_zero_tilde_koszulDerived f) hE

end

omit [HasDerivedCategory (ModuleCat.{u} A)] in
/-- The structure sheaf in degree zero detects vanishing in the derived category of
quasi-coherent complexes on the spectrum. This is the case of an empty Koszul family. -/
theorem isZero_iff_forall_shift_hom_eq_zero_singleFunctor_unit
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
    exact ⟨fun x ↦ TopologicalSpace.Opens.mem_bot.1 x.property⟩
  apply isZero_of_forall_shift_hom_eq_zero_tilde_koszulDerived f hE
    (Scheme.Modules.isZero_derivedCategory_of_isEmpty _)
  intro n a
  let e := (shiftFunctor _ n).mapIso (tildeKoszulDerivedIsoSingle f)
  rw [← cancel_epi e.inv, comp_zero]
  exact h n _

omit [HasDerivedCategory (Spec A).Modules] [HasDerivedCategory (ModuleCat.{u} A)] in
/-- A quasi-compact open `W` of `Spec A` is the union of the basic opens of a finite family of
elements of `A`, so it has the form of the unions in the Koszul criterion above. -/
theorem exists_fin_iSup_basicOpen_eq_of_isCompact (W : (Spec A).Opens)
    (hW : IsCompact (W : Set (Spec A))) :
    ∃ (r : ℕ) (f : Fin r → A), ⨆ i, (Spec A).basicOpen ((Scheme.ΓSpecIso A).inv (f i)) = W := by
  obtain ⟨s, hs⟩ := (isAffineOpen_top (Spec A)).exists_finset_sup_basicOpen_eq hW le_top
  refine ⟨s.card, fun i ↦ (Scheme.ΓSpecIso A).hom (s.equivFin.symm i).val.val, Eq.trans ?_ hs⟩
  rw [Finset.sup_eq_iSup, iSup_subtype', ← s.equivFin.symm.iSup_comp]
  simp only [Iso.hom_inv_id_apply]

omit [HasDerivedCategory (ModuleCat.{u} A)] in
/-- **Koszul objects of quasi-compact opens** (affine case of Stacks, Lemma 36.15.2, Tag 09IR). For
a quasi-compact open `W` of `Spec A`, some perfect object `K` of `D(𝒪_{Spec A})` vanishes on `W`
and detects zero among the objects of `D_QCoh(𝒪_{Spec A})` vanishing on `W`: such an object
receiving no nonzero morphism from a shift of `K` is zero. -/
theorem exists_isPerfect_isZero_derivedRestrict_of_isCompact (W : (Spec A).Opens)
    (hW : IsCompact (W : Set (Spec A))) [HasDerivedCategory.{w''} W.toScheme.Modules] :
    ∃ K, Scheme.Modules.isPerfect (Spec A) K ∧ IsZero (W.ι.derivedRestrict.obj K) ∧
      ∀ N, DQCoh (Spec A) N → IsZero (W.ι.derivedRestrict.obj N) →
        (∀ (n : ℤ) (a : K⟦n⟧ ⟶ N), a = 0) → IsZero N := by
  obtain ⟨r, f, rfl⟩ := exists_fin_iSup_basicOpen_eq_of_isCompact W hW
  let := HasDerivedCategory.standard (ModuleCat.{u} A)
  exact ⟨_, Scheme.Modules.isPerfect_mapDerivedCategory_tilde_obj (koszulDerived.isPerfect f),
    isZero_derivedRestrict_tilde_koszulDerived f,
    fun _ hN hNW h ↦ isZero_of_forall_shift_hom_eq_zero_tilde_koszulDerived f hN hNW h⟩

end TauCeti.AlgebraicGeometry.Coherent
