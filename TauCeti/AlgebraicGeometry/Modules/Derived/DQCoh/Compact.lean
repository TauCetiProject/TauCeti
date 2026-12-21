/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Basic
public import TauCeti.CategoryTheory.Preadditive.Compact.Basic
public import TauCeti.AlgebraicGeometry.Modules.Unit
import TauCeti.AlgebraicGeometry.Modules.Clopen
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

/-!
# Compactness in the derived category of quasi-coherent complexes

If a scheme admits a disjoint open cover with infinitely many nonempty members,
its structure sheaf in degree zero is not compact in `D_QCoh`
(`AlgebraicGeometry.Scheme.Modules.not_compact_unit_of_infinite_disjoint_cover`).
-/

public section

open CategoryTheory Limits DerivedCategory AlgebraicGeometry
  TauCeti TauCeti.AlgebraicGeometry.Coherent

universe u

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry.Scheme.Modules in
open scoped Function in
/-- If infinitely many members of a disjoint open cover are nonempty, the structure sheaf in degree
zero is not compact in `D_QCoh`: it is the coproduct of its restrictions pushed forward from the
individual opens. -/
theorem not_compact_unit_of_infinite_disjoint_cover {X : Scheme.{u}}
    [HasDerivedCategory.{u} X.Modules] {J : Type u} (U : J → X.Opens)
    (hcover : ⨆ j, U j = ⊤) (hdisj : Pairwise (Disjoint on U))
    (hinfinite : Set.Infinite {j | Nonempty (U j).toScheme}) :
    ¬ IsCompactForCoproducts (⟨(singleFunctor X.Modules 0).obj (unit X),
      (DQCoh.singleFunctor_obj_mem_iff _ 0).2 inferInstance⟩ : (DQCoh X).FullSubcategory) := by
  classical
  let M := unit X
  let R (i : J) := restrictFunctor (U i).ι
  let F (i : J) := (pushforward (U i).ι).obj ((R i).obj M)
  have hqc (i : J) : (F i).IsQuasicoherent := by
    have : IsClosedImmersion (U i).ι :=
      TauCeti.AlgebraicGeometry.isClosedImmersion_ι_of_pairwiseDisjoint_iSup_eq_top U hcover hdisj i
    exact Scheme.Modules.isQuasicoherent_pushforward ((R i).obj M) (U i).ι
  let S := singleFunctor X.Modules 0
  have : PreservesColimitsOfShape (Discrete J) S :=
    preservesColimitsOfShape_of_natIso (singleFunctorIsoCompQ X.Modules 0).symm
  let K (i : J) : (DQCoh X).FullSubcategory :=
    ⟨S.obj (F i), (DQCoh.singleFunctor_obj_mem_iff _ 0).2 (hqc i)⟩
  let e : (DQCoh X).ι.obj (∐ K) ≅ S.obj M :=
    PreservesCoproduct.iso (DQCoh X).ι K ≪≫ (PreservesCoproduct.iso S F).symm ≪≫
      S.mapIso (clopenCoverCoproductIso U hcover hdisj M).symm
  let e' : (∐ K) ≅ (⟨S.obj M, (DQCoh.singleFunctor_obj_mem_iff _ 0).2 inferInstance⟩ :
      (DQCoh X).FullSubcategory) := (DQCoh X).fullyFaithfulι.preimageIso e
  intro h
  apply not_isCompactForCoproducts_sigma K _ (h.of_iso e'.symm)
  refine hinfinite.mono fun i hi hzero ↦ ?_
  have : Nonempty (U i).toScheme := hi
  have hF := IsZero.of_full_of_faithful_of_isZero S (F i) ((DQCoh X).ι.map_isZero hzero)
  have hM := ((R i).map_isZero hF).of_iso
    (asIso ((restrictAdjunction (U i).ι).counit.app ((R i).obj M))).symm
  exact not_isZero_unit (U i).toScheme (hM.of_iso (restrictUnitIso (U i).ι).symm)

end AlgebraicGeometry.Scheme.Modules
