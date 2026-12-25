/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Basic
public import TauCeti.CategoryTheory.Preadditive.Compact.Basic
import TauCeti.AlgebraicGeometry.Modules.Clopen
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

/-!
# Compactness in the derived category of quasi-coherent complexes

Let `U j` be pairwise disjoint opens covering a scheme `X`. A quasi-coherent sheaf with nonzero
restriction to infinitely many of the `U j`, placed in any degree, is not compact in `D_QCoh`: it
is the coproduct of the pushforwards of its restrictions
(`AlgebraicGeometry.Scheme.Modules.not_isCompactForCoproducts_singleFunctor_obj_of_disjoint_cover`).
In particular, if infinitely many `U j` are nonempty, the structure sheaf is not compact.
-/

public section

open CategoryTheory Limits DerivedCategory AlgebraicGeometry
  TauCeti TauCeti.AlgebraicGeometry.Coherent

universe u

namespace AlgebraicGeometry.Scheme.Modules

open scoped Function

variable {X : Scheme.{u}} [HasDerivedCategory.{u} X.Modules] {J : Type u} (U : J → X.Opens)

open TauCeti.AlgebraicGeometry.Scheme.Modules in
/-- If a quasi-coherent sheaf has nonzero restriction to infinitely many members of a disjoint open
cover, then, placed in any degree, it is not compact in `D_QCoh`: it is the coproduct of its
restrictions pushed forward from the individual opens. -/
theorem not_isCompactForCoproducts_singleFunctor_obj_of_disjoint_cover
    (hcover : ⨆ j, U j = ⊤) (hdisj : Pairwise (Disjoint on U)) (M : X.Modules)
    [M.IsQuasicoherent] (n : ℤ)
    (hinfinite : Set.Infinite {j | ¬ IsZero ((restrictFunctor (U j).ι).obj M)}) :
    ¬ IsCompactForCoproducts (⟨(singleFunctor X.Modules n).obj M,
      (DQCoh.singleFunctor_obj_mem_iff _ n).2 inferInstance⟩ : (DQCoh X).FullSubcategory) := by
  let F (i : J) := (pushforward (U i).ι).obj ((restrictFunctor (U i).ι).obj M)
  have hqc (i : J) : (F i).IsQuasicoherent := by
    have : IsClosedImmersion (U i).ι :=
      TauCeti.AlgebraicGeometry.isClosedImmersion_ι_of_pairwiseDisjoint_iSup_eq_top U hcover hdisj i
    exact Scheme.Modules.isQuasicoherent_pushforward ((restrictFunctor (U i).ι).obj M) (U i).ι
  let S := singleFunctor X.Modules n
  have : PreservesColimitsOfShape (Discrete J) S :=
    preservesColimitsOfShape_of_natIso (singleFunctorIsoCompQ X.Modules n).symm
  let K (i : J) : (DQCoh X).FullSubcategory :=
    ⟨S.obj (F i), (DQCoh.singleFunctor_obj_mem_iff _ n).2 (hqc i)⟩
  let e : (DQCoh X).ι.obj (∐ K) ≅ S.obj M :=
    PreservesCoproduct.iso (DQCoh X).ι K ≪≫ (PreservesCoproduct.iso S F).symm ≪≫
      S.mapIso (clopenCoverCoproductIso U hcover hdisj M).symm
  let e' : (∐ K) ≅ (⟨S.obj M, (DQCoh.singleFunctor_obj_mem_iff _ n).2 inferInstance⟩ :
      (DQCoh X).FullSubcategory) := (DQCoh X).fullyFaithfulι.preimageIso e
  intro h
  apply not_isCompactForCoproducts_sigma K _ (h.of_iso e'.symm)
  refine hinfinite.mono fun i hi hzero ↦ ?_
  exact hi (IsZero.of_full_of_faithful_of_isZero (pushforward (U i).ι) _
    (IsZero.of_full_of_faithful_of_isZero S (F i) ((DQCoh X).ι.map_isZero hzero)))

/-- If infinitely many members of a disjoint open cover are nonempty, the structure sheaf, placed
in any degree, is not compact in `D_QCoh`. -/
theorem not_isCompactForCoproducts_unit_of_disjoint_cover_of_infinite_nonempty_members
    (hcover : ⨆ j, U j = ⊤) (hdisj : Pairwise (Disjoint on U)) (n : ℤ)
    (hinfinite : Set.Infinite {j | Nonempty (U j).toScheme}) :
    ¬ IsCompactForCoproducts (⟨(singleFunctor X.Modules n).obj (unit X),
      (DQCoh.singleFunctor_obj_mem_iff _ n).2 inferInstance⟩ : (DQCoh X).FullSubcategory) := by
  apply not_isCompactForCoproducts_singleFunctor_obj_of_disjoint_cover U hcover hdisj
  refine hinfinite.mono fun i hi hzero ↦ ?_
  have : Nonempty (U i).toScheme := hi
  exact not_isZero_unit (U i).toScheme (hzero.of_iso (restrictUnitIso (U i).ι).symm)

end AlgebraicGeometry.Scheme.Modules
