/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Topology.Connected.LocallyPathConnected
public import TauCeti.Algebra.Category.ModuleCat.FilteredColimits
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Universe
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.Topology.Sheaves.Cohomology.Instances
public import TauCeti.AlgebraicTopology.Cohomology.Sheaf
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Zero
import TauCeti.AlgebraicTopology.Cohomology.Point
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import TauCeti.CategoryTheory.Sites.ExactImageSieve
import TauCeti.Topology.Sheaves.Stalks
import TauCeti.Topology.Homotopy.LocallyContractible

/-!
# Local exactness of singular cochain sheaves

On a locally contractible space, the sheafified singular cochain complex is exact in positive
degrees. Sheafification commutes with homology, and a nullhomotopic neighborhood inclusion
annihilates positive-degree cohomology classes.

The constant-sheaf augmentation is a quasi-isomorphism on a locally contractible space. Its
degree-zero comparison only requires local path-connectedness.

Adapted from Paul-Lez/HodgeConjecture at commit 2ead713179628a3c738197d5996f51c8a9c886ac,
`HodgeConjecture/Lemmas/AlgebraicGeometry/Cohomology/SingularComparison.lean` and
`HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Sheaf/CochainResolution.lean`.
The degree-zero comparison is adapted from
[HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Sheaf/Cochain.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Sheaf/Cochain.lean).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u v r

namespace TopCat

variable {C : Type v} [Category.{u} C] [HasCoproducts.{u} C] [Abelian C]
  (X : TopCat.{u}) (R : C) (k : Type r) [Ring k] [Linear k C] (M : C)

/-- Sheafified singular cochains have zero positive-degree homology on a locally contractible
space. -/
theorem isZero_singularCochainSheafComplex_homology_of_locallyContractible
    (hX : LocallyContractibleSpace X) {n : ℕ} (hn : n ≠ 0) :
    IsZero ((X.singularCochainSheafComplex R k M).homology n) := by
  let K := X.singularCochainPresheafComplex R k M
  let F := presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)
  rw [singularCochainSheafComplex_def]
  apply ((K.sc n).mapHomologyIso F).isZero_iff.mpr
  refine (Presheaf.isZero_presheafToSheaf_obj_iff _).2 fun x U s hx ↦ ?_
  obtain ⟨W, hWU, hxW, hW⟩ := hX x U (U.isOpen.mem_nhds hx)
  obtain ⟨V, hVW, hVopen, hxV⟩ := mem_nhds_iff.mp hxW
  let V' : Opens X := ⟨V, hVopen⟩
  have hVU : V' ≤ U := hVW.trans hWU
  let i : V' ⟶ U := homOfLE hVU
  refine ⟨V', hVU, hxV, ?_⟩
  -- The composite of subtype inclusions is definitionally the continuous map induced by i.
  have hi : ((Opens.toTopCat X).map i).hom.Nullhomotopic :=
    hW.comp_left (ContinuousMap.inclusion hVW)
  -- Transport the neighborhood restriction through the objectwise cohomology comparison.
  let e := K.asFunctorCompHomologyFunctorIso n
  let a (T : Opens X) : K.asFunctor.obj (op T) ≅
      ((Opens.toTopCat X).obj T).singularCochainComplex R k M :=
    eqToIso (X.singularCochainPresheafComplex_evaluation_obj R k M T)
  have hcomm : K.asFunctor.map i.op ≫ (a V').hom =
      (a U).hom ≫ singularCochainComplexMap ((Opens.toTopCat X).map i) := by
    simp only [a, K]
    exact X.singularCochainPresheafComplex_asFunctor_map R k M i
  have hmap : HomologicalComplex.homologyMap (K.asFunctor.map i.op) n = 0 := by
    rw [← cancel_mono (HomologicalComplex.homologyMap (a V').hom n), zero_comp,
      ← HomologicalComplex.homologyMap_comp, hcomm, HomologicalComplex.homologyMap_comp]
    -- Fold the native singular cohomology map abbreviation.
    change _ ≫ TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      ((Opens.toTopCat X).map i) n = 0
    rw [singularCohomologyMap_eq_zero_of_nullhomotopic hi hn, comp_zero]
  have hrestrict : ((K.sc n).homology).map i.op = 0 := by
    rw [← HomologicalComplex.homology]
    rw [← cancel_epi (e.hom.app (op U)), comp_zero, ← e.hom.naturality]
    rw [Functor.comp_map, HomologicalComplex.homologyFunctor_map]
    rw [hmap, zero_comp]
  rw [hrestrict]
  -- View the concrete-category projection as the ModuleCat morphism's underlying linear map.
  change (0 : ((K.sc n).homology.obj (op U)) ⟶
    ((K.sc n).homology.obj (op V'))).hom s = 0
  rw [ModuleCat.hom_zero, LinearMap.zero_apply]

/-- The constant-sheaf augmentation is a quasi-isomorphism in each positive degree on a locally
contractible space. -/
theorem quasiIsoAt_succ_constantToSingularCochainSheafComplex_of_locallyContractible
    (hX : LocallyContractibleSpace X) (n : ℕ) :
    QuasiIsoAt (X.constantToSingularCochainSheafComplex R k M) (n + 1) := by
  exact (quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _)).2 <|
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      (isZero_singularCochainSheafComplex_homology_of_locallyContractible
        X R k M hX (Nat.succ_ne_zero n))

end TopCat

section DegreeZero

open scoped Simplicial

universe w

namespace TopCat

variable {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Preadditive C]
  (X : TopCat.{u}) (R : C) (k : Type r) [Ring k] [Linear k C] (M : C)

/-- On a path-connected open set, each closed singular zero-cochain has a constant value. -/
theorem exists_singularCochainPresheafAugmentation_eq (U : Opens X) [PathConnectedSpace U]
    (φ : ((X.singularCochainPresheafComplex R k M).X 0).obj (op U))
    (hφ : ((X.singularCochainPresheafComplex R k M).d 0 1).app (op U) φ = 0) :
    ∃ e : R ⟶ M, (X.singularCochainPresheafAugmentation R k M).app (op U) e = φ := by
  -- The TopCat object of an open set has precisely the subtype U as its underlying space.
  let : PathConnectedSpace ((Opens.toTopCat X).obj U) :=
    show PathConnectedSpace U from inferInstance
  obtain ⟨e, he⟩ := SSet.exists_constCochain_eq_of_isPreconnected
    (toSSet.obj ((Opens.toTopCat X).obj U))
    ((X.singularCochainPresheafSectionEquiv R k M U 0) φ) (by
      have h := congrArg (X.singularCochainPresheafSectionEquiv R k M U 1) hφ
      simpa only [singularCochainPresheafComplex_d_app_apply, map_zero] using h)
  refine ⟨e, ?_⟩
  apply (X.singularCochainPresheafSectionEquiv R k M U 0).injective
  exact (X.singularCochainPresheafAugmentation_app_apply R k M U e).trans he

/-- Constant zero-cochains determine their coefficient on each nonempty open set. -/
theorem singularCochainPresheafAugmentation_app_injective (U : Opens X) [Nonempty U] :
    Function.Injective ((X.singularCochainPresheafAugmentation R k M).app (op U)) := by
  intro e f h
  let x : (toSSet.obj ((Opens.toTopCat X).obj U)) _⦋0⦌ :=
    (toSSetObj₀Equiv (X := (Opens.toTopCat X).obj U)).symm (Classical.arbitrary U)
  have he := congrArg (X.singularCochainPresheafSectionEquiv R k M U 0) h
  -- The section carriers of the constant presheaf and linear Yoneda are definitionally equal.
  erw [singularCochainPresheafAugmentation_app_apply,
    singularCochainPresheafAugmentation_app_apply] at he
  simpa only [SSet.ιChainComplex_constCochain] using
    congrArg (fun φ ↦ (toSSet.obj ((Opens.toTopCat X).obj U)).ιChainComplex x ≫ φ) he

/-- On a locally path-connected space, a closed singular zero-cochain restricts to a constant
cochain on some open neighborhood of each point of its domain. -/
theorem exists_locally_singularCochainPresheafAugmentation_eq [LocallyPathConnectedSpace X]
    (x : X) (U : Opens X) (hx : x ∈ U)
    (φ : ((X.singularCochainPresheafComplex R k M).X 0).obj (op U))
    (hφ : ((X.singularCochainPresheafComplex R k M).d 0 1).app (op U) φ = 0) :
    ∃ (V : Opens X), x ∈ V ∧ ∃ (i : V ⟶ U) (e : R ⟶ M),
      (X.singularCochainPresheafAugmentation R k M).app (op V) e =
        ((X.singularCochainPresheafComplex R k M).X 0).map i.op φ := by
  let V : Opens X := ⟨pathComponentIn U x, U.is_open'.pathComponentIn x⟩
  have hxV : x ∈ V := mem_pathComponentIn_self hx
  let i : V ⟶ U := homOfLE pathComponentIn_subset
  let : PathConnectedSpace V :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_pathComponentIn hx)
  obtain ⟨e, he⟩ := X.exists_singularCochainPresheafAugmentation_eq R k M V
    (((X.singularCochainPresheafComplex R k M).X 0).map i.op φ) (by
      rw [NatTrans.naturality_apply, hφ, map_zero])
  exact ⟨V, hxV, i, e, he⟩

end TopCat

namespace TopCat

variable {C : Type v} [Category.{u} C] [HasCoproducts.{u} C] [Preadditive C]
  (X : TopCat.{u}) (R : C) (k : Type r) [Ring k] [Linear k C] (M : C)

private noncomputable def augmentedSingularZeroCochains :
    ShortComplex (X.Presheaf (ModuleCat.{u} k)) :=
  ShortComplex.mk (X.singularCochainPresheafAugmentation R k M)
    ((X.singularCochainPresheafComplex R k M).d 0 1)
    (X.singularCochainPresheafAugmentation_comp_d R k M)

private theorem augmentedSingularZeroCochains_sheaf_exact [LocallyPathConnectedSpace X] :
    ((augmentedSingularZeroCochains X R k M).map
      (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k))).Exact := by
  let J := Opens.grothendieckTopology X
  let S := augmentedSingularZeroCochains X R k M
  let G := forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u}
  let H := (Functor.whiskeringRight (Opens X)ᵒᵖ _ _).obj G
  let L := sheafCompose J G
  let := GrothendieckTopology.instPreservesSheafification J G
  let e := sheafComposeNatIso J G (sheafificationAdjunction J _) (sheafificationAdjunction J _)
  have h : ((S.map H).map (presheafToSheaf J AddCommGrpCat.{u})).Exact := by
    apply (ShortComplex.exact_map_presheafToSheaf_iff (S.map H)).2
    -- The image sieve covers because each point has a neighborhood on which the
    -- closed cochain is in the image of the constant augmentation.
    intro U φ hφ x hx
    obtain ⟨V, hxV, i, a, ha⟩ :=
      X.exists_locally_singularCochainPresheafAugmentation_eq R k M x U hx φ hφ
    exact ⟨V, i, ⟨a, ha⟩, hxV⟩
  have h' : ((S.map (presheafToSheaf J (ModuleCat.{u} k))).map L).Exact :=
    ShortComplex.exact_of_iso (S.mapNatIso e) h
  have : L.PreservesEpimorphisms :=
    Sheaf.preservesEpimorphisms_sheafCompose_forget₂_moduleCat_of_sheafify
  have : L.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels _
  exact (ShortComplex.exact_map_iff_of_faithful _ L).1 h'

private theorem singularCochainPresheafAugmentation_sheaf_mono :
    Mono ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).map
      (X.singularCochainPresheafAugmentation R k M)) := by
  let α := X.singularCochainPresheafAugmentation R k M
  let : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) α := ⟨by
    intro U a b h x hx
    let : Nonempty U.unop := ⟨⟨x, hx⟩⟩
    have hab := X.singularCochainPresheafAugmentation_app_injective R k M U.unop h
    subst b
    exact ⟨U.unop, 𝟙 _, rfl, hx⟩⟩
  let : Sheaf.IsLocallyInjective
      ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).map α) :=
    (Presheaf.isLocallyInjective_presheafToSheaf_map_iff
      (Opens.grothendieckTopology X) α).2 inferInstance
  exact Sheaf.mono_of_isLocallyInjective _

/-- On a locally path-connected space, the constant-sheaf augmentation induces an isomorphism on
degree-zero cohomology. -/
theorem quasiIsoAt_zero_constantToSingularCochainSheafComplex
    [LocallyPathConnectedSpace X] :
    QuasiIsoAt (X.constantToSingularCochainSheafComplex R k M) 0 := by
  apply (X.quasiIsoAt_zero_constantToSingularCochainSheafComplex_iff R k M).2
  constructor
  · simpa only [augmentedSingularZeroCochains] using
      augmentedSingularZeroCochains_sheaf_exact X R k M
  · exact singularCochainPresheafAugmentation_sheaf_mono X R k M

end TopCat

namespace TopCat

variable {C : Type v} [Category.{u} C] [HasCoproducts.{u} C] [Abelian C]
  (X : TopCat.{u}) (R : C) (k : Type r) [Ring k] [Linear k C] (M : C)

/-- On a locally contractible space the constant-sheaf augmentation of singular cochains is a
quasi-isomorphism. -/
theorem quasiIso_constantToSingularCochainSheafComplex_of_locallyContractible
    (hX : LocallyContractibleSpace X) :
    QuasiIso (X.constantToSingularCochainSheafComplex R k M) := by
  let : LocallyPathConnectedSpace X := hX.locallyPathConnectedSpace
  refine ⟨fun n ↦ ?_⟩
  cases n with
  | zero => exact X.quasiIsoAt_zero_constantToSingularCochainSheafComplex R k M
  | succ n =>
    exact X.quasiIsoAt_succ_constantToSingularCochainSheafComplex_of_locallyContractible R k M hX n

end TopCat

end DegreeZero
