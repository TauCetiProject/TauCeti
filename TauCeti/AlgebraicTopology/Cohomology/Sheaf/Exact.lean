/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.LocallyContractible
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Universe
public import TauCeti.AlgebraicTopology.Cohomology.Sheaf
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.Topology.Sheaves.Stalks

/-!
# Local exactness of singular cochain sheaves

On a locally contractible space, the sheafified singular cochain complex is exact in positive
degrees. Sheafification commutes with homology, and a nullhomotopic neighborhood inclusion
annihilates positive-degree cohomology classes.

Adapted from Paul-Lez/HodgeConjecture at commit 2ead713179628a3c738197d5996f51c8a9c886ac,
`HodgeConjecture/Lemmas/AlgebraicGeometry/Cohomology/SingularComparison.lean` and
`HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Sheaf/CochainResolution.lean`.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u v

namespace TopCat

variable {C : Type v} [Category.{u} C] [HasCoproducts.{u} C] [Abelian C]
  (X : TopCat.{u}) (R : C) (k : Type u) [Ring k] [Linear k C] (M : C)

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
theorem constantToSingularCochainSheafComplex_quasiIsoAt_succ_of_locallyContractible
    (hX : LocallyContractibleSpace X) (n : ℕ) :
    QuasiIsoAt (X.constantToSingularCochainSheafComplex R k M) (n + 1) := by
  exact (quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _)).2 <|
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      (isZero_singularCochainSheafComplex_homology_of_locallyContractible
        X R k M hX (Nat.succ_ne_zero n))

end TopCat
