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
  -- Recover the degreewise sheafification from its public term and differential equations.
  have heq : X.singularCochainSheafComplex R k M =
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K := by
    apply HomologicalComplex.ext (funext (X.singularCochainSheafComplex_X R k M))
    intro i j _
    rw [singularCochainSheafComplex_d]
    simp [F, K]
  rw [heq]
  apply ((K.sc n).mapHomologyIso F).isZero_iff.mpr
  refine (Presheaf.isZero_presheafToSheaf_obj_iff _).2 fun x U s hx ↦ ?_
  obtain ⟨W, hWU, hxW, hW⟩ := hX x U (U.isOpen.mem_nhds hx)
  obtain ⟨V, hVW, hVopen, hxV⟩ := mem_nhds_iff.mp hxW
  let V' : Opens X := ⟨V, hVopen⟩
  have hVU : V' ≤ U := hVW.trans hWU
  let i : V' ⟶ U := homOfLE hVU
  refine ⟨V', hVU, hxV, ?_⟩
  have hi : ((Opens.toTopCat X).map i).hom.Nullhomotopic := by
    exact hW.comp_left (ContinuousMap.inclusion hVW)
  -- Transport the neighborhood restriction through the objectwise cohomology comparison.
  let e := K.asFunctorCompHomologyFunctorIso n
  let a (T : Opens X) : K.asFunctor.obj (op T) ≅
      ((Opens.toTopCat X).obj T).singularCochainComplex R k M :=
    eqToIso (X.singularCochainPresheafComplex_evaluation_obj R k M T)
  have hcomm : K.asFunctor.map i.op ≫ (a V').hom =
      (a U).hom ≫ singularCochainComplexMap ((Opens.toTopCat X).map i) := by
    ext j : 1
    simp only [HomologicalComplex.comp_f, HomologicalComplex.asFunctor_map_f, a, K]
    change _ ≫ (eqToHom (X.singularCochainPresheafComplex_evaluation_obj R k M V')).f j =
      (eqToHom (X.singularCochainPresheafComplex_evaluation_obj R k M U)).f j ≫ _
    rw [HomologicalComplex.eqToHom_f, HomologicalComplex.eqToHom_f,
      singularCochainPresheafComplex_X_map]
    simp
  have hmap : HomologicalComplex.homologyMap (K.asFunctor.map i.op) n = 0 := by
    rw [← cancel_mono (HomologicalComplex.homologyMap (a V').hom n), zero_comp,
      ← HomologicalComplex.homologyMap_comp, hcomm, HomologicalComplex.homologyMap_comp]
    change _ ≫ TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      ((Opens.toTopCat X).map i) n = 0
    rw [singularCohomologyMap_eq_zero_of_nullhomotopic hi hn, comp_zero]
  have hrestrict : (K.homology n).map i.op = 0 := by
    rw [← cancel_epi (e.hom.app (op U)), comp_zero, ← e.hom.naturality]
    change HomologicalComplex.homologyMap (K.asFunctor.map i.op) n ≫ _ = _
    rw [hmap, zero_comp]
  change (K.homology n).map i.op s = 0
  rw [hrestrict]
  rfl

end TopCat
