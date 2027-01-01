/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Acyclic
public import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
public import TauCeti.Algebra.Coalgebra.Comodule.Hochschild.FixedResolution
public import TauCeti.Algebra.Coalgebra.Comodule.Hochschild.Functoriality
public import TauCeti.CategoryTheory.Abelian.AcyclicResolution

/-!
# Hochschild cohomology computes the derived functors of invariants

Let `H` be a bialgebra over a commutative ring `R`, flat as an `R`-module. The invariants
`M ↦ Mᴴ = {m | ρ m = m ⊗ 1}` form a left exact functor from right `H`-comodules to `R`-modules
(`TauCeti.ComoduleCat.fixedFunctor`). Comodules over a flat coalgebra form an abelian category
with enough injectives, so this functor has right derived functors `Rⁿ(-)ᴴ`. For the coordinate
algebra `H = O(G)` of a flat affine group scheme these are the rational cohomology groups
`Hⁿ(G, M)`. This file identifies them with the cohomology of the Hochschild complex
`M → M ⊗ H → M ⊗ H ⊗ H → ⋯`:

`Rⁿ(-)ᴴ (M) ≅ Hⁿ(H, M)` (`TauCeti.Comodule.Cohomology.rightDerivedFixedFunctorIso`).

The proof follows Jantzen. The comodules with vanishing positive-degree Hochschild cohomology form
a class adapted to the invariants functor in the sense of
`TauCeti/CategoryTheory/Abelian/AcyclicResolution.lean`: it contains the cofree comodules, hence
the injective comodules, which are direct summands of cofree ones; the long exact sequence keeps it
closed under cokernels of monomorphisms; and it makes the invariants exact, the connecting map to
`H¹` being zero. The cobar resolution `M → M ⊗ H → M ⊗ H ⊗ H → ⋯` is a resolution of `M` by cofree
comodules, and its invariants are the Hochschild complex of `M`
(`TauCeti.Comodule.Cohomology.hochschildComplexIsoFixedCobarResolution` in
`TauCeti.Algebra.Coalgebra.Comodule.Hochschild.FixedResolution`). Injective acyclicity is
`TauCeti.Comodule.Cohomology.isZero_cohomology_succ_of_injective` in
`TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Acyclic`.

No flatness or finiteness is imposed on the coefficient comodule. Its carrier universe
contains those of both the base ring and
coalgebra, as required by the enough-injectives instance.

## Main definitions and results

* `TauCeti.Comodule.Cohomology.cochainComplexFunctorIsoFixedCobar`: the Hochschild complex is
  naturally isomorphic to the invariants of the cobar resolution.
* `TauCeti.Comodule.Cohomology.rightDerivedFixedFunctorIso`: `Rⁿ(-)ᴴ (M) ≅ Hⁿ(H, M)`.
* `TauCeti.Comodule.Cohomology.rightDerivedFixedFunctorNatIso`: the comparison is natural in
  the coefficient comodule.
* `TauCeti.Comodule.Cohomology.rightDerivedFixedFunctorIso_hom_comp_homologyMap`:
  characterization through an augmentation-preserving map to an injective resolution.
* `toRightDerivedZero_comp_rightDerivedFixedFunctorIso_hom_comp_cohomologyZeroIso_hom` (in
  `TauCeti.Comodule.Cohomology`): agreement with the invariants identification in degree zero.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part I, §§3.9, 4.2, 4.14–4.16.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

namespace TauCeti.Comodule.Cohomology

universe u v w

/-! ### The invariant cobar complex -/

section FixedCobar

variable (R : Type u) [CommRing R] (H : Type v)

attribute [local instance] cofree

variable [Semiring H] [Bialgebra R H]

/-- The invariant complex of the cobar resolution is naturally the Hochschild complex.
The identification sends each cochain to its tensor with the unit in the final factor. -/
noncomputable def cochainComplexFunctorIsoFixedCobar :
    cochainComplexFunctor.{u, v, w} R H ≅
      cobarResolutionFunctor.{u, v, w} R H ⋙
        (ComoduleCat.fixedFunctor R H).mapHomologicalComplex _ :=
  NatIso.ofComponents (fun M ↦ hochschildComplexIsoFixedCobarResolution.{u, v, max v w} R H M) (by
    intro M N f
    apply HomologicalComplex.Hom.ext
    funext n
    -- The two complexes are the Hochschild complex and the fixed cobar resolution.
    change (cochainComplexMap f ≫ (hochschildComplexIsoFixedCobarResolution R H N).hom).f n =
      ((hochschildComplexIsoFixedCobarResolution R H M).hom ≫
        ((ComoduleCat.fixedFunctor R H).mapHomologicalComplex _).map
          (cobarResolutionMap (ComoduleCat.hom R H f))).f n
    simp only [HomologicalComplex.comp_f, cochainComplexMap_f,
      hochschildComplexIsoFixedCobarResolution_hom_f, Functor.mapHomologicalComplex_map_f,
      cobarResolutionMap_f]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    -- Evaluate the bundled composites on the underlying Hochschild cochain.
    change hochschildCochains.{u, v, max v w} R H M n at x
    change
      ((ComoduleCat.fixedFunctorObjCofreeIso R H (hochschildCochains R H N n)).hom.hom
        (cochainsMap f n x)).val =
      (((ComoduleCat.fixedFunctor R H).map
        (ComoduleCat.ofHom R H (Hom.cofreeMap (cochainsMap f n)))).hom
          ((ComoduleCat.fixedFunctorObjCofreeIso R H (hochschildCochains R H M n)).hom.hom x)).val
    rw [ComoduleCat.coe_fixedFunctor_map_hom_apply, ComoduleCat.ofHom_apply, Hom.cofreeMap_apply,
      ComoduleCat.coe_fixedFunctorObjCofreeIso_hom_apply,
      ComoduleCat.coe_fixedFunctorObjCofreeIso_hom_apply, LinearMap.rTensor_tmul])

/-- The natural comparison at a comodule is the cofree-invariants comparison. -/
@[simp]
theorem cochainComplexFunctorIsoFixedCobar_app (M : ComoduleCat.{u, v, max v w} R H) :
    (cochainComplexFunctorIsoFixedCobar R H).app M =
      hochschildComplexIsoFixedCobarResolution.{u, v, max v w} R H M := (rfl)

/-- The component of the natural comparison to the invariant cobar complex is the corresponding
objectwise map. -/
@[simp]
theorem cochainComplexFunctorIsoFixedCobar_hom_app
    (M : ComoduleCat.{u, v, max v w} R H) :
    (cochainComplexFunctorIsoFixedCobar R H).hom.app M =
      (hochschildComplexIsoFixedCobarResolution.{u, v, max v w} R H M).hom :=
  congrArg Iso.hom (cochainComplexFunctorIsoFixedCobar_app R H M)

/-- The component of the natural comparison from the invariant cobar complex is the corresponding
objectwise map. -/
@[simp]
theorem cochainComplexFunctorIsoFixedCobar_inv_app
    (M : ComoduleCat.{u, v, max v w} R H) :
    (cochainComplexFunctorIsoFixedCobar R H).inv.app M =
      (hochschildComplexIsoFixedCobarResolution.{u, v, max v w} R H M).inv :=
  congrArg Iso.inv (cochainComplexFunctorIsoFixedCobar_app R H M)

end FixedCobar

section General

variable (R : Type u) [CommRing R] (H : Type v) [Semiring H] [Bialgebra R H]

/-! ### Comodules without positive-degree cohomology -/

attribute [local instance] cofree

variable [Module.Flat R H]

/-- The class of comodules with vanishing positive-degree Hochschild cohomology. It is adapted to
the invariants functor, and contains the cofree and the injective comodules. -/
private abbrev hochschildAcyclic : ObjectProperty (ComoduleCat.{u, v, max v w} R H) :=
  fun X ↦ ∀ n, IsZero (cohomology R H X (n + 1))

private instance : (hochschildAcyclic R H).IsClosedUnderIsomorphisms where
  of_iso e hX n := (hX n).of_iso ((cohomologyFunctor R H (n + 1)).mapIso e).symm

/-- In a short exact sequence `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` of comodules, if `M₁` and `M₂` have no
positive-degree Hochschild cohomology, neither has `M₃`. -/
private theorem hochschildAcyclic_X₃ (S : ShortComplex (ComoduleCat.{u, v, max v w} R H))
    (hS : S.ShortExact) (h₁ : hochschildAcyclic R H S.X₁) (h₂ : hochschildAcyclic R H S.X₂) :
    hochschildAcyclic R H S.X₃ := fun n ↦
  -- `Hⁿ⁺¹(M₂) ⟶ Hⁿ⁺¹(M₃) ⟶ Hⁿ⁺²(M₁)` is exact with zero ends.
  (mapShortComplex₃_exact hS (i := n + 1) rfl).isZero_X₂ ((h₂ n).eq_of_src _ _)
    ((h₁ (n + 1)).eq_of_tgt _ _)

end General

/-! ### The comparison -/

section Comparison

attribute [local instance] cofree

variable (R : Type u) [CommRing R] (H : Type v) [Semiring H] [Bialgebra R H] [Module.Flat R H]
variable (M : Type (max u v w)) [AddCommGroup M] [Module R M] [Comodule R H M]

omit [Module.Flat R H] in
private theorem hochschildAcyclic_cobarResolution_X (k : ℕ) :
    hochschildAcyclic.{u, v, max u v w} R H ((cobarResolution.{u, v, max u v w} R H M).X k) := by
  rw [cobarResolution_X]
  exact isZero_cohomology_succ_cofree.{u, v, max u v w} R H
    (hochschildCochains.{u, v, max u v w} R H M k)

/-- **Hochschild cohomology computes the derived functors of invariants.** For a comodule `M`
over a flat bialgebra `H`, the `n`-th right derived functor of the invariants `M ↦ Mᴴ` is the
Hochschild cohomology `Hⁿ(H, M)`. For the coordinate algebra of a flat affine group scheme `G`
this identifies the rational cohomology `Hⁿ(G, M)` with the cohomology of the complex of regular
cochains. The isomorphism is induced by the cobar resolution of `M`. -/
noncomputable def rightDerivedFixedFunctorIso (n : ℕ) :
    ((ComoduleCat.fixedFunctor.{u, v, max u v w} R H).rightDerived n).obj (ComoduleCat.of R H M) ≅
      cohomology.{u, v, max u v w} R H M n :=
  (ComoduleCat.fixedFunctor.{u, v, max u v w} R H).rightDerivedObjIsoOfResolution
    (hochschildAcyclic.{u, v, max u v w} R H)
      (fun X _ ↦ isZero_cohomology_succ_of_injective.{u, v, max u v w} R H X)
      (hochschildAcyclic_X₃.{u, v, max u v w} R H)
      (fun S hS h₁ _ ↦ shortExact_map_fixedFunctor.{u, v, max u v w} R H S hS (h₁ 0))
      (toCobarResolution.{u, v, max u v w} R H M)
      (hochschildAcyclic_cobarResolution_X R H M) n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (hochschildComplexIsoFixedCobarResolution.{u, v, max u v w} R H M).symm

/-- The computation of the derived functors of invariants by Hochschild cohomology is
natural in the coefficient comodule. -/
noncomputable def rightDerivedFixedFunctorNatIso (n : ℕ) :
    (ComoduleCat.fixedFunctor.{u, v, max u v w} R H).rightDerived n ≅
      cohomologyFunctor.{u, v, max u v w} R H n := by
  exact (ComoduleCat.fixedFunctor.{u, v, max u v w} R H).rightDerivedIsoOfResolution
    (hochschildAcyclic.{u, v, max u v w} R H)
    (fun X _ ↦ isZero_cohomology_succ_of_injective.{u, v, max u v w} R H X)
    (hochschildAcyclic_X₃.{u, v, max u v w} R H)
    (fun S hS h₁ _ ↦ shortExact_map_fixedFunctor.{u, v, max u v w} R H S hS (h₁ 0))
    (cobarResolutionFunctor.{u, v, max u v w} R H)
    (cobarResolutionAugmentation.{u, v, max u v w} R H)
    (fun X k ↦ hochschildAcyclic_cobarResolution_X.{u, v, w} R H X k) n ≪≫
      Functor.isoWhiskerRight (cochainComplexFunctorIsoFixedCobar.{u, v, max u v w} R H).symm
        (HomologicalComplex.homologyFunctor _ _ n)

/-- At each coefficient comodule the natural isomorphism is the comparison induced by
its cobar resolution. -/
@[simp]
theorem rightDerivedFixedFunctorNatIso_app (n : ℕ) (X : ComoduleCat.{u, v, max u v w} R H) :
    (rightDerivedFixedFunctorNatIso.{u, v, w} R H n).app X =
      rightDerivedFixedFunctorIso.{u, v, w} R H X n := by
  unfold rightDerivedFixedFunctorNatIso rightDerivedFixedFunctorIso
  rw [NatIso.trans_app]
  refine congrArg₂ (· ≪≫ ·) ?_ ?_
  · -- The natural resolution has the original cobar resolution as its object at `X`.
    -- Use the component formula directly so elaboration can unfold the functor composition.
    refine (Functor.rightDerivedIsoOfResolution_app _ _ _ _ _ _ _ _ n X).trans ?_
    -- The comparison uses the augmentation and its proof of being a quasi-isomorphism.
    congr 1
    exact cobarResolutionAugmentation_app R H X
  · apply Iso.ext
    -- Whiskering applies the homology functor to the inverse component in the cochain category.
    change (HomologicalComplex.homologyFunctor _ _ n).map
        ((cochainComplexFunctorIsoFixedCobar.{u, v, max u v w} R H).inv.app X) = _
    rw [cochainComplexFunctorIsoFixedCobar_inv_app]
    rfl

/-- The component of the natural comparison to Hochschild cohomology is the corresponding
objectwise map. -/
@[simp]
theorem rightDerivedFixedFunctorNatIso_hom_app
    (n : ℕ) (X : ComoduleCat.{u, v, max u v w} R H) :
    (rightDerivedFixedFunctorNatIso.{u, v, w} R H n).hom.app X =
      (rightDerivedFixedFunctorIso.{u, v, w} R H X n).hom :=
  congrArg Iso.hom (rightDerivedFixedFunctorNatIso_app R H n X)

/-- The component of the natural comparison from Hochschild cohomology is the corresponding
objectwise map. -/
@[simp]
theorem rightDerivedFixedFunctorNatIso_inv_app
    (n : ℕ) (X : ComoduleCat.{u, v, max u v w} R H) :
    (rightDerivedFixedFunctorNatIso.{u, v, w} R H n).inv.app X =
      (rightDerivedFixedFunctorIso.{u, v, w} R H X n).inv :=
  congrArg Iso.inv (rightDerivedFixedFunctorNatIso_app R H n X)

/-- The derived comparison is characterized by any augmentation-preserving map from the
cobar resolution to an injective resolution. -/
@[reassoc]
theorem rightDerivedFixedFunctorIso_hom_comp_homologyMap (n : ℕ)
    (I : InjectiveResolution (ComoduleCat.of R H M))
    (φ : cobarResolution.{u, v, max u v w} R H M ⟶ I.cocomplex)
    (hφ : toCobarResolution.{u, v, max u v w} R H M ≫ φ = I.ι) :
    (rightDerivedFixedFunctorIso R H M n).hom ≫
      HomologicalComplex.homologyMap
        (hochschildComplexIsoFixedCobarResolution.{u, v, max u v w} R H M).hom n ≫
      ((ComoduleCat.fixedFunctor.{u, v, max u v w} R H).mapHomologicalComplex _ ⋙
        HomologicalComplex.homologyFunctor _ _ n).map φ =
      (I.isoRightDerivedObj (ComoduleCat.fixedFunctor.{u, v, max u v w} R H) n).hom := by
  simp only [rightDerivedFixedFunctorIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    HomologicalComplex.homologyFunctor_map, Category.assoc]
  rw [← HomologicalComplex.homologyMap_comp_assoc, Iso.inv_hom_id,
    HomologicalComplex.homologyMap_id,
    Category.id_comp]
  exact Functor.rightDerivedObjIsoOfResolution_hom_comp_homologyMap _ _ _ _ _ _ _ n I φ hφ

/-- In degree zero, the derived comparison followed by the invariants identification is
inverse to the canonical map from invariants to their zeroth right derived functor. -/
@[reassoc (attr := simp)]
theorem toRightDerivedZero_comp_rightDerivedFixedFunctorIso_hom_comp_cohomologyZeroIso_hom
    (X : ComoduleCat.{u, v, max u v w} R H) :
    (ComoduleCat.fixedFunctor.{u, v, max u v w} R H).toRightDerivedZero.app X ≫
      (rightDerivedFixedFunctorIso R H X 0).hom ≫ (cohomologyZeroIso.{u, v, max u v w} R H X).hom =
        𝟙 _ := by
  simp only [rightDerivedFixedFunctorIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← Category.assoc, ← Category.assoc,
    Functor.toRightDerivedZero_app_comp_rightDerivedObjIsoOfResolution_hom,
    Category.assoc]
  rw [HomologicalComplex.homologyFunctor_map, Category.assoc,
    HomologicalComplex.homologyπ_naturality_assoc,
    ← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [coe_cohomologyZeroIso_hom_homologyπ]
  -- In degree zero the complex object is `X`; the cycle inclusion applied after its lift
  -- computes the underlying map. The identity on the fixed-functor object is pointwise identity.
  rw [← ModuleCat.comp_apply, HomologicalComplex.liftCycles_i]
  simp only [CochainComplex.fromSingle₀Equiv_apply_coe, toCobarResolution_f_zero,
    hochschildComplexIsoFixedCobarResolution_inv_f]
  -- The zero-degree objects are `X` and its cofree comodule. Unwrap the bundled composition
  -- and its identity to evaluate the cofree-invariants inverse on the restricted coaction.
  change (ComoduleCat.fixedFunctorObjCofreeIso.{u, v, max u v w} R H X).inv.hom
    (((ComoduleCat.fixedFunctor R H).map
      (ComoduleCat.ofHom (R := R) (C := H) (Hom.cofreeUnit (R := R) (C := H) X))).hom x) = x.val
  rw [ComoduleCat.fixedFunctorObjCofreeIso_inv_apply]
  simp only [ComoduleCat.coe_fixedFunctor_map_hom_apply]
  rw [ComoduleCat.ofHom_apply, Hom.cofreeUnit_apply]
  exact rid_lTensor_counit_coact x.val

end Comparison

end TauCeti.Comodule.Cohomology
