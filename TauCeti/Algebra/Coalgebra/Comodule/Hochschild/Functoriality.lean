/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
public import TauCeti.Algebra.Coalgebra.Comodule.Hochschild.FixedResolution

/-!
# Functoriality of the cobar resolution

A morphism of coefficient comodules acts on the first tensor factor of the augmented cobar
resolution. For a flat coalgebra the natural augmentation is a quasi-isomorphism. For a
bialgebra, taking invariants identifies the cobar complex with the Hochschild complex. These
constructions make the comparison with the right derived functors of invariants natural in the
coefficients in `TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Derived`.

## Main declarations

* `TauCeti.Comodule.Cohomology.cobarResolutionFunctor`: the cobar complex as a linear functor.
* `TauCeti.Comodule.Cohomology.cobarResolutionAugmentation`: the natural augmentation.
* `TauCeti.Comodule.Cohomology.cochainComplexFunctorIsoFixedCobar`: the natural identification
  of the Hochschild complex with the invariants of the cobar complex.

See J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part I, §§4.14–4.16.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.Comodule.Cohomology

universe u v w

variable (R : Type u) [CommRing R] (H : Type v)

attribute [local instance] cofree

section Coalgebra

variable [AddCommMonoid H] [Module R H] [Coalgebra R H]

section Map

variable {R H} {M N : Type (max v w)}
  [AddCommGroup M] [Module R M] [Comodule R H M]
  [AddCommGroup N] [Module R N] [Comodule R H N]

/-- The map of cobar resolutions induced by a morphism of coefficient comodules. -/
noncomputable def cobarResolutionMap (f : Hom R H M N) :
    cobarResolution.{u, v, max v w} R H M ⟶ cobarResolution.{u, v, max v w} R H N where
  f n := ComoduleCat.ofHom (R := R) (C := H) (Hom.cofreeMap (cochainsMap f n))
  comm' n _ h := by
    obtain rfl : n + 1 = _ := h
    rw [cobarResolution_d, cobarResolution_d]
    apply ComoduleCat.hom_ext R H
    intro x
    -- The cofree term in degree `n` is the tensor module of degree `n + 1`.
    change hochschildCochains.{u, v, max v w} R H M (n + 1) at x
    -- Evaluate the two bundled morphisms on the underlying tensor.
    change cobarHom R H N n (Hom.cofreeMap (cochainsMap f n) x) =
      Hom.cofreeMap (cochainsMap f (n + 1)) (cobarHom R H M n x)
    rw [cobarHom_apply, cobarHom_apply, Hom.cofreeMap_apply, Hom.cofreeMap_apply,
      ← cochainsMap_succ, ← cochainsMap_succ]
    exact cobarDifferential_cochainsMap_apply f (n + 1) x

/-- The map in degree `n` is the cofree map of the coefficient map on Hochschild cochains. -/
@[simp]
theorem cobarResolutionMap_f (f : Hom R H M N) (n : ℕ) :
    (cobarResolutionMap f).f n =
      ComoduleCat.ofHom (R := R) (C := H) (Hom.cofreeMap (cochainsMap f n)) := (rfl)

/-- The identity comodule morphism induces the identity map of cobar resolutions. -/
-- Simplify before `ComoduleCat.ofHom_id` rewrites the coefficient identity.
@[simp↓]
theorem cobarResolutionMap_id (M : Type (max v w))
    [AddCommGroup M] [Module R M] [Comodule R H M] :
    cobarResolutionMap (Hom.id R H M) = 𝟙 _ := by
  ext n : 1
  simp only [cobarResolutionMap_f, HomologicalComplex.id_f]
  -- Read the identity on the degreewise cofree object.
  change ComoduleCat.ofHom R H (Hom.cofreeMap (cochainsMap (Hom.id R H M) n)) =
    𝟙 (ComoduleCat.cofree R H (hochschildCochains R H M n))
  rw [cochainsMap_id, Hom.cofreeMap_id, ComoduleCat.ofHom_id]

/-- The map of cobar resolutions induced by a composite is the composite of the induced maps. -/
-- Simplify before `ComoduleCat.ofHom_comp` rewrites the coefficient composite.
@[simp↓]
theorem cobarResolutionMap_comp {P : Type (max v w)}
    [AddCommGroup P] [Module R P] [Comodule R H P]
    (f : Hom R H M N) (g : Hom R H N P) :
    cobarResolutionMap (g.comp f) = cobarResolutionMap f ≫ cobarResolutionMap g := by
  ext n : 1
  simp only [cobarResolutionMap_f, HomologicalComplex.comp_f]
  -- Identify the degreewise objects with their cofree comodules before rewriting composition.
  change ComoduleCat.ofHom R H (Hom.cofreeMap (cochainsMap (g.comp f) n)) =
    ComoduleCat.ofHom R H (Hom.cofreeMap (cochainsMap f n)) ≫
      ComoduleCat.ofHom R H (Hom.cofreeMap (cochainsMap g n))
  rw [cochainsMap_comp, Hom.cofreeMap_comp, ComoduleCat.ofHom_comp]

/-- A sum of comodule morphisms induces the sum of the maps of cobar resolutions. -/
@[simp]
theorem cobarResolutionMap_add (f g : Hom R H M N) :
    cobarResolutionMap (f + g) = cobarResolutionMap f + cobarResolutionMap g := by
  ext n : 1
  simp only [cobarResolutionMap_f, HomologicalComplex.add_f_apply]
  apply ComoduleCat.hom_ext R H
  intro x
  -- On the underlying tensor module, the cofree map is right tensoring by the identity.
  change (cochainsMap (f + g) n).rTensor H x =
    (cochainsMap f n).rTensor H x + (cochainsMap g n).rTensor H x
  rw [cochainsMap_add, LinearMap.rTensor_add, LinearMap.add_apply]

/-- A scalar multiple of a comodule morphism induces the scalar multiple of its cobar map. -/
@[simp]
theorem cobarResolutionMap_smul (r : R) (f : Hom R H M N) :
    cobarResolutionMap (r • f) = r • cobarResolutionMap f := by
  ext n : 1
  simp only [cobarResolutionMap_f, HomologicalComplex.smul_f_apply]
  apply ComoduleCat.hom_ext R H
  intro x
  -- On the underlying tensor module, the cofree map is right tensoring by the identity.
  change (cochainsMap (r • f) n).rTensor H x = r • (cochainsMap f n).rTensor H x
  rw [cochainsMap_smul, LinearMap.rTensor_smul, LinearMap.smul_apply]

end Map

variable {M N : ComoduleCat.{u, v, max v w} R H}

/-- The cobar resolution as a functor. On morphisms it acts on the coefficient factor and
leaves every coalgebra factor fixed. -/
-- Expose the object projection so the component formulas use the native cochain modules.
@[expose] noncomputable def cobarResolutionFunctor :
    ComoduleCat.{u, v, max v w} R H ⥤ CochainComplex (ComoduleCat.{u, v, max v w} R H) ℕ where
  obj M := cobarResolution.{u, v, max v w} R H M
  map f := cobarResolutionMap (ComoduleCat.hom R H f)
  map_id M := cobarResolutionMap_id M
  map_comp f g := cobarResolutionMap_comp (ComoduleCat.hom R H f) (ComoduleCat.hom R H g)

/-- The object at a coefficient comodule is its cobar complex. -/
@[simp]
theorem cobarResolutionFunctor_obj (M : ComoduleCat.{u, v, max v w} R H) :
    (cobarResolutionFunctor.{u, v, w} R H).obj M = cobarResolution.{u, v, max v w} R H M := (rfl)

variable {R H}

/-- The cobar resolution functor sends a coefficient morphism to the induced cochain map. -/
-- Let the functor laws simplify bundled morphisms first.
@[simp low]
theorem cobarResolutionFunctor_map (f : M ⟶ N) :
    (cobarResolutionFunctor.{u, v, w} R H).map f =
      cobarResolutionMap (ComoduleCat.hom R H f) := (rfl)

variable (R H)

/-- The cobar resolution functor sends sums of coefficient maps to sums of cochain maps. -/
instance : (cobarResolutionFunctor.{u, v, w} R H).Additive where
  map_add {_ _ f g} := cobarResolutionMap_add (ComoduleCat.hom R H f) (ComoduleCat.hom R H g)

/-- The cobar resolution functor sends scalar multiples to scalar multiples of cochain maps. -/
instance : (cobarResolutionFunctor.{u, v, w} R H).Linear R where
  map_smul f r := cobarResolutionMap_smul r (ComoduleCat.hom R H f)

/-- The coactions define a natural augmentation of the cobar resolution. -/
noncomputable def cobarResolutionAugmentation :
    CochainComplex.single₀ _ ⟶ cobarResolutionFunctor.{u, v, w} R H where
  app M := toCobarResolution.{u, v, max v w} R H M
  naturality {M N} f := by
    apply (CochainComplex.fromSingle₀Equiv _ _).injective
    apply Subtype.ext
    rw [CochainComplex.fromSingle₀Equiv_apply_coe, CochainComplex.fromSingle₀Equiv_apply_coe]
    -- Unfold the components of the augmentation before computing their composites.
    change (((CochainComplex.single₀ _).map f) ≫ toCobarResolution.{u, v, max v w} R H N).f 0 =
      (toCobarResolution.{u, v, max v w} R H M ≫
        cobarResolutionMap (ComoduleCat.hom R H f)).f 0
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      CochainComplex.single₀_map_f_zero, toCobarResolution_f_zero,
      toCobarResolution_f_zero]
    simp only [cobarResolutionMap_f, cochainsMap_zero]
    apply ComoduleCat.hom_ext R H
    intro x
    -- In degree zero the two composites are the two sides of coaction compatibility.
    change Hom.cofreeUnit (C := H) N (f x) =
      Hom.cofreeMap (C := H) f.toLinearMap (Hom.cofreeUnit (C := H) M x)
    rw [Hom.cofreeUnit_apply, Hom.cofreeUnit_apply, Hom.cofreeMap_apply]
    exact (Hom.map_coact_apply f x).symm

/-- The augmentation at a comodule is its coaction into the first cofree term. -/
@[simp]
theorem cobarResolutionAugmentation_app (M : ComoduleCat.{u, v, max v w} R H) :
    (cobarResolutionAugmentation R H).app M = toCobarResolution.{u, v, max v w} R H M := (rfl)

/-- For a flat coalgebra the augmentation resolves every coefficient comodule. -/
instance quasiIso_cobarResolutionAugmentation_app [Module.Flat R H]
    (M : ComoduleCat.{u, v, max v w} R H) :
    QuasiIso ((cobarResolutionAugmentation R H).app M) := by
  rw [cobarResolutionAugmentation_app]
  exact quasiIso_toCobarResolution.{u, v, max v w} R H M

end Coalgebra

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

end TauCeti.Comodule.Cohomology
