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
resolution. Taking invariants identifies this map with the map on Hochschild cochains.

See J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part I, §§4.14–4.16.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.Comodule.Cohomology

universe u v w

variable (R : Type u) [CommRing R] (H : Type v) [Semiring H] [Bialgebra R H]

attribute [local instance] cofree

variable {R H} {M N : ComoduleCat.{u, v, max v w} R H}

private theorem cobarDifferential_cochainsMap (f : M ⟶ N) (n : ℕ)
    (x : hochschildCochains.{u, v, max v w} R H M n) :
    cobarDifferential R H N n (cochainsMap f n x) =
      cochainsMap f (n + 1) (cobarDifferential R H M n x) := by
  have h := hochschildDifferential_cochainsMap_apply f n x
  rw [hochschildDifferential_apply_eq_cobarDifferential_add.{u, v, max v w} R H N,
    hochschildDifferential_apply_eq_cobarDifferential_add.{u, v, max v w} R H M, map_add, map_smul,
    cochainsMap_succ_tmul] at h
  exact add_right_cancel h

/-- The map of cobar resolutions induced by a morphism of coefficient comodules. -/
noncomputable def cobarResolutionMap (f : M ⟶ N) :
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
    exact cobarDifferential_cochainsMap f (n + 1) x

/-- The map in degree `n` is the cofree map of the coefficient map on Hochschild cochains. -/
@[simp]
theorem cobarResolutionMap_f (f : M ⟶ N) (n : ℕ) :
    (cobarResolutionMap f).f n =
      ComoduleCat.ofHom (R := R) (C := H) (Hom.cofreeMap (cochainsMap f n)) := (rfl)

variable (R H)

/-- The cobar resolution as a functor. On morphisms it acts on the coefficient factor and
leaves every coalgebra factor fixed. -/
-- Expose the object projection so the component formulas use the native cochain modules.
@[expose] noncomputable def cobarResolutionFunctor :
    ComoduleCat.{u, v, max v w} R H ⥤ CochainComplex (ComoduleCat.{u, v, max v w} R H) ℕ where
  obj M := cobarResolution.{u, v, max v w} R H M
  map f := cobarResolutionMap f
  map_id M := by
    apply HomologicalComplex.Hom.ext
    funext n
    simp only [cobarResolutionMap_f, HomologicalComplex.id_f]
    -- Read the identity on the degreewise cofree object.
    change ComoduleCat.ofHom R H (Hom.cofreeMap (cochainsMap (Hom.id R H M) n)) =
      𝟙 (ComoduleCat.cofree R H (hochschildCochains R H M n))
    rw [cochainsMap_id, Hom.cofreeMap_id, ComoduleCat.ofHom_id]
  map_comp f g := by
    apply HomologicalComplex.Hom.ext
    funext n
    simp only [cobarResolutionMap_f, HomologicalComplex.comp_f]
    -- Read the composite of bundled coefficients as a composite of comodule maps.
    change ComoduleCat.ofHom R H (Hom.cofreeMap (cochainsMap (g.comp f) n)) =
      ComoduleCat.ofHom R H (Hom.cofreeMap (cochainsMap f n)) ≫
        ComoduleCat.ofHom R H (Hom.cofreeMap (cochainsMap g n))
    rw [cochainsMap_comp, Hom.cofreeMap_comp, ComoduleCat.ofHom_comp]

variable {R H}

/-- The cobar resolution functor sends a coefficient morphism to the induced cochain map. -/
@[simp]
theorem cobarResolutionFunctor_map (f : M ⟶ N) :
    (cobarResolutionFunctor.{u, v, w} R H).map f = cobarResolutionMap f := (rfl)

variable (R H)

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
      (toCobarResolution.{u, v, max v w} R H M ≫ cobarResolutionMap f).f 0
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

/-- For a flat bialgebra the augmentation resolves every coefficient comodule. -/
instance quasiIso_cobarResolutionAugmentation_app [Module.Flat R H]
    (M : ComoduleCat.{u, v, max v w} R H) :
    QuasiIso ((cobarResolutionAugmentation R H).app M) := by
  rw [cobarResolutionAugmentation_app]
  exact quasiIso_toCobarResolution.{u, v, max v w} R H M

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
        ((ComoduleCat.fixedFunctor R H).mapHomologicalComplex _).map (cobarResolutionMap f)).f n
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

end TauCeti.Comodule.Cohomology
