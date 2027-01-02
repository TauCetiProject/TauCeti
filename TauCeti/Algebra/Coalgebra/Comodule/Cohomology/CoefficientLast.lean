/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
public import TauCeti.Algebra.Coalgebra.Comodule.Hochschild.CoefficientLast

/-!
# Naturality of Hochschild cochains with the coefficients last

Moving the coefficient module past the bialgebra factors gives a natural isomorphism of Hochschild
cochain complexes. In the new coordinates a coefficient morphism acts on the last tensor factor.
For a short exact sequence of comodules over a flat bialgebra, the isomorphism identifies the
connecting maps from the two cochain conventions, with their original signs.

See J. C. Jantzen, *Representations of Algebraic Groups*, Part I, §§4.14–4.16 for the
Hochschild complex in the coefficient-first convention.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.Comodule.Cohomology

universe u v w

variable {R : Type u} [CommRing R] {H : Type v} [Ring H] [Bialgebra R H]

variable (R H) in
/-- Hochschild complexes with coefficients last, with maps given by conjugating the ordinary
cochain maps by the tensor permutation. -/
-- Expose the object computation so that the degreewise API can state the map on actual tensors.
@[expose, implicit_reducible]
noncomputable def coefficientLastComplexFunctor :
    ComoduleCat.{u, v, max v w} R H ⥤ CochainComplex (ModuleCat.{max v w} R) ℕ :=
  (cochainComplexFunctor.{u, v, w} R H).copyObj
    (fun M ↦ hochschildCoefficientLastComplex.{u, v, max v w} R H M)
    (fun M ↦ hochschildComplexIsoCoefficientLast.{u, v, max v w} R H M)

/-- The value of the coefficient-last complex functor at a comodule. -/
@[simp]
theorem coefficientLastComplexFunctor_obj (M : ComoduleCat.{u, v, max v w} R H) :
    (coefficientLastComplexFunctor.{u, v, w} R H).obj M =
      hochschildCoefficientLastComplex.{u, v, max v w} R H M :=
  (rfl)

variable (R H) in
/-- The tensor permutation is a natural isomorphism between the two Hochschild complex
conventions. -/
noncomputable def cochainComplexFunctorIsoCoefficientLast :
    cochainComplexFunctor.{u, v, w} R H ≅ coefficientLastComplexFunctor.{u, v, w} R H :=
  (cochainComplexFunctor.{u, v, w} R H).isoCopyObj
    (fun M ↦ hochschildCoefficientLastComplex.{u, v, max v w} R H M)
    (fun M ↦ hochschildComplexIsoCoefficientLast.{u, v, max v w} R H M)

/-- The component of the natural comparison is the tensor permutation on complexes. -/
@[simp]
theorem cochainComplexFunctorIsoCoefficientLast_app (M : ComoduleCat.{u, v, max v w} R H) :
    (cochainComplexFunctorIsoCoefficientLast R H).app M =
      hochschildComplexIsoCoefficientLast.{u, v, max v w} R H M :=
  (rfl)

/-- The forward component of the cochain comparison moves the coefficient factor last. -/
@[simp]
theorem cochainComplexFunctorIsoCoefficientLast_hom_app (M : ComoduleCat.{u, v, max v w} R H) :
    (cochainComplexFunctorIsoCoefficientLast R H).hom.app M =
      (hochschildComplexIsoCoefficientLast.{u, v, max v w} R H M).hom :=
  (rfl)

/-- The inverse component of the cochain comparison moves the coefficient factor first. -/
@[simp]
theorem cochainComplexFunctorIsoCoefficientLast_inv_app (M : ComoduleCat.{u, v, max v w} R H) :
    (cochainComplexFunctorIsoCoefficientLast R H).inv.app M =
      (hochschildComplexIsoCoefficientLast.{u, v, max v w} R H M).inv :=
  (rfl)

/-- The coefficient-last complex functor is additive in the coefficient morphism. -/
instance : (coefficientLastComplexFunctor.{u, v, w} R H).Additive :=
  Functor.additive_of_iso (cochainComplexFunctorIsoCoefficientLast R H)

/-- The coefficient-last complex functor preserves scalar multiplication of coefficient maps. -/
instance : (coefficientLastComplexFunctor.{u, v, w} R H).Linear R :=
  Functor.linear_of_iso R (cochainComplexFunctorIsoCoefficientLast R H)

variable {M N : ComoduleCat.{u, v, max v w} R H}

private theorem cochainsMap_coefficientLastEquiv_symm_tmul (f : M ⟶ N) (n : ℕ)
    (t : hochschildCochains.{u, v, v} R H H n) (m : M) :
    cochainsMap.{u, v, w} f (n + 1)
        ((hochschildCoefficientLastEquiv.{u, v, max v w} R H M (n + 1)).symm (t ⊗ₜ[R] m)) =
      (hochschildCoefficientLastEquiv.{u, v, max v w} R H N (n + 1)).symm (t ⊗ₜ[R] f m) := by
  induction n with
  | zero =>
    rw [hochschildCoefficientLastEquiv_one_symm_tmul R H M,
      hochschildCoefficientLastEquiv_one_symm_tmul R H N, cochainsMap_succ_tmul,
      cochainsMap_zero_apply]
    -- The `ComoduleCat` morphism acts by its underlying `Comodule.Hom`.
    rfl
  | succ n ih =>
    refine TensorProduct.inductionOn t (fun a h ↦ ?_) (fun a b ha hb ↦ ?_)
    · rw [hochschildCoefficientLastEquiv_succ_succ_symm_tmul R H M,
        hochschildCoefficientLastEquiv_succ_succ_symm_tmul R H N, cochainsMap_succ_tmul, ih]
    · simpa only [TensorProduct.add_tmul, map_add] using congrArg₂ (· + ·) ha hb

private theorem hom_coefficientLastComplexFunctor_map_f (f : M ⟶ N) (n : ℕ) :
    (((coefficientLastComplexFunctor.{u, v, w} R H).map f).f n).hom =
      (hochschildCoefficientLastEquiv.{u, v, max v w} R H N n).toLinearMap ∘ₗ
        cochainsMap f n ∘ₗ
          (hochschildCoefficientLastEquiv.{u, v, max v w} R H M n).symm.toLinearMap := by
  dsimp only [coefficientLastComplexFunctor, Functor.copyObj]
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    ModuleCat.hom_comp, hom_cochainComplexFunctor_map_f]
  -- The complex terms reduce to the cochain modules in the source and target of the maps.
  erw [hochschildComplexIsoCoefficientLast_inv_f, hochschildComplexIsoCoefficientLast_hom_f,
    ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, LinearMap.comp_assoc]

/-- In degree zero the induced cochain map is the coefficient morphism. -/
@[simp]
theorem coefficientLastComplexFunctor_map_f_zero (f : M ⟶ N) :
    ((coefficientLastComplexFunctor.{u, v, w} R H).map f).f 0 = ModuleCat.ofHom f.toLinearMap := by
  refine ModuleCat.hom_ext ((hom_coefficientLastComplexFunctor_map_f f 0).trans ?_)
  -- The degree-zero term is `ModuleCat.of R M` (and similarly for `N`).
  change _ = f.toLinearMap
  ext m
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [hochschildCoefficientLastEquiv_zero_symm_apply R H M, cochainsMap_zero_apply,
    hochschildCoefficientLastEquiv_zero_apply R H N]
  -- Both remaining morphism applications evaluate the same underlying linear map.
  rfl

/-- In positive degree the induced cochain map applies the coefficient morphism on the last
factor and leaves the tensor power of the bialgebra fixed. -/
@[simp]
theorem coefficientLastComplexFunctor_map_f_succ (f : M ⟶ N) (n : ℕ) :
    ((coefficientLastComplexFunctor.{u, v, w} R H).map f).f (n + 1) =
      ModuleCat.ofHom (f.toLinearMap.lTensor (hochschildCochains.{u, v, v} R H H n)) := by
  refine ModuleCat.hom_ext ((hom_coefficientLastComplexFunctor_map_f f (n + 1)).trans ?_)
  -- The positive-degree terms are the tensor modules with the coefficient factor last.
  change _ = f.toLinearMap.lTensor (hochschildCochains.{u, v, v} R H H n)
  apply TensorProduct.ext'
  intro t m
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.lTensor_tmul]
  rw [cochainsMap_coefficientLastEquiv_symm_tmul, LinearEquiv.apply_symm_apply]
  -- Evaluation of the coefficient morphism agrees with evaluation of its linear map.
  rfl

variable (R H) in
/-- The two cochain conventions give naturally isomorphic cohomology functors. -/
noncomputable def cohomologyFunctorIsoCoefficientLast (n : ℕ) :
    cohomologyFunctor.{u, v, w} R H n ≅
      coefficientLastComplexFunctor.{u, v, w} R H ⋙ HomologicalComplex.homologyFunctor _ _ n :=
  Functor.isoWhiskerRight (cochainComplexFunctorIsoCoefficientLast R H) _

/-- On cohomology, the comparison is the map induced by the tensor permutation of cochains. -/
@[simp]
theorem cohomologyFunctorIsoCoefficientLast_hom_app (n : ℕ)
    (M : ComoduleCat.{u, v, max v w} R H) :
    (cohomologyFunctorIsoCoefficientLast R H n).hom.app M =
      HomologicalComplex.homologyMap
        (hochschildComplexIsoCoefficientLast.{u, v, max v w} R H M).hom n :=
  (rfl)

/-- The inverse cohomology comparison is induced by the inverse tensor permutation of cochains. -/
@[simp]
theorem cohomologyFunctorIsoCoefficientLast_inv_app (n : ℕ)
    (M : ComoduleCat.{u, v, max v w} R H) :
    (cohomologyFunctorIsoCoefficientLast R H n).inv.app M =
      HomologicalComplex.homologyMap
        (hochschildComplexIsoCoefficientLast.{u, v, max v w} R H M).inv n :=
  (rfl)

end TauCeti.Comodule.Cohomology

namespace CategoryTheory.ShortComplex.ShortExact

open TauCeti TauCeti.Comodule.Cohomology

variable {R : Type u} [CommRing R] {H : Type v} [Ring H] [Bialgebra R H]
variable [Module.Flat R H] {X : ShortComplex (ComoduleCat.{u, v, max v w} R H)}

/-- A short exact coefficient sequence gives a short exact sequence of coefficient-last
Hochschild complexes. -/
theorem map_coefficientLastComplexFunctor_shortExact (hX : X.ShortExact) :
    (X.map (coefficientLastComplexFunctor.{u, v, w} R H)).ShortExact :=
  ShortComplex.shortExact_of_iso (X.mapNatIso (cochainComplexFunctorIsoCoefficientLast R H))
    (map_cochainComplexFunctor_shortExact hX)

/-- The cohomology comparison identifies the connecting maps of the two cochain conventions
for the same short exact sequence of coefficients. -/
theorem δ_comp_cohomologyFunctorIsoCoefficientLast_hom (hX : X.ShortExact) (i j : ℕ)
    (hij : i + 1 = j) :
    TauCeti.Comodule.Cohomology.δ hX i j hij ≫
      (cohomologyFunctorIsoCoefficientLast R H j).hom.app X.X₁ =
      (cohomologyFunctorIsoCoefficientLast R H i).hom.app X.X₃ ≫
        hX.map_coefficientLastComplexFunctor_shortExact.δ i j hij :=
  HomologicalComplex.HomologySequence.δ_naturality
    (X.mapNatTrans (cochainComplexFunctorIsoCoefficientLast R H).hom)
    (map_cochainComplexFunctor_shortExact hX)
    hX.map_coefficientLastComplexFunctor_shortExact i j hij

end CategoryTheory.ShortComplex.ShortExact
