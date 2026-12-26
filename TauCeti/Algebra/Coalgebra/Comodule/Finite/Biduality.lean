/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.ContravariantDual
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Dual
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Iso

/-!
# Duals of isomorphic comodules and biduality

Let `H` be a Hopf algebra over a commutative semiring `R`. This file bundles two isomorphisms
between duals of finitely generated comodules whose underlying modules are projective. An
isomorphism `M ≅ N` gives an isomorphism `N* ≅ M*`, its transpose. If `H` is commutative, then
evaluation is an isomorphism `M ≅ M**`.

## Main declarations

* `TauCeti.FGComoduleCat.ofHom_dualMap_toLinearMap`: the linear map underlying a transpose.
* `TauCeti.FGComoduleCat.dualMapIso`: the transpose of an isomorphism.
* `TauCeti.FGComoduleCat.dualDualIso`: the biduality isomorphism over a commutative Hopf algebra.

## References

* M. E. Sweedler, *Hopf Algebras*, Chapter 2.
-/

public section

open CategoryTheory

namespace TauCeti.FGComoduleCat

universe u v w

attribute [local instance] Comodule.dual

variable {R : Type u} {H : Type v} [CommSemiring R]

section Semiring

variable [Semiring H] [HopfAlgebra R H] {M N : FGComoduleCat.{u, v, w} R H}
  [Module.Projective R M] [Module.Projective R N]

/-- The linear map underlying the transpose `N* ⟶ M*` of a morphism `f : M ⟶ N` is the transpose of
the linear map underlying `f`. -/
-- Not a `simp` lemma: `simp` proves it from `Comodule.Hom.dualMap_toLinearMap`.
theorem ofHom_dualMap_toLinearMap (f : M ⟶ N) :
    (ofHom f.hom.dualMap : dual R H N ⟶ dual R H M).hom.toLinearMap =
      f.hom.toLinearMap.dualMap :=
  -- The linear map underlying `ofHom g` is that of `g` by definition.
  Comodule.Hom.dualMap_toLinearMap f.hom

/-- The transpose of an isomorphism of finitely generated projective comodules. -/
noncomputable def dualMapIso (e : M ≅ N) : dual R H N ≅ dual R H M where
  hom := ofHom e.hom.hom.dualMap
  inv := ofHom e.inv.hom.dualMap
  hom_inv_id := by
    refine hom_ext_toLinearMap ?_
    rw [toLinearMap_comp, toLinearMap_id, ofHom_dualMap_toLinearMap,
      ofHom_dualMap_toLinearMap, LinearMap.dualMap_comp_dualMap,
      ← toLinearMap_comp, e.inv_hom_id, toLinearMap_id, LinearMap.dualMap_id]
  inv_hom_id := by
    refine hom_ext_toLinearMap ?_
    rw [toLinearMap_comp, toLinearMap_id, ofHom_dualMap_toLinearMap,
      ofHom_dualMap_toLinearMap, LinearMap.dualMap_comp_dualMap,
      ← toLinearMap_comp, e.hom_inv_id, toLinearMap_id, LinearMap.dualMap_id]

/-- The transpose of an isomorphism is given by the transpose of its forward morphism. -/
@[simp]
theorem dualMapIso_hom (e : M ≅ N) : (dualMapIso e).hom = ofHom e.hom.hom.dualMap :=
  (rfl)

/-- The inverse of the transpose of an isomorphism is the transpose of its inverse. -/
@[simp]
theorem dualMapIso_inv (e : M ≅ N) : (dualMapIso e).inv = ofHom e.inv.hom.dualMap :=
  (rfl)

end Semiring

section CommSemiring

variable [CommSemiring H] [HopfAlgebra R H]

/-- **Biduality.** Over a commutative Hopf algebra, a finitely generated projective comodule is
isomorphic to its double dual, by evaluation. -/
noncomputable def dualDualIso (M : FGComoduleCat.{u, v, max u w} R H) [Module.Projective R M] :
    M ≅ dual R H (dual R H M) :=
  isoOfBijective (Comodule.dualEval R H M) (by
    rw [← Comodule.Hom.coe_toLinearMap, Comodule.dualEval_toLinearMap]
    exact Module.bijective_dual_eval R M)

/-- The biduality isomorphism is evaluation. -/
@[simp]
theorem dualDualIso_hom (M : FGComoduleCat.{u, v, max u w} R H) [Module.Projective R M] :
    (dualDualIso.{u, v, w} M).hom = ofHom (Comodule.dualEval R H M) :=
  isoOfBijective_hom _ _

end CommSemiring

end TauCeti.FGComoduleCat
