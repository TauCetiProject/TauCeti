/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Diagonal
public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Diagonal
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Exact

/-!
# Restriction of representations of the powers of an affine group to a subgroup

Let `N → G` be a homomorphism of affine groups over `R`, for example the inclusion of a normal
subgroup, given by the map `n : H ⟶ N` of coordinate Hopf algebras. This file defines the
restriction to `N` of the representations of `G^I` on finite projective modules, for the diagonal
`N → G^I`. It is the restriction to the diagonal copy of `G`, followed by the restriction of the
representations of the first power of `G`.

## Main definitions

* `CommHopfAlgCat.repRestrictProjective`: the restriction from the first power of `G` to `N`.
* `CommHopfAlgCat.repDiagonalRestrictProjective`: the restriction from `G^I` to `N`.
-/

public section

open CategoryTheory MonoidalCategory TauCeti TauCeti.FGComoduleCat
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

universe u

namespace CommHopfAlgCat

variable {R : Type u} [CommRing R] {H N : CommHopfAlgCat.{u} R} (n : H ⟶ N)

/-- The restriction of the representations of the first power of `G` to a subgroup `N`, given by the
map `n : H ⟶ N` of coordinate Hopf algebras. -/
-- Exposed: the statements on `repRestrictProjective` use that it does not change the modules.
@[expose]
noncomputable def repRestrictProjective :
    PowerRep R H Unit ⥤ (isProjective.{u, u, u} R N).FullSubcategory :=
  CoalgHom.corestrictProjective (diagonalHom n Unit).hom.toCoalgHom

/-- The restriction to a subgroup is a monoidal functor. -/
noncomputable instance : (repRestrictProjective n).Monoidal :=
  inferInstanceAs
    (CoalgHom.corestrictProjective.{u, u, u, u} (diagonalHom n Unit).hom.toCoalgHom).Monoidal

/-- The restriction to a subgroup is additive. -/
instance : (repRestrictProjective n).Additive :=
  inferInstanceAs
    (CoalgHom.corestrictProjective.{u, u, u, u} (diagonalHom n Unit).hom.toCoalgHom).Additive

/-- The restriction to a subgroup is linear. -/
instance : (repRestrictProjective n).Linear R :=
  inferInstanceAs
    ((CoalgHom.corestrictProjective.{u, u, u, u} (diagonalHom n Unit).hom.toCoalgHom).Linear R)

/-- The restriction to a subgroup does not change the linear map under a morphism. -/
@[simp]
theorem repRestrictProjective_map_toLinearMap {V U : PowerRep R H Unit} (f : V ⟶ U) :
    ((repRestrictProjective n).map f).hom.hom.toLinearMap = f.hom.hom.toLinearMap :=
  (rfl)

/-- The unit map of the restriction to a subgroup is the identity on `R`. -/
-- Not `simp`, like the next three lemmas: `simp` first rewrites the application of `toLinearMap`.
theorem repRestrictProjective_ε_apply (r : R) :
    (ε (repRestrictProjective n)).hom.hom.toLinearMap r = r :=
  BialgHom.corestrictProjective_ε_apply (diagonalHom n Unit).hom r

/-- The inverse unit map of the restriction to a subgroup is the identity on `R`. -/
theorem repRestrictProjective_η_apply (r : R) :
    (η (repRestrictProjective n)).hom.hom.toLinearMap r = r :=
  BialgHom.corestrictProjective_η_apply (diagonalHom n Unit).hom r

variable (V W : PowerRep R H Unit) (x : V.obj ⊗[R] W.obj)

/-- The tensor map of the restriction to a subgroup is the identity on the tensor product. -/
theorem repRestrictProjective_μ_apply :
    (μ (repRestrictProjective n) V W).hom.hom.toLinearMap x = x :=
  BialgHom.corestrictProjective_μ_apply (diagonalHom n Unit).hom V W x

/-- The inverse tensor map of the restriction to a subgroup is the identity. -/
theorem repRestrictProjective_δ_apply :
    (δ (repRestrictProjective n) V W).hom.hom.toLinearMap x = x :=
  BialgHom.corestrictProjective_δ_apply (diagonalHom n Unit).hom V W x

/-- The restriction of the representations of `G^I` to the subgroup `N` of the diagonal. -/
-- Reducible, because instance search must find the monoidal structure of the composite.
noncomputable abbrev repDiagonalRestrictProjective (I : Type) [Finite I] :
    PowerRep R H I ⥤ (isProjective.{u, u, u} R N).FullSubcategory :=
  PowerRep.diagonal R H I ⋙ repRestrictProjective n

end CommHopfAlgCat
