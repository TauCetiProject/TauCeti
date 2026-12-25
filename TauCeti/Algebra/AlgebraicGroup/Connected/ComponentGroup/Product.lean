/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.Degree
public import TauCeti.Algebra.AlgebraicGroup.Connected.Product
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Product

/-!
# The component group of a product

Let `G` and `G'` be affine groups of finite type over a field `k`, with coordinate Hopf algebras
`H` and `K`. The coordinate Hopf algebra of the component group `π₀(G) = G / G°` is the algebra
of functions on `G` invariant under the identity component `G°`, which represents the fppf
quotient by `TauCeti.CommHopfAlgCat.coinvariantsFppfQuotientIso`. This file shows that the
formation of the component group commutes with finite products, with no hypothesis on the field:

`π₀(G × G') ≅ π₀(G) × π₀(G')`.

The identity component of `G × G'` is `G° × G'°`
(`TauCeti.FiniteTypeCommHopfAlgCat.identityComponentHopfIdeal_tensorProduct`), and the quotient of
a product by a product of normal subgroups is the product of the quotients
(`TauCeti.CommHopfAlgCat.coinvariantsTensorProductIso`).

## Main declarations

* `TauCeti.FiniteTypeCommHopfAlgCat.coinvariants_identityComponentHopfIdeal_tensorProduct`: the
  functions on `G × G'` invariant under its identity component are the tensors of the functions
  on `G` and on `G'` invariant under their identity components.
* `TauCeti.FiniteTypeCommHopfAlgCat.coinvariantsIdentityComponentTensorProductIso`: the same
  statement as an isomorphism of Hopf algebras, compatible with the coordinate maps of the
  projections onto the component groups.
* `TauCeti.FiniteTypeCommHopfAlgCat.finrank_coinvariants_identityComponentHopfIdeal_tensorProduct`
  and `TauCeti.FiniteTypeCommHopfAlgCat.natCard_geometricComponentGroup_tensorProduct`: the
  degree of the component group and the number of geometric connected components are
  multiplicative in products.

## References

* J. S. Milne, *Algebraic Groups* (2017), Propositions 1.34, 2.37 and 5.58.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.FiniteTypeCommHopfAlgCat

universe u v

variable {k : Type u} [Field k]

attribute [local instance] tensorProduct_finiteType

section Invariants

variable (H K : FiniteTypeCommHopfAlgCat.{u, v} k)

/-- **The component group of a product is the product of the component groups**, as an equality
of invariant subalgebras. For affine groups `G` and `G'` of finite type over a field, with
coordinate Hopf algebras `H` and `K`, the functions on `G × G'` invariant under the identity
component `(G × G')°` are exactly the tensors of functions on `G` invariant under `G°` and
functions on `G'` invariant under `G'°`. -/
theorem coinvariants_identityComponentHopfIdeal_tensorProduct :
    (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := tensorProduct H K)).coinvariants =
      (Algebra.TensorProduct.map
        (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).coinvariants.val
        (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := K)).coinvariants.val).range := by
  rw [identityComponentHopfIdeal_tensorProduct]
  exact HopfIdeal.coinvariants_map_includeLeft_sup_map_includeRight _ _

/-- **The degree of the component group is multiplicative in products.** For affine groups `G`
and `G'` of finite type over a field, the algebra of functions on `G × G'` invariant under its
identity component has dimension the product of the dimensions of the corresponding algebras for
`G` and for `G'`. -/
theorem finrank_coinvariants_identityComponentHopfIdeal_tensorProduct :
    Module.finrank k
        (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := tensorProduct H K)).coinvariants =
      Module.finrank k (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).coinvariants *
        Module.finrank k
          (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := K)).coinvariants := by
  rw [identityComponentHopfIdeal_tensorProduct]
  exact HopfIdeal.finrank_coinvariants_map_includeLeft_sup_map_includeRight _ _

end Invariants

variable (H K : FiniteTypeCommHopfAlgCat.{u, u} k)

/-- **The number of geometric connected components is multiplicative in products.** For affine
groups `G` and `G'` of finite type over a field, the geometric component group of `G × G'` has
order the product of the orders of the geometric component groups of `G` and of `G'`. -/
theorem natCard_geometricComponentGroup_tensorProduct :
    Nat.card (geometricComponentGroup (tensorProduct H K)) =
      Nat.card (geometricComponentGroup H) * Nat.card (geometricComponentGroup K) := by
  rw [← finrank_coinvariants_identityComponentHopfIdeal,
    ← finrank_coinvariants_identityComponentHopfIdeal,
    ← finrank_coinvariants_identityComponentHopfIdeal,
    finrank_coinvariants_identityComponentHopfIdeal_tensorProduct]

/-- **The component group of a product is the product of the component groups**, as an
isomorphism of Hopf algebras. For affine groups `G` and `G'` of finite type over a field, with
coordinate Hopf algebras `H` and `K`, the tensor product of the Hopf algebras of functions
invariant under `G°` and under `G'°` is isomorphic to the Hopf algebra of functions on `G × G'`
invariant under `(G × G')°`: contravariantly, `π₀(G × G') ≅ π₀(G) × π₀(G')`. -/
noncomputable def coinvariantsIdentityComponentTensorProductIso :
    CommHopfAlgCat.tensorProduct
        (CommHopfAlgCat.coinvariants (isNormal_identityComponentHopfIdeal H))
        (CommHopfAlgCat.coinvariants (isNormal_identityComponentHopfIdeal K)) ≅
      CommHopfAlgCat.coinvariants (isNormal_identityComponentHopfIdeal (tensorProduct H K)) :=
  CommHopfAlgCat.coinvariantsTensorProductIsoOfEq (isNormal_identityComponentHopfIdeal H)
    (isNormal_identityComponentHopfIdeal K)
    (isNormal_identityComponentHopfIdeal (tensorProduct H K))
    (identityComponentHopfIdeal_tensorProduct H K).symm

/-- The comparison `coinvariantsIdentityComponentTensorProductIso` commutes with the coordinate
maps of the projections onto the component groups: the projection `G × G' → π₀(G × G')`
corresponds to the product of the projections `G → π₀(G)` and `G' → π₀(G')`. -/
@[reassoc (attr := simp)]
theorem coinvariantsIdentityComponentTensorProductIso_hom_comp_coinvariantsι :
    (coinvariantsIdentityComponentTensorProductIso H K).hom ≫
        CommHopfAlgCat.coinvariantsι (isNormal_identityComponentHopfIdeal (tensorProduct H K)) =
      CommHopfAlgCat.tensorProductDesc
        (CommHopfAlgCat.coinvariantsι (isNormal_identityComponentHopfIdeal H) ≫
          CommHopfAlgCat.includeLeft H.obj K.obj)
        (CommHopfAlgCat.coinvariantsι (isNormal_identityComponentHopfIdeal K) ≫
          CommHopfAlgCat.includeRight H.obj K.obj) :=
  CommHopfAlgCat.coinvariantsTensorProductIsoOfEq_hom_comp_coinvariantsι _ _ _ _

/-- The inverse of the comparison `coinvariantsIdentityComponentTensorProductIso` carries the
product of the coordinate maps of the projections `G → π₀(G)` and `G' → π₀(G')` to the coordinate
map of the projection `G × G' → π₀(G × G')`. -/
@[reassoc (attr := simp)]
theorem coinvariantsIdentityComponentTensorProductIso_inv_comp_tensorProductDesc :
    (coinvariantsIdentityComponentTensorProductIso H K).inv ≫
        CommHopfAlgCat.tensorProductDesc
          (CommHopfAlgCat.coinvariantsι (isNormal_identityComponentHopfIdeal H) ≫
            CommHopfAlgCat.includeLeft H.obj K.obj)
          (CommHopfAlgCat.coinvariantsι (isNormal_identityComponentHopfIdeal K) ≫
            CommHopfAlgCat.includeRight H.obj K.obj) =
      CommHopfAlgCat.coinvariantsι (isNormal_identityComponentHopfIdeal (tensorProduct H K)) :=
  CommHopfAlgCat.coinvariantsTensorProductIsoOfEq_inv_comp_tensorProductDesc _ _ _ _

/-- The comparison `coinvariantsIdentityComponentTensorProductIso` sends `a ⊗ b` to `a ⊗ b`:
followed by the inclusion into `H ⊗[k] K`, it is the tensor product of the inclusions of the
functions invariant under `G°` and under `G'°`. -/
@[simp]
theorem coe_coinvariantsIdentityComponentTensorProductIso_hom_apply
    (z : (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).coinvariants ⊗[k]
      (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := K)).coinvariants) :
    ((coinvariantsIdentityComponentTensorProductIso H K).hom.hom z : H ⊗[k] K) =
      Algebra.TensorProduct.map
        (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).coinvariants.val
        (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := K)).coinvariants.val z :=
  CommHopfAlgCat.coe_coinvariantsTensorProductIsoOfEq_hom_apply _ _ _ _ z

end TauCeti.FiniteTypeCommHopfAlgCat
