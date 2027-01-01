/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Reindex
public import TauCeti.Algebra.Bialgebra.BiInvariant

/-!
# The diagonal of a homomorphism `K → G` in a power of an affine group

Let `G` be an affine group over `R` with coordinate Hopf algebra `H`, and let `K → G` be a
homomorphism of affine groups, given by a morphism `p : H ⟶ D` of coordinate Hopf algebras. For a
finite type `I`, the group `K` maps to `G^I` through the diagonal. This file defines the restriction
of functions along this map and the algebra of the functions on `G^I` that are invariant under the
left and the right translations by the diagonal copy of `K`. Both are compatible with the pullback
of functions along `G^J → G^I` for a map `I → J`.

## Main definitions

* `CommHopfAlgCat.diagonalHom`: the restriction of functions on `G^I` to `K`.
* `CommHopfAlgCat.diagonalBiInvariants`: the algebra of the bi-invariant functions.

## Main results

* `CommHopfAlgCat.reindex_mem_diagonalBiInvariants`: reindexing preserves bi-invariant functions.
* `CommHopfAlgCat.apply_mul_mul_of_mem_diagonalBiInvariants`: a bi-invariant function has the same
  value at the tuples `(a * g i * b)` and `(g i)`, for points `a` and `b` of `K`.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  proof of Theorem VIII.4.1](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory TauCeti
open scoped TensorProduct

universe u v w

namespace CommHopfAlgCat

variable {R : Type u} [CommRing R] {H D : CommHopfAlgCat.{max u w} R} (p : H ⟶ D)
  {I J : Type*} [Finite I] [Finite J]

variable (I) in
/-- The restriction of functions on `G^I` to `K`, along the homomorphism `K → G` given by `p` and
the diagonal `G → G^I`. -/
noncomputable def diagonalHom : tensorPower R H I ⟶ D :=
  iteratedTensorProductDesc R _ fun _ ↦ p

/-- The restriction to the diagonal is the map out of the power given by the constant family `p`. -/
theorem diagonalHom_def : diagonalHom p I = iteratedTensorProductDesc R _ fun _ ↦ p :=
  (rfl)

/-- On the functions of one coordinate, the restriction to the diagonal is `p`. -/
@[reassoc (attr := simp)]
theorem includeFactor_diagonalHom (i : I) :
    includeFactor R (fun _ : I ↦ H) i ≫ diagonalHom p I = p :=
  includeFactor_iteratedTensorProductDesc R _ _ i

/-- On elements, the restriction to the diagonal is `p` on each factor. -/
@[simp]
theorem includeFactor_diagonalHom_apply (i : I) (x : H) :
    (diagonalHom p I).hom ((includeFactor R (fun _ : I ↦ H) i).hom x) = p.hom x :=
  includeFactor_iteratedTensorProductDesc_apply R (fun _ ↦ H) (fun _ ↦ p) i x

/-- The pullback of functions along `G^J → G^I` does not change the restriction to the diagonal. -/
@[reassoc (attr := simp)]
theorem iteratedTensorProductReindex_diagonalHom (f : I → J) :
    iteratedTensorProductReindex R (fun _ : J ↦ H) f ≫ diagonalHom p J = diagonalHom p I :=
  iteratedTensorProductReindex_desc R _ f _

variable (I) in
/-- The functions on `G^I` that are invariant under the left and the right translations by the
diagonal copy of `K`. -/
noncomputable def diagonalBiInvariants : Subalgebra R (tensorPower R H I) :=
  (diagonalHom p I).hom.toAlgHom.biInvariants

variable (I) in
/-- The functions on `G^I` that are bi-invariant under the diagonal copy of `K` are the bi-invariant
elements along the restriction `diagonalHom p I` of functions to `K`. -/
theorem diagonalBiInvariants_eq_biInvariants :
    diagonalBiInvariants p I =
      (diagonalHom p I).hom.toAlgHom.biInvariants :=
  (rfl)

/-- The bi-invariance under the diagonal copy of `K`, as two equations for the comultiplication. -/
@[simp]
theorem mem_diagonalBiInvariants {c : tensorPower R H I} :
    c ∈ diagonalBiInvariants p I ↔
      (diagonalHom p I).hom.toAlgHom.toLinearMap.lTensor _ (Coalgebra.comul (R := R) c) =
          c ⊗ₜ[R] 1 ∧
        (diagonalHom p I).hom.toAlgHom.toLinearMap.rTensor _ (Coalgebra.comul (R := R) c) =
          1 ⊗ₜ[R] c := by
  rw [diagonalBiInvariants_eq_biInvariants, AlgHom.mem_biInvariants]

/-- The pullback of functions along `G^J → G^I` preserves the bi-invariance under the diagonal copy
of `K`. -/
theorem reindex_mem_diagonalBiInvariants (f : I → J) {c : tensorPower R H I}
    (hc : c ∈ diagonalBiInvariants p I) :
    (iteratedTensorProductReindex R (fun _ : J ↦ H) f).hom c ∈ diagonalBiInvariants p J := by
  rw [diagonalBiInvariants_eq_biInvariants, ← iteratedTensorProductReindex_diagonalHom p f] at hc
  -- The bialgebra homomorphism of a composite is the composite of the homomorphisms by definition.
  exact BialgHom.map_mem_biInvariants _ hc

/-- The tuple of points of `G` that is constant with value the image of a point `a` of `K` is the
image of `a` under the diagonal map `K → G^I`. -/
theorem iteratedTensorProductPointsMulEquiv_symm_const (A : CommAlgCat.{v} R)
    (a : HopfAlgebra.points (R := R) (H := D) A) :
    (iteratedTensorProductPointsMulEquiv R A fun _ : I ↦ H).symm
        (fun _ ↦ BialgHom.mapDomain (A := A) p.hom a) =
      BialgHom.mapDomain (A := A) (diagonalHom p I).hom a :=
  -- `diagonalHom p I` is the morphism given by the constant family `p` by definition.
  iteratedTensorProductPointsMulEquiv_symm_mapDomain R A (fun _ : I ↦ H) (fun _ ↦ p) a

/-- **Bi-invariance at points.** A function on `G^I` that is bi-invariant under the diagonal copy of
`K` has the same value at the tuples `(a * g i * b)` and `(g i)`, for points `a` and `b` of `K`. -/
theorem apply_mul_mul_of_mem_diagonalBiInvariants (A : CommAlgCat.{v} R) {c : tensorPower R H I}
    (hc : c ∈ diagonalBiInvariants p I) (a b : HopfAlgebra.points (R := R) (H := D) A)
    (g : I → HopfAlgebra.points (R := R) (H := H) A) :
    ((iteratedTensorProductPointsMulEquiv R A fun _ : I ↦ H).symm fun i ↦
        BialgHom.mapDomain (A := A) p.hom a * g i * BialgHom.mapDomain (A := A) p.hom b).ofConv c =
      ((iteratedTensorProductPointsMulEquiv R A fun _ : I ↦ H).symm g).ofConv c := by
  have h : (iteratedTensorProductPointsMulEquiv R A fun _ : I ↦ H).symm (fun i ↦
      BialgHom.mapDomain (A := A) p.hom a * g i * BialgHom.mapDomain (A := A) p.hom b) =
      BialgHom.mapDomain (A := A) (diagonalHom p I).hom a *
        (iteratedTensorProductPointsMulEquiv R A fun _ : I ↦ H).symm g *
          BialgHom.mapDomain (A := A) (diagonalHom p I).hom b := by
    rw [← iteratedTensorProductPointsMulEquiv_symm_const,
      ← iteratedTensorProductPointsMulEquiv_symm_const, ← map_mul, ← map_mul]
    -- The product of tuples is the product in each coordinate.
    rfl
  rw [diagonalBiInvariants_eq_biInvariants] at hc
  rw [h, BialgHom.mapDomain_apply, BialgHom.mapDomain_apply]
  exact AlgHom.convMul_convMul_apply_of_mem_biInvariants hc a.ofConv b.ofConv _

end CommHopfAlgCat
