/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Factor

/-!
# The Weyl group of a diagonalizable subgroup of a finite product

Let an affine group `G = Spec A` over a commutative ring `R` be the product of affine groups
`G i = Spec (H i)`, for `i` in a finite type. Let `D(X) → G` be a closed diagonalizable subgroup,
with coordinate map `π : A → R[X]`. Assume that its projection to every factor is the composite of
a closed immersion `D(Y i) → G i`, with coordinate map `ρ i`, and the homomorphism `D(X) → D(Y i)`
given by `q i : Y i →* X`. The main example is a maximal torus of `G`, which is a product of maximal
tori of the factors. This file compares the Weyl group of `D(X)` in `G` with those of `D(Y i)` in
`G i`. The adjoint weights are compared in
`TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Product`.

The product decomposition is given by the coordinate maps `p i : H i → A` of the projections, which
need not be the standard ones. So the result applies to groups that become products only after an
extension of the base ring, such as Weil restrictions.

## Main results

* `TauCeti.CommHopfAlgCat.mem_weylGroup_of_forall_factor`: an automorphism of `X` that is
  compatible through every `q i` with an element of the Weyl group of `D(Y i)` in `G i` lies in the
  Weyl group of `D(X)` in `G`. For a product of maximal tori this gives the products of the elements
  of the Weyl groups of the factors.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.
-/

public section

open CategoryTheory WithConv
open CommHopfAlgCat (includeFactor iteratedTensorProductDesc iteratedTensorProductPointsMulEquiv)

namespace TauCeti.CommHopfAlgCat

universe u

variable {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {ι : Type*} [Finite ι]
  {H : ι → _root_.CommHopfAlgCat.{u} R} {G : _root_.CommHopfAlgCat.{u} R} (p : ∀ i, H i ⟶ G)
  [IsIso (iteratedTensorProductDesc R H p)]
  {X : Type*} {Y : ι → Type*} [CommGroup X] [∀ i, CommGroup (Y i)]
  {π : G →ₐc[R] MonoidAlgebra R X} {ρ : ∀ i, H i →ₐc[R] MonoidAlgebra R (Y i)}
  {q : ∀ i, Y i →* X}

/-- **Elements of the Weyl group of a product from elements for the factors.** Let `w` be an
automorphism of `X` that is compatible, through every `q i : Y i →* X`, with an element `v i` of the
Weyl group of `D(Y i)` in `G i`. Then `w` lies in the Weyl group of `D(X)` in the product `G` of the
`G i`. -/
theorem mem_weylGroup_of_forall_factor (hπ : Function.Surjective π)
    (hρ : ∀ i, Function.Surjective (ρ i))
    (h : ∀ i, π.comp (p i).hom = (MonoidAlgebra.mapDomainBialgHom R (q i)).comp (ρ i))
    {w : MulAut X} {v : ∀ i, MulAut (Y i)} (hv : ∀ i, v i ∈ BialgHom.weylGroup (ρ i) (hρ i))
    (hw : ∀ i y, w (q i y) = q i (v i y)) : w ∈ BialgHom.weylGroup π hπ := by
  simp only [BialgHom.mem_weylGroup_iff] at hv ⊢
  choose n hn using hv
  let d := iteratedTensorProductDesc R H p
  let g : WithConv (G →ₐ[R] R) := BialgHom.mapDomain (inv d).hom
    ((iteratedTensorProductPointsMulEquiv R (.of R R) H).symm n)
  have hg (i : ι) : BialgHom.mapDomain (p i).hom g = n i := by
    have hd : p i ≫ inv d = includeFactor R H i := by
      rw [IsIso.comp_inv_eq]
      exact (_root_.CommHopfAlgCat.includeFactor_iteratedTensorProductDesc R H p i).symm
    rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← _root_.CommHopfAlgCat.hom_comp, hd]
    exact _root_.CommHopfAlgCat.mapDomain_iteratedTensorProductPointsMulEquiv_symm R (.of R R) H n i
  refine ⟨g, _root_.CommHopfAlgCat.algHom_ext_of_surjective_iteratedTensorProductDesc
    (ConcreteCategory.bijective_of_isIso d).2 fun i ↦ ?_⟩
  have h' : π.toAlgHom.comp (p i).hom.toAlgHom =
      (MonoidAlgebra.mapDomainBialgHom R (q i)).toAlgHom.comp (ρ i).toAlgHom := by
    rw [← BialgHom.comp_toAlgHom, h, BialgHom.comp_toAlgHom]
  have hwq : (MonoidAlgebra.domCongr R R w).toAlgHom.comp
      (MonoidAlgebra.mapDomainBialgHom R (q i)).toAlgHom =
        (MonoidAlgebra.mapDomainBialgHom R (q i)).toAlgHom.comp
          (MonoidAlgebra.domCongr R R (v i)).toAlgHom := by
    ext y
    simp [hw]
  let m := (MonoidAlgebra.mapDomainBialgHom R (q i)).toAlgHom
  calc (π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g⁻¹)).comp (p i).hom.toAlgHom
    _ = (π.toAlgHom.comp (p i).hom.toAlgHom).comp (HopfAlgebra.pointConjugationAlgHom (n i)⁻¹) := by
      rw [AlgHom.comp_assoc, ← BialgHom.comp_pointConjugationAlgHom_mapDomain, map_inv, hg,
        AlgHom.comp_assoc]
    _ = m.comp ((ρ i).toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom (n i)⁻¹)) := by
      rw [h', AlgHom.comp_assoc]
    _ = (m.comp (MonoidAlgebra.domCongr R R (v i)).toAlgHom).comp (ρ i).toAlgHom := by
      rw [hn, AlgHom.comp_assoc]
    _ = (MonoidAlgebra.domCongr R R w).toAlgHom.comp (m.comp (ρ i).toAlgHom) := by
      rw [← hwq, AlgHom.comp_assoc]
    _ = ((MonoidAlgebra.domCongr R R w).toAlgHom.comp π.toAlgHom).comp (p i).hom.toAlgHom := by
      rw [← h', AlgHom.comp_assoc]

end TauCeti.CommHopfAlgCat
