/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Product
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Quotient
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.InvariantTheory
import TauCeti.Algebra.Coalgebra.Comodule.Fixed.ExternalTensor
import TauCeti.RingTheory.Flat.Extensions
import TauCeti.RingTheory.TensorProduct.Quotient

/-!
# Invariant functions of a product of subgroups of affine groups

Let `G` and `G'` be affine groups over `R` with coordinate Hopf algebras `H` and `K`, and let
`N ⊆ G` and `N' ⊆ G'` be the closed subgroups cut out by Hopf ideals `I` and `J`. The product
`G × G'` has coordinate Hopf algebra `H ⊗[R] K`, and the closed subgroup `N × N'` is cut out by
the Hopf ideal `I ⊗ K + H ⊗ J`, the supremum of the images of `I` and `J` under the two
coordinate inclusions.

This file shows that the functions on `G × G'` invariant under right translation by `N × N'` are
the tensor product of the functions on `G` invariant under `N` and the functions on `G'`
invariant under `N'`:

```text
(H ⊗ K)^{N × N'} = H^N ⊗ K^{N'}   inside H ⊗ K,
```

when `H`, `K` and `H ⧸ H^N` are flat over `R`, as always holds over a field. Neither subgroup
needs to be normal.

When `N` and `N'` are normal, so is `N × N'`, and the comparison is an isomorphism of Hopf
algebras `H^N ⊗ K^{N'} ≅ (H ⊗ K)^{N × N'}` compatible with the inclusions into `H ⊗[R] K`. For
affine groups of finite type over a field the invariants of a normal subgroup are the coordinate
Hopf algebra of the fppf quotient (`TauCeti.CommHopfAlgCat.coinvariantsFppfQuotientIso`), so there
the isomorphism reads `(G × G') / (N × N') ≅ G / N × G' / N'`, compatibly with the quotient
projections.

The statement is the case of the regular representations of the general fact that the invariants
of an external tensor product of comodules are the tensor product of the invariants
(`TauCeti.Comodule.toSubmodule_fixedSubcomodule_externalTensor`): `H` and `K` are comodules over
the coordinate rings `H ⧸ I` of `N` and `K ⧸ J` of `N'`, and `H ⊗ K` is a comodule over
`(H ⧸ I) ⊗ (K ⧸ J)`, the coordinate ring of `N × N'`.

## Main declarations

* `TauCeti.HopfIdeal.mem_coinvariants_map_includeLeft_sup_map_includeRight_iff`: invariance
  under `N × N'` is tested on the tensor product of the two quotient maps.
* `TauCeti.HopfIdeal.coinvariants_map_includeLeft_sup_map_includeRight`: the invariants of
  `N × N'` are the tensor product of the invariants of `N` and of `N'`.
* `TauCeti.HopfIdeal.coinvariantsTensorProductEquiv`: the same statement as an isomorphism of
  algebras `H^N ⊗ K^{N'} ≃ (H ⊗ K)^{N × N'}`, with no normality.
* `TauCeti.HopfIdeal.finrank_coinvariants_map_includeLeft_sup_map_includeRight`: over a field,
  the dimension of the invariants of `N × N'` is the product of the dimensions of the invariants
  of `N` and of `N'`.
* `TauCeti.CommHopfAlgCat.coinvariantsTensorProductIso`: for normal subgroups, the isomorphism
  of Hopf algebras `H^N ⊗ K^{N'} ≅ (H ⊗ K)^{N × N'}`, and
  `TauCeti.CommHopfAlgCat.coinvariantsTensorProductIsoOfEq`, its variant for any Hopf ideal equal
  to the one cutting out `N × N'`.
* `TauCeti.CommHopfAlgCat.coinvariantsTensorProductIso_hom_comp_coinvariantsι`: followed by the
  inclusion of the invariants of `N × N'`, the isomorphism is the tensor product of the
  inclusions of the invariants of `N` and of `N'`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Section 5.c, for quotients of affine groups.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Section 16.3.
-/

public section

open CategoryTheory
open scoped TensorProduct
open TauCeti.Bialgebra.TensorProduct (includeLeft includeRight)

namespace TauCeti

universe u v w

namespace HopfIdeal

variable {R : Type u} [CommRing R] {H : Type v} {K : Type w} [CommRing H] [CommRing K]
  [HopfAlgebra R H] [HopfAlgebra R K] (I : HopfIdeal R H) (J : HopfIdeal R K)

/-- Invariance under a product subgroup is tested on the tensor product of the two quotient maps:
a function `z` on `G × G'` is invariant under `N × N'` exactly when
`(id ⊗ (π ⊗ π')) (Δ z) = z ⊗ 1`, where `π : H → H ⧸ I` and `π' : K → K ⧸ J` are the coordinate
maps of the inclusions of `N` and of `N'`. -/
theorem mem_coinvariants_map_includeLeft_sup_map_includeRight_iff {z : H ⊗[R] K} :
    z ∈ (I.map (includeLeft (H₂ := K)) ⊔ J.map (includeRight (H₁ := H))).coinvariants ↔
      Algebra.TensorProduct.map (AlgHom.id R (H ⊗[R] K))
          (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I.toIdeal)
            (Ideal.Quotient.mkₐ R J.toIdeal)) (Coalgebra.comul (R := R) z) =
        z ⊗ₜ[R] (1 : (H ⧸ I.toIdeal) ⊗[R] (K ⧸ J.toIdeal)) := by
  -- The quotient of `H ⊗ K` by `I ⊗ K + H ⊗ J` is `H ⧸ I ⊗ K ⧸ J`.
  have hL : I.toIdeal.map ((Algebra.TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] K) :
        H →+* H ⊗[R] K) ⊔ J.toIdeal.map ((Algebra.TensorProduct.includeRight :
        K →ₐ[R] H ⊗[R] K) : K →+* H ⊗[R] K) =
      (I.map (includeLeft (H₂ := K)) ⊔ J.map (includeRight (H₁ := H))).toIdeal := by
    have hl : ((includeLeft : H →ₐc[R] H ⊗[R] K) : H →+* H ⊗[R] K) =
        ((Algebra.TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] K) : H →+* H ⊗[R] K) :=
      RingHom.ext fun x ↦ by simp
    have hr : ((includeRight : K →ₐc[R] H ⊗[R] K) : K →+* H ⊗[R] K) =
        ((Algebra.TensorProduct.includeRight : K →ₐ[R] H ⊗[R] K) : K →+* H ⊗[R] K) :=
      RingHom.ext fun x ↦ by simp
    rw [sup_toIdeal, map_toIdeal, map_toIdeal, hl, hr]
  obtain ⟨e, he⟩ : ∃ e : (H ⧸ I.toIdeal) ⊗[R] (K ⧸ J.toIdeal) ≃ₐ[R] (H ⊗[R] K) ⧸
      (I.map (includeLeft (H₂ := K)) ⊔ J.map (includeRight (H₁ := H))).toIdeal,
      e.toAlgHom.comp (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I.toIdeal)
        (Ideal.Quotient.mkₐ R J.toIdeal)) = Ideal.Quotient.mkₐ R _ :=
    ⟨(Algebra.TensorProduct.quotientTensorQuotientEquiv (A := R) I.toIdeal J.toIdeal).trans
      (Ideal.quotientEquivAlgOfEq R hL), Algebra.TensorProduct.ext' fun a b ↦ by
        rw [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.mkₐ_eq_mk, AlgEquiv.toAlgHom_apply, AlgEquiv.trans_apply,
          Algebra.TensorProduct.quotientTensorQuotientEquiv_tmul,
          Ideal.quotientEquivAlgOfEq_mk, Ideal.Quotient.mkₐ_eq_mk]⟩
  have hinj : Function.Injective
      (Algebra.TensorProduct.map (AlgHom.id R (H ⊗[R] K)) e.toAlgHom) :=
    (Algebra.TensorProduct.congr AlgEquiv.refl e).injective
  rw [mem_coinvariants_iff, ← hinj.eq_iff, ← AlgHom.comp_apply,
    ← Algebra.TensorProduct.map_id_comp, he, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    map_one]

/-- With `H` and `K` regarded as comodules over the coordinate rings `H ⧸ I` of `N` and `K ⧸ J`
of `N'`, the external coaction on `H ⊗ K` is `(id ⊗ (π ⊗ π')) ∘ Δ`. -/
private theorem externalCoact_corestrict_mkBialgHom (z : H ⊗[R] K) :
    letI : Comodule R (H ⧸ I.toIdeal) H :=
      Comodule.Corestrict (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal).toCoalgHom
    letI : Comodule R (K ⧸ J.toIdeal) K :=
      Comodule.Corestrict (Bialgebra.Quotient.mkBialgHom (R := R) J.toIdeal).toCoalgHom
    Comodule.externalCoact (R := R) (B := H ⧸ I.toIdeal) (C := K ⧸ J.toIdeal) z =
      Algebra.TensorProduct.map (AlgHom.id R (H ⊗[R] K))
        (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I.toIdeal)
          (Ideal.Quotient.mkₐ R J.toIdeal)) (Coalgebra.comul (R := R) z) := by
  have hmap : (Algebra.TensorProduct.map (AlgHom.id R (H ⊗[R] K))
      (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I.toIdeal)
        (Ideal.Quotient.mkₐ R J.toIdeal))).toLinearMap =
      TensorProduct.map LinearMap.id (Coalgebra.TensorProduct.map
        (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal).toCoalgHom
        (Bialgebra.Quotient.mkBialgHom (R := R) J.toIdeal).toCoalgHom).toLinearMap := by
    simp only [Algebra.TensorProduct.toLinearMap_map, AlgHom.toLinearMap_id,
      CoalgHom.toLinearMap_eq_ofClass, Coalgebra.TensorProduct.map_toLinearMap,
      TensorProduct.AlgebraTensorModule.map_eq]
    rfl
  -- Corestricting both factors is corestricting the regular comodule `H ⊗ K` along `π ⊗ π'`.
  have h := congrArg (fun c : Comodule R ((H ⧸ I.toIdeal) ⊗[R] (K ⧸ J.toIdeal)) (H ⊗[R] K) ↦
    c.coact z) (Comodule.externalTensor_corestrict (R := R) (M := H) (N := K)
      (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal).toCoalgHom
      (Bialgebra.Quotient.mkBialgHom (R := R) J.toIdeal).toCoalgHom)
  simp only [Comodule.externalTensor_coact, Comodule.corestrict_coact_apply,
    Comodule.externalCoact_regular] at h
  exact h.trans (DFunLike.congr_fun hmap _).symm

/-- **Invariants of a product of subgroups.** For closed subgroups `N ⊆ G` and `N' ⊆ G'` of
affine groups, cut out by Hopf ideals `I` of `H` and `J` of `K`, the functions on `G × G'`
invariant under right translation by `N × N'` are the tensor product of the functions on `G`
invariant under `N` and the functions on `G'` invariant under `N'`, as subalgebras of
`H ⊗[R] K`. This holds when `H`, `K` and `H ⧸ H^N` are flat, for instance over a field, and needs
no normality. -/
theorem coinvariants_map_includeLeft_sup_map_includeRight [Module.Flat R H] [Module.Flat R K]
    [Module.Flat R (H ⧸ Subalgebra.toSubmodule I.coinvariants)] :
    (I.map (includeLeft (H₂ := K)) ⊔ J.map (includeRight (H₁ := H))).coinvariants =
      (Algebra.TensorProduct.map I.coinvariants.val J.coinvariants.val).range := by
  -- `H` and `K` are comodules over the coordinate rings `H ⧸ I` of `N` and `K ⧸ J` of `N'`, and
  -- `H ⊗ K` is their external tensor product.
  let : Comodule R (H ⧸ I.toIdeal) H :=
    Comodule.Corestrict (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal).toCoalgHom
  let : Comodule R (K ⧸ J.toIdeal) K :=
    Comodule.Corestrict (Bialgebra.Quotient.mkBialgHom (R := R) J.toIdeal).toCoalgHom
  let := Comodule.externalTensor (R := R) (B := H ⧸ I.toIdeal) (C := K ⧸ J.toIdeal) (M := H)
    (N := K)
  have hI : (Comodule.fixedSubcomodule R (H ⧸ I.toIdeal) H).toSubmodule =
      Subalgebra.toSubmodule I.coinvariants :=
    toSubmodule_fixedSubcomodule_corestrict_regular (H := .of R H) I
  have hJ : (Comodule.fixedSubcomodule R (K ⧸ J.toIdeal) K).toSubmodule =
      Subalgebra.toSubmodule J.coinvariants :=
    toSubmodule_fixedSubcomodule_corestrict_regular (H := .of R K) J
  have : Module.Flat R (H ⧸ (Comodule.fixedSubcomodule R (H ⧸ I.toIdeal) H).toSubmodule) := by
    rwa [hI]
  have key := Comodule.toSubmodule_fixedSubcomodule_externalTensor (k := R)
    (B := H ⧸ I.toIdeal) (C := K ⧸ J.toIdeal) (M := H) (N := K)
  rw [hI, hJ] at key
  ext z
  have hc : Comodule.externalCoact (R := R) (B := H ⧸ I.toIdeal) (C := K ⧸ J.toIdeal) z =
      Algebra.TensorProduct.map (AlgHom.id R (H ⊗[R] K))
        (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I.toIdeal)
          (Ideal.Quotient.mkₐ R J.toIdeal)) (Coalgebra.comul (R := R) z) :=
    externalCoact_corestrict_mkBialgHom I J z
  have hz : z ∈ (Algebra.TensorProduct.map I.coinvariants.val J.coinvariants.val).range ↔
      z ∈ (Comodule.fixedSubcomodule R ((H ⧸ I.toIdeal) ⊗[R] (K ⧸ J.toIdeal))
        (H ⊗[R] K)).toSubmodule := by
    rw [key]
    exact Iff.rfl
  rw [hz, mem_coinvariants_map_includeLeft_sup_map_includeRight_iff,
    Subcomodule.mem_toSubmodule, Comodule.mem_fixedSubcomodule,
    Comodule.externalTensor_coact, hc]

section Equiv

variable [Module.Flat R H] [Module.Flat R K]
  [Module.Flat R (H ⧸ Subalgebra.toSubmodule I.coinvariants)]

/-- **Invariants of a product of subgroups, as an algebra.** For closed subgroups `N ⊆ G` and
`N' ⊆ G'` of affine groups, cut out by Hopf ideals `I` of `H` and `J` of `K`, the tensor product
of the algebra of `N`-invariant functions on `G` and the algebra of `N'`-invariant functions on
`G'` is isomorphic to the algebra of `N × N'`-invariant functions on `G × G'`. On elements it
sends `a ⊗ b` to `a ⊗ b`. This holds when `H`, `K` and `H ⧸ H^N` are flat, for instance over a
field, and needs no normality. -/
noncomputable def coinvariantsTensorProductEquiv :
    I.coinvariants ⊗[R] J.coinvariants ≃ₐ[R]
      (I.map (includeLeft (H₂ := K)) ⊔ J.map (includeRight (H₁ := H))).coinvariants :=
  have : Module.Flat R I.coinvariants :=
    Submodule.flat_of_flat_quotient (Subalgebra.toSubmodule I.coinvariants)
  (AlgEquiv.ofInjective (Algebra.TensorProduct.map I.coinvariants.val J.coinvariants.val)
    (TensorProduct.map_injective_of_flat_flat' I.coinvariants.val.toLinearMap
      J.coinvariants.val.toLinearMap Subtype.val_injective Subtype.val_injective)).trans
    (Subalgebra.equivOfEq _ _ (coinvariants_map_includeLeft_sup_map_includeRight I J).symm)

/-- The equivalence `coinvariantsTensorProductEquiv` sends `a ⊗ b` to `a ⊗ b`: followed by the
inclusion into `H ⊗[R] K`, it is the tensor product of the two inclusions of invariants. -/
@[simp]
theorem coe_coinvariantsTensorProductEquiv_apply (z : I.coinvariants ⊗[R] J.coinvariants) :
    (coinvariantsTensorProductEquiv I J z : H ⊗[R] K) =
      Algebra.TensorProduct.map I.coinvariants.val J.coinvariants.val z :=
  (rfl)

end Equiv

/-- Over a field, the dimension of the algebra of functions on `G × G'` invariant under a product
subgroup `N × N'` is the product of the dimensions of the algebra of `N`-invariant functions on
`G` and of the algebra of `N'`-invariant functions on `G'`. -/
theorem finrank_coinvariants_map_includeLeft_sup_map_includeRight {k : Type u} [Field k]
    {H : Type v} {K : Type w} [CommRing H] [CommRing K] [HopfAlgebra k H] [HopfAlgebra k K]
    (I : HopfIdeal k H) (J : HopfIdeal k K) :
    Module.finrank k
        (I.map (includeLeft (H₂ := K)) ⊔ J.map (includeRight (H₁ := H))).coinvariants =
      Module.finrank k I.coinvariants * Module.finrank k J.coinvariants := by
  rw [← (coinvariantsTensorProductEquiv I J).toLinearEquiv.finrank_eq,
    Module.finrank_tensorProduct]

end HopfIdeal

namespace CommHopfAlgCat

open _root_.CommHopfAlgCat

noncomputable section

variable {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{v} R}
  {I : HopfIdeal R H} {J : HopfIdeal R K}
variable [Module.Flat R H] [Module.Flat R I.coinvariants]
  [Module.Flat R (H ⧸ Subalgebra.toSubmodule I.coinvariants)]
  [Module.Flat R K] [Module.Flat R J.coinvariants]
  [Module.Flat R (K ⧸ Subalgebra.toSubmodule J.coinvariants)]

/-- The morphism induced on the tensor product by the two inclusions of invariants is, on
elements, the tensor product of the inclusions of the underlying invariant subalgebras. -/
private theorem tensorProductDesc_coinvariantsι_apply (hI : I.IsNormal) (hJ : J.IsNormal)
    (z : I.coinvariants ⊗[R] J.coinvariants) :
    (tensorProductDesc (coinvariantsι hI ≫ includeLeft H K)
        (coinvariantsι hJ ≫ includeRight H K)).hom z =
      Algebra.TensorProduct.map I.coinvariants.val J.coinvariants.val z := by
  induction z with
  | tmul a b =>
    rw [tensorProductDesc_apply_tmul, CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_comp,
      BialgHom.comp_apply, BialgHom.comp_apply, coinvariantsι, coinvariantsι,
      hopfSubalgebraι_apply, hopfSubalgebraι_apply, _root_.CommHopfAlgCat.includeLeft,
      _root_.CommHopfAlgCat.includeRight, hom_ofHom, hom_ofHom]
    simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable
  [Module.Flat R (I.map (includeLeft (H₂ := K)) ⊔ J.map (includeRight (H₁ := H))).coinvariants]
  [Module.Flat R ((H ⊗[R] K) ⧸ Subalgebra.toSubmodule
    (I.map (includeLeft (H₂ := K)) ⊔ J.map (includeRight (H₁ := H))).coinvariants)]

/-- The tensor product of the two inclusions of invariants, corestricted to the invariants of the
product subgroup. -/
private def coinvariantsTensorProductHom (hI : I.IsNormal) (hJ : J.IsNormal) :
    tensorProduct (coinvariants hI) (coinvariants hJ) ⟶
      coinvariants (H := tensorProduct H K) (hI.map_includeLeft_sup_map_includeRight hJ) :=
  liftHopfSubalgebra (H := tensorProduct H K)
    (hI.map_includeLeft_sup_map_includeRight hJ).isHopfSubalgebra_coinvariants
    (tensorProductDesc (coinvariantsι hI ≫ includeLeft H K) (coinvariantsι hJ ≫ includeRight H K))
    fun z ↦ by
      rw [HopfIdeal.coinvariants_map_includeLeft_sup_map_includeRight]
      exact ⟨z, (tensorProductDesc_coinvariantsι_apply hI hJ z).symm⟩

private theorem coe_coinvariantsTensorProductHom_apply (hI : I.IsNormal) (hJ : J.IsNormal)
    (z : I.coinvariants ⊗[R] J.coinvariants) :
    ((coinvariantsTensorProductHom hI hJ).hom z : H ⊗[R] K) =
      Algebra.TensorProduct.map I.coinvariants.val J.coinvariants.val z := by
  rw [coinvariantsTensorProductHom, coe_liftHopfSubalgebra_apply]
  exact tensorProductDesc_coinvariantsι_apply hI hJ z

private theorem coinvariantsTensorProductHom_bijective (hI : I.IsNormal) (hJ : J.IsNormal) :
    Function.Bijective (coinvariantsTensorProductHom hI hJ).hom := by
  have h : ⇑(coinvariantsTensorProductHom hI hJ).hom =
      HopfIdeal.coinvariantsTensorProductEquiv I J :=
    funext fun z ↦ Subtype.ext ((coe_coinvariantsTensorProductHom_apply hI hJ z).trans
      (HopfIdeal.coe_coinvariantsTensorProductEquiv_apply I J z).symm)
  rw [h]
  exact (HopfIdeal.coinvariantsTensorProductEquiv I J).bijective

/-- **Invariants of a product of normal subgroups, as a Hopf algebra.** For normal closed
subgroups `N ⊆ G` and `N' ⊆ G'` of affine groups, cut out by normal Hopf ideals `I` of `H` and `J`
of `K`, the tensor product of the Hopf algebra of `N`-invariant functions on `G` and the Hopf
algebra of `N'`-invariant functions on `G'` is isomorphic to the Hopf algebra of
`N × N'`-invariant functions on `G × G'`. On elements it sends `a ⊗ b` to `a ⊗ b`.

The two flatness hypotheses on the invariants of `N × N'` are automatic over a field. -/
def coinvariantsTensorProductIso (hI : I.IsNormal) (hJ : J.IsNormal) :
    tensorProduct (coinvariants hI) (coinvariants hJ) ≅
      coinvariants (H := tensorProduct H K) (hI.map_includeLeft_sup_map_includeRight hJ) :=
  -- Keep the bundled Hopf structures visible when the carriers are subalgebras: they are not
  -- instances on the unbundled subtypes independently of the normality proofs.
  letI := (tensorProduct (coinvariants hI) (coinvariants hJ)).hopfAlgebra
  letI := (coinvariants (H := tensorProduct H K)
    (hI.map_includeLeft_sup_map_includeRight hJ)).hopfAlgebra
  _root_.CommHopfAlgCat.isoMk (BialgEquiv.ofBijective
    (coinvariantsTensorProductHom hI hJ).hom (coinvariantsTensorProductHom_bijective hI hJ))

/-- The comparison `coinvariantsTensorProductIso` sends `a ⊗ b` to `a ⊗ b`: followed by the
inclusion into `H ⊗[R] K`, it is the tensor product of the two inclusions of invariants. -/
@[simp]
theorem coe_coinvariantsTensorProductIso_hom_apply (hI : I.IsNormal) (hJ : J.IsNormal)
    (z : I.coinvariants ⊗[R] J.coinvariants) :
    ((coinvariantsTensorProductIso hI hJ).hom.hom z : H ⊗[R] K) =
      Algebra.TensorProduct.map I.coinvariants.val J.coinvariants.val z :=
  coe_coinvariantsTensorProductHom_apply hI hJ z

/-- The comparison `coinvariantsTensorProductIso`, followed by the inclusion of the
`N × N'`-invariant functions into `H ⊗[R] K`, is the tensor product of the inclusions of the
`N`-invariant functions into `H` and of the `N'`-invariant functions into `K`. -/
@[reassoc (attr := simp)]
theorem coinvariantsTensorProductIso_hom_comp_coinvariantsι (hI : I.IsNormal) (hJ : J.IsNormal) :
    (coinvariantsTensorProductIso hI hJ).hom ≫
        coinvariantsι (H := tensorProduct H K) (hI.map_includeLeft_sup_map_includeRight hJ) =
      tensorProductDesc (coinvariantsι hI ≫ includeLeft H K)
        (coinvariantsι hJ ≫ includeRight H K) := by
  apply hom_ext
  ext z
  rw [CommHopfAlgCat.hom_comp, BialgHom.comp_apply, coinvariantsι, hopfSubalgebraι_apply,
    coe_coinvariantsTensorProductIso_hom_apply, tensorProductDesc_coinvariantsι_apply]

/-- The inverse of the comparison `coinvariantsTensorProductIso` carries the tensor product of the
inclusions of the `N`-invariant and of the `N'`-invariant functions to the inclusion of the
`N × N'`-invariant functions into `H ⊗[R] K`. -/
@[reassoc (attr := simp)]
theorem coinvariantsTensorProductIso_inv_comp_tensorProductDesc (hI : I.IsNormal)
    (hJ : J.IsNormal) :
    (coinvariantsTensorProductIso hI hJ).inv ≫
        tensorProductDesc (coinvariantsι hI ≫ includeLeft H K)
          (coinvariantsι hJ ≫ includeRight H K) =
      coinvariantsι (H := tensorProduct H K) (hI.map_includeLeft_sup_map_includeRight hJ) := by
  rw [← coinvariantsTensorProductIso_hom_comp_coinvariantsι hI hJ, Iso.inv_hom_id_assoc]

/-- The comparison `coinvariantsTensorProductIso` with target the invariants of any Hopf ideal
equal to the one cutting out the product subgroup `N × N'`. -/
def coinvariantsTensorProductIsoOfEq (hI : I.IsNormal) (hJ : J.IsNormal)
    {L : HopfIdeal R (H ⊗[R] K)} [Module.Flat R L.coinvariants]
    [Module.Flat R ((H ⊗[R] K) ⧸ Subalgebra.toSubmodule L.coinvariants)] (hL : L.IsNormal)
    (h : I.map (includeLeft (H₂ := K)) ⊔ J.map (includeRight (H₁ := H)) = L) :
    tensorProduct (coinvariants hI) (coinvariants hJ) ≅
      coinvariants (H := tensorProduct H K) hL :=
  coinvariantsTensorProductIso hI hJ ≪≫ eqToIso (coinvariants_eq_of_eq
    (H := tensorProduct H K) (hI.map_includeLeft_sup_map_includeRight hJ) hL h)

/-- The comparison `coinvariantsTensorProductIsoOfEq`, followed by the inclusion of the
invariants of its target, is the tensor product of the inclusions of the `N`-invariant functions
into `H` and of the `N'`-invariant functions into `K`. -/
@[reassoc (attr := simp)]
theorem coinvariantsTensorProductIsoOfEq_hom_comp_coinvariantsι (hI : I.IsNormal)
    (hJ : J.IsNormal) {L : HopfIdeal R (H ⊗[R] K)} [Module.Flat R L.coinvariants]
    [Module.Flat R ((H ⊗[R] K) ⧸ Subalgebra.toSubmodule L.coinvariants)] (hL : L.IsNormal)
    (h : I.map (includeLeft (H₂ := K)) ⊔ J.map (includeRight (H₁ := H)) = L) :
    (coinvariantsTensorProductIsoOfEq hI hJ hL h).hom ≫
        coinvariantsι (H := tensorProduct H K) hL =
      tensorProductDesc (coinvariantsι hI ≫ includeLeft H K)
        (coinvariantsι hJ ≫ includeRight H K) := by
  rw [coinvariantsTensorProductIsoOfEq, Iso.trans_hom, eqToIso.hom, Category.assoc,
    eqToHom_comp_coinvariantsι (H := tensorProduct H K) _ hL h,
    coinvariantsTensorProductIso_hom_comp_coinvariantsι]

/-- The comparison `coinvariantsTensorProductIsoOfEq` sends `a ⊗ b` to `a ⊗ b`: followed by the
inclusion into `H ⊗[R] K`, it is the tensor product of the two inclusions of invariants. -/
@[simp]
theorem coe_coinvariantsTensorProductIsoOfEq_hom_apply (hI : I.IsNormal) (hJ : J.IsNormal)
    {L : HopfIdeal R (H ⊗[R] K)} [Module.Flat R L.coinvariants]
    [Module.Flat R ((H ⊗[R] K) ⧸ Subalgebra.toSubmodule L.coinvariants)] (hL : L.IsNormal)
    (h : I.map (includeLeft (H₂ := K)) ⊔ J.map (includeRight (H₁ := H)) = L)
    (z : I.coinvariants ⊗[R] J.coinvariants) :
    ((coinvariantsTensorProductIsoOfEq hI hJ hL h).hom.hom z : H ⊗[R] K) =
      Algebra.TensorProduct.map I.coinvariants.val J.coinvariants.val z := by
  rw [← tensorProductDesc_coinvariantsι_apply hI hJ z,
    ← coinvariantsTensorProductIsoOfEq_hom_comp_coinvariantsι hI hJ hL h,
    CommHopfAlgCat.hom_comp, BialgHom.comp_apply, coinvariantsι, hopfSubalgebraι_apply]

/-- The inverse of the comparison `coinvariantsTensorProductIsoOfEq` carries the tensor product
of the inclusions of the `N`-invariant and of the `N'`-invariant functions to the inclusion of
the invariants of its target. -/
@[reassoc (attr := simp)]
theorem coinvariantsTensorProductIsoOfEq_inv_comp_tensorProductDesc (hI : I.IsNormal)
    (hJ : J.IsNormal) {L : HopfIdeal R (H ⊗[R] K)} [Module.Flat R L.coinvariants]
    [Module.Flat R ((H ⊗[R] K) ⧸ Subalgebra.toSubmodule L.coinvariants)] (hL : L.IsNormal)
    (h : I.map (includeLeft (H₂ := K)) ⊔ J.map (includeRight (H₁ := H)) = L) :
    (coinvariantsTensorProductIsoOfEq hI hJ hL h).inv ≫
        tensorProductDesc (coinvariantsι hI ≫ includeLeft H K)
          (coinvariantsι hJ ≫ includeRight H K) =
      coinvariantsι (H := tensorProduct H K) hL := by
  rw [← coinvariantsTensorProductIsoOfEq_hom_comp_coinvariantsι hI hJ hL h,
    Iso.inv_hom_id_assoc]

end

end CommHopfAlgCat

end TauCeti
