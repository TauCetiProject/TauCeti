/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Product
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Intersection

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

An invariant function `f` on `G × G'` is recovered from its comultiplication through the two
projections of `H ⊗ K`, as `f (g, g') = f ((g, 1) * (1, g'))`; since comultiplication maps the
invariants into `(H ⊗ K) ⊗ (H ⊗ K)^{N × N'}` and the second projection maps invariants to
invariants, `f` lies in `H ⊗ K^{N'}`. Writing `(g, g') = (1, g') * (g, 1)` instead shows that `f`
lies in `H^N ⊗ K`, and the two submodules meet in `H^N ⊗ K^{N'}`.

## Main declarations

* `TauCeti.HopfIdeal.coinvariants_map_includeLeft_sup_map_includeRight`: the invariants of
  `N × N'` are the tensor product of the invariants of `N` and of `N'`.
* `TauCeti.HopfIdeal.IsNormal.map_includeLeft_sup_map_includeRight`: a product of normal closed
  subgroups is normal.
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
open TauCeti.Bialgebra.TensorProduct (includeLeft includeRight projectLeft projectRight)

namespace TauCeti

universe u v

namespace HopfIdeal

variable {R : Type u} [CommRing R] {H K : Type v} [CommRing H] [CommRing K]
  [HopfAlgebra R H] [HopfAlgebra R K] (I : HopfIdeal R H) (J : HopfIdeal R K)

/-- A product of normal closed subgroups is normal in the product group: if the Hopf ideals `I`
of `H` and `J` of `K` are normal, so is the Hopf ideal `I ⊗ K + H ⊗ J` of `H ⊗[R] K`. -/
theorem IsNormal.map_includeLeft_sup_map_includeRight {I : HopfIdeal R H} {J : HopfIdeal R K}
    (hI : I.IsNormal) (hJ : J.IsNormal) :
    (I.map (includeLeft (H₂ := K)) ⊔ J.map (includeRight (H₁ := H))).IsNormal :=
  (hI.map _).sup (hJ.map _)

/-- The first projection of a function on `G × G'` invariant under `N × N'`, its restriction to
`G × 1`, is invariant under `N`. -/
theorem projectLeft_mem_coinvariants {z : H ⊗[R] K}
    (hz : z ∈ (I.map (includeLeft (H₂ := K)) ⊔ J.map (includeRight (H₁ := H))).coinvariants) :
    projectLeft (R := R) (H₁ := H) (H₂ := K) z ∈ I.coinvariants := by
  refine map_mem_coinvariants projectLeft ?_ hz
  rw [sup_toIdeal, map_toIdeal, map_toIdeal]
  refine sup_le (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_)
    (Ideal.map_le_iff_le_comap.mpr fun y hy ↦ ?_)
  · simpa using hx
  · simp [J.counit_eq_zero (mem_toIdeal.mp hy)]

/-- The second projection of a function on `G × G'` invariant under `N × N'`, its restriction to
`1 × G'`, is invariant under `N'`. -/
theorem projectRight_mem_coinvariants {z : H ⊗[R] K}
    (hz : z ∈ (I.map (includeLeft (H₂ := K)) ⊔ J.map (includeRight (H₁ := H))).coinvariants) :
    projectRight (R := R) (H₁ := H) (H₂ := K) z ∈ J.coinvariants := by
  refine map_mem_coinvariants projectRight ?_ hz
  rw [sup_toIdeal, map_toIdeal, map_toIdeal]
  refine sup_le (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_)
    (Ideal.map_le_iff_le_comap.mpr fun y hy ↦ ?_)
  · simp [I.counit_eq_zero (mem_toIdeal.mp hx)]
  · simpa using hy

variable {I J} in
/-- The product `(g, g') ↦ a g * b g'` of a function on `G` invariant under `N` and a function
on `G'` invariant under `N'` is invariant under `N × N'`. -/
theorem tmul_mem_coinvariants_map_includeLeft_sup_map_includeRight {a : H} {b : K}
    (ha : a ∈ I.coinvariants) (hb : b ∈ J.coinvariants) :
    a ⊗ₜ[R] b ∈
      (I.map (includeLeft (H₂ := K)) ⊔ J.map (includeRight (H₁ := H))).coinvariants := by
  have hl : includeLeft (R := R) (H₂ := K) a ∈
      (I.map (includeLeft (H₂ := K)) ⊔ J.map (includeRight (H₁ := H))).coinvariants :=
    map_mem_coinvariants (I := I) (includeLeft (R := R) (H₁ := H) (H₂ := K))
      (fun x hx ↦ le_def.mp le_sup_left (mem_map_of_mem _ (mem_toIdeal.mp hx))) ha
  have hr : includeRight (R := R) (H₁ := H) b ∈
      (I.map (includeLeft (H₂ := K)) ⊔ J.map (includeRight (H₁ := H))).coinvariants :=
    map_mem_coinvariants (I := J) (includeRight (R := R) (H₁ := H) (H₂ := K))
      (fun x hx ↦ le_def.mp le_sup_right (mem_map_of_mem _ (mem_toIdeal.mp hx))) hb
  simpa using mul_mem hl hr

/-- A function on `G × G'` invariant under `N × N'` lies in `H ⊗ K^{N'}`. -/
private theorem mem_range_lTensor_of_mem_coinvariants [Module.Flat R H] [Module.Flat R K]
    {z : H ⊗[R] K}
    (hz : z ∈ (I.map (includeLeft (H₂ := K)) ⊔ J.map (includeRight (H₁ := H))).coinvariants) :
    z ∈ LinearMap.range ((Subalgebra.toSubmodule J.coinvariants).subtype.lTensor H) := by
  -- `z = (π₁ ⊗ π₂) (Δ z)`, where `Δ z` has its second factor in the invariants of `N × N'`.
  obtain ⟨y, hy⟩ := comul_mem_range_lTensor_of_mem_coinvariants hz
  rw [← z.map_projectLeft_projectRight_comul, ← hy]
  clear hy
  induction y with
  | tmul a b =>
    exact ⟨projectLeft a ⊗ₜ[R] ⟨projectRight b.val, projectRight_mem_coinvariants I J b.property⟩,
      by simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, Submodule.subtype_apply,
        CoalgHom.coe_toLinearMap, BialgHom.coe_toCoalgHom]⟩
  | add x y hx hy => simpa only [map_add] using add_mem hx hy

/-- A function on `G × G'` invariant under `N × N'` lies in `H^N ⊗ K`. -/
private theorem mem_range_rTensor_of_mem_coinvariants [Module.Flat R H] [Module.Flat R K]
    {z : H ⊗[R] K}
    (hz : z ∈ (I.map (includeLeft (H₂ := K)) ⊔ J.map (includeRight (H₁ := H))).coinvariants) :
    z ∈ LinearMap.range ((Subalgebra.toSubmodule I.coinvariants).subtype.rTensor K) := by
  -- `z = (π₁ ⊗ π₂) (τ (Δ z))`, where `τ (Δ z)` has its first factor in the invariants of
  -- `N × N'`.
  obtain ⟨y, hy⟩ := comul_mem_range_lTensor_of_mem_coinvariants hz
  rw [← z.map_projectLeft_projectRight_comm_comul, ← hy]
  clear hy
  induction y with
  | tmul a b =>
    exact ⟨⟨projectLeft b.val, projectLeft_mem_coinvariants I J b.property⟩ ⊗ₜ[R] projectRight a,
      by simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.map_tmul,
        Submodule.subtype_apply, TensorProduct.comm_tmul, CoalgHom.coe_toLinearMap,
        BialgHom.coe_toCoalgHom]⟩
  | add x y hx hy => simpa only [map_add] using add_mem hx hy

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
  have hmap : (Algebra.TensorProduct.map I.coinvariants.val J.coinvariants.val).toLinearMap =
      TensorProduct.map (Subalgebra.toSubmodule I.coinvariants).subtype
        (Subalgebra.toSubmodule J.coinvariants).subtype :=
    TensorProduct.ext' fun a b ↦ by
      simp only [AlgHom.toLinearMap_apply, Algebra.TensorProduct.map_tmul, TensorProduct.map_tmul,
        Subalgebra.coe_val, Submodule.subtype_apply]
  refine le_antisymm (fun z hz ↦ ?_) ?_
  · have hmem : z ∈ LinearMap.range (TensorProduct.map
        (Subalgebra.toSubmodule I.coinvariants).subtype
        (Subalgebra.toSubmodule J.coinvariants).subtype) := by
      rw [Submodule.range_map_subtype_subtype _ _
        (Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _))]
      exact ⟨mem_range_lTensor_of_mem_coinvariants I J hz,
        mem_range_rTensor_of_mem_coinvariants I J hz⟩
    obtain ⟨y, rfl⟩ := hmem
    exact ⟨y, LinearMap.congr_fun hmap y⟩
  · rintro _ ⟨y, rfl⟩
    induction y with
    | tmul a b =>
      simpa using tmul_mem_coinvariants_map_includeLeft_sup_map_includeRight a.property b.property
    | add x y hx hy => simpa using add_mem hx hy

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
  refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · have hinj : Function.Injective
        (Algebra.TensorProduct.map I.coinvariants.val J.coinvariants.val) :=
      TensorProduct.map_injective_of_flat_flat I.coinvariants.val.toLinearMap
        J.coinvariants.val.toLinearMap Subtype.val_injective Subtype.val_injective
    apply hinj
    rw [← coe_coinvariantsTensorProductHom_apply hI hJ, ← coe_coinvariantsTensorProductHom_apply
      hI hJ, hxy]
  · obtain ⟨y, hy⟩ := (HopfIdeal.coinvariants_map_includeLeft_sup_map_includeRight I J).le
      z.property
    exact ⟨y, Subtype.ext ((coe_coinvariantsTensorProductHom_apply hI hJ y).trans hy)⟩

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
