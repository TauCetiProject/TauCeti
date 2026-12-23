/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FiniteType.Product
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.Algebra.AlgebraicGroup.Center.Commutative
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteType
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Image
import TauCeti.Algebra.AlgebraicGroup.Product.Homomorphism

/-!
# Quotients of a product of affine groups

Let `G₁ × G₂` be a product of affine groups. The kernel of the projection to one factor is the other
factor. If the restriction to `G₁` of a homomorphism out of `G₁ × G₂` is surjective, the image of
`G₂` is central.

Both factors can map onto the same nontrivial quotient of `G₁ × G₂`: for a nontrivial commutative
group `G`, the multiplication map `G × G → G` is a quotient map that is the identity on each factor.
This cannot happen when one factor has no nontrivial homomorphism to a commutative group, for
instance when it is semisimple in characteristic zero.

## Main results

* `TauCeti.AffineGroup.Product.isCentralPoint_projectRight_of_injective`: if the restriction
  to the left factor is schematically dominant, the right factor maps into the center.
* `TauCeti.CommHopfAlgCat.mem_kernelHopfIdeal_includeRight_iff` and
  `TauCeti.CommHopfAlgCat.mem_kernelHopfIdeal_includeLeft_iff`: the kernel of the projection to
  one factor is the other factor.
* `TauCeti.FiniteTypeCommHopfAlgCat.exists_comp_includeLeft_eq_or_exists_comp_includeRight_eq`: a
  quotient of `G₁ × G₂`, where `G₂` has no nontrivial homomorphism to a commutative group, is a
  quotient of `G₁` or has a nontrivial quotient that is a quotient of `G₂`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 5 and 21.
-/

public section

open TensorProduct WithConv CategoryTheory

namespace TauCeti

open _root_.TauCeti.Bialgebra.TensorProduct

namespace AffineGroup.Product

/-- If the restriction of a homomorphism out of a product to the left factor is injective on
coordinate algebras, that is, schematically dominant, then the homomorphism maps the right factor
into the center. For affine groups over a field the hypothesis says that the left factor maps onto
the target. -/
theorem isCentralPoint_projectRight_of_injective {k H₁ H₂ Q : Type*} [CommRing k]
    [CommRing H₁] [CommRing H₂] [_root_.Bialgebra k H₁] [_root_.Bialgebra k H₂]
    [Module.Flat k H₂]
    [CommRing Q] [_root_.Bialgebra k Q] (φ : Q →ₐc[k] H₁ ⊗[k] H₂)
    (hφ : Function.Injective (projectLeft.comp φ)) :
    HopfAlgebra.IsCentralPoint
      (toConv ((projectRight.comp φ : Q →ₐc[k] H₂) : Q →ₐ[k] H₂)) := by
  rw [HopfAlgebra.isCentralPoint_iff_commute_includeRight]
  let ψ : H₂ ⊗[k] Q →ₐ[k] H₂ ⊗[k] H₁ :=
    Algebra.TensorProduct.map (AlgHom.id k H₂) ((projectLeft.comp φ : Q →ₐc[k] H₁) : Q →ₐ[k] H₁)
  have hψ : Function.Injective ψ := by
    rw [← AlgHom.coe_toLinearMap, Algebra.TensorProduct.toLinearMap_map, AlgHom.toLinearMap_id,
      TensorProduct.AlgebraTensorModule.map_eq, ← LinearMap.lTensor_def]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ hφ
  refine Commute.of_map (AlgHom.mapValue_injective hψ) ?_
  convert (commute_mapDomain_projectLeft_projectRight φ
    (toConv (Algebra.TensorProduct.includeRight (R := k) (A := H₂) (B := H₁)))
    (toConv (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := H₂) (B := H₁)))).symm using 1
  · ext x
    simp [ψ, BialgHom.mapDomain_apply, AlgHom.mapValue_apply]
  · ext x
    simp [ψ, BialgHom.mapDomain_apply, AlgHom.mapValue_apply]

end AffineGroup.Product

namespace CommHopfAlgCat

universe u v

open _root_.CommHopfAlgCat (includeLeft includeRight)

section Kernel

variable {R : Type u} [CommRing R] (H K : _root_.CommHopfAlgCat.{v} R)

/-- The kernel of the projection from a product to its right factor is the left factor, whose
coordinate map is `projectLeft`. -/
theorem mem_kernelHopfIdeal_includeRight_iff {x : H ⊗[R] K} :
    x ∈ kernelHopfIdeal (includeRight H K) ↔ projectLeft x = 0 := by
  have h : projectLeft x = TensorProduct.rid R H (Coalgebra.counit.lTensor H x) :=
    LinearMap.congr_fun projectLeft_toLinearMap x
  have hi : ((includeRight H K).hom : K →+* H ⊗[R] K) =
      Algebra.TensorProduct.includeRightRingHom := RingHom.ext fun y ↦ by simp
  rw [← HopfIdeal.mem_toIdeal, kernelHopfIdeal_toIdeal, HopfIdeal.augmentation_toIdeal, hi,
    ← Algebra.TensorProduct.lTensor_ker (A := H) (Bialgebra.counitAlgHom R K)
      Bialgebra.counit_surjective,
    RingHom.mem_ker, h, (TensorProduct.rid R H).map_eq_zero_iff, AlgHom.coe_toRingHom,
    ← AlgHom.toLinearMap_apply, Algebra.TensorProduct.toLinearMap_map, AlgHom.toLinearMap_id,
    TensorProduct.AlgebraTensorModule.map_eq, Bialgebra.toLinearMap_counitAlgHom,
    ← LinearMap.lTensor_def]

/-- The kernel of the projection from a product to its left factor is the right factor, whose
coordinate map is `projectRight`. -/
theorem mem_kernelHopfIdeal_includeLeft_iff {x : H ⊗[R] K} :
    x ∈ kernelHopfIdeal (includeLeft H K) ↔ projectRight x = 0 := by
  have h : projectRight x = TensorProduct.lid R K (Coalgebra.counit.rTensor K x) :=
    LinearMap.congr_fun projectRight_toLinearMap x
  have hi : ((includeLeft H K).hom : H →+* H ⊗[R] K) =
      Algebra.TensorProduct.includeLeftRingHom := RingHom.ext fun y ↦ by simp
  rw [← HopfIdeal.mem_toIdeal, kernelHopfIdeal_toIdeal, HopfIdeal.augmentation_toIdeal, hi,
    ← Algebra.TensorProduct.rTensor_ker (S := R) (C := K) (Bialgebra.counitAlgHom R H)
      Bialgebra.counit_surjective,
    RingHom.mem_ker, h, (TensorProduct.lid R K).map_eq_zero_iff, AlgHom.coe_toRingHom,
    ← AlgHom.toLinearMap_apply, Algebra.TensorProduct.toLinearMap_map, AlgHom.toLinearMap_id,
    TensorProduct.AlgebraTensorModule.map_eq, Bialgebra.toLinearMap_counitAlgHom,
    ← LinearMap.rTensor_def]

end Kernel

end CommHopfAlgCat

namespace FiniteTypeCommHopfAlgCat

universe u

open _root_.TauCeti.CommHopfAlgCat

variable {k : Type u} [Field k]

/-- **Quotients of a product with a perfect factor.** Let `Q` be a quotient of `G₁ × G₂`, where
every homomorphism from `G₂` to a commutative group is trivial. Either the quotient map factors
through a quotient map `G₁ → Q`, or `Q` has a nontrivial quotient `P` such that `G₁ × G₂ → Q → P`
factors through a quotient map `G₂ → P`. Quotient maps are injective on coordinate algebras. -/
theorem exists_comp_includeLeft_eq_or_exists_comp_includeRight_eq
    {H K : _root_.CommHopfAlgCat.{u} k} {Q : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hK : ∀ (C : _root_.CommHopfAlgCat.{u} k) [_root_.Coalgebra.IsCocomm k C] (r : C ⟶ K),
      r = _root_.CommHopfAlgCat.ofHom
        ((_root_.Bialgebra.unitBialgHom k K).comp (_root_.Bialgebra.counitBialgHom k C)))
    (f : Q.obj ⟶ _root_.CommHopfAlgCat.of k (H ⊗[k] K)) (hf : Function.Injective f.hom) :
    (∃ g : Q.obj ⟶ H, Function.Injective g.hom ∧
        g ≫ _root_.CommHopfAlgCat.includeLeft H K = f) ∨
      ∃ (P : FiniteTypeCommHopfAlgCat.{u, u} k) (i : P.obj ⟶ Q.obj) (g : P.obj ⟶ K),
        HopfIdeal.augmentation k P.obj ≠ ⊥ ∧ Function.Injective g.hom ∧
          g ≫ _root_.CommHopfAlgCat.includeRight H K = i ≫ f := by
  -- If `G₁ → Q` is surjective, then the image of `G₂` is central, hence trivial. Otherwise `P` is
  -- the quotient of `Q` by the image of `G₁`.
  by_cases hl : Function.Injective (projectLeft.comp f.hom)
  · refine .inl ⟨_root_.CommHopfAlgCat.ofHom (projectLeft.comp f.hom), hl, ?_⟩
    have hc := AffineGroup.Product.isCentralPoint_projectRight_of_injective f.hom hl
    let r : Q.obj ⟶ K := _root_.CommHopfAlgCat.ofHom (projectRight.comp f.hom)
    have hle : (centerDefiningIdeal Q.obj).toIdeal ≤ RingHom.ker r.hom.toAlgHom.toRingHom :=
      fun x hx ↦ (mem_centerDefiningIdeal_iff Q.obj).mp hx (CommAlgCat.of k K) _ hc
    have hr : r = _root_.CommHopfAlgCat.ofHom
        ((Bialgebra.unitBialgHom k K).comp (Bialgebra.counitBialgHom k Q.obj)) := by
      rw [← CommHopfAlgCat.mkQuotient_comp_liftQuotient _ r hle,
        hK _ (liftQuotient _ r hle)]
      apply _root_.CommHopfAlgCat.hom_ext
      ext x
      simp
    apply _root_.CommHopfAlgCat.hom_ext
    exact AffineGroup.Product.includeLeft_comp_projectLeft_comp_eq f.hom
      (congrArg _root_.CommHopfAlgCat.Hom.hom hr)
  · let P := kernelHopfIdeal (_root_.CommHopfAlgCat.includeRight H K)
    have hI : (P.comap f.hom).IsNormal := (isNormal_kernelHopfIdeal _).comap_of_injective f.hom hf
    -- The quotient of `Q` by the image of `H` is again of finite type. Only its projection from
    -- `Q` matters, so the explicit model by coinvariants is forgotten.
    obtain ⟨N, i, hi, hker⟩ : ∃ (N : FiniteTypeCommHopfAlgCat.{u, u} k) (i : N.obj ⟶ Q.obj),
        i.hom.toAlgHom.toRingHom.FaithfullyFlat ∧ kernelHopfIdeal i = P.comap f.hom :=
      ⟨⟨coinvariants hI, hI.finiteType_coinvariants⟩, coinvariantsι hI,
        faithfullyFlat_coinvariantsι hI, kernelHopfIdeal_coinvariantsι hI⟩
    have hleft : i ≫ f ≫ _root_.CommHopfAlgCat.ofHom projectLeft = _root_.CommHopfAlgCat.ofHom
        ((_root_.Bialgebra.unitBialgHom k H).comp
          (_root_.Bialgebra.counitBialgHom k N.obj)) := by
      rw [comp_eq_unit_comp_counit_iff, hker]
      exact fun x hx ↦ (mem_kernelHopfIdeal_includeRight_iff H K).mp
        (HopfIdeal.mem_comap.mp hx)
    have hfac := AffineGroup.Product.includeRight_comp_projectRight_comp_eq (i ≫ f).hom
      (congrArg _root_.CommHopfAlgCat.Hom.hom hleft)
    refine .inr ⟨N, i, _root_.CommHopfAlgCat.ofHom (projectRight.comp (i ≫ f).hom),
      fun hN ↦ hl ?_, ?_, _root_.CommHopfAlgCat.hom_ext hfac⟩
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have hx' : x ∈ kernelHopfIdeal i :=
        hker ▸ HopfIdeal.mem_comap.mpr ((mem_kernelHopfIdeal_includeRight_iff H K).mpr hx)
      rw [kernelHopfIdeal_def, hN, HopfIdeal.map_bot] at hx'
      exact HopfIdeal.mem_bot.mp hx'
    · refine Function.Injective.of_comp
        (f := Bialgebra.TensorProduct.includeRight (R := k) (H₁ := H) (H₂ := K)) ?_
      have h : Function.Injective (i ≫ f).hom := hf.comp hi.injective
      rw [← hfac] at h
      exact h

end FiniteTypeCommHopfAlgCat

end TauCeti
