/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FiniteType.Product
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
import TauCeti.Algebra.AlgebraicGroup.Center.Commutative
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteType
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Image

/-!
# Homomorphisms out of a product and quotients of a product

A homomorphism out of a product `G₁ × G₂` of affine groups is determined by its restrictions to
the two factors, whose images commute. In coordinates the restrictions are the composites with the
counit projections `H₁ ⊗ H₂ → H₁` and `H₁ ⊗ H₂ → H₂`. If one restriction is trivial, the
homomorphism factors through the projection to the other factor. If one restriction is surjective,
the image of the other factor is central.

Both factors can map onto the same nontrivial quotient of `G₁ × G₂`: for a nontrivial commutative
group `G`, the multiplication map `G × G → G` is a quotient map that is the identity on each factor.
This cannot happen when one factor has no nontrivial homomorphism to a commutative group, for
instance when it is semisimple in characteristic zero.

## Main results

* `TauCeti.AffineGroup.Product.mapDomain_projectLeft_mul_projectRight`: a homomorphism out of a
  product is the product of its restrictions to the factors.
* `TauCeti.AffineGroup.Product.isCentralPoint_projectRight_of_injective`: if the left factor maps
  onto the target, the right factor maps into the center.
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

section Restriction

variable {R H₁ H₂ A Q : Type*} [CommSemiring R]
variable [Semiring H₁] [Semiring H₂] [_root_.Bialgebra R H₁] [_root_.Bialgebra R H₂]
variable [Semiring Q] [_root_.Bialgebra R Q]
variable [CommSemiring A] [Algebra R A]

/-- A homomorphism `φ` out of a product group is the product of its restrictions to the two
factors: `φ (y₁, y₂) = φ (y₁, 1) * φ (1, y₂)`. -/
theorem mapDomain_projectLeft_mul_projectRight (φ : Q →ₐc[R] H₁ ⊗[R] H₂)
    (y : WithConv ((H₁ ⊗[R] H₂) →ₐ[R] A)) :
    BialgHom.mapDomain (projectLeft.comp φ) (BialgHom.mapDomain includeLeft y) *
      BialgHom.mapDomain (projectRight.comp φ) (BialgHom.mapDomain includeRight y) =
      BialgHom.mapDomain φ y := by
  let e := pointsMulEquiv (R := R) (H₁ := H₁) (H₂ := H₂) (A := A)
  have hy : e.symm (BialgHom.mapDomain includeLeft y, 1) *
      e.symm (1, BialgHom.mapDomain includeRight y) = y := by
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul, ← pointsMulEquiv_apply]
    exact e.symm_apply_apply y
  have h := congrArg (BialgHom.mapDomain φ) hy
  rw [map_mul, ← mapDomain_projectLeft, ← mapDomain_projectRight, ← BialgHom.mapDomain_apply,
    ← BialgHom.mapDomain_apply] at h
  simpa only [BialgHom.mapDomain_comp, MonoidHom.comp_apply] using h

/-- The images of the two factors under a homomorphism out of a product group commute. -/
theorem commute_mapDomain_projectLeft_projectRight (φ : Q →ₐc[R] H₁ ⊗[R] H₂)
    (y : WithConv (H₁ →ₐ[R] A)) (z : WithConv (H₂ →ₐ[R] A)) :
    Commute (BialgHom.mapDomain (projectLeft.comp φ) y)
      (BialgHom.mapDomain (projectRight.comp φ) z) := by
  have hl := mapDomain_projectLeft (H₂ := H₂) y
  have hr := mapDomain_projectRight (H₁ := H₁) z
  rw [← BialgHom.mapDomain_apply] at hl hr
  rw [BialgHom.mapDomain_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    MonoidHom.comp_apply, hl, hr]
  exact ((Prod.commute_iff.mpr ⟨Commute.one_right _, Commute.one_left _⟩).map
    (pointsMulEquiv (R := R) (H₁ := H₁) (H₂ := H₂) (A := A)).symm).map _

end Restriction

section Factorization

variable {R H₁ H₂ Q : Type*} [CommSemiring R]
variable [CommSemiring H₁] [CommSemiring H₂] [_root_.Bialgebra R H₁] [_root_.Bialgebra R H₂]
variable [Semiring Q] [_root_.Bialgebra R Q]

/-- A homomorphism out of a product that is trivial on the left factor factors through the
projection to the right factor. -/
theorem includeRight_comp_projectRight_comp_eq (φ : Q →ₐc[R] H₁ ⊗[R] H₂)
    (hφ : projectLeft.comp φ = (_root_.Bialgebra.unitBialgHom R H₁).comp
      (_root_.Bialgebra.counitBialgHom R Q)) :
    includeRight.comp (projectRight.comp φ) = φ := by
  have h := mapDomain_projectLeft_mul_projectRight φ (toConv (AlgHom.id R (H₁ ⊗[R] H₂)))
  have hone (y : WithConv (H₁ →ₐ[R] H₁ ⊗[R] H₂)) :
      BialgHom.mapDomain (projectLeft.comp φ) y = 1 := by
    rw [hφ]
    ext x
    simp [BialgHom.mapDomain_apply, AlgHom.convOne_apply]
  rw [hone, one_mul, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp] at h
  ext x
  simpa [BialgHom.mapDomain_apply] using congrArg (fun y ↦ y.ofConv x) h

/-- A homomorphism out of a product that is trivial on the right factor factors through the
projection to the left factor. -/
theorem includeLeft_comp_projectLeft_comp_eq (φ : Q →ₐc[R] H₁ ⊗[R] H₂)
    (hφ : projectRight.comp φ = (_root_.Bialgebra.unitBialgHom R H₂).comp
      (_root_.Bialgebra.counitBialgHom R Q)) :
    includeLeft.comp (projectLeft.comp φ) = φ := by
  have h := mapDomain_projectLeft_mul_projectRight φ (toConv (AlgHom.id R (H₁ ⊗[R] H₂)))
  have hone (y : WithConv (H₂ →ₐ[R] H₁ ⊗[R] H₂)) :
      BialgHom.mapDomain (projectRight.comp φ) y = 1 := by
    rw [hφ]
    ext x
    simp [BialgHom.mapDomain_apply, AlgHom.convOne_apply]
  rw [hone, mul_one, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp] at h
  ext x
  simpa [BialgHom.mapDomain_apply] using congrArg (fun y ↦ y.ofConv x) h

end Factorization

/-- If the restriction of a homomorphism out of a product to the left factor is injective on
coordinate algebras, then the homomorphism maps the right factor into the center. Over a field the
hypothesis says that the left factor maps onto the target. -/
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
  have hψ : Function.Injective ψ :=
    Module.Flat.lTensor_preserves_injective_linearMap
      ((projectLeft.comp φ : Q →ₐc[k] H₁) : Q →ₗ[k] H₁) hφ
  have hmap : Function.Injective (AlgHom.mapValue (H := Q) ψ) := fun y z hyz ↦ by
    ext x
    apply hψ
    simpa [AlgHom.mapValue_apply] using congrArg (fun w ↦ w.ofConv x) hyz
  refine Commute.of_map hmap ?_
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

open _root_.CommHopfAlgCat (includeLeft includeRight tensorProduct_hom_ext)

section Kernel

variable {R : Type u} [CommRing R] (H K : _root_.CommHopfAlgCat.{v} R)

/-- The kernel of the projection from a product to its right factor is the left factor, whose
coordinate map is `projectLeft`. -/
theorem mem_kernelHopfIdeal_includeRight_iff {x : H ⊗[R] K} :
    x ∈ kernelHopfIdeal (includeRight H K) ↔ projectLeft x = 0 := by
  have hker : (kernelHopfIdeal (includeRight H K)).toIdeal ≤
      RingHom.ker ((projectLeft : H ⊗[R] K →ₐc[R] H) : H ⊗[R] K →ₐ[R] H).toRingHom := by
    rw [kernelHopfIdeal_toIdeal_le_ker_iff]
    ext y
    simp [Algebra.algebraMap_eq_smul_one]
  refine ⟨fun hx ↦ hker hx, fun hx ↦ ?_⟩
  -- The quotient map by the kernel factors through `projectLeft`, by comparison on both factors.
  let q := _root_.CommHopfAlgCat.mkQuotient _ (kernelHopfIdeal (includeRight H K))
  have hq : q = _root_.CommHopfAlgCat.ofHom projectLeft ≫ includeLeft H K ≫ q := by
    apply tensorProduct_hom_ext
    · apply _root_.CommHopfAlgCat.hom_ext
      ext y
      simp
    · refine (comp_mkQuotient_kernelHopfIdeal _).trans (_root_.CommHopfAlgCat.hom_ext ?_)
      ext y
      simp [Algebra.algebraMap_eq_smul_one, ← Algebra.TensorProduct.one_def]
  have hqx : q.hom x = 0 := by
    rw [hq]
    simp [hx]
  exact Ideal.Quotient.eq_zero_iff_mem.mp hqx

/-- The kernel of the projection from a product to its left factor is the right factor, whose
coordinate map is `projectRight`. -/
theorem mem_kernelHopfIdeal_includeLeft_iff {x : H ⊗[R] K} :
    x ∈ kernelHopfIdeal (includeLeft H K) ↔ projectRight x = 0 := by
  have hker : (kernelHopfIdeal (includeLeft H K)).toIdeal ≤
      RingHom.ker ((projectRight : H ⊗[R] K →ₐc[R] K) : H ⊗[R] K →ₐ[R] K).toRingHom := by
    rw [kernelHopfIdeal_toIdeal_le_ker_iff]
    ext y
    simp [Algebra.algebraMap_eq_smul_one]
  refine ⟨fun hx ↦ hker hx, fun hx ↦ ?_⟩
  -- The quotient map by the kernel factors through `projectRight`, by comparison on both factors.
  let q := _root_.CommHopfAlgCat.mkQuotient _ (kernelHopfIdeal (includeLeft H K))
  have hq : q = _root_.CommHopfAlgCat.ofHom projectRight ≫ includeRight H K ≫ q := by
    apply tensorProduct_hom_ext
    · refine (comp_mkQuotient_kernelHopfIdeal _).trans (_root_.CommHopfAlgCat.hom_ext ?_)
      ext y
      simp [Algebra.algebraMap_eq_smul_one, ← Algebra.TensorProduct.one_def]
    · apply _root_.CommHopfAlgCat.hom_ext
      ext y
      simp
  have hqx : q.hom x = 0 := by
    rw [hq]
    simp [hx]
  exact Ideal.Quotient.eq_zero_iff_mem.mp hqx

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
    {H K Q : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hK : ∀ (C : _root_.CommHopfAlgCat.{u} k) [_root_.Coalgebra.IsCocomm k C] (r : C ⟶ K.obj),
      r = _root_.CommHopfAlgCat.ofHom
        ((_root_.Bialgebra.unitBialgHom k K.obj).comp (_root_.Bialgebra.counitBialgHom k C)))
    (f : Q.obj ⟶ (tensorProduct H K).obj) (hf : Function.Injective f.hom) :
    (∃ g : Q.obj ⟶ H.obj, Function.Injective g.hom ∧
        g ≫ _root_.CommHopfAlgCat.includeLeft H.obj K.obj = f) ∨
      ∃ (P : FiniteTypeCommHopfAlgCat.{u, u} k) (i : P.obj ⟶ Q.obj) (g : P.obj ⟶ K.obj),
        HopfIdeal.augmentation k P.obj ≠ ⊥ ∧ Function.Injective g.hom ∧
          g ≫ _root_.CommHopfAlgCat.includeRight H.obj K.obj = i ≫ f := by
  -- If `G₁ → Q` is surjective, then the image of `G₂` is central, hence trivial. Otherwise `P` is
  -- the quotient of `Q` by the image of `G₁`.
  by_cases hl : Function.Injective (projectLeft.comp f.hom)
  · refine .inl ⟨_root_.CommHopfAlgCat.ofHom (projectLeft.comp f.hom), hl, ?_⟩
    have hc := AffineGroup.Product.isCentralPoint_projectRight_of_injective f.hom hl
    let r : Q.obj ⟶ K.obj := _root_.CommHopfAlgCat.ofHom (projectRight.comp f.hom)
    have hle : (centerDefiningIdeal Q.obj).toIdeal ≤ RingHom.ker r.hom.toAlgHom.toRingHom :=
      fun x hx ↦ (mem_centerDefiningIdeal_iff Q.obj).mp hx (CommAlgCat.of k K.obj) _ hc
    have hr : r = _root_.CommHopfAlgCat.ofHom
        ((Bialgebra.unitBialgHom k K.obj).comp (Bialgebra.counitBialgHom k Q.obj)) := by
      rw [← CommHopfAlgCat.mkQuotient_comp_liftQuotient _ r hle,
        hK _ (liftQuotient _ r hle)]
      apply _root_.CommHopfAlgCat.hom_ext
      ext x
      simp
    apply _root_.CommHopfAlgCat.hom_ext
    exact AffineGroup.Product.includeLeft_comp_projectLeft_comp_eq f.hom
      (congrArg _root_.CommHopfAlgCat.Hom.hom hr)
  · let P := kernelHopfIdeal (_root_.CommHopfAlgCat.includeRight H.obj K.obj)
    have hI : (P.comap f.hom).IsNormal := (isNormal_kernelHopfIdeal _).comap_of_injective f.hom hf
    -- The quotient of `Q` by the image of `H` is again of finite type. Only its projection from
    -- `Q` matters, so the explicit model by coinvariants is forgotten.
    obtain ⟨N, i, hi, hker⟩ : ∃ (N : FiniteTypeCommHopfAlgCat.{u, u} k) (i : N.obj ⟶ Q.obj),
        i.hom.toAlgHom.toRingHom.FaithfullyFlat ∧ kernelHopfIdeal i = P.comap f.hom :=
      ⟨⟨coinvariants hI, hI.finiteType_coinvariants⟩, coinvariantsι hI,
        faithfullyFlat_coinvariantsι hI, kernelHopfIdeal_coinvariantsι hI⟩
    have hleft : i ≫ f ≫ _root_.CommHopfAlgCat.ofHom projectLeft = _root_.CommHopfAlgCat.ofHom
        ((_root_.Bialgebra.unitBialgHom k H.obj).comp
          (_root_.Bialgebra.counitBialgHom k N.obj)) := by
      rw [comp_eq_unit_comp_counit_iff, hker]
      exact fun x hx ↦ (mem_kernelHopfIdeal_includeRight_iff H.obj K.obj).mp
        (HopfIdeal.mem_comap.mp hx)
    have hfac := AffineGroup.Product.includeRight_comp_projectRight_comp_eq (i ≫ f).hom
      (congrArg _root_.CommHopfAlgCat.Hom.hom hleft)
    refine .inr ⟨N, i, _root_.CommHopfAlgCat.ofHom (projectRight.comp (i ≫ f).hom),
      fun hN ↦ hl ?_, ?_, _root_.CommHopfAlgCat.hom_ext hfac⟩
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have hx' : x ∈ kernelHopfIdeal i :=
        hker ▸ HopfIdeal.mem_comap.mpr ((mem_kernelHopfIdeal_includeRight_iff H.obj K.obj).mpr hx)
      rw [kernelHopfIdeal_def, hN, HopfIdeal.map_bot] at hx'
      exact HopfIdeal.mem_bot.mp hx'
    · refine Function.Injective.of_comp
        (f := Bialgebra.TensorProduct.includeRight (R := k) (H₁ := H.obj) (H₂ := K.obj)) ?_
      have h : Function.Injective (i ≫ f).hom := hf.comp hi.injective
      rw [← hfac] at h
      exact h

end FiniteTypeCommHopfAlgCat

end TauCeti
