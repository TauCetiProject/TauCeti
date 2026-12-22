/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.Algebra.HopfAlgebra.Dilatation.Basic
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Basic
import Mathlib.Algebra.Category.Ring.Epi
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.RingTheory.Ideal.AffineBlowup.BaseChange
import TauCeti.RingTheory.Ideal.AffineBlowup.OpenCenter
import TauCeti.RingTheory.TensorProduct.Quotient

/-!
# Fibers of Néron dilatations

Let `𝒢 = Spec A` be an affine group scheme over a commutative ring `O`, and let `ϖ` be a
nonzerodivisor of `O` with `O / ϖ = κ`. A closed subgroup scheme of the fiber `𝒢_κ`, given by a Hopf
ideal of `κ ⊗[O] A`, defines a dilatation center of `A`, and hence a dilatation of `𝒢`. This file
describes the dilatation over the locus where `ϖ` is invertible and, when the subgroup is open in
`𝒢_κ`, over `κ`: it does not change the first and replaces `𝒢_κ` by the subgroup. In the open case
the dilatation is an open subgroup scheme of `𝒢`, which is smooth when `𝒢` is.

The openness of the subgroup enters through an element `f` of `A` which reduces to the idempotent of
`κ ⊗[O] A` that is `1` on the subgroup and `0` on its complement. In terms of the center `I`, the
conditions used are `1 - f ∈ I` and `f I ⊆ ϖ A`. The statements about the algebra `A[I/ϖ]` do not
use the group structure and are proved in `TauCeti/RingTheory/Ideal/AffineBlowup/OpenCenter.lean`
and `TauCeti/RingTheory/Ideal/AffineBlowup/BaseChange.lean`.

## Main declarations

* `TauCeti.DilatationCenter.ofHopfIdeal`: the dilatation center of a closed subgroup of the fiber.
* `TauCeti.DilatationCenter.baseChange_toDilatation_bijective`: the dilatation does not change the
  base change to an `O`-algebra in which `ϖ` is invertible.
* `TauCeti.DilatationCenter.isOpenImmersion_dilatation`,
  `TauCeti.DilatationCenter.etale_dilatation`, `TauCeti.DilatationCenter.smooth_dilatation`: the
  dilatation in an open subgroup of the fiber is an open subgroup scheme, and is smooth if the
  group is.
* `TauCeti.DilatationCenter.baseChange_toDilatation_surjective`,
  `TauCeti.DilatationCenter.ker_baseChange_toDilatation`: the fiber of the dilatation in an open
  subgroup is that subgroup.

## References

* S. Bosch, W. Lütkebohmert and M. Raynaud, *Néron Models*, §3.2.
* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local II*, Publ. Math. IHÉS 60 (1984),
  1.2.2–1.2.5 and 1.2.12, pp. 17–20, for integral models of affine groups.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace TauCeti.DilatationCenter

universe u v w

variable {O : Type u} [CommRing O] {ϖ : O} {A : Type v} [CommRing A] [HopfAlgebra O A]

section OfHopfIdeal

variable {κ : Type w} [CommRing κ] [Algebra O κ]

/-- The map `A ⊗[O] A → (κ ⊗[O] A) ⊗[κ] (κ ⊗[O] A)` which reduces both factors. -/
private noncomputable def tensorReduction :
    A ⊗[O] A →+* (κ ⊗[O] A) ⊗[κ] (κ ⊗[O] A) :=
  Algebra.TensorProduct.mapRingHom (algebraMap O κ)
    (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight (R := O) (A := κ) (B := A)))
    (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight (R := O) (A := κ) (B := A)))
    (by simp [← IsScalarTower.algebraMap_eq]) (by simp [← IsScalarTower.algebraMap_eq])

private theorem comul_one_tmul (x : A) :
    Coalgebra.comul (R := κ) (1 ⊗ₜ[O] x : κ ⊗[O] A) =
      tensorReduction (O := O) (κ := κ) (Coalgebra.comul (R := O) x) :=
  RingHom.congr_fun (Bialgebra.comul_includeRight (R := O) (A := κ) (B := A)) x

private theorem mem_of_tensorReduction_mem (hκ : Function.Surjective (algebraMap O κ))
    (J : Ideal (κ ⊗[O] A)) {y : A ⊗[O] A}
    (hy : tensorReduction (O := O) (κ := κ) y ∈ J.leftTensorIdeal κ _ ⊔ J.rightTensorIdeal κ _) :
    y ∈ (J.comap (Algebra.TensorProduct.includeRight : A →ₐ[O] κ ⊗[O] A)).leftTensorIdeal O A ⊔
      (J.comap (Algebra.TensorProduct.includeRight : A →ₐ[O] κ ⊗[O] A)).rightTensorIdeal O A := by
  let q : A →ₐ[O] (κ ⊗[O] A) ⧸ J :=
    ((Ideal.Quotient.mkₐ κ J).restrictScalars O).comp Algebra.TensorProduct.includeRight
  have hq : Function.Surjective q := (Ideal.Quotient.mkₐ_surjective κ J).comp
    (Algebra.TensorProduct.includeRight_surjective A hκ)
  have hker : RingHom.ker (q : A →+* (κ ⊗[O] A) ⧸ J) =
      J.comap (Algebra.TensorProduct.includeRight : A →ₐ[O] κ ⊗[O] A) := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [← Ideal.ker_tensorProduct_map_quotient_quotient] at hy
  rw [← hker, ← AlgHom.ker_tensorProduct_map_eq_leftTensorIdeal_sup_rightTensorIdeal q q hq hq]
  have : TensorProduct.CompatibleSMul O κ ((κ ⊗[O] A) ⧸ J) ((κ ⊗[O] A) ⧸ J) := ⟨fun r m n ↦ by
    obtain ⟨r, rfl⟩ := hκ r
    simp only [algebraMap_smul, TensorProduct.smul_tmul]⟩
  let e := Algebra.TensorProduct.equivOfCompatibleSMul κ O κ ((κ ⊗[O] A) ⧸ J) ((κ ⊗[O] A) ⧸ J)
  have het (u v : (κ ⊗[O] A) ⧸ J) : e (u ⊗ₜ v) = u ⊗ₜ v :=
    Algebra.TensorProduct.mapOfCompatibleSMul_tmul κ O κ _ _ u v
  have he (y : A ⊗[O] A) : e (Algebra.TensorProduct.map q q y) =
      Algebra.TensorProduct.map (Ideal.Quotient.mkₐ κ J) (Ideal.Quotient.mkₐ κ J)
        (tensorReduction y) := by
    induction y with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp [q, tensorReduction, het]
  exact e.injective ((he y).trans ((RingHom.mem_ker.mp hy).trans (map_zero e).symm))

/-- **The dilatation center of a closed subgroup of the special fiber.** If `O → κ` is surjective
with kernel generated by a nonzerodivisor `ϖ`, a Hopf ideal of `κ ⊗[O] A`, that is, a closed
subgroup scheme of the fiber of `Spec A` over `κ`, defines a dilatation center: its preimage in
`A`. -/
noncomputable def ofHopfIdeal (hϖ : IsRegular ϖ) (hκ : Function.Surjective (algebraMap O κ))
    (hker : RingHom.ker (algebraMap O κ) = Ideal.span {ϖ}) (J : HopfIdeal κ (κ ⊗[O] A)) :
    DilatationCenter ϖ A where
  toIdeal := J.toIdeal.comap (Algebra.TensorProduct.includeRight : A →ₐ[O] κ ⊗[O] A)
  isRegular := hϖ
  algebraMap_mem := by
    have h : algebraMap O κ ϖ = 0 :=
      RingHom.mem_ker.mp (hker ▸ Ideal.mem_span_singleton_self ϖ)
    have h' : (Algebra.TensorProduct.includeRight : A →ₐ[O] κ ⊗[O] A) (algebraMap O A ϖ) = 0 := by
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply O κ, h, map_zero]
    exact Ideal.mem_comap.mpr (h' ▸ zero_mem _)
  comul_mem x hx := by
    refine mem_of_tensorReduction_mem hκ J.toIdeal ?_
    rw [← comul_one_tmul]
    exact J.comul_mem hx
  counit_mem x hx := by
    rw [← hker, RingHom.mem_ker]
    have : Coalgebra.counit (R := κ) (1 ⊗ₜ[O] x : κ ⊗[O] A) = 0 := J.counit_eq_zero hx
    rwa [TensorProduct.counit_tmul,
      CommSemiring.counit_apply, Algebra.smul_def, mul_one] at this
  antipode_mem x hx := by
    have : HopfAlgebra.antipode κ (1 ⊗ₜ[O] x : κ ⊗[O] A) ∈ J := J.antipode_mem hx
    rwa [TensorProduct.antipode_def,
      TensorProduct.AlgebraTensorModule.map_tmul, HopfAlgebra.antipode_one] at this

/-- An element of `A` lies in the dilatation center of a closed subgroup of the special fiber
exactly when its reduction vanishes on that subgroup. -/
@[simp]
theorem mem_toIdeal_ofHopfIdeal {hϖ : IsRegular ϖ}
    {hκ : Function.Surjective (algebraMap O κ)}
    {hker : RingHom.ker (algebraMap O κ) = Ideal.span {ϖ}} {J : HopfIdeal κ (κ ⊗[O] A)} {x : A} :
    x ∈ (ofHopfIdeal hϖ hκ hker J).toIdeal ↔ 1 ⊗ₜ[O] x ∈ J :=
  Iff.rfl

end OfHopfIdeal

/-! ### Fibers over which `ϖ` is invertible -/

section GenericFiber

variable (Z : DilatationCenter ϖ A) (K : Type w) [CommRing K] [Algebra O K]

/-- The dilatation does not change the base change to an `O`-algebra in which `ϖ` is
invertible. -/
theorem baseChange_toDilatation_bijective (hK : IsUnit (algebraMap O K ϖ)) :
    Function.Bijective (Algebra.TensorProduct.map (AlgHom.id K K)
      (IsScalarTower.toAlgHom O A Z.Dilatation)) :=
  Ideal.baseChange_affineBlowup_bijective K Z.algebraMap_mem hK

end GenericFiber

/-! ### Dilatations in open subgroups -/

section Open

variable (Z : DilatationCenter ϖ A) {f : A}

/-- **The dilatation in an open subgroup of the special fiber is étale over the group.** The
openness of the center is expressed by an element `f` of `A` which is `1` on the subgroup and
`0` on its complement in the fiber: `1 - f` lies in the center, and `f` multiplies the center into
the multiples of `ϖ`. -/
theorem etale_dilatation [Module.Flat O A] (h1 : 1 - f ∈ Z.toIdeal)
    (hf : ∀ x ∈ Z.toIdeal, algebraMap O A ϖ ∣ f * x) : Algebra.Etale A Z.Dilatation :=
  Ideal.etale_affineBlowup (isLeftRegular_iff.mpr ((isSMulRegular_algebraMap_iff A).mpr
    (Module.Flat.isSMulRegular_of_isRegular Z.isRegular))) Z.algebraMap_mem h1 hf

/-- **The dilatation of a smooth group in an open subgroup of its special fiber is smooth.** The
hypotheses on `f` are those of `etale_dilatation`. -/
theorem smooth_dilatation [Algebra.Smooth O A]
    (h1 : 1 - f ∈ Z.toIdeal) (hf : ∀ x ∈ Z.toIdeal, algebraMap O A ϖ ∣ f * x) :
    Algebra.Smooth O Z.Dilatation :=
  have := Z.etale_dilatation h1 hf
  .comp O A _

/-- **The dilatation in an open subgroup of the special fiber is an open subgroup scheme.** The
hypotheses on `f` are those of `etale_dilatation`. -/
theorem isOpenImmersion_dilatation [Module.Flat O A]
    (h1 : 1 - f ∈ Z.toIdeal) (hf : ∀ x ∈ Z.toIdeal, algebraMap O A ϖ ∣ f * x) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A Z.Dilatation))) := by
  have := Z.etale_dilatation h1 hf
  have : AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom (algebraMap A Z.Dilatation))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr this)
  have : Epi (CommRingCat.ofHom (algebraMap A Z.Dilatation)) :=
    CommRingCat.epi_iff_epi.mpr (Ideal.isEpi_affineBlowup Z.algebraMap_mem h1 hf)
  have : Mono (Spec.map (CommRingCat.ofHom (algebraMap A Z.Dilatation))) :=
    inferInstanceAs (Mono (Scheme.Spec.map (CommRingCat.ofHom (algebraMap A Z.Dilatation)).op))
  exact .of_flat_of_mono _

end Open

/-! ### The special fiber -/

section SpecialFiber

variable {κ : Type w} [CommRing κ] [Algebra O κ] (Z : DilatationCenter ϖ A) {f : A}

/-- If the center is the preimage of an ideal `J` of `κ ⊗[O] A` generated by the complement `1 - e`
of an idempotent `e`, any lift `f` of `e` multiplies the center into the multiples of `ϖ`. -/
theorem dvd_mul_of_one_tmul_eq (hκ : Function.Surjective (algebraMap O κ))
    (hker : RingHom.ker (algebraMap O κ) = Ideal.span {ϖ}) {e : κ ⊗[O] A} (he : IsIdempotentElem e)
    (hf : 1 ⊗ₜ[O] f = e) (hZ : ∀ x ∈ Z.toIdeal, 1 ⊗ₜ[O] x ∈ Ideal.span {1 - e}) :
    ∀ x ∈ Z.toIdeal, algebraMap O A ϖ ∣ f * x := by
  intro x hx
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (hZ x hx)
  refine Algebra.TensorProduct.dvd_of_one_tmul_eq_zero hκ hker ?_
  rw [← one_mul (1 : κ), ← Algebra.TensorProduct.tmul_mul_tmul, hf, hy, ← mul_assoc, mul_sub,
    mul_one, he.eq, sub_self, zero_mul]

/-- The special fiber of a dilatation in an open subgroup is a closed subscheme of the special fiber
of the original group: `κ ⊗ A → κ ⊗ A[I/ϖ]` is surjective. -/
theorem baseChange_toDilatation_surjective
    (hκ : Function.Surjective (algebraMap O κ)) (h1 : 1 - f ∈ Z.toIdeal)
    (hf : ∀ x ∈ Z.toIdeal, algebraMap O A ϖ ∣ f * x) (h0 : algebraMap O κ ϖ = 0) :
    Function.Surjective (Algebra.TensorProduct.map (AlgHom.id κ κ)
      (IsScalarTower.toAlgHom O A Z.Dilatation)) :=
  Ideal.baseChange_affineBlowup_surjective hκ h0 Z.algebraMap_mem h1 hf

/-- **The special fiber of the dilatation in an open subgroup is that subgroup**: the kernel of the
surjection `κ ⊗ A → κ ⊗ A[I/ϖ]` is generated by the center `I`. -/
theorem ker_baseChange_toDilatation [Module.Flat O A]
    (hκ : Function.Surjective (algebraMap O κ))
    (hker : RingHom.ker (algebraMap O κ) = Ideal.span {ϖ}) (h1 : 1 - f ∈ Z.toIdeal)
    (hf : ∀ x ∈ Z.toIdeal, algebraMap O A ϖ ∣ f * x) :
    RingHom.ker (Algebra.TensorProduct.map (AlgHom.id κ κ)
      (IsScalarTower.toAlgHom O A Z.Dilatation)).toRingHom =
      Z.toIdeal.map (Algebra.TensorProduct.includeRight : A →ₐ[O] κ ⊗[O] A).toRingHom :=
  Ideal.ker_baseChange_affineBlowup hκ hker Z.algebraMap_mem
    (Module.Flat.isSMulRegular_of_isRegular Z.isRegular) h1 hf

end SpecialFiber

end TauCeti.DilatationCenter
