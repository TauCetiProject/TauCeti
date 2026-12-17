/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Biregular
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Convolution
public import TauCeti.RingTheory.TensorProduct.Maps

import TauCeti.Algebra.TensorProduct.MapLinear

/-!
# Two-sided translation on an affine group

Let `P` be a commutative Hopf algebra and `B` a commutative bialgebra over a commutative
semiring `R`. Two bialgebra maps `P →ₐc[R] B` determine the action
`(t, g) ↦ φ₁(g)⁻¹ * t * φ₂(g)`. Its coordinate map is the corestriction of the biregular
coaction. The fixed-function criterion expresses bi-invariance on points when the maps
come from independent projections followed by diagonal embeddings.

## Main results

* `BialgHom.twoSidedTranslationCoactAlgHom`: the coordinate map of two-sided translation.
* `BialgHom.twoSidedTranslationCoactAlgHom_toLinearMap`: the corestriction formula.
* `BialgHom.twoSidedTranslationComoduleAlgebra`: the corresponding comodule algebra.
* `BialgHom.twoSidedTranslationCoactAlgHom_eq_tmul_one_iff`: the pointwise invariance criterion.

## References

* `TauCeti.Comodule.biregular`: the two-sided regular comodule.
* `TauCeti.Comodule.leftRegularCoactAlgHom`: the left regular algebra map.
* `TauCeti.Comodule.Corestrict`: the construction that changes the acting coalgebra.
-/

public section

open TensorProduct WithConv

namespace BialgHom

open Algebra.TensorProduct TauCeti

universe u v w x

variable {R : Type u} {P : Type v} {B : Type w}
  [CommSemiring R] [CommSemiring P] [CommSemiring B]
  [_root_.HopfAlgebra R P] [_root_.Bialgebra R B]
variable (φ₁ φ₂ : P →ₐc[R] B)

/-- Two-sided translation as the convolution product formed from the tensor inclusions. -/
noncomputable def twoSidedTranslationCoactAlgHom : P →ₐ[R] P ⊗[R] B :=
  ((mapDomain φ₁ (toConv (includeRight : B →ₐ[R] P ⊗[R] B)))⁻¹ *
    toConv (includeLeft : P →ₐ[R] P ⊗[R] B) *
    mapDomain φ₂ (toConv (includeRight : B →ₐ[R] P ⊗[R] B))).ofConv

/-- The translation coaction evaluated at the two universal tensor-factor points. -/
theorem toConv_twoSidedTranslationCoactAlgHom :
    toConv (twoSidedTranslationCoactAlgHom φ₁ φ₂) =
      (mapDomain φ₁ (toConv (includeRight : B →ₐ[R] P ⊗[R] B)))⁻¹ *
        toConv (includeLeft : P →ₐ[R] P ⊗[R] B) *
        mapDomain φ₂ (toConv (includeRight : B →ₐ[R] P ⊗[R] B)) := by
  rw [twoSidedTranslationCoactAlgHom, toConv_ofConv]

/-- Postcomposition evaluates the translation at the two restrictions of an algebra map. -/
theorem toConv_comp_twoSidedTranslationCoactAlgHom
    {A : Type x} [CommSemiring A] [Algebra R A] (ψ : P ⊗[R] B →ₐ[R] A) :
    toConv (ψ.comp (twoSidedTranslationCoactAlgHom φ₁ φ₂)) =
      (mapDomain φ₁ (toConv (ψ.comp includeRight)))⁻¹ *
        toConv (ψ.comp includeLeft) *
        mapDomain φ₂ (toConv (ψ.comp includeRight)) := by
  calc
    toConv (ψ.comp (twoSidedTranslationCoactAlgHom φ₁ φ₂)) =
        AlgHom.mapValue ψ (toConv (twoSidedTranslationCoactAlgHom φ₁ φ₂)) := by
      rw [AlgHom.mapValue_apply, ofConv_toConv]
    _ = _ := by
      rw [toConv_twoSidedTranslationCoactAlgHom, map_mul, map_mul, map_inv,
        ← mapDomain_mapValue_apply, ← mapDomain_mapValue_apply]
      simp only [AlgHom.mapValue_apply, ofConv_toConv]

/-- Evaluation at `t` and `g` gives `φ₁(g)⁻¹ * t * φ₂(g)`. -/
@[simp]
theorem productMap_comp_twoSidedTranslationCoactAlgHom
    {A : Type x} [CommSemiring A] [Algebra R A]
    (t : WithConv (P →ₐ[R] A)) (g : WithConv (B →ₐ[R] A)) :
    (productMap t.ofConv g.ofConv).comp (twoSidedTranslationCoactAlgHom φ₁ φ₂) =
      ((mapDomain φ₁ g)⁻¹ * t * mapDomain φ₂ g).ofConv := by
  apply toConv_injective
  simp only [toConv_comp_twoSidedTranslationCoactAlgHom, productMap_left, productMap_right,
    toConv_ofConv]

/-- The first two convolution factors give the left regular coaction followed by
`id ⊗ φ₁`. The comparison takes place before applying the comultiplication. -/
private theorem twoSidedTranslation_left :
    let a := (mapDomain φ₁ (toConv (includeRight : B →ₐ[R] P ⊗[R] B)))⁻¹
    let t := toConv (includeLeft : P →ₐ[R] P ⊗[R] B)
    (a * t).ofConv.toLinearMap =
      TensorProduct.map LinearMap.id (φ₁ : P →ₐ[R] B).toLinearMap ∘ₗ
        Comodule.leftRegularCoact R P := by
  intro a t
  let d := TensorProduct.map (LinearMap.id : P →ₗ[R] P) (φ₁ : P →ₐ[R] B).toLinearMap
  have ha (p : P) : a.ofConv p = 1 ⊗ₜ[R] φ₁ (_root_.HopfAlgebra.antipode R p) := by
    simp [a, WithConv.algHom_inv_def, BialgHom.mapDomain_apply,
      AlgHom.antipodeComp_apply, ofConv_toConv]
  have h :
      ((Algebra.TensorProduct.lmul' R).comp
        (Algebra.TensorProduct.map a.ofConv t.ofConv)).toLinearMap =
      d ∘ₗ (_root_.HopfAlgebra.antipode R).lTensor P ∘ₗ
        (TensorProduct.comm R P P).toLinearMap := by
    refine TensorProduct.ext' fun p q ↦ ?_
    simp [d, ha, t, ofConv_toConv, Algebra.TensorProduct.tmul_mul_tmul]
  rw [AlgHom.convMul_def, ofConv_toConv, ← AlgHom.comp_assoc,
    AlgHom.comp_toLinearMap, h, Bialgebra.toLinearMap_comulAlgHom]
  rw [← Comodule.toLinearMap_leftRegularCoactAlgHom]
  refine LinearMap.ext fun p ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Comodule.toLinearMap_leftRegularCoactAlgHom, Comodule.leftRegularCoact_apply]
  rfl

/-- Multiplication of the outer tensor factors implements the coalgebra map
`p ⊗ q ↦ φ₁ p * φ₂ q` on the two acting factors. -/
private theorem twoSidedTranslation_tensor :
    let a := (mapDomain φ₁ (toConv (includeRight : B →ₐ[R] P ⊗[R] B)))⁻¹
    let t := toConv (includeLeft : P →ₐ[R] P ⊗[R] B)
    let b := mapDomain φ₂ (toConv (includeRight : B →ₐ[R] P ⊗[R] B))
    let m := ((Bialgebra.mulBialgHom R B).comp
      (Bialgebra.TensorProduct.map φ₁ φ₂)).toCoalgHom
    LinearMap.mul' R (P ⊗[R] B) ∘ₗ
        TensorProduct.map (a * t).ofConv.toLinearMap b.ofConv.toLinearMap =
      TensorProduct.map LinearMap.id m.toLinearMap ∘ₗ
        (TensorProduct.assoc R P P P).toLinearMap ∘ₗ
          (Comodule.leftRegularCoact R P).rTensor P := by
  intro a t b m
  let d := TensorProduct.map (LinearMap.id : P →ₗ[R] P) (φ₁ : P →ₐ[R] B).toLinearMap
  have hb (p : P) : b.ofConv p = 1 ⊗ₜ[R] φ₂ p := by
    simp [b, BialgHom.mapDomain_apply, ofConv_toConv]
  have hm (p q : P) : m (p ⊗ₜ[R] q) = φ₁ p * φ₂ q := by
    simp [m, Bialgebra.coe_mulBialgHom]
  have h :
      LinearMap.mul' R (P ⊗[R] B) ∘ₗ TensorProduct.map d b.ofConv.toLinearMap =
        TensorProduct.map LinearMap.id m.toLinearMap ∘ₗ
          (TensorProduct.assoc R P P P).toLinearMap := by
    refine TensorProduct.ext' fun z q ↦ ?_
    suffices hq :
        (LinearMap.mul' R (P ⊗[R] B) ∘ₗ TensorProduct.map d b.ofConv.toLinearMap) ∘ₗ
            (TensorProduct.mk R (P ⊗[R] P) P).flip q =
          (TensorProduct.map LinearMap.id m.toLinearMap ∘ₗ
            (TensorProduct.assoc R P P P).toLinearMap) ∘ₗ
              (TensorProduct.mk R (P ⊗[R] P) P).flip q from
      LinearMap.congr_fun hq z
    refine TensorProduct.ext' fun p r ↦ ?_
    simp [d, hb, hm, Algebra.TensorProduct.tmul_mul_tmul]
  rw [twoSidedTranslation_left φ₁]
  refine TensorProduct.ext' fun p q ↦ ?_
  simpa only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul, d] using
    LinearMap.congr_fun h (Comodule.leftRegularCoact R P p ⊗ₜ[R] q)

/-- The translation coaction is the corestriction of the biregular coaction. -/
theorem twoSidedTranslationCoactAlgHom_toLinearMap :
    letI := Comodule.biregular R P
    (twoSidedTranslationCoactAlgHom φ₁ φ₂).toLinearMap =
      Comodule.corestrictCoact (M := P)
        ((Bialgebra.mulBialgHom R B).comp
          (Bialgebra.TensorProduct.map φ₁ φ₂)).toCoalgHom := by
  letI := Comodule.biregular R P
  apply toConv_injective
  rw [← ofConv_toConv (twoSidedTranslationCoactAlgHom φ₁ φ₂),
    toConv_twoSidedTranslationCoactAlgHom, AlgHom.toLinearMap_convMul,
    LinearMap.convMul_def, ofConv_toConv, ofConv_toConv,
    Comodule.corestrictCoact, Comodule.biregular_coact, Comodule.biregularCoact_def]
  simpa only [LinearMap.comp_assoc] using
    congrArg (fun k : P ⊗[R] P →ₗ[R] P ⊗[R] B ↦
      toConv (k ∘ₗ (Coalgebra.comul : P →ₗ[R] P ⊗[R] P)))
      (twoSidedTranslation_tensor φ₁ φ₂)

/-- Two-sided translation as a comodule algebra, using the corestricted biregular comodule. -/
@[implicit_reducible]
noncomputable def twoSidedTranslationComoduleAlgebra : ComoduleAlgebra R B P := by
  letI := Comodule.biregular R P
  let m := ((Bialgebra.mulBialgHom R B).comp
    (Bialgebra.TensorProduct.map φ₁ φ₂)).toCoalgHom
  letI := Comodule.Corestrict (M := P) m
  have h : (twoSidedTranslationCoactAlgHom φ₁ φ₂).toLinearMap =
      Comodule.coact (R := R) (C := B) (M := P) :=
    (twoSidedTranslationCoactAlgHom_toLinearMap φ₁ φ₂).trans
      (Comodule.corestrict_coact (M := P) m).symm
  exact (IsRightComoduleAlgebra.of_toLinearMap_eq_coact h).toComoduleAlgebra

/-- The comodule algebra coaction evaluates by the translation algebra map. -/
@[simp]
theorem twoSidedTranslationComoduleAlgebra_coact_apply (a : P) :
    letI := twoSidedTranslationComoduleAlgebra φ₁ φ₂
    Comodule.coact (R := R) (C := B) a = twoSidedTranslationCoactAlgHom φ₁ φ₂ a := by
  dsimp only [twoSidedTranslationComoduleAlgebra]
  rw [IsRightComoduleAlgebra.toComoduleAlgebra_toComodule,
    Comodule.corestrict_coact]
  exact LinearMap.congr_fun (twoSidedTranslationCoactAlgHom_toLinearMap φ₁ φ₂).symm a

/-- The algebra morphism of the translation comodule algebra is the translation coaction. -/
@[simp]
theorem twoSidedTranslationComoduleAlgebra_coactAlgHom :
    letI := twoSidedTranslationComoduleAlgebra φ₁ φ₂
    ComoduleAlgebra.coactAlgHom R B P = twoSidedTranslationCoactAlgHom φ₁ φ₂ := by
  letI := twoSidedTranslationComoduleAlgebra φ₁ φ₂
  refine AlgHom.ext fun a ↦ ?_
  rw [ComoduleAlgebra.coactAlgHom_apply,
    twoSidedTranslationComoduleAlgebra_coact_apply]

/-- Applying the counit to the acting factor gives the inclusion of the acted-on factor. -/
@[simp]
theorem map_counitAlgHom_comp_twoSidedTranslationCoactAlgHom :
    (Algebra.TensorProduct.map (AlgHom.id R P) (Bialgebra.counitAlgHom R B)).comp
      (twoSidedTranslationCoactAlgHom φ₁ φ₂) = includeLeft := by
  letI := twoSidedTranslationComoduleAlgebra φ₁ φ₂
  refine AlgHom.ext fun a ↦ ?_
  rw [AlgHom.comp_apply, Algebra.TensorProduct.map_apply_eq_map, AlgHom.toLinearMap_id,
    Bialgebra.toLinearMap_counitAlgHom, ← LinearMap.lTensor_def,
    ← twoSidedTranslationComoduleAlgebra_coact_apply]
  exact Comodule.lTensor_counit_coact (R := R) (C := B) a

/-- Translating first by one point and then by a second translates by their product. -/
theorem assoc_comp_map_twoSidedTranslationCoactAlgHom :
    (Algebra.TensorProduct.assoc R R R P B B).toAlgHom.comp
      ((Algebra.TensorProduct.map (twoSidedTranslationCoactAlgHom φ₁ φ₂) (AlgHom.id R B)).comp
        (twoSidedTranslationCoactAlgHom φ₁ φ₂)) =
    (Algebra.TensorProduct.map (AlgHom.id R P) (Bialgebra.comulAlgHom R B)).comp
      (twoSidedTranslationCoactAlgHom φ₁ φ₂) := by
  letI := twoSidedTranslationComoduleAlgebra φ₁ φ₂
  rw [← twoSidedTranslationComoduleAlgebra_coactAlgHom φ₁ φ₂]
  refine AlgHom.ext fun a ↦ ?_
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_apply_eq_map,
    AlgHom.toLinearMap_id, Bialgebra.toLinearMap_comulAlgHom,
    ComoduleAlgebra.toLinearMap_coactAlgHom, ComoduleAlgebra.coactAlgHom_apply,
    ← LinearMap.rTensor_def, ← LinearMap.lTensor_def]
  exact Comodule.coassoc_apply (R := R) (C := B) a

/-- A function fixed by the translation coaction has equal values at translated points. -/
theorem twoSidedTranslation_apply_eq_of_coact_eq {f : P}
    (hf : twoSidedTranslationCoactAlgHom φ₁ φ₂ f = f ⊗ₜ[R] 1)
    {A : Type x} [CommSemiring A] [Algebra R A]
    (t : WithConv (P →ₐ[R] A)) (g : WithConv (B →ₐ[R] A)) :
    ((mapDomain φ₁ g)⁻¹ * t * mapDomain φ₂ g).ofConv f = t.ofConv f := by
  have h := AlgHom.congr_fun (productMap_comp_twoSidedTranslationCoactAlgHom φ₁ φ₂ t g) f
  rw [AlgHom.comp_apply, hf] at h
  simpa using h.symm

/-- The coaction fixes a function exactly when translation preserves its values on points
over every commutative `R`-algebra in the universe of `P ⊗[R] B`. -/
theorem twoSidedTranslationCoactAlgHom_eq_tmul_one_iff {f : P} :
    twoSidedTranslationCoactAlgHom φ₁ φ₂ f = f ⊗ₜ[R] 1 ↔
      ∀ (A : Type (max v w)) [CommSemiring A] [Algebra R A]
        (t : WithConv (P →ₐ[R] A)) (g : WithConv (B →ₐ[R] A)),
        ((mapDomain φ₁ g)⁻¹ * t * mapDomain φ₂ g).ofConv f = t.ofConv f := by
  refine ⟨fun hf _ _ _ t g ↦ twoSidedTranslation_apply_eq_of_coact_eq φ₁ φ₂ hf t g, ?_⟩
  intro h
  have hp := h (P ⊗[R] B) (toConv includeLeft) (toConv includeRight)
  rw [← ofConv_toConv (twoSidedTranslationCoactAlgHom φ₁ φ₂),
    toConv_twoSidedTranslationCoactAlgHom]
  simpa using hp

end BialgHom
