/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.NaturalAction
public import TauCeti.Algebra.Coalgebra.Comodule.Biregular

/-!
# Two-sided translation on an affine group

Let `P` be a commutative Hopf algebra and `B` a commutative bialgebra over a commutative
semiring `R`. Two bialgebra maps `P →ₐc[R] B` determine the action
`(t, g) ↦ φ₁(g)⁻¹ * t * φ₂(g)`. Its coordinate map is the corestriction of the biregular
coaction. The fixed-function criterion expresses bi-invariance on points when the maps
come from independent projections followed by diagonal embeddings.

## Main results

* `BialgHom.twoSidedTranslationCoactAlgHom`: the coordinate map of two-sided translation.
* `BialgHom.toLinearMap_twoSidedTranslationCoactAlgHom`: the corestriction formula.
* `BialgHom.twoSidedTranslationComoduleAlgebra`: the corresponding comodule algebra.
* `BialgHom.pointAct_twoSidedTranslationComoduleAlgebra`: the action on points of the comodule
  algebra, `t · g = φ₁(g)⁻¹ * t * φ₂(g)`.
* `BialgHom.twoSidedTranslationCoactAlgHom_eq_tmul_one_iff`: the pointwise invariance criterion.

## References

* `TauCeti.Comodule.biregular`: the two-sided regular comodule.
* `TauCeti.Comodule.leftRegularCoactAlgHom`: the left regular algebra map.
* `TauCeti.Comodule.Corestrict`: the construction that changes the acting coalgebra.
-/

public section

open HopfAlgebra TensorProduct WithConv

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
      simp only [AlgHom.mapValue_apply]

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
  have ha (p : P) : a.ofConv p = 1 ⊗ₜ[R] φ₁ (antipode R p) := by
    simp only [a, WithConv.algHom_inv_def, ofConv_toConv, AlgHom.antipodeComp_apply,
      mapDomain_apply, AlgHom.comp_apply, coe_toAlgHom, includeRight_apply]
  have h :
      ((Algebra.TensorProduct.lmul' R).comp
        (Algebra.TensorProduct.map a.ofConv t.ofConv)).toLinearMap =
      d ∘ₗ (antipode R).lTensor P ∘ₗ
        (TensorProduct.comm R P P).toLinearMap := by
    refine TensorProduct.ext' fun p q ↦ ?_
    simp [d, ha, t, Algebra.TensorProduct.tmul_mul_tmul]
  rw [AlgHom.convMul_def, ofConv_toConv, ← AlgHom.comp_assoc,
    AlgHom.comp_toLinearMap, h, Bialgebra.toLinearMap_comulAlgHom]
  refine LinearMap.ext fun p ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Comodule.leftRegularCoact_apply, d, LinearMap.map_lTensor]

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
    simp [b]
  have hm (p q : P) : m (p ⊗ₜ[R] q) = φ₁ p * φ₂ q := by
    simp [m]
  have h :
      LinearMap.mul' R (P ⊗[R] B) ∘ₗ TensorProduct.map d b.ofConv.toLinearMap =
        TensorProduct.map LinearMap.id m.toLinearMap ∘ₗ
          (TensorProduct.assoc R P P P).toLinearMap := by
    refine TensorProduct.ext_threefold fun p r q ↦ ?_
    simp [d, hb, hm, Algebra.TensorProduct.tmul_mul_tmul]
  rw [twoSidedTranslation_left φ₁]
  refine TensorProduct.ext' fun p q ↦ ?_
  simpa only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul, d] using
    LinearMap.congr_fun h (Comodule.leftRegularCoact R P p ⊗ₜ[R] q)

/-- The translation coaction is the corestriction of the biregular coaction. -/
theorem toLinearMap_twoSidedTranslationCoactAlgHom :
    letI := Comodule.biregular R P
    (twoSidedTranslationCoactAlgHom φ₁ φ₂).toLinearMap =
      Comodule.corestrictCoact (M := P)
        ((Bialgebra.mulBialgHom R B).comp
          (Bialgebra.TensorProduct.map φ₁ φ₂)).toCoalgHom := by
  let := Comodule.biregular R P
  apply toConv_injective
  -- Mathlib's convolution lemmas write the left side as `mul'` after a tensor map after `comul`;
  -- the right side is `TensorProduct.map id _` after the biregular coaction.
  rw [twoSidedTranslationCoactAlgHom, AlgHom.toLinearMap_convMul, LinearMap.convMul_def,
    Comodule.corestrictCoact, Comodule.biregular_coact, Comodule.biregularCoact_def]
  -- `twoSidedTranslation_tensor` identifies the two maps before `comul`.
  rw [← LinearMap.comp_assoc, twoSidedTranslation_tensor]
  simp only [LinearMap.comp_assoc]

/-- Two-sided translation as a comodule algebra, using the corestricted biregular comodule. -/
@[implicit_reducible]
noncomputable def twoSidedTranslationComoduleAlgebra : ComoduleAlgebra R B P :=
  letI := Comodule.biregular R P
  (IsRightComoduleAlgebra.of_toLinearMap_eq_coact
    ((toLinearMap_twoSidedTranslationCoactAlgHom φ₁ φ₂).trans
      (Comodule.corestrict_coact (M := P) _).symm)).toComoduleAlgebra

/-- The comodule algebra coaction evaluates by the translation algebra map. -/
-- Not `@[simp]`: the instance unfolds to a corestricted biregular comodule, so `simp` already
-- rewrites the left-hand side by `Comodule.corestrict_coact`.
theorem twoSidedTranslationComoduleAlgebra_coact_apply (a : P) :
    letI := twoSidedTranslationComoduleAlgebra φ₁ φ₂
    Comodule.coact (R := R) (C := B) a = twoSidedTranslationCoactAlgHom φ₁ φ₂ a := by
  rw [twoSidedTranslationComoduleAlgebra, IsRightComoduleAlgebra.toComoduleAlgebra_toComodule]
  exact LinearMap.congr_fun (toLinearMap_twoSidedTranslationCoactAlgHom φ₁ φ₂).symm a

/-- The algebra morphism of the translation comodule algebra is the translation coaction. -/
@[simp]
theorem twoSidedTranslationComoduleAlgebra_coactAlgHom :
    letI := twoSidedTranslationComoduleAlgebra φ₁ φ₂
    ComoduleAlgebra.coactAlgHom R B P = twoSidedTranslationCoactAlgHom φ₁ φ₂ := by
  let := twoSidedTranslationComoduleAlgebra φ₁ φ₂
  refine AlgHom.ext fun a ↦ ?_
  rw [ComoduleAlgebra.coactAlgHom_apply,
    twoSidedTranslationComoduleAlgebra_coact_apply]

/-- **The action on points of two-sided translation.** The translate of a point `t` by a point `g`
is `φ₁(g)⁻¹ * t * φ₂(g)`. -/
theorem pointAct_twoSidedTranslationComoduleAlgebra {A : Type x} [CommSemiring A] [Algebra R A]
    (t : WithConv (P →ₐ[R] A)) (g : WithConv (B →ₐ[R] A)) :
    letI := twoSidedTranslationComoduleAlgebra φ₁ φ₂
    t.ofConv.pointAct g = ((mapDomain φ₁ g)⁻¹ * t * mapDomain φ₂ g).ofConv := by
  let _ := twoSidedTranslationComoduleAlgebra φ₁ φ₂
  rw [← productMap_comp_twoSidedTranslationCoactAlgHom, AlgHom.pointAct_def,
    twoSidedTranslationComoduleAlgebra_coactAlgHom]
  exact congrArg (AlgHom.comp · _) (by ext <;> simp)

/-- A function fixed by the translation coaction has equal values at translated points. -/
theorem apply_eq_of_twoSidedTranslationCoactAlgHom_eq_tmul_one {f : P}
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
  refine ⟨fun hf _ _ _ t g ↦
    apply_eq_of_twoSidedTranslationCoactAlgHom_eq_tmul_one φ₁ φ₂ hf t g, ?_⟩
  intro h
  have hp := h (P ⊗[R] B) (toConv includeLeft) (toConv includeRight)
  rw [← ofConv_toConv (twoSidedTranslationCoactAlgHom φ₁ φ₂),
    toConv_twoSidedTranslationCoactAlgHom]
  simpa only [ofConv_toConv, Algebra.TensorProduct.includeLeft_apply] using hp

end BialgHom
