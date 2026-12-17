/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Biregular
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Convolution
public import TauCeti.RingTheory.TensorProduct.Maps

import TauCeti.Algebra.TensorProduct.MapLinear

/-!
# Two-sided translation on an affine group

Two bialgebra maps determine the action `(t, g) ↦ φ₁(g)⁻¹ * t * φ₂(g)`.
Its coordinate map is the corestriction of the biregular coaction. The fixed-function
criterion expresses bi-invariance on points when the two maps come from independent
projections followed by diagonal embeddings.

## Main results

* `BialgHom.twoSidedTranslationCoactAlgHom`: the coordinate map of two-sided translation.
* `BialgHom.twoSidedTranslationCoactAlgHom_toLinearMap`: the corestriction formula.
* `BialgHom.twoSidedTranslationComoduleAlgebra`: the corresponding comodule algebra.
* `BialgHom.twoSidedTranslationCoactAlgHom_eq_tmul_one_iff`: the pointwise invariance criterion.

## References

* `TauCeti.Comodule.biregular`: the two-sided regular comodule.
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
      simp only [toConv_twoSidedTranslationCoactAlgHom, map_mul, map_inv,
        ← mapDomain_mapValue_apply, AlgHom.mapValue_apply, ofConv_toConv]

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

/-- Multiplying the translated tensor factors gives the corestricted left regular coaction
on the first factor and the right translation on the second factor. -/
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
  have ha (p : P) : a.ofConv p = 1 ⊗ₜ[R] φ₁ (_root_.HopfAlgebra.antipode R p) := by
    simp [a, WithConv.algHom_inv_def, BialgHom.mapDomain_apply,
      AlgHom.antipodeComp_apply]
  have hb (p : P) : b.ofConv p = 1 ⊗ₜ[R] φ₂ p := by
    simp [b, BialgHom.mapDomain_apply]
  have hm (p q : P) : m (p ⊗ₜ[R] q) = φ₁ p * φ₂ q := by
    simp [m, Bialgebra.coe_mulBialgHom]
  have hat : (a * t).ofConv.toLinearMap =
      LinearMap.mul' R (P ⊗[R] B) ∘ₗ
        TensorProduct.map a.ofConv.toLinearMap t.ofConv.toLinearMap ∘ₗ
          Coalgebra.comul := by
    apply toConv_injective
    rw [AlgHom.toLinearMap_convMul, LinearMap.convMul_def, ofConv_toConv, ofConv_toConv]
  refine TensorProduct.ext' fun p q ↦ ?_
  rw [hat]
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    LinearMap.rTensor_tmul, Comodule.leftRegularCoact_apply]
  induction (Coalgebra.comul p : P ⊗[R] P) using TensorProduct.induction_on with
  | zero => simp
  | tmul p₁ p₂ =>
    simp [ha, hb, t, hm, Algebra.TensorProduct.tmul_mul_tmul]
  | add z₁ z₂ ih₁ ih₂ =>
    simp only [map_add, TensorProduct.add_tmul, add_mul, ih₁, ih₂]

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
  exact
    { coact := (twoSidedTranslationCoactAlgHom φ₁ φ₂).toLinearMap
      coassoc := by
        rw [h]
        exact Comodule.coassoc
      lTensor_counit_comp_coact := by
        rw [h]
        exact Comodule.lTensor_counit_comp_coact
      coact_one := map_one (twoSidedTranslationCoactAlgHom φ₁ φ₂)
      coact_mul := map_mul (twoSidedTranslationCoactAlgHom φ₁ φ₂) }

/-- The comodule algebra coaction evaluates by the translation algebra map. -/
theorem twoSidedTranslationComoduleAlgebra_coact_apply (a : P) :
    letI := twoSidedTranslationComoduleAlgebra φ₁ φ₂
    Comodule.coact (R := R) (C := B) a = twoSidedTranslationCoactAlgHom φ₁ φ₂ a :=
  (rfl)

/-- The algebra morphism of the translation comodule algebra is the translation coaction. -/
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
  have h := Comodule.lTensor_counit_comp_coact (R := R) (C := B) (M := P)
  refine AlgHom.ext fun a ↦ ?_
  rw [AlgHom.comp_apply, Algebra.TensorProduct.map_apply_eq_map, AlgHom.toLinearMap_id,
    Bialgebra.toLinearMap_counitAlgHom, ← LinearMap.lTensor_def]
  exact LinearMap.congr_fun h a

/-- Translating first by one point and then by a second translates by their product. -/
theorem assoc_comp_map_twoSidedTranslationCoactAlgHom :
    (Algebra.TensorProduct.assoc R R R P B B).toAlgHom.comp
      ((Algebra.TensorProduct.map (twoSidedTranslationCoactAlgHom φ₁ φ₂) (AlgHom.id R B)).comp
        (twoSidedTranslationCoactAlgHom φ₁ φ₂)) =
    (Algebra.TensorProduct.map (AlgHom.id R P) (Bialgebra.comulAlgHom R B)).comp
      (twoSidedTranslationCoactAlgHom φ₁ φ₂) := by
  letI := twoSidedTranslationComoduleAlgebra φ₁ φ₂
  have h := Comodule.coassoc (R := R) (C := B) (M := P)
  refine AlgHom.ext fun a ↦ ?_
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_apply_eq_map,
    AlgHom.toLinearMap_id, Bialgebra.toLinearMap_comulAlgHom,
    ← LinearMap.rTensor_def, ← LinearMap.lTensor_def]
  exact LinearMap.congr_fun h a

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
