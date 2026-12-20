/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints

import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Unit fibres of translated morphisms to an affine group

Let `G = Spec H` be an affine group over a commutative ring `R`, let `X = Spec B` be an affine
scheme over `R`, and let `X → G` be a morphism, given by an algebra map `f : H → B`. This file
studies the translated morphism `X × G → G`, `(x, g) ↦ f(x) * g`. The automorphism
`(x, g) ↦ (x, f(x) * g)` of `X × G` carries it to the second projection. So the translated morphism
is flat if `X` is flat over `R`, and its fibre over the unit is `X`, embedded by
`x ↦ (x, f(x)⁻¹)`.

For the identity of `G`, the translated morphism is the multiplication `G × G → G`. Its unit fibre
is the set of the pairs `(g, g⁻¹)`. Since the morphism is flat, the derived fibre over the unit is
the ordinary fibre.

## Main definitions and results

* `TauCeti.HopfAlgebra.translatedAlgHom`: the algebra map of the translated morphism.
* `TauCeti.HopfAlgebra.translationAlgEquiv`: the automorphism that carries it to the projection.
* `TauCeti.HopfAlgebra.flat_translatedAlgHom`: the translated morphism is flat.
* `TauCeti.HopfAlgebra.ker_unitFibreAlgHom`: the equations of the unit fibre.
* `TauCeti.HopfAlgebra.unitFibreEquiv`: the unit fibre is `X`.
* `TauCeti.HopfAlgebra.flat_comulAlgHom`: the multiplication of a flat affine group is flat.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.5.13](https://arxiv.org/abs/2102.13459)
-/

public section

open scoped TensorProduct
open Algebra.TensorProduct WithConv

namespace TauCeti.HopfAlgebra

variable {R H B : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing B] [Algebra R B]

/-- The algebra map `H → B ⊗ H` of the morphism `(x, g) ↦ f(x) * g`. It sends `h` to
`∑ f(h₁) ⊗ h₂`. -/
noncomputable def translatedAlgHom (f : H →ₐ[R] B) : H →ₐ[R] B ⊗[R] H :=
  (Algebra.TensorProduct.map f (AlgHom.id R H)).comp (Bialgebra.comulAlgHom R H)

/-- The value of the algebra map of the translated morphism. -/
theorem translatedAlgHom_apply (f : H →ₐ[R] B) (h : H) : translatedAlgHom f h =
    Algebra.TensorProduct.map f (AlgHom.id R H) (Coalgebra.comul h) :=
  (rfl)

/-- The translated morphism is the product of `f` and the projection to `G`, as points of `G` with
values in `B ⊗ H`. -/
theorem toConv_translatedAlgHom (f : H →ₐ[R] B) : toConv (translatedAlgHom f) =
    toConv ((includeLeft : B →ₐ[R] B ⊗[R] H).comp f) *
      toConv (includeRight : H →ₐ[R] B ⊗[R] H) := by
  rw [AlgHom.convMul_def]
  refine congrArg toConv ?_
  rw [translatedAlgHom, ← AlgHom.comp_assoc]
  refine congrArg (fun k : H ⊗[R] H →ₐ[R] B ⊗[R] H ↦ k.comp (Bialgebra.comulAlgHom R H)) ?_
  ext <;> simp

/-- The endomorphism `(x, g) ↦ (x, f(x) * g)` of `X × G`. -/
private noncomputable def translationAlgHom (f : H →ₐ[R] B) : B ⊗[R] H →ₐ[B] B ⊗[R] H :=
  Algebra.TensorProduct.lift includeLeft (translatedAlgHom f) fun _ _ ↦ Commute.all _ _

private theorem translationAlgHom_includeRight (f : H →ₐ[R] B) (h : H) :
    translationAlgHom f (1 ⊗ₜ[R] h) = translatedAlgHom f h := by
  simp [translationAlgHom, ← Algebra.TensorProduct.one_def]

private theorem translationAlgHom_comp {f g : H →ₐ[R] B} (hfg : toConv f * toConv g = 1) :
    (translationAlgHom g).comp (translationAlgHom f) = AlgHom.id B _ := by
  let σ := (translationAlgHom g).restrictScalars R
  have hl (k : H →ₐ[R] B) : σ.comp ((includeLeft : B →ₐ[R] B ⊗[R] H).comp k) =
      (includeLeft : B →ₐ[R] B ⊗[R] H).comp k :=
    AlgHom.ext fun b ↦ by simp [σ, translationAlgHom]
  have hr : σ.comp includeRight = translatedAlgHom g :=
    AlgHom.ext fun b ↦ translationAlgHom_includeRight g b
  have h1 : toConv ((includeLeft : B →ₐ[R] B ⊗[R] H).comp f) *
      toConv ((includeLeft : B →ₐ[R] B ⊗[R] H).comp g) = 1 := by
    have := AlgHom.comp_convMul_distrib (includeLeft : B →ₐ[R] B ⊗[R] H) (toConv f) (toConv g)
    rw [← toConv_ofConv (_ * _), ← this, hfg]
    ext b
    simp [AlgHom.convOne_def]
  have h : σ.comp (translatedAlgHom f) = includeRight := by
    have hf : translatedAlgHom f = (toConv ((includeLeft : B →ₐ[R] B ⊗[R] H).comp f) *
        toConv (includeRight : H →ₐ[R] B ⊗[R] H)).ofConv := by
      rw [← toConv_translatedAlgHom]
    rw [hf, AlgHom.comp_convMul_distrib, ofConv_toConv, ofConv_toConv, hl, hr,
      toConv_translatedAlgHom, ← mul_assoc, h1, one_mul]
  refine Algebra.TensorProduct.ext (by ext) (AlgHom.ext fun b ↦ ?_)
  have hb := DFunLike.congr_fun h b
  simp only [AlgHom.comp_apply, σ, AlgHom.restrictScalars_apply, includeRight_apply] at hb ⊢
  rw [translationAlgHom_includeRight, hb, AlgHom.id_apply]

/-- The automorphism `(x, g) ↦ (x, f(x) * g)` of `X × G`. -/
noncomputable def translationAlgEquiv (f : H →ₐ[R] B) : B ⊗[R] H ≃ₐ[B] B ⊗[R] H :=
  AlgEquiv.ofAlgHom (translationAlgHom f)
    (translationAlgHom ((toConv f)⁻¹).ofConv)
    (translationAlgHom_comp (inv_mul_cancel (toConv f)))
    (translationAlgHom_comp (mul_inv_cancel (toConv f)))

/-- The automorphism `(x, g) ↦ (x, f(x) * g)` carries the second projection to the translated
morphism. -/
@[simp]
theorem translationAlgEquiv_one_tmul (f : H →ₐ[R] B) (h : H) :
    translationAlgEquiv f (1 ⊗ₜ[R] h) = translatedAlgHom f h :=
  translationAlgHom_includeRight f h

/-- The translated morphism as the second projection followed by an automorphism. -/
private theorem translatedAlgHom_eq_comp (f : H →ₐ[R] B) : (translatedAlgHom f : H →+* B ⊗[R] H) =
    (translationAlgEquiv f : B ⊗[R] H →+* B ⊗[R] H).comp includeRightRingHom :=
  RingHom.ext fun h ↦ (translationAlgEquiv_one_tmul f h).symm

/-- **Translated morphisms are flat.** If `X` is flat over `R`, then `(x, g) ↦ f(x) * g` is a flat
morphism `X × G → G`. -/
theorem flat_translatedAlgHom [Module.Flat R B] (f : H →ₐ[R] B) :
    (translatedAlgHom f : H →+* B ⊗[R] H).Flat := by
  rw [translatedAlgHom_eq_comp]
  refine RingHom.Flat.comp ?_ (RingHom.Flat.of_bijective (translationAlgEquiv f).bijective)
  have h : (includeRightRingHom : H →+* B ⊗[R] H) =
      (Algebra.TensorProduct.comm R H B : H ⊗[R] B →+* B ⊗[R] H).comp
        (algebraMap H (H ⊗[R] B)) := RingHom.ext fun x ↦ by simp
  rw [h]
  exact (RingHom.flat_algebraMap_iff.mpr inferInstance).comp
    (RingHom.Flat.of_bijective (Algebra.TensorProduct.comm R H B).bijective)

/-- The embedding `x ↦ (x, f(x)⁻¹)` of the unit fibre, as the algebra map `b ⊗ h ↦ b * f(S h)`. -/
noncomputable def unitFibreAlgHom (f : H →ₐ[R] B) : B ⊗[R] H →ₐ[B] B :=
  Algebra.TensorProduct.lift (AlgHom.id B B) ((toConv f)⁻¹).ofConv
    fun _ _ ↦ Commute.all _ _

@[simp]
theorem unitFibreAlgHom_tmul (f : H →ₐ[R] B) (b : B) (h : H) :
    unitFibreAlgHom f (b ⊗ₜ[R] h) = b * f (HopfAlgebraStruct.antipode R h) := by
  simp [unitFibreAlgHom]

theorem unitFibreAlgHom_surjective (f : H →ₐ[R] B) : Function.Surjective (unitFibreAlgHom f) :=
  fun b ↦ ⟨b ⊗ₜ[R] 1, by simp⟩

/-- On the unit fibre, the translated morphism is the unit of `G`. -/
@[simp]
theorem unitFibreAlgHom_translatedAlgHom (f : H →ₐ[R] B) (h : H) :
    unitFibreAlgHom f (translatedAlgHom f h) = algebraMap R B (Coalgebra.counit h) := by
  have := DFunLike.congr_fun (congrArg ofConv (mul_inv_cancel (toConv f))) h
  rw [translatedAlgHom_apply, ← AlgHom.restrictScalars_apply R, ← AlgHom.comp_apply]
  refine Eq.trans ?_ (this.trans (AlgHom.convOne_apply h))
  rw [AlgHom.convMul_apply]
  congr 1
  ext <;> simp

/-- **The equations of the unit fibre.** The ideal of the unit fibre of `(x, g) ↦ f(x) * g` is
generated by the image of the augmentation ideal of `H`. -/
theorem ker_unitFibreAlgHom (f : H →ₐ[R] B) : RingHom.ker (unitFibreAlgHom f : B ⊗[R] H →+* B) =
    (RingHom.ker (Bialgebra.counitAlgHom R H : H →+* R)).map
      (translatedAlgHom f : H →+* B ⊗[R] H) := by
  have hc : Function.Surjective (Bialgebra.counitAlgHom R H) := fun r ↦
    ⟨algebraMap R H r, by simp⟩
  have hcomp : (unitFibreAlgHom f : B ⊗[R] H →+* B).comp
      (translationAlgEquiv f : B ⊗[R] H →+* B ⊗[R] H) =
      ((Algebra.TensorProduct.rid R R B : B ⊗[R] R ≃ₐ[R] B) : B ⊗[R] R →+* B).comp
        (Algebra.TensorProduct.map (AlgHom.id R B) (Bialgebra.counitAlgHom R H) :
          B ⊗[R] H →+* B ⊗[R] R) := by
    refine RingHom.ext fun z ↦ ?_
    induction z with
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul b h =>
      have : b ⊗ₜ[R] h = b • (1 ⊗ₜ[R] h : B ⊗[R] H) := by simp [TensorProduct.smul_tmul']
      simp only [RingHom.comp_apply, RingHom.coe_coe]
      rw [this, map_smul, map_smul, translationAlgEquiv_one_tmul,
        unitFibreAlgHom_translatedAlgHom, ← this]
      simp [Algebra.smul_def, mul_comm]
  have hker : (RingHom.ker (unitFibreAlgHom f : B ⊗[R] H →+* B)).comap
      (translationAlgEquiv f : B ⊗[R] H →+* B ⊗[R] H) =
      (RingHom.ker (Bialgebra.counitAlgHom R H : H →+* R)).map includeRightRingHom := by
    rw [RingHom.comap_ker, hcomp, ← Algebra.TensorProduct.lTensor_ker _ hc]
    exact RingHom.ker_equiv_comp _ (Algebra.TensorProduct.rid R R B).toRingEquiv
  rw [translatedAlgHom_eq_comp, ← Ideal.map_map, ← hker]
  exact (Ideal.map_comap_of_surjective _ (translationAlgEquiv f).surjective _).symm

/-- **The unit fibre.** The fibre of `(x, g) ↦ f(x) * g` over the unit of `G` is `X`. -/
noncomputable def unitFibreEquiv (f : H →ₐ[R] B) :
    ((B ⊗[R] H) ⧸ (RingHom.ker (Bialgebra.counitAlgHom R H : H →+* R)).map
      (translatedAlgHom f : H →+* B ⊗[R] H)) ≃ₐ[B] B :=
  (Ideal.quotientEquivAlgOfEq B (ker_unitFibreAlgHom f).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (unitFibreAlgHom_surjective f))

@[simp]
theorem unitFibreEquiv_mk (f : H →ₐ[R] B) (z : B ⊗[R] H) :
    unitFibreEquiv f (Ideal.Quotient.mk _ z) = unitFibreAlgHom f z :=
  (rfl)

/-! ### The multiplication of the group -/

/-- For the identity of `G`, the translated morphism is the multiplication of `G`. -/
@[simp]
theorem translatedAlgHom_id : translatedAlgHom (AlgHom.id R H) = Bialgebra.comulAlgHom R H := by
  rw [translatedAlgHom, Algebra.TensorProduct.map_id, AlgHom.id_comp]

variable (R H) in
/-- The multiplication `G × G → G` of a flat affine group is a flat morphism. -/
theorem flat_comulAlgHom [Module.Flat R H] :
    (Bialgebra.comulAlgHom R H : H →+* H ⊗[R] H).Flat := by
  rw [← translatedAlgHom_id]
  exact flat_translatedAlgHom _

end TauCeti.HopfAlgebra
