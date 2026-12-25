/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import TauCeti.Algebra.Homology.GradedCochainComplex

/-!
# Tensoring a graded cochain complex with a module

Let `R` be a commutative ring and `𝒱` a family of submodules of an `R`-module `V`, preserved up to
a shift of degree by a differential `dV`, so that `𝒱` is a cochain complex of `R`-modules
(`TauCeti.gradedCochainComplex`). Tensoring its terms with an `R`-module `N` gives the complex with
terms `𝒱 n ⊗[R] N`. This file compares it with a second graded cochain complex `𝒲`, on a module
`W`: a linear map `φ : V ⊗[R] N → W` that sends `v ⊗ y`, for `v` in `𝒱 n`, into `𝒲 n` and commutes
with the differentials induces a cochain map
(`TauCeti.gradedCochainComplexTensorHom`), and this map is an isomorphism when `φ` identifies
`𝒱 n ⊗[R] N` with `𝒲 n` for every `n`
(`TauCeti.isIso_gradedCochainComplexTensorHom`).

## Main definitions

* `TauCeti.gradedCochainComplexTensorHom`: the cochain map from the termwise tensor product of a
  graded cochain complex with `N` to a graded cochain complex, induced by a linear map.

## Main results

* `TauCeti.gradedCochainComplexXEquiv_gradedCochainComplexTensorHom_f_tmul`: its value on a pure
  tensor.
* `TauCeti.tensorRight_gradedCochainComplex_hom_ext`: two cochain maps from the termwise tensor
  product of a complex `K` with `N` to a graded cochain complex agree if they agree on pure tensors.
* `TauCeti.isIso_gradedCochainComplexTensorHom`: a criterion for the cochain map to be an
  isomorphism.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti

universe u

variable {R V W : Type u} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {𝒱 : ℤ → Submodule R V} {dV : V →ₗ[R] V} {hdegV : LinearMap.IsHomogeneous dV 𝒱 𝒱 1}
  {hsqV : ∀ p (x : 𝒱 p), dV (dV x) = 0}
  {𝒲 : ℤ → Submodule R W} {dW : W →ₗ[R] W} {hdegW : LinearMap.IsHomogeneous dW 𝒲 𝒲 1}
  {hsqW : ∀ p (x : 𝒲 p), dW (dW x) = 0} {N : ModuleCat.{u} R}

/-- Tensoring a cochain map on the right acts on the first factor in each degree. -/
lemma tensorRight_mapHomologicalComplex_map_f_tmul {K L : CochainComplex (ModuleCat.{u} R) ℤ}
    (N : ModuleCat.{u} R) (f : K ⟶ L) (n : ℤ) (x : K.X n) (y : N) :
    ((((tensorRight N).mapHomologicalComplex (.up ℤ)).map f).f n).hom (x ⊗ₜ[R] y) =
      (f.f n).hom x ⊗ₜ[R] y :=
  ModuleCat.MonoidalCategory.whiskerRight_apply _ _ _ _

/-- A map of coefficient modules acts on the second factor in each degree. -/
lemma mapHomologicalComplex_tensorRight_app_f_tmul {N' : ModuleCat.{u} R} (ψ : N ⟶ N')
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) (x : K.X n) (y : N) :
    (((NatTrans.mapHomologicalComplex ((curriedTensor _).flip.map ψ) (.up ℤ)).app K).f n).hom
        (x ⊗ₜ[R] y) = x ⊗ₜ[R] ψ.hom y :=
  ModuleCat.MonoidalCategory.whiskerLeft_apply _ _ _ _

/-- The linear map `x ⊗ y ↦ φ (x ⊗ y)` on the term of degree `n` of the termwise tensor product. -/
private def tensorComponent (φ : V ⊗[R] N →ₗ[R] W) (n : ℤ) :
    ((gradedCochainComplex 𝒱 dV hdegV hsqV).X n ⊗ N : ModuleCat.{u} R) →ₗ[R] W :=
  φ ∘ₗ ((𝒱 n).subtype ∘ₗ (gradedCochainComplexXEquiv n).toLinearMap).rTensor N

private lemma tensorComponent_tmul (φ : V ⊗[R] N →ₗ[R] W) (n : ℤ)
    (x : (gradedCochainComplex 𝒱 dV hdegV hsqV).X n) (y : N) :
    tensorComponent φ n (x ⊗ₜ[R] y) = φ ((gradedCochainComplexXEquiv n x : V) ⊗ₜ[R] y) := by
  rw [tensorComponent, LinearMap.comp_apply, LinearMap.rTensor_tmul]
  rfl

private theorem tensorComponent_mem {φ : V ⊗[R] N →ₗ[R] W}
    (hφ : ∀ n, ∀ v ∈ 𝒱 n, ∀ y : N, φ (v ⊗ₜ y) ∈ 𝒲 n) {n m : ℤ} (h : n + 0 = m)
    (x : ((gradedCochainComplex 𝒱 dV hdegV hsqV).X n ⊗ N : ModuleCat.{u} R)) :
    tensorComponent φ n x ∈ 𝒲 m := by
  obtain rfl : n = m := by simpa using h
  induction x using TensorProduct.inductionOn with
  | tmul x y => exact hφ n _ (gradedCochainComplexXEquiv n x).property y
  | add x x' hx hx' => rw [map_add]; exact add_mem hx hx'

private theorem tensorComponent_d {φ : V ⊗[R] N →ₗ[R] W}
    (hd : ∀ n, ∀ v ∈ 𝒱 n, ∀ y : N, φ (dV v ⊗ₜ y) = dW (φ (v ⊗ₜ y))) (n : ℤ)
    (x : ((gradedCochainComplex 𝒱 dV hdegV hsqV).X n ⊗ N : ModuleCat.{u} R)) :
    tensorComponent φ (n + 1)
        (((gradedCochainComplex 𝒱 dV hdegV hsqV).d n (n + 1) ▷ N).hom x) =
      dW (tensorComponent φ n x) := by
  induction x using TensorProduct.inductionOn with
  | tmul x y =>
    rw [ModuleCat.MonoidalCategory.whiskerRight_apply, tensorComponent_tmul, tensorComponent_tmul]
    refine Eq.trans ?_ (hd n _ (gradedCochainComplexXEquiv n x).property y)
    exact congrArg (fun v ↦ φ (v ⊗ₜ y)) (gradedCochainComplexXEquiv_d n x)
  | add x x' hx hx' => simp only [map_add, hx, hx']

/-- **The cochain map induced by a linear map out of a tensor product.** Let `φ : V ⊗[R] N → W` be a
linear map that sends `v ⊗ y`, for `v` in `𝒱 n`, into `𝒲 n`, and which commutes with the
differentials `dV ⊗ id` and `dW` on these elements. It induces a cochain map from the complex with
terms `𝒱 n ⊗[R] N` to the graded cochain complex of `𝒲`. -/
def gradedCochainComplexTensorHom (φ : V ⊗[R] N →ₗ[R] W)
    (hφ : ∀ n, ∀ v ∈ 𝒱 n, ∀ y : N, φ (v ⊗ₜ y) ∈ 𝒲 n)
    (hd : ∀ n, ∀ v ∈ 𝒱 n, ∀ y : N, φ (dV v ⊗ₜ y) = dW (φ (v ⊗ₜ y))) :
    ((tensorRight N).mapHomologicalComplex (.up ℤ)).obj (gradedCochainComplex 𝒱 dV hdegV hsqV) ⟶
      gradedCochainComplex 𝒲 dW hdegW hsqW where
  f n := gradedCochainComplexHomOfMem (tensorComponent φ) (tensorComponent_mem hφ) n n
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    exact (d_comp_gradedCochainComplexHomOfMem (C := ((tensorRight N).mapHomologicalComplex
      (.up ℤ)).obj (gradedCochainComplex 𝒱 dV hdegV hsqV)) (tensorComponent φ)
      (tensorComponent_mem hφ) (tensorComponent_d hd) rfl rfl).symm

variable {φ : V ⊗[R] N →ₗ[R] W} {hφ : ∀ n, ∀ v ∈ 𝒱 n, ∀ y : N, φ (v ⊗ₜ y) ∈ 𝒲 n}
  {hd : ∀ n, ∀ v ∈ 𝒱 n, ∀ y : N, φ (dV v ⊗ₜ y) = dW (φ (v ⊗ₜ y))}

/-- The cochain map induced by `φ` sends `x ⊗ y` to `φ (x ⊗ y)`. -/
theorem gradedCochainComplexXEquiv_gradedCochainComplexTensorHom_f_tmul (n : ℤ)
    (x : (gradedCochainComplex 𝒱 dV hdegV hsqV).X n) (y : N) :
    (gradedCochainComplexXEquiv n (((gradedCochainComplexTensorHom (hdegV := hdegV)
        (hsqV := hsqV) (hdegW := hdegW) (hsqW := hsqW) φ hφ hd).f n).hom (x ⊗ₜ[R] y)) : W) =
      φ ((gradedCochainComplexXEquiv n x : V) ⊗ₜ y) :=
  gradedCochainComplexXEquiv_gradedCochainComplexHomOfMem (C := ((tensorRight N
    ).mapHomologicalComplex (.up ℤ)).obj (gradedCochainComplex 𝒱 dV hdegV hsqV))
    (tensorComponent φ) (tensorComponent_mem hφ) (add_zero n) (x ⊗ₜ[R] y)

/-- Two cochain maps from the termwise tensor product of a cochain complex `K` with `N` to a
graded cochain complex agree when they agree on pure tensors. -/
theorem tensorRight_gradedCochainComplex_hom_ext {K : CochainComplex (ModuleCat.{u} R) ℤ}
    {f g : ((tensorRight N).mapHomologicalComplex (.up ℤ)).obj K ⟶
      gradedCochainComplex 𝒲 dW hdegW hsqW}
    (h : ∀ n (x : K.X n) (y : N),
      (gradedCochainComplexXEquiv n ((f.f n).hom (x ⊗ₜ[R] y)) : W) =
        gradedCochainComplexXEquiv n ((g.f n).hom (x ⊗ₜ[R] y))) : f = g :=
  HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.MonoidalCategory.tensor_ext fun x y ↦
    (gradedCochainComplexXEquiv n).injective (Subtype.ext (h n x y))

/-- **When the cochain map induced by `φ` is an isomorphism.** If `φ` is injective on the image of
`𝒱 n ⊗[R] N`, this image is a copy of `𝒱 n ⊗[R] N`, and `φ` maps it onto `𝒲 n`, for every `n`, then
the cochain map `TauCeti.gradedCochainComplexTensorHom` is an isomorphism. The first two conditions
are stated together, as the injectivity of the composite. -/
theorem isIso_gradedCochainComplexTensorHom
    (hinj : ∀ n, Function.Injective (φ ∘ₗ (𝒱 n).subtype.rTensor N))
    (hsurj : ∀ n, 𝒲 n ≤ LinearMap.range (φ ∘ₗ (𝒱 n).subtype.rTensor N)) :
    IsIso (gradedCochainComplexTensorHom (hdegV := hdegV) (hsqV := hsqV) (hdegW := hdegW)
      (hsqW := hsqW) φ hφ hd) := by
  have hcomp (n : ℤ) : tensorComponent (hdegV := hdegV) (hsqV := hsqV) φ n =
      (φ ∘ₗ (𝒱 n).subtype.rTensor N) ∘ₗ
        ((gradedCochainComplexXEquiv (hdeg := hdegV) (hsq := hsqV) n).rTensor N).toLinearMap := by
    rw [tensorComponent, LinearMap.rTensor_comp, LinearMap.comp_assoc, LinearEquiv.coe_rTensor]
  suffices ∀ n, IsIso ((gradedCochainComplexTensorHom (hdegV := hdegV) (hsqV := hsqV)
      (hdegW := hdegW) (hsqW := hsqW) φ hφ hd).f n) from
    HomologicalComplex.Hom.isIso_of_components _
  refine fun n ↦ isIso_gradedCochainComplexHomOfMem (C := ((tensorRight N).mapHomologicalComplex
    (.up ℤ)).obj (gradedCochainComplex 𝒱 dV hdegV hsqV)) (tensorComponent φ)
    (tensorComponent_mem hφ) (fun i ↦ ?_) (fun {i j} h c hc ↦ ?_) (add_zero n)
  · rw [hcomp]
    exact (hinj i).comp (LinearEquiv.injective _)
  · obtain rfl : i = j := by simpa using h
    obtain ⟨z, rfl⟩ := hsurj i hc
    let e := (gradedCochainComplexXEquiv (hdeg := hdegV) (hsq := hsqV) i).rTensor N
    refine ⟨e.symm z, ?_⟩
    rw [hcomp]
    exact congrArg (φ ∘ₗ (𝒱 i).subtype.rTensor N) (e.apply_symm_apply z)

end TauCeti
