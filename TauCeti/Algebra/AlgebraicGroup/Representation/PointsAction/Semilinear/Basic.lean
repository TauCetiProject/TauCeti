/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Algebra.PointsAction
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.Algebra.Coalgebra.Comodule.Convolution.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Submodule
import TauCeti.Algebra.TensorProduct.Galois
import TauCeti.RingTheory.Flat.IsBaseChange

/-!
# The semilinear action of a point

Let `V` be a comodule over an `R`-bialgebra `H`, for instance a representation of an affine group
`G` with coordinate ring `H`, and let `σ` be an `R`-algebra endomorphism of a commutative
`R`-algebra `A`. A point `b ∈ G(A)` acts on `A ⊗[R] V`, and so does `σ`, through the first factor.
This file studies the composite `b ∘ (σ ⊗ id)`, a `σ`-semilinear endomorphism of `A ⊗[R] V`.

If `A` is the completed maximal unramified extension of a local field `R` and `σ` its Frobenius,
`A ⊗[R] V` with this endomorphism is the isocrystal attached to `b` and the representation `V`, so
that `b` is a `G`-isocrystal in the sense of Kottwitz.

## Main definitions

* `TauCeti.Comodule.semilinearEndOfPoint V σ b`: the `σ`-semilinear endomorphism `b ∘ (σ ⊗ id)` of
  `A ⊗[R] V`.
* `TauCeti.IsRightComoduleAlgebra.semilinearEndOfPointAlgHom`: on a comodule algebra, the same map
  as an algebra homomorphism over `R`.

## Main results

* `TauCeti.Comodule.coe_semilinearEndOfPoint`: if `σ` is an automorphism, the map is the composite
  of the action of `b` with the action of `σ` on the first factor;
  `TauCeti.Comodule.coe_semilinearEndOfPoint_eq_smul` writes it as `x ↦ b (σ • x)`.
* `TauCeti.Comodule.baseChange_semilinearEndOfPoint`: morphisms of comodules intertwine these maps.
* `TauCeti.Comodule.semilinearEndOfPoint_comm_lTensor_coact`: the image of the coaction of a vector
  evaluated at a linear map is again of this form.
* `TauCeti.Comodule.endOfPoint_semilinearEndOfPoint`: the action of `g` intertwines the maps
  attached to `b` and to the `σ`-conjugate `g * b * (σ ∘ g)⁻¹`.
* `TauCeti.Comodule.rTensor_semilinearEndOfPoint`: naturality in the value algebra `A`.
* `TauCeti.Comodule.semilinearEndOfPoint_tensor`: the map of a tensor product of comodules is the
  tensor product of the maps.
* `TauCeti.Comodule.distribBaseChange_symm_map_semilinearEndOfPoint`: the same statement for every
  tensor, not only for pure tensors.
* `TauCeti.Comodule.rid_semilinearEndOfPoint_trivial`: on the trivial comodule `R`, the map is `σ`
  through `A ⊗[R] R ≅ A`.
* `TauCeti.Comodule.semilinearEndOfPoint_corestrict`: on a comodule corestricted along a morphism of
  bialgebras, `b` acts like its image under the morphism of points.
* `TauCeti.IsRightComoduleAlgebra.semilinearEndOfPoint_mul`: on a comodule algebra the map is
  multiplicative, and `TauCeti.IsRightComoduleAlgebra.semilinearEndOfPoint_algebraMap`: it is `σ` on
  scalars.
* `BialgHom.baseChange_semilinearEndOfPoint_regular`: morphisms of bialgebras intertwine the maps on
  the regular comodules.
* `TauCeti.Comodule.semilinearEndOfPoint_injective`: the map is injective if `H` is a Hopf algebra,
  `A ⊗[R] V` is flat over `A` and `σ` is injective.
* `TauCeti.Comodule.exists_subcomodule_baseChange_eq_of_semilinearEndOfPoint_mem`: over fields, if
  `σ` is an automorphism with fixed field `R`, a subspace of `A ⊗[R] V` which is stable under the
  map and under the functionals on `H` comes from a subcomodule of `V`.
* `TauCeti.Comodule.exists_subcomodule_baseChange_eq_span_convolutionAction`: under the same
  assumptions, the span of the translates of an eigenvector comes from a subcomodule of `V`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §§3–4.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti

namespace Comodule

section Coalgebra

variable {R H A : Type*} [CommSemiring R] [Semiring H] [Algebra R H] [Coalgebra R H]
  [CommSemiring A] [Algebra R A] {V W : Type*} [AddCommMonoid V] [Module R V] [Comodule R H V]
  [AddCommMonoid W] [Module R W] [Comodule R H W] (σ : A →ₐ[R] A)

variable (V) in
/-- The `σ`-semilinear endomorphism `b ∘ (σ ⊗ id)` of `A ⊗[R] V` attached to an `A`-valued point `b`
of `H` and an endomorphism `σ` of `A`, for a comodule `V`. -/
noncomputable def semilinearEndOfPoint (b : WithConv (H →ₐ[R] A)) :
    A ⊗[R] V →ₛₗ[(σ : A →+* A)] A ⊗[R] V :=
  (endOfPoint V b.ofConv).comp
    ((LinearMap.id : V →ₗ[R] V).baseChangeₛₗ (τ := (σ : A →+* A)) σ.commutes)

/-- The semilinear action of `b` applies `σ` to the scalars and then acts by `b`. -/
theorem semilinearEndOfPoint_apply (b : WithConv (H →ₐ[R] A)) (x : A ⊗[R] V) :
    semilinearEndOfPoint V σ b x = endOfPoint V b.ofConv (σ.toLinearMap.rTensor V x) :=
  congrArg (endOfPoint V b.ofConv) (congrFun (LinearMap.coe_baseChangeₛₗ_id σ) x)

@[simp]
theorem semilinearEndOfPoint_tmul (b : WithConv (H →ₐ[R] A)) (a : A) (v : V) :
    semilinearEndOfPoint V σ b (a ⊗ₜ v) = endOfPoint V b.ofConv (σ a ⊗ₜ v) := by
  rw [semilinearEndOfPoint_apply, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]

variable (V) in
/-- For an automorphism `σ` of `A`, the semilinear action of `b` is the composite of the action of
`b` with the action of `σ` on the first factor of `A ⊗[R] V`. -/
theorem coe_semilinearEndOfPoint (σ : A ≃ₐ[R] A) (b : WithConv (H →ₐ[R] A)) :
    ⇑(semilinearEndOfPoint V (σ : A →ₐ[R] A) b) =
      endOfPoint V b.ofConv ∘ₛₗ ScalarAut.semilinearMap σ := funext fun x ↦ by
  rw [semilinearEndOfPoint_apply, LinearMap.comp_apply, ScalarAut.semilinearMap_apply,
    ScalarAut.rTensor_toLinearMap_eq_smul]

variable (V) in
/-- For an automorphism `σ` of `A`, the semilinear action of `b` is the function `x ↦ b (σ • x)`,
where `σ` acts on the first factor of `A ⊗[R] V`. -/
theorem coe_semilinearEndOfPoint_eq_smul (σ : A ≃ₐ[R] A) (b : WithConv (H →ₐ[R] A)) :
    ⇑(semilinearEndOfPoint V (σ : A →ₐ[R] A) b) = fun x ↦ endOfPoint V b.ofConv (σ • x) := by
  rw [coe_semilinearEndOfPoint]
  simp only [LinearMap.coe_comp, Function.comp_def, ScalarAut.semilinearMap_apply]

/-- Morphisms of comodules intertwine the semilinear actions of a point. -/
theorem baseChange_semilinearEndOfPoint (f : Hom R H V W) (b : WithConv (H →ₐ[R] A))
    (x : A ⊗[R] V) :
    f.toLinearMap.baseChange A (semilinearEndOfPoint V σ b x) =
      semilinearEndOfPoint W σ b (f.toLinearMap.baseChange A x) := by
  rw [semilinearEndOfPoint_apply, semilinearEndOfPoint_apply, ← LinearMap.comp_apply,
    baseChange_comp_endOfPoint, LinearMap.comp_apply, LinearMap.rTensor_baseChange]

/-- The semilinear action of `b` sends the coaction of `v` evaluated at a linear map `φ : H → A` to
the same coaction evaluated at the convolution product of `b` and `σ ∘ φ`. -/
theorem semilinearEndOfPoint_comm_lTensor_coact (b : WithConv (H →ₐ[R] A)) (φ : H →ₗ[R] A)
    (v : V) :
    semilinearEndOfPoint V σ b
        (TensorProduct.comm R V A (φ.lTensor V (coact (R := R) (C := H) v))) =
      TensorProduct.comm R V A
        ((LinearMap.mul' R A ∘ₗ TensorProduct.map b.ofConv.toLinearMap (σ.toLinearMap ∘ₗ φ) ∘ₗ
          Coalgebra.comul).lTensor V (coact (R := R) (C := H) v)) := by
  rw [semilinearEndOfPoint_apply, ← endOfPoint_comm_lTensor_coact, LinearMap.lTensor_comp_apply,
    LinearMap.rTensor_comm]

end Coalgebra

section Bialgebra

variable {R H A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [CommSemiring A]
  [Algebra R A] {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R H V] (σ : A →ₐ[R] A)

/-- The semilinear action of the unit point is `σ ⊗ id`. -/
@[simp]
theorem semilinearEndOfPoint_convOne (x : A ⊗[R] V) :
    semilinearEndOfPoint V σ (1 : WithConv (H →ₐ[R] A)) x = σ.toLinearMap.rTensor V x := by
  rw [semilinearEndOfPoint_apply, endOfPoint_convOne, LinearMap.id_apply]

/-- The semilinear action of a product `g * b` is that of `b` followed by the action of `g`. -/
theorem semilinearEndOfPoint_convMul (g b : WithConv (H →ₐ[R] A)) (x : A ⊗[R] V) :
    semilinearEndOfPoint V σ (g * b) x = endOfPoint V g.ofConv (semilinearEndOfPoint V σ b x) := by
  rw [semilinearEndOfPoint_apply, endOfPoint_convMul, LinearMap.comp_apply,
    semilinearEndOfPoint_apply]

/-- The semilinear action of a product `b * σ(g)` is the action of `g` followed by the semilinear
action of `b`. -/
theorem semilinearEndOfPoint_convMul_mapValue (b g : WithConv (H →ₐ[R] A)) (x : A ⊗[R] V) :
    semilinearEndOfPoint V σ (b * AlgHom.mapValue σ g) x =
      semilinearEndOfPoint V σ b (endOfPoint V g.ofConv x) := by
  have h := LinearMap.congr_fun (rTensor_comp_endOfPoint V σ g.ofConv) x
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] at h
  rw [semilinearEndOfPoint_convMul, semilinearEndOfPoint_apply, semilinearEndOfPoint_apply, h]
  simp

section ValueAlgebra

variable {A' : Type*} [CommSemiring A'] [Algebra R A'] {σ} {τ : A' →ₐ[R] A'}

/-- **Naturality of the semilinear action in the value algebra**: if `φ : A → A'` intertwines `σ`
and `τ`, then `φ ⊗ id` intertwines the semilinear actions of `b` and of its image under `φ`. -/
theorem rTensor_semilinearEndOfPoint (φ : A →ₐ[R] A') (hφ : τ.comp φ = φ.comp σ)
    (b : WithConv (H →ₐ[R] A)) (x : A ⊗[R] V) :
    φ.toLinearMap.rTensor V (semilinearEndOfPoint V σ b x) =
      semilinearEndOfPoint V τ (AlgHom.mapValue φ b) (φ.toLinearMap.rTensor V x) := by
  have h := LinearMap.congr_fun (rTensor_comp_endOfPoint V φ b.ofConv) (σ.toLinearMap.rTensor V x)
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] at h
  rw [semilinearEndOfPoint_apply, semilinearEndOfPoint_apply, h, AlgHom.mapValue_apply,
    ofConv_toConv, ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply,
    ← AlgHom.comp_toLinearMap, ← AlgHom.comp_toLinearMap, hφ]

/-- Let `A'` be an `A`-algebra and let `f : A' → A` be an `A`-linear map with `f ∘ τ = σ ∘ f`. Then
`f ⊗ id` intertwines the semilinear actions of the image of `b` in `A'` and of `b`. -/
theorem algebraTensorModule_rTensor_semilinearEndOfPoint [Algebra A A'] [IsScalarTower R A A']
    (f : A' →ₗ[A] A) (hf : ∀ a, f (τ a) = σ (f a)) (b : WithConv (H →ₐ[R] A)) (y : A' ⊗[R] V) :
    TensorProduct.AlgebraTensorModule.rTensor R V f
        (semilinearEndOfPoint V τ (AlgHom.mapValue (IsScalarTower.toAlgHom R A A') b) y) =
      semilinearEndOfPoint V σ b (TensorProduct.AlgebraTensorModule.rTensor R V f y) := by
  induction y with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v =>
    simp only [semilinearEndOfPoint_tmul, endOfPoint_tmul, AlgHom.mapValue_apply,
      TensorProduct.AlgebraTensorModule.rTensor_tmul]
    induction coact (R := R) (C := H) v with
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul w h => simp [hf, TensorProduct.smul_tmul', mul_comm, Algebra.algebraMap_eq_smul_one]

end ValueAlgebra

/-- On a comodule corestricted along a morphism `φ` of bialgebras, the semilinear action of `b` is
that of the pullback of `b` along `φ`. -/
@[simp]
theorem semilinearEndOfPoint_corestrict {K : Type*} [Semiring K] [Bialgebra R K] (φ : H →ₐc[R] K)
    (b : WithConv (K →ₐ[R] A)) :
    (letI : Comodule R K V := Corestrict φ.toCoalgHom
     semilinearEndOfPoint V σ b) = semilinearEndOfPoint V σ (BialgHom.mapDomain φ b) := by
  let : Comodule R K V := Corestrict φ.toCoalgHom
  ext x
  rw [semilinearEndOfPoint_apply, endOfPoint_corestrict, semilinearEndOfPoint_apply,
    BialgHom.mapDomain_apply, ofConv_toConv]

end Bialgebra

section Tensor

variable {R H A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [CommSemiring A]
  [Algebra R A] {V W : Type*} [AddCommMonoid V] [Module R V] [Comodule R H V] [AddCommMonoid W]
  [Module R W] [Comodule R H W] (σ : A →ₐ[R] A)

attribute [local instance] tensor

/-- The semilinear action of a point on the tensor product of two comodules is the tensor product of
its semilinear actions. -/
theorem semilinearEndOfPoint_tensor (b : WithConv (H →ₐ[R] A)) (x : A ⊗[R] V) (y : A ⊗[R] W) :
    (TensorProduct.AlgebraTensorModule.distribBaseChange R A V W).symm
        (semilinearEndOfPoint V σ b x ⊗ₜ[A] semilinearEndOfPoint W σ b y) =
      semilinearEndOfPoint (V ⊗[R] W) σ b
        ((TensorProduct.AlgebraTensorModule.distribBaseChange R A V W).symm (x ⊗ₜ[A] y)) := by
  induction x with
  | add x₁ x₂ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul, h₁, h₂]
  | tmul a v =>
    induction y with
    | add y₁ y₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
    | tmul c w =>
      rw [semilinearEndOfPoint_tmul, semilinearEndOfPoint_tmul, endOfPoint_tensor_tmul,
        TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul, semilinearEndOfPoint_tmul,
        map_mul]

/-- The inverse of the distribution of scalar extension over a tensor product intertwines the
tensor product of the semilinear actions of a point with its action on the tensor product. -/
theorem distribBaseChange_symm_map_semilinearEndOfPoint (b : WithConv (H →ₐ[R] A))
    (x : (A ⊗[R] V) ⊗[A] (A ⊗[R] W)) :
    (TensorProduct.AlgebraTensorModule.distribBaseChange R A V W).symm
        (TensorProduct.map (semilinearEndOfPoint V σ b) (semilinearEndOfPoint W σ b) x) =
      semilinearEndOfPoint (V ⊗[R] W) σ b
        ((TensorProduct.AlgebraTensorModule.distribBaseChange R A V W).symm x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => exact semilinearEndOfPoint_tensor σ b x y

end Tensor

section Trivial

variable {R H A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [CommSemiring A]
  [Algebra R A] (σ : A →ₐ[R] A)

attribute [local instance] trivial

/-- On the trivial comodule `R`, the semilinear action of a point is `σ`, through the identification
`A ⊗[R] R ≅ A`. -/
theorem rid_semilinearEndOfPoint_trivial (b : WithConv (H →ₐ[R] A)) (x : A ⊗[R] R) :
    TensorProduct.AlgebraTensorModule.rid R A A (semilinearEndOfPoint R σ b x) =
      σ (TensorProduct.AlgebraTensorModule.rid R A A x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a c =>
    rw [semilinearEndOfPoint_tmul, endOfPoint_trivial, LinearMap.id_apply,
      TensorProduct.AlgebraTensorModule.rid_tmul, TensorProduct.AlgebraTensorModule.rid_tmul,
      map_smul]

end Trivial

section HopfAlgebra

variable {R H A : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [CommSemiring A]
  [Algebra R A] {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R H V] (σ : A →ₐ[R] A)

/-- **Twisted conjugation.** The action of `g` intertwines the semilinear action of `b` with that of
the `σ`-conjugate `g * b * (σ ∘ g)⁻¹`. -/
theorem endOfPoint_semilinearEndOfPoint (g b : WithConv (H →ₐ[R] A)) (x : A ⊗[R] V) :
    endOfPoint V g.ofConv (semilinearEndOfPoint V σ b x) =
      semilinearEndOfPoint V σ (g * b * (AlgHom.mapValue σ g)⁻¹) (endOfPoint V g.ofConv x) := by
  rw [← semilinearEndOfPoint_convMul_mapValue, inv_mul_cancel_right, semilinearEndOfPoint_convMul]

/-- If `σ` is injective and `A ⊗[R] V` is flat over `A`, for instance if `A` is a field, the
semilinear action of a point of a Hopf algebra is injective. -/
theorem semilinearEndOfPoint_injective [Module.Flat A (A ⊗[R] V)] {σ : A →ₐ[R] A}
    (hσ : Function.Injective σ) (b : WithConv (H →ₐ[R] A)) :
    Function.Injective (semilinearEndOfPoint V σ b) := by
  have h : Function.LeftInverse (endOfPoint V b⁻¹.ofConv) (endOfPoint V b.ofConv) :=
    LinearMap.congr_fun (endOfPoint_inv_comp V b)
  refine Function.Injective.of_comp (f := endOfPoint V b⁻¹.ofConv) ?_
  convert AlgHom.rTensor_toLinearMap_injective (V := V) hσ using 1
  funext x
  rw [Function.comp_apply, semilinearEndOfPoint_apply, h]

/-- For an automorphism `σ` of `A`, the semilinear action of a point of a Hopf algebra is
bijective. -/
theorem semilinearEndOfPoint_bijective (σ : A ≃ₐ[R] A) (b : WithConv (H →ₐ[R] A)) :
    Function.Bijective (semilinearEndOfPoint V (σ : A →ₐ[R] A) b) := by
  have hb : Function.Bijective (endOfPoint V b.ofConv) :=
    Function.bijective_iff_has_inverse.mpr ⟨endOfPoint V b⁻¹.ofConv,
      LinearMap.congr_fun (endOfPoint_inv_comp V b),
      LinearMap.congr_fun (endOfPoint_comp_inv V b)⟩
  rw [funext (semilinearEndOfPoint_apply (V := V) (σ : A →ₐ[R] A) b)]
  exact hb.comp (σ.toLinearEquiv.rTensor V).bijective

end HopfAlgebra

/-- **Descent of stable subspaces.** Let `σ` have fixed field `E`, and let `W` be a subspace of
`L ⊗[E] V` which is stable under `b ∘ (σ ⊗ id)` and under the functionals on `H`. Then `W` is the
scalar extension of a subcomodule of `V`. -/
theorem exists_subcomodule_baseChange_eq_of_semilinearEndOfPoint_mem {E L H V : Type*} [Field E]
    [Field L] [Algebra E L] [Ring H] [HopfAlgebra E H] [AddCommGroup V] [Module E V]
    [Comodule E H V] {σ : L ≃ₐ[E] L} (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap E L))
    {b : WithConv (H →ₐ[E] L)} {W : Submodule L (L ⊗[E] V)}
    (hW : ∀ x ∈ W, semilinearEndOfPoint V (σ : L →ₐ[E] L) b x ∈ W)
    (hWf : ∀ q : WithConv (H →ₗ[E] E), ∀ x ∈ W,
      (convolutionAction (M := V) q).baseChange L x ∈ W) :
    ∃ N : Subcomodule E H V, N.carrier.baseChange L = W := by
  have hWσ (x) (hx : x ∈ W) : σ • x ∈ W := by
    have := endOfPoint_mem_of_forall_convolutionAction_mem L W hWf b⁻¹.ofConv (hW x hx)
    rwa [← semilinearEndOfPoint_convMul, inv_mul_cancel, semilinearEndOfPoint_convOne,
      ScalarAut.rTensor_toLinearMap_eq_smul] at this
  refine ⟨.ofSubmodule _ fun m hm ↦ Submodule.coact_mem_range_of_forall_coactComponent_mem _
    (fun q m hm ↦ ?_) hm, W.baseChange_comap_eq_of_forall_algEquiv_smul_mem hσ hWσ⟩
  simpa [coactComponent_apply] using hWf (toConv q) _ hm

/-- **The translates of an eigenvector.** Let `σ` have fixed field `E`, and let `x` be an
eigenvector of `b ∘ (σ ⊗ id)` in `L ⊗[E] V`. Then the span of the images of `x` under the
functionals on `H` is the scalar extension of a subcomodule of `V`. -/
theorem exists_subcomodule_baseChange_eq_span_convolutionAction {E L H V : Type*} [Field E]
    [Field L] [Algebra E L] [Ring H] [HopfAlgebra E H] [AddCommGroup V] [Module E V]
    [Comodule E H V] {σ : L ≃ₐ[E] L} (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap E L))
    {b : WithConv (H →ₐ[E] L)} {x : L ⊗[E] V} {c : L}
    (hx : semilinearEndOfPoint V (σ : L →ₐ[E] L) b x = c • x) :
    ∃ N : Subcomodule E H V, N.toSubmodule.baseChange L = Submodule.span L
      (Set.range fun q : WithConv (H →ₗ[E] E) ↦ (convolutionAction (M := V) q).baseChange L x) := by
  let W := Submodule.span L (Set.range fun q : WithConv (H →ₗ[E] E) ↦
    (convolutionAction (M := V) q).baseChange L x)
  have hWf (q : WithConv (H →ₗ[E] E)) :
      W ≤ W.comap ((convolutionAction (M := V) q).baseChange L) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, rfl⟩
    refine Submodule.subset_span ⟨q * p, ?_⟩
    simp only [map_mul, Module.End.mul_eq_comp, LinearMap.baseChange_comp, LinearMap.comp_apply]
  have hW (h : WithConv (H →ₐ[E] L)) {y} (hy : y ∈ W) : endOfPoint V h.ofConv y ∈ W :=
    endOfPoint_mem_of_forall_convolutionAction_mem L W (fun q _ hz ↦ hWf q hz) h.ofConv hy
  -- `σ` maps `x` to `b⁻¹ (c x)`, which is a combination of translates of `x`
  have hσx : (σ : L →ₐ[E] L).toLinearMap.rTensor V x ∈ W := by
    have := hW b⁻¹ (W.smul_mem c (Submodule.subset_span ⟨1, by simp⟩ : x ∈ W))
    rwa [← hx, ← semilinearEndOfPoint_convMul, inv_mul_cancel, semilinearEndOfPoint_convOne]
      at this
  have hWb : W ≤ W.comap (semilinearEndOfPoint V (σ : L →ₐ[E] L) b) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨q, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, semilinearEndOfPoint_apply,
      LinearMap.rTensor_baseChange]
    exact hW b (hWf q hσx)
  simpa only [Subcomodule.toSubmodule_carrier] using
    exists_subcomodule_baseChange_eq_of_semilinearEndOfPoint_mem (W := W) hσ (fun _ hy ↦ hWb hy)
      fun q _ hy ↦ hWf q hy

end Comodule

section ComoduleAlgebra

variable {R C B A : Type*} [CommSemiring R] [Semiring C] [Algebra R C] [Coalgebra R C]
  [Semiring B] [Algebra R B] [ρ : Comodule R C B] [CommSemiring A] [Algebra R A]

/-- The semilinear action `b ∘ (σ ⊗ id)` of a point on the scalar extension `A ⊗[R] B` of a comodule
algebra, as an `R`-algebra homomorphism. -/
noncomputable def IsRightComoduleAlgebra.semilinearEndOfPointAlgHom
    (h : IsRightComoduleAlgebra ρ) (σ : A →ₐ[R] A) (b : WithConv (C →ₐ[R] A)) :
    A ⊗[R] B →ₐ[R] A ⊗[R] B :=
  ((h.endOfPointAlgHom b.ofConv).restrictScalars R).comp (Algebra.TensorProduct.map σ (.id R B))

/-- The algebra homomorphism `h.semilinearEndOfPointAlgHom σ b` acts by `semilinearEndOfPoint`. -/
@[simp]
theorem IsRightComoduleAlgebra.semilinearEndOfPointAlgHom_apply (h : IsRightComoduleAlgebra ρ)
    (σ : A →ₐ[R] A) (b : WithConv (C →ₐ[R] A)) (x : A ⊗[R] B) :
    h.semilinearEndOfPointAlgHom σ b x = Comodule.semilinearEndOfPoint B σ b x := by
  rw [Comodule.semilinearEndOfPoint_apply, AlgHom.rTensor_toLinearMap_apply]
  exact h.endOfPointAlgHom_apply b.ofConv _

/-- The semilinear action of a point on the scalar extension of a comodule algebra is `σ` on
scalars. -/
theorem IsRightComoduleAlgebra.semilinearEndOfPoint_algebraMap (h : IsRightComoduleAlgebra ρ)
    (σ : A →ₐ[R] A) (b : WithConv (C →ₐ[R] A)) (a : A) :
    Comodule.semilinearEndOfPoint B σ b (algebraMap A (A ⊗[R] B) a) =
      algebraMap A (A ⊗[R] B) (σ a) := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
    Comodule.semilinearEndOfPoint_tmul, ← h.endOfPointAlgHom_apply]
  exact (h.endOfPointAlgHom b.ofConv).commutes (σ a)

/-- The semilinear action of a point on the scalar extension of a comodule algebra fixes the
unit. -/
theorem IsRightComoduleAlgebra.semilinearEndOfPoint_one (h : IsRightComoduleAlgebra ρ)
    (σ : A →ₐ[R] A) (b : WithConv (C →ₐ[R] A)) : Comodule.semilinearEndOfPoint B σ b 1 = 1 := by
  rw [← h.semilinearEndOfPointAlgHom_apply, map_one]

/-- The semilinear action of a point on the scalar extension of a comodule algebra is
multiplicative. -/
theorem IsRightComoduleAlgebra.semilinearEndOfPoint_mul (h : IsRightComoduleAlgebra ρ)
    (σ : A →ₐ[R] A) (b : WithConv (C →ₐ[R] A)) (x y : A ⊗[R] B) :
    Comodule.semilinearEndOfPoint B σ b (x * y) =
      Comodule.semilinearEndOfPoint B σ b x * Comodule.semilinearEndOfPoint B σ b y := by
  simp only [← h.semilinearEndOfPointAlgHom_apply, map_mul]

end ComoduleAlgebra

end TauCeti

/-- A morphism of bialgebras intertwines the semilinear actions of a point on the regular comodules,
with the point pulled back along the morphism on the source. -/
theorem BialgHom.baseChange_semilinearEndOfPoint_regular {R H K A : Type*} [CommSemiring R]
    [Semiring H] [Semiring K] [Bialgebra R H] [Bialgebra R K] [CommSemiring A] [Algebra R A]
    (f : H →ₐc[R] K) (σ : A →ₐ[R] A) (b : WithConv (K →ₐ[R] A)) (x : A ⊗[R] H) :
    f.toLinearMap.baseChange A
        (TauCeti.Comodule.semilinearEndOfPoint H σ (BialgHom.mapDomain f b) x) =
      TauCeti.Comodule.semilinearEndOfPoint K σ b (f.toLinearMap.baseChange A x) := by
  have h := LinearMap.congr_fun
    (f.baseChange_comp_endOfPoint_regular b.ofConv) (σ.toLinearMap.rTensor H x)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.rTensor_baseChange] at h
  rw [TauCeti.Comodule.semilinearEndOfPoint_apply, TauCeti.Comodule.semilinearEndOfPoint_apply,
    BialgHom.mapDomain_apply, ofConv_toConv]
  exact h
