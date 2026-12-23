/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Comul
public import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# Duals of finite projective comodules

For a finite projective right comodule `M` over a Hopf algebra `H`, this file constructs the
right-comodule structure on the linear dual `Module.Dual R M`. Its coaction is characterized
basis-freely by

```text
Σ φ₀(m) φ₁ = S(c(φ, m)),
```

where `c(φ, m)` is the matrix coefficient and `S` is the antipode. The canonical equivalence
`dualTensorHomEquiv` turns this equation into a definition without requiring a basis or any
finiteness condition on `H`.

## Main declarations

* `TauCeti.Comodule.dualCoact`: the coaction map on the linear dual.
* `TauCeti.Comodule.dualTensorHom_dualCoact`: its characteristic linear-map equation.
* `TauCeti.Comodule.dualCoact_eq_sum`: the dual coaction written in a basis.
* `TauCeti.Comodule.dual`: the explicit, non-global dual comodule structure.
* `LinearMap.coactComponent_dual`: contracting the dual coaction against a functional `f` on `H` is
  the transpose of contracting the coaction of `M` against `f ∘ S`.
* `TauCeti.Comodule.Hom.dualMap`: the transpose of a comodule morphism, as a morphism of the
  dual comodules.

## References

This is the standard finite-projective dual-comodule construction; see Sweedler,
*Hopf Algebras*, Chapter 2.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

universe u v w

variable {R : Type u} {H : Type v} {M : Type w}
variable [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable [AddCommMonoid M] [Module R M] [Comodule R H M]
variable [Module.Finite R M] [Module.Projective R M]

noncomputable section

/-- The basis-free coaction map on the linear dual of a finite projective right comodule.

Under `dualTensorHomEquiv`, the tensor `dualCoact φ` corresponds to the linear map
`m ↦ S(c(φ, m))`. -/
def dualCoact : Module.Dual R M →ₗ[R] Module.Dual R M ⊗[R] H :=
  (dualTensorHomEquiv R M H).symm.toLinearMap ∘ₗ
    (LinearMap.compRight R (HopfAlgebra.antipode R (A := H)) ∘ₗ
      matrixCoefficientBilinear (R := R) (C := H) (M := M))

/-- The characteristic equation for the dual coaction, as an equality of linear maps in the
vector argument. -/
@[simp]
theorem dualTensorHom_dualCoact (φ : Module.Dual R M) :
    dualTensorHom R M H (dualCoact (R := R) (H := H) (M := M) φ) =
      (HopfAlgebra.antipode R (A := H)).comp
        (matrixCoefficientBilinear (R := R) (C := H) (M := M) φ) := by
  ext m
  simp [dualCoact]

/-- Pointwise characteristic equation for the dual coaction:
`Σ φ₀(m) φ₁ = S(c(φ, m))`. -/
theorem dualTensorHom_dualCoact_apply (φ : Module.Dual R M) (m : M) :
    dualTensorHom R M H (dualCoact (R := R) (H := H) (M := M) φ) m =
      HopfAlgebra.antipode R
        (matrixCoefficient (R := R) (C := H) φ m) := by
  rw [dualTensorHom_dualCoact]
  simp only [LinearMap.comp_apply, matrixCoefficientBilinear_apply_apply]

/-- Pushing the coefficient leg of the dual coaction along a linear map `f` and contracting
against a vector `m` gives `f (S(c(φ, m)))`. -/
theorem dualTensorHom_lTensor_dualCoact_apply {N : Type*} [AddCommMonoid N] [Module R N]
    (f : H →ₗ[R] N) (φ : Module.Dual R M) (m : M) :
    dualTensorHom R M N
        (f.lTensor (Module.Dual R M) (dualCoact (R := R) (H := H) (M := M) φ)) m =
      f (HopfAlgebra.antipode R (matrixCoefficient (R := R) (C := H) φ m)) := by
  have h := LinearMap.congr_fun (dualTensorHom_comp_lTensor (M := M) f)
    (dualCoact (R := R) (H := H) (M := M) φ)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [h, LinearMap.compRight_apply, LinearMap.comp_apply, dualTensorHom_dualCoact_apply]

/-- The dual coaction written in a basis: the coefficient of `b*ⱼ` is the antipode of the
matrix coefficient `c(φ, b j)`. -/
theorem dualCoact_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M)
    (φ : Module.Dual R M) :
    dualCoact (R := R) (H := H) (M := M) φ =
      ∑ j, b.dualBasis j ⊗ₜ[R] HopfAlgebra.antipode R (matrixCoefficient (C := H) φ (b j)) := by
  apply (dualTensorHomEquivOfBasis (N := H) b).injective
  rw [dualTensorHomEquivOfBasis_apply, dualTensorHomEquivOfBasis_apply]
  refine b.ext fun l ↦ ?_
  rw [dualTensorHom_dualCoact_apply, map_sum, LinearMap.sum_apply]
  simp [dualTensorHom_apply, Finsupp.single_apply]

/-- Applying the counit to the coefficient leg of the dual coaction recovers the original
functional. -/
theorem dualCoact_counit : (Coalgebra.counit (R := R) (A := H)).lTensor (Module.Dual R M) ∘ₗ
        dualCoact (R := R) (H := H) (M := M) =
      (TensorProduct.mk R (Module.Dual R M) R).flip 1 := by
  ext φ
  apply (dualTensorHom_bijective (R := R) (M := M) (N := R)).1
  ext m
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
  rw [dualTensorHom_lTensor_dualCoact_apply]
  simp

/-- Contracting after coacting the dual leg can be expressed by coacting the vector leg,
applying the contraction and antipode, and swapping the two Hopf-algebra factors. This is the
basis-free tensor identity underlying coassociativity of `dualCoact`. -/
private theorem dualTensorHom_assoc_dualCoact_rTensor (x : Module.Dual R M ⊗[R] H) (m : M) :
    dualTensorHom R M (H ⊗[R] H)
        (TensorProduct.assoc R (Module.Dual R M) H H
          ((dualCoact (R := R) (H := H) (M := M)).rTensor H x)) m =
      TensorProduct.comm R H H
        (TensorProduct.map (dualTensorHom R M H x) (HopfAlgebra.antipode R)
          (coact (R := R) (C := H) (M := M) m)) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
      simpa only [map_add, TensorProduct.map_add_left, LinearMap.add_apply]
        using congrArg₂ (· + ·) hx hy
  | tmul φ h =>
      have hleft (y : Module.Dual R M ⊗[R] H) :
          dualTensorHom R M (H ⊗[R] H)
              (TensorProduct.assoc R (Module.Dual R M) H H (y ⊗ₜ[R] h)) m =
            dualTensorHom R M H y m ⊗ₜ[R] h := by
        calc
          _ = (rTensorHomEquivHomRTensor R M H H
              (dualTensorHom R M H y ⊗ₜ[R] h)) m := by
            simp [rTensorHomEquivHomRTensor, dualTensorHomEquiv]
          _ = _ := by
            rw [rTensorHomEquivHomRTensor_apply]
            exact TensorProduct.rTensorHomToHomRTensor_apply
              (dualTensorHom R M H y) h m
      rw [LinearMap.rTensor_tmul, hleft, dualTensorHom_dualCoact_apply]
      rw [matrixCoefficient_def]
      generalize coact (R := R) (C := H) (M := M) m = z
      induction z using TensorProduct.inductionOn with
      | add x y hx hy =>
          simpa only [map_add, TensorProduct.add_tmul]
            using congrArg₂ (· + ·) hx hy
      | tmul n a =>
          simp [TensorProduct.smul_tmul']

/-- The dual coaction is coassociative. -/
theorem dualCoact_coassoc :
    TensorProduct.assoc R (Module.Dual R M) H H ∘ₗ
        (dualCoact (R := R) (H := H) (M := M)).rTensor H ∘ₗ
          dualCoact (R := R) (H := H) (M := M) =
      (Coalgebra.comul (R := R) (A := H)).lTensor (Module.Dual R M) ∘ₗ
        dualCoact (R := R) (H := H) (M := M) := by
  ext φ
  apply (dualTensorHom_bijective (R := R) (M := M) (N := H ⊗[R] H)).1
  ext m
  simp only [LinearMap.comp_apply]
  calc
    _ = TensorProduct.comm R H H
        (TensorProduct.map
          (dualTensorHom R M H (dualCoact (R := R) (H := H) (M := M) φ))
          (HopfAlgebra.antipode R)
          (coact (R := R) (C := H) (M := M) m)) :=
      dualTensorHom_assoc_dualCoact_rTensor
        (dualCoact (R := R) (H := H) (M := M) φ) m
    _ = _ := by
      rw [dualTensorHom_lTensor_dualCoact_apply, dualTensorHom_dualCoact,
        TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply, comul_matrixCoefficient,
        TensorProduct.map_comm, TensorProduct.map_map]
      rfl

variable (R H M) in
/-- The right-comodule structure on the linear dual of a finite projective right comodule.

This is deliberately not a global instance: a module can carry multiple coactions. Downstream
code should select it explicitly, typically as a local instance. -/
@[instance_reducible]
noncomputable def dual : Comodule R H (Module.Dual R M) where
  coact := dualCoact (R := R) (H := H) (M := M)
  coassoc := dualCoact_coassoc (R := R) (H := H) (M := M)
  lTensor_counit_comp_coact := dualCoact_counit (R := R) (H := H) (M := M)

attribute [local instance] dual

/-- The coaction of the explicit dual-comodule structure is `dualCoact`. -/
@[simp]
theorem dual_coact :
    coact (R := R) (C := H) (M := Module.Dual R M) =
      dualCoact (R := R) (H := H) (M := M) := (rfl)

/-- **Contractions of the dual coaction are transposes.** Let `M` be a finite projective comodule
over a Hopf algebra with antipode `S`. The component of the dual coaction selected by a functional
`f` on the Hopf algebra is the transpose of the component of the coaction of `M` selected by
`f ∘ S`.

The `simp` lemma is the evaluated form `LinearMap.coactComponent_dual_apply`. As a `simp` lemma,
this equality of maps would rewrite a component before `Comodule.Hom.map_coactComponent` applies. -/
theorem _root_.LinearMap.coactComponent_dual (f : H →ₗ[R] R) :
    coactComponent (M := Module.Dual R M) f =
      (coactComponent (M := M) (f ∘ₗ HopfAlgebra.antipode R)).dualMap := by
  ext φ m
  rw [LinearMap.dualMap_apply, ← LinearMap.apply_matrixCoefficient, LinearMap.comp_apply,
    ← dualTensorHom_dualCoact_apply, coactComponent_apply, dual_coact]
  induction dualCoact (H := H) φ with
  | tmul ψ h => simp [mul_comm]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- The component of the dual coaction selected by `f`, evaluated at a functional `φ` and a vector
`m`, is `φ` of the component of `m` selected by `f ∘ S`. -/
@[simp]
theorem _root_.LinearMap.coactComponent_dual_apply (f : H →ₗ[R] R) (φ : Module.Dual R M) (m : M) :
    coactComponent f φ m = φ (coactComponent (f ∘ₗ HopfAlgebra.antipode R) m) := by
  rw [f.coactComponent_dual, LinearMap.dualMap_apply]

section Hom

variable {N : Type*} [AddCommMonoid N] [Module R N] [Comodule R H N]
variable [Module.Finite R N] [Module.Projective R N]

/-- The transpose of a morphism `f : M → N` of finite projective comodules, as a morphism
`Nᵛ → Mᵛ` of the dual comodules. -/
def Hom.dualMap (f : Hom R H M N) : Hom R H (Module.Dual R N) (Module.Dual R M) where
  toLinearMap := f.toLinearMap.dualMap
  map_coact := by
    ext ψ
    apply (dualTensorHom_bijective (R := R) (M := M) (N := H)).1
    ext m
    have h := LinearMap.congr_fun
      (LinearMap.congr_fun (dualTensorHom_comp_rTensor_dualMap (P := H) f.toLinearMap)
        (dualCoact (R := R) (H := H) (M := N) ψ)) m
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lcomp_apply,
      dualTensorHom_dualCoact_apply, LinearMap.rTensor_def] at h
    rw [LinearMap.comp_apply, LinearMap.comp_apply, dual_coact, dual_coact, h,
      dualTensorHom_dualCoact_apply, Hom.coe_toLinearMap, matrixCoefficient_map,
      LinearMap.dualMap_apply']

/-- The linear map underlying the transpose of a comodule morphism is the transpose of its
underlying linear map. -/
@[simp]
theorem Hom.dualMap_toLinearMap (f : Hom R H M N) :
    f.dualMap.toLinearMap = f.toLinearMap.dualMap := (rfl)

/-- The transpose of a comodule morphism precomposes functionals with it. -/
@[simp]
theorem Hom.dualMap_apply (f : Hom R H M N) (ψ : Module.Dual R N) :
    f.dualMap ψ = ψ ∘ₗ f.toLinearMap := (rfl)

variable (R H M) in
/-- The transpose of the identity morphism is the identity morphism of the dual comodule. -/
theorem Hom.dualMap_id : (Hom.id R H M).dualMap = Hom.id R H (Module.Dual R M) :=
  Hom.ext fun _ ↦ rfl

/-- Transposition reverses composition of comodule morphisms. -/
theorem Hom.dualMap_comp {P : Type*} [AddCommMonoid P] [Module R P] [Comodule R H P]
    [Module.Finite R P] [Module.Projective R P] (g : Hom R H N P) (f : Hom R H M N) :
    (g.comp f).dualMap = f.dualMap.comp g.dualMap :=
  Hom.ext fun _ ↦ rfl

end Hom

end

end TauCeti.Comodule
