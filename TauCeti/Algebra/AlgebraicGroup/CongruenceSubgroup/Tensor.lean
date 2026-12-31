/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Semidirect
public import TauCeti.RingTheory.Ideal.TensorProduct.Inclusion

/-!
# The kernel of a reduction as a tensor product with the Lie algebra

Let `G = Spec H` be an affine group over a commutative ring `k` whose cotangent space at the
identity is finite projective, and let `𝔤` be its Lie algebra. Let `I` be an ideal of square zero in
a `k`-algebra `R`. The kernel of `G(R) → G(R ⧸ I)` is the congruence subgroup of `I`, and it is
isomorphic to the additive group `I ⊗[k] 𝔤`.

Let `ψ : A → R ⧸ I` be a homomorphism of `k`-algebras. Since `I` has square zero, it is a module
over `R ⧸ I`, and so over `A`. Then `I ⊗[k] 𝔤` is `I ⊗[A] (A ⊗[k] 𝔤)`, a tensor product with the Lie
algebra over `A`. Let `x` be a point of `G` over `A` and `g` a point over `R` with the same image
over `R ⧸ I`. Then conjugation by `g` on the kernel is the adjoint action of `x` on `A ⊗[k] 𝔤`. This
file proves this for the semidirect product of `G` with a group `Θ` of automorphisms.

So the kernel depends only on objects over `A`. In a deformation problem `A` is the ring that
corepresents the functor, and `R` runs through all square-zero extensions.

The module structure of `A` on `I` is a variable. The hypothesis that it comes from `ψ` is that
`a • n = r * n` for each `r : R` that lifts `ψ a`. It implies that `I` has square zero. The map
`Ideal.tensorInclusion` from `I ⊗[A] (A ⊗[k] 𝔤)` to `R ⊗[k] 𝔤` compares the two sides.

## Main definitions

* `TauCeti.HopfAlgebra.tensorEquivCongruenceSubgroup`: the isomorphism of `I ⊗[A] (A ⊗[k] 𝔤)` with
  the congruence subgroup of `I`.

## Main results

* `TauCeti.HopfAlgebra.congruenceTangentVector_tensorEquivCongruenceSubgroup`: the tangent vector
  of the point that corresponds to `z` is the image of `z` in `R ⊗[k] 𝔤`.
* `TauCeti.HopfAlgebra.coe_tensorEquivCongruenceSubgroup_semidirectAdjoint`: the adjoint action over
  `A` corresponds to conjugation over `R`.
-/

public section

open CategoryTheory Derivation TensorProduct WithConv

noncomputable section

namespace TauCeti.HopfAlgebra

open TauCeti.Bialgebra TauCeti.CommHopfAlgCat

section Equiv

variable {k H R A : Type*} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H] [CommRing R]
  [Algebra k R] [CommRing A] [Algebra k A] {I : Ideal R} (hI : I * I ≤ ⊥)
  [Module.Finite k (CotangentSpace k H)] [Module.Projective k (CotangentSpace k H)]
  [Module A I] [IsScalarTower k A I]

local notation "𝔤" => Module.Dual k (CotangentSpace k H)

variable (A) in
/-- **The kernel of a reduction as a tensor product with the Lie algebra.** For an ideal `I` of `R`
of square zero that is a module over the `k`-algebra `A`, the group `I ⊗[A] (A ⊗[k] 𝔤)`, written
multiplicatively, is isomorphic to the kernel of `G(R) → G(R ⧸ I)`. -/
def tensorEquivCongruenceSubgroup :
    Multiplicative (I ⊗[A] (A ⊗[k] 𝔤)) ≃* congruenceSubgroup k H I :=
  (((AlgebraTensorModule.cancelBaseChange k A A I 𝔤).restrictScalars k ≪≫ₗ
    TensorProduct.comm k I 𝔤 ≪≫ₗ
      dualTensorHomEquiv k (CotangentSpace k H) I).toAddEquiv.toMultiplicative).trans
    (congruenceSubgroupEquivCotangentHom k H hI).symm

/-- The point that corresponds to `z` is given by the linear map from the cotangent space at the
identity to `I` that is the image of `z` under `I ⊗[A] (A ⊗[k] 𝔤) ≃ I ⊗[k] 𝔤 ≃ 𝔤 ⊗[k] I`. -/
@[simp]
theorem congruenceSubgroupEquivCotangentHom_tensorEquivCongruenceSubgroup
    (z : I ⊗[A] (A ⊗[k] 𝔤)) :
    congruenceSubgroupEquivCotangentHom k H hI (tensorEquivCongruenceSubgroup A hI (.ofAdd z)) =
      .ofAdd (dualTensorHom k (CotangentSpace k H) I (TensorProduct.comm k I 𝔤
        (AlgebraTensorModule.cancelBaseChange k A A I 𝔤 z))) := by
  simp [tensorEquivCongruenceSubgroup, ← toLinearMap_dualTensorHomEquiv]

/-- The point that corresponds to `n ⊗ (a ⊗ ξ)` is given by the linear map `v ↦ ξ v • a • n` from
the cotangent space at the identity to `I`. -/
theorem congruenceSubgroupEquivCotangentHom_tensorEquivCongruenceSubgroup_tmul_tmul (n : I) (a : A)
    (ξ : 𝔤) (v : CotangentSpace k H) :
    (congruenceSubgroupEquivCotangentHom k H hI
      (tensorEquivCongruenceSubgroup A hI (.ofAdd (n ⊗ₜ (a ⊗ₜ ξ))))).toAdd v = ξ v • a • n := by
  simp

/-- The tangent vector over `R` of the point that corresponds to `z` is the image of `z` in
`R ⊗[k] 𝔤`. -/
@[simp]
theorem congruenceTangentVector_tensorEquivCongruenceSubgroup (z : I ⊗[A] (A ⊗[k] 𝔤)) :
    congruenceTangentVector hI (tensorEquivCongruenceSubgroup A hI (.ofAdd z)) =
      tangentScalarExtensionEquiv (I.tensorInclusion k A 𝔤 z) := by
  simp only [congruenceTangentVector_def, tangentScalarExtensionEquiv_eq_dualTensorHom,
    congruenceSubgroupEquivCotangentHom_tensorEquivCongruenceSubgroup, toAdd_ofAdd,
    Ideal.tensorInclusion_apply, ← LinearMap.lTensor_comm]
  exact congrArg _ (LinearMap.congr_fun
    (dualTensorHom_comp_lTensor (I.subtype.restrictScalars k)) _).symm

end Equiv

section Action

universe u v

attribute [local instance] adjointComodule

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{v} k} {R A Θ : Type*} [CommRing R]
  [Algebra k R] [CommRing A] [Algebra k A] [Group Θ] {I : Ideal R} (hI : I * I ≤ ⊥)
  [Module.Finite k (CotangentSpace k H)] [Module.Projective k (CotangentSpace k H)]
  [Module A I] [IsScalarTower k A I] {ψ : A →ₐ[k] R ⧸ I}
  (hψ : ∀ (a : A) (r : R) (n : I), Ideal.Quotient.mk I r = ψ a → ((a • n : I) : R) = r * n)

local notation "𝔤" => Module.Dual k (CotangentSpace k H)

include hψ in
/-- If the points `x` over `A` and `g` over `R` have the same image over `R ⧸ I`, then
`tensorInclusion` is equivariant for the adjoint actions of `x` and `g`. -/
theorem tensorInclusion_lTensor_semidirectAdjoint (ρ : Θ →* Aut H)
    (x : WithConv (H →ₐ[k] A) ⋊[pointsAction ρ A] Θ) {g : WithConv (H →ₐ[k] R)}
    (hg : AlgHom.mapValue (Ideal.Quotient.mkₐ k I) g = AlgHom.mapValue ψ x.left)
    (z : I ⊗[A] (A ⊗[k] 𝔤)) :
    I.tensorInclusion k A 𝔤 ((semidirectAdjoint ρ A x).lTensor I z) =
      semidirectAdjoint ρ R ⟨g, x.right⟩ (I.tensorInclusion k A 𝔤 z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul n y =>
    obtain ⟨w, hw⟩ := LinearMap.rTensor_surjective 𝔤
      (g := (Ideal.Quotient.mkₐ k I).toLinearMap) (Ideal.Quotient.mkₐ_surjective k I)
      (ψ.toLinearMap.rTensor 𝔤 y)
    rw [Ideal.tensorInclusion_tmul hψ n hw, LinearMap.lTensor_tmul, _root_.map_smul]
    refine Ideal.tensorInclusion_tmul hψ n ?_
    rw [AlgHom.rTensor_semidirectAdjoint, AlgHom.rTensor_semidirectAdjoint, hw, hg]

include hψ in
/-- **The adjoint action over `A` is conjugation over `R`.** Let `(x, θ)` be an element of the
semidirect product of `G(A)` by a group `Θ` of automorphisms of `G`, and let `g` be a point over `R`
with the same image over `R ⧸ I` as `x`. If `z` corresponds to the point `y` of the kernel of
`G(R) → G(R ⧸ I)`, then the image of `z` under the adjoint action of `(x, θ)` corresponds to
`g * (θ • y) * g⁻¹`. -/
theorem coe_tensorEquivCongruenceSubgroup_semidirectAdjoint (ρ : Θ →* Aut H)
    (x : WithConv (H →ₐ[k] A) ⋊[pointsAction ρ A] Θ) {g : WithConv (H →ₐ[k] R)}
    (hg : AlgHom.mapValue (Ideal.Quotient.mkₐ k I) g = AlgHom.mapValue ψ x.left)
    (z : I ⊗[A] (A ⊗[k] 𝔤)) :
    (tensorEquivCongruenceSubgroup A hI (.ofAdd ((semidirectAdjoint ρ A x).lTensor I z))).val =
      g * pointsAction ρ R x.right (tensorEquivCongruenceSubgroup A hI (.ofAdd z)).val * g⁻¹ := by
  rw [pointsAction_apply, ← coe_congruenceSubgroupMapOfCotangent_cotangentSpaceMap hI,
    ← MulAut.conjNormal_apply]
  -- Both sides are points of the kernel, so it is enough to compare their tangent vectors.
  refine congrArg Subtype.val (congruenceTangentVector_injective hI ?_)
  have had (w : R ⊗[k] 𝔤) : adDerivation R (pointInCounitAlgebra R g)
      (tangentScalarExtensionEquiv w) =
        tangentScalarExtensionEquiv (Comodule.endOfPoint 𝔤 g.ofConv w) := by
    rw [← tangentScalarExtensionEquiv_adjointComodule_endOfPoint (CommAlgCat.of k R)]
  simp only [congruenceTangentVector_conjNormal,
    congruenceTangentVector_congruenceSubgroupMapOfCotangent,
    congruenceTangentVector_tensorEquivCongruenceSubgroup,
    tensorInclusion_lTensor_semidirectAdjoint hψ ρ x hg, semidirectAdjoint_apply,
    tangentAction_apply, dualCotangentMap_eq_dualMap, had,
    ← LinearMap.tangentScalarExtensionEquiv_baseChange_dualMap]

end Action

end TauCeti.HopfAlgebra
