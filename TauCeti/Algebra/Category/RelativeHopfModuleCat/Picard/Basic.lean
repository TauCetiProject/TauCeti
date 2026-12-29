/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.Algebra.Category.RelativeHopfModuleCat.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Skeleton
import TauCeti.Algebra.Coalgebra.Comodule.Transport
import TauCeti.Algebra.Module.LinearMap.End

/-!
# The equivariant Picard group of a comodule algebra

Let `H` be a commutative bialgebra over `R`, and let `A` be a commutative `H`-comodule algebra. The
*equivariant Picard group* `TauCeti.EquivariantPic R H A` is the group of isomorphism classes of
invertible objects in the monoidal category of relative Hopf modules.

If `H` is a commutative Hopf algebra over a commutative ring `R`, then `G = Spec H` is an affine
group scheme that acts on `X = Spec A`, and these objects are the invertible `G`-equivariant
quasi-coherent modules on `X`. For a general bialgebra, the group contains only the classes of the
modules that have an equivariant tensor inverse. An equivariant module with an invertible underlying
`A`-module does not need to have one.

A group-like element `χ` of `H` twists a relative Hopf module `N`: the new coaction is
`n ↦ ∑ n₀ ⊗ n₁ χ`. In the twist of `A`, the generator `1` has weight `χ`. For a graded ring, where
`χ = t ^ d`, this twist is `A(-d)`. If `H` is a Hopf algebra, `χ` is a character of `G`. Let `O(χ)`
be the trivial line bundle on which `G` acts through `χ`. The twist of `A` by `χ` is the module of
sections of `O(χ⁻¹)`, so its class is the inverse of the class of `O(χ)`. This class is trivial in
`Pic A`, but in the equivariant Picard group it is trivial if and only if a unit `a` of `A`
satisfies `coact a = a ⊗ χ`.

## Main definitions

* `TauCeti.EquivariantPic R H A`: the equivariant Picard group. The class of an object with a tensor
  inverse is `CategoryTheory.Skeleton.unitOfTensorIso`.
* `TauCeti.EquivariantPic.toPic`: the homomorphism to `Pic A` that forgets the coaction.
* `TauCeti.RelativeHopfModuleCat.twist`: the twist of a relative Hopf module by a group-like
  element. For this definition, `H` and `A` need not be commutative.
* `TauCeti.EquivariantPic.ofGroupLike`: for a Hopf algebra `H`, the homomorphism that sends a
  group-like element `χ` to the class of the twist of `A` by `χ`.

## Main results

* `TauCeti.RelativeHopfModuleCat.nonempty_twist_tensorUnit_iso_iff_exists`: the twist of `A` by `χ`
  is isomorphic to a relative Hopf module `X` if and only if `X` is free on a generator of
  weight `χ`.
* `TauCeti.RelativeHopfModuleCat.nonempty_twist_tensorUnit_iso_iff`: the twist of `A` by `χ` is
  isomorphic to `A` if and only if `χ` is the weight of a unit of `A`.
* `TauCeti.EquivariantPic.toPic_ofGroupLike`: for a Hopf algebra `H`, the class of the twist of `A`
  by `χ` is trivial in `Pic A`.
* `TauCeti.EquivariantPic.ofGroupLike_eq_one_iff`: for a Hopf algebra `H`, this class is trivial in
  the equivariant Picard group if and only if `χ` is the weight of a unit of `A`.
* `TauCeti.EquivariantPic.ofGroupLike_eq_unitOfTensorIso_iff`: for a Hopf algebra `H`, this class
  is the class of `X` if and only if `X` is free on a generator of weight `χ`.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, 3rd ed., Springer, 1994,
  Chapter 1, §3.
* The definition as the units of the skeleton of a monoidal category follows `CommRing.Pic` in
  `Mathlib.RingTheory.PicardGroup`.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe w u v t

namespace TauCeti

open Comodule (coact)

variable {R : Type u} {H : Type v} [CommSemiring R]

namespace RelativeHopfModuleCat

section Twist

variable {A : Type t} [Semiring H] [Bialgebra R H] [Ring A] [Algebra R A] [ComoduleAlgebra R H A]

/-! ### The twist by a group-like element -/

variable (N M : RelativeHopfModuleCat.{w} R H A)

-- The diagonal coaction is not a global instance; see `TauCeti.Comodule.tensor`.
attribute [local instance] Comodule.tensor in
/-- The comodule `N` with the coaction `n ↦ ∑ n₀ ⊗ n₁ χ`: the diagonal coaction on `N ⊗[R] R`, where
`R` has weight `χ`. -/
@[instance_reducible]
private noncomputable def twistComodule (χ : GroupLike R H) : Comodule R H N :=
  letI : Comodule R H R := Comodule.groupLike χ
  Comodule.Transport ((TensorProduct.AlgebraTensorModule.rid R A N).restrictScalars R)

/-- The twisted coaction makes `N` a relative Hopf module. -/
private theorem isRelativeHopfModule_twistComodule (χ : GroupLike R H) :
    @IsRelativeHopfModule R H A N _ _ _ _ _ _ _ _ _ _ (twistComodule N χ) := by
  let _ : Comodule R H R := Comodule.groupLike χ
  let _ : Comodule R H (N ⊗[R] R) := Comodule.tensor R H N R
  have := IsRelativeHopfModule.tensor R H A N R
  let _ : Comodule R H N := twistComodule N χ
  let e := TensorProduct.AlgebraTensorModule.rid R A N
  -- `twistComodule N χ` is the transport of the diagonal coaction along `e`.
  exact .of_surjective e.toLinearMap e.surjective fun x ↦
    (Comodule.transport_coact_apply (e.restrictScalars R) (e x)).trans <|
      congrArg (fun y ↦ (e.toLinearMap.restrictScalars R).rTensor H (coact y))
        (e.symm_apply_apply x)

/-- The twisted coaction is `n ↦ ∑ n₀ ⊗ n₁ χ`. -/
private theorem twistComodule_coact_apply (χ : GroupLike R H) (n : N) :
    (twistComodule N χ).coact n = (LinearMap.mulRight R χ.val).lTensor N (coact n) := by
  let _ : Comodule R H R := Comodule.groupLike χ
  let _ := Comodule.tensor R H N R
  have h (x : N ⊗[R] H) :
      TensorProduct.map
        ((TensorProduct.AlgebraTensorModule.rid R A N).restrictScalars R).toLinearMap LinearMap.id
        (Comodule.tensorCombine (x ⊗ₜ[R] ((1 : R) ⊗ₜ[R] χ.val))) =
      (LinearMap.mulRight R χ.val).lTensor N x := by
    induction x with
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul n k => simp
  refine (Comodule.transport_coact_apply
    ((TensorProduct.AlgebraTensorModule.rid R A N).restrictScalars R) n).trans ?_
  -- The equivalence sends `n` to `n ⊗ 1`, and the coaction there is the diagonal one.
  refine (congrArg _ ((Comodule.tensorCoact_tmul n (1 : R)).trans ?_)).trans (h (coact n))
  rw [Comodule.groupLike_coact_apply]

/-- The twist of a relative Hopf module `N` by a group-like element `χ` of `H`: the `A`-module `N`
with the coaction `n ↦ ∑ n₀ ⊗ n₁ χ`. The twist of `A` is the free module with a generator of weight
`χ`. -/
noncomputable def twist (χ : GroupLike R H) : RelativeHopfModuleCat.{w} R H A where
  carrier := N
  comodule := twistComodule N χ
  isRelativeHopfModule := isRelativeHopfModule_twistComodule N χ

/-- The underlying module of the twist of `N` is `N`. -/
noncomputable def twistEquiv (χ : GroupLike R H) : N ≃ₗ[A] twist N χ :=
  .refl A N

/-- The coaction on the twist is `n ↦ ∑ n₀ ⊗ n₁ χ`. -/
@[simp↓]
theorem coact_twistEquiv (χ : GroupLike R H) (n : N) :
    coact (R := R) (C := H) (twistEquiv N χ n) =
      ((twistEquiv N χ).toLinearMap.restrictScalars R).rTensor H
        ((LinearMap.mulRight R χ.val).lTensor N (coact n)) :=
  -- `twistEquiv N χ` is the identity of `N`.
  (twistComodule_coact_apply N χ n).trans (LinearMap.rTensor_id_apply H N _).symm

/-- The twist by the trivial element is the module itself. -/
noncomputable def twistOneIso : N ≅ twist N 1 :=
  (twistEquiv N 1).toRelativeHopfModuleCatIso fun n ↦ by
    rw [coact_twistEquiv, GroupLike.val_one, LinearMap.mulRight_one, LinearMap.lTensor_id_apply]

/-- `twistOneIso` is the identification of the underlying modules. -/
@[simp↓]
theorem twistOneIso_hom_hom_apply (n : N) : (twistOneIso N).hom.hom n = twistEquiv N 1 n :=
  LinearEquiv.toRelativeHopfModuleCatIso_hom_hom_apply ..

variable {N M} in
/-- An isomorphism of relative Hopf modules is also an isomorphism of their twists. -/
noncomputable def twistMapIso (e : N ≅ M) (χ : GroupLike R H) : twist N χ ≅ twist M χ :=
  ((twistEquiv N χ).symm.trans
    ((isoToLinearEquiv e).trans (twistEquiv M χ))).toRelativeHopfModuleCatIso fun n ↦ by
    obtain ⟨n, rfl⟩ := (twistEquiv N χ).surjective n
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply,
      coact_twistEquiv, coact_twistEquiv, isoToLinearEquiv_apply, e.hom.map_coact]
    induction coact (R := R) (C := H) n with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul n h => simp [isoToLinearEquiv_apply]

variable {N M} in
/-- `twistMapIso e χ` acts as `e` on the underlying modules. -/
@[simp↓]
theorem twistMapIso_hom_hom_twistEquiv (e : N ≅ M) (χ : GroupLike R H) (n : N) :
    (twistMapIso e χ).hom.hom (twistEquiv N χ n) = twistEquiv M χ (e.hom.hom n) := by
  rw [twistMapIso, LinearEquiv.toRelativeHopfModuleCatIso_hom_hom_apply]
  simp [isoToLinearEquiv_apply]

end Twist

section Tensor

variable {A : Type w} [CommSemiring H] [CommRing A] [Algebra R A]

section Bialgebra

variable [Bialgebra R H] [ComoduleAlgebra R H A] (N M : RelativeHopfModuleCat.{w} R H A)

/-- The identity `n ⊗ m ↦ n ⊗ m` as an equivalence from the tensor product of two twists. -/
private noncomputable def twistMulEquiv (χ ψ : GroupLike R H) :
    twist N χ ⊗[A] twist M ψ ≃ₗ[A] twist (N ⊗ M) (χ * ψ) :=
  (TensorProduct.congr (twistEquiv N χ).symm (twistEquiv M ψ).symm).trans
    -- The underlying module of `N ⊗ M` is `N ⊗[A] M`; see `tensorObj_def`.
    (twistEquiv (N ⊗ M) (χ * ψ))

/-- `twistMulEquiv` is the identity on pure tensors. -/
private theorem twistMulEquiv_tmul (χ ψ : GroupLike R H) (n : N) (m : M) :
    twistMulEquiv N M χ ψ (twistEquiv N χ n ⊗ₜ twistEquiv M ψ m) =
      twistEquiv (N ⊗ M) (χ * ψ) (n ⊗ₜ[A] m) := by
  simp [twistMulEquiv]

/-- `twistMulEquiv` takes the combination of two twisted coaction terms to the twist of their
combination. -/
private theorem rTensor_twistMulEquiv (χ ψ : GroupLike R H) (x : N ⊗[R] H) (y : M ⊗[R] H) :
    ((twistMulEquiv N M χ ψ).toLinearMap.restrictScalars R).rTensor H
        ((TensorProduct.mapOfCompatibleSMul A R R (twist N χ) (twist M ψ)).rTensor H
          (Comodule.tensorCombine
            (((twistEquiv N χ).toLinearMap.restrictScalars R).rTensor H
                ((LinearMap.mulRight R χ.val).lTensor N x) ⊗ₜ[R]
              ((twistEquiv M ψ).toLinearMap.restrictScalars R).rTensor H
                ((LinearMap.mulRight R ψ.val).lTensor M y)))) =
      ((twistEquiv (N ⊗ M) (χ * ψ)).toLinearMap.restrictScalars R).rTensor H
        ((LinearMap.mulRight R (χ * ψ).val).lTensor (N ⊗[A] M)
          ((TensorProduct.mapOfCompatibleSMul A R R N M).rTensor H
            (Comodule.tensorCombine (x ⊗ₜ[R] y)))) := by
  induction x with
  | add x x' hx hx' => simp only [map_add, TensorProduct.add_tmul, hx, hx']
  | tmul n h =>
    induction y with
    | add y y' hy hy' => simp only [map_add, TensorProduct.tmul_add, hy, hy']
    | tmul m h' => simp [twistMulEquiv_tmul, mul_assoc, mul_left_comm]

/-- `twistMulEquiv` commutes with the coactions. -/
private theorem coact_twistMulEquiv (χ ψ : GroupLike R H) (z : twist N χ ⊗[A] twist M ψ) :
    coact (R := R) (C := H) (twistMulEquiv N M χ ψ z) =
      ((twistMulEquiv N M χ ψ).toLinearMap.restrictScalars R).rTensor H
        (IsRelativeHopfModule.baseTensorCoact R H A _ _ z) := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul n m =>
    obtain ⟨n, rfl⟩ := (twistEquiv N χ).surjective n
    obtain ⟨m, rfl⟩ := (twistEquiv M ψ).surjective m
    rw [IsRelativeHopfModule.baseTensorCoact_tmul, coact_twistEquiv, coact_twistEquiv,
      rTensor_twistMulEquiv, twistMulEquiv_tmul, coact_twistEquiv, tensorObj_coact_apply,
      IsRelativeHopfModule.baseTensorCoact_tmul]
    -- The underlying module of `N ⊗ M` is `N ⊗[A] M`; see `tensorObj_def`.
    rfl

/-- The tensor product of the twists of `N` by `χ` and of `M` by `ψ` is the twist of `N ⊗ M` by
`χ * ψ`. -/
noncomputable def twistMulIso (χ ψ : GroupLike R H) :
    twist N χ ⊗ twist M ψ ≅ twist (N ⊗ M) (χ * ψ) :=
  -- The underlying module of the tensor product is `twist N χ ⊗[A] twist M ψ`; see `tensorObj_def`.
  (twistMulEquiv N M χ ψ).toRelativeHopfModuleCatIso
    (X := twist N χ ⊗ twist M ψ) fun z ↦ by
    rw [tensorObj_coact_apply]
    exact coact_twistMulEquiv N M χ ψ z

/-- `twistMulIso` is the identity on pure tensors. -/
@[simp↓]
theorem twistMulIso_hom_hom_tmul (χ ψ : GroupLike R H) (n : N) (m : M) :
    (twistMulIso N M χ ψ).hom.hom (no_index (twistEquiv N χ n ⊗ₜ[A] twistEquiv M ψ m)) =
      twistEquiv (N ⊗ M) (χ * ψ) (n ⊗ₜ[A] m) :=
  (LinearEquiv.toRelativeHopfModuleCatIso_hom_hom_apply ..).trans
    (twistMulEquiv_tmul N M χ ψ n m)

/-- **Twists of `A` are the free modules on a generator of a given weight.** The twist of `A` by
`χ` is isomorphic to a relative Hopf module `X` if and only if `X` has an element `x` of weight `χ`
(`coact x = x ⊗ χ`) such that `a ↦ a • x` is a bijection from `A` onto `X`. -/
theorem nonempty_twist_tensorUnit_iso_iff_exists (χ : GroupLike R H)
    (X : RelativeHopfModuleCat.{w} R H A) :
    Nonempty (twist (𝟙_ (RelativeHopfModuleCat.{w} R H A)) χ ≅ X) ↔
      ∃ x : X, Function.Bijective (fun a : A ↦ a • x) ∧
        coact (R := R) (C := H) x = x ⊗ₜ[R] χ.val := by
  -- One proof for both directions, because they share `t` and `ht`.
  -- The underlying module of `𝟙_` is `A` with its own coaction; see `tensorUnit_def` and
  -- `tensorUnit_coact_apply`. So `t` has the domain `A`, and `ht` is `coact_twistEquiv` for `𝟙_`.
  let t : A ≃ₗ[A] twist (𝟙_ (RelativeHopfModuleCat.{w} R H A)) χ := twistEquiv (𝟙_ _) χ
  have ht (b : A) : coact (R := R) (C := H) (t b) = (t.toLinearMap.restrictScalars R).rTensor H
      ((LinearMap.mulRight R χ.val).lTensor A (coact b)) :=
    coact_twistEquiv (𝟙_ (RelativeHopfModuleCat.{w} R H A)) χ b
  refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨x, hbij, hx⟩ ↦ ?_⟩
  · -- The generator is the image of `1`, whose weight in the twist is `χ`.
    let g : A ≃ₗ[A] X := t.trans (isoToLinearEquiv f)
    have hg : (fun a : A ↦ a • g 1) = g := funext fun a ↦ by
      rw [← map_smul, smul_eq_mul, mul_one]
    refine ⟨g 1, by rw [hg]; exact g.bijective, ?_⟩
    have h := f.hom.map_coact (t 1)
    rw [ht, ComoduleAlgebra.coact_one, Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul,
      LinearMap.mulRight_apply, one_mul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul] at h
    simpa [g, isoToLinearEquiv_apply] using h
  · -- The isomorphism sends `b` to `b • x`; it commutes with the coactions because `x` has
    -- weight `χ`.
    let g : A ≃ₗ[A] X := LinearEquiv.ofBijective (LinearMap.toSpanSingleton A X x)
      (by simpa only [← LinearMap.toSpanSingleton_apply] using hbij)
    have hg (b : A) : g b = b • x := by
      rw [LinearEquiv.ofBijective_apply, LinearMap.toSpanSingleton_apply]
    refine ⟨(t.symm.trans g).toRelativeHopfModuleCatIso fun m ↦ ?_⟩
    obtain ⟨b, rfl⟩ := t.surjective m
    rw [ht, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hg,
      IsRelativeHopfModule.coact_smul_eq_tensorSMul, hx, tensorUnit_coact_apply]
    induction coact (R := R) (C := H) b with
    | add y z hy hz => simp only [map_add, LinearMap.add_apply, hy, hz]
    | tmul c h => simp [hg]

/-- The twist of `A` by `χ` is isomorphic to `A` if and only if `χ` is the weight of a unit
of `A`. -/
theorem nonempty_twist_tensorUnit_iso_iff (χ : GroupLike R H) :
    Nonempty (twist (𝟙_ (RelativeHopfModuleCat.{w} R H A)) χ ≅ 𝟙_ _) ↔
      ∃ a : Aˣ, coact (R := R) (C := H) (a : A) = (a : A) ⊗ₜ[R] χ.val := by
  -- The underlying module of `𝟙_` is `A`, on which `a ↦ a • x` is multiplication by `x`; see
  -- `tensorUnit_def`.
  rw [nonempty_twist_tensorUnit_iso_iff_exists]
  exact ⟨fun ⟨x, hx, hc⟩ ↦ ⟨(IsUnit.isUnit_iff_mulRight_bijective.2 hx).unit, hc⟩,
    fun ⟨a, ha⟩ ↦ ⟨(a : A), IsUnit.isUnit_iff_mulRight_bijective.1 a.isUnit, ha⟩⟩

/-- An object with a tensor inverse is an invertible `A`-module. -/
theorem invertible_of_tensorIso {X Y : RelativeHopfModuleCat.{w} R H A}
    (e : X ⊗ Y ≅ 𝟙_ _) :
    Module.Invertible A X :=
  -- The underlying modules of `X ⊗ Y` and `𝟙_` are `X ⊗[A] Y` and `A`; see `tensorObj_def` and
  -- `tensorUnit_def`.
  .left (N := Y) (by exact isoToLinearEquiv e)

end Bialgebra

section Hopf

variable [HopfAlgebra R H] [ComoduleAlgebra R H A] (N M : RelativeHopfModuleCat.{w} R H A)

/-- The twists of `N` by `χ` and of `M` by `χ⁻¹` cancel in the tensor product. -/
noncomputable def twistTensorInvIso (χ : GroupLike R H) : twist N χ ⊗ twist M χ⁻¹ ≅ N ⊗ M :=
  twistMulIso N M χ χ⁻¹ ≪≫ eqToIso (by rw [mul_inv_cancel]) ≪≫ (twistOneIso (N ⊗ M)).symm

/-- `twistTensorInvIso` is the identity on pure tensors. -/
@[simp↓]
theorem twistTensorInvIso_hom_hom_tmul (χ : GroupLike R H) (n : N) (m : M) :
    (twistTensorInvIso N M χ).hom.hom (no_index (twistEquiv N χ n ⊗ₜ[A] twistEquiv M χ⁻¹ m)) =
      n ⊗ₜ[A] m := by
  have h {ψ : GroupLike R H} (hψ : ψ = 1) (x : (N ⊗ M : RelativeHopfModuleCat.{w} R H A)) :
      (eqToHom (congrArg (twist (N ⊗ M)) hψ)).hom (twistEquiv (N ⊗ M) ψ x) =
        twistEquiv (N ⊗ M) 1 x := by
    subst hψ
    simp
  rw [twistTensorInvIso, Iso.trans_hom, Iso.trans_hom, hom_comp_apply, hom_comp_apply,
    twistMulIso_hom_hom_tmul, eqToIso.hom, h (mul_inv_cancel χ), Iso.symm_hom,
    ← twistOneIso_hom_hom_apply, inv_hom_apply]

end Hopf

end Tensor

end RelativeHopfModuleCat

open RelativeHopfModuleCat

/-! ### The group -/

variable {A : Type w} [CommSemiring H] [CommRing A] [Algebra R A]

section Group

variable [Bialgebra R H] [ComoduleAlgebra R H A]

variable (R H A) in
/-- The **equivariant Picard group** of a commutative comodule algebra `A` over a commutative
bialgebra `H`: the invertible objects of the monoidal category of relative Hopf modules, up to
isomorphism. The class of an object with a tensor inverse is
`CategoryTheory.Skeleton.unitOfTensorIso`. -/
-- An `abbrev`, so that the group structure and the lemmas on units apply.
abbrev EquivariantPic := (Skeleton (RelativeHopfModuleCat.{w} R H A))ˣ

namespace EquivariantPic

/-- The module under a representative of a class is an invertible `A`-module. -/
instance invertible_out (L : EquivariantPic R H A) : Module.Invertible A L.val.out :=
  invertible_of_tensorIso (Skeleton.nonempty_out_tensor_out_inv_iso L).some

/-- The homomorphism to the Picard group of `A` that forgets the coaction. -/
noncomputable def toPic : EquivariantPic R H A →* CommRing.Pic A :=
  -- `CommRing.Pic A` is a small model of the units of `Skeleton (SemimoduleCat A)`.
  (Shrink.mulEquiv.symm.toMonoidHom.comp
    (Units.mapEquiv (Skeleton.mulEquiv ModuleCat.equivalenceSemimoduleCat)).toMonoidHom).comp
    (Units.map (Skeleton.monoidHom (forget₂ (RelativeHopfModuleCat.{w} R H A) (ModuleCat.{w} A))))

/-- `toPic` sends a class to the class of each invertible `A`-module that represents it. -/
theorem toPic_eq (L : EquivariantPic R H A) {X : RelativeHopfModuleCat.{w} R H A}
    [Module.Invertible A X] (h : L.val = toSkeleton X) : toPic L = CommRing.Pic.mk A X := by
  -- Both sides are images under `equivShrink`, by the definitions of `toPic` and `CommRing.Pic.mk`.
  refine congrArg (equivShrink _) (Units.ext ?_)
  -- `toPic` is a composite with coercions of `MulEquiv`s, which `rw` does not see through; this
  -- step evaluates the composite at `L`.
  change Skeleton.mulEquiv ModuleCat.equivalenceSemimoduleCat
    (Skeleton.monoidHom (forget₂ (RelativeHopfModuleCat.{w} R H A) (ModuleCat.{w} A)) L.val) = _
  rw [h, Skeleton.monoidHom_toSkeleton, Skeleton.mulEquiv_toSkeleton]
  exact Quotient.sound ⟨(Module.Finite.reprEquivₛ A X).symm.toModuleIsoₛ⟩

/-- `toPic` sends the class of an object with a tensor inverse to the class of its underlying
module. -/
@[simp]
theorem toPic_unitOfTensorIso {X Y : RelativeHopfModuleCat.{w} R H A} (e : X ⊗ Y ≅ 𝟙_ _)
    [Module.Invertible A X] : toPic (Skeleton.unitOfTensorIso e) = CommRing.Pic.mk A X :=
  toPic_eq _ (Skeleton.val_unitOfTensorIso e)

end EquivariantPic

end Group

namespace EquivariantPic

variable [HopfAlgebra R H] [ComoduleAlgebra R H A]

/-- The homomorphism that sends a group-like element `χ` of `H` to the class of the twist of `A`
by `χ`, in which the generator `1` has weight `χ`. The group-like elements are the characters of the
affine group scheme `Spec H`. The value at `χ` is the inverse of the class of the trivial line
bundle on which `Spec H` acts through `χ`. -/
noncomputable def ofGroupLike : GroupLike R H →* EquivariantPic R H A :=
  .mk' (fun χ ↦ Skeleton.unitOfTensorIso (twistTensorInvIso (𝟙_ _) (𝟙_ _) χ ≪≫ λ_ (𝟙_ _)))
    fun χ ψ ↦ Units.ext <| by
      rw [Units.val_mul, Skeleton.val_unitOfTensorIso, Skeleton.val_unitOfTensorIso,
        Skeleton.val_unitOfTensorIso, ← Skeleton.toSkeleton_tensorObj, toSkeleton_eq_toSkeleton_iff]
      exact ⟨twistMapIso (λ_ (𝟙_ _)).symm _ ≪≫ (twistMulIso (𝟙_ _) (𝟙_ _) χ ψ).symm⟩

/-- The class of a group-like element is the class of the twist of `A` by it. -/
theorem ofGroupLike_apply (χ : GroupLike R H) : ofGroupLike (A := A) χ =
    Skeleton.unitOfTensorIso (twistTensorInvIso (𝟙_ _) (𝟙_ _) χ ≪≫ λ_ (𝟙_ _)) :=
  (rfl)

/-- The class of a group-like element goes to the trivial class of the Picard group of `A`. -/
@[simp]
theorem toPic_ofGroupLike (χ : GroupLike R H) : toPic (ofGroupLike (A := A) χ) = 1 := by
  -- The underlying module of `𝟙_` is `A`; see `tensorUnit_def`.
  let t : A ≃ₗ[A] twist (𝟙_ (RelativeHopfModuleCat.{w} R H A)) χ := twistEquiv (𝟙_ _) χ
  have : Module.Invertible A (twist (𝟙_ (RelativeHopfModuleCat.{w} R H A)) χ) := .congr t
  rw [ofGroupLike_apply, toPic_unitOfTensorIso, CommRing.Pic.mk_eq_one_iff]
  exact ⟨t.symm⟩

/-- The class of the twist of `A` by `χ` is trivial if and only if `χ` is the weight of a unit
of `A`. -/
theorem ofGroupLike_eq_one_iff (χ : GroupLike R H) :
    ofGroupLike (A := A) χ = 1 ↔
      ∃ a : Aˣ, coact (R := R) (C := H) (a : A) = (a : A) ⊗ₜ[R] χ.val :=
  (Skeleton.unitOfTensorIso_eq_one_iff _).trans (nonempty_twist_tensorUnit_iso_iff χ)

/-- The class of the twist of `A` by `χ` is the class of an object `X` with a tensor inverse if and
only if `X` is free on a generator of weight `χ`. -/
theorem ofGroupLike_eq_unitOfTensorIso_iff (χ : GroupLike R H)
    {X Y : RelativeHopfModuleCat.{w} R H A} (e : X ⊗ Y ≅ 𝟙_ _) :
    ofGroupLike χ = Skeleton.unitOfTensorIso e ↔
      ∃ x : X, Function.Bijective (fun a : A ↦ a • x) ∧
        coact (R := R) (C := H) x = x ⊗ₜ[R] χ.val :=
  (Skeleton.unitOfTensorIso_eq_unitOfTensorIso_iff _ e).trans
    (nonempty_twist_tensorUnit_iso_iff_exists χ X)

end EquivariantPic

end TauCeti
