/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.Shear
import TauCeti.Algebra.Coalgebra.Hom
import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.Algebra.HopfAlgebra.Basic

/-!
# Antipode identities for comodules

Let `N` be a right comodule over a Hopf algebra `H` with antipode `S`. The antipode axiom gives
`∑ n₀ ⊗ n₁ S n₂ = n ⊗ 1`.

Now let `N` be a right comodule over a commutative Hopf algebra `H`. The map
`TauCeti.Comodule.mulCoact : H ⊗[R] N → N ⊗[R] H`, `h ⊗ n ↦ ∑ n₀ ⊗ h n₁`, multiplies the coaction
by `h` in the `H` factor. Geometrically, for `G = Spec H` acting on `N`, it is the shear
`(g, n) ↦ (g n, g)`. Its inverse is built from the antipode `S`: it is the composite of the
coaction on the `N` factor with `TauCeti.Comodule.antipodeShear`, `(n ⊗ c) ⊗ h ↦ S c h ⊗ n`,
so that `n ⊗ h ↦ ∑ S n₁ h ⊗ n₀`.

Finally, let `H → K` be a morphism of Hopf algebras, so that `H` is a right and a left comodule over
`K`. If the antipode of `K` is involutive, conjugation with the antipodes turns a morphism `K → H`
of right `K`-comodules into a morphism of left `K`-comodules.

## Main definitions

* `TauCeti.Comodule.antipodeShear`: the map `(n ⊗ c) ⊗ h ↦ S c h ⊗ n`.
* `TauCeti.Comodule.mulCoact`: the map `h ⊗ n ↦ ∑ n₀ ⊗ h n₁`.
* `TauCeti.Comodule.mulCoactEquiv`: `TauCeti.Comodule.mulCoact` as a linear equivalence.

## Main results

* `TauCeti.Comodule.lTensor_mul_map_coact_antipode_coact`: `∑ n₀ ⊗ n₁ S n₂ = n ⊗ 1`.
* `TauCeti.Comodule.mulCoact_antipodeShear_coact` and `TauCeti.Comodule.antipodeShear_mulCoact`:
  `n ⊗ h ↦ ∑ S n₁ h ⊗ n₀` is a two-sided inverse of `TauCeti.Comodule.mulCoact`.
* `TauCeti.Comodule.Hom.rTensor_comp_comul_comp_antipode`: conjugation with the antipodes makes a
  right colinear map left colinear.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace Comodule

variable {R H N : Type*} [CommSemiring R] [AddCommMonoid N] [Module R N]

section Bialgebra

variable [Semiring H] [Bialgebra R H] [Comodule R H N]

variable (R H N) in
/-- The map `h ⊗ n ↦ (1 ⊗ h) • coact n = ∑ n₀ ⊗ h n₁`. -/
noncomputable def mulCoact : H ⊗[R] N →ₗ[R] N ⊗[R] H :=
  TensorProduct.lift ((LinearMap.lTensorHom N ∘ₗ LinearMap.mul R H).compl₂
    (Comodule.coact (R := R) (C := H)))

@[simp]
theorem mulCoact_tmul (h : H) (n : N) :
    mulCoact R H N (h ⊗ₜ n) =
      (LinearMap.mulLeft R h).lTensor N (Comodule.coact (R := R) (C := H) n) :=
  (rfl)

end Bialgebra

section HopfAlgebra

variable [Semiring H] [HopfAlgebra R H]

variable (R H N) in
/-- The map `(n ⊗ c) ⊗ h ↦ S c * h ⊗ n`, where `S` is the antipode. -/
noncomputable def antipodeShear : (N ⊗[R] H) ⊗[R] H →ₗ[R] H ⊗[R] N :=
  (TensorProduct.comm R N H).toLinearMap ∘ₗ
    (LinearMap.mul' R H ∘ₗ (HopfAlgebra.antipode R).rTensor H).lTensor N ∘ₗ
    (TensorProduct.assoc R N H H).toLinearMap

@[simp]
theorem antipodeShear_tmul (n : N) (c h : H) :
    antipodeShear R H N ((n ⊗ₜ c) ⊗ₜ h) = (HopfAlgebra.antipode R c * h) ⊗ₜ[R] n := by
  simp [antipodeShear]

/-- The antipode on the second coefficient of the iterated coaction cancels the first one:
`∑ n₀ ⊗ n₁ S n₂ = n ⊗ 1`. -/
theorem lTensor_mul_map_coact_antipode_coact [Comodule R H N] (n : N) :
    (LinearMap.mul' R H).lTensor N (TensorProduct.assoc R N H H
      (TensorProduct.map (coact (R := R) (C := H) (M := N)) (HopfAlgebra.antipode R)
        (coact (R := R) (C := H) n))) = n ⊗ₜ[R] (1 : H) := by
  have h := lTensor_map_comp_comul_rTensor_coact (R := R) (C := H) (.id : N →ₗ[R] N)
    (.id : H →ₗ[R] H) (HopfAlgebra.antipode R) n
  rw [TensorProduct.map_id, LinearMap.id_comp, LinearMap.rTensor_id, LinearMap.id_apply] at h
  rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, ← h,
    ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_def,
    HopfAlgebra.mul_antipode_lTensor_comul]
  simp only [LinearMap.lTensor_comp_apply, lTensor_counit_coact, LinearMap.lTensor_tmul,
    Algebra.linearMap_apply, map_one]

/-- **Conjugation with the antipodes exchanges right and left colinearity.** Let `f : H → K` be a
morphism of Hopf algebras, and let the antipode of `K` be involutive, for example because `K` is
commutative or cocommutative. If `γ : K → H` commutes with the right coactions of `K`, then
`S ∘ γ ∘ S` commutes with the left coactions of `K`. -/
theorem Hom.rTensor_comp_comul_comp_antipode {K : Type*} [Semiring K] [HopfAlgebra R K]
    {f : H →ₐc[R] K} (γ : letI : Comodule R K H := Corestrict f.toCoalgHom; Hom R K K H)
    (hK : Function.Involutive (HopfAlgebra.antipode R : K →ₗ[R] K)) :
    letI : Comodule R K H := Corestrict f.toCoalgHom
    (f.toCoalgHom : H →ₗ[R] K).rTensor H ∘ₗ Coalgebra.comul ∘ₗ
        (HopfAlgebra.antipode R ∘ₗ γ.toLinearMap ∘ₗ HopfAlgebra.antipode R) =
      (HopfAlgebra.antipode R ∘ₗ γ.toLinearMap ∘ₗ HopfAlgebra.antipode R).lTensor K ∘ₗ
        Coalgebra.comul := by
  let _ : Comodule R K H := Corestrict f.toCoalgHom
  have hf : (f.toCoalgHom : H →ₗ[R] K) ∘ₗ HopfAlgebra.antipode R =
      HopfAlgebra.antipode R ∘ₗ (f.toCoalgHom : H →ₗ[R] K) := LinearMap.ext fun _ ↦ by simp
  have hS : HopfAlgebra.antipode R ∘ₗ HopfAlgebra.antipode R = (.id : K →ₗ[R] K) :=
    LinearMap.ext hK
  ext x
  have hx := γ.map_coact_apply (HopfAlgebra.antipode R x)
  rw [corestrict_coact_apply, instSelf_coact, instSelf_coact,
    TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply] at hx
  -- The antipode exchanges the left and the right coaction of `K`.
  have hx' := congr(TensorProduct.map (HopfAlgebra.antipode R) (HopfAlgebra.antipode R)
    (TensorProduct.comm R H K $hx))
  simp only [← TensorProduct.map_comm, TensorProduct.comm_comm, TensorProduct.map_map,
    LinearMap.id_comp, hS, CoalgHom.toLinearMap_eq_ofClass] at hx'
  simp only [LinearMap.comp_apply, TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply,
    LinearMap.rTensor_def, LinearMap.lTensor_def, TensorProduct.map_map, hf, LinearMap.id_comp,
    Hom.coe_toLinearMap]
  exact hx'.symm

end HopfAlgebra

section CommHopfAlgebra

variable [CommSemiring H] [HopfAlgebra R H] [Comodule R H N]

variable (R H N) in
/-- `TauCeti.Comodule.mulCoact` as a linear equivalence, with inverse `n ⊗ h ↦ ∑ S n₁ h ⊗ n₀`. -/
noncomputable def mulCoactEquiv : H ⊗[R] N ≃ₗ[R] N ⊗[R] H :=
  (TensorProduct.comm R H N).trans (twistEquiv (M := N) (Algebra.lmul R H))

@[simp]
theorem coe_mulCoactEquiv : (mulCoactEquiv R H N : H ⊗[R] N →ₗ[R] N ⊗[R] H) = mulCoact R H N := by
  apply TensorProduct.ext'
  intro h n
  simp only [LinearEquiv.coe_toLinearMap, mulCoactEquiv, LinearEquiv.trans_apply,
    TensorProduct.comm_tmul, twistEquiv_apply, twist_tmul, mulCoact_tmul]
  induction coact (R := R) (C := H) n with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul n c => simp [mul_comm]

@[simp]
theorem mulCoactEquiv_apply (t : H ⊗[R] N) : mulCoactEquiv R H N t = mulCoact R H N t :=
  LinearMap.congr_fun coe_mulCoactEquiv t

@[simp]
theorem mulCoactEquiv_symm_tmul (n : N) (h : H) :
    (mulCoactEquiv R H N).symm (n ⊗ₜ h) =
      antipodeShear R H N (Comodule.coact (R := R) (C := H) n ⊗ₜ h) := by
  simp only [mulCoactEquiv, LinearEquiv.symm_trans_apply, twistEquiv_symm_apply, twist_tmul]
  induction coact (R := R) (C := H) n with
  | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]
  | tmul n c => simp

/-- `∑ (1 ⊗ S n₁ h) • coact n₀ = n ⊗ h`: the map `n ⊗ h ↦ ∑ S n₁ h ⊗ n₀` is a right inverse of
`TauCeti.Comodule.mulCoact`. -/
theorem mulCoact_antipodeShear_coact (n : N) (h : H) :
    mulCoact R H N (antipodeShear R H N (Comodule.coact (R := R) (C := H) n ⊗ₜ h)) =
      n ⊗ₜ h := by
  rw [← mulCoactEquiv_symm_tmul, ← mulCoactEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The antipode shear of `(1 ⊗ h) • coact m = ∑ m₀ ⊗ h m₁` is `∑ S m₁ h m₂ ⊗ m₀ = h ⊗ m`: the map
`n ⊗ h ↦ ∑ S n₁ h ⊗ n₀` is a left inverse of `TauCeti.Comodule.mulCoact`. -/
theorem antipodeShear_mulCoact (h : H) (m : N) :
    antipodeShear R H N
        ((Comodule.coact (R := R) (C := H)).rTensor H (mulCoact R H N (h ⊗ₜ m))) =
      h ⊗ₜ[R] m := by
  have inv (t : N ⊗[R] H) :
      antipodeShear R H N ((coact (R := R) (C := H)).rTensor H t) =
        (mulCoactEquiv R H N).symm t := by
    induction t with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul n c => rw [LinearMap.rTensor_tmul, mulCoactEquiv_symm_tmul]
  rw [inv, ← mulCoactEquiv_apply, LinearEquiv.symm_apply_apply]

end CommHopfAlgebra

end Comodule

end TauCeti
