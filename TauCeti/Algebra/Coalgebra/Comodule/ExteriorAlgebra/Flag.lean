/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.ExteriorAlgebra.Power
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.Transport
public import TauCeti.LinearAlgebra.ExteriorPower.Flag.Basic

/-!
# Exterior flag comodules

For a right comodule `M` over a commutative bialgebra `H`, each exterior power `⋀[R]^i M` is a
right `H`-comodule (`TauCeti.Comodule.exteriorPower`). Transporting tensor products recursively
along `PiTensorProduct.subsingletonEquiv` and `flagSpaceSuccEquiv` equips
`exteriorPower.FlagSpace R M d` with the right `H`-comodule structure
`TauCeti.Comodule.exteriorFlag`.

## Main definitions

* `TauCeti.Comodule.exteriorFlag`: the `H`-comodule structure on `exteriorPower.FlagSpace R M d`.

## Main results

* `TauCeti.Comodule.exteriorFlag_zero` and `TauCeti.Comodule.exteriorFlag_succ`: recursive
  unfolding equations for `TauCeti.Comodule.exteriorFlag`.
* `TauCeti.Comodule.exteriorFlag_coact_zero`,
  `TauCeti.Comodule.rTensor_subsingletonEquiv_coact_exteriorFlag`,
  `TauCeti.Comodule.exteriorFlag_coact_zero_symm`: degree-`0` coaction evaluation across
  `PiTensorProduct.subsingletonEquiv`.
* `TauCeti.Comodule.exteriorFlag_coact_succ`,
  `TauCeti.Comodule.rTensor_flagSpaceSuccEquiv_coact_exteriorFlag`,
  `TauCeti.Comodule.exteriorFlag_coact_succ_symm_tmul`: successor-degree coaction evaluation
  across `exteriorPower.flagSpaceSuccEquiv`.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable (R H M : Type*) [CommRing R] [CommSemiring H] [Bialgebra R H]
  [AddCommGroup M] [Module R M] [Comodule R H M]

/-- The right `H`-comodule structure on `exteriorPower.FlagSpace R M d`, built recursively from
`Comodule.exteriorPower` and `Comodule.tensor` via `Comodule.Transport`. Select it explicitly as a
local instance. -/
@[implicit_reducible]
noncomputable def exteriorFlag : (d : ℕ) → Comodule R H (exteriorPower.FlagSpace R M d)
  | 0 =>
      let _ : Comodule R H (⋀[R]^0 M) := exteriorPower R H M 0
      Transport (M := ⋀[R]^0 M)
        (PiTensorProduct.subsingletonEquiv (s := fun i : Fin 1 ↦ ⋀[R]^(i : ℕ) M) (0 : Fin 1)).symm
  | r + 1 =>
      let _ : Comodule R H (exteriorPower.FlagSpace R M r) := exteriorFlag r
      let _ : Comodule R H (⋀[R]^(r + 1) M) := exteriorPower R H M (r + 1)
      let _ : Comodule R H (exteriorPower.FlagSpace R M r ⊗[R] ⋀[R]^(r + 1) M) :=
        tensor R H (exteriorPower.FlagSpace R M r) (⋀[R]^(r + 1) M)
      Transport (exteriorPower.flagSpaceSuccEquiv R M r).symm

/-- Base-case unfolding of `exteriorFlag` in degree `0`. -/
theorem exteriorFlag_zero :
    exteriorFlag R H M 0 =
      (letI : Comodule R H (⋀[R]^0 M) := exteriorPower R H M 0
       Transport (M := ⋀[R]^0 M)
         (PiTensorProduct.subsingletonEquiv
           (s := fun i : Fin 1 ↦ ⋀[R]^(i : ℕ) M) (0 : Fin 1)).symm) :=
  (rfl)

/-- Recursive unfolding of `exteriorFlag` in degree `r + 1`. -/
theorem exteriorFlag_succ (r : ℕ) :
    exteriorFlag R H M (r + 1) =
      (letI : Comodule R H (exteriorPower.FlagSpace R M r) := exteriorFlag R H M r
       letI : Comodule R H (⋀[R]^(r + 1) M) := exteriorPower R H M (r + 1)
       letI : Comodule R H (exteriorPower.FlagSpace R M r ⊗[R] ⋀[R]^(r + 1) M) :=
         tensor R H (exteriorPower.FlagSpace R M r) (⋀[R]^(r + 1) M)
       Transport (exteriorPower.flagSpaceSuccEquiv R M r).symm) :=
  (rfl)

section Coact

variable {R H M}

/-- In degree `0`, the exterior-flag coaction transports `exteriorPower R H M 0` across
`PiTensorProduct.subsingletonEquiv`. -/
theorem exteriorFlag_coact_zero (x : exteriorPower.FlagSpace R M 0) :
    (letI : Comodule R H (exteriorPower.FlagSpace R M 0) := exteriorFlag R H M 0
     coact (R := R) (C := H) x) =
      (letI : Comodule R H (⋀[R]^0 M) := exteriorPower R H M 0
       TensorProduct.map
         (PiTensorProduct.subsingletonEquiv
           (s := fun i : Fin 1 ↦ ⋀[R]^(i : ℕ) M) (0 : Fin 1)).symm.toLinearMap
         LinearMap.id
         (coact (R := R) (C := H) (M := ⋀[R]^0 M)
           (PiTensorProduct.subsingletonEquiv
             (s := fun i : Fin 1 ↦ ⋀[R]^(i : ℕ) M) (0 : Fin 1) x))) := by
  let _ : Comodule R H (⋀[R]^0 M) := exteriorPower R H M 0
  rw [exteriorFlag_zero, transport_coact_apply]
  rfl

/-- `PiTensorProduct.subsingletonEquiv` intertwines the degree-`0` exterior-flag coaction with
the degree-`0` exterior-power coaction. -/
theorem rTensor_subsingletonEquiv_coact_exteriorFlag (x : exteriorPower.FlagSpace R M 0) :
    (letI : Comodule R H (exteriorPower.FlagSpace R M 0) := exteriorFlag R H M 0
     (PiTensorProduct.subsingletonEquiv
       (s := fun i : Fin 1 ↦ ⋀[R]^(i : ℕ) M) (0 : Fin 1)).toLinearMap.rTensor H
       (coact (R := R) (C := H) x)) =
      (letI : Comodule R H (⋀[R]^0 M) := exteriorPower R H M 0
       coact (R := R) (C := H) (M := ⋀[R]^0 M)
         (PiTensorProduct.subsingletonEquiv
           (s := fun i : Fin 1 ↦ ⋀[R]^(i : ℕ) M) (0 : Fin 1) x)) := by
  let _ : Comodule R H (⋀[R]^0 M) := exteriorPower R H M 0
  rw [exteriorFlag_coact_zero, LinearMap.rTensor_def]
  simp [TensorProduct.map_map]

/-- Evaluating the degree-`0` exterior-flag coaction on
`(PiTensorProduct.subsingletonEquiv _ 0).symm y`. -/
theorem exteriorFlag_coact_zero_symm (y : ⋀[R]^0 M) :
    (letI : Comodule R H (exteriorPower.FlagSpace R M 0) := exteriorFlag R H M 0
     coact (R := R) (C := H)
       ((PiTensorProduct.subsingletonEquiv
         (s := fun i : Fin 1 ↦ ⋀[R]^(i : ℕ) M) (0 : Fin 1)).symm y)) =
      (letI : Comodule R H (⋀[R]^0 M) := exteriorPower R H M 0
       TensorProduct.map
         (PiTensorProduct.subsingletonEquiv
           (s := fun i : Fin 1 ↦ ⋀[R]^(i : ℕ) M) (0 : Fin 1)).symm.toLinearMap
         LinearMap.id
         (coact (R := R) (C := H) (M := ⋀[R]^0 M) y)) := by
  let _ : Comodule R H (⋀[R]^0 M) := exteriorPower R H M 0
  rw [exteriorFlag_coact_zero, LinearEquiv.apply_symm_apply]

/-- In degree `r + 1`, the exterior-flag coaction transports the tensor-product coaction on
`FlagSpace R M r ⊗[R] ⋀[R]^(r + 1) M` across `exteriorPower.flagSpaceSuccEquiv`. -/
theorem exteriorFlag_coact_succ (r : ℕ) (x : exteriorPower.FlagSpace R M (r + 1)) :
    (letI : Comodule R H (exteriorPower.FlagSpace R M (r + 1)) := exteriorFlag R H M (r + 1)
     coact (R := R) (C := H) x) =
      (letI : Comodule R H (exteriorPower.FlagSpace R M r) := exteriorFlag R H M r
       letI : Comodule R H (⋀[R]^(r + 1) M) := exteriorPower R H M (r + 1)
       TensorProduct.map (exteriorPower.flagSpaceSuccEquiv R M r).symm.toLinearMap LinearMap.id
         (tensorCoact (R := R) (C := H) (M := exteriorPower.FlagSpace R M r)
           (N := ⋀[R]^(r + 1) M) (exteriorPower.flagSpaceSuccEquiv R M r x))) := by
  let _ : Comodule R H (exteriorPower.FlagSpace R M r) := exteriorFlag R H M r
  let _ : Comodule R H (⋀[R]^(r + 1) M) := exteriorPower R H M (r + 1)
  let _ : Comodule R H (exteriorPower.FlagSpace R M r ⊗[R] ⋀[R]^(r + 1) M) :=
    tensor R H (exteriorPower.FlagSpace R M r) (⋀[R]^(r + 1) M)
  rw [exteriorFlag_succ, transport_coact_apply]
  rfl

/-- `exteriorPower.flagSpaceSuccEquiv` intertwines the degree-`(r + 1)` exterior-flag coaction
with the tensor-product coaction of degree `r` and `⋀[R]^(r + 1) M`. -/
theorem rTensor_flagSpaceSuccEquiv_coact_exteriorFlag (r : ℕ)
    (x : exteriorPower.FlagSpace R M (r + 1)) :
    (letI : Comodule R H (exteriorPower.FlagSpace R M (r + 1)) := exteriorFlag R H M (r + 1)
     (exteriorPower.flagSpaceSuccEquiv R M r).toLinearMap.rTensor H
       (coact (R := R) (C := H) x)) =
      (letI : Comodule R H (exteriorPower.FlagSpace R M r) := exteriorFlag R H M r
       letI : Comodule R H (⋀[R]^(r + 1) M) := exteriorPower R H M (r + 1)
       tensorCoact (R := R) (C := H) (M := exteriorPower.FlagSpace R M r)
         (N := ⋀[R]^(r + 1) M) (exteriorPower.flagSpaceSuccEquiv R M r x)) := by
  let _ : Comodule R H (exteriorPower.FlagSpace R M r) := exteriorFlag R H M r
  let _ : Comodule R H (⋀[R]^(r + 1) M) := exteriorPower R H M (r + 1)
  rw [exteriorFlag_coact_succ, LinearMap.rTensor_def]
  simp [TensorProduct.map_map]

/-- Evaluating the degree-`(r + 1)` exterior-flag coaction on a split pure tensor
`(flagSpaceSuccEquiv R M r).symm (y ⊗ₜ[R] z)`. -/
theorem exteriorFlag_coact_succ_symm_tmul (r : ℕ)
    (y : exteriorPower.FlagSpace R M r) (z : ⋀[R]^(r + 1) M) :
    (letI : Comodule R H (exteriorPower.FlagSpace R M (r + 1)) := exteriorFlag R H M (r + 1)
     coact (R := R) (C := H) ((exteriorPower.flagSpaceSuccEquiv R M r).symm (y ⊗ₜ[R] z))) =
      (letI : Comodule R H (exteriorPower.FlagSpace R M r) := exteriorFlag R H M r
       letI : Comodule R H (⋀[R]^(r + 1) M) := exteriorPower R H M (r + 1)
       TensorProduct.map (exteriorPower.flagSpaceSuccEquiv R M r).symm.toLinearMap LinearMap.id
         (tensorCombine (R := R) (C := H) (M := exteriorPower.FlagSpace R M r)
           (N := ⋀[R]^(r + 1) M)
           (coact (R := R) (C := H) y ⊗ₜ[R] coact (R := R) (C := H) z))) := by
  let _ : Comodule R H (exteriorPower.FlagSpace R M r) := exteriorFlag R H M r
  let _ : Comodule R H (⋀[R]^(r + 1) M) := exteriorPower R H M (r + 1)
  rw [exteriorFlag_coact_succ, LinearEquiv.apply_symm_apply, tensorCoact_tmul]

end Coact

end TauCeti.Comodule
