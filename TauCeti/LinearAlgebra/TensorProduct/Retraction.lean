/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# Linear retractions of base-changed maps

For a commutative semiring `R`, an `R`-algebra `A`, and `f : M →ₗ[R] N`, pure tensors `1 ⊗ₜ y`
generate `A ⊗[R] N` over `A`, so any `R`-linear map `L : N →ₗ[R] A ⊗[R] M` with `L (f y) = 1 ⊗ₜ y`
extends to an `A`-linear left inverse of `f.baseChange A`. Hence `f.baseChange A` admits an
`A`-linear retraction iff it admits an `R`-linear retraction.

When `A` carries a compatible module structure over a division ring `K` (e.g. a `p`-adic period
ring over `ℤ_[p]` and `ℚ_[p]`), any injective `f.baseChange A` splits `K`-linearly, hence
`R`-linearly, and therefore `A`-linearly. Combined with flatness of `A` over `R`, the base change
of an injective `R`-linear map—or of a finite jointly injective family—admits an `A`-linear left
inverse.

## Main results

* `TensorProduct.AlgebraTensorModule.leftInverse_map`, `TensorProduct.leftInverse_map`: the tensor
  product of retractions is a retraction of the tensor product of the maps.
* `LinearMap.comp_mk_apply_of_leftInverse_baseChange`,
  `LinearMap.exists_leftInverse_baseChange_iff`,
  `LinearMap.exists_leftInverse_baseChange_iff_exists_leftInverse_restrictScalars`: `A`-linear
  retractions of `f.baseChange A` correspond to `R`-linear retractions and to `R`-linear maps `L`
  with `L (f y) = 1 ⊗ₜ y`.
* `TauCeti.exists_leftInverse_pi_baseChange_iff_baseChange_pi`: finite-family retraction
  equivalence along `TensorProduct.piRight`.
* `TauCeti.exists_leftInverse_baseChange_iff_injective`,
  `TauCeti.exists_leftInverse_pi_baseChange_iff_injective`: over a division-ring scalar tower,
  existence of an `A`-linear left inverse is equivalent to injectivity.
* `TauCeti.exists_leftInverse_baseChange_of_flat`,
  `TauCeti.exists_leftInverse_pi_baseChange_of_flat`: flat base change of an injective map or a
  finite jointly injective family admits an `A`-linear left inverse.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC), file `src/Lib/PadicHodge/Crystalline/Regularity.lean`
(`New.Period.exists_leftInverse_baseChange`), generalized from `B_max / ℚ_[p] / ℤ_[p]` to
arbitrary commutative semirings, division-ring scalar towers, and single-map / finite-family
characterizations.
-/

public section

open scoped TensorProduct

namespace TensorProduct.AlgebraTensorModule

/-- The tensor product of left inverses of an `A`-linear map `f` and an `R`-linear map `f'` is a
left inverse of the tensor product of `f` and `f'`. -/
theorem leftInverse_map {R A M N P Q : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommMonoid P] [Module R P] [Module A P] [IsScalarTower R A P]
    [AddCommMonoid N] [Module R N] [AddCommMonoid Q] [Module R Q]
    {f : M →ₗ[A] P} {g : P →ₗ[A] M} {f' : N →ₗ[R] Q} {g' : Q →ₗ[R] N}
    (h : Function.LeftInverse g f) (h' : Function.LeftInverse g' f') :
    Function.LeftInverse (map g g') (map f f') := fun x ↦ by
  rw [← LinearMap.comp_apply, ← map_comp, LinearMap.ext (f := g ∘ₗ f) (g := .id) h,
    LinearMap.ext (f := g' ∘ₗ f') (g := .id) h', map_id, LinearMap.id_apply]

end TensorProduct.AlgebraTensorModule

/-- The tensor product of left inverses of two linear maps `f` and `f'` is a left inverse of
`TensorProduct.map f f'`. -/
theorem TensorProduct.leftInverse_map {R M N P Q : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid P] [Module R P]
    [AddCommMonoid N] [Module R N] [AddCommMonoid Q] [Module R Q]
    {f : M →ₗ[R] P} {g : P →ₗ[R] M} {f' : N →ₗ[R] Q} {g' : Q →ₗ[R] N}
    (h : Function.LeftInverse g f) (h' : Function.LeftInverse g' f') :
    Function.LeftInverse (map g g') (map f f') := by
  rw [← AlgebraTensorModule.map_eq, ← AlgebraTensorModule.map_eq]
  exact AlgebraTensorModule.leftInverse_map h h'

namespace LinearMap

section Semiring

variable {R A M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Composing an `R`-linear left inverse of `f.baseChange A` with `TensorProduct.mk R A N 1`
produces an `R`-linear map sending `f y` to `1 ⊗ₜ y`. -/
theorem comp_mk_apply_of_leftInverse_baseChange (f : M →ₗ[R] N)
    {Φ : A ⊗[R] N →ₗ[R] A ⊗[R] M} (hΦ : Function.LeftInverse Φ (f.baseChange A)) (y : M) :
    (Φ ∘ₗ TensorProduct.mk R A N 1) (f y) = (1 : A) ⊗ₜ[R] y := by
  simpa [LinearMap.baseChange_tmul] using hΦ ((1 : A) ⊗ₜ[R] y)

/-- `f.baseChange A` has an `A`-linear left inverse iff some `L : N →ₗ[R] A ⊗[R] M` satisfies
`L (f y) = 1 ⊗ₜ y` for all `y : M`. -/
theorem exists_leftInverse_baseChange_iff (f : M →ₗ[R] N) :
    (∃ Ψ : A ⊗[R] N →ₗ[A] A ⊗[R] M, Function.LeftInverse Ψ (f.baseChange A)) ↔
      ∃ L : N →ₗ[R] A ⊗[R] M, ∀ y : M, L (f y) = (1 : A) ⊗ₜ[R] y := by
  constructor
  · rintro ⟨Ψ, hΨ⟩
    exact ⟨Ψ.restrictScalars R ∘ₗ TensorProduct.mk R A N 1,
      comp_mk_apply_of_leftInverse_baseChange f hΨ⟩
  · rintro ⟨L, hL⟩
    refine ⟨L.liftBaseChange A, fun x ↦ ?_⟩
    induction x with
    | tmul a y => simp [LinearMap.baseChange_tmul, hL, TensorProduct.smul_tmul']
    | add x y hx hy => simp [hx, hy]

/-- `f.baseChange A` admits an `A`-linear left inverse iff it admits an `R`-linear left inverse. -/
theorem exists_leftInverse_baseChange_iff_exists_leftInverse_restrictScalars (f : M →ₗ[R] N) :
    (∃ Ψ : A ⊗[R] N →ₗ[A] A ⊗[R] M, Function.LeftInverse Ψ (f.baseChange A)) ↔
      ∃ Φ : A ⊗[R] N →ₗ[R] A ⊗[R] M, Function.LeftInverse Φ ((f.baseChange A).restrictScalars R) :=
  ⟨fun ⟨Ψ, hΨ⟩ ↦ ⟨Ψ.restrictScalars R, hΨ⟩, fun ⟨Φ, hΦ⟩ ↦
    (exists_leftInverse_baseChange_iff f).mpr
      ⟨Φ ∘ₗ TensorProduct.mk R A N 1, comp_mk_apply_of_leftInverse_baseChange f hΦ⟩⟩

end Semiring

end LinearMap

namespace TauCeti

section Semiring

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M]

/-- For a finite family `f : ∀ i, M →ₗ[R] N i`, `LinearMap.pi (fun i ↦ (f i).baseChange A)` admits
an `A`-linear left inverse iff `(LinearMap.pi f).baseChange A` does. -/
theorem exists_leftInverse_pi_baseChange_iff_baseChange_pi {κ : Type*} [Finite κ]
    {N : κ → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i : κ, M →ₗ[R] N i) :
    (∃ Ψ : ((i : κ) → A ⊗[R] N i) →ₗ[A] A ⊗[R] M,
        Function.LeftInverse Ψ (LinearMap.pi fun i ↦ (f i).baseChange A)) ↔
      ∃ Ψ' : A ⊗[R] ((i : κ) → N i) →ₗ[A] A ⊗[R] M,
        Function.LeftInverse Ψ' ((LinearMap.pi f).baseChange A) := by
  classical
  have := Fintype.ofFinite κ
  let e := TensorProduct.piRight R A A N
  have hcomp : (e : A ⊗[R] ((i : κ) → N i) → ((i : κ) → A ⊗[R] N i)) ∘
      ((LinearMap.pi f).baseChange A) = (LinearMap.pi fun i ↦ (f i).baseChange A) :=
    -- `LinearMap.baseChange_eq_lTensor` holds by `rfl`, so `.baseChange A` equals `.lTensor A`.
    TensorProduct.piRight_comp_lTensor_pi (N := A) A f
  constructor
  · rintro ⟨Ψ, hΨ⟩
    exact ⟨Ψ ∘ₗ e.toLinearMap, fun x ↦ by simpa [← hcomp] using hΨ x⟩
  · rintro ⟨Ψ', hΨ'⟩
    exact ⟨Ψ' ∘ₗ e.symm.toLinearMap, fun x ↦ by simpa [← hcomp] using hΨ' x⟩

end Semiring

section DivisionRing

variable (K : Type*) {R A M N : Type*} [CommSemiring R] [DivisionRing K] [CommSemiring A]
  [Algebra R K] [Algebra R A] [Module K A] [IsScalarTower R K A]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

include K

/-- Over an `R`-algebra `A` with a compatible `K`-module structure for a division ring `K`,
`f.baseChange A` has an `A`-linear left inverse iff it is injective. -/
theorem exists_leftInverse_baseChange_iff_injective (f : M →ₗ[R] N) :
    (∃ Ψ : A ⊗[R] N →ₗ[A] A ⊗[R] M, Function.LeftInverse Ψ (f.baseChange A)) ↔
      Function.Injective (f.baseChange A) := by
  refine ⟨fun ⟨_, hΨ⟩ ↦ hΨ.injective, fun hf ↦ ?_⟩
  let : AddCommGroup (A ⊗[R] M) := Module.addCommMonoidToAddCommGroup K
  let : AddCommGroup (A ⊗[R] N) := Module.addCommMonoidToAddCommGroup K
  let Φ : A ⊗[R] M →ₗ[K] A ⊗[R] N := TensorProduct.AlgebraTensorModule.lTensor K A f
  have hcoe : (Φ : A ⊗[R] M → A ⊗[R] N) = f.baseChange A := by
    rw [TensorProduct.AlgebraTensorModule.coe_lTensor, LinearMap.baseChange_eq_lTensor]
  have hΦ : LinearMap.ker Φ = ⊥ := LinearMap.ker_eq_bot.mpr (hcoe.symm ▸ hf)
  exact (LinearMap.exists_leftInverse_baseChange_iff_exists_leftInverse_restrictScalars f).mpr
    ⟨Φ.leftInverse.restrictScalars R, fun x ↦ by
      simp only [LinearMap.restrictScalars_apply]
      rw [← congrFun hcoe x]
      exact LinearMap.leftInverse_apply_of_inj hΦ x⟩

/-- Finite-family counterpart of `exists_leftInverse_baseChange_iff_injective`. -/
theorem exists_leftInverse_pi_baseChange_iff_injective {κ : Type*} [Finite κ]
    {N : κ → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i : κ, M →ₗ[R] N i) :
    (∃ Ψ : ((i : κ) → A ⊗[R] N i) →ₗ[A] A ⊗[R] M,
        Function.LeftInverse Ψ (LinearMap.pi fun i ↦ (f i).baseChange A)) ↔
      Function.Injective (LinearMap.pi fun i ↦ (f i).baseChange A) := by
  refine ⟨fun ⟨_, hΨ⟩ ↦ hΨ.injective, fun hf ↦ ?_⟩
  rw [exists_leftInverse_pi_baseChange_iff_baseChange_pi,
    exists_leftInverse_baseChange_iff_injective K, LinearMap.baseChange_eq_lTensor]
  -- `LinearMap.baseChange_eq_lTensor` holds by `rfl`, so `.baseChange A` equals `.lTensor A`.
  exact (TensorProduct.pi_lTensor_injective_iff (N := A) f).mp hf

/-- Flat base change of an injective `R`-linear map admits an `A`-linear left inverse when `A`
carries a compatible `K`-module structure over a division ring `K`. -/
theorem exists_leftInverse_baseChange_of_flat [Module.Flat R A] {f : M →ₗ[R] N}
    (hf : Function.Injective f) :
    ∃ Ψ : A ⊗[R] N →ₗ[A] A ⊗[R] M, Function.LeftInverse Ψ (f.baseChange A) :=
  (exists_leftInverse_baseChange_iff_injective K f).mpr
    (Module.Flat.lTensor_preserves_injective_linearMap f hf)

/-- Flat base change of a finite jointly injective family admits an `A`-linear left inverse when
`A` carries a compatible `K`-module structure over a division ring `K`. -/
theorem exists_leftInverse_pi_baseChange_of_flat [Module.Flat R A] {κ : Type*} [Finite κ]
    {N : κ → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i : κ, M →ₗ[R] N i) (hf : Function.Injective (LinearMap.pi f)) :
    ∃ Ψ : ((i : κ) → A ⊗[R] N i) →ₗ[A] A ⊗[R] M,
      Function.LeftInverse Ψ (LinearMap.pi fun i ↦ (f i).baseChange A) := by
  rw [exists_leftInverse_pi_baseChange_iff_baseChange_pi]
  exact exists_leftInverse_baseChange_of_flat K hf

end DivisionRing

end TauCeti
