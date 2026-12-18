/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
public import Mathlib.RingTheory.Finiteness.Projective
public import TauCeti.LinearAlgebra.TensorProduct.Basic
public import TauCeti.Logic.Function.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Exterior powers of the dual of a projective module

Mathlib's pairing `exteriorPower.pairingDual R M n : ⋀ⁿ (M^*) →ₗ[R] (⋀ⁿ M)^*` sends
`φ₁ ∧ ⋯ ∧ φₙ` to the form `v₁ ∧ ⋯ ∧ vₙ ↦ det (φⱼ vᵢ)`, and Mathlib proves it bijective for finite
free modules (`exteriorPower.bijective_pairingDual`). This file shows that it is bijective for every
finite projective module, that is, for every finite locally free module, which need not be free.

The pairing is natural: for `f : M →ₗ[R] N`, pulling back along `⋀ⁿ f` after pairing is pairing
after `⋀ⁿ (f^*)` (`exteriorPower.pairingDual_comp_map_dualMap`). A finite projective module `M` is
a retract of a finite free module `F` (`Module.Finite.exists_comp_eq_id_of_projective`), and by
naturality the pairing of `M` is then a retract of the pairing of `F`, which is bijective.

In top degree `n = r` for a module of constant rank `r` this is the identification
`det (M^*) ≃ (det M)^*` of the determinant of the dual with the dual of the determinant.

Without finiteness, for any projective `M` and any module `P`, the pairings with wedges
`f₁ ∧ ⋯ ∧ fₙ` of linear forms on `M` still detect zero in `P ⊗ ⋀ⁿ M`
(`exteriorPower.tensor_eq_zero_of_forall_tensorComponent_pairingDual_ιMulti`). The proof passes
to a free module `F` having `M` as a retract, where the coordinates of `⋀ⁿ F` in the basis of
wedges of basis vectors are such pairings.

## Main declarations

* `exteriorPower.pairingDual_comp_map_dualMap`: naturality of the pairing.
* `exteriorPower.bijective_pairingDual_of_projective`: the pairing is bijective for finite
  projective modules.
* `exteriorPower.pairingDualEquiv`: the resulting isomorphism `⋀ⁿ (M^*) ≃ₗ[R] (⋀ⁿ M)^*`.
* `exteriorPower.pairingDual_zero`, `exteriorPower.pairingDual_one`: the pairing in degrees zero
  and one.
* `exteriorPower.tensor_eq_zero_of_forall_tensorComponent_pairingDual_ιMulti`: for projective
  `M`, the pairings with wedges of linear forms detect zero in `P ⊗ ⋀ⁿ M`.
* `exteriorPower.subsingleton_linearMap_of_span_eq_top_of_card_lt`: linear maps out of, and in
  particular the dual of, an exterior power of degree above the size of a finite spanning family
  vanish.

## References

* N. Bourbaki, *Algebra I*, Chapter III, §11 (duality in the exterior algebra of
  finite projective modules).
-/

public section

noncomputable section

open Module
open scoped TensorProduct

namespace exteriorPower

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **Naturality of the exterior power pairing.** For `f : M →ₗ[R] N`, pairing `⋀ⁿ (f^*) ω` with
`⋀ⁿ M` is pairing `ω` with `⋀ⁿ N` after `⋀ⁿ f`. -/
theorem pairingDual_comp_map_dualMap (n : ℕ) (f : M →ₗ[R] N) :
    pairingDual R M n ∘ₗ map n f.dualMap = (map n f).dualMap ∘ₗ pairingDual R N n := by
  refine linearMap_ext (AlternatingMap.ext fun φ ↦ linearMap_ext (AlternatingMap.ext fun v ↦ ?_))
  simp [Function.comp_def]

/-- **The exterior power pairing of a finite projective module is perfect**: `⋀ⁿ (M^*)` is the
dual of `⋀ⁿ M` through `φ₁ ∧ ⋯ ∧ φₙ ↦ (v₁ ∧ ⋯ ∧ vₙ ↦ det (φⱼ vᵢ))`. This extends Mathlib's
`exteriorPower.bijective_pairingDual` from finite free to finite projective modules. -/
theorem bijective_pairingDual_of_projective [Module.Finite R M] [Module.Projective R M] (n : ℕ) :
    Function.Bijective (pairingDual R M n) := by
  -- `M` is a retract `p ∘ₗ s = id` of `F = Fin k → R`, and so is the pairing of `M` of that of
  -- `F` by naturality.
  obtain ⟨k, p, s, -, -, hps⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  refine Function.bijective_of_retract (a := map n p.dualMap) (b := (map n p).dualMap)
    (c := map n s.dualMap) (d := (map n s).dualMap) (bijective_pairingDual R (Fin k → R) n)
    (LinearMap.congr_fun (pairingDual_comp_map_dualMap n p))
    (LinearMap.congr_fun (pairingDual_comp_map_dualMap n s)) (fun x ↦ ?_) (fun φ ↦ ?_) <;>
  simp [← LinearMap.comp_apply, ← map_comp, LinearMap.dualMap_comp_dualMap, hps]

variable (R M) in
/-- **The exterior power of the dual of a finite projective module is the dual of its exterior
power**: `⋀ⁿ (M^*) ≃ (⋀ⁿ M)^*`, sending `φ₁ ∧ ⋯ ∧ φₙ` to `v₁ ∧ ⋯ ∧ vₙ ↦ det (φⱼ vᵢ)`
(`exteriorPower.pairingDualEquiv_ιMulti_ιMulti`). In top degree this is `det (M^*) ≃ (det M)^*`. -/
def pairingDualEquiv [Module.Finite R M] [Module.Projective R M] (n : ℕ) :
    ⋀[R]^n (Dual R M) ≃ₗ[R] Dual R (⋀[R]^n M) :=
  .ofBijective _ (bijective_pairingDual_of_projective n)

/-- The isomorphism `exteriorPower.pairingDualEquiv` is the pairing `exteriorPower.pairingDual`. -/
@[simp]
theorem coe_pairingDualEquiv [Module.Finite R M] [Module.Projective R M] (n : ℕ) :
    ⇑(pairingDualEquiv R M n) = pairingDual R M n :=
  (rfl)

/-- The linear map underlying `exteriorPower.pairingDualEquiv` is the pairing
`exteriorPower.pairingDual`. -/
@[simp]
theorem toLinearMap_pairingDualEquiv [Module.Finite R M] [Module.Projective R M] (n : ℕ) :
    (pairingDualEquiv R M n).toLinearMap = pairingDual R M n :=
  (rfl)

/-- `exteriorPower.pairingDualEquiv` pairs `φ₁ ∧ ⋯ ∧ φₙ` with `v₁ ∧ ⋯ ∧ vₙ` to `det (φⱼ vᵢ)`. -/
theorem pairingDualEquiv_ιMulti_ιMulti [Module.Finite R M] [Module.Projective R M] {n : ℕ}
    (φ : Fin n → Dual R M) (v : Fin n → M) :
    pairingDualEquiv R M n (ιMulti R n φ) (ιMulti R n v) = (Matrix.of fun i j ↦ φ j (v i)).det := by
  rw [coe_pairingDualEquiv, pairingDual_ιMulti_ιMulti]

/-- In degree one, the exterior power pairing is evaluation under `exteriorPower.oneEquiv`. -/
@[simp]
theorem pairingDual_one (φ : ⋀[R]^1 (Dual R M)) (v : ⋀[R]^1 M) :
    pairingDual R M 1 φ v = oneEquiv R (Dual R M) φ (oneEquiv R M v) := by
  obtain ⟨φ, rfl⟩ := (oneEquiv R (Dual R M)).symm.surjective φ
  obtain ⟨v, rfl⟩ := (oneEquiv R M).symm.surjective v
  simp [oneEquiv_symm_apply, pairingDual_ιMulti_ιMulti]

/-- In degree zero, the exterior power pairing is multiplication under `exteriorPower.zeroEquiv`. -/
@[simp]
theorem pairingDual_zero (φ : ⋀[R]^0 (Dual R M)) (v : ⋀[R]^0 M) :
    pairingDual R M 0 φ v = zeroEquiv R (Dual R M) φ * zeroEquiv R M v := by
  obtain ⟨a, rfl⟩ := (zeroEquiv R (Dual R M)).symm.surjective φ
  obtain ⟨b, rfl⟩ := (zeroEquiv R M).symm.surjective v
  simp [zeroEquiv_symm_apply, pairingDual_ιMulti_ιMulti, mul_comm]

/-- **Pairings with wedges of linear forms detect zero tensors.** For a projective module `M` and
any module `P`, an element `y` of `P ⊗ ⋀ⁿ M` is zero as soon as its contraction against the pairing
with every wedge `f₁ ∧ ⋯ ∧ fₙ` of linear forms on `M` is zero. No finiteness of `M` is needed. -/
theorem tensor_eq_zero_of_forall_tensorComponent_pairingDual_ιMulti {P : Type*} [AddCommGroup P]
    [Module R P] [Module.Projective R M] {n : ℕ} {y : P ⊗[R] ⋀[R]^n M}
    (h : ∀ f : Fin n → Dual R M,
      LinearMap.tensorComponent (pairingDual R M n (ιMulti R n f)) y = 0) :
    y = 0 := by
  classical
  -- `M` is a retract `p ∘ₗ s = id` of the free module `F = M →₀ R`, so it suffices that the image
  -- of `y` in `P ⊗ ⋀ⁿ F` vanishes.
  obtain ⟨s, hs⟩ := Module.projective_def'.mp (inferInstance : Module.Projective R M)
  suffices hy : (map n s).lTensor P y = 0 by
    have := congrArg ((map n (Finsupp.linearCombination R id)).lTensor P) hy
    rwa [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← map_comp, hs, map_id,
      LinearMap.lTensor_id, LinearMap.id_apply, map_zero] at this
  -- The coordinates of `⋀ⁿ F` in the basis of wedges of basis vectors are pairings with wedges of
  -- coordinate forms (`exteriorPower.basis_coord`), which pull back along `⋀ⁿ s` to pairings with
  -- wedges of linear forms on `M`.
  let b := Finsupp.basisSingleOne (R := R) (ι := M)
  let : LinearOrder M := linearOrderOfSTO WellOrderingRel
  apply (TensorProduct.equivFinsuppOfBasisRight (b.exteriorPower n)).injective
  ext t
  have hcoord : (b.exteriorPower n).coord t ∘ₗ map n s = pairingDual R M n
      (ιMulti R n (s.dualMap ∘ b.coord ∘ Set.powersetCard.ofFinEmbEquiv.symm t)) := by
    rw [basis_coord, ιMultiDual, ιMulti_family, ← LinearMap.dualMap_apply', ← LinearMap.comp_apply,
      ← pairingDual_comp_map_dualMap, LinearMap.comp_apply, map_apply_ιMulti]
  rw [TensorProduct.equivFinsuppOfBasisRight_apply_eq_tensorComponent,
    LinearMap.tensorComponent_lTensor, hcoord, map_zero, zero_apply]
  exact h _

/-- **Linear maps out of a high exterior power vanish.** If `M` is spanned by a finite family `g`,
then every linear map `⋀ⁿ M →ₗ[R] P` is zero once `n` exceeds the size of `g`; taking `P = R`, so
is the dual of `⋀ⁿ M`. -/
theorem subsingleton_linearMap_of_span_eq_top_of_card_lt {P : Type*} [AddCommMonoid P]
    [Module R P] {ι : Type*} [Finite ι] (g : ι → M) (hg : Submodule.span R (Set.range g) = ⊤)
    {n : ℕ} (hn : Nat.card ι < n) :
    Subsingleton (⋀[R]^n M →ₗ[R] P) :=
  have := subsingleton_of_span_eq_top_of_card_lt g hg n hn
  inferInstance

end exteriorPower
