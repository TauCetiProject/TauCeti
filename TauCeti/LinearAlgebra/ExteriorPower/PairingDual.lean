/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.RingTheory.Finiteness.Projective
public import TauCeti.Logic.Function.Basic
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Exterior powers of the dual of a finite projective module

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

## Main declarations

* `exteriorPower.pairingDual_comp_map_dualMap`: naturality of the pairing.
* `exteriorPower.toDualBilin`: the alternating form on the dual induced by an exterior two-form.
* `exteriorPower.bijective_pairingDual_of_projective`: the pairing is bijective for finite
  projective modules.
* `exteriorPower.pairingDualEquiv`: the resulting isomorphism `⋀ⁿ (M^*) ≃ₗ[R] (⋀ⁿ M)^*`.
* `exteriorPower.toDualAlternatingEquiv`: two-forms are equivalent to alternating forms on the
  dual of a finite projective module.
* `exteriorPower.pairingDual_zero`, `exteriorPower.pairingDual_one`: the pairing in degrees zero
  and one.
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

namespace exteriorPower

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **Naturality of the exterior power pairing.** For `f : M →ₗ[R] N`, pairing `⋀ⁿ (f^*) ω` with
`⋀ⁿ M` is pairing `ω` with `⋀ⁿ N` after `⋀ⁿ f`. -/
theorem pairingDual_comp_map_dualMap (n : ℕ) (f : M →ₗ[R] N) :
    pairingDual R M n ∘ₗ map n f.dualMap = (map n f).dualMap ∘ₗ pairingDual R N n := by
  refine linearMap_ext (AlternatingMap.ext fun φ ↦ linearMap_ext (AlternatingMap.ext fun v ↦ ?_))
  simp [Function.comp_def]

private def toDualAlternating (ω : ⋀[R]^2 M) : (Module.Dual R M) [⋀^Fin 2]→ₗ[R] R :=
  ((LinearMap.applyₗ ω).comp (pairingDual R M 2)).compAlternatingMap (ιMulti R 2)

/-- The alternating bilinear form on `Module.Dual R M` induced by an exterior two-form
`ω : ⋀[R]^2 M` via the canonical pairing `pairingDual R M 2`. -/
def toDualBilin (ω : ⋀[R]^2 M) : LinearMap.BilinForm R (Module.Dual R M) :=
  (toDualAlternating ω).toMultilinearMap.toBilinMap

/-- Evaluation of the induced bilinear form by pairing with a wedge of dual vectors. -/
theorem toDualBilin_apply (ω : ⋀[R]^2 M) (φ ψ : Module.Dual R M) :
    toDualBilin ω φ ψ = pairingDual R M 2 (ιMulti R 2 ![φ, ψ]) ω := by
  simp [toDualBilin, toDualAlternating]

/-- Evaluating `toDualBilin` on a pure bivector `u ∧ v`. -/
@[simp] theorem toDualBilin_ιMulti_two (u v : M) (φ ψ : Module.Dual R M) :
    toDualBilin (ιMulti R 2 ![u, v]) φ ψ = φ u * ψ v - ψ u * φ v := by
  simp [toDualBilin_apply, pairingDual_ιMulti_ιMulti, Matrix.det_fin_two, mul_comm]

/-- `toDualBilin ω` is alternating (`IsAlt`). -/
theorem toDualBilin_isAlt (ω : ⋀[R]^2 M) : (toDualBilin ω).IsAlt :=
  (toDualAlternating ω).isAlt_toBilinMap

/-- `toDualBilin ω` vanishes on the diagonal. -/
@[simp] theorem toDualBilin_self (ω : ⋀[R]^2 M) (φ : Module.Dual R M) :
    toDualBilin ω φ φ = 0 := toDualBilin_isAlt ω φ

/-- `toDualBilin ω` is skew-symmetric. -/
theorem toDualBilin_swap (ω : ⋀[R]^2 M) (φ ψ : Module.Dual R M) :
    toDualBilin ω ψ φ = -toDualBilin ω φ ψ :=
  ((toDualBilin_isAlt ω).neg φ ψ).symm

/-- `toDualBilin` sends `0` to `0`. -/
@[simp] theorem toDualBilin_zero : toDualBilin (0 : ⋀[R]^2 M) = 0 := by
  ext; simp [toDualBilin_apply]

/-- `toDualBilin` is additive in the two-form. -/
@[simp] theorem toDualBilin_add (ω₁ ω₂ : ⋀[R]^2 M) :
    toDualBilin (ω₁ + ω₂) = toDualBilin ω₁ + toDualBilin ω₂ := by ext; simp [toDualBilin_apply]

/-- `toDualBilin` is `R`-homogeneous in the two-form. -/
@[simp] theorem toDualBilin_smul (c : R) (ω : ⋀[R]^2 M) :
    toDualBilin (c • ω) = c • toDualBilin ω := by ext; simp [toDualBilin_apply]

/-- Naturality of `toDualBilin` under `exteriorPower.map 2 f`. -/
theorem toDualBilin_map (f : M →ₗ[R] N) (ω : ⋀[R]^2 M) :
    toDualBilin (map 2 f ω) = (toDualBilin ω).comp f.dualMap f.dualMap := by
  ext φ ψ
  have h := LinearMap.congr_fun₂ (pairingDual_comp_map_dualMap 2 f) (ιMulti R 2 ![φ, ψ]) ω
  have hcomp : f.dualMap ∘ ![φ, ψ] = ![f.dualMap φ, f.dualMap ψ] := by
    funext i
    fin_cases i <;> rfl
  simpa only [LinearMap.comp_apply, LinearMap.dualMap_apply, toDualBilin_apply,
    LinearMap.BilinForm.comp_apply, map_apply_ιMulti, hcomp] using h.symm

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

/-- An exterior two-form on a finite projective module is equivalent to an alternating form
on its dual. -/
def toDualAlternatingEquiv [Module.Finite R M] [Module.Projective R M] :
    (⋀[R]^2 M) ≃ₗ[R] (Module.Dual R M) [⋀^Fin 2]→ₗ[R] R :=
  (Module.evalEquiv R (⋀[R]^2 M)).trans
    ((pairingDualEquiv R M 2).dualMap.trans alternatingMapLinearEquiv.symm)

/-- Evaluating the alternating form corresponding to a bivector on two dual vectors. -/
@[simp] theorem toDualAlternatingEquiv_apply [Module.Finite R M] [Module.Projective R M]
    (ω : ⋀[R]^2 M) (φ ψ : Module.Dual R M) :
    toDualAlternatingEquiv ω ![φ, ψ] = toDualBilin ω φ ψ := by
  simp [toDualAlternatingEquiv, toDualBilin_apply, LinearEquiv.dualMap_apply, pairingDualEquiv]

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
