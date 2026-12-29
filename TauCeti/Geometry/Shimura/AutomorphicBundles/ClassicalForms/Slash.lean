/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.SlashActions
public import TauCeti.Algebra.Group.AutomorphyFactor.Basic

import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# The slash action of an automorphy factor

Let a monoid `G` act on the left on `X`, let a group `H` act distributively on an additive monoid
`V`, and let `J : β → AutomorphyFactor G X H` be a family of automorphy factors indexed by weights
`k : β`. This file constructs the slash action of `J` on functions `X → V`,

`(f ∣[k] g) x = (J k g x)⁻¹ • f (g • x)`,

as an instance of Mathlib's `SlashAction`
(`TauCeti.AutomorphicBundles.slashActionOfAutomorphyFactor`). It is a right action,
`f ∣[k] (g * h) = (f ∣[k] g) ∣[k] h`, which is where the shifted base point of the cocycle law is
needed. A function is invariant under the weight-`k` slash action exactly when it
satisfies the transformation law `f (g • x) = J k g x • f x`, that is, when it is a section of
`J k`. Changing the frame of every `J k` by `u` intertwines the two slash actions with
multiplication by `u`.

For the scalar factor `J g τ = c τ + d` of `g = [a, b; c, d] ∈ SL(2, R)` acting on the upper
half-plane, with values in `ℂˣ` (`TauCeti.AutomorphicBundles.denomAutomorphyFactor`), the slash
action of its powers `k ↦ J ^ k` on `ℍ → ℂ` is Mathlib's weight-`k` slash action of `SL(2, ℤ)`
(`TauCeti.AutomorphicBundles.slashActionOfAutomorphyFactor_denom`). The slash action of the full
group `GL(2, ℝ)` is not of this form: for matrices of negative determinant it involves complex
conjugation, which no `ℂ`-linear factor reproduces.

## References

* Kai-Wen Lan, *An example-based introduction to Shimura varieties*, §4.2.7, p. 49.
-/

public section

open scoped ModularForm MatrixGroups

namespace TauCeti.AutomorphicBundles

section Slash

variable {β G X H V : Type*} [Monoid G] [MulAction G X] [Group H] [AddMonoid V]
  [DistribMulAction H V]

/-- The slash action `(f ∣[k] g) x = (J k g x)⁻¹ • f (g • x)` of a family `J` of automorphy factors,
indexed by weights `k : β`, on functions `X → V`. -/
@[instance_reducible]
def slashActionOfAutomorphyFactor (J : β → AutomorphyFactor G X H) :
    SlashAction β G (X → V) where
  map k g f x := (J k g x)⁻¹ • f (g • x)
  zero_slash k g := by ext; simp
  slash_one k f := by ext; simp
  slash_mul k g h f := by ext; simp [mul_smul]
  add_slash k g f f' := by ext; simp [smul_add]

@[simp]
theorem slashActionOfAutomorphyFactor_map_apply (J : β → AutomorphyFactor G X H) (k : β) (g : G)
    (f : X → V) (x : X) :
    (slashActionOfAutomorphyFactor J).map k g f x = (J k g x)⁻¹ • f (g • x) := (rfl)

/-- A function is fixed by the weight-`k` slash action of `g` if and only if it satisfies the
transformation law `f (g • x) = J k g x • f x` at every point. -/
theorem slashActionOfAutomorphyFactor_map_eq_self_iff (J : β → AutomorphyFactor G X H) (k : β)
    (g : G) (f : X → V) :
    (slashActionOfAutomorphyFactor J).map k g f = f ↔ ∀ x, f (g • x) = J k g x • f x := by
  simp only [funext_iff, slashActionOfAutomorphyFactor_map_apply, inv_smul_eq_iff]

/-- A function is invariant under the weight-`k` slash action if and only if it satisfies the
transformation law `f (g • x) = J k g x • f x`, that is, if it is a section of `J k`
(`TauCeti.AutomorphicBundles.AutomorphyFactor.mem_sections_iff`). -/
theorem slashActionOfAutomorphyFactor_invariant_iff (J : β → AutomorphyFactor G X H) (k : β)
    (f : X → V) :
    (∀ g, (slashActionOfAutomorphyFactor J).map k g f = f) ↔
      ∀ g x, f (g • x) = J k g x • f x :=
  forall_congr' fun g ↦ slashActionOfAutomorphyFactor_map_eq_self_iff J k g f

/-- The slash action commutes with every scalar action on the coefficients that commutes with the
action of `H`; for `H = V ≃ₗ[R] V` it is `R`-linear. -/
theorem slashActionOfAutomorphyFactor_map_smul {R : Type*} [SMul R V] [SMulCommClass H R V]
    (J : β → AutomorphyFactor G X H) (k : β) (g : G) (r : R) (f : X → V) :
    (slashActionOfAutomorphyFactor J).map k g (r • f) =
      r • (slashActionOfAutomorphyFactor J).map k g f :=
  funext fun _ ↦ smul_comm _ _ _

/-- For the trivial factor the slash action is precomposition with the action on the base. -/
theorem slashActionOfAutomorphyFactor_map_of_eq_one {J : β → AutomorphyFactor G X H} {k : β}
    (hJ : J k = 1) (g : G) (f : X → V) :
    (slashActionOfAutomorphyFactor J).map k g f = fun x ↦ f (g • x) :=
  funext fun x ↦ by simp [slashActionOfAutomorphyFactor_map_apply, hJ]

/-- Changing the frame of each factor `J k` by `u k` intertwines the two slash actions with
multiplication by `u k`: slashing `x ↦ u k x • f x` for the frame-changed family gives
`x ↦ u k x • (f ∣[k] g) x`. -/
theorem slashActionOfAutomorphyFactor_changeFrame_map (J : β → AutomorphyFactor G X H)
    (u : β → X → H) (k : β) (g : G) (f : X → V) :
    (slashActionOfAutomorphyFactor fun k ↦ (J k).changeFrame (u k)).map k g
        (fun x ↦ u k x • f x) =
      fun x ↦ u k x • (slashActionOfAutomorphyFactor J).map k g f x :=
  funext fun x ↦ by simp [slashActionOfAutomorphyFactor_map_apply, mul_smul]

end Slash

/-- A linear map commutes with a slash transform defined by unit-valued automorphy factors. -/
theorem _root_.LinearMap.comp_slash {R β G X V W : Type*} [Semiring R] [Monoid G]
    [MulAction G X] [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    (L : V →ₗ[R] W) (J : β → AutomorphicBundles.AutomorphyFactor G X Rˣ)
    (k : β) (g : G) (F : X → V) :
    (fun x ↦ L ((AutomorphicBundles.slashActionOfAutomorphyFactor J).map k g F x)) =
      (AutomorphicBundles.slashActionOfAutomorphyFactor J).map k g (fun x ↦ L (F x)) := by
  funext x
  simp [AutomorphicBundles.slashActionOfAutomorphyFactor_map_apply, Units.smul_def]

/-! ### The modular automorphy factor -/

section Modular

open _root_.UpperHalfPlane Matrix.SpecialLinearGroup

/-- The scalar automorphy factor `(g, τ) ↦ c τ + d` of `g = [a, b; c, d] ∈ SL(2, R)` acting on the
upper half-plane, with values in `ℂˣ`. -/
noncomputable def denomAutomorphyFactor (R : Type*) [CommRing R] [Algebra R ℝ] :
    AutomorphyFactor SL(2, R) ℍ ℂˣ where
  toFun g τ := Units.mk0 (denom (mapGL ℝ g) τ) (denom_ne_zero _ _)
  map_one' τ := by ext; simp [denom_one]
  map_mul' g h τ := Units.ext <| denom_mapGL_mul g h τ

@[simp]
theorem coe_denomAutomorphyFactor_apply (R : Type*) [CommRing R] [Algebra R ℝ] (g : SL(2, R))
    (τ : ℍ) : (denomAutomorphyFactor R g τ : ℂ) = denom (mapGL ℝ g) τ := (rfl)

/-- The slash action of the powers of the modular factor `c τ + d` is Mathlib's weight-`k` slash
action of `SL(2, ℤ)` on `ℍ → ℂ`. -/
theorem slashActionOfAutomorphyFactor_denom (k : ℤ) (g : SL(2, ℤ)) (f : ℍ → ℂ) :
    (slashActionOfAutomorphyFactor fun k : ℤ ↦ denomAutomorphyFactor ℤ ^ k).map k g f =
      f ∣[k] g := by
  funext τ
  simp [slashActionOfAutomorphyFactor_map_apply, ModularForm.SL_slash_apply, Units.smul_def,
    ← coe_GL_eq_mapGL, mul_comm]

end Modular

end TauCeti.AutomorphicBundles
