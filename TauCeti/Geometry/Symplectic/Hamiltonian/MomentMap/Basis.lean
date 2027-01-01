/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Momentum maps in a basis of the Lie algebra

A momentum map of an action of a Lie algebra `𝔤` has values in `𝔤*`
(`TauCeti.SmoothTwoForm.IsMomentMap`), while the momentum map of an integrable system is a tuple
`M → (ι → ℝ)` of Poisson-commuting functions (`TauCeti.SmoothTwoForm.IsMomentumMap`). A basis `b` of
`𝔤`, indexed by `ι`, turns a map `μ : M → 𝔤*` into the tuple of its components
`x ↦ (μ x (b i))ᵢ` (`Module.Basis.momentumMap`). For abelian `𝔤` and vanishing cocycle this turns
the first notion into the second (`TauCeti.SmoothTwoForm.IsMomentMap.isMomentumMap_momentumMap`).

The definition uses neither the bracket of `𝔤` nor the real numbers, so it is stated for a map
`μ : X → V*` to the dual of a module `V` over a semiring `R`. No finiteness is assumed: every tuple
`F : X → ι → R` comes from exactly one map `X → V*`, by `Module.Basis.momentumMap_injective` and
`Module.Basis.momentumMap_constr`.
-/

public section

namespace Module.Basis

variable {R V ι X Y : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- The **momentum map in a basis**: the components `x ↦ (μ x (b i))ᵢ` of a map `μ : X → V*` to the
dual of a module, in a basis `b` of the module. -/
@[expose] noncomputable def momentumMap (b : Basis ι R V) (μ : X → Dual R V) : X → ι → R :=
  fun x i ↦ μ x (b i)

/-- The momentum map in a basis, as an explicit function. -/
theorem momentumMap_def (b : Basis ι R V) (μ : X → Dual R V) :
    b.momentumMap μ = fun x i ↦ μ x (b i) := rfl

/-- The `i`-th component of `b.momentumMap μ` at `x` is the value of `μ x` at `b i`. -/
@[simp]
theorem momentumMap_apply (b : Basis ι R V) (μ : X → Dual R V) (x : X) (i : ι) :
    b.momentumMap μ x i = μ x (b i) := rfl

/-- Reading a map in a basis is compatible with composition on the right. -/
theorem momentumMap_comp (b : Basis ι R V) (μ : X → Dual R V) (f : Y → X) :
    b.momentumMap (μ ∘ f) = b.momentumMap μ ∘ f := rfl

/-- A map to the dual of a module is determined by its components in a basis. -/
theorem momentumMap_injective (b : Basis ι R V) :
    Function.Injective (b.momentumMap : (X → Dual R V) → X → ι → R) :=
  fun μ ν h ↦ funext fun x ↦ b.ext fun i ↦ by
    rw [← b.momentumMap_apply μ, h, momentumMap_apply]

/-- Every tuple `F : X → ι → R` is the tuple of components of a map to the dual, the map sending `x`
to the functional with the values `F x` on the basis. -/
@[simp]
theorem momentumMap_constr (S : Type*) [Semiring S] [Module S R] [SMulCommClass R S R]
    (b : Basis ι R V) (F : X → ι → R) : b.momentumMap (fun x ↦ b.constr S (F x)) = F := by
  ext x i
  rw [momentumMap_apply, constr_basis]

end Module.Basis
