/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Evaluation after the action of a unit

For an algebra representation `ρ` on a reflexive module `V`, a unit `g` acts by a linear
automorphism via `LinearMap.GeneralLinearGroup.generalLinearEquiv`. Composing it with
`Module.evalEquiv` gives `AlgHom.unitEvalEquiv`, the linear
equivalence `v ↦ (φ ↦ φ(ρ(g)v))` from `V` to its double dual. A linear map intertwining the
action of `g` commutes with this comparison by `LinearMap.unitEvalEquiv_natural`.
-/

public noncomputable section

open Module

namespace AlgHom

variable {R H V : Type*} [CommSemiring R] [Semiring H] [Algebra R H]
  [AddCommMonoid V] [Module R V] [Module.IsReflexive R V]

/-- The linear equivalence with the double dual obtained by acting by `g` before evaluation. -/
def unitEvalEquiv (ρ : H →ₐ[R] Module.End R V) (g : Hˣ) :
    V ≃ₗ[R] Dual R (Dual R V) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv R V (Units.map ρ.toMonoidHom g)).trans
    (Module.evalEquiv R V)

/-- The double-dual comparison sends `v` to the functional `φ ↦ φ(gv)`. -/
@[simp]
theorem unitEvalEquiv_apply (ρ : H →ₐ[R] Module.End R V) (g : Hˣ) (v : V)
    (φ : Dual R V) : ρ.unitEvalEquiv g v φ = φ (ρ (g : H) v) := (rfl)

/-- The inverse comparison evaluates the double functional, then acts by `g⁻¹`. -/
@[simp]
theorem unitEvalEquiv_symm_apply (ρ : H →ₐ[R] Module.End R V) (g : Hˣ)
    (Φ : Dual R (Dual R V)) :
    (ρ.unitEvalEquiv g).symm Φ = ρ (↑g⁻¹ : H) ((Module.evalEquiv R V).symm Φ) := (rfl)

end AlgHom

namespace LinearMap

/-- Evaluation after a fixed unit is natural in maps intertwining that unit's action. -/
theorem unitEvalEquiv_natural {R H V W : Type*} [CommSemiring R] [Semiring H] [Algebra R H]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    [Module.IsReflexive R V] [Module.IsReflexive R W]
    {ρ : H →ₐ[R] Module.End R V} {σ : H →ₐ[R] Module.End R W} (f : V →ₗ[R] W) (g : Hˣ) (v : V)
    (hf : f (ρ (g : H) v) = σ (g : H) (f v)) :
    f.dualMap.dualMap (ρ.unitEvalEquiv g v) = σ.unitEvalEquiv g (f v) := by
  ext φ
  simp [hf]

end LinearMap
