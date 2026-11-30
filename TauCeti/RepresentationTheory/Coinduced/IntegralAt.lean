/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced
import Mathlib.Tactic.Group

/-!
# Integral coinduced functions at a base point

An integral submodule in the value representation gives an integrality test on coinduced
functions. At base point `a` the value at `x` is tested in the translate of the coefficient
lattice by `x * a`. Right translation carries one such test to another whenever the translation
parameter, expressed relative to the two base points, preserves the coefficient lattice.

This is the integrality convention used for the level-prime lattice comparison in
`New.Data.upOperator_mem_integralFormsAt` of [grh-lean][grh].

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ColengthAtLevel.lean
-/

public section

namespace Representation

variable {O k G H W : Type*} [CommSemiring O] [Semiring k] [Algebra O k]
  [Monoid G] [Group H] [AddCommMonoid W] [Module k W] [Module O W] [IsScalarTower O k W]

/-- Coinduced functions whose value at each `x` belongs to the coefficient lattice transported
by `x * a`, where `a` is the base point. The action `σ` measures the lattice at finite points;
it need not be the action used to impose equivariance under `G`. -/
def coindIntegralAt (σ : Representation k H W) {j : G →* H} {τ : Representation k G W}
    (S : Submodule O W) (a : H) : Submodule O (coindV j τ) :=
  ⨅ x : H, S.comap (((σ (x * a)⁻¹).comp
    ((LinearMap.proj x).comp (coindV j τ).subtype)).restrictScalars O)

/-- Membership in the shifted integral submodule is checked by translating each value back
into the coefficient lattice. -/
@[simp]
theorem mem_coindIntegralAt (σ : Representation k H W) {j : G →* H} {τ : Representation k G W}
    (S : Submodule O W) {a : H} {f : coindV j τ} :
    f ∈ σ.coindIntegralAt S a ↔ ∀ x : H, σ (x * a)⁻¹ (f.val x) ∈ S := by
  simp [coindIntegralAt]

/-- Right translation by `u` sends functions integral at `a` to functions integral at `b`
if `b⁻¹ * u * a` preserves the coefficient lattice. -/
theorem coind_mem_coindIntegralAt (σ : Representation k H W) {j : G →* H}
    {τ : Representation k G W} {S : Submodule O W} {a b u : H} {f : coindV j τ}
    (hf : f ∈ σ.coindIntegralAt S a)
    (hu : Set.MapsTo (σ (b⁻¹ * u * a)) (S : Set W) S) :
    coind j τ u f ∈ σ.coindIntegralAt S b := by
  rw [mem_coindIntegralAt] at hf ⊢
  intro x
  have heq : b⁻¹ * u * a * ((x * u) * a)⁻¹ = (x * b)⁻¹ := by group
  have hm : σ (b⁻¹ * u * a) (σ ((x * u) * a)⁻¹ (f.val (x * u))) ∈ S := hu (hf (x * u))
  simpa only [← mul_apply_eq_comp, ← map_mul, heq, coind_apply_coe_apply] using hm

end Representation
