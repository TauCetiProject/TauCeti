/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Dynamics.PeriodicPts.Defs
import TauCeti.Dynamics.PeriodicPts.Finite

/-!
# Orbit transport of self-adjointness in star monoids

In constructing global norm roots over a CM field, one needs local unit and self-adjointness
witnesses at every place in a finite family permuted by an automorphism `σ`. The results in this
file reduce that family-wide local self-adjointness problem to a full-period witness at each point,
selecting nontrivial multipliers only at one representative of each orbit (for example, one prime
factor per `σ`-orbit) and transporting the unit and self-adjointness conditions step-by-step along
the remaining points of each orbit.

Concretely, using the periodic-orbit representative/index parameterization
`Function.exists_periodicOrbit_representative_index`,
`TauCeti.exists_isSelfAdjoint_along_periodicOrbits` (and its finite-permutation specialization
`Equiv.exists_isSelfAdjoint_along_orbits`) handles any family of maps `θ a : B → A a` into star
monoids intertwining `T : B → B` with unit-preserving transition maps `φ a : A a → A (f a)`.
Given a full-period witness `y : Y a`, `b : B` at every `a` with `θ a b` a unit and
`star (θ a b) * ((ι a y).val * θ a (T^[minimalPeriod f a] b))` self-adjoint, the construction
uses the witness and multiplier `y` only at the chosen representative of each orbit and sets the
multiplier to `1` elsewhere, producing local targets `c a` such that any `b : B` matching `c a`
under `θ a` for all `a` makes `(ι a (y a)).val * θ a (T b)` a unit and
`star (θ a b) * ((ι a (y a)).val * θ a (T b))` self-adjoint at every `a`.

## Attribution

Adapted and generalized from `New.exists_isSelfAdjoint_along_orbits` in
`src/Lib/GaloisRep/BaseChange/GlobalRoot.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti

/-- Transport of units and self-adjointness along the periodic orbits of `f : α → α`. Suppose
`θ a : B → A a` reads `B` in a star monoid `A a` and satisfies `θ (f a) (T b) = φ a (θ a b)` for
unit-preserving maps `φ a : A a → A (f a)`. If at each `a` there exist `y : Y a` and `b : B` with
`θ a b` a unit and `star (θ a b) * ((ι a y).val * θ a (T^[minimalPeriod f a] b))` self-adjoint,
then there exist `y : ∀ a, Y a` and `c : α → B` such that any `b : B` agreeing with `c a` under
`θ a` for all `a` makes `(ι a (y a)).val * θ a (T b)` a unit and
`star (θ a b) * ((ι a (y a)).val * θ a (T b))` self-adjoint at every `a`. -/
theorem exists_isSelfAdjoint_along_periodicOrbits {α B : Type*} {A Y : α → Type*}
    [∀ a : α, Monoid (A a)] [∀ a : α, StarMul (A a)] [∀ a : α, MulOneClass (Y a)]
    {f : α → α} (hf : ∀ a : α, a ∈ Function.periodicPts f)
    (θ : ∀ a : α, B → A a) (ι : ∀ a : α, Y a →* (A a)ˣ)
    (φ : ∀ a : α, A a → A (f a)) (hφ : ∀ (a : α) {x : A a}, IsUnit x → IsUnit (φ a x))
    {T : B → B} (hT : ∀ (a : α) (b : B), θ (f a) (T b) = φ a (θ a b))
    (h_period : ∀ a : α, ∃ (y : Y a) (b : B), IsUnit (θ a b) ∧
      IsSelfAdjoint (star (θ a b) * ((ι a y).val * θ a (T^[Function.minimalPeriod f a] b)))) :
    ∃ (y : ∀ a : α, Y a) (c : α → B), ∀ b : B, (∀ a : α, θ a b = θ a (c a)) → ∀ a : α,
      IsUnit ((ι a (y a)).val * θ a (T b)) ∧
        IsSelfAdjoint (star (θ a b) * ((ι a (y a)).val * θ a (T b))) := by
  classical
  choose y b₀ b₀_unit b₀_adj using h_period
  obtain ⟨r, j, r_f, j_lt, hr, j_succ⟩ := Function.exists_periodicOrbit_representative_index hf
  refine ⟨fun a ↦ if j a = 0 then y a else 1, fun a ↦ T^[j a] (b₀ (r a)), fun b hb a ↦ ?_⟩
  obtain ⟨a, -, rfl⟩ := (Function.bijOn_periodicPts f).surjOn (hf a)
  have T_unit (i : ℕ) : IsUnit (θ (f^[i] (r a)) (T^[i] (b₀ (r a)))) := by
    induction i with
    | zero => exact b₀_unit _
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hT]
      exact hφ _ ih
  have f_eq : f a = f^[j a + 1] (r a) := by rw [Function.iterate_succ_apply', ← hr]
  have T_eq : θ (f a) (T b) = θ (f a) (T^[j a + 1] (b₀ (r a))) := by
    rw [hT, hb, ← hT, Function.iterate_succ_apply']
  have T_succ_unit : IsUnit (θ (f a) (T^[j a + 1] (b₀ (r a)))) := by
    rw [f_eq]
    exact T_unit _
  dsimp only at hb ⊢
  rw [T_eq, hb, r_f]
  refine ⟨(Units.isUnit _).mul T_succ_unit, ?_⟩
  obtain h_eq | h_lt := Nat.eq_or_lt_of_le (j_lt a)
  · have hj : j (f a) = 0 := by rw [j_succ, Nat.add_one, h_eq, Nat.mod_self]
    have h_back : f a = r a := by rw [f_eq, Nat.add_one, h_eq, Function.iterate_minimalPeriod]
    rw [ite_eq_left hj, hj, Nat.add_one, h_eq, h_back]
    exact b₀_adj (r a)
  · have hj : j (f a) = j a + 1 := by rw [j_succ, Nat.mod_eq_of_lt h_lt]
    rw [hj, ite_eq_right (Nat.succ_ne_zero _), map_one, Units.val_one, one_mul]
    exact .star_mul_self _

end TauCeti

namespace Equiv

/-- Specialization of `TauCeti.exists_isSelfAdjoint_along_periodicOrbits` to a permutation
`τ : α ≃ α` of a finite type and affine-multiplicative transition maps
`θ (τ a) (T b) = u (τ a) * g a (θ a b)`. -/
theorem exists_isSelfAdjoint_along_orbits {α B : Type*} [Finite α] {A Y : α → Type*}
    [∀ a : α, Monoid (A a)] [∀ a : α, StarMul (A a)] [∀ a : α, MulOneClass (Y a)]
    (τ : α ≃ α) (θ : ∀ a : α, B → A a) (ι : ∀ a : α, Y a →* (A a)ˣ)
    (g : ∀ a : α, A a →* A (τ a)) {u : ∀ a : α, A a} (hu : ∀ a : α, IsUnit (u a))
    {T : B → B} (hT : ∀ (a : α) (b : B), θ (τ a) (T b) = u (τ a) * g a (θ a b))
    (h_period : ∀ a : α, ∃ (y : Y a) (b : B), IsUnit (θ a b) ∧
      IsSelfAdjoint (star (θ a b) * ((ι a y).val * θ a (T^[Function.minimalPeriod τ a] b)))) :
    ∃ (y : ∀ a : α, Y a) (c : α → B), ∀ b : B, (∀ a : α, θ a b = θ a (c a)) → ∀ a : α,
      IsUnit ((ι a (y a)).val * θ a (T b)) ∧
        IsSelfAdjoint (star (θ a b) * ((ι a (y a)).val * θ a (T b))) :=
  TauCeti.exists_isSelfAdjoint_along_periodicOrbits
    (fun a ↦ τ.injective.mem_periodicPts a) θ ι (fun a x ↦ u (τ a) * g a x)
    (fun a _ hx ↦ (hu (τ a)).mul (hx.map (g a))) hT h_period

end Equiv
