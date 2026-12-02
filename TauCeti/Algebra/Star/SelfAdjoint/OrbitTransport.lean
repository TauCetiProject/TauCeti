/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Orbit transport of self-adjointness in star monoids

Given a self-map `f : α → α` whose points are all periodic, every orbit can be parameterized by a
representative `r a` and a position `j a < Function.minimalPeriod f (r a)` such that
`a = f^[j a] (r a)` and `j (f a) = (j a + 1) % Function.minimalPeriod f (r a)`
(`TauCeti.exists_periodicOrbit_rep_index`).

Using this orbit parameterization, local unit and self-adjointness conditions along the orbits of
`f` can be transported from a single full-period witness at each orbit representative
(`TauCeti.exists_isSelfAdjoint_along_periodicOrbits` and its finite-permutation specialization
`TauCeti.exists_isSelfAdjoint_along_orbits`): if a family of maps `θ a : B → A a` into star monoids
intertwines `T : B → B` with unit-preserving transition maps `φ a : A a → A (f a)`, and at each
`a` there exist `y : Y a` and `b : B` with `θ a b` a unit and
`star (θ a b) * ((ι a y).val * θ a (T^[minimalPeriod f a] b))` self-adjoint, then choosing the
nontrivial multiplier `y` only at the orbit representatives and `1` elsewhere yields local targets
`c a` such that any `b : B` matching `c a` under `θ a` for all `a` makes
`(ι a (y a)).val * θ a (T b)` a unit and `star (θ a b) * ((ι a (y a)).val * θ a (T b))`
self-adjoint at every `a`.

## Attribution

Adapted and generalized from `New.exists_orbit_representatives` and
`New.exists_isSelfAdjoint_along_orbits` in `src/Lib/GaloisRep/BaseChange/GlobalRoot.lean` of
grh-lean (https://github.com/lsernau/grh-lean at commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti

/-- For a self-map `f : α → α` whose points are all periodic, every orbit has a representative
`r a` and a position `j a < Function.minimalPeriod f (r a)` with `a = f^[j a] (r a)` that advances
by one modulo the minimal period under `f`. -/
theorem exists_periodicOrbit_rep_index {α : Type*} {f : α → α}
    (hf : ∀ a : α, a ∈ Function.periodicPts f) :
    ∃ (r : α → α) (j : α → ℕ),
      (∀ a : α, r (f a) = r a) ∧
      (∀ a : α, j a < Function.minimalPeriod f (r a)) ∧
      (∀ a : α, a = f^[j a] (r a)) ∧
      ∀ a : α, j (f a) = (j a + 1) % Function.minimalPeriod f (r a) := by
  let r (a : α) : α :=
    have : Nonempty α := ⟨a⟩
    Function.invFun (Function.periodicOrbit f) (Function.periodicOrbit f a)
  have h_mem (a : α) : r (f a) = r a ∧ a ∈ Function.periodicOrbit f (r a) := by
    have : Nonempty α := ⟨a⟩
    simp [r, hf a, Function.invFun_eq, Function.periodicOrbit_apply_eq]
  have h_orbit (a : α) :
      r (f a) = r a ∧ ∃ j < Function.minimalPeriod f (r a), a = f^[j] (r a) := by
    simpa [Function.periodicOrbit, eq_comm] using h_mem a
  choose r_f j j_lt hr using h_orbit
  refine ⟨r, j, r_f, j_lt, hr, fun a ↦ ?_⟩
  rw [← r_f a]
  have h_iter : f^[j (f a)] (r (f a)) =
      f^[(j a + 1) % Function.minimalPeriod f (r (f a))] (r (f a)) := by
    rw [← hr (f a), Function.iterate_mod_minimalPeriod_eq, r_f, Function.iterate_succ_apply',
      ← hr a]
  exact Function.iterate_injOn_Iio_minimalPeriod (j_lt (f a))
    (Nat.mod_lt _ (Nat.zero_lt_of_lt (j_lt (f a)))) h_iter

/-- Transport of units and self-adjointness along the periodic orbits of `f : α → α`. Suppose
`θ a : B → A a` reads `B` in a star monoid `A a` and satisfies `θ (f a) (T b) = φ a (θ a b)` for
unit-preserving maps `φ a : A a → A (f a)`. If at each `a` there exist `y : Y a` and `b : B` with
`θ a b` a unit and `star (θ a b) * ((ι a y).val * θ a (T^[minimalPeriod f a] b))` self-adjoint,
then there exist `y : ∀ a, Y a` and `c : α → B` such that any `b : B` agreeing with `c a` under
`θ a` for all `a` makes `(ι a (y a)).val * θ a (T b)` a unit and
`star (θ a b) * ((ι a (y a)).val * θ a (T b))` self-adjoint at every `a`. -/
theorem exists_isSelfAdjoint_along_periodicOrbits {α B : Type*} {A Y : α → Type*}
    [∀ a : α, Monoid (A a)] [∀ a : α, StarMul (A a)] [∀ a : α, Monoid (Y a)]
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
  obtain ⟨r, j, r_f, j_lt, hr, j_succ⟩ := exists_periodicOrbit_rep_index hf
  refine ⟨fun a ↦ if j a = 0 then y a else 1, fun a ↦ T^[j a] (b₀ (r a)), fun b hb a ↦ ?_⟩
  have h_surj : Function.Surjective f := fun x ↦ by
    have hpos : 0 < Function.minimalPeriod f x :=
      Function.minimalPeriod_pos_of_mem_periodicPts (hf x)
    refine ⟨f^[(Function.minimalPeriod f x).pred] x, ?_⟩
    rw [← Function.iterate_succ_apply' f, Nat.succ_pred_eq_of_pos hpos,
      Function.iterate_minimalPeriod]
  obtain ⟨a, rfl⟩ := h_surj a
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

/-- Specialization of `TauCeti.exists_isSelfAdjoint_along_periodicOrbits` to a permutation
`τ : α ≃ α` of a finite type and affine-multiplicative transition maps
`θ (τ a) (T b) = u (τ a) * g a (θ a b)`. -/
theorem exists_isSelfAdjoint_along_orbits {α B : Type*} [Finite α] {A Y : α → Type*}
    [∀ a : α, Monoid (A a)] [∀ a : α, StarMul (A a)] [∀ a : α, Monoid (Y a)]
    (τ : α ≃ α) (θ : ∀ a : α, B → A a) (ι : ∀ a : α, Y a →* (A a)ˣ)
    (g : ∀ a : α, A a →* A (τ a)) {u : ∀ a : α, A a} (hu : ∀ a : α, IsUnit (u a))
    {T : B → B} (hT : ∀ (a : α) (b : B), θ (τ a) (T b) = u (τ a) * g a (θ a b))
    (h_period : ∀ a : α, ∃ (y : Y a) (b : B), IsUnit (θ a b) ∧
      IsSelfAdjoint (star (θ a b) * ((ι a y).val * θ a (T^[Function.minimalPeriod τ a] b)))) :
    ∃ (y : ∀ a : α, Y a) (c : α → B), ∀ b : B, (∀ a : α, θ a b = θ a (c a)) → ∀ a : α,
      IsUnit ((ι a (y a)).val * θ a (T b)) ∧
        IsSelfAdjoint (star (θ a b) * ((ι a (y a)).val * θ a (T b))) :=
  exists_isSelfAdjoint_along_periodicOrbits
    (fun a ↦ τ.injective.mem_periodicPts a) θ ι (fun a x ↦ u (τ a) * g a x)
    (fun a _ hx ↦ (hu (τ a)).mul (hx.map (g a))) hT h_period

end TauCeti
