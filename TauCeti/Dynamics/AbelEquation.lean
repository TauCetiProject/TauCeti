/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Data.Nat.Find

/-!
# Abel's equation along orbits

Abel's functional equation for a map `g : X → X` asks for a function `β` with
`β (g x) = β x + 1`: in the coordinate `β`, the map `g` is the translation by `1`. Such
coordinates are the Fatou coordinates of the local theory of parabolic fixed points, where a
solution is first found on a small set `P₀` into which every orbit eventually falls, and then
spread along the orbits.

This file proves what this spreading gives, for a set `P` mapped into itself by `g`, every orbit
starting in `P` entering a set `P₀` that `g` maps into itself.

## Main results

* `TauCeti.apply_iterate_eq_add`: along `k` steps of an orbit in `P`, a solution increases by `k`.
* `TauCeti.injOn_of_apply_eq_add_one`: if `g` is injective on `P`, a solution on `P` that is
  injective on `P₀` is injective on `P`.
* `TauCeti.exists_eqOn_differentiableOn_apply_eq_add_one`: a differentiable solution on an open
  set `P₀` extends to a differentiable solution on an open set `P`, if `g` is differentiable on `P`.
-/

public section

open Filter Function Set Topology

namespace TauCeti

section Orbits

variable {X A : Type*} [AddGroupWithOne A] {g : X → X} {β : X → A} {P P₀ : Set X}

/-- A solution of Abel's equation `β (g x) = β x + 1` on a set mapped into itself by `g` increases
by `k` along `k` steps of an orbit. -/
theorem apply_iterate_eq_add (hgP : MapsTo g P P) (hβ : ∀ x ∈ P, β (g x) = β x + 1)
    {x : X} (hx : x ∈ P) (k : ℕ) : β (g^[k] x) = β x + k := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply', hβ _ (hgP.iterate k hx), ih, Nat.cast_succ, add_assoc]

/-- Injectivity of a solution of Abel's equation `β (g x) = β x + 1` spreads along orbits. Let `g`
be injective on a set `P` that it maps into itself, and let every orbit starting in `P` enter a set
`P₀` that `g` maps into itself. If `β` is injective on `P₀`, then it is injective on `P`. -/
theorem injOn_of_apply_eq_add_one (hgP : MapsTo g P P) (hgP₀ : MapsTo g P₀ P₀)
    (hginj : InjOn g P) (hβ : ∀ x ∈ P, β (g x) = β x + 1) (hβinj : InjOn β P₀)
    (hent : ∀ x ∈ P, ∃ k, g^[k] x ∈ P₀) : InjOn β P := by
  intro x hx y hy hxy
  obtain ⟨k, hk⟩ := hent x hx
  obtain ⟨l, hl⟩ := hent y hy
  have hx' : g^[k + l] x ∈ P₀ := by
    rw [add_comm, iterate_add_apply]
    exact hgP₀.iterate l hk
  have hy' : g^[k + l] y ∈ P₀ := by
    rw [iterate_add_apply]
    exact hgP₀.iterate k hl
  refine hginj.iterate hgP (k + l) hx hy (hβinj hx' hy' ?_)
  rw [apply_iterate_eq_add hgP hβ hx, apply_iterate_eq_add hgP hβ hy, hxy]

end Orbits

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A differentiable solution of Abel's equation extends along the orbits that reach its domain.
Let `g` be differentiable on an open set `P` that it maps into itself, and let `P₀` be an open set,
mapped into itself by `g`, that every orbit starting in `P` enters. Then a differentiable solution
`α` of `α (g x) = α x + 1` on `P₀` agrees on `P₀` with a differentiable solution `β` on `P`. Near a
point whose orbit is in `P₀` at time `k`, this extension is `α ∘ g^[k] - k`. -/
theorem exists_eqOn_differentiableOn_apply_eq_add_one {g : E → E} {α : E → 𝕜} {P P₀ : Set E}
    (hP : IsOpen P) (hP₀ : IsOpen P₀) (hgP : MapsTo g P P) (hgP₀ : MapsTo g P₀ P₀)
    (hg : DifferentiableOn 𝕜 g P) (hα : DifferentiableOn 𝕜 α P₀)
    (hαg : ∀ x ∈ P₀, α (g x) = α x + 1) (hent : ∀ x ∈ P, ∃ k, g^[k] x ∈ P₀) :
    ∃ β : E → 𝕜, EqOn β α P₀ ∧ DifferentiableOn 𝕜 β P ∧ ∀ x ∈ P, β (g x) = β x + 1 := by
  classical
  set β : E → 𝕜 := fun x =>
    if h : ∃ k, g^[k] x ∈ P₀ then α (g^[Nat.find h] x) - Nat.find h else α x
  -- Every time at which the orbit is in `P₀` computes `β`.
  have hβ (x : E) (k : ℕ) (hk : g^[k] x ∈ P₀) : β x = α (g^[k] x) - k := by
    have h : ∃ k, g^[k] x ∈ P₀ := ⟨k, hk⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.find_min' h hk)
    simp only [β, h, ↓reduceDIte]
    rw [add_comm (Nat.find h) m, iterate_add_apply,
      apply_iterate_eq_add hgP₀ hαg (Nat.find_spec h) m]
    push_cast
    ring
  have hgk (k : ℕ) : DifferentiableOn 𝕜 g^[k] P := by
    induction k with
    | zero => exact differentiableOn_id
    | succ k ih =>
      rw [iterate_succ']
      exact hg.comp ih (hgP.iterate k)
  refine ⟨β, fun x hx => by simpa using hβ x 0 hx, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨k, hk⟩ := hent x hx
    have hgkx := (hgk k x hx).differentiableAt (hP.mem_nhds hx)
    have hev : β =ᶠ[𝓝 x] fun y => α (g^[k] y) - k := by
      filter_upwards [hgkx.continuousAt.preimage_mem_nhds (hP₀.mem_nhds hk)] with y hy
      exact hβ y k hy
    exact ((((hα _ hk).differentiableAt (hP₀.mem_nhds hk)).comp x hgkx).sub_const _
      |>.congr_of_eventuallyEq hev).differentiableWithinAt
  · obtain ⟨k, hk⟩ := hent x hx
    have hk1 : g^[k + 1] x ∈ P₀ := by
      rw [iterate_succ_apply']
      exact hgP₀ hk
    rw [hβ x (k + 1) hk1, hβ (g x) k (by rwa [← iterate_succ_apply]), ← iterate_succ_apply]
    push_cast
    ring

end TauCeti
