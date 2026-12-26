/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Graded.AdditiveEnlargement
public import TauCeti.LinearAlgebra.LinearMap.Comp

/-!
# Filtrations of multiplicity modules

For triangularity in Koenig–Külshammer–Ovsienko, *Quasi-hereditary algebras, exact Borel
subalgebras, A-infinity-categories and boxes*, §5.2 (TM1), all multiplicities have filtrations
with a common finite bound. A coefficient map lowers the filtration if it sends each step into
the preceding one. Any string of at least this length has zero composite, in the
order used by the operations of the additive enlargement. No grading on the coefficients
or splitting of the filtration is required.
-/

public section

namespace TauCeti.GradedLinearQuiver.AdditiveEnlargement

universe u w z

variable {R : Type w} [CommRing R] {C : Type u} {X : AdditiveEnlargement.{u, w, z} R C}

/-- An increasing filtration of every multiplicity, starting at zero and exhaustive at
the common step `N`. Repetitions are allowed. -/
@[ext]
structure Filtration (X : AdditiveEnlargement.{u, w, z} R C) (N : ℕ) where
  /-- The submodule at step `p` and vertex `i`. -/
  step : ℕ → ∀ i, Submodule R (X.obj i)
  /-- The filtration is increasing. -/
  mono : Monotone step
  /-- The initial submodules vanish. -/
  zero : ∀ i, step 0 i = ⊥
  /-- The last submodules exhaust the multiplicities. -/
  top : ∀ i, step N i = ⊤

namespace Filtration

variable {N : ℕ} (F : Filtration X N)

/-- The one-step filtration witnesses triangularity of a zero twist. -/
def oneStep (X : AdditiveEnlargement.{u, w, z} R C) : Filtration X 1 where
  step p _ := if p = 0 then ⊥ else ⊤
  mono := by
    intro p q hpq i
    by_cases h : p = 0
    · simp [h]
    · simp [show q ≠ 0 by omega]
  zero _ := ite_eq_left rfl
  top _ := ite_eq_right one_ne_zero

/-- After the common bound every step is the full multiplicity module. -/
theorem step_eq_top {p : ℕ} (hp : N ≤ p) (i : C) : F.step p i = ⊤ :=
  top_unique ((F.top i) ▸ F.mono hp i : ⊤ ≤ F.step p i)

/-- The coefficient maps which lower the filtration by at least one step. -/
def lowering (i j : C) : Submodule R (X.obj i →ₗ[R] X.obj j) where
  carrier := {f | ∀ p, ∀ x ∈ F.step (p + 1) i, f x ∈ F.step p j}
  zero_mem' := fun p _ _ ↦ (F.step p _).zero_mem
  add_mem' := fun {_ _} hf hg p x hx ↦ (F.step p _).add_mem (hf p x hx) (hg p x hx)
  smul_mem' := fun c _ hf p x hx ↦ (F.step p _).smul_mem c (hf p x hx)

/-- Test a lowering coefficient on the individual steps. -/
theorem mem_lowering_iff {i j : C} {f : X.obj i →ₗ[R] X.obj j} :
    f ∈ F.lowering i j ↔ ∀ p, ∀ x ∈ F.step (p + 1) i, f x ∈ F.step p j := Iff.rfl

/-- A composite of `n` lowering maps carries step `p + n` into step `p`. -/
theorem compFin_mem {n : ℕ} (i : Fin (n + 1) → C)
    (f : ∀ k : Fin n, X.obj (i k.succ) →ₗ[R] X.obj (i k.castSucc))
    (hf : ∀ k, f k ∈ F.lowering (i k.succ) (i k.castSucc))
    (p : ℕ) (x : X.obj (i (Fin.last n))) (hx : x ∈ F.step (p + n) (i (Fin.last n))) :
    LinearMap.compFin (fun k ↦ ↥(X.obj (i k))) f x ∈ F.step p (i 0) := by
  induction n generalizing p with
  | zero => rw [LinearMap.compFin_zero]; exact hx
  | succ n ih =>
    rw [LinearMap.compFin_succ]
    refine (F.mem_lowering_iff.mp (hf 0)) p _ ?_
    rw [show p + (n + 1) = p + 1 + n by omega] at hx
    exact ih (fun k ↦ i k.succ) (fun k ↦ f k.succ) (fun k ↦ hf k.succ) (p + 1) x hx

/-- A string of lowering coefficients of length at least `N` vanishes. This is the
nilpotence bound needed for finite sums of insertions at a single object. -/
theorem compFin_eq_zero {n : ℕ} (hn : N ≤ n) (i : Fin (n + 1) → C)
    (f : ∀ k : Fin n, X.obj (i k.succ) →ₗ[R] X.obj (i k.castSucc))
    (hf : ∀ k, f k ∈ F.lowering (i k.succ) (i k.castSucc)) :
    LinearMap.compFin (fun k ↦ ↥(X.obj (i k))) f = 0 := by
  ext x
  have h := F.compFin_mem i f hf 0 x (by rw [zero_add, F.step_eq_top hn]; exact Submodule.mem_top)
  rwa [F.zero, Submodule.mem_bot] at h

end Filtration

end TauCeti.GradedLinearQuiver.AdditiveEnlargement
