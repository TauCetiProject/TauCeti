/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Map

/-!
# Detecting membership in submodule filtrations

If a map reflects each successive step below `n` and the target filtration is decreasing,
membership of the image in `G n` detects membership in `F n` for vectors in `F 0`.

For a filtration-preserving map with lifts at every step, successive approximation gives
surjectivity on the initial submodules if the source admits limits and the target is separated.
An endomorphism acting by unit scalars on successive quotients provides both reflection and lifts.
-/

public section

section Graded

variable {R S M N : Type*} [Semiring R] [Semiring S] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module S N] {σ : R →+* S}
  {F : ℕ → Submodule R M} {G : ℕ → Submodule S N}
  (hG : Antitone G) (f : M →ₛₗ[σ] N)

/-- Starting in the initial submodule, reflection of the successive steps detects
membership at depth `n` if the image lies in levels `1` through `n` of the target family. -/
theorem LinearMap.mem_of_graded
    (n : ℕ) (hi : ∀ i < n, ∀ x ∈ F i, f x ∈ G (i + 1) → x ∈ F (i + 1))
    {x : M} (hx : x ∈ F 0) (h : ∀ i < n, f x ∈ G (i + 1)) : x ∈ F n := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    apply hi n (Nat.lt_succ_self n) x _ (h n (Nat.lt_succ_self n))
    exact ih (fun i hi' ↦ hi i (Nat.lt_succ_of_lt hi'))
      (fun i hi' ↦ h i (Nat.lt_succ_of_lt hi'))

include hG in
/-- Suppose `G` is decreasing and `f` reflects every step below `n`, meaning that for
`i < n` and `y ∈ F i`, membership of `f y` in `G (i + 1)` implies `y ∈ F (i + 1)`.
Then for `x ∈ F 0`, the single test `f x ∈ G n` implies `x ∈ F n`. -/
theorem Antitone.mem_of_map_mem_of_graded
    (n : ℕ) (hi : ∀ i < n, ∀ x ∈ F i, f x ∈ G (i + 1) → x ∈ F (i + 1))
    {x : M} (hx : x ∈ F 0) (h : f x ∈ G n) : x ∈ F n :=
  f.mem_of_graded n hi hx fun _ hle ↦ hG hle h

include hG in
/-- Reflection of initial membership and of the steps below `n` suffices to reflect
membership at depth `n` for a decreasing target filtration. -/
theorem Antitone.comap_le_of_graded (h0 : (G 0).comap f ≤ F 0)
    (n : ℕ) (hi : ∀ i < n, ∀ x ∈ F i, f x ∈ G (i + 1) → x ∈ F (i + 1)) :
    (G n).comap f ≤ F n :=
  fun _ hx ↦ hG.mem_of_map_mem_of_graded f n hi (h0 (hG (Nat.zero_le n) hx)) hx

end Graded

/-- **Successive approximation.** Suppose that for every `n`, the map `f` sends `F n` into `G n`
and every element of `G n` lifts to `F n` modulo `G (n + 1)`. If the source admits limits of
successive corrections and the target is separated, then `f` maps `F 0` onto `G 0`.
Neither uniqueness of limits in the source nor monotonicity of the families is required. -/
theorem LinearMap.surjOn_of_graded_of_exists_limit
    {R S M N : Type*} [Semiring R] [Ring S] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module S N] {σ : R →+* S}
    {F : ℕ → Submodule R M} {G : ℕ → Submodule S N}
    (f : M →ₛₗ[σ] N)
    (hF : ∀ x : ℕ → M, (∀ n, x (n + 1) - x n ∈ F n) → ∃ L, ∀ n, L - x n ∈ F n)
    (hG : ∀ y, (∀ n, y ∈ G n) → y = 0) (hf : ∀ n, F n ≤ (G n).comap f)
    (h : ∀ n, ∀ z ∈ G n, ∃ x ∈ F n, z - f x ∈ G (n + 1)) :
    Set.SurjOn f (F 0) (G 0) := by
  intro y hy
  -- Correct `y` one filtration step at a time: `x n` satisfies `y - f (x n) ∈ G n`.
  let x : (n : ℕ) → {x : M // y - f x ∈ G n} := fun n ↦ Nat.rec ⟨0, by simpa using hy⟩
    (fun n xn ↦ ⟨xn.val + (h n _ xn.property).choose, by
      rw [map_add, ← sub_sub]
      exact (h n _ xn.property).choose_spec.2⟩) n
  have hx (n : ℕ) : (x (n + 1)).val - (x n).val = (h n _ (x n).property).choose
      := add_sub_cancel_left _ _
  obtain ⟨L, hL⟩ := hF (fun n ↦ (x n).val) fun n ↦ by
    rw [hx]
    exact (h n _ (x n).property).choose_spec.1
  refine ⟨L, by simpa [x] using hL 0, (sub_eq_zero.1 (hG _ fun n ↦ ?_)).symm⟩
  rw [← sub_sub_sub_cancel_right y (f L) (f (x n).val), ← map_sub]
  exact sub_mem (x n).property (hf n (hL n))

namespace Module.End

section Scalar

variable {A V : Type*} [Semiring A] [AddCommGroup V] [Module A V]
  {P Q : Submodule A V} (B : Module.End A V)

/-- An endomorphism that agrees on `P` with scalar multiplication modulo a smaller
submodule `Q` preserves `P`. -/
theorem le_comap_of_scalar (hQP : Q ≤ P) (c : A)
    (hB : ∀ x ∈ P, B x - c • x ∈ Q) : P ≤ P.comap B := by
  intro x hx
  rw [Submodule.mem_comap]
  simpa only [sub_add_cancel] using P.add_mem (hQP (hB x hx)) (P.smul_mem c hx)

/-- If `B` agrees with multiplication by a unit on `P` modulo `Q`, every element of
`P` lifts modulo `Q` to an element of `P`. The two submodules need not be nested. -/
theorem exists_sub_mem_of_unit_scalar (c : Aˣ) (hB : ∀ x ∈ P, B x - (c : A) • x ∈ Q)
    (y : V) (hy : y ∈ P) : ∃ x ∈ P, B x - y ∈ Q := by
  have h := P.smul_mem (↑c⁻¹ : A) hy
  exact ⟨_, h, by simpa [smul_smul] using hB _ h⟩

end Scalar

/-- An endomorphism agreeing with multiplication by a unit on `P` modulo `Q`
reflects membership in `Q` for vectors in `P`. -/
theorem mem_of_apply_mem_of_unit_scalar {A V : Type*} [Ring A] [AddCommGroup V] [Module A V]
    {P Q : Submodule A V} (B : Module.End A V) (c : Aˣ)
    (hB : ∀ x ∈ P, B x - (c : A) • x ∈ Q) (x : V) (hx : x ∈ P) (he : B x ∈ Q) : x ∈ Q := by
  have h := (Submodule.sub_mem_iff_right _ he).mp (hB x hx)
  simpa [smul_smul] using Q.smul_mem (↑c⁻¹ : A) h

end Module.End
