/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Map

/-!
# Detecting membership in submodule filtrations

Reflection of each successive step detects membership at any finite depth. For a decreasing
target filtration a single membership test suffices. An endomorphism acting by unit scalars
on successive quotients provides both reflection and lifts on these quotients.
-/

public section

section Graded

variable {R S M N : Type*} [Semiring R] [Semiring S] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module S N] {σ : R →+* S}
  {F : ℕ → Submodule R M} {G : ℕ → Submodule S N}
  (hG : Antitone G) (f : M →ₛₗ[σ] N)

/-- Starting in the initial submodule, reflection of the successive steps detects
membership at any depth where the image has passed all the preceding steps. -/
theorem Submodule.mem_of_graded
    (hi : ∀ n, ∀ x ∈ F n, f x ∈ G (n + 1) → x ∈ F (n + 1))
    {x : M} (hx : x ∈ F 0) (n : ℕ) (h : ∀ i ≤ n, f x ∈ G i) : x ∈ F n := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    exact hi n x (ih fun i hle ↦ h i (Nat.le_succ_of_le hle)) (h _ le_rfl)

include hG in
/-- For a decreasing target filtration, membership of the image at a single step
suffices for a vector in the initial submodule. -/
theorem Antitone.mem_of_map_mem_of_graded
    (hi : ∀ n, ∀ x ∈ F n, f x ∈ G (n + 1) → x ∈ F (n + 1))
    {x : M} (hx : x ∈ F 0) (n : ℕ) (h : f x ∈ G n) : x ∈ F n :=
  Submodule.mem_of_graded f hi hx n fun _ hle ↦ hG hle h

include hG in
/-- Injectivity on the initial quotient and each graded piece detects membership
in every filtration step. -/
theorem Antitone.comap_le_of_graded (h0 : (G 0).comap f ≤ F 0)
    (hi : ∀ n, ∀ x ∈ F n, f x ∈ G (n + 1) → x ∈ F (n + 1)) (n : ℕ) :
    (G n).comap f ≤ F n :=
  fun _ hx ↦ hG.mem_of_map_mem_of_graded f hi (h0 (hG (Nat.zero_le n) hx)) n hx

end Graded

namespace Module.End

section Scalar

variable {A V : Type*} [Semiring A] [AddCommGroup V] [Module A V]
  {J : ℕ → Submodule A V} (B : Module.End A V) (hJ : Antitone J)

include hJ in
/-- Acting by scalars on the successive quotients preserves the filtration. -/
theorem le_comap_of_scalar (c : ℕ → A)
    (hB : ∀ n, ∀ x ∈ J n, B x - c n • x ∈ J (n + 1)) (n : ℕ) : J n ≤ (J n).comap B := by
  intro x hx
  have h := hJ (Nat.le_succ n) (hB n x hx)
  change B x ∈ J n
  simpa only [sub_add_cancel] using (J n).add_mem h ((J n).smul_mem (c n) hx)

variable (c : ℕ → Aˣ) (hB : ∀ n, ∀ x ∈ J n, B x - (c n : A) • x ∈ J (n + 1))

include hB in
/-- If `B` acts by a unit scalar on each successive quotient, it is surjective there:
every `y ∈ J n` agrees with some `B x` modulo `J (n + 1)` for `x ∈ J n`. -/
theorem exists_sub_mem_of_unit_scalar (n : ℕ) (y : V) (hy : y ∈ J n) :
    ∃ x ∈ J n, B x - y ∈ J (n + 1) := by
  have h := (J n).smul_mem (↑(c n)⁻¹ : A) hy
  exact ⟨_, h, by simpa [smul_smul] using hB n _ h⟩

end Scalar

variable {A V : Type*} [Ring A] [AddCommGroup V] [Module A V]
  {J : ℕ → Submodule A V} (B : Module.End A V)
  (c : ℕ → Aˣ) (hB : ∀ n, ∀ x ∈ J n, B x - (c n : A) • x ∈ J (n + 1))

include hB in
/-- A unit on the graded piece reflects membership in the next step. -/
theorem mem_succ_of_unit_scalar (n : ℕ) (x : V) (hx : x ∈ J n)
    (he : B x ∈ J (n + 1)) : x ∈ J (n + 1) := by
  have h := (Submodule.sub_mem_iff_right _ he).mp (hB n x hx)
  simpa [smul_smul] using (J (n + 1)).smul_mem (↑(c n)⁻¹ : A) h

end Module.End
