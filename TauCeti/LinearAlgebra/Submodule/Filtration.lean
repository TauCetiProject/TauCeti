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
on successive quotients of modules over a ring provides both reflection and lifts.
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
    (hi : ∀ n, ∀ x ∈ F n, f x ∈ G (n + 1) → x ∈ F (n + 1))
    {x : M} (hx : x ∈ F 0) (n : ℕ) (h : ∀ i < n, f x ∈ G (i + 1)) : x ∈ F n := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    exact hi n x (ih fun i hle ↦ h i (Nat.lt_succ_of_lt hle)) (h n (Nat.lt_succ_self n))

include hG in
/-- For a decreasing target filtration, membership of the image at a single step
suffices for a vector in the initial submodule. -/
theorem Antitone.mem_of_map_mem_of_graded
    (hi : ∀ n, ∀ x ∈ F n, f x ∈ G (n + 1) → x ∈ F (n + 1))
    {x : M} (hx : x ∈ F 0) (n : ℕ) (h : f x ∈ G n) : x ∈ F n :=
  f.mem_of_graded hi hx n fun _ hle ↦ hG hle h

include hG in
/-- If the map reflects initial membership and each successive step, then it reflects
membership at every depth of a decreasing target filtration. -/
theorem Antitone.comap_le_of_graded (h0 : (G 0).comap f ≤ F 0)
    (hi : ∀ n, ∀ x ∈ F n, f x ∈ G (n + 1) → x ∈ F (n + 1)) (n : ℕ) :
    (G n).comap f ≤ F n :=
  fun _ hx ↦ hG.mem_of_map_mem_of_graded f hi (h0 (hG (Nat.zero_le n) hx)) n hx

end Graded

namespace Module.End

section Scalar

variable {A V : Type*} [Semiring A] [AddCommGroup V] [Module A V]
  {P Q : Submodule A V} (B : Module.End A V)

/-- An endomorphism that agrees on `P` with scalar multiplication modulo a smaller
submodule `Q` preserves `P`. -/
theorem le_comap_of_scalar (hQP : Q ≤ P) (c : A)
    (hB : ∀ x ∈ P, B x - c • x ∈ Q) : P ≤ P.comap B := by
  intro x hx
  change B x ∈ P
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
