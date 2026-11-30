/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.LinearAlgebra.Graded.LinearMap
import Mathlib.Algebra.Field.NegOnePow

/-!
# Extending an `ℕ`-indexed grading by zero to `ℤ`

A grading indexed by the natural numbers, such as the path-length grading of a quiver algebra, is
extended to the integers by putting `⊥` in every negative degree. Integer indexing is the one in
which internal grading shifts `M{d}_p = M_{p-d}` are stated, so this is how a nonnegatively graded
module enters the signed-degree API.

## Main definitions

* `TauCeti.Graded.extendByZero`: the extension by `⊥` of an `ℕ`-indexed family to `ℤ`.
* `TauCeti.Graded.gradedAlgebraExtendByZero`: the induced integer-graded algebra structure.

## Main results

* `TauCeti.Graded.isInternal_extendByZero_iff`: the extension of a family of submodules is an
  internal direct sum exactly when the family is.
* `TauCeti.Graded.iSup_extendByZero`: the supremum of the extension equals the supremum of the
  original family.
* `TauCeti.Graded.mul_mem_extendByZero`: if multiplication adds degrees in the `ℕ`-indexed
  family, it adds signed degrees in its extension.
* `TauCeti.Graded.extendByZero_eq_bot_of_lt_zero_or_gt_iff`: vanishing above `m` transports to
  vanishing outside `[0, m]`.
* `TauCeti.Graded.bijOn_pow_extendByZero_iff`: power bijectivity on `n ± r` pieces transports
  equivalently through `extendByZero`.
* `TauCeti.Graded.forall_mem_extendByZero_eq_zero_of_add_ne_iff`,
  `TauCeti.Graded.forall_mem_extendByZero_negOnePow_symm_iff`,
  `TauCeti.Graded.forall_mem_extendByZero_neg_one_zpow_symm_iff`: graded vanishing and graded
  symmetry of a bilinear form transport equivalently through `extendByZero`.
* `LinearMap.isHomogeneous_extendByZero_iff`: extending `ℕ`-indexed families by zero preserves
  homogeneity of a linear map in any nonnegative degree.
-/

public section

open scoped DirectSum

namespace TauCeti

namespace Graded

variable {α : Type*} [Bot α]

/-- The extension by zero of an `ℕ`-indexed family of graded pieces to `ℤ`: its degree-`d` piece
is `𝒜 d` in nonnegative degrees and `⊥` in negative degrees. -/
def extendByZero (𝒜 : ℕ → α) (d : ℤ) : α :=
  if 0 ≤ d then 𝒜 d.toNat else ⊥

/-- The extension by zero agrees with the original family in nonnegative degrees. -/
@[simp]
theorem extendByZero_natCast (𝒜 : ℕ → α) (n : ℕ) : extendByZero 𝒜 n = 𝒜 n := by
  simp [extendByZero]

/-- The extension by zero vanishes in negative degrees. -/
theorem extendByZero_of_neg (𝒜 : ℕ → α) {d : ℤ} (hd : d < 0) : extendByZero 𝒜 d = ⊥ := by
  simp [extendByZero, not_le_of_gt hd]

/-- The extension by zero of an `ℕ`-graded family is supported in `[0, m]` if and only if the
original family vanishes above `m`. -/
theorem extendByZero_eq_bot_of_lt_zero_or_gt_iff (𝒜 : ℕ → α) (m : ℕ) :
    (∀ j : ℤ, (j < 0 ∨ (m : ℤ) < j) → extendByZero 𝒜 j = ⊥) ↔
      ∀ j : ℕ, m < j → 𝒜 j = ⊥ := by
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · have := h (j : ℤ) (Or.inr (by exact_mod_cast hj))
    simpa [extendByZero_natCast] using this
  · rcases lt_or_ge j 0 with hj₀ | hj₀
    · exact extendByZero_of_neg 𝒜 hj₀
    · lift j to ℕ using hj₀
      have hgt : m < j := by
        rcases hj with hneg | hgt
        · exact absurd (Nat.cast_nonneg j) (not_le_of_gt hneg)
        · exact_mod_cast hgt
      rw [extendByZero_natCast]
      exact h j hgt

/-- The supremum of the extension by zero equals the supremum of the original family. -/
@[simp]
theorem iSup_extendByZero {β : Type*} [CompleteLattice β] (𝒜 : ℕ → β) :
    (⨆ d : ℤ, extendByZero 𝒜 d) = ⨆ n : ℕ, 𝒜 n := by
  refine le_antisymm (iSup_le fun d ↦ ?_) (iSup_le fun n ↦ ?_)
  · rcases lt_or_ge d 0 with hd | hd
    · simp [extendByZero_of_neg 𝒜 hd]
    · lift d to ℕ using hd
      rw [extendByZero_natCast]
      exact le_iSup 𝒜 d
  · rw [← extendByZero_natCast 𝒜 n]
    exact le_iSup (extendByZero 𝒜) (n : ℤ)

/-- **The extension by zero of a family is an internal direct sum exactly when the family is**:
its pieces in nonnegative degrees are those of `𝒜`, and those in negative degrees vanish. -/
@[simp]
theorem isInternal_extendByZero_iff {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {𝒜 : ℕ → Submodule R M} :
    DirectSum.IsInternal (extendByZero 𝒜) ↔ DirectSum.IsInternal 𝒜 := by
  -- Reindexing `⨁ n, 𝒜 n` along `ℕ → ℤ` is bijective, as the negative pieces vanish, and it
  -- commutes with the maps to `M`.
  let φ : (⨁ n, 𝒜 n) →+ ⨁ d : ℤ, ↥(extendByZero 𝒜 d) := DirectSum.toAddMonoid fun n ↦
    (DirectSum.of (fun d : ℤ ↦ ↥(extendByZero 𝒜 d)) n).comp
      (Submodule.inclusion (extendByZero_natCast 𝒜 n).ge).toAddMonoidHom
  have hφ (x : ⨁ n, 𝒜 n) :
      DirectSum.coeAddMonoidHom (extendByZero 𝒜) (φ x) = DirectSum.coeAddMonoidHom 𝒜 x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of n x => simp [φ]
    | add x y hx hy => simp [hx, hy]
  have hφ_apply (x : ⨁ n, 𝒜 n) (n : ℕ) : (φ x n : M) = x n := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of m x =>
      obtain rfl | hmn := eq_or_ne m n
      · simp [φ]
      · simp [φ, DirectSum.of_eq_of_ne _ _ _ hmn.symm,
          DirectSum.of_eq_of_ne _ _ _ (Nat.cast_injective.ne hmn.symm)]
    | add x y hx hy => simp [hx, hy]
  have hsurj : Function.Surjective φ := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero φ⟩
    | of d m =>
      rcases lt_or_ge d 0 with hd | hd
      · obtain rfl : m = 0 := Subtype.ext <| by
          simpa [extendByZero_of_neg 𝒜 hd] using m.property
        exact ⟨0, by simp⟩
      · lift d to ℕ using hd
        exact ⟨DirectSum.of (fun n ↦ 𝒜 n) d ⟨m, (extendByZero_natCast 𝒜 d).le m.property⟩,
          DirectSum.toAddMonoid_of _ _ _⟩
    | add x y hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, map_add φ x y⟩
  have hbij : Function.Bijective φ := ⟨fun x y hxy ↦ DirectSum.ext fun n ↦ Subtype.ext <| by
    rw [← hφ_apply, hxy, hφ_apply], hsurj⟩
  rw [DirectSum.IsInternal, DirectSum.IsInternal, ← Function.Bijective.of_comp_iff _ hbij]
  exact iff_of_eq (congrArg _ (funext hφ))

/-- **Multiplication adds signed degrees in the extension by zero** of an `ℕ`-indexed family in
which it adds degrees. -/
theorem mul_mem_extendByZero {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    {𝒜 : ℕ → Submodule R A}
    (h𝒜 : ∀ {m n : ℕ} {x y : A}, x ∈ 𝒜 m → y ∈ 𝒜 n → x * y ∈ 𝒜 (m + n)) {m n : ℤ} {x y : A}
    (hx : x ∈ extendByZero 𝒜 m) (hy : y ∈ extendByZero 𝒜 n) :
    x * y ∈ extendByZero 𝒜 (m + n) := by
  rcases lt_or_ge m 0 with hm | hm
  · rw [extendByZero_of_neg 𝒜 hm, Submodule.mem_bot] at hx
    simp [hx]
  rcases lt_or_ge n 0 with hn | hn
  · rw [extendByZero_of_neg 𝒜 hn, Submodule.mem_bot] at hy
    simp [hy]
  lift m to ℕ using hm
  lift n to ℕ using hn
  rw [extendByZero_natCast] at hx hy
  rw [← Nat.cast_add, extendByZero_natCast]
  exact h𝒜 hx hy

/-- An `ℕ`-graded algebra is `ℤ`-graded after extending its grading by zero in negative degrees. -/
@[instance_reducible]
noncomputable def gradedAlgebraExtendByZero {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] :
    GradedAlgebra (extendByZero 𝒜) :=
  { (isInternal_extendByZero_iff.2 (DirectSum.Decomposition.isInternal 𝒜)).chooseDecomposition with
    one_mem := (extendByZero_natCast 𝒜 0).ge SetLike.GradedOne.one_mem
    mul_mem := fun _ _ _ _ ↦ mul_mem_extendByZero fun hx hy ↦ SetLike.GradedMul.mul_mem hx hy }

/-- The `n ± r` power-bijectivity condition transports equivalently through `extendByZero`. -/
theorem bijOn_pow_extendByZero_iff {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (𝒱 : ℕ → Submodule R V) (lam : V →ₗ[R] V) (n : ℕ) :
    (∀ r : ℕ, r ≤ n →
        Set.BijOn (lam ^ r) (extendByZero 𝒱 ((n : ℤ) - r) : Submodule R V)
          (extendByZero 𝒱 ((n : ℤ) + r) : Submodule R V)) ↔
      ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 (n - r)) (𝒱 (n + r)) := by
  refine forall₂_congr fun r hr ↦ ?_
  have hsub : (n : ℤ) - r = ((n - r : ℕ) : ℤ) := by omega
  have hadd : (n : ℤ) + r = ((n + r : ℕ) : ℤ) := by push_cast; ring
  rw [hsub, hadd, extendByZero_natCast, extendByZero_natCast]

/-- Graded complementarity-vanishing for a bilinear map transports equivalently through
`extendByZero`. -/
theorem forall_mem_extendByZero_eq_zero_of_add_ne_iff {R V M₂ : Type*} [CommSemiring R]
    [AddCommMonoid V] [AddCommMonoid M₂] [Module R V] [Module R M₂]
    (𝒱 : ℕ → Submodule R V) (B : V →ₗ[R] V →ₗ[R] M₂) (m : ℕ) :
    (∀ a b : ℤ, a + b ≠ (m : ℤ) →
        ∀ x ∈ extendByZero 𝒱 a, ∀ y ∈ extendByZero 𝒱 b, B x y = 0) ↔
      ∀ a b : ℕ, a + b ≠ m → ∀ x ∈ 𝒱 a, ∀ y ∈ 𝒱 b, B x y = 0 := by
  refine ⟨fun h a b hab x hx y hy ↦ ?_, fun h a b hab x hx y hy ↦ ?_⟩
  · refine h a b (by exact_mod_cast hab) x ?_ y ?_
    · rwa [extendByZero_natCast]
    · rwa [extendByZero_natCast]
  · rcases lt_or_ge a 0 with ha | ha
    · rw [extendByZero_of_neg 𝒱 ha, Submodule.mem_bot] at hx
      simp [hx]
    rcases lt_or_ge b 0 with hb | hb
    · rw [extendByZero_of_neg 𝒱 hb, Submodule.mem_bot] at hy
      simp [hy]
    lift a to ℕ using ha
    lift b to ℕ using hb
    rw [extendByZero_natCast] at hx hy
    exact h a b (by exact_mod_cast hab) x hx y hy

/-- Graded symmetry with `Int.negOnePow` for a bilinear form transports equivalently through
`extendByZero`. -/
theorem forall_mem_extendByZero_negOnePow_symm_iff {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (𝒱 : ℕ → Submodule R V) (B : LinearMap.BilinForm R V) :
    (∀ a : ℤ, ∀ x ∈ extendByZero 𝒱 a, ∀ y : V,
        B y x = ((a.negOnePow : ℤ) : R) * B x y) ↔
      ∀ a : ℕ, ∀ x ∈ 𝒱 a, ∀ y : V, B y x = (((a : ℤ).negOnePow : ℤ) : R) * B x y := by
  refine ⟨fun h a x hx y ↦ ?_, fun h a x hx y ↦ ?_⟩
  · refine h a x ?_ y
    rwa [extendByZero_natCast]
  · rcases lt_or_ge a 0 with ha | ha
    · rw [extendByZero_of_neg 𝒱 ha, Submodule.mem_bot] at hx
      simp [hx]
    · lift a to ℕ using ha
      rw [extendByZero_natCast] at hx
      exact h a x hx y

/-- Graded symmetry with `(-1 : K) ^ a` for a bilinear form over a field transports equivalently
through `extendByZero`. -/
theorem forall_mem_extendByZero_neg_one_zpow_symm_iff {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (𝒱 : ℕ → Submodule K V) (B : LinearMap.BilinForm K V) :
    (∀ a : ℤ, ∀ x ∈ extendByZero 𝒱 a, ∀ y : V, B y x = (-1 : K) ^ a * B x y) ↔
      ∀ a : ℕ, ∀ x ∈ 𝒱 a, ∀ y : V, B y x = (-1 : K) ^ a * B x y := by
  simpa only [Int.cast_negOnePow, zpow_natCast] using
    forall_mem_extendByZero_negOnePow_symm_iff 𝒱 B

end Graded

end TauCeti

namespace LinearMap

open TauCeti.Graded

/-- Extending `ℕ`-indexed families by zero preserves homogeneity of a linear map in any
nonnegative degree `d`. -/
@[simp]
theorem isHomogeneous_extendByZero_iff {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] (f : M →ₗ[R] N)
    (𝒜 : ℕ → Submodule R M) (ℬ : ℕ → Submodule R N) (d : ℕ) :
    f.IsHomogeneous (extendByZero 𝒜) (extendByZero ℬ) d ↔ f.IsHomogeneous 𝒜 ℬ d := by
  rw [isHomogeneous_def, isHomogeneous_def]
  refine ⟨fun hf m x hx ↦ ?_, fun hf j x hx ↦ ?_⟩
  · have hx' : x ∈ extendByZero 𝒜 (m : ℤ) := by
      rw [extendByZero_natCast]
      exact hx
    have hm := hf (m : ℤ) x hx'
    rwa [← Nat.cast_add, extendByZero_natCast] at hm
  · rcases lt_or_ge j 0 with hj | hj
    · rw [extendByZero_of_neg 𝒜 hj, Submodule.mem_bot] at hx
      simp [hx]
    · lift j to ℕ using hj
      rw [extendByZero_natCast] at hx
      rw [← Nat.cast_add, extendByZero_natCast]
      exact hf j x hx

end LinearMap
