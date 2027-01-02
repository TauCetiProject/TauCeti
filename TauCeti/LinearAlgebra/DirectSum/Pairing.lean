/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module

/-!
# Pairing two direct sums along the diagonal

A family of pairings defines a pairing of direct sums even over an infinite index set.
Injectivity on each summand gives injectivity on the sum. The dual of a direct sum
is a product. When each block is surjective, the pairing reaches this whole product
exactly when only finitely many `M i` have nontrivial duals. The modules themselves
need not vanish outside a finite set: for example, `ℤ/2ℤ` has zero `ℤ`-dual.
-/

public section

open DirectSum Module

namespace TauCeti.DirectSum

noncomputable section

variable {R : Type*} [CommSemiring R] {ι : Type*} {M : ι → Type*} {N : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]

variable (p : ∀ i, N i →ₗ[R] Dual R (M i))

/-- The diagonal pairing of direct sums. Different summands pair to zero. -/
def pairing : (⨁ i, N i) →ₗ[R] Dual R (⨁ i, M i) :=
  letI := Classical.typeDecidableEq ι
  (toModule R ι (Dual R (⨁ i, N i)) fun i =>
    (p i ∘ₗ component R ι N i).flip).flip

@[simp]
theorem pairing_lof [d : DecidableEq ι] (y : ⨁ i, N i) (i : ι) (x : M i) :
    pairing p y (lof R ι M i x) = p i (y i) x := by
  rw [Subsingleton.elim d (Classical.typeDecidableEq ι)]
  unfold pairing
  rw [LinearMap.flip_apply, toModule_lof, LinearMap.flip_apply, LinearMap.comp_apply,
    ← apply_eq_component]

/-- Injectivity on each summand suffices, even for an infinite index set. -/
theorem pairing_injective (hp : ∀ i, Function.Injective (p i)) :
    Function.Injective (pairing p) := by
  classical
  intro y z h
  apply DirectSum.ext
  intro i
  apply hp i
  ext x
  simpa only [pairing_lof] using DFunLike.congr_fun h (lof R ι M i x)

/-- A functional belongs to the image precisely when it is represented on each
summand and its restrictions vanish outside a finite set. -/
theorem mem_range_pairing_iff [DecidableEq ι] (f : Dual R (⨁ i, M i)) :
    f ∈ LinearMap.range (pairing p) ↔
      (∀ i, f ∘ₗ lof R ι M i ∈ LinearMap.range (p i)) ∧
        {i | f ∘ₗ lof R ι M i ≠ 0}.Finite := by
  classical
  constructor
  · rintro ⟨y, rfl⟩
    have e (i : ι) : pairing p y ∘ₗ lof R ι M i = p i (y i) := by
      ext x
      exact pairing_lof p y i x
    refine ⟨fun i => ⟨y i, (e i).symm⟩, ?_⟩
    -- The finite-support theorem is stated for the underlying dependent function.
    have hs : {i | DirectSum.lmap p y i ≠ 0}.Finite :=
      DFinsupp.finite_support (DirectSum.lmap p y : Π₀ i, Dual R (M i))
    simpa only [e, DirectSum.lmap_apply] using hs
  · rintro ⟨h, hs⟩
    choose y hy using h
    let z : ⨁ i, N i := DirectSum.mk N hs.toFinset fun i => y i
    refine ⟨z, linearMap_ext R fun i => ?_⟩
    ext x
    rw [LinearMap.comp_apply, pairing_lof]
    by_cases hi : i ∈ hs.toFinset
    · simp only [z, DirectSum.mk_apply_of_mem hi, hy]
    · have hzero : f ∘ₗ lof R ι M i = 0 := by simpa using hi
      simp only [z, DirectSum.mk_apply_of_notMem hi, map_zero, hzero]

/-- The diagonal pairing is onto the full dual exactly when each block is
surjective and only finitely many summands have nontrivial duals. -/
theorem pairing_surjective_iff :
    Function.Surjective (pairing p) ↔
      (∀ i, Function.Surjective (p i)) ∧ {i | Nontrivial (Dual R (M i))}.Finite := by
  classical
  constructor
  · intro h
    have hr (f : Dual R (⨁ i, M i)) := (mem_range_pairing_iff p f).1 (h f)
    constructor
    · intro i g
      have hg := (hr (g ∘ₗ component R ι M i)).1 i
      rw [LinearMap.comp_assoc, component_comp_lof_same, LinearMap.comp_id] at hg
      exact hg
    · -- One functional detects every nontrivial dual at once.
      choose! g hg using fun i => (nontrivial_iff_exists_ne (0 : Dual R (M i))).mp
      refine (hr (toModule R ι R g)).2.subset fun i hi he => hg i hi ?_
      ext x
      simpa only [LinearMap.comp_apply, toModule_lof] using DFunLike.congr_fun he x
  · rintro ⟨hp, hs⟩ f
    exact (mem_range_pairing_iff p f).2
      ⟨fun i => hp i _, hs.subset fun i hi => nontrivial_of_ne _ _ hi⟩

end

end TauCeti.DirectSum
