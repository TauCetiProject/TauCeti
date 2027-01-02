/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.IntUnitsPower
public import TauCeti.Algebra.Module.GradedModule.Internal

/-!
# Parity of degree shifts

A linear map homogeneous for two shifts of opposite parity vanishes if the source
pieces span and the target pieces are pairwise disjoint. In an internal grading,
this forces the two shifts of endomorphisms satisfying `d s + s d = id` to have
the same parity whenever the module is nontrivial.
-/

public section

namespace LinearMap

/-- For a spanning source family and pairwise disjoint target pieces, two shifts of
opposite sign force a homogeneous linear map to vanish. Cancellation takes place
in the sign group, so the grading monoid need not be cancellative. -/
theorem IsHomogeneous.eq_zero_of_sign_ne {R M N ι : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [CommSemiring ι] [Module ι (Additive ℤˣ)]
    {𝒜 : ι → Submodule R M} {ℬ : ι → Submodule R N} {f : M →ₗ[R] N} {k j : ι}
    (hk : IsHomogeneous f 𝒜 ℬ k) (hj : IsHomogeneous f 𝒜 ℬ j)
    (h𝒜 : ⨆ p, 𝒜 p = ⊤) (hℬ : Pairwise fun p q ↦ Disjoint (ℬ p) (ℬ q))
    (hne : (-1 : ℤˣ) ^ k ≠ (-1 : ℤˣ) ^ j) : f = 0 := by
  rw [← ker_eq_top, eq_top_iff, ← h𝒜]
  refine iSup_le fun p x hx ↦ ?_
  have hi : p + k ≠ p + j := by
    intro he
    have hsign := congrArg (fun q : ι ↦ (-1 : ℤˣ) ^ q) he
    rw [uzpow_add, uzpow_add] at hsign
    exact hne (mul_left_cancel hsign)
  exact Submodule.disjoint_def.mp (hℬ hi) _ (hk.map_mem hx) (hj.map_mem hx)

end LinearMap

namespace TauCeti

/-- Endomorphisms whose anticommutator is the identity must have shifts of
the same sign unless their module is trivial. -/
theorem InternalGrading.subsingleton_of_sign_ne {R V ι : Type*}
    [Semiring R] [AddCommMonoid V] [Module R V] [DecidableEq ι]
    [CommSemiring ι] [Module ι (Additive ℤˣ)] (G : InternalGrading R V ι)
    {k j : ι} {d s : Module.End R V}
    (hd : LinearMap.IsHomogeneous d G.piece G.piece k)
    (hs : LinearMap.IsHomogeneous s G.piece G.piece j)
    (hne : (-1 : ℤˣ) ^ k ≠ (-1 : ℤˣ) ^ j)
    (h : ∀ x, d (s x) + s (d x) = x) : Subsingleton V := by
  have he : d ∘ₗ s + s ∘ₗ d = LinearMap.id := LinearMap.ext h
  have hds : LinearMap.IsHomogeneous (d ∘ₗ s) G.piece G.piece (k + j) := by
    rw [add_comm k j]
    exact hd.comp hs
  have hi := hds.add (hs.comp hd)
  rw [he] at hi
  have hz := hi.eq_zero_of_sign_ne (LinearMap.isHomogeneous_id G.piece)
    G.isInternal.submodule_iSup_eq_top G.isInternal.submodule_iSupIndep.pairwiseDisjoint (by
      rw [uzpow_add, uzpow_zero]
      intro hm
      exact hne (mul_right_cancel (hm.trans (Int.units_mul_self ((-1 : ℤˣ) ^ j)).symm)))
  have hx (x : V) : x = 0 := LinearMap.congr_fun hz x
  exact ⟨fun x y ↦ (hx x).trans (hx y).symm⟩

end TauCeti
