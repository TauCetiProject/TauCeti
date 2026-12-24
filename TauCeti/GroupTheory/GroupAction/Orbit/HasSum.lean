/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import TauCeti.GroupTheory.GroupAction.Quotient.Basic

/-!
# Summing along an orbit map

Pulling back a summable family from an orbit to the acting group repeats each term once
per element of the stabilizer. For a finite stabilizer this transports summability as well as
the value of the sum, for instance when lifting a square-summable function to the group.
-/

public section

open MulAction

/-- For a point with finite stabilizer, the sum along the orbit map is the stabilizer order
times the sum over the orbit. -/
@[to_additive /-- For a point with finite stabilizer under an additive action, the sum along
  the orbit map is the stabilizer order times the sum over the orbit. -/]
theorem HasSum.comp_smul_of_finite_stabilizer {G X A : Type*} [Group G] [MulAction G X]
    [AddCommMonoid A] [TopologicalSpace A] [ContinuousAdd A] {x : X} [Finite (stabilizer G x)]
    {f : orbit G x → A} {a : A} (hf : HasSum f a) :
    HasSum (fun g : G ↦ f ⟨g • x, mem_orbit x g⟩) (Nat.card (stabilizer G x) • a) := by
  classical
  let := Fintype.ofFinite (stabilizer G x)
  -- In orbit-stabilizer coordinates each slice with fixed second coordinate is one copy.
  let F (h : stabilizer G x) (p : orbit G x × stabilizer G x) := if p.2 = h then f p.1 else 0
  have hF (h : stabilizer G x) : HasSum (F h) a := by
    refine ((Prod.mk_left_injective h).hasSum_iff ?_).mp ?_
    · rintro ⟨y, k⟩ hk
      exact ite_eq_right fun e ↦ hk ⟨y, Prod.ext rfl e.symm⟩
    · simpa only [Function.comp_def, F, ite_true] using hf
  have h := hasSum_sum (s := Finset.univ) fun k _ ↦ hF k
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card] at h
  refine ((orbitProdStabilizerEquivGroup G x).symm.hasSum_iff.mpr h).congr_fun fun g ↦ ?_
  simp only [Function.comp_def, F, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact congrArg f (Subtype.ext (orbitProdStabilizerEquivGroup_symm_apply_fst x g))
