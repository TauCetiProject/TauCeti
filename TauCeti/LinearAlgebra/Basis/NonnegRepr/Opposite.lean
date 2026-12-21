/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import TauCeti.LinearAlgebra.Basis.NonnegRepr.Incidence
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import TauCeti.LinearAlgebra.Dual.Lexicographic

/-!
# Opposite flags of dual chambers

For a finite covering by simplicial chambers with disjoint interiors, suppose every
normal has coordinates of one sign in every basis. Then each chamber facet has a
unique neighbour across it. In particular, `Module.Basis.exists_dualFacet_involution`
pairs all the flags without requiring reflections preserving the chamber system.

Perturb a relative interior point of the facet outwards. Sign coherence identifies
the active face of any chamber containing the new point, and disjointness detects
the unique chamber on that side.
-/

public section

open Submodule

namespace Module.Basis

variable {𝕜 E P : Type*} {J : P → Type*}

/-- In any presentation of a facet as a dual face, exactly one index vanishes. -/
theorem exists_singleton_of_dualFace_eq_dualFacet {ι κ : Type*}
    [CommSemiring 𝕜] [Nontrivial 𝕜] [Preorder 𝕜] [ZeroLEOneClass 𝕜] [AddCommMonoid E]
    [Module 𝕜 E] (a : Basis ι 𝕜 E) (c : Basis κ 𝕜 E) {s : Set ι} {j : κ}
    (h : a.dualFace s = c.dualFacet j) : ∃ i, s = {i} := by
  have he : span 𝕜 (a '' s) = span 𝕜 (c '' {j}) := by
    rw [← dualCoannihilator_span_dualFace, ← dualCoannihilator_span_dualFace,
      dualFace_singleton, h]
  apply Set.ncard_eq_one.mp
  rw [← Set.ncard_image_of_injective s a.injective,
    ← finrank_span_set_eq_ncard (a.linearIndepOn s).id_image, he,
    finrank_span_set_eq_ncard (c.linearIndepOn {j}).id_image]
  simp

variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [Finite (Σ p, J p)] (b : ∀ p, Basis (J p) 𝕜 E)
  (hs : ∀ p q j, (∀ i, 0 ≤ (b p).repr (b q j) i) ∨ ∀ i, (b p).repr (b q j) i ≤ 0)

include hs in
-- The test point lies in precisely the opposite chambers, strictly in each one.
private theorem exists_across_dualFacet (p : P) (i : J p) :
    ∃ z : Dual 𝕜 E, ∀ q,
      ((∀ j, 0 ≤ z (b q j)) →
        ∃ j, (b p).dualFacet i = (b q).dualFacet j ∧ (b p).repr (b q j) i < 0) ∧
      (∀ j, (b p).dualFacet i = (b q).dualFacet j → (b p).repr (b q j) i < 0 →
        ∀ k, 0 < z (b q k)) := by
  classical
  let x := (b p).constr 𝕜 (fun k ↦ if k = i then (0 : 𝕜) else 1)
  have hx : ∀ k, 0 ≤ x (b p k) := by simp [x, apply_ite]
  have he : dualFaceAt b x = (b p).dualFacet i := by
    rw [dualFaceAt_eq b hx (fun q _ ↦ hs p q)]
    have : {k | x (b p k) = 0} = {i} := by ext; simp [x]
    rw [this, dualFace_singleton]
  obtain ⟨ε, -, hz⟩ := Dual.exists_forall_lexicographic_sign x (-(b p).coord i)
    (fun u : Σ p, J p ↦ b u.1 u.2)
  simp only [LinearMap.neg_apply, coord_apply, neg_nonneg, neg_eq_zero] at hz
  refine ⟨x + ε • -(b p).coord i, fun q ↦ ?_⟩
  have hface (hq : ∀ j, 0 ≤ x (b q j)) :
      (b q).dualFace {j | x (b q j) = 0} = (b p).dualFacet i :=
    (dualFaceAt_eq b hq (fun r _ ↦ hs q r)).symm.trans he
  constructor
  · intro hq
    have hf := hface fun j ↦ ((hz ⟨q, j⟩).1.mp (hq j)).1
    obtain ⟨j, hj⟩ := (b q).exists_singleton_of_dualFace_eq_dualFacet (b p) hf
    rw [hj, dualFace_singleton] at hf
    have h₀ : x (b q j) = 0 := by
      rw [← Set.mem_ofPred_eq (p := fun k ↦ x (b q k) = 0), hj]
      exact Set.mem_singleton _
    have hle := ((hz ⟨q, j⟩).1.mp (hq j)).2 h₀
    refine ⟨j, hf.symm, hle.lt_of_ne fun h ↦ ?_⟩
    have hm := (b p).eq_smul_of_dualFacet_subset (b q) hf.symm.subset
    rw [h, zero_smul] at hm
    exact (b q).ne_zero j hm
  · intro j hf hn k
    have hq := ((b q).mem_dualFacet_iff.mp ((he.trans hf) ▸ mem_dualFaceAt_self b x)).2
    have hj : {l | x (b q l) = 0} = {j} := by
      rw [← dualFace_inj (b q), hface hq, dualFace_singleton, hf]
    have hk (h : x (b q k) = 0) : (b p).repr (b q k) i < 0 := by
      have : k = j := by rwa [← Set.mem_singleton_iff, ← hj, Set.mem_ofPred_eq]
      exact this.symm ▸ hn
    exact ((hz ⟨q, k⟩).1.mpr ⟨hq k, fun h ↦ (hk h).le⟩).lt_of_ne fun h ↦ by
      obtain ⟨h₁, h₂⟩ := (hz ⟨q, k⟩).2.mp h.symm
      exact (hk h₁).ne h₂

variable (hcov : ∀ x : Dual 𝕜 E, ∃ p, ∀ i, 0 ≤ x (b p i))
  (hsep : Pairwise fun p q ↦ Disjoint {x : Dual 𝕜 E | ∀ i, 0 < x (b p i)}
    {x : Dual 𝕜 E | ∀ j, 0 < x (b q j)})

include hs hcov hsep

/-- Each flag has exactly one partner defining the same facet with the opposite
orientation. The second condition compares the normals in the first basis. -/
theorem existsUnique_opposite_dualFacet (u : Σ p, J p) :
    ∃! v : Σ p, J p, (b u.1).dualFacet u.2 = (b v.1).dualFacet v.2 ∧
      (b u.1).repr (b v.1 v.2) u.2 < 0 := by
  obtain ⟨z, hz⟩ := exists_across_dualFacet b hs u.1 u.2
  obtain ⟨p, hp⟩ := hcov z
  obtain ⟨i, hi, hn⟩ := (hz p).1 hp
  refine ⟨⟨p, i⟩, ⟨hi, hn⟩, ?_⟩
  rintro ⟨q, j⟩ ⟨hj, hm⟩
  have : q = p := by
    by_contra h
    have hq : z ∈ {x : Dual 𝕜 E | ∀ k, 0 < x (b q k)} := (hz q).2 j hj hm
    exact Set.disjoint_left.mp (hsep h) hq ((hz p).2 i hi hn)
  subst q
  have he : (b p).dualFace {j} = (b p).dualFace {i} := by
    rw [dualFace_singleton, dualFace_singleton]
    exact hj.symm.trans hi
  exact congrArg (Sigma.mk p) (Set.singleton_injective ((b p).dualFace_inj.mp he))

/-- The involution crossing each facet of a finite sign-coherent chamber decomposition.
The two flags in each orbit are all the flags with that facet. -/
theorem exists_dualFacet_involution :
    ∃ τ : Equiv.Perm (Σ p, J p), Function.Involutive τ ∧
      (∀ u, (b u.1).repr (b (τ u).1 (τ u).2) u.2 < 0) ∧
      ∀ u v, (b u.1).dualFacet u.2 = (b v.1).dualFacet v.2 ↔ v = u ∨ v = τ u := by
  choose τ hτ hu using fun u ↦ (existsUnique_opposite_dualFacet b hs hcov hsep u)
  have hinv : Function.Involutive τ := by
    intro u
    obtain ⟨hf, hn⟩ := hτ u
    refine (hu (τ u) u ⟨hf.symm, ?_⟩).symm
    have he := congrArg ((b (τ u).1).coord (τ u).2)
      ((b u.1).eq_smul_of_dualFacet_subset _ hf.subset)
    rw [map_smul, coord_apply, coord_apply, repr_self, Finsupp.single_eq_same, smul_eq_mul] at he
    by_contra! h
    exact one_pos.not_ge (he.trans_le (mul_nonpos_of_nonpos_of_nonneg hn.le h))
  refine ⟨hinv.toPerm τ, hinv, fun u ↦ (hτ u).2, fun u v ↦ ⟨fun hf ↦ ?_, ?_⟩⟩
  · -- A third flag would have to be opposite to one of the two.
    by_cases hn : (b u.1).repr (b v.1 v.2) u.2 < 0
    · exact Or.inr (hu u v ⟨hf, hn⟩)
    have hf' := (hτ u).1.symm.trans hf
    refine Or.inl ((hu (τ u) v ⟨hf', ?_⟩).trans (hinv u))
    have he := (b (τ u).1).eq_smul_of_dualFacet_subset _ hf'.subset
    by_contra! h
    have hp := h.lt_of_ne fun hz ↦ (b v.1).ne_zero v.2 (by
      rw [← hz, zero_smul] at he
      exact he)
    apply hn
    have hc := congrArg ((b u.1).coord u.2) he
    rw [map_smul, coord_apply, coord_apply, smul_eq_mul] at hc
    exact hc.trans_lt (mul_neg_of_pos_of_neg hp (hτ u).2)
  · rintro (rfl | rfl)
    · rfl
    · exact (hτ u).1

end Module.Basis
