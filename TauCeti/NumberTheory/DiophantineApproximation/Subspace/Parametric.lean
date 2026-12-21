/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Volume

import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Penultimate.Finite
import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Wedge.Grid

/-!
# The parametric Subspace Theorem

Let `L v i` be linear forms on `ι → K`, linearly independent at every infinite place and at every
place of a finite set `S₀` of finite places, and let `c` be a system of exponents of negative
weight. The parametric Subspace Theorem says that the approximation domains
`TauCeti.NumberField.approxDomain S₀ L c Q` of all large levels `Q` lie in finitely many proper
subspaces of `ι → K`, fixed independently of `Q`
(`TauCeti.NumberField.exists_finset_submodule_forall_approxDomain_subset`). The non-parametric
Subspace Theorem follows by taking `Q` to be the height of a solution, after the reduction of a
system of inequalities to finitely many exponent systems.

The proof combines two finiteness statements. Above a level, every domain spans `0` or lies in the
subspace `TauCeti.recoverSpan p U` recovered from a hyperplane `U` of Plücker coordinates spanned,
at the same level, by the domain of one of finitely many fixed systems of wedge exponents of
negative weight (`TauCeti.NumberField.exists_finset_forall_approxSpan_eq_bot_or_le_recoverSpan`).
For each such fixed system the hyperplanes spanned by its domains are finitely many, by the
penultimate-minimum theorem (`TauCeti.NumberField.finite_setOf_approxSpan`) applied to the wedge
forms. Recovery from a proper subspace in positive degree gives a proper subspace
(`TauCeti.recoverSpan_eq_top_iff`).

The members of the finite set are subspaces containing the domains, not the spans of the domains
themselves.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
  7.5.30–7.5.33.
* J.-H. Evertse and H. P. Schlickewei, *A quantitative version of the absolute subspace theorem*,
  J. reine angew. Math. 548 (2002), 21–127.
-/

public section

open Module NumberField Set.powersetCard

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

/-- **The parametric Subspace Theorem** (Bombieri–Gubler 7.5.30–7.5.32; Evertse–Schlickewei 2002).
Let the forms `L` be linearly independent at every infinite place and at every place of `S₀`, and
let `approxWeight S₀ c < 0`. There are a finite set `T` of proper subspaces of `ι → K` and a level
`Q₀` such that for every `Q ≥ Q₀` the approximation domain `approxDomain S₀ L c Q` lies in a
member of `T`. -/
theorem exists_finset_submodule_forall_approxDomain_subset {S₀ : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLFin : ∀ v ∈ S₀, LinearIndependent K (L v.val)) {c : AbsoluteValue K ℝ → ι → ℝ}
    (hc : approxWeight S₀ c < 0) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∃ Q₀ : ℝ, ∀ Q ≥ Q₀, ∃ W ∈ T, approxDomain S₀ L c Q ⊆ W := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- With no coordinates the weight is `0`.
    simp at hc
  -- The recovery theorem orders the coordinates; any order will do, since none appears below.
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  set N := Fintype.card ι
  obtain ⟨Q₁, 𝒞, h𝒞, hrec⟩ :=
    exists_finset_forall_approxSpan_eq_bot_or_le_recoverSpan hLInf hLFin hc
  -- The hyperplanes spanned by the domains of a wedge system at the levels `Q ≥ 1`.
  let H (p : ℕ) (c' : AbsoluteValue K ℝ → Set.powersetCard ι p → ℝ) :
      Set (Submodule K (Set.powersetCard ι p → K)) :=
    {V | ∃ Q, 1 ≤ Q ∧ finrank K V = Fintype.card (Set.powersetCard ι p) - 1 ∧
      approxSpan S₀ (fun v ↦ wedgeForms (L v) p) c' Q = V}
  have hH (p : ℕ) (c' : AbsoluteValue K ℝ → Set.powersetCard ι p → ℝ) (hc' : c' ∈ 𝒞 p) :
      (H p c').Finite :=
    finite_setOf_approxSpan (L := fun v ↦ wedgeForms (L v) p)
      (fun v ↦ linearIndependent_wedgeForms (hLInf v) p)
      (fun v hv ↦ linearIndependent_wedgeForms (hLFin v hv) p) (h𝒞 p c' hc')
  let T₀ : Set (Submodule K (ι → K)) :=
    insert ⊥ (⋃ p ∈ Finset.Ioo 0 N, ⋃ c' ∈ 𝒞 p, recoverSpan p '' H p c')
  have hT₀ : T₀.Finite :=
    ((Finset.Ioo 0 N).finite_toSet.biUnion fun p _ ↦
      (𝒞 p).finite_toSet.biUnion fun c' hc' ↦ (hH p c' hc').image _).insert ⊥
  refine ⟨hT₀.toFinset, fun W hW ↦ ?_, max Q₁ 1, fun Q hQ ↦ ?_⟩
  · rw [Set.Finite.mem_toFinset] at hW
    obtain rfl | hW := hW
    · exact bot_ne_top
    simp only [Set.mem_iUnion, Set.mem_image] at hW
    obtain ⟨p, hp, c', -, V, ⟨-, -, hV, -⟩, rfl⟩ := hW
    have hp := Finset.mem_Ioo.1 hp
    -- A hyperplane is proper, since the coordinate space has positive dimension.
    have hcard : 0 < Fintype.card (Set.powersetCard ι p) := by
      rw [fintypeCard]
      exact Nat.choose_pos hp.2.le
    rw [Ne, recoverSpan_eq_top_iff hp.1]
    rintro rfl
    rw [finrank_top, Module.finrank_fintype_fun_eq_card] at hV
    omega
  · obtain h | ⟨p, hp, hpN, c', hc', hrank, hle⟩ := hrec Q ((le_max_left _ _).trans hQ)
    · exact ⟨⊥, by simp [T₀], approxSpan_le_iff.1 h.le⟩
    refine ⟨_, ?_, approxSpan_le_iff.1 hle⟩
    rw [Set.Finite.mem_toFinset]
    refine Set.mem_insert_of_mem _ (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_Ioo.2 ⟨hp, hpN⟩))
      (Set.mem_biUnion hc' ⟨_, ⟨Q, (le_max_right _ _).trans hQ, ?_, rfl⟩, rfl⟩))
    rw [fintypeCard]
    omega

end TauCeti.NumberField
