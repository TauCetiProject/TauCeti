/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.BackAndForth.Family
public import TauCeti.ModelTheory.Saturation.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Saturation and back-and-forth families

Structures linked by a back-and-forth family agree on `ℵ₀`-saturation. One member of the witnessing
family covers any given finite set of parameters. The two structures then have the same
complete theory with these parameters named. After realizing a type on the saturated side,
one back step puts the realization in the range of a partial isomorphism that still matches
all the parameters.

For dense linear orders without endpoints, this lets us deduce saturation by comparison
with a saturated elementary extension.
-/

public section

open FirstOrder FirstOrder.Language
open scoped Cardinal

namespace TauCeti.IsBackAndForth

universe w

variable {L : Language} {M N : Type*} [L.Structure M] [L.Structure N]
  {F : Set (M ≃ₚ[L] N)}

/-- A back-and-forth family transfers saturation over finite sets of parameters. -/
theorem isSaturated_aleph0 (h : IsBackAndForth F)
    (hN : L.IsSaturated (ℵ₀ : Cardinal.{w}) N) : L.IsSaturated (ℵ₀ : Cardinal.{w}) M := by
  refine ⟨fun {ι} a ha => ?_⟩
  have : Finite ι := Cardinal.mk_lt_aleph0_iff.1 ha
  -- Cover the finite parameter set by repeated forth steps.
  have cover (s : Set M) (hs : s.Finite) : ∃ f ∈ F, s ⊆ f.dom := by
    induction s, hs using Set.Finite.induction_on with
    | empty =>
      obtain ⟨f, hf⟩ := h.nonempty
      exact ⟨f, hf, Set.empty_subset _⟩
    | @insert x s _ _ ih =>
      obtain ⟨f, hf, hs⟩ := ih
      obtain ⟨g, hg, hfg, hx⟩ := h.forth f hf x
      exact ⟨g, hg, Set.insert_subset hx (hs.trans (PartialEquiv.dom_le_dom hfg))⟩
  obtain ⟨f, hf, hdom⟩ := cover _ (Set.finite_range a)
  have ha' (i : ι) : a i ∈ f.dom := hdom (Set.mem_range_self i)
  let b : ι → N := fun i => f.toEquiv ⟨a i, ha' i⟩
  let : (constantsOn ι).Structure M := constantsOn.structure a
  let : (constantsOn ι).Structure N := constantsOn.structure b
  have hab : M ≅[L[[ι]]] N :=
    h.elementarilyEquivalent_withConstants hf fun i => ⟨ha' i, rfl⟩
  intro p
  -- Only the base theory changes. The set of sentences of the type stays the same.
  let q : (L[[ι]].completeTheory N).CompleteType Unit :=
    ⟨p.toTheory, by rw [← hab.completeTheory_eq]; exact p.subset, p.isMaximal⟩
  obtain ⟨hne, y, hy⟩ := hN.realize b ha q
  obtain ⟨g, hg, hfg, hy'⟩ := h.back f hf (y ())
  let z := g.toEquiv.symm ⟨y (), hy'⟩
  have : Nonempty M := ⟨z⟩
  refine ⟨inferInstance, fun _ => (z : M), SetLike.ext fun σ => ?_⟩
  have hσ : σ ∈ (L[[ι]].completeTheory N).typeOf y ↔ σ ∈ p := by
    rw [hy]
    rfl
  rw [← hσ, Theory.CompleteType.mem_typeOf_iff_realize_constantsVarsEquiv a,
    Theory.CompleteType.mem_typeOf_iff_realize_constantsVarsEquiv b]
  let v : ι ⊕ Unit → g.dom :=
    Sum.elim (fun i => ⟨a i, PartialEquiv.dom_le_dom hfg (ha' i)⟩) fun _ => z
  have hv : (fun i => (g.toEquiv (v i) : N)) = Sum.elim b y := by
    funext i
    rcases i with i | ⟨⟩
    · exact PartialEquiv.toEquiv_apply_of_le hfg (ha' i)
    · simp [v, z]
  have hv' : (fun i => (v i : M)) = Sum.elim a (fun _ => (z : M)) := by
    funext i
    cases i <;> rfl
  rw [← hv, ← hv']
  exact h.realize_iff hg _ v

/-- Structures linked by a back-and-forth family agree on `ℵ₀`-saturation. -/
theorem isSaturated_aleph0_iff (h : IsBackAndForth F) :
    L.IsSaturated (ℵ₀ : Cardinal.{w}) M ↔ L.IsSaturated (ℵ₀ : Cardinal.{w}) N :=
  ⟨h.symm.isSaturated_aleph0, h.isSaturated_aleph0⟩

end TauCeti.IsBackAndForth
