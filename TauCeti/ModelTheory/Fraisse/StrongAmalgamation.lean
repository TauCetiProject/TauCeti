/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Fraisse
public import TauCeti.ModelTheory.Fraisse.Representative

/-!
# Strong amalgamation

A class of structures has the *strong amalgamation property* when any two embeddings of a common
structure into members of the class extend to a commuting square in which the images of the two
factors meet exactly in the image of the base. Ordinary amalgamation is Mathlib's
`FirstOrder.Language.Amalgamation`; strong amalgamation is the strengthening that also records
this intersection condition.

Strong amalgamation implies amalgamation and can be read off a representative family in the same
way as ordinary amalgamation. The two properties differ: in the empty language, the sets with at
most one element have ordinary amalgamation but not strong amalgamation.

## Main definitions

* `FirstOrder.Language.StrongAmalgamation`: the strong amalgamation property of a class.

## Main results

* `FirstOrder.Language.StrongAmalgamation.amalgamation`: strong amalgamation implies amalgamation.
* `FirstOrder.Language.strongAmalgamation_representativeClass_iff`: strong amalgamation of an
  isomorphism closure is equivalent to strong amalgamation of the representatives.
* `FirstOrder.Language.empty.amalgamation_subsingleton` and
  `FirstOrder.Language.empty.not_strongAmalgamation_subsingleton`: sets with at most one element
  have amalgamation but not strong amalgamation.
-/

public section

universe u v w

open CategoryTheory Set

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-- A class `K` has the *strong amalgamation property* when any pair of embeddings of a structure
`M` in `K` into other structures in `K` can be completed to a commuting square in `K` whose two
images meet exactly in the image of `M`. -/
def StrongAmalgamation (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ (M N P : Bundled.{w} L.Structure) (MN : M ↪[L] N) (MP : M ↪[L] P),
    M ∈ K → N ∈ K → P ∈ K →
      ∃ (Q : Bundled.{w} L.Structure) (NQ : N ↪[L] Q) (PQ : P ↪[L] Q),
        Q ∈ K ∧ NQ.comp MN = PQ.comp MP ∧
          range NQ ∩ range PQ = range (NQ.comp MN)

variable (K : Set (Bundled.{w} L.Structure))

/-- Unfolding lemma for `FirstOrder.Language.StrongAmalgamation`. -/
theorem strongAmalgamation_iff :
    StrongAmalgamation K ↔
      ∀ (M N P : Bundled.{w} L.Structure) (MN : M ↪[L] N) (MP : M ↪[L] P),
        M ∈ K → N ∈ K → P ∈ K →
          ∃ (Q : Bundled.{w} L.Structure) (NQ : N ↪[L] Q) (PQ : P ↪[L] Q),
            Q ∈ K ∧ NQ.comp MN = PQ.comp MP ∧
              range NQ ∩ range PQ = range (NQ.comp MN) := by
  rw [StrongAmalgamation]

variable {K}

/-- In a commuting square, the image of the base is contained in the intersection of the two
factor images. -/
theorem range_comp_subset_inter_range {M N P Q : Type*} [L.Structure M] [L.Structure N]
    [L.Structure P] [L.Structure Q] (MN : M ↪[L] N) (MP : M ↪[L] P) (NQ : N ↪[L] Q)
    (PQ : P ↪[L] Q) (h : NQ.comp MN = PQ.comp MP) :
    range (NQ.comp MN) ⊆ range NQ ∩ range PQ := by
  rintro x ⟨m, rfl⟩
  refine ⟨⟨MN m, (Embedding.comp_apply _ _ _).symm⟩, ⟨MP m, ?_⟩⟩
  rw [h, Embedding.comp_apply]

/-- **Strong amalgamation implies amalgamation.** The commuting square is retained and the
intersection condition is discarded. -/
theorem StrongAmalgamation.amalgamation (h : StrongAmalgamation K) : Amalgamation K := by
  rw [strongAmalgamation_iff] at h
  -- Mathlib's amalgamation asks for the commuting square without the intersection condition.
  unfold Amalgamation
  intro M N P MN MP hM hN hP
  obtain ⟨Q, NQ, PQ, hQ, hcomp, _⟩ := h M N P MN MP hM hN hP
  exact ⟨Q, NQ, PQ, hQ, hcomp⟩

variable {I : Type*} {F : I → Bundled.{w} L.Structure}

/-- Postcomposition with an equivalence takes the image of a range. -/
private theorem range_equiv_comp {X Y Z : Type*} [L.Structure X] [L.Structure Y]
    [L.Structure Z] (e : Y ≃[L] Z) (a : X ↪[L] Y) :
    range (e.toEmbedding.comp a) = e '' range a := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨a x, ⟨x, rfl⟩, by rw [Embedding.comp_apply, Language.Equiv.coe_toEmbedding]⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, by rw [Embedding.comp_apply, Language.Equiv.coe_toEmbedding]⟩

/-- Strong amalgamation of an isomorphism closure, read on the representatives. -/
theorem strongAmalgamation_representativeClass_iff :
    StrongAmalgamation (representativeClass F) ↔
      ∀ i j k (f : F i ↪[L] F j) (g : F i ↪[L] F k),
        ∃ (l : I) (a : F j ↪[L] F l) (b : F k ↪[L] F l),
          a.comp f = b.comp g ∧ range a ∩ range b = range (a.comp f) := by
  rw [strongAmalgamation_iff]
  refine ⟨fun h i j k f g => ?_, fun hap => ?_⟩
  · obtain ⟨Q, a, b, hQ, hab, hinter⟩ :=
      h _ _ _ f g (mem_representativeClass i) (mem_representativeClass j)
        (mem_representativeClass k)
    obtain ⟨l, ⟨e⟩⟩ := mem_representativeClass_iff.mp hQ
    refine ⟨l, e.toEmbedding.comp a, e.toEmbedding.comp b, ?_, ?_⟩
    · rw [Embedding.comp_assoc, hab, ← Embedding.comp_assoc]
    · rw [Embedding.comp_assoc, range_equiv_comp, range_equiv_comp, range_equiv_comp,
        ← image_inter e.injective, hinter]
  · intro M N P f g hM hN hP
    obtain ⟨i, ⟨eM⟩⟩ := mem_representativeClass_iff.mp hM
    obtain ⟨j, ⟨eN⟩⟩ := mem_representativeClass_iff.mp hN
    obtain ⟨k, ⟨eP⟩⟩ := mem_representativeClass_iff.mp hP
    obtain ⟨l, a, b, hcomp, hinter⟩ := hap i j k
      (eN.toEmbedding.comp (f.comp eM.symm.toEmbedding))
      (eP.toEmbedding.comp (g.comp eM.symm.toEmbedding))
    refine ⟨F l, a.comp eN.toEmbedding, b.comp eP.toEmbedding,
      mem_representativeClass l, ?_, ?_⟩
    · apply Embedding.ext
      intro x
      have hx := DFunLike.congr_fun hcomp (eM x)
      simpa only [Embedding.comp_apply, Language.Equiv.coe_toEmbedding,
        Language.Equiv.symm_apply_apply] using hx
    · have hsurj : ∀ {X Y Z : Type w} [L.Structure X] [L.Structure Y] [L.Structure Z]
          (a : Y ↪[L] Z) (e : X ≃[L] Y), range (a.comp e.toEmbedding) = range a := by
        intro X Y Z _ _ _ a e
        ext z
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨e x, by rw [Embedding.comp_apply, Language.Equiv.coe_toEmbedding]⟩
        · rintro ⟨y, rfl⟩
          exact ⟨e.symm y, by
            rw [Embedding.comp_apply, Language.Equiv.coe_toEmbedding,
              Language.Equiv.apply_symm_apply]⟩
      have hbase : range ((a.comp eN.toEmbedding).comp f) =
          range (a.comp (eN.toEmbedding.comp (f.comp eM.symm.toEmbedding))) := by
        have heq : a.comp (eN.toEmbedding.comp (f.comp eM.symm.toEmbedding)) =
            ((a.comp eN.toEmbedding).comp f).comp eM.symm.toEmbedding := by
          simp only [Embedding.comp_assoc]
        rw [heq, hsurj]
      rw [hsurj, hsurj, hinter, ← hbase]

namespace empty

/-- In the empty language, a set with at most one element embeds into any nonempty set. -/
private def embeddingToPoint {X Y : Type w} [Language.empty.Structure X]
    [Language.empty.Structure Y] [Subsingleton X] (y : Y) : X ↪[Language.empty] Y where
  toFun := fun _ => y
  inj' := fun _ _ _ => Subsingleton.elim _ _
  map_fun' := fun f => isEmptyElim f
  map_rel' := fun r => isEmptyElim r

private theorem embeddingToPoint_apply {X Y : Type w} [Language.empty.Structure X]
    [Language.empty.Structure Y] [Subsingleton X] (y : Y) (x : X) :
    embeddingToPoint (X := X) y x = y := by
  rw [embeddingToPoint]
  -- The underlying function of the constructed embedding is constant.
  rfl

/-- In the empty language, the class of sets with at most one element has the amalgamation
property. -/
theorem amalgamation_subsingleton :
    Amalgamation {M : Bundled.{w} Language.empty.Structure | Subsingleton M} := by
  classical
  unfold Amalgamation
  intro M N P f g _ hN hP
  have hN0 := hN
  have hP0 := hP
  rw [mem_ofPred_eq] at hN hP
  by_cases hn : Nonempty N
  · obtain ⟨n⟩ := hn
    refine ⟨N, Embedding.refl _ _, embeddingToPoint n, hN0, ?_⟩
    apply Embedding.ext
    intro m
    exact Subsingleton.elim _ _
  · by_cases hp : Nonempty P
    · obtain ⟨p⟩ := hp
      refine ⟨P, embeddingToPoint p, Embedding.refl _ _, hP0, ?_⟩
      apply Embedding.ext
      intro m
      exact Subsingleton.elim _ _
    · -- An empty set embeds into another empty set.
      let e : P ↪[Language.empty] N :=
        { toFun := fun x => (hp ⟨x⟩).elim
          inj' := fun x => (hp ⟨x⟩).elim
          map_fun' := fun f => isEmptyElim f
          map_rel' := fun r => isEmptyElim r }
      refine ⟨N, Embedding.refl _ _, e, hN0, ?_⟩
      apply Embedding.ext
      intro m
      exact (hn ⟨f m⟩).elim

/-- In the empty language, the class of sets with at most one element does not have the strong
amalgamation property: two one-element extensions of the empty set cannot meet only in the empty
set. -/
theorem not_strongAmalgamation_subsingleton :
    ¬ StrongAmalgamation {M : Bundled.{w} Language.empty.Structure | Subsingleton M} := by
  let E := ULift.{w} Empty
  let U := ULift.{w} Unit
  let : Language.empty.Structure E := Language.emptyStructure
  let : Language.empty.Structure U := Language.emptyStructure
  rw [strongAmalgamation_iff]
  intro h
  let e : E ↪[Language.empty] U :=
    { toFun := fun x => Empty.elim x.down
      inj' := fun x => Empty.elim x.down
      map_fun' := fun f => isEmptyElim f
      map_rel' := fun r => isEmptyElim r }
  obtain ⟨Q, a, b, hQ, _, hinter⟩ :=
    h (.of E) (.of U) (.of U) e e inferInstanceAs (Subsingleton E)
      inferInstanceAs (Subsingleton U) inferInstanceAs (Subsingleton U)
  have hQ' : Subsingleton Q := hQ
  have hmem : a (ULift.up ()) ∈ range a ∩ range b :=
    ⟨⟨ULift.up (), rfl⟩, ⟨ULift.up (), hQ'.elim _ _⟩⟩
  rw [hinter] at hmem
  obtain ⟨x, _⟩ := hmem
  exact Empty.elim (show E from x).down

end empty

end FirstOrder.Language
