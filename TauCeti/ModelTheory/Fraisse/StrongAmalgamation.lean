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
way as ordinary amalgamation.

## Main definitions

* `FirstOrder.Language.StrongAmalgamation`: the strong amalgamation property of a class.

## Main results

* `FirstOrder.Language.StrongAmalgamation.amalgamation`: strong amalgamation implies amalgamation.
* `FirstOrder.Language.strongAmalgamation_representativeClass_iff`: strong amalgamation of an
  isomorphism closure is equivalent to strong amalgamation of the representatives.
-/

public section

universe w

open CategoryTheory FirstOrder FirstOrder.Language Set

namespace FirstOrder.Language

variable {L : Language} (K : Set (Bundled.{w} L.Structure))

/-- A class `K` has the *strong amalgamation property* when any pair of embeddings of a structure
`M` in `K` into other structures in `K` can be completed to a commuting square in `K` whose two
images meet exactly in the image of `M`. -/
def StrongAmalgamation : Prop :=
  ∀ (M N P : Bundled.{w} L.Structure) (MN : M ↪[L] N) (MP : M ↪[L] P),
    M ∈ K → N ∈ K → P ∈ K →
      ∃ (Q : Bundled.{w} L.Structure) (NQ : N ↪[L] Q) (PQ : P ↪[L] Q),
        Q ∈ K ∧ NQ.comp MN = PQ.comp MP ∧
          range NQ ∩ range PQ = range (NQ.comp MN)

/-- Unfolding lemma for `FirstOrder.Language.StrongAmalgamation`. -/
theorem strongAmalgamation_iff :
    StrongAmalgamation K ↔
      ∀ (M N P : Bundled.{w} L.Structure) (MN : M ↪[L] N) (MP : M ↪[L] P),
        M ∈ K → N ∈ K → P ∈ K →
          ∃ (Q : Bundled.{w} L.Structure) (NQ : N ↪[L] Q) (PQ : P ↪[L] Q),
            Q ∈ K ∧ NQ.comp MN = PQ.comp MP ∧
              range NQ ∩ range PQ = range (NQ.comp MN) :=
  Iff.rfl

variable {K}

/-- The image of the base is contained in the intersection of the two factor images. -/
theorem range_comp_subset_inter_range {M N P Q : Type*} [L.Structure M] [L.Structure N]
    [L.Structure P] [L.Structure Q] (MN : M ↪[L] N) (MP : M ↪[L] P) (NQ : N ↪[L] Q)
    (PQ : P ↪[L] Q) (h : NQ.comp MN = PQ.comp MP) :
    range (NQ.comp MN) ⊆ range NQ ∩ range PQ := by
  intro x hx
  obtain ⟨m, rfl⟩ := hx
  refine ⟨⟨MN m, rfl⟩, ⟨MP m, ?_⟩⟩
  simpa [Embedding.comp_apply] using (DFunLike.congr_fun h m).symm

/-- **Strong amalgamation implies amalgamation.** The commuting square is retained and the
intersection condition is discarded. -/
theorem StrongAmalgamation.amalgamation (h : StrongAmalgamation K) : Amalgamation K := by
  intro M N P MN MP hM hN hP
  obtain ⟨Q, NQ, PQ, hQ, hcomp, _⟩ := h M N P MN MP hM hN hP
  exact ⟨Q, NQ, PQ, hQ, hcomp⟩

variable {I : Type*} {F : I → Bundled.{w} L.Structure}

/-- Strong amalgamation of an isomorphism closure, read on the representatives. -/
theorem strongAmalgamation_representativeClass_iff :
    StrongAmalgamation (representativeClass F) ↔
      ∀ i j k (f : F i ↪[L] F j) (g : F i ↪[L] F k),
        ∃ (l : I) (a : F j ↪[L] F l) (b : F k ↪[L] F l),
          a.comp f = b.comp g ∧ range a ∩ range b = range (a.comp f) := by
  refine ⟨fun h i j k f g => ?_, fun hap => ?_⟩
  · obtain ⟨Q, a, b, hQ, hab, hinter⟩ :=
      h _ _ _ f g (mem_representativeClass i) (mem_representativeClass j)
        (mem_representativeClass k)
    obtain ⟨l, ⟨e⟩⟩ := mem_representativeClass_iff.mp hQ
    refine ⟨l, e.toEmbedding.comp a, e.toEmbedding.comp b, ?_, ?_⟩
    · rw [Embedding.comp_assoc, hab, ← Embedding.comp_assoc]
    · ext x
      constructor
      · intro hx
        obtain ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ := hx
        have hy' : e.symm x = a y := e.injective (by simpa using hy.symm)
        have hz' : e.symm x = b z := e.injective (by simpa using hz.symm)
        have : e.symm x ∈ range a ∩ range b := ⟨⟨y, hy'.symm⟩, ⟨z, hz'.symm⟩⟩
        obtain ⟨m, hm⟩ := hinter ▸ this
        exact ⟨m, by simpa [Embedding.comp_apply] using congrArg e hm⟩
      · intro hx
        obtain ⟨m, hm⟩ := hx
        have : e.symm x ∈ range (a.comp f) :=
          ⟨m, e.injective (by simpa [Embedding.comp_apply] using hm)⟩
        obtain ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ := hinter ▸ this
        exact ⟨⟨y, by simpa using congrArg e hy⟩, ⟨z, by simpa using congrArg e hz⟩⟩
  · intro M N P f g hM hN hP
    obtain ⟨i, ⟨eM⟩⟩ := mem_representativeClass_iff.mp hM
    obtain ⟨j, ⟨eN⟩⟩ := mem_representativeClass_iff.mp hN
    obtain ⟨k, ⟨eP⟩⟩ := mem_representativeClass_iff.mp hP
    obtain ⟨l, a, b, hcomp, hinter⟩ := hap i j k
      (eN.toEmbedding.comp (f.comp eM.symm.toEmbedding))
      (eP.toEmbedding.comp (g.comp eM.symm.toEmbedding))
    refine ⟨F l, a.comp eN.toEmbedding, b.comp eP.toEmbedding, mem_representativeClass l, ?_, ?_⟩
    · ext x
      have hx := congrArg (fun h : F i ↪[L] F l => h (eM x)) hcomp
      simpa only [Embedding.comp_apply, Language.Equiv.coe_toEmbedding,
        Language.Equiv.symm_apply_apply] using hx
    · have hbase : range ((a.comp eN.toEmbedding).comp f) =
          range (a.comp (eN.toEmbedding.comp (f.comp eM.symm.toEmbedding))) := by
        ext x
        constructor
        · intro ⟨m, hm⟩
          exact ⟨eM m, by simpa [Embedding.comp_apply] using hm⟩
        · intro ⟨m, hm⟩
          exact ⟨eM.symm m, by simpa [Embedding.comp_apply] using hm⟩
      have hNrange : range (a.comp eN.toEmbedding) = range a := by
        ext x
        constructor
        · intro ⟨n, hn⟩; exact ⟨eN n, hn⟩
        · intro ⟨n, hn⟩; exact ⟨eN.symm n, by simpa using hn⟩
      have hPrange : range (b.comp eP.toEmbedding) = range b := by
        ext x
        constructor
        · intro ⟨p, hp⟩; exact ⟨eP p, hp⟩
        · intro ⟨p, hp⟩; exact ⟨eP.symm p, by simpa using hp⟩
      rw [hNrange, hPrange, hinter, ← hbase]

end FirstOrder.Language
