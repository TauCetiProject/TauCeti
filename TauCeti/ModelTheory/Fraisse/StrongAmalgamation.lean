/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Fraisse
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Set
public import TauCeti.ModelTheory.Fraisse.Representative

/-!
# Strong amalgamation

A class of structures has the *strong amalgamation property* when any two embeddings of a common
structure into members of the class extend to a commuting square in which the images of the two
factors meet exactly in the image of the base. Ordinary amalgamation is Mathlib's
`FirstOrder.Language.Amalgamation`; strong amalgamation is the strengthening that also records
this intersection condition.

Strong amalgamation implies amalgamation and can be read off a representative family in the same
way as ordinary amalgamation. The two properties differ: in the empty language, for every `m`, the
finite sets with at most `m` elements have ordinary amalgamation, but for `m ≥ 1` they do not have
strong amalgamation.

## Main definitions

* `FirstOrder.Language.StrongAmalgamation`: the strong amalgamation property of a class.

## Main results

* `FirstOrder.Language.StrongAmalgamation.amalgamation`: strong amalgamation implies amalgamation.
* `FirstOrder.Language.strongAmalgamation_representativeClass_iff`: strong amalgamation of an
  isomorphism closure is equivalent to strong amalgamation of the representatives.
* `FirstOrder.Language.empty.amalgamation_card_le` and
  `FirstOrder.Language.empty.not_strongAmalgamation_card_le`: finite sets with at most `m` elements
  have amalgamation, but for `m ≥ 1` they do not have strong amalgamation.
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
theorem Embedding.range_comp_subset_inter_range {M N P Q : Type*} [L.Structure M] [L.Structure N]
    [L.Structure P] [L.Structure Q] (MN : M ↪[L] N) (MP : M ↪[L] P) (NQ : N ↪[L] Q)
    (PQ : P ↪[L] Q) (h : NQ.comp MN = PQ.comp MP) :
    range (NQ.comp MN) ⊆ range NQ ∩ range PQ := by
  rintro x ⟨m, rfl⟩
  refine ⟨⟨MN m, (Embedding.comp_apply _ _ _).symm⟩, ⟨MP m, ?_⟩⟩
  rw [h, Embedding.comp_apply]

/-- Strong amalgamation implies amalgamation. -/
theorem StrongAmalgamation.amalgamation (h : StrongAmalgamation K) : Amalgamation K := by
  rw [strongAmalgamation_iff] at h
  -- Mathlib's amalgamation asks for the commuting square without the intersection condition.
  unfold Amalgamation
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
  rw [strongAmalgamation_iff]
  refine ⟨fun h i j k f g => ?_, fun hap => ?_⟩
  · obtain ⟨Q, a, b, hQ, hab, hinter⟩ :=
      h _ _ _ f g (mem_representativeClass i) (mem_representativeClass j)
        (mem_representativeClass k)
    obtain ⟨l, ⟨e⟩⟩ := mem_representativeClass_iff.mp hQ
    refine ⟨l, e.toEmbedding.comp a, e.toEmbedding.comp b, ?_, ?_⟩
    · exact Embedding.comp_comp_eq_of_comp_eq e.toEmbedding hab
    · have hco : ∀ (X : Bundled.{w} L.Structure) (c : X ↪[L] Q),
          (⇑(e.toEmbedding.comp c) : X → F l) = ⇑e ∘ ⇑c := by
        intro X c
        ext x
        simp only [Embedding.comp_apply, Language.Equiv.coe_toEmbedding, Function.comp_apply]
      rw [Embedding.comp_assoc, hco _ a, hco _ b, hco _ (a.comp f), Set.range_comp,
        Set.range_comp, Set.range_comp, ← image_inter e.injective, hinter]
  · intro M N P f g hM hN hP
    obtain ⟨i, ⟨eM⟩⟩ := mem_representativeClass_iff.mp hM
    obtain ⟨j, ⟨eN⟩⟩ := mem_representativeClass_iff.mp hN
    obtain ⟨k, ⟨eP⟩⟩ := mem_representativeClass_iff.mp hP
    obtain ⟨l, a, b, hcomp, hinter⟩ := hap i j k
      (eN.toEmbedding.comp (f.comp eM.symm.toEmbedding))
      (eP.toEmbedding.comp (g.comp eM.symm.toEmbedding))
    refine ⟨F l, a.comp eN.toEmbedding, b.comp eP.toEmbedding,
      mem_representativeClass l, ?_, ?_⟩
    · exact Equiv.comp_toEmbedding_comp_eq_comp_toEmbedding_comp eM eN eP hcomp
    · have hbase : range ((a.comp eN.toEmbedding).comp f) =
          range (a.comp (eN.toEmbedding.comp (f.comp eM.symm.toEmbedding))) := by
        have heq : a.comp (eN.toEmbedding.comp (f.comp eM.symm.toEmbedding)) =
            ((a.comp eN.toEmbedding).comp f).comp eM.symm.toEmbedding := by
          simp only [Embedding.comp_assoc]
        rw [heq]
        exact (EquivLike.range_comp ⇑((a.comp eN.toEmbedding).comp f) eM.symm).symm
      have hcoN : (⇑(a.comp eN.toEmbedding) : N → F l) = ⇑a ∘ ⇑eN := by
        ext x
        simp only [Embedding.comp_apply, Language.Equiv.coe_toEmbedding, Function.comp_apply]
      have hcoP : (⇑(b.comp eP.toEmbedding) : P → F l) = ⇑b ∘ ⇑eP := by
        ext x
        simp only [Embedding.comp_apply, Language.Equiv.coe_toEmbedding, Function.comp_apply]
      rw [hcoN, hcoP, EquivLike.range_comp, EquivLike.range_comp, hinter, ← hbase]

namespace empty

/-- In the empty language, given two embeddings into finite sets, the embedding into the larger
set extends along the embedding into the smaller set. -/
theorem exists_comp_eq_of_natCard_le {M N P : Type*}
    [Language.empty.Structure M] [Language.empty.Structure N] [Language.empty.Structure P]
    (f : M ↪[Language.empty] N) (g : M ↪[Language.empty] P)
    (hNf : Finite N) (hPf : Finite P) (hcard : Nat.card P ≤ Nat.card N) :
    ∃ h : P ↪[Language.empty] N, h.comp g = f := by
  classical
  have hcomp : Nat.card ↥(range g)ᶜ ≤ Nat.card ↥(range f)ᶜ := by
    have hP := Nat.card_congr (Equiv.Set.sumCompl (range g))
    have hN := Nat.card_congr (Equiv.Set.sumCompl (range f))
    rw [Nat.card_sum, Nat.card_range_of_injective g.injective] at hP
    rw [Nat.card_sum, Nat.card_range_of_injective f.injective] at hN
    omega
  let _ := Fintype.ofFinite ↥(range g)ᶜ
  let _ := Fintype.ofFinite ↥(range f)ᶜ
  have hc : Fintype.card ↥(range g)ᶜ ≤ Fintype.card ↥(range f)ᶜ := by
    simpa only [← Nat.card_eq_fintype_card] using hcomp
  let k : ↥(range g)ᶜ ↪ ↥(range f)ᶜ :=
    (Fintype.equivFin _).toEmbedding.trans
      ((Fin.castLEEmb hc).trans (Fintype.equivFin _).symm.toEmbedding)
  let l : range g → range f :=
    fun x => ⟨f ((Equiv.ofInjective g g.injective).symm x), mem_range_self _⟩
  have hl : Function.Injective l := by
    intro x y hxy
    apply (Equiv.ofInjective g g.injective).symm.injective
    exact f.injective (congrArg Subtype.val hxy)
  let h₀ : P → N :=
    Equiv.Set.sumCompl (range f) ∘ Sum.map l k ∘ (Equiv.Set.sumCompl (range g)).symm
  have hh₀ : Function.Injective h₀ :=
    (Equiv.Set.sumCompl (range f)).injective.comp
      ((Sum.map_injective.2 ⟨hl, k.injective⟩).comp
        (Equiv.Set.sumCompl (range g)).symm.injective)
  refine ⟨StrongHomClass.toEmbedding (⟨h₀, hh₀⟩ : P ↪ N), ?_⟩
  apply Embedding.ext
  intro x
  have hg : g x ∈ range g := mem_range_self x
  simp only [Embedding.comp_apply, StrongHomClass.toEmbedding_toFun,
    Function.Embedding.coeFn_mk]
  simp only [h₀, Function.comp_apply, Equiv.Set.sumCompl_symm_apply_of_mem hg,
    Sum.map_inl, Equiv.Set.sumCompl_apply_inl, l, Equiv.ofInjective_symm_apply]

/-- The bundled structure of the empty language on `ULift (Fin k)` has exactly `k` elements. -/
private theorem natCard_of_ulift_fin (k : ℕ) :
    Nat.card (@Bundled.of _ (ULift.{w} (Fin k)) Language.emptyStructure :
      Bundled.{w} Language.empty.Structure) = k := by
  -- The coercion of the bundled structure to a type reduces to its underlying carrier.
  change Nat.card (ULift.{w} (Fin k)) = k
  simp

/-- The bundled structure of the empty language on `ULift (Fin k)` is finite. -/
private theorem finite_of_ulift_fin (k : ℕ) :
    Finite (@Bundled.of _ (ULift.{w} (Fin k)) Language.emptyStructure :
      Bundled.{w} Language.empty.Structure) :=
  inferInstanceAs (Finite (ULift.{w} (Fin k)))

/-- In the empty language, the structure with `k` elements belongs to the class of finite
structures with at most `m` elements when `k ≤ m`. -/
private theorem of_ulift_fin_mem_card_le {k m : ℕ} (h : k ≤ m) :
    (@Bundled.of _ (ULift.{w} (Fin k)) Language.emptyStructure :
      Bundled.{w} Language.empty.Structure) ∈
      {M : Bundled.{w} Language.empty.Structure | Finite M ∧ Nat.card M ≤ m} :=
  ⟨finite_of_ulift_fin k, (natCard_of_ulift_fin k).trans_le h⟩

/-- In the empty language, for every natural number `m`, the class of finite sets with at most
`m` elements has the amalgamation property. -/
theorem amalgamation_card_le (m : ℕ) :
    Amalgamation {M : Bundled.{w} Language.empty.Structure | Finite M ∧ Nat.card M ≤ m} := by
  classical
  unfold Amalgamation
  intro M N P f g _ hN hP
  have hN0 := hN
  have hP0 := hP
  rw [mem_ofPred_eq] at hN hP
  rcases le_total (Nat.card P) (Nat.card N) with hPN | hNP
  · obtain ⟨h, hh⟩ := exists_comp_eq_of_natCard_le f g hN.1 hP.1 hPN
    exact ⟨N, Embedding.refl _ _, h, hN0, hh.symm⟩
  · obtain ⟨h, hh⟩ := exists_comp_eq_of_natCard_le g f hP.1 hN.1 hNP
    exact ⟨P, h, Embedding.refl _ _, hP0, hh⟩

/-- In the empty language, for every `m ≥ 1`, the class of finite sets with at most `m` elements
does not have the strong amalgamation property: two `m`-element extensions of an
`(m - 1)`-element set cannot have disjoint new elements in an amalgam with at most `m` elements. -/
theorem not_strongAmalgamation_card_le {m : ℕ} (hm : 1 ≤ m) :
    ¬ StrongAmalgamation
      {M : Bundled.{w} Language.empty.Structure | Finite M ∧ Nat.card M ≤ m} := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  -- Embed a set with n elements into a set with n + 1 elements in two copies.
  let R := ULift.{w} (Fin n)
  let U := ULift.{w} (Fin (n + 1))
  let : Language.empty.Structure R := Language.emptyStructure
  let : Language.empty.Structure U := Language.emptyStructure
  let RB : Bundled.{w} Language.empty.Structure := .of R
  let UB : Bundled.{w} Language.empty.Structure := .of U
  let e : R ↪ U :=
    ⟨fun x => ⟨x.down.castSucc⟩, fun x y h => by
      have h' : x.down.castSucc = y.down.castSucc := congrArg ULift.down h
      exact ULift.ext (Fin.castSucc_injective n h')⟩
  let e' : RB ↪[Language.empty] UB := StrongHomClass.toEmbedding e
  have hR := of_ulift_fin_mem_card_le.{w} (k := n) (m := n + 1) (Nat.le_succ n)
  have hU := of_ulift_fin_mem_card_le.{w} (k := n + 1) (m := n + 1) le_rfl
  rw [strongAmalgamation_iff]
  intro h
  obtain ⟨Q, a, b, hQ, _, hinter⟩ := h RB UB UB e' e' hR hU hU
  rw [mem_ofPred_eq] at hQ
  obtain ⟨hQf, hQc⟩ := hQ
  -- In any amalgam, the last element of the first copy is outside the image of the second copy.
  let top : UB := (⟨Fin.last n⟩ : ULift.{w} (Fin (n + 1)))
  have hnot : a top ∉ range b := by
    intro hb
    have hi : a top ∈ range a ∩ range b := ⟨⟨top, rfl⟩, hb⟩
    rw [hinter] at hi
    obtain ⟨x, hx⟩ := hi
    simp only [Embedding.comp_apply] at hx
    have he : e' x = top := a.injective hx
    simp only [e', StrongHomClass.toEmbedding_toFun] at he
    have hv := congrArg (fun y : ULift.{w} (Fin (n + 1)) => y.down) he
    exact Fin.castSucc_ne_last _ hv
  -- Adjoining that element injects a set with n + 2 elements into the amalgam.
  let s : UB ⊕ Unit → Q := Sum.elim b (fun _ => a top)
  have hs : Function.Injective s := by
    rintro (x | x) (y | y) hxy
    · exact congrArg Sum.inl (b.injective hxy)
    · exact (hnot ⟨x, hxy⟩).elim
    · exact (hnot ⟨y, hxy.symm⟩).elim
    · cases x
      cases y
      rfl
  have : Finite UB := finite_of_ulift_fin (n + 1)
  have hle := Nat.card_le_card_of_injective s hs
  rw [Nat.card_sum] at hle
  have hUc : Nat.card UB = n + 1 := natCard_of_ulift_fin (n + 1)
  rw [hUc, Nat.card_unique (α := Unit)] at hle
  omega

end empty

end FirstOrder.Language
