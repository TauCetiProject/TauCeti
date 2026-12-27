/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Fraisse.Basic
public import TauCeti.ModelTheory.Fraisse.DirectLimit
import Mathlib.Data.Nat.Pairing

/-!
# Existence of Fraïssé limits

Every Fraïssé class has a Fraïssé limit (`FirstOrder.Language.exists_isFraisseLimit_of_isFraisse`),
in a language with countably many function symbols. Together with Mathlib's necessity
(`FirstOrder.Language.IsFraisseLimit.isFraisse`) this characterizes Fraïssé classes as the classes
with a Fraïssé limit (`FirstOrder.Language.isFraisse_iff_exists_isFraisseLimit`); the limit is
unique up to isomorphism by `FirstOrder.Language.IsFraisseLimit.nonempty_equiv`.

The limit is the direct limit of a chain of representatives. Let `F : κ → Bundled L.Structure` be a
countable nonempty family of structures with countably many embeddings between any two of them,
for instance countable finitely generated ones, such that any two
representatives embed jointly into a third, and any two embeddings out of a representative into
representatives are amalgamated in a representative. Then there is a sequence of indices `s` and
embeddings `F (s n) ↪ F (s (n + 1))` that serves every extension request over `F` and covers every
representative (`FirstOrder.Language.exists_servesExtensionRequests`). The stages are themselves
representatives, so the direct-limit criterion
`FirstOrder.Language.ServesExtensionRequests.isFraisseLimit` applies once the closure is also
hereditary (`FirstOrder.Language.exists_isFraisseLimit_representativeClass`).

The chain is built one step at a time. The extension requests at a stage `F c` are the pairs of an
index `k` and an embedding `F c ↪ F k`; there are countably many, since `κ` and each type of
embeddings `F c ↪ F k` are countable by hypothesis, and they are enumerated once and for all.
`FirstOrder.Language.exists_isFraisseLimit_representativeClass` supplies the latter hypothesis for
finitely generated representatives, which are countable in a countable language, by Mathlib's
`FirstOrder.Language.Structure.FG.countable_embedding`.
Step `n` reads `n` as the pair `(i, m)` (`Nat.unpair`), so that `i ≤ n`, and handles the `m`-th
request at stage `i`: the stage `F (s n)` and the target of the request are amalgamated over
`F (s i)`, along the transition map and the request, and the amalgam is then jointly embedded with
the `n`-th representative. Each request is the `m`-th one at its stage for some `m`, so it is
handled at step `Nat.pair i m`, and every representative is reached. To read off the transition
map from stage `i` at step `n`, the construction carries, together with the current stage, the
embeddings of all earlier stages into it.

The chain needs no countability of the language. The limit stays in the universe of the
representatives, and it may be finite or empty. When the class contains structures with
arbitrarily large finite subsets, every Fraïssé limit is infinite
(`FirstOrder.Language.IsFraisseLimit.infinite`), and in universe `0` the class then has a Fraïssé
limit carried by `ℕ` (`FirstOrder.Language.exists_isFraisseLimit_nat_of_isFraisse`), by transport
along a bijection (`FirstOrder.Language.Equiv.isFraisseLimit`).

## Main results

* `FirstOrder.Language.exists_servesExtensionRequests`: a chain of representatives serving every
  extension request and covering every representative.
* `FirstOrder.Language.exists_isFraisseLimit_representativeClass`: the isomorphism closure of a
  countable nonempty family satisfying the representative Fraïssé conditions has a Fraïssé limit.
* `FirstOrder.Language.exists_isFraisseLimit_of_isFraisse`: every Fraïssé class has a Fraïssé
  limit.
* `FirstOrder.Language.isFraisse_iff_exists_isFraisseLimit`: a class is Fraïssé exactly when it has
  a Fraïssé limit.
* `FirstOrder.Language.exists_isFraisseLimit_nat_of_isFraisse`: a Fraïssé class containing
  structures with arbitrarily large finite subsets has a Fraïssé limit on `ℕ`.

## References

* W. Hodges, *Model Theory*, Cambridge University Press, 1993, §7.1: Theorem 7.1.2 (p. 326),
  proved by building the limit as the union of a chain, Lemma 7.1.6 with condition (1.8)
  (pp. 328–329). Scheduling the requests by a pairing of `ℕ` is the usual bookkeeping for this
  construction.
-/

public section

universe u v w z

namespace FirstOrder.Language

open Structure CategoryTheory

variable {L : Language.{u, v}} {κ : Type z} {F : κ → Bundled.{w} L.Structure}

/-! ### The construction of the chain -/

section Construction

variable (hjep : ∀ i j, ∃ k, Nonempty (F i ↪[L] F k) ∧ Nonempty (F j ↪[L] F k))
  (hap : ∀ i j k (f : F i ↪[L] F j) (g : F i ↪[L] F k),
    ∃ (l : κ) (a : F j ↪[L] F l) (b : F k ↪[L] F l), a.comp f = b.comp g)

include hjep hap in
/-- One step of the construction: given an embedding `d : F a ↪ F c` of a representative into the
current stage and a request `e : F a ↪ F k`, the stage embeds into a representative `F c'` that
receives `F k` compatibly and also receives the representative `F t`. -/
private theorem exists_step {a c k : κ} (d : F a ↪[L] F c) (e : F a ↪[L] F k) (t : κ) :
    ∃ x : Σ c', F c ↪[L] F c',
      (∃ g : F k ↪[L] F x.1, g.comp e = x.2.comp d) ∧ Nonempty (F t ↪[L] F x.1) := by
  obtain ⟨l, u, v, huv⟩ := hap a c k d e
  obtain ⟨c', ⟨w⟩, ⟨w'⟩⟩ := hjep l t
  exact ⟨⟨c', w.comp u⟩, ⟨w.comp v, by rw [Embedding.comp_assoc, ← huv, Embedding.comp_assoc]⟩,
    ⟨w'⟩⟩

/-- The step chosen by `exists_step`. -/
private noncomputable def nextStage {a c k : κ} (d : F a ↪[L] F c) (e : F a ↪[L] F k) (t : κ) :
    Σ c', F c ↪[L] F c' :=
  Classical.choose (exists_step hjep hap d e t)

/-- The defining property of `nextStage`. -/
private theorem nextStage_spec {a c k : κ} (d : F a ↪[L] F c) (e : F a ↪[L] F k) (t : κ) :
    (∃ g : F k ↪[L] F (nextStage hjep hap d e t).1,
      g.comp e = (nextStage hjep hap d e t).2.comp d) ∧
      Nonempty (F t ↪[L] F (nextStage hjep hap d e t).1) :=
  Classical.choose_spec (exists_step hjep hap d e t)

/-- The request handled by `nextStage`, read off a recorded embedding `p` of an earlier stage
into the current one and the enumeration `req` of the requests at that earlier stage. -/
private theorem nextStage_spec_of_eq (req : ∀ c, ℕ → Σ k, F c ↪[L] F k) {c : κ}
    (p : Σ a, F a ↪[L] F c) (m : ℕ) (t : κ) {a : κ} {d : F a ↪[L] F c} (hp : p = ⟨a, d⟩)
    {k : κ} {e : F a ↪[L] F k} (he : req a m = ⟨k, e⟩) :
    ∃ g : F k ↪[L] F (nextStage hjep hap p.2 (req p.1 m).2 t).1,
      g.comp e = (nextStage hjep hap p.2 (req p.1 m).2 t).2.comp d := by
  subst hp
  have key := (nextStage_spec hjep hap d (req a m).2 t).1
  generalize req a m = q at key he
  subst he
  exact key

variable (req : ∀ c, ℕ → Σ k, F c ↪[L] F k) (cover : ℕ → κ) (c₀ : κ)

/-- The state of the construction at step `n`: the index of the stage, and for each `i` an
embedding of a representative into the stage, which for `i ≤ n` is the transition map from stage
`i`. Step `n` handles the request `req (s i) m` at stage `i`, where `n` is the pair `(i, m)`, and
covers the representative `cover n`. -/
private noncomputable def chainState : ℕ → Σ c : κ, ℕ → Σ a : κ, F a ↪[L] F c
  | 0 => ⟨c₀, fun _ => ⟨c₀, Embedding.refl L _⟩⟩
  | n + 1 =>
    let S := chainState n
    let x := nextStage hjep hap (S.2 n.unpair.1).2 (req _ n.unpair.2).2 (cover n)
    ⟨x.1, fun i => if i ≤ n then ⟨(S.2 i).1, x.2.comp (S.2 i).2⟩ else ⟨x.1, Embedding.refl L _⟩⟩

/-- The transition map from stage `n` to stage `n + 1`. Its codomain is the stage chosen by
`nextStage`, which is the stage at step `n + 1` by the definition of `chainState`. -/
private noncomputable def chainStep (n : ℕ) :
    F (chainState hjep hap req cover c₀ n).1 ↪[L] F (chainState hjep hap req cover c₀ (n + 1)).1 :=
  (nextStage hjep hap ((chainState hjep hap req cover c₀ n).2 n.unpair.1).2
    (req _ n.unpair.2).2 (cover n)).2

/-- For `i ≤ n`, the state at step `n` records the transition map from stage `i`. -/
private theorem chainState_snd {i n : ℕ} (h : i ≤ n) :
    (chainState hjep hap req cover c₀ n).2 i =
      ⟨(chainState hjep hap req cover c₀ i).1,
        DirectedSystem.natLERec (G' := fun n => F (chainState hjep hap req cover c₀ n).1)
          (chainStep hjep hap req cover c₀) i n h⟩ := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [DirectedSystem.natLERec_self]
    cases i with
    | zero => rfl
    | succ i => exact ite_eq_right (Nat.not_succ_le_self i)
  | succ n hin ih =>
    rw [DirectedSystem.natLERec_succ _ hin]
    -- the recorded embedding at step `n + 1` is, by definition of `chainState`, the step map
    -- after the one recorded at step `n`
    exact (ite_eq_left hin).trans (by rw [ih]; rfl)

/-- The chain serves every request: the `m`-th request at stage `i` is handled at the step
`Nat.pair i m`. -/
private theorem servesExtensionRequests_chainStep (hreq : ∀ c, Function.Surjective (req c)) :
    ServesExtensionRequests F
      (DirectedSystem.natLERec (G' := fun n => F (chainState hjep hap req cover c₀ n).1)
        (chainStep hjep hap req cover c₀)) := by
  refine servesExtensionRequests_iff.2 fun i k e => ?_
  obtain ⟨m, hm⟩ := hreq _ ⟨k, e⟩
  obtain ⟨n, hn⟩ : ∃ n, n.unpair = (i, m) := ⟨Nat.pair i m, Nat.unpair_pair i m⟩
  have hin : i ≤ n := by simpa only [hn] using Nat.unpair_left_le n
  have hp : (chainState hjep hap req cover c₀ n).2 n.unpair.1 =
      ⟨(chainState hjep hap req cover c₀ i).1, DirectedSystem.natLERec
        (G' := fun n => F (chainState hjep hap req cover c₀ n).1)
        (chainStep hjep hap req cover c₀) i n hin⟩ := by
    rw [hn]
    exact chainState_snd hjep hap req cover c₀ hin
  have he : req (chainState hjep hap req cover c₀ i).1 n.unpair.2 = ⟨k, e⟩ := by rw [hn]; exact hm
  obtain ⟨g, hg⟩ := nextStage_spec_of_eq hjep hap req _ _ (cover n) hp he
  refine ⟨n + 1, hin.trans n.le_succ, g, ?_⟩
  rw [DirectedSystem.natLERec_succ _ hin]
  exact hg

/-- The chain covers every representative: `cover n` embeds into the stage at step `n + 1`. -/
private theorem coversRepresentatives_chainState (hcover : Function.Surjective cover) :
    CoversRepresentatives F fun n => F (chainState hjep hap req cover c₀ n).1 := by
  refine coversRepresentatives_iff.2 fun k => ?_
  obtain ⟨n, rfl⟩ := hcover k
  exact ⟨n + 1, (nextStage_spec hjep hap _ _ (cover n)).2⟩

end Construction

/-! ### Chains serving the extension requests -/

/-- **A chain serving every extension request.** Let `F` be a countable nonempty family of
structures with countably many embeddings between any two of them, as for countable finitely
generated structures (`FirstOrder.Language.Structure.FG.countable_embedding`). If any two
representatives embed into a third, and any two embeddings out of a representative into
representatives are amalgamated in a representative, then there is a chain of representatives
`F (s n)` that serves every extension request over `F` and covers every representative. -/
theorem exists_servesExtensionRequests [Countable κ] [Nonempty κ]
    (hemb : ∀ c k, Countable (F c ↪[L] F k))
    (hjep : ∀ i j, ∃ k, Nonempty (F i ↪[L] F k) ∧ Nonempty (F j ↪[L] F k))
    (hap : ∀ i j k (f : F i ↪[L] F j) (g : F i ↪[L] F k),
      ∃ (l : κ) (a : F j ↪[L] F l) (b : F k ↪[L] F l), a.comp f = b.comp g) :
    ∃ (s : ℕ → κ) (f : ∀ n, F (s n) ↪[L] F (s (n + 1))),
      ServesExtensionRequests F (DirectedSystem.natLERec f) ∧
        CoversRepresentatives F fun n => F (s n) := by
  have hreq c : ∃ req : ℕ → Σ k, F c ↪[L] F k, Function.Surjective req := by
    have := hemb c
    have : Nonempty (Σ k, F c ↪[L] F k) := ⟨⟨c, Embedding.refl L _⟩⟩
    exact exists_surjective_nat _
  choose req hreq using hreq
  obtain ⟨cover, hcover⟩ := exists_surjective_nat κ
  exact ⟨_, chainStep hjep hap req cover (Classical.arbitrary κ),
    servesExtensionRequests_chainStep hjep hap req cover _ hreq,
    coversRepresentatives_chainState hjep hap req cover _ hcover⟩

/-! ### Fraïssé limits -/

/-- **Fraïssé limits of representative families.** The isomorphism closure of a countable nonempty
family of finitely generated structures, closed under finitely generated substructures up to
isomorphism and with joint embedding and amalgamation among the representatives, has a countable
Fraïssé limit, in the universe of the representatives. -/
theorem exists_isFraisseLimit_representativeClass [Countable (Σ l, L.Functions l)] [Countable κ]
    [Nonempty κ] (hfg : ∀ k, FG L (F k))
    (hsub : ∀ i (S : L.Substructure (F i)), S.FG → ∃ j, Nonempty (S ≃[L] F j))
    (hjep : ∀ i j, ∃ k, Nonempty (F i ↪[L] F k) ∧ Nonempty (F j ↪[L] F k))
    (hap : ∀ i j k (f : F i ↪[L] F j) (g : F i ↪[L] F k),
      ∃ (l : κ) (a : F j ↪[L] F l) (b : F k ↪[L] F l), a.comp f = b.comp g) :
    ∃ (M : Bundled.{w} L.Structure) (_ : Countable M),
      IsFraisseLimit (representativeClass F) M := by
  have hcount k : Countable (F k) := cg_iff_countable.1 (hfg k).cg
  have hemb c k : Countable (F c ↪[L] F k) := (hfg c).countable_embedding (F k)
  obtain ⟨s, f, hserve, hcov⟩ := exists_servesExtensionRequests hemb hjep hap
  exact ⟨Bundled.of (DirectLimit _ (DirectedSystem.natLERec f)),
    (inferInstance : Countable (DirectLimit _ (DirectedSystem.natLERec f))),
    hserve.isFraisseLimit hfg (hereditary_representativeClass_iff.2 hsub)
      (amalgamation_representativeClass_iff.2 hap) (fun n => mem_representativeClass (s n)) hcov⟩

/-- **Fraïssé's theorem.** In a language with countably many function symbols, every Fraïssé class
has a countable Fraïssé limit, in the universe of the members of the class. -/
theorem exists_isFraisseLimit_of_isFraisse [Countable (Σ l, L.Functions l)]
    (K : Set (Bundled.{w} L.Structure)) [IsFraisse K] :
    ∃ (M : Bundled.{w} L.Structure) (_ : Countable M), IsFraisseLimit K M := by
  obtain ⟨G, hG⟩ := exists_representativeClass_eq (fun _ _ h => (IsFraisse.is_equiv_invariant h).1)
    IsFraisse.is_essentially_countable (IsFraisse.is_nonempty (K := K))
  subst hG
  exact exists_isFraisseLimit_representativeClass
    (forall_mem_representativeClass_fg_iff.1 IsFraisse.FG)
    (hereditary_representativeClass_iff.1 IsFraisse.hereditary)
    (jointEmbedding_representativeClass_iff.1 IsFraisse.jointEmbedding)
    (amalgamation_representativeClass_iff.1 IsFraisse.amalgamation)

/-- **Fraïssé classes are the classes with a Fraïssé limit.** In a language with countably many
function symbols, a class of structures is a Fraïssé class exactly when some countable structure in
the same universe is a Fraïssé limit of it. -/
theorem isFraisse_iff_exists_isFraisseLimit [Countable (Σ l, L.Functions l)]
    (K : Set (Bundled.{w} L.Structure)) :
    IsFraisse K ↔ ∃ (M : Bundled.{w} L.Structure) (_ : Countable M), IsFraisseLimit K M :=
  ⟨fun _ => exists_isFraisseLimit_of_isFraisse K, fun ⟨_, _, h⟩ => h.isFraisse⟩

/-! ### Fraïssé limits on `ℕ` -/

/-- **Fraïssé limits on `ℕ`.** In a language with countably many function symbols, a Fraïssé class
containing structures with arbitrarily large finite subsets has a Fraïssé limit whose carrier is
`ℕ`. -/
theorem exists_isFraisseLimit_nat_of_isFraisse [Countable (Σ l, L.Functions l)]
    (K : Set (Bundled.{0} L.Structure)) [IsFraisse K]
    (hK : ∀ n : ℕ, ∃ P ∈ K, ∃ s : Finset P, n ≤ s.card) :
    ∃ _ : L.Structure ℕ, IsFraisseLimit K ℕ := by
  obtain ⟨M, _, hM⟩ := exists_isFraisseLimit_of_isFraisse K
  have := hM.infinite hK
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := M) (β := ℕ)
  let := e.inducedStructure (L := L)
  exact ⟨_, e.inducedStructureEquiv.isFraisseLimit hM⟩

end FirstOrder.Language
