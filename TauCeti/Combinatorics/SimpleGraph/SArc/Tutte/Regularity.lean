/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.SArc
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Index

/-!
# `s`-arc counting and `s`-arc-regularity of cubic graphs

In a finite cubic graph there are `|V| * 3 * 2 ^ (s - 1)` `s`-arcs for `s ≥ 1`. Consequently,
every finite connected cubic `s`-arc-transitive graph admits a maximal `t ≥ s` for which it is
`t`-arc-transitive, and for this maximal `t` the pointwise stabilizer of every `t`-arc is
trivial (`t`-arc-regularity).

## Main results

* `SimpleGraph.card_sArcs`: a finite cubic graph has `|V| * 3 * 2 ^ (s - 1)` `s`-arcs.
* `SimpleGraph.exists_maximal_isSArcTransitive`: existence of a maximal `t ≥ s` for which a
  finite connected cubic graph is `t`-arc-transitive.
* `SimpleGraph.sArcStabilizer_eq_bot`: a connected cubic `s`-arc-transitive graph that is not
  `(s + 1)`-arc-transitive is `s`-arc-regular.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}
/-! ### Section 1: `s`-arc counting and `s`-arc-regularity -/

private theorem IsSArc.init {s : ℕ} {a : Fin (s + 2) → V} (ha : G.IsSArc (s + 1) a) :
    G.IsSArc s (Fin.init a) := by
  have h := ha
  rw [← Fin.snoc_init_self a] at h
  exact (isSArc_snoc_iff.1 h).1

private theorem IsSArc.rev {s : ℕ} {a : Fin (s + 1) → V} (ha : G.IsSArc s a) :
    G.IsSArc s (fun i => a i.rev) := by
  rw [isSArc_iff]
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have h := (ha.adj i.rev).symm
    have h1 : i.castSucc.rev = i.rev.succ := by ext; simp [Fin.rev]; omega
    have h2 : i.succ.rev = i.rev.castSucc := by ext; simp [Fin.rev]
    rwa [h1, h2]
  · intro heq
    exact ha.ne (i := j.rev) (j := i.rev) (by simp [Fin.rev]; omega) heq.symm

/-- Dropping the first vertex of an `(s + 1)`-arc gives an `s`-arc. -/
theorem IsSArc.tail {s : ℕ} {a : Fin (s + 2) → V} (ha : G.IsSArc (s + 1) a) :
    G.IsSArc s (fun i => a i.succ) := by
  rw [isSArc_iff]
  refine ⟨fun i => ha.adj i.succ, fun i j hij => ?_⟩
  exact ha.ne (i := i.succ) (j := j.succ) (by simp; omega)

private theorem IsSArc.map_snoc {s : ℕ} {a : Fin (s + 1) → V} {w : V} (φ : G ≃g G)
    (hw : G.IsSArc (s + 1) (Fin.snoc a w)) :
    G.IsSArc (s + 1) (Fin.snoc (⇑φ ∘ a) (φ w)) := by
  have h := (Iso.isSArc_comp_iff φ).2 hw
  have heq : ⇑φ ∘ Fin.snoc a w = Fin.snoc (⇑φ ∘ a) (φ w) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  rwa [heq] at h

private theorem ncard_extensions_eq_two {s : ℕ} {a : Fin (s + 1) → V} (hs : 1 ≤ s)
    [G.LocallyFinite] (h3 : G.IsRegularOfDegree 3) (ha : G.IsSArc s a) :
    {v | G.IsSArc (s + 1) (Fin.snoc a v)}.ncard = 2 := by
  have hprev : G.Adj (a (Fin.last s)) (a ⟨s - 1, by omega⟩) := by
    have h := (ha.adj ⟨s - 1, by omega⟩).symm
    have e1 : (⟨s - 1, by omega⟩ : Fin s).succ = Fin.last s := Fin.ext (by simp; omega)
    have e2 : (⟨s - 1, by omega⟩ : Fin s).castSucc = ⟨s - 1, by omega⟩ := Fin.ext (by simp)
    rwa [e1, e2] at h
  have hset : {v | G.IsSArc (s + 1) (Fin.snoc a v)} =
      G.neighborSet (a (Fin.last s)) \ {a ⟨s - 1, by omega⟩} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff,
      isSArc_snoc_iff]
    constructor
    · rintro ⟨-, hadj, hne⟩
      exact ⟨hadj, fun h => hne ⟨s - 1, by omega⟩ (by simp; omega) h.symm⟩
    · rintro ⟨hadj, hne⟩
      refine ⟨ha, hadj, fun i hi => ?_⟩
      have : i = ⟨s - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [this]
      exact fun h => hne h.symm
  rw [hset, Set.ncard_sdiff_singleton_of_mem hprev]
  have : (G.neighborSet (a (Fin.last s))).ncard = 3 := by
    rw [← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree]
    exact h3 _
  omega

private def sArcsFrom (G : SimpleGraph V) (s : ℕ) (v : V) : Set (Fin (s + 1) → V) :=
  {a | G.IsSArc s a ∧ a 0 = v}

private def sArcsFromSuccEquiv (G : SimpleGraph V) (s : ℕ) (v : V) :
    G.sArcsFrom (s + 1) v ≃
      Σ a : G.sArcsFrom s v, {w // G.IsSArc (s + 1) (Fin.snoc a.val w)} where
  toFun b := ⟨⟨Fin.init b.val, IsSArc.init b.property.1, by
      have := b.property.2
      simpa [Fin.init] using this⟩,
    ⟨b.val (Fin.last (s + 1)), by rw [Fin.snoc_init_self]; exact b.property.1⟩⟩
  invFun x :=
    ⟨Fin.snoc x.1.val x.2.val, x.2.property, by rw [Fin.snoc_apply_zero]; exact x.1.property.2⟩
  left_inv b := Subtype.ext (Fin.snoc_init_self b.val)
  right_inv x := by
    obtain ⟨⟨a, ha⟩, ⟨w, hw⟩⟩ := x
    refine Sigma.ext ?_ ?_
    · ext i; simp [Fin.init_snoc]
    · apply (Subtype.heq_iff_coe_eq (fun _ => by simp)).2
      simp [Fin.snoc_last]

private theorem ncard_sArcsFrom_one [G.LocallyFinite] (h3 : G.IsRegularOfDegree 3) (v : V) :
    (G.sArcsFrom 1 v).ncard = 3 := by
  have hset : G.sArcsFrom 1 v = (fun w => ![v, w]) '' G.neighborSet v := by
    ext a
    simp only [sArcsFrom, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨ha, h0⟩
      refine ⟨a 1, ?_, ?_⟩
      · rw [← h0]; exact (isSArc_one_iff a).1 ha
      · funext i; fin_cases i
        · exact h0.symm
        · rfl
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(isSArc_one_iff _).2 (by simpa using hw), by simp⟩
  rw [hset, Set.ncard_image_of_injective _ (fun x y hxy => by simpa using congrFun hxy 1)]
  rw [← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree]
  exact h3 v

private theorem ncard_sArcsFrom [Finite V] [G.LocallyFinite] (h3 : G.IsRegularOfDegree 3) (v : V) :
    ∀ s, 1 ≤ s → (G.sArcsFrom s v).ncard = 3 * 2 ^ (s - 1) := by
  intro s
  induction s with
  | zero => intro h; omega
  | succ s ih =>
    intro _
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simpa using ncard_sArcsFrom_one h3 v
    · classical
      have : Fintype V := Fintype.ofFinite V
      have hfib : (G.sArcsFrom (s + 1) v).ncard = 2 * (G.sArcsFrom s v).ncard := by
        rw [← Nat.card_coe_set_eq, Nat.card_congr (sArcsFromSuccEquiv G s v), Nat.card_sigma]
        have h2 : ∀ a : G.sArcsFrom s v,
            Nat.card {w // G.IsSArc (s + 1) (Fin.snoc a.val w)} = 2 := by
          intro a
          have h := ncard_extensions_eq_two hs h3 a.property.1
          rw [Set.ncard_eq_toFinset_card'] at h
          rw [Nat.card_eq_fintype_card, ← h]
          simp [Fintype.card_subtype]
        simp_rw [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        rw [mul_comm, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      rw [hfib, ih hs]
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
      simp [pow_succ]
      ac_rfl

/-- In a finite cubic graph, there are `|V| * 3 * 2 ^ (s - 1)` `s`-arcs for `s ≥ 1`. -/
theorem card_sArcs [Finite V] [G.LocallyFinite] (h3 : G.IsRegularOfDegree 3) {s : ℕ}
    (hs : 1 ≤ s) : Nat.card (G.sArcs s) = Nat.card V * (3 * 2 ^ (s - 1)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let e : G.sArcs s ≃ Σ v : V, G.sArcsFrom s v :=
    { toFun := fun a => ⟨a.val 0, ⟨a.val, mem_sArcs.1 a.property, rfl⟩⟩
      invFun := fun x => ⟨x.2.val, mem_sArcs.2 x.2.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, ⟨_, _, h0⟩⟩ => by subst h0; rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  have hv : ∀ v : V, Nat.card (G.sArcsFrom s v) = 3 * 2 ^ (s - 1) := fun v => by
    rw [Nat.card_coe_set_eq]; exact ncard_sArcsFrom h3 v s hs
  rw [Finset.sum_congr rfl fun v _ => hv v, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card]

/-- The `0`-arcs of a graph are in bijection with its vertices. -/
theorem card_sArcs_zero [Finite V] : Nat.card (G.sArcs 0) = Nat.card V := by
  let e : G.sArcs 0 ≃ V :=
    { toFun := fun a => a.val 0
      invFun := fun v => ⟨fun _ => v, mem_sArcs.2 (isSArc_zero _)⟩
      left_inv := fun a => by ext i; fin_cases i; rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

/-- The pointwise stabilizer of an `s`-arc. -/
def sArcStabilizer (G : SimpleGraph V) {s : ℕ} (a : G.sArcs s) : Subgroup (G ≃g G) :=
  MulAction.stabilizer (G ≃g G) a

/-- An automorphism stabilizes an `s`-arc iff it fixes each of its vertices. -/
theorem mem_sArcStabilizer {s : ℕ} {a : G.sArcs s} {φ : G ≃g G} :
    φ ∈ G.sArcStabilizer a ↔ ∀ i, φ (a.val i) = a.val i := by
  rw [sArcStabilizer, MulAction.mem_stabilizer_iff]
  simp [Subtype.ext_iff, funext_iff]

/-- Orbit-stabilizer for `s`-arcs of an `s`-arc-transitive graph. -/
theorem card_aut_eq_card_sArcs_mul_card_sArcStabilizer [Finite V] {s : ℕ}
    (hs : G.IsSArcTransitive s) (a : G.sArcs s) :
    Nat.card (G ≃g G) = Nat.card (G.sArcs s) * Nat.card (G.sArcStabilizer a) := by
  have : MulAction.IsPretransitive (G ≃g G) (G.sArcs s) :=
    isSArcTransitive_iff_isPretransitive.1 hs
  rw [sArcStabilizer, ← Subgroup.card_mul_index (MulAction.stabilizer (G ≃g G) a),
    MulAction.index_stabilizer_of_transitive, mul_comm]

/-- In a cubic graph, there exists an `s`-arc starting at any vertex. -/
theorem exists_sArc_from [G.LocallyFinite] (h3 : G.IsRegularOfDegree 3) (v : V) :
    ∀ s, ∃ a : Fin (s + 1) → V, G.IsSArc s a ∧ a 0 = v := by
  intro s
  induction s with
  | zero => exact ⟨fun _ => v, isSArc_zero _, rfl⟩
  | succ s ih =>
    obtain ⟨a, ha, h0⟩ := ih
    have hnt : (G.neighborSet (a (Fin.last s))).Nontrivial := by
      have : 1 < (G.neighborSet (a (Fin.last s))).ncard := by
        rw [← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree, h3]; omega
      exact (Set.one_lt_ncard (Set.toFinite _)).1 this
    obtain ⟨w, hw⟩ := ha.exists_isSArc_snoc hnt
    exact ⟨Fin.snoc a w, hw, by rw [Fin.snoc_apply_zero]; exact h0⟩

/-- Every finite connected cubic `s`-arc-transitive graph has a maximal `t ≥ s` for which it is
`t`-arc-transitive. -/
theorem exists_maximal_isSArcTransitive [Finite V] [G.LocallyFinite]
    (hG : G.Connected) (h3 : G.IsRegularOfDegree 3) {s : ℕ} (hs : G.IsSArcTransitive s) :
    ∃ t, s ≤ t ∧ G.IsSArcTransitive t ∧ ¬ G.IsSArcTransitive (t + 1) := by
  have : Finite (G ≃g G) := Finite.of_injective RelIso.toEquiv RelIso.toEquiv_injective
  have : Nonempty V := hG.nonempty
  have hbound : ∀ t, G.IsSArcTransitive t → t ≤ Nat.card (G ≃g G) + 1 := by
    intro t ht
    by_cases ht1 : 1 ≤ t
    · obtain ⟨v⟩ := ‹Nonempty V›
      obtain ⟨a, ha, -⟩ := exists_sArc_from h3 v t
      have hcard := card_aut_eq_card_sArcs_mul_card_sArcStabilizer ht ⟨a, mem_sArcs.2 ha⟩
      rw [card_sArcs h3 ht1] at hcard
      have hposV : 0 < Nat.card V := Nat.card_pos
      have hposS : 0 < Nat.card (G.sArcStabilizer ⟨a, mem_sArcs.2 ha⟩) := Nat.card_pos
      have hpow : t - 1 < 2 ^ (t - 1) := Nat.lt_two_pow_self
      have hle : 2 ^ (t - 1) ≤ Nat.card (G ≃g G) := by
        rw [hcard]
        calc 2 ^ (t - 1) = 1 * (1 * 2 ^ (t - 1)) * 1 := by simp
          _ ≤ Nat.card V * (3 * 2 ^ (t - 1)) *
                Nat.card (G.sArcStabilizer ⟨a, mem_sArcs.2 ha⟩) := by gcongr <;> omega
      omega
    · omega
  let P : ℕ → Prop := fun k => ∃ t, s ≤ t ∧ G.IsSArcTransitive t ∧ Nat.card (G ≃g G) + 1 - t = k
  have hP : ∃ k, P k := ⟨Nat.card (G ≃g G) + 1 - s, s, le_rfl, hs, rfl⟩
  classical
  let k := Nat.find hP
  obtain ⟨t, hst, ht, htk⟩ := Nat.find_spec hP
  refine ⟨t, hst, ht, fun ht1 => ?_⟩
  have hlt := hbound (t + 1) ht1
  have hk' : Nat.card (G ≃g G) + 1 - (t + 1) < k := by omega
  exact Nat.find_min hP hk' ⟨t + 1, by omega, ht1, rfl⟩

private theorem fixes_neighbor_last_of_not_succ [G.LocallyFinite] (h3 : G.IsRegularOfDegree 3)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : G.IsSArcTransitive s) (hns : ¬ G.IsSArcTransitive (s + 1))
    {a : Fin (s + 1) → V} (ha : G.IsSArc s a) {φ : G ≃g G}
    (hφ : ∀ i, φ (a i) = a i) {w : V} (hw : G.Adj (a (Fin.last s)) w) : φ w = w := by
  by_cases hprev : w = a ⟨s - 1, by omega⟩
  · rw [hprev]; exact hφ _
  have hw_ext : G.IsSArc (s + 1) (Fin.snoc a w) := by
    rw [isSArc_snoc_iff]
    refine ⟨ha, hw, fun i hi => ?_⟩
    have : i = ⟨s - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [this]; exact fun h => hprev h.symm
  by_contra hne
  have hφw_ext : G.IsSArc (s + 1) (Fin.snoc a (φ w)) := by
    have h := IsSArc.map_snoc φ hw_ext
    have heq : ⇑φ ∘ a = a := funext hφ
    rwa [heq] at h
  have htwo : {v | G.IsSArc (s + 1) (Fin.snoc a v)} = {w, φ w} := by
    have hcard := ncard_extensions_eq_two hs1 h3 ha
    have hsub : {w, φ w} ⊆ {v | G.IsSArc (s + 1) (Fin.snoc a v)} := by
      intro v hv; rcases hv with rfl | rfl; exacts [hw_ext, hφw_ext]
    have hfin : {v | G.IsSArc (s + 1) (Fin.snoc a v)}.Finite := by
      refine (G.neighborFinset (a (Fin.last s))).finite_toSet.subset fun v hv => ?_
      simpa using (isSArc_snoc_iff.1 hv).2.1
    exact (Set.eq_of_subset_of_ncard_le hsub
      (by rw [hcard, Set.ncard_pair (Ne.symm hne)]) hfin).symm
  apply hns; rw [isSArcTransitive_iff]; intro b c hb hc
  obtain ⟨α, hα⟩ := isSArcTransitive_iff.1 hs (Fin.init b) a (IsSArc.init hb) ha
  obtain ⟨β, hβ⟩ := isSArcTransitive_iff.1 hs (Fin.init c) a (IsSArc.init hc) ha
  have hα_ext : α (b (Fin.last (s + 1))) ∈ ({w, φ w} : Set V) := by
    rw [← htwo]; change G.IsSArc (s + 1) (Fin.snoc a (α (b (Fin.last (s + 1)))))
    rw [← hα]; exact IsSArc.map_snoc α (by rwa [Fin.snoc_init_self])
  have hβ_ext : β (c (Fin.last (s + 1))) ∈ ({w, φ w} : Set V) := by
    rw [← htwo]; change G.IsSArc (s + 1) (Fin.snoc a (β (c (Fin.last (s + 1)))))
    rw [← hβ]; exact IsSArc.map_snoc β (by rwa [Fin.snoc_init_self])
  have hex : ∃ ψ : G ≃g G, (∀ i, ψ (a i) = a i) ∧
      ψ (α (b (Fin.last (s + 1)))) = β (c (Fin.last (s + 1))) := by
    rcases hα_ext with h1 | h1 <;> rcases hβ_ext with h2 | h2
    · exact ⟨1, fun _ => rfl, by rw [h1, h2]; rfl⟩
    · exact ⟨φ, hφ, by rw [h1, h2]⟩
    · exact ⟨φ⁻¹, fun i => by simpa using congrArg (⇑φ⁻¹) (hφ i).symm, by rw [h1, h2]; simp⟩
    · exact ⟨1, fun _ => rfl, by rw [h1, h2]; rfl⟩
  obtain ⟨ψ, hψa, hψlast⟩ := hex
  refine ⟨β⁻¹ * ψ * α, funext fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
  · change β⁻¹ (ψ (α (b (Fin.last (s + 1))))) = c (Fin.last (s + 1)); rw [hψlast]; simp
  · change β⁻¹ (ψ (α (b j.castSucc))) = c j.castSucc
    have hαj : α (b j.castSucc) = a j := congrFun hα j
    have hβj : β (c j.castSucc) = a j := congrFun hβ j
    rw [hαj, hψa j, ← hβj]; simp

private theorem step_arc_fixed [G.LocallyFinite] (h3 : G.IsRegularOfDegree 3) {s : ℕ}
    (hs1 : 1 ≤ s) (hs : G.IsSArcTransitive s) (hns : ¬ G.IsSArcTransitive (s + 1))
    {φ : G ≃g G} {u v : V} (huv : G.Adj u v)
    (hu : ∃ b : Fin (s + 1) → V, G.IsSArc s b ∧ b (Fin.last s) = u ∧ ∀ i, φ (b i) = b i) :
    ∃ c : Fin (s + 1) → V, G.IsSArc s c ∧ c (Fin.last s) = v ∧ ∀ i, φ (c i) = c i := by
  obtain ⟨b, hb, hbu, hφb⟩ := hu
  by_cases hv : v = b ⟨s - 1, by omega⟩
  · have hrev : G.IsSArc s (fun i => b i.rev) := hb.rev
    have hφrev : ∀ i : Fin (s + 1), φ (b i.rev) = b i.rev := fun i => hφb i.rev
    have hnt : (G.neighborSet (b 0)).Nontrivial := by
      have : 1 < (G.neighborSet (b 0)).ncard := by
        rw [← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree, h3]; omega
      exact (Set.one_lt_ncard (Set.toFinite _)).1 this
    obtain ⟨z, hz⟩ := hrev.exists_isSArc_snoc (by simpa [Fin.rev_last] using hnt)
    have hz_adj : G.Adj (b 0) z := by simpa [Fin.rev_last] using (isSArc_snoc_iff.1 hz).2.1
    have hφz : φ z = z := fixes_neighbor_last_of_not_succ h3 hs1 hs hns hrev hφrev
      (by simpa [Fin.rev_last] using hz_adj)
    let c : Fin (s + 1) → V := fun i =>
      Fin.snoc (α := fun _ => V) (fun j => b j.rev) z i.succ.rev
    refine ⟨c, ?_, ?_, ?_⟩
    · convert hz.rev.init using 1
      funext i; simp [c, Fin.init, Fin.rev]; congr 1; ext; simp [Fin.rev]; omega
    · simp only [c]
      have hidx : (Fin.last s).succ.rev = (⟨1, by omega⟩ : Fin (s + 1)).castSucc := by
        ext; simp [Fin.rev]
      rw [hidx, Fin.snoc_castSucc, hv]
      congr 1; ext; simp [Fin.rev]
    · intro i; simp only [c]
      refine Fin.lastCases ?_ (fun j => ?_) i.succ.rev
      · simp [hφz]
      · simp [hφb]
  · have hv_ext : G.IsSArc (s + 1) (Fin.snoc b v) := by
      rw [isSArc_snoc_iff]
      refine ⟨hb, hbu.symm ▸ huv, fun i hi => ?_⟩
      have : i = ⟨s - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [this]; exact fun h => hv h.symm
    have hφv : φ v = v := fixes_neighbor_last_of_not_succ h3 hs1 hs hns hb hφb (hbu.symm ▸ huv)
    refine ⟨fun i => Fin.snoc (α := fun _ => V) b v i.succ, hv_ext.tail,
      by simp [Fin.succ_last, Fin.snoc_last], fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i.succ
    · simp [hφv]
    · simp [hφb]

/-- A connected cubic `s`-arc-transitive graph that is not `(s + 1)`-arc-transitive is
`s`-arc-regular. -/
theorem sArcStabilizer_eq_bot [G.LocallyFinite] (hG : G.Connected)
    (h3 : G.IsRegularOfDegree 3) {s : ℕ} (hs1 : 1 ≤ s) (hs : G.IsSArcTransitive s)
    (hns : ¬ G.IsSArcTransitive (s + 1)) (a : G.sArcs s) : G.sArcStabilizer a = ⊥ := by
  ext φ
  simp only [Subgroup.mem_bot, mem_sArcStabilizer]
  refine ⟨fun hφ => ?_, fun h => by subst h; intro _; rfl⟩
  have hreach : ∀ v : V,
      ∃ c : Fin (s + 1) → V, G.IsSArc s c ∧ c (Fin.last s) = v ∧ ∀ i, φ (c i) = c i := by
    intro v
    obtain ⟨p⟩ := hG (a.val (Fin.last s)) v
    suffices ∀ {u w : V}, G.Walk u w →
        (∃ b : Fin (s + 1) → V, G.IsSArc s b ∧ b (Fin.last s) = u ∧ ∀ i, φ (b i) = b i) →
        (∃ c : Fin (s + 1) → V, G.IsSArc s c ∧ c (Fin.last s) = w ∧ ∀ i, φ (c i) = c i) from
      this p ⟨a.val, mem_sArcs.1 a.property, rfl, hφ⟩
    intro u w q
    induction q with
    | nil => exact id
    | cons hadj _ ih => intro h; exact ih (step_arc_fixed h3 hs1 hs hns hadj h)
  ext v
  obtain ⟨c, -, rfl, hφc⟩ := hreach v
  exact hφc (Fin.last s)

/-! ### Section 2: General subgroup helpers -/

/-- A strict intermediate subgroup inside a subgroup of prime index equals the ambient subgroup. -/
theorem eq_of_lt_of_card_eq_prime_mul {Γ : Type*} [Group Γ] {H M K : Subgroup Γ}
    [Finite K] {p : ℕ} (hp : p.Prime) (hHM : H < M) (hMK : M ≤ K)
    (hcard : Nat.card K = p * Nat.card H) : M = K := by
  have : Finite M := Finite.Set.subset (K : Set Γ) hMK
  have : Finite H := Finite.Set.subset (K : Set Γ) (hHM.le.trans hMK)
  obtain ⟨d, hd⟩ := Subgroup.card_dvd_of_le hHM.le
  obtain ⟨e, he⟩ := Subgroup.card_dvd_of_le hMK
  have hHpos : 0 < Nat.card H := Nat.card_pos
  have hde : d * e = p := by
    have : Nat.card H * (d * e) = Nat.card H * p := by
      calc Nat.card H * (d * e) = (Nat.card H * d) * e := (mul_assoc _ _ _).symm
        _ = Nat.card M * e := by rw [hd]
        _ = Nat.card K := he.symm
        _ = p * Nat.card H := hcard
        _ = Nat.card H * p := mul_comm _ _
    exact Nat.eq_of_mul_eq_mul_left hHpos this
  rcases hp.eq_one_or_self_of_dvd d ⟨e, hde.symm⟩ with rfl | rfl
  · exfalso
    have hEq : Nat.card H = Nat.card M := by simpa using hd.symm
    have hne : (H : Set Γ) ≠ (M : Set Γ) := fun h => hHM.ne (SetLike.coe_injective h)
    have hlt := Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.2 ⟨hHM.le, hne⟩) (Set.toFinite _)
    simp only [← Nat.card_coe_set_eq] at hlt
    change Nat.card H < Nat.card M at hlt
    omega
  · have he1 : e = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hde)
    have hEq : Nat.card M = Nat.card K := by rw [he, he1, mul_one]
    refine SetLike.coe_injective <| Set.eq_of_subset_of_ncard_le hMK ?_ (Set.toFinite _)
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact hEq.ge

/-- A subgroup of index `2` inside a subgroup `K` is normalized by `K`. -/
theorem conj_mem_of_card_eq_two_mul {Γ : Type*} [Group Γ] {H K : Subgroup Γ}
    [Finite K] (hHK : H ≤ K) (hcard : Nat.card K = 2 * Nat.card H)
    {k h : Γ} (hk : k ∈ K) (hh : h ∈ H) : k * h * k⁻¹ ∈ H := by
  let H' : Subgroup K := H.subgroupOf K
  have : Finite H := Finite.Set.subset (K : Set Γ) hHK
  have hH' : Nat.card H' = Nat.card H := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHK)
  have hidx : H'.index = 2 := by
    have hmul := Subgroup.card_mul_index H'
    rw [hH', hcard] at hmul
    have hpos : 0 < Nat.card H := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_left hpos (by rw [hmul, mul_comm])
  have hnorm : H'.Normal := by
    refine ⟨fun x hx y => ?_⟩
    by_cases hy : y ∈ H'
    · exact H'.mul_mem (H'.mul_mem hy hx) (H'.inv_mem hy)
    · by_contra hconj
      have hdisj : Disjoint (H' : Set K) ((fun z => y * z) '' (H' : Set K)) := by
        rw [Set.disjoint_left]
        rintro _ hu ⟨v, hv, rfl⟩
        exact hy (by simpa using H'.mul_mem hu (H'.inv_mem hv))
      have hunion : (H' : Set K) ∪ (fun z => y * z) '' (H' : Set K) = Set.univ := by
        refine Set.eq_univ_of_ncard _ ?_
        rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
          Set.ncard_image_of_injective _ (mul_right_injective y), ← Nat.card_coe_set_eq, hH',
          ← two_mul, ← hcard]
      have hmem : y * x * y⁻¹ ∈ (H' : Set K) ∪ (fun z => y * z) '' (H' : Set K) := by
        rw [hunion]; trivial
      rcases hmem with h1 | ⟨v, hv, hv_eq⟩
      · exact hconj h1
      · have h2 : x * y⁻¹ = v := mul_left_cancel (by simpa [mul_assoc] using hv_eq.symm)
        have hyinv : y⁻¹ ∈ H' := by
          have := H'.mul_mem (H'.inv_mem hx) (h2 ▸ hv)
          simpa [mul_assoc] using this
        exact hy (by simpa using H'.inv_mem hyinv)
  exact hnorm.conj_mem ⟨h, hHK hh⟩ hh ⟨k, hk⟩

end SimpleGraph
