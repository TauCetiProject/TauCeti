/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.SArc
import Mathlib.Data.Fin.VecNotation
import TauCeti.Combinatorics.SimpleGraph.Degree

/-!
# `s`-arc counting and `s`-arc-regularity

In a finite `k`-regular graph there are `|V| * k * (k - 1) ^ (s - 1)` `s`-arcs for `s ≥ 1`.
In any finite nonempty graph of minimum degree at least `3`, the number of `t`-arcs grows at
least as `2 ^ (t - 1)`, so every `s`-arc-transitive such graph admits a maximal `t ≥ s` for
which it is `t`-arc-transitive. For a connected cubic graph at this maximal `t`, the pointwise
stabilizer of every `t`-arc is trivial (`t`-arc-regularity).

## Main results

* `SimpleGraph.card_sArcs`: a finite `k`-regular graph has `|V| * k * (k - 1) ^ (s - 1)`
  `s`-arcs for `s ≥ 1`.
* `SimpleGraph.exists_maximal_isSArcTransitive`: existence of a maximal `t ≥ s` for which a
  finite nonempty graph of minimum degree at least `3` is `t`-arc-transitive.
* `SimpleGraph.sArcStabilizer_eq_bot`: a connected cubic `s`-arc-transitive graph that is not
  `(s + 1)`-arc-transitive is `s`-arc-regular.

## References

* W. T. Tutte, *A family of cubical graphs*, Proc. Cambridge Philos. Soc. 43 (1947), 459–474.
* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press, 1993, Chapter 18
  (Propositions 18.1–18.2, pp. 139–141).
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private theorem isSArc_snoc_comp {s : ℕ} {a : Fin (s + 1) → V} {w : V} (φ : G ≃g G)
    (hw : G.IsSArc (s + 1) (Fin.snoc a w)) :
    G.IsSArc (s + 1) (Fin.snoc (⇑φ ∘ a) (φ w)) := by
  have h := (Iso.isSArc_comp_iff φ).2 hw
  have heq : ⇑φ ∘ Fin.snoc a w = Fin.snoc (⇑φ ∘ a) (φ w) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  rwa [heq] at h

private theorem extensions_eq_sdiff {s : ℕ} {a : Fin (s + 1) → V} (hs : 1 ≤ s)
    (ha : G.IsSArc s a) :
    {v | G.IsSArc (s + 1) (Fin.snoc a v)} =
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

private theorem adj_last_prev {s : ℕ} {a : Fin (s + 1) → V} (hs : 1 ≤ s) (ha : G.IsSArc s a) :
    G.Adj (a (Fin.last s)) (a ⟨s - 1, by omega⟩) := by
  have h := (ha.adj ⟨s - 1, by omega⟩).symm
  have e1 : (⟨s - 1, by omega⟩ : Fin s).succ = Fin.last s := Fin.ext (by simp; omega)
  have e2 : (⟨s - 1, by omega⟩ : Fin s).castSucc = ⟨s - 1, by omega⟩ := Fin.ext (by simp)
  rwa [e1, e2] at h

private theorem ncard_extensions {s k : ℕ} {a : Fin (s + 1) → V} (hs : 1 ≤ s)
    [G.LocallyFinite] (hk : G.IsRegularOfDegree k) (ha : G.IsSArc s a) :
    {v | G.IsSArc (s + 1) (Fin.snoc a v)}.ncard = k - 1 := by
  rw [extensions_eq_sdiff hs ha, Set.ncard_sdiff_singleton_of_mem (adj_last_prev hs ha)]
  have : (G.neighborSet (a (Fin.last s))).ncard = k := by
    rw [← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree]
    exact hk _
  omega

private theorem two_le_ncard_extensions {s : ℕ} {a : Fin (s + 1) → V} (hs : 1 ≤ s)
    [G.LocallyFinite] (hdeg : ∀ v, 3 ≤ G.degree v) (ha : G.IsSArc s a) :
    2 ≤ {v | G.IsSArc (s + 1) (Fin.snoc a v)}.ncard := by
  rw [extensions_eq_sdiff hs ha, Set.ncard_sdiff_singleton_of_mem (adj_last_prev hs ha)]
  have : 3 ≤ (G.neighborSet (a (Fin.last s))).ncard := by
    rw [← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree]
    exact hdeg _
  omega

private def sArcsFrom (G : SimpleGraph V) (s : ℕ) (v : V) : Set (Fin (s + 1) → V) :=
  {a | G.IsSArc s a ∧ a 0 = v}

private def sArcsFromSuccEquiv (G : SimpleGraph V) (s : ℕ) (v : V) :
    G.sArcsFrom (s + 1) v ≃
      Σ a : G.sArcsFrom s v, {w // G.IsSArc (s + 1) (Fin.snoc a.val w)} where
  toFun b := ⟨⟨Fin.init b.val, b.property.1.init, by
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

private theorem ncard_sArcsFrom_one_eq_degree [G.LocallyFinite] (v : V) :
    (G.sArcsFrom 1 v).ncard = G.degree v := by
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
  rw [hset, Set.ncard_image_of_injective _ (fun x y hxy => by simpa using congrFun hxy 1),
    ← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree]

private theorem ncard_sArcsFrom [Finite V] [G.LocallyFinite] {k : ℕ}
    (hk : G.IsRegularOfDegree k) (v : V) :
    ∀ s, 1 ≤ s → (G.sArcsFrom s v).ncard = k * (k - 1) ^ (s - 1) := by
  intro s
  induction s with
  | zero => intro h; omega
  | succ s ih =>
    intro _
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simpa [hk v] using ncard_sArcsFrom_one_eq_degree (G := G) v
    · classical
      have : Fintype V := Fintype.ofFinite V
      have hfib : (G.sArcsFrom (s + 1) v).ncard = (k - 1) * (G.sArcsFrom s v).ncard := by
        rw [← Nat.card_coe_set_eq, Nat.card_congr (sArcsFromSuccEquiv G s v), Nat.card_sigma]
        have h2 : ∀ a : G.sArcsFrom s v,
            Nat.card {w // G.IsSArc (s + 1) (Fin.snoc a.val w)} = k - 1 := by
          intro a
          have h := ncard_extensions hs hk a.property.1
          rw [Set.ncard_eq_toFinset_card'] at h
          rw [Nat.card_eq_fintype_card, ← h]
          simp [Fintype.card_subtype]
        simp_rw [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        rw [mul_comm, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      rw [hfib, ih hs]
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
      simp [pow_succ]
      ac_rfl

/-- In a finite `k`-regular graph, there are `|V| * k * (k - 1) ^ (s - 1)` `s`-arcs for
`s ≥ 1`. -/
theorem card_sArcs [Finite V] [G.LocallyFinite] {k : ℕ} (hk : G.IsRegularOfDegree k) {s : ℕ}
    (hs : 1 ≤ s) : Nat.card (G.sArcs s) = Nat.card V * (k * (k - 1) ^ (s - 1)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let e : G.sArcs s ≃ Σ v : V, G.sArcsFrom s v :=
    { toFun := fun a => ⟨a.val 0, ⟨a.val, mem_sArcs.1 a.property, rfl⟩⟩
      invFun := fun x => ⟨x.2.val, mem_sArcs.2 x.2.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, ⟨_, _, h0⟩⟩ => by subst h0; rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  have hv : ∀ v : V, Nat.card (G.sArcsFrom s v) = k * (k - 1) ^ (s - 1) := fun v => by
    rw [Nat.card_coe_set_eq]; exact ncard_sArcsFrom hk v s hs
  rw [Finset.sum_congr rfl fun v _ => hv v, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card]

private theorem two_pow_le_ncard_sArcsFrom [Finite V] [G.LocallyFinite]
    (hdeg : ∀ v, 3 ≤ G.degree v) (v : V) :
    ∀ s, 1 ≤ s → 2 ^ (s - 1) ≤ (G.sArcsFrom s v).ncard := by
  intro s
  induction s with
  | zero => intro h; omega
  | succ s ih =>
    intro _
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · have := hdeg v
      rw [ncard_sArcsFrom_one_eq_degree]
      omega
    · classical
      have : Fintype V := Fintype.ofFinite V
      have hfib : 2 * (G.sArcsFrom s v).ncard ≤ (G.sArcsFrom (s + 1) v).ncard := by
        rw [← Nat.card_coe_set_eq (G.sArcsFrom (s + 1) v),
          Nat.card_congr (sArcsFromSuccEquiv G s v), Nat.card_sigma]
        have h2 : ∀ a : G.sArcsFrom s v,
            2 ≤ Nat.card {w // G.IsSArc (s + 1) (Fin.snoc a.val w)} := by
          intro a
          have h := two_le_ncard_extensions hs hdeg a.property.1
          rw [Set.ncard_eq_toFinset_card'] at h
          rw [Nat.card_eq_fintype_card]
          simpa [Fintype.card_subtype] using h
        calc 2 * (G.sArcsFrom s v).ncard
            = ∑ _a : G.sArcsFrom s v, 2 := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
                  ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
          _ ≤ ∑ a : G.sArcsFrom s v, Nat.card {w // G.IsSArc (s + 1) (Fin.snoc a.val w)} :=
                Finset.sum_le_sum fun a _ => h2 a
      have hih := ih hs
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
      calc 2 ^ (t + 1 + 1 - 1) = 2 * 2 ^ t := by rw [Nat.add_sub_cancel, pow_succ']
        _ ≤ 2 * (G.sArcsFrom (t + 1) v).ncard :=
            Nat.mul_le_mul_left 2 (by simpa [Nat.add_sub_cancel] using hih)
        _ ≤ (G.sArcsFrom (t + 1 + 1) v).ncard := hfib

/-- Every finite nonempty `s`-arc-transitive graph of minimum degree at least `3` has a maximal
`t ≥ s` for which it is `t`-arc-transitive. -/
theorem exists_maximal_isSArcTransitive [Finite V] [Nonempty V] [G.LocallyFinite]
    (hdeg : ∀ v, 3 ≤ G.degree v) {s : ℕ} (hs : G.IsSArcTransitive s) :
    ∃ t, s ≤ t ∧ G.IsSArcTransitive t ∧ ¬ G.IsSArcTransitive (t + 1) := by
  have : Finite (G ≃g G) := Finite.of_injective RelIso.toEquiv RelIso.toEquiv_injective
  have hdeg2 : ∀ v, 2 ≤ G.degree v := fun v => by have := hdeg v; omega
  have hbound : ∀ t, G.IsSArcTransitive t → t ≤ Nat.card (G ≃g G) + 1 := by
    intro t ht
    by_cases ht1 : 1 ≤ t
    · obtain ⟨v⟩ := ‹Nonempty V›
      obtain ⟨a, ha, -⟩ := exists_sArc_from hdeg2 v t
      have hcard := card_aut_eq_card_sArcs_mul_card_sArcStabilizer ht ⟨a, mem_sArcs.2 ha⟩
      have hposS : 0 < Nat.card (G.sArcStabilizer ⟨a, mem_sArcs.2 ha⟩) := Nat.card_pos
      have hsub : G.sArcsFrom t v ⊆ (G.sArcs t : Set _) := fun b hb => mem_sArcs.2 hb.1
      have hpow_le : 2 ^ (t - 1) ≤ Nat.card (G.sArcs t) := by
        calc 2 ^ (t - 1) ≤ (G.sArcsFrom t v).ncard := two_pow_le_ncard_sArcsFrom hdeg v t ht1
          _ ≤ (G.sArcs t : Set _).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = Nat.card (G.sArcs t) := (Nat.card_coe_set_eq _).symm
      have hpow : t - 1 < 2 ^ (t - 1) := Nat.lt_two_pow_self
      have hle : 2 ^ (t - 1) ≤ Nat.card (G ≃g G) := by
        rw [hcard]
        calc 2 ^ (t - 1) = 2 ^ (t - 1) * 1 := (mul_one _).symm
          _ ≤ Nat.card (G.sArcs t) *
                Nat.card (G.sArcStabilizer ⟨a, mem_sArcs.2 ha⟩) := Nat.mul_le_mul hpow_le hposS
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
    have h := isSArc_snoc_comp φ hw_ext
    have heq : ⇑φ ∘ a = a := funext hφ
    rwa [heq] at h
  have htwo : {v | G.IsSArc (s + 1) (Fin.snoc a v)} = {w, φ w} := by
    have hcard := ncard_extensions hs1 h3 ha
    have hsub : {w, φ w} ⊆ {v | G.IsSArc (s + 1) (Fin.snoc a v)} := by
      intro v hv; rcases hv with rfl | rfl; exacts [hw_ext, hφw_ext]
    have hfin : {v | G.IsSArc (s + 1) (Fin.snoc a v)}.Finite := by
      refine (G.neighborFinset (a (Fin.last s))).finite_toSet.subset fun v hv => ?_
      simpa using (isSArc_snoc_iff.1 hv).2.1
    exact (Set.eq_of_subset_of_ncard_le hsub
      (by rw [hcard, Set.ncard_pair (Ne.symm hne)]) hfin).symm
  apply hns; rw [isSArcTransitive_iff]; intro b c hb hc
  obtain ⟨α, hα⟩ := isSArcTransitive_iff.1 hs (Fin.init b) a hb.init ha
  obtain ⟨β, hβ⟩ := isSArcTransitive_iff.1 hs (Fin.init c) a hc.init ha
  have hα_ext : α (b (Fin.last (s + 1))) ∈ ({w, φ w} : Set V) := by
    rw [← htwo, Set.mem_ofPred_eq, ← hα]
    exact isSArc_snoc_comp α (by rwa [Fin.snoc_init_self])
  have hβ_ext : β (c (Fin.last (s + 1))) ∈ ({w, φ w} : Set V) := by
    rw [← htwo, Set.mem_ofPred_eq, ← hβ]
    exact isSArc_snoc_comp β (by rwa [Fin.snoc_init_self])
  have hex : ∃ ψ : G ≃g G, (∀ i, ψ (a i) = a i) ∧
      ψ (α (b (Fin.last (s + 1)))) = β (c (Fin.last (s + 1))) := by
    rcases hα_ext with h1 | h1 <;> rcases hβ_ext with h2 | h2
    · exact ⟨1, fun _ => rfl, by rw [h1, h2]; rfl⟩
    · exact ⟨φ, hφ, by rw [h1, h2]⟩
    · exact ⟨φ⁻¹, fun i => by simpa using congrArg (⇑φ⁻¹) (hφ i).symm, by rw [h1, h2]; simp⟩
    · exact ⟨1, fun _ => rfl, by rw [h1, h2]; rfl⟩
  obtain ⟨ψ, hψa, hψlast⟩ := hex
  refine ⟨β⁻¹ * ψ * α, funext fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
  · simp only [Function.comp_apply, RelIso.mul_apply, hψlast]
    exact β.symm_apply_apply _
  · simp only [Function.comp_apply, RelIso.mul_apply]
    have hαj : α (b j.castSucc) = a j := congrFun hα j
    have hβj : β (c j.castSucc) = a j := congrFun hβ j
    rw [hαj, hψa j, ← hβj]
    exact β.symm_apply_apply _

private theorem step_arc_fixed [G.LocallyFinite] (h3 : G.IsRegularOfDegree 3) {s : ℕ}
    (hs1 : 1 ≤ s) (hs : G.IsSArcTransitive s) (hns : ¬ G.IsSArcTransitive (s + 1))
    {φ : G ≃g G} {u v : V} (huv : G.Adj u v)
    (hu : ∃ b : Fin (s + 1) → V, G.IsSArc s b ∧ b (Fin.last s) = u ∧ ∀ i, φ (b i) = b i) :
    ∃ c : Fin (s + 1) → V, G.IsSArc s c ∧ c (Fin.last s) = v ∧ ∀ i, φ (c i) = c i := by
  obtain ⟨b, hb, hbu, hφb⟩ := hu
  by_cases hv : v = b ⟨s - 1, by omega⟩
  · have hrev : G.IsSArc s (fun i => b i.rev) := hb.rev
    have hφrev : ∀ i : Fin (s + 1), φ (b i.rev) = b i.rev := fun i => hφb i.rev
    have hnt : (G.neighborSet (b 0)).Nontrivial :=
      (neighborSet_nontrivial_iff_one_lt_degree _).2 (by rw [h3 _]; omega)
    obtain ⟨z, hz⟩ := hrev.exists_isSArc_snoc (by simpa [Fin.rev_last] using hnt)
    have hz_adj : G.Adj (b 0) z := by simpa [Fin.rev_last] using (isSArc_snoc_iff.1 hz).2.1
    have hφz : φ z = z := fixes_neighbor_last_of_not_succ h3 hs1 hs hns hrev hφrev
      (by simpa [Fin.rev_last] using hz_adj)
    refine ⟨Fin.init (fun k => Fin.snoc (α := fun _ => V) (fun j => b j.rev) z k.rev),
      hz.rev.init, ?_, ?_⟩
    · simp only [Fin.init]
      have hidx : (Fin.last s).castSucc.rev = (⟨1, by omega⟩ : Fin (s + 1)).castSucc := by
        ext; simp [Fin.rev]
      rw [hidx, Fin.snoc_castSucc, hv]
      congr 1
    · intro i; simp only [Fin.init]
      generalize i.castSucc.rev = k
      refine Fin.lastCases ?_ (fun j => ?_) k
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
    refine Fin.lastCases
      (motive := fun k => φ (Fin.snoc (α := fun _ => V) b v k) = Fin.snoc (α := fun _ => V) b v k)
      (by simp [hφv]) (fun j => by simp [hφb]) i.succ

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

end SimpleGraph
