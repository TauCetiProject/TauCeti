/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.SArc
import TauCeti.Combinatorics.SimpleGraph.SArc.Card
import TauCeti.Combinatorics.SimpleGraph.Degree

/-!
# `s`-arc-regularity of connected cubic graphs

For a connected cubic graph that is `s`-arc-transitive for `s ≥ 1` and not `(s + 1)`-arc-transitive,
the pointwise stabilizer of every `s`-arc is trivial (`s`-arc-regularity). In particular, at the
maximal `t` given by `SimpleGraph.exists_maximal_isSArcTransitive`, the stabilizer of every
`t`-arc in a connected cubic graph is trivial when `t ≥ 1`.

## Main results

* `SimpleGraph.sArcStabilizer_eq_bot`: a connected cubic `s`-arc-transitive graph that is not
  `(s + 1)`-arc-transitive is `s`-arc-regular for `s ≥ 1`.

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
    have hcard := ncard_isSArc_snoc h3 hs1 ha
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
    · exact ⟨1, fun _ => RelIso.one_apply _, by rw [h1, h2, RelIso.one_apply]⟩
    · exact ⟨φ, hφ, by rw [h1, h2]⟩
    · exact ⟨φ⁻¹, fun i => by simpa using congrArg (⇑φ⁻¹) (hφ i).symm, by rw [h1, h2]; simp⟩
    · exact ⟨1, fun _ => RelIso.one_apply _, by rw [h1, h2, RelIso.one_apply]⟩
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
`s`-arc-regular for `s ≥ 1`. -/
theorem sArcStabilizer_eq_bot [G.LocallyFinite] (hG : G.Connected)
    (h3 : G.IsRegularOfDegree 3) {s : ℕ} (hs1 : 1 ≤ s) (hs : G.IsSArcTransitive s)
    (hns : ¬ G.IsSArcTransitive (s + 1)) (a : G.sArcs s) : G.sArcStabilizer a = ⊥ := by
  ext φ
  simp only [Subgroup.mem_bot, mem_sArcStabilizer]
  refine ⟨fun hφ => ?_, fun h => by subst h; intro _; exact RelIso.one_apply _⟩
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
