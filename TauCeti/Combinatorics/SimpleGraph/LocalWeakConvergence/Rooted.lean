/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.Combinatorics.SimpleGraph.LocalWeakConvergence.Observation

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Set.Card

/-!
# Isomorphism classes and topology of rooted locally finite graphs

`Model.record` lists the finite ball observation codes of a locally finite rooted simple graph.
By `Model.traceAt_eq_iff`, equality of observation records (marked or unmarked) is equivalent to
an isomorphism of root components matching the roots and mark predicate; an unreachable mark is
indistinguishable from no mark (`Model.traceAt_some_eq_record_iff`).

`Rooted := ↥(Set.range Model.record)` inherits the subspace topology, uniformity and σ-algebra
from `ℕ → ℕ`. Gluing compatible finite presentations across radii proves `isClosed_range_record`,
giving `PolishSpace Rooted` (`rooted_polish`) and equality with the Borel σ-algebra
(`borel_rooted_eq`). The clopen cylinders `cylinder r i` form a countable basis generating it and
partition `Rooted` at each radius. `localDist` defines a compatible complete ultrametric whose
closed `1 / (r + 1)`-balls are the `r`-cylinders (`localDist_spec`), and `boundedDegree d` is
compact (`isCompact_boundedDegree`). See R. van der Hofstad, *Random Graphs and Complex Networks*,
vol. 2, Definition 2.5 and Lemmas A.10-A.13.
-/

public section

noncomputable section

open Filter SimpleGraph Topology
open scoped Uniformity

namespace TauCeti.LocalWeakConvergence

/-! ## Component isomorphism and observation records -/

namespace Model

variable (M : Model)

/-- The root viewed inside its connected component. -/
abbrev compRoot : M.Vert := ⟨M.root, rfl⟩

/-- The root inside its component has the same underlying vertex. -/
@[simp] theorem compRoot_val : M.compRoot.val = M.root := (rfl)

/-- The sequence of unmarked finite ball observations of `M`. -/
def record : ℕ → ℕ := M.traceAt none

/-- Evaluate the unmarked observation record at radius `r`. -/
@[simp] theorem record_apply (r : ℕ) : M.record r = M.traceAt none r := (rfl)

private abbrev ballGraph (r : ℕ) := M.G.induce (M.G.ball M.root (r + 1))

private theorem mem_ball_dist_add_one (v : M.Vert) :
    v.val ∈ M.G.ball M.root (M.G.dist M.root v.val + 1) := by
  have hr : M.G.Reachable M.root v.val := ConnectedComponent.exact v.property.symm
  rw [mem_ball, edist_comm, ← hr.coe_dist_eq_edist]; exact_mod_cast Nat.lt_succ_self _
private theorem mem_supp_of_mem_ball {r : ℕ} {v : M.V} (hv : v ∈ M.G.ball M.root (r + 1)) :
    v ∈ (M.G.connectedComponentMk M.root).supp :=
  ball_top (G := M.G) (c := M.root) ▸ ball_mono le_top hv

private theorem exists_infinite_antitone_const {α : ℕ → Type*} [∀ k, Finite (α k)]
    (f : ∀ k, ℕ → α k) :
    ∃ (S : ℕ → Set ℕ) (a : ∀ k, α k),
      (∀ k, (S k).Infinite) ∧ Antitone S ∧ ∀ k, ∀ r ∈ S k, f k r = a k := by
  have hsub1 : ∀ (k : ℕ) (T : Set ℕ), T.Infinite →
      ∃ T' ⊆ T, T'.Infinite ∧ ∃ b, ∀ r ∈ T', f k r = b := fun k T hT ↦ by
    have : Infinite T := hT.to_subtype
    obtain ⟨b, hb⟩ := Finite.exists_infinite_fiber (fun x : T ↦ f k x.val)
    exact ⟨Subtype.val '' {x : T | f k x.val = b}, Subtype.coe_image_subset T _,
      (Set.infinite_coe_iff.mp hb).image Subtype.val_injective.injOn, b,
      fun _ ⟨_, hx, hx'⟩ ↦ hx' ▸ hx⟩
  let step : ℕ → {T : Set ℕ // T.Infinite} → {T : Set ℕ // T.Infinite} := fun k T ↦
    let h := hsub1 k T.val T.property; ⟨h.choose, h.choose_spec.right.left⟩
  let seq : ℕ → {T : Set ℕ // T.Infinite} :=
    Nat.rec (step 0 ⟨Set.univ, Set.infinite_univ⟩) (fun k prev ↦ step (k + 1) prev)
  have hconst : ∀ k, ∃ b, ∀ r ∈ (seq k).val, f k r = b
    | 0 => (hsub1 0 Set.univ Set.infinite_univ).choose_spec.right.right
    | k + 1 => (hsub1 (k + 1) (seq k).val (seq k).property).choose_spec.right.right
  exact ⟨fun k ↦ (seq k).val, fun k ↦ (hconst k).choose, fun k ↦ (seq k).property,
    antitone_nat_of_succ_le fun k ↦ (hsub1 (k + 1) (seq k).val (seq k).property).choose_spec.left,
    fun k ↦ (hconst k).choose_spec⟩

private theorem exists_coherent_ballIso {M N : Model} {y : Option M.V} {z : Option N.V}
    (h : M.traceAt y = N.traceAt z) :
    ∃ e : ∀ k : ℕ, M.ballGraph k ≃g N.ballGraph k,
      (∀ k : ℕ, e k (M.ballRoot k) = N.ballRoot k) ∧
      (∀ (k : ℕ) (v : M.G.ball M.root (k + 1)), y = some v.val ↔ z = some (e k v).val) ∧
      (∀ {k m : ℕ} (hkm : k ≤ m) (v : M.G.ball M.root (k + 1)),
        (e k v).val = (e m ⟨v.val, ball_mono (by gcongr) v.property⟩).val) ∧
      (∀ {k m : ℕ} (hkm : k ≤ m) (w : N.G.ball N.root (k + 1)),
        ((e k).symm w).val = ((e m).symm ⟨w.val, ball_mono (by gcongr) w.property⟩).val) := by
  choose φ hφr hφm using fun r : ℕ ↦ traceAt_eq_traceAt_iff.mp (congrFun h r)
  have (k : ℕ) : Finite (M.ballGraph k ≃g N.ballGraph k) := by
    have hfin (L : Model) : Finite (L.G.ball L.root (k + 1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using (finite_ball L.finite L.root (k + 1)).to_subtype
    have := hfin M; have := hfin N
    exact Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let f : ∀ k : ℕ, ℕ → M.ballGraph k ≃g N.ballGraph k := fun k r ↦
    if hkr : k ≤ r then (φ r).restrictBall (by simp) (hφr r) (by gcongr) else φ k
  obtain ⟨S, e, hSinf, hSanti, hSe⟩ := exists_infinite_antitone_const f
  refine ⟨e, fun k ↦ ?_, fun k v ↦ ?_, fun {k m} hkm v ↦ ?_, fun {k m} hkm w ↦ ?_⟩
  · obtain ⟨r, hrS, hkr⟩ := (hSinf k).exists_gt k; rw [← hSe k r hrS]; simp [f, hkr.le]
  · obtain ⟨r, hrS, hkr⟩ := (hSinf k).exists_gt k
    rw [← hSe k r hrS]; simp only [f, hkr.le, ↓reduceDIte, Iso.restrictBall_apply_val]
    exact hφm r (Set.inclusion (ball_mono (by gcongr)) v)
  · obtain ⟨r, hrS, hmr⟩ := (hSinf m).exists_gt m
    rw [← hSe k r (hSanti hkm hrS), ← hSe m r hrS]; simp [f, hkm.trans hmr.le, hmr.le]
  · obtain ⟨r, hrS, hmr⟩ := (hSinf m).exists_gt m
    rw [← hSe k r (hSanti hkm hrS), ← hSe m r hrS]; simp [f, hkm.trans hmr.le, hmr.le]

private theorem glue_coherent_ballIso {M N : Model} {y : Option M.V} {z : Option N.V}
    (e : ∀ k : ℕ, M.ballGraph k ≃g N.ballGraph k)
    (hroot : ∀ k : ℕ, e k (M.ballRoot k) = N.ballRoot k)
    (hmark : ∀ (k : ℕ) (v : M.G.ball M.root (k + 1)), y = some v.val ↔ z = some (e k v).val)
    (hcoh : ∀ {k m : ℕ} (hkm : k ≤ m) (v : M.G.ball M.root (k + 1)),
      (e k v).val = (e m ⟨v.val, ball_mono (by gcongr) v.property⟩).val)
    (hcohSymm : ∀ {k m : ℕ} (hkm : k ≤ m) (w : N.G.ball N.root (k + 1)),
      ((e k).symm w).val = ((e m).symm ⟨w.val, ball_mono (by gcongr) w.property⟩).val) :
    ∃ E : M.G.induce (M.G.connectedComponentMk M.root).supp ≃g
        N.G.induce (N.G.connectedComponentMk N.root).supp,
      E M.compRoot = N.compRoot ∧ ∀ v, y = some v.val ↔ z = some (E v).val := by
  let toF : M.Vert → N.Vert := fun v ↦
    ⟨(e _ ⟨v.val, M.mem_ball_dist_add_one v⟩).val, N.mem_supp_of_mem_ball (e _ _).property⟩
  let invF : N.Vert → M.Vert := fun w ↦
    ⟨((e _).symm ⟨w.val, N.mem_ball_dist_add_one w⟩).val,
      M.mem_supp_of_mem_ball ((e _).symm _).property⟩
  have htoF (v : M.Vert) (m : ℕ) (hm : v.val ∈ M.G.ball M.root (m + 1)) :
      (toF v).val = (e m ⟨v.val, hm⟩).val :=
    (hcoh (le_max_left _ m) _).trans (hcoh (le_max_right _ m) ⟨v.val, hm⟩).symm
  have hinvF (w : N.Vert) (m : ℕ) (hm : w.val ∈ N.G.ball N.root (m + 1)) :
      (invF w).val = ((e m).symm ⟨w.val, hm⟩).val :=
    (hcohSymm (le_max_left _ m) _).trans (hcohSymm (le_max_right _ m) ⟨w.val, hm⟩).symm
  refine ⟨⟨⟨toF, invF, fun v ↦ Subtype.ext ?_, fun w ↦ Subtype.ext ?_⟩, fun {u v} ↦ ?_⟩,
    Subtype.ext ?_, fun v ↦ hmark _ ⟨v.val, M.mem_ball_dist_add_one v⟩⟩
  · rw [hinvF (toF v) _ (e _ ⟨v.val, M.mem_ball_dist_add_one v⟩).property]
    exact congrArg Subtype.val ((e _).symm_apply_apply _)
  · rw [htoF (invF w) _ ((e _).symm ⟨w.val, N.mem_ball_dist_add_one w⟩).property]
    exact congrArg Subtype.val ((e _).apply_symm_apply _)
  · let m := max (M.G.dist M.root u.val) (M.G.dist M.root v.val)
    change N.G.Adj (toF u).val (toF v).val ↔ M.G.Adj u.val v.val
    rw [htoF u m (ball_mono (by gcongr; exact le_max_left _ _) (M.mem_ball_dist_add_one u)),
      htoF v m (ball_mono (by gcongr; exact le_max_right _ _) (M.mem_ball_dist_add_one v))]
    exact (e m).map_rel_iff'
  · change (toF M.compRoot).val = N.root
    rw [htoF M.compRoot 0 (mem_ball_self (by simp)), hroot 0]

/-- Equality of observation records (with or without a mark) is equivalent to an isomorphism of
the root components matching the roots and the mark predicate. -/
theorem traceAt_eq_iff {M N : Model} {y : Option M.V} {z : Option N.V} :
    M.traceAt y = N.traceAt z ↔
      ∃ e : M.G.induce (M.G.connectedComponentMk M.root).supp ≃g
          N.G.induce (N.G.connectedComponentMk N.root).supp,
        e M.compRoot = N.compRoot ∧ ∀ v, y = some v.val ↔ z = some (e v).val := by
  refine ⟨fun h ↦ ?_, fun ⟨e, hroot, hmark⟩ ↦ funext fun r ↦ ?_⟩
  · obtain ⟨e, hroot, hmark, hcoh, hcohSymm⟩ := exists_coherent_ballIso h
    exact glue_coherent_ballIso e hroot hmark hcoh hcohSymm
  · let cM : M.G.induce (M.G.ball M.root ⊤) ≃g M.G.induce (M.G.connectedComponentMk M.root).supp :=
      ⟨Equiv.subtypeEquivRight fun _ ↦ by rw [ball_top], Iff.rfl⟩
    let cN : N.G.induce (N.G.connectedComponentMk N.root).supp ≃g N.G.induce (N.G.ball N.root ⊤) :=
      ⟨Equiv.subtypeEquivRight fun _ ↦ by rw [ball_top], Iff.rfl⟩
    let eTop : M.G.induce (M.G.ball M.root ⊤) ≃g N.G.induce (N.G.ball N.root ⊤) :=
      (cM.trans e).trans cN
    have heTop : eTop ⟨M.root, mem_ball_self (by simp)⟩ = ⟨N.root, mem_ball_self (by simp)⟩ := by
      have hv := congrArg Subtype.val hroot; exact Subtype.ext hv
    refine traceAt_eq_traceAt_iff.mpr ⟨eTop.restrictBall (by simp) heTop le_top,
      eTop.restrictBall_apply_center (by simp) heTop le_top, fun v ↦ ?_⟩
    rw [Iso.restrictBall_apply_val]; exact hmark ⟨v.val, M.mem_supp_of_mem_ball v.property⟩

/-- Equality of unmarked observation records is equivalent to a rooted component isomorphism. -/
theorem record_eq_iff {M N : Model} :
    M.record = N.record ↔
      ∃ e : M.G.induce (M.G.connectedComponentMk M.root).supp ≃g
          N.G.induce (N.G.connectedComponentMk N.root).supp,
        e M.compRoot = N.compRoot := by
  simpa [record] using traceAt_eq_iff (M := M) (N := N) (y := none) (z := none)

/-- Marking a vertex leaves the observation record unchanged iff it is unreachable from the root. -/
@[simp]
theorem traceAt_some_eq_record_iff {M : Model} {w : M.V} :
    M.traceAt (some w) = M.record ↔ w ∉ (M.G.connectedComponentMk M.root).supp := by
  rw [funext_iff, ← iUnion_ball_natCast_add_one, Set.mem_iUnion]; push Not
  exact forall_congr' fun _ ↦ traceAt_some_eq_traceAt_none_iff

end Model

/-! ## Gluing consistent presentations and closedness -/

private structure BallSystem where
  M : ℕ → Model
  step : ∀ r : ℕ, (M r).ballGraph r ↪g (M (r + 1)).ballGraph (r + 1)
  step_root : ∀ r : ℕ, step r ((M r).ballRoot r) = (M (r + 1)).ballRoot (r + 1)
  edist_step : ∀ (r : ℕ) v,
    ((M (r + 1)).ballGraph (r + 1)).edist (step r v) ((M (r + 1)).ballRoot (r + 1)) =
    ((M r).ballGraph r).edist v ((M r).ballRoot r)
  mem_range_step_iff : ∀ (r : ℕ) v, v ∈ Set.range (step r) ↔
    ((M (r + 1)).ballGraph (r + 1)).edist v ((M (r + 1)).ballRoot (r + 1)) < (r : ℕ∞) + 1

private abbrev BallSystem.Vert (S : BallSystem) (r : ℕ) : Type :=
  (S.M r).G.ball (S.M r).root (r + 1)
private abbrev BallSystem.graph (S : BallSystem) (r : ℕ) := (S.M r).ballGraph r
private abbrev BallSystem.root (S : BallSystem) (r : ℕ) : S.Vert r := (S.M r).ballRoot r

private theorem BallSystem.edist_lt (S : BallSystem) (r : ℕ) (v : S.Vert r) :
    (S.graph r).edist v (S.root r) < (r : ℕ∞) + 1 :=
  edist_induce_ball (G := (S.M r).G) v ▸ mem_ball.mp v.property
private def BallSystem.map (S : BallSystem) : ∀ {r s : ℕ}, r ≤ s → S.graph r ↪g S.graph s
  | r, 0, h => by obtain rfl := Nat.le_zero.mp h; exact Embedding.refl
  | r, s + 1, h =>
    if h' : r = s + 1 then by subst h'; exact Embedding.refl
    else (S.map (Nat.le_of_lt_succ (lt_of_le_of_ne h h'))).trans (S.step s)
private theorem BallSystem.map_refl (S : BallSystem) (r : ℕ) :
    S.map (le_refl r) = Embedding.refl := by cases r <;> simp [BallSystem.map]
private theorem BallSystem.map_succ (S : BallSystem) {r s : ℕ} (h : r ≤ s) :
    S.map (Nat.le_succ_of_le h) = (S.map h).trans (S.step s) := by
  simp [BallSystem.map, show r ≠ s + 1 by omega]
private theorem BallSystem.map_comp (S : BallSystem) {r s t : ℕ} (h₁ : r ≤ s) (h₂ : s ≤ t) :
    S.map (h₁.trans h₂) = (S.map h₁).trans (S.map h₂) := by
  induction h₂ with | refl => simp [BallSystem.map_refl] | step h₂ ih =>
    rw [S.map_succ (h₁.trans h₂), S.map_succ h₂, ih]; rfl
private theorem BallSystem.map_root (S : BallSystem) {r s : ℕ} (h : r ≤ s) :
    S.map h (S.root r) = S.root s := by
  induction h with | refl => simp [BallSystem.map_refl] | step h ih =>
    rw [S.map_succ h]; exact (congrArg (S.step _) ih).trans (S.step_root _)
private theorem BallSystem.edist_map (S : BallSystem) {r s : ℕ} (h : r ≤ s) (v : S.Vert r) :
    (S.graph s).edist (S.map h v) (S.root s) = (S.graph r).edist v (S.root r) := by
  induction h with | refl => simp [BallSystem.map_refl] | step h ih =>
    rw [S.map_succ h]; exact (S.edist_step _ _).trans ih
private theorem BallSystem.mem_range_map_iff (S : BallSystem) {r s : ℕ} (h : r ≤ s) (v : S.Vert s) :
    v ∈ Set.range (S.map h) ↔ (S.graph s).edist v (S.root s) < (r : ℕ∞) + 1 := by
  induction h with
  | refl => rw [BallSystem.map_refl]; exact ⟨fun _ ↦ S.edist_lt r v, fun _ ↦ ⟨v, rfl⟩⟩
  | step h ih =>
    refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ (S.edist_map _ u ▸ S.edist_lt r u), fun hv ↦ ?_⟩
    obtain ⟨u, rfl⟩ := (S.mem_range_step_iff _ v).mpr (hv.trans_le (by gcongr; exact h))
    rw [S.edist_step] at hv; obtain ⟨w, rfl⟩ := (ih u).mpr hv
    exact ⟨w, by rw [S.map_succ h]; rfl⟩

private def BallSystem.setoid (S : BallSystem) : Setoid (Σ r : ℕ, S.Vert r) where
  r a b := ∃ (k : ℕ) (ha : a.fst ≤ k) (hb : b.fst ≤ k), S.map ha a.snd = S.map hb b.snd
  iseqv := ⟨fun a ↦ ⟨a.fst, le_rfl, le_rfl, rfl⟩, fun ⟨k, ha, hb, hk⟩ ↦ ⟨k, hb, ha, hk.symm⟩,
    fun ⟨k₁, ha₁, hb₁, h₁⟩ ⟨k₂, hb₂, hc₂, h₂⟩ ↦ ⟨max k₁ k₂, ha₁.trans (le_max_left _ _),
      hc₂.trans (le_max_right _ _), by
        rw [S.map_comp ha₁ (le_max_left _ _), S.map_comp hc₂ (le_max_right _ _)]
        simp only [RelEmbedding.trans_apply, h₁, ← h₂]
        rw [← RelEmbedding.trans_apply, ← RelEmbedding.trans_apply,
          ← S.map_comp hb₁ (le_max_left _ _), ← S.map_comp hb₂ (le_max_right _ _)]⟩⟩

private abbrev BallSystem.LimVert (S : BallSystem) : Type := Quotient S.setoid
private def BallSystem.incl (S : BallSystem) (r : ℕ) (v : S.Vert r) : S.LimVert := ⟦⟨r, v⟩⟧
private theorem BallSystem.incl_injective (S : BallSystem) (r : ℕ) :
    Function.Injective (S.incl r) := fun _ _ h ↦
  let ⟨_, ha, _, heq⟩ := Quotient.exact h; (S.map ha).injective heq
private theorem BallSystem.incl_map (S : BallSystem) {r s : ℕ} (h : r ≤ s) (v : S.Vert r) :
    S.incl s (S.map h v) = S.incl r v :=
  Quotient.sound ⟨s, le_rfl, h, by simp [BallSystem.map_refl]⟩
private theorem BallSystem.incl_root (S : BallSystem) (r : ℕ) :
    S.incl r (S.root r) = S.incl 0 (S.root 0) := by rw [← S.map_root (Nat.zero_le r), S.incl_map]

private def BallSystem.limGraph (S : BallSystem) : SimpleGraph S.LimVert where
  Adj x y := ∃ r u v, S.incl r u = x ∧ S.incl r v = y ∧ (S.graph r).Adj u v
  symm := ⟨fun _ _ ⟨r, u, v, hu, hv, hadj⟩ ↦ ⟨r, v, u, hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨r, _, _, hu, hv, hadj⟩ ↦ hadj.ne (S.incl_injective r (hu.trans hv.symm))⟩

private theorem BallSystem.limGraph_adj_incl (S : BallSystem) (r : ℕ) (u v : S.Vert r) :
    S.limGraph.Adj (S.incl r u) (S.incl r v) ↔ (S.graph r).Adj u v := by
  refine ⟨fun ⟨s, u', v', hu, hv, hadj⟩ ↦ ?_, fun hadj ↦ ⟨r, u, v, rfl, rfl, hadj⟩⟩
  obtain ⟨k₁, hs₁, hr₁, hu'⟩ := Quotient.exact hu; obtain ⟨k₂, hs₂, hr₂, hv'⟩ := Quotient.exact hv
  have h1 := le_max_left k₁ k₂; have h2 := le_max_right k₁ k₂
  have hu'' : S.map (hs₁.trans h1) u' = S.map (hr₁.trans h1) u := by
    rw [S.map_comp hs₁, S.map_comp hr₁]; exact congrArg (S.map h1) hu'
  have hv'' : S.map (hs₂.trans h2) v' = S.map (hr₂.trans h2) v := by
    rw [S.map_comp hs₂, S.map_comp hr₂]; exact congrArg (S.map h2) hv'
  rwa [← (S.map (hr₁.trans h1)).map_rel_iff, ← hu'', ← hv'', (S.map (hs₁.trans h1)).map_rel_iff]

private theorem BallSystem.exists_lift_walk (S : BallSystem) {x y : S.LimVert}
    (p : S.limGraph.Walk x y) :
    ∃ (s : ℕ) (u v : S.Vert s) (q : (S.graph s).Walk u v),
      S.incl s u = x ∧ S.incl s v = y ∧ q.length = p.length := by
  induction p with
  | nil =>
    rename_i x; obtain ⟨⟨r, u⟩, rfl⟩ := Quotient.exists_rep x
    exact ⟨r, u, u, Walk.nil, rfl, rfl, rfl⟩
  | @cons a b c hab p ih =>
    obtain ⟨s₁, u₁, v₁, q₁, hbu₁, hcv₁, hlen⟩ := ih
    have hab' := hab; rcases hab' with ⟨s₂, u₂, v₂, hau₂, hbv₂, hadj⟩
    have hmid : S.map (le_max_right s₁ s₂) v₂ = S.map (le_max_left s₁ s₂) u₁ := S.incl_injective _
      ((S.incl_map _ v₂).trans (hbv₂.trans (hbu₁.symm.trans (S.incl_map _ u₁).symm)))
    exact ⟨max s₁ s₂, S.map _ u₂, S.map _ v₁,
      Walk.cons (hmid ▸ (S.map _).map_rel_iff.mpr hadj) (q₁.map (S.map _).toHom),
      (S.incl_map _ u₂).trans hau₂, (S.incl_map _ v₁).trans hcv₁,
      by rw [Walk.length_cons, Walk.length_cons, Walk.length_map, hlen]⟩

private theorem BallSystem.edist_incl_root (S : BallSystem) (r : ℕ) (v : S.Vert r) :
    S.limGraph.edist (S.incl r v) (S.incl 0 (S.root 0)) = (S.graph r).edist v (S.root r) := by
  let emb : S.graph r ↪g S.limGraph := ⟨⟨S.incl r, S.incl_injective r⟩, S.limGraph_adj_incl r _ _⟩
  refine le_antisymm (S.incl_root r ▸ emb.toHom.edist_le v (S.root r)) ?_
  rw [SimpleGraph.edist_eq_sInf]; refine le_sInf fun _ ⟨p, hp⟩ ↦ hp ▸ ?_
  obtain ⟨s, u, w, q, hu, hw, hlen⟩ := S.exists_lift_walk p
  have hu' : S.map (le_max_right r s) u = S.map (le_max_left r s) v :=
    S.incl_injective _ ((S.incl_map _ u).trans (hu.trans (S.incl_map _ v).symm))
  have hw' : S.map (le_max_right r s) w = S.root (max r s) :=
    S.incl_injective _ ((S.incl_map _ w).trans (hw.trans (S.incl_root _).symm))
  have hq' := edist_le ((q.map (S.map (le_max_right r s)).toHom).copy hu' hw')
  rwa [S.edist_map _ v, Walk.length_copy, Walk.length_map, hlen] at hq'

private theorem BallSystem.ball_limGraph (S : BallSystem) (r : ℕ) :
    S.limGraph.ball (S.incl 0 (S.root 0)) (r + 1) = Set.range (S.incl r) := by
  ext x
  refine ⟨fun hx ↦ ?_, fun ⟨v, hv⟩ ↦ hv ▸ mem_ball.mpr (S.edist_incl_root r v ▸ S.edist_lt r v)⟩
  obtain ⟨⟨s, v⟩, rfl⟩ := Quotient.exists_rep x
  have hmem : (S.graph (max r s)).edist (S.map (le_max_right r s) v) (S.root (max r s)) <
      (r : ℕ∞) + 1 := by rw [← S.edist_incl_root, S.incl_map]; exact mem_ball.mp hx
  obtain ⟨u, hu⟩ := (S.mem_range_map_iff (le_max_left r s) _).mpr hmem
  exact ⟨u, by rw [← S.incl_map (le_max_left r s) u, hu, S.incl_map]; rfl⟩

private def BallSystem.limModel (S : BallSystem) : Model where
  V := S.LimVert; G := S.limGraph; root := S.incl 0 (S.root 0)
  finite x := by
    obtain ⟨⟨s, v⟩, rfl⟩ := Quotient.exists_rep x
    have hV : ((S.M (s + 1)).G.ball (S.M (s + 1)).root (((s + 1 : ℕ) : ℕ∞) + 1)).Finite := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        finite_ball (S.M (s + 1)).finite (S.M (s + 1)).root ((s + 1) + 1)
    have : Finite (S.Vert (s + 1)) := hV.to_subtype
    refine (Set.finite_range (S.incl (s + 1))).subset fun w hw ↦ ?_
    rw [← S.ball_limGraph (s + 1), mem_ball]
    calc S.limGraph.edist w (S.incl 0 (S.root 0))
        ≤ S.limGraph.edist w (S.incl s v) + S.limGraph.edist (S.incl s v) (S.incl 0 (S.root 0)) :=
          S.limGraph.edist_triangle
      _ < 1 + ((s : ℕ∞) + 1) := by
          rw [edist_eq_one_iff_adj.mpr hw.symm]
          exact (ENat.add_lt_add_iff_left (by simp)).mpr (S.edist_incl_root s v ▸ S.edist_lt s v)
      _ = ((s + 1 : ℕ) : ℕ∞) + 1 := by push_cast; ring

private theorem BallSystem.limModel_record (S : BallSystem) (r : ℕ) :
    S.limModel.record r = (S.M r).record r := by
  refine Model.traceAt_eq_traceAt_iff.mpr ?_
  have hbij : Set.BijOn (S.incl r) Set.univ (S.limGraph.ball (S.incl 0 (S.root 0)) (r + 1)) :=
    S.ball_limGraph r ▸
      ⟨fun _ _ ↦ Set.mem_range_self _, (S.incl_injective r).injOn, by simp [Set.SurjOn]⟩
  let e : S.graph r ≃g S.limGraph.induce (S.limGraph.ball (S.incl 0 (S.root 0)) (r + 1)) :=
    ⟨(Equiv.Set.univ (S.Vert r)).symm.trans hbij.equiv, fun {u v} ↦ S.limGraph_adj_incl r u v⟩
  exact ⟨e.symm, e.injective ((e.apply_symm_apply _).trans (Subtype.ext (S.incl_root r).symm)),
    by simp⟩

private theorem BallSystem.exists_of_mem_closure {x : ℕ → ℕ}
    (hx : x ∈ closure (Set.range Model.record)) :
    ∃ S : BallSystem, ∀ r, (S.M r).record r = x r := by
  choose M hM using fun r : ℕ ↦ show ∃ M : Model, ∀ k ≤ r, M.record k = x k by
    let U : Set (ℕ → ℕ) := ⋂ k ∈ Finset.range (r + 1), (fun f : ℕ → ℕ ↦ f k) ⁻¹' {x k}
    obtain ⟨_, hMU, M, rfl⟩ := mem_closure_iff.mp hx U
      (isOpen_biInter_finset fun k _ ↦ (isOpen_discrete {x k}).preimage (continuous_apply k))
      (by simp [U])
    exact ⟨M, fun k hk ↦ by
      simpa [U] using Set.mem_iInter₂.mp hMU k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))⟩
  choose ι hι _ using fun r : ℕ ↦ Model.traceAt_eq_traceAt_iff.mp
    ((hM r r le_rfl).trans (hM (r + 1) r (Nat.le_succ r)).symm)
  let step : ∀ r : ℕ, (M r).ballGraph r ↪g (M (r + 1)).ballGraph (r + 1) :=
    fun r ↦ ⟨⟨fun v ↦ ⟨(ι r v).val, ball_mono (by gcongr; exact Nat.le_succ r) (ι r v).property⟩,
      fun u v h ↦ (ι r).injective (Subtype.ext (by simpa using congrArg Subtype.val h))⟩,
      fun {u v} ↦ (ι r).map_rel_iff⟩
  refine ⟨⟨M, step, fun r ↦ ?_, fun r v ↦ ?_, fun r v ↦ ?_⟩, fun r ↦ hM r r le_rfl⟩
  · exact Subtype.ext (show (ι r ((M r).ballRoot r)).val = (M (r + 1)).root from
      congrArg Subtype.val (hι r))
  · have h1 := (ι r).edist_eq v ((M r).ballRoot r)
    rw [hι r, edist_induce_ball, edist_induce_ball] at h1
    rwa [edist_induce_ball, edist_induce_ball]
  · refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ (by rw [edist_induce_ball]; exact mem_ball.mp (ι r u).property),
      fun hv ↦ ?_⟩
    rw [edist_induce_ball] at hv
    exact ⟨(ι r).symm ⟨v.val, mem_ball.mpr hv⟩, Subtype.ext (show ((ι r) ((ι r).symm _)).val = _
      from congrArg Subtype.val ((ι r).apply_symm_apply ⟨v.val, mem_ball.mpr hv⟩))⟩

/-- The set of observation records of locally finite rooted simple graphs is closed in `ℕ → ℕ`. -/
theorem isClosed_range_record : IsClosed (Set.range Model.record) := by
  rw [← closure_subset_iff_isClosed]; intro x hx
  obtain ⟨S, hS⟩ := BallSystem.exists_of_mem_closure hx
  exact ⟨S.limModel, funext fun r ↦ (S.limModel_record r).trans (hS r)⟩

/-! ## The Polish space `Rooted` and its cylinder basis -/

/-- The space of isomorphism classes of locally finite rooted simple graphs in `ℕ → ℕ`. -/
abbrev Rooted := ↥(Set.range Model.record)

/-- Pass from a locally finite rooted simple graph to its isomorphism class in `Rooted`. -/
def Model.toRooted (M : Model) : Rooted := ⟨M.record, M, rfl⟩

/-- The underlying observation record of `M.toRooted` is `M.record`. -/
@[simp] theorem Model.toRooted_val (M : Model) : M.toRooted.val = M.record := (rfl)

/-- Two models define the same point of `Rooted` iff their root components are rooted-isomorphic. -/
theorem Model.toRooted_eq_iff {M N : Model} :
    M.toRooted = N.toRooted ↔
      ∃ e : M.G.induce (M.G.connectedComponentMk M.root).supp ≃g
          N.G.induce (N.G.connectedComponentMk N.root).supp,
        e M.compRoot = N.compRoot := by
  rw [Subtype.ext_iff, toRooted_val, toRooted_val, record_eq_iff]

/-- Every element of `Rooted` is represented by some locally finite rooted model. -/
theorem Rooted.exists_model (x : Rooted) : ∃ M : Model, M.toRooted = x :=
  let ⟨M, hM⟩ := x.property; ⟨M, Subtype.ext hM⟩

/-- All unmarked rooted graphs agree at radius zero. -/
theorem Rooted.val_zero_eq (x y : Rooted) : x.val 0 = y.val 0 :=
  let ⟨_, hM⟩ := x.exists_model; let ⟨_, hN⟩ := y.exists_model
  hM ▸ hN ▸ Model.traceAt_zero_eq_iff.mpr (by simp)

/-- Agreement of two rooted classes at radius `r` implies agreement at every radius `s ≤ r`. -/
theorem Rooted.val_eq_of_le {x y : Rooted} {s r : ℕ} (hs : s ≤ r) (h : x.val r = y.val r) :
    x.val s = y.val s := by
  obtain ⟨M, rfl⟩ := x.exists_model; obtain ⟨N, rfl⟩ := y.exists_model
  exact Model.traceAt_restrict hs h

/-- `Rooted` is a Polish space, as a closed subspace of `ℕ → ℕ`. -/
instance rooted_polish : PolishSpace Rooted := isClosed_range_record.polishSpace

/-- `Rooted` is complete for the uniformity inherited from `ℕ → ℕ`. -/
instance : CompleteSpace Rooted := isClosed_range_record.completeSpace_coe

/-- The σ-algebra on `Rooted` inherited from `ℕ → ℕ` coincides with its Borel σ-algebra. -/
theorem borel_rooted_eq : (inferInstance : MeasurableSpace Rooted) = borel Rooted :=
  BorelSpace.measurable_eq

/-- The cylinder of rooted classes whose radius-`r` observation has code `i`. -/
def cylinder (r i : ℕ) : Set Rooted := {x | x.val r = i}

/-- Membership in a cylinder checks the `r`-th observation code. -/
@[simp] theorem mem_cylinder {r i : ℕ} {x : Rooted} : x ∈ cylinder r i ↔ x.val r = i := Iff.rfl

/-- Every cylinder is clopen in `Rooted`. -/
theorem isClopen_cylinder (r i : ℕ) : IsClopen (cylinder r i) :=
  (isClopen_discrete {i}).preimage ((continuous_apply r).comp continuous_subtypeVal)

/-- Every cylinder is open in `Rooted`. -/
theorem isOpen_cylinder (r i : ℕ) : IsOpen (cylinder r i) := (isClopen_cylinder r i).isOpen

/-- Every cylinder is measurable in `Rooted`. -/
theorem measurableSet_cylinder (r i : ℕ) : MeasurableSet (cylinder r i) :=
  (isOpen_cylinder r i).measurableSet

/-- A cylinder of larger radius intersecting a cylinder of smaller radius is contained in it. -/
theorem cylinder_subset_of_le {r s i j : ℕ} (hs : s ≤ r)
    (hne : (cylinder r i ∩ cylinder s j).Nonempty) : cylinder r i ⊆ cylinder s j :=
  let ⟨_, hxr, hxs⟩ := hne; fun _ hyr ↦ (Rooted.val_eq_of_le hs (hyr.trans hxr.symm)).trans hxs

/-- Any two cylinders are either disjoint or nested. -/
theorem cylinder_subset_or_disjoint (r s i j : ℕ) :
    Disjoint (cylinder r i) (cylinder s j) ∨
      cylinder r i ⊆ cylinder s j ∨ cylinder s j ⊆ cylinder r i := by
  by_cases hne : (cylinder r i ∩ cylinder s j).Nonempty
  · exact Or.inr ((le_total s r).imp (fun h ↦ cylinder_subset_of_le h hne)
      (fun h ↦ cylinder_subset_of_le h (Set.inter_comm _ _ ▸ hne)))
  · exact Or.inl (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne))

/-- Distinct cylinders of the same radius are disjoint. -/
theorem pairwise_disjoint_cylinder (r : ℕ) : Pairwise (Function.onFun Disjoint (cylinder r)) :=
  fun _ _ hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (h1.symm.trans h2)

/-- Cylinders of fixed radius `r` cover `Rooted`. -/
theorem iUnion_cylinder (r : ℕ) : (⋃ i : ℕ, cylinder r i) = Set.univ := by ext x; simp

/-- At each fixed radius `r`, the nonempty cylinders partition `Rooted`. -/
theorem iUnion_attained_cylinder (r : ℕ) :
    (⋃ i ∈ {i | (cylinder r i).Nonempty}, cylinder r i) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_cylinder, Set.mem_univ, iff_true]
  exact ⟨x.val r, ⟨x, rfl⟩, rfl⟩

/-- The family of all cylinders is countable. -/
theorem countable_cylinders : (Set.range fun p : ℕ × ℕ ↦ cylinder p.fst p.snd).Countable :=
  Set.countable_range _

/-- The cylinders form a topological basis for `Rooted`. -/
theorem isTopologicalBasis_cylinders :
    TopologicalSpace.IsTopologicalBasis (Set.range fun p : ℕ × ℕ ↦ cylinder p.fst p.snd) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨⟨r, i⟩, rfl⟩; exact isOpen_cylinder r i) fun x U hx hU ↦ ?_
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨F, u, hu, hFV⟩ := isOpen_pi_iff.mp hV x.val hx
  refine ⟨cylinder (F.sup id) (x.val (F.sup id)), ⟨⟨_, _⟩, rfl⟩, rfl, fun y hy ↦ hFV fun k hk ↦ ?_⟩
  have hkr : k ≤ F.sup id := Finset.le_sup (f := id) hk
  rw [Rooted.val_eq_of_le hkr hy]; exact (hu k hk).right

/-- The cylinders generate the measurable (Borel) σ-algebra of `Rooted`. -/
theorem generateFrom_cylinders :
    MeasurableSpace.generateFrom (Set.range fun p : ℕ × ℕ ↦ cylinder p.fst p.snd) =
      (inferInstance : MeasurableSpace Rooted) := by
  rw [borel_rooted_eq]; exact isTopologicalBasis_cylinders.borel_eq_generateFrom.symm

/-! ## The compatible complete ultrametric `localDist` -/

open Classical in
/-- The local ultrametric on `Rooted`: `0` at equality, otherwise the reciprocal of the first
radius at which the two observations differ. -/
def localDist (x y : Rooted) : ℝ :=
  if x = y then 0 else ((sInf {r : ℕ | x.val r ≠ y.val r} : ℕ) : ℝ)⁻¹

private theorem firstDiff_spec {x y : Rooted} (h : x ≠ y) :
    let k := sInf {r : ℕ | x.val r ≠ y.val r}
    0 < k ∧ x.val k ≠ y.val k ∧ ∀ r, r < k ↔ x.val r = y.val r := by
  have hmem := Nat.sInf_mem (show {r : ℕ | x.val r ≠ y.val r}.Nonempty from by_contra fun h' ↦
    h (Subtype.ext (funext fun r ↦ by_contra fun hr ↦ h' ⟨r, hr⟩)))
  refine ⟨Nat.pos_of_ne_zero fun h0 ↦ hmem (h0 ▸ Rooted.val_zero_eq x y), hmem, fun r ↦
    ⟨fun hr ↦ by_contra fun hne' ↦ (Nat.sInf_le hne').not_gt hr,
     fun heq ↦ by_contra fun hge ↦ hmem (Rooted.val_eq_of_le (not_lt.mp hge) heq)⟩⟩

/-- `localDist x x = 0`. -/
@[simp] theorem localDist_self (x : Rooted) : localDist x x = 0 := by simp [localDist]

/-- `localDist` is nonnegative. -/
theorem localDist_nonneg (x y : Rooted) : 0 ≤ localDist x y := by
  unfold localDist; split_ifs <;> positivity

/-- `localDist` is symmetric. -/
theorem localDist_comm (x y : Rooted) : localDist x y = localDist y x := by
  unfold localDist; by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h, show {r : ℕ | x.val r ≠ y.val r} = {r : ℕ | y.val r ≠ x.val r} from
      Set.ext fun _ ↦ ne_comm]

/-- `localDist` separates distinct points. -/
@[simp] theorem localDist_eq_zero {x y : Rooted} : localDist x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ localDist_self _⟩
  have hpos := (firstDiff_spec hne).left
  simp only [localDist, hne, ↓reduceIte, inv_eq_zero, Nat.cast_eq_zero] at h; exact hpos.ne' h

/-- `localDist` is bounded above by `1`. -/
theorem localDist_le_one (x y : Rooted) : localDist x y ≤ 1 := by
  by_cases h : x = y; · simp [h]
  have h1 : (1 : ℝ) ≤ ↑(sInf {r | x.val r ≠ y.val r}) := by exact_mod_cast (firstDiff_spec h).left
  simpa [localDist, h] using inv_le_one_of_one_le₀ h1

/-- Strong triangle (ultrametric) inequality for `localDist`. -/
theorem localDist_le_max (x y z : Rooted) :
    localDist x z ≤ max (localDist x y) (localDist y z) := by
  by_cases hxz : x = z; · subst hxz; simp [localDist_nonneg]
  by_cases hxy : x = y; · subst hxy; exact le_max_right _ _
  by_cases hyz : y = z; · subst hyz; exact le_max_left _ _
  obtain ⟨_, hxzNe, _⟩ := firstDiff_spec hxz
  obtain ⟨hxyPos, _, hxyIff⟩ := firstDiff_spec hxy; obtain ⟨hyzPos, _, hyzIff⟩ := firstDiff_spec hyz
  set kxz := sInf {r : ℕ | x.val r ≠ z.val r}; set kxy := sInf {r : ℕ | x.val r ≠ y.val r}
  set kyz := sInf {r : ℕ | y.val r ≠ z.val r}
  have hmin : min kxy kyz ≤ kxz := by_contra fun hlt ↦
    hxzNe (((hxyIff kxz).mp (lt_of_lt_of_le (not_le.mp hlt) (min_le_left _ _))).trans
      ((hyzIff kxz).mp (lt_of_lt_of_le (not_le.mp hlt) (min_le_right _ _))))
  simp only [localDist, hxz, hxy, hyz, ↓reduceIte]
  rcases le_total kxy kyz with hle | hle
  · exact le_max_of_le_left (inv_anti₀ (by positivity) (by exact_mod_cast min_eq_left hle ▸ hmin))
  · exact le_max_of_le_right (inv_anti₀ (by positivity) (by exact_mod_cast min_eq_right hle ▸ hmin))

/-- Ordinary triangle inequality for `localDist`. -/
theorem localDist_triangle (x y z : Rooted) : localDist x z ≤ localDist x y + localDist y z :=
  (localDist_le_max x y z).trans (max_le
    (le_add_of_nonneg_right (localDist_nonneg y z)) (le_add_of_nonneg_left (localDist_nonneg x y)))

/-- The closed ball of radius `1 / (r + 1)` about `x` is exactly the `r`-cylinder of `x`. -/
theorem localDist_le_inv_add_one_iff (x y : Rooted) (r : ℕ) :
    localDist x y ≤ ((r : ℝ) + 1)⁻¹ ↔ y ∈ cylinder r (x.val r) := by
  by_cases h : x = y
  · subst h; simp [localDist_self, inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (r : ℝ) + 1)]
  · obtain ⟨hkPos, _, hkIff⟩ := firstDiff_spec h
    simp only [localDist, h, ↓reduceIte, mem_cylinder]
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    exact (show (r : ℝ) + 1 ≤ _ ↔ r < _ by exact_mod_cast Nat.succ_le_iff).trans
      ((hkIff r).trans eq_comm)

/-- Strong triangle inequality and exact identification of closed metric balls with cylinders. -/
theorem localDist_spec (x y z : Rooted) :
    localDist x z ≤ max (localDist x y) (localDist y z) ∧
    ∀ r : ℕ, localDist x y ≤ ((r : ℝ) + 1)⁻¹ ↔ y ∈ cylinder r (x.val r) :=
  ⟨localDist_le_max x y z, localDist_le_inv_add_one_iff x y⟩

/-- If two rooted classes agree at radius `r` and differ at radius `r + 1`, their distance is
`1 / (r + 1)`. -/
theorem localDist_eq_inv_of_eq_of_ne {x y : Rooted} {r : ℕ}
    (heq : x.val r = y.val r) (hne : x.val (r + 1) ≠ y.val (r + 1)) :
    localDist x y = ((r : ℝ) + 1)⁻¹ := by
  have hxy : x ≠ y := fun h ↦ hne (h ▸ rfl)
  have hlt := ((firstDiff_spec hxy).right.right r).mpr heq
  have hle : sInf {m : ℕ | x.val m ≠ y.val m} ≤ r + 1 := Nat.sInf_le hne
  simp [localDist, hxy, show sInf {m : ℕ | x.val m ≠ y.val m} = r + 1 by omega]

/-- Compatible metric space structure on `Rooted` induced by `localDist`, with uniformity and
topology definitionally equal to those inherited from `ℕ → ℕ`. Not a global instance. -/
@[instance_reducible]
def localMetricSpace : MetricSpace Rooted where
  dist := localDist; dist_self := localDist_self; dist_comm := localDist_comm
  dist_triangle := localDist_triangle; eq_of_dist_eq_zero := localDist_eq_zero.mp
  toUniformSpace := inferInstance
  uniformity_dist := by
    have hunif : uniformity ℕ = 𝓟 SetRel.id := rfl
    rw [uniformity_subtype, Pi.uniformity]
    simp only [hunif, comap_iInf, comap_principal, SetRel.id]
    refine le_antisymm (le_iInf fun ε ↦ le_iInf fun hε ↦ ?_) (le_iInf fun r ↦ ?_)
    · obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
      refine (iInf_le _ r).trans ?_
      simp only [le_principal_iff, Filter.mem_principal]
      rintro ⟨x, y⟩ hxy
      exact ((localDist_le_inv_add_one_iff x y r).mpr hxy.symm).trans_lt
        (by simpa [one_div] using hr)
    · refine (iInf₂_le (((r : ℝ) + 1)⁻¹) (by positivity)).trans ?_
      simp only [le_principal_iff, Filter.mem_principal]
      rintro ⟨x, y⟩ hxy; exact ((localDist_le_inv_add_one_iff x y r).mp hxy.le).symm

/-- `localDist` defines an ultrametric on `Rooted`. -/
theorem isUltrametricDist_localMetricSpace : @IsUltrametricDist Rooted localMetricSpace.toDist :=
  @IsUltrametricDist.mk Rooted localMetricSpace.toDist localDist_le_max

/-- Open sets of `Rooted` are precisely those open with respect to `localDist`. -/
theorem isOpen_iff_localDist {U : Set Rooted} :
    IsOpen U ↔ ∀ x ∈ U, ∃ ε > 0, ∀ y, localDist x y < ε → y ∈ U := by
  let := localMetricSpace; exact (Metric.isOpen_iff (s := U)).trans
    (by simp only [Set.subset_def, Metric.mem_ball, _root_.dist_comm]; rfl)

/-- Convergence in `Rooted` is equivalent to `localDist` tending to zero. -/
theorem tendsto_iff_localDist {α : Type*} {l : Filter α} {f : α → Rooted} {x : Rooted} :
    Tendsto f l (𝓝 x) ↔ Tendsto (fun a ↦ localDist (f a) x) l (𝓝 0) := by
  let := localMetricSpace; exact tendsto_iff_dist_tendsto_zero

/-- Every `localDist`-Cauchy sequence in `Rooted` converges to a point of `Rooted`. -/
theorem exists_tendsto_of_cauchy_localDist {u : ℕ → Rooted}
    (hu : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, localDist (u m) (u n) < ε) :
    ∃ x : Rooted, Tendsto u atTop (𝓝 x) := by
  let := localMetricSpace; exact cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr hu)

/-! ## Bounded degree and compactness -/

/-- The subset of rooted classes whose root component has maximum degree at most `d`. -/
def boundedDegree (d : ℕ) : Set Rooted :=
  {x | ∃ M : Model, M.toRooted = x ∧ ∀ v : M.Vert, (M.G.neighborSet v.val).ncard ≤ d}

private theorem ncard_neighborSet_induce_supp (M : Model) (v : M.Vert) :
    ((M.G.induce (M.G.connectedComponentMk M.root).supp).neighborSet v).ncard =
      (M.G.neighborSet v.val).ncard := by
  have himg : Subtype.val '' ((M.G.induce (M.G.connectedComponentMk M.root).supp).neighborSet v) =
      M.G.neighborSet v.val := Set.ext fun w ↦ ⟨fun ⟨_, hu, h⟩ ↦ h ▸ hu, fun hw ↦
    ⟨⟨w, (ConnectedComponent.connectedComponentMk_eq_of_adj hw).symm.trans v.property⟩, hw, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- `M.toRooted ∈ boundedDegree d` iff every vertex in `M`'s root component has degree `≤ d`. -/
theorem Model.toRooted_mem_boundedDegree_iff (M : Model) {d : ℕ} :
    M.toRooted ∈ boundedDegree d ↔ ∀ v : M.Vert, (M.G.neighborSet v.val).ncard ≤ d := by
  refine ⟨fun ⟨N, hNM, hN⟩ v ↦ ?_, fun h ↦ ⟨M, rfl, h⟩⟩
  obtain ⟨e, -⟩ := Model.toRooted_eq_iff.mp hNM.symm
  have himg : e '' (M.G.induce (M.G.connectedComponentMk M.root).supp).neighborSet v =
      (N.G.induce (N.G.connectedComponentMk N.root).supp).neighborSet (e v) := Set.ext fun w ↦
    ⟨fun ⟨_, hu, h⟩ ↦ h ▸ e.map_rel_iff.mpr hu,
     fun hw ↦ ⟨e.symm w, by simpa using e.symm.map_rel_iff.mpr hw, e.apply_symm_apply w⟩⟩
  rw [← ncard_neighborSet_induce_supp M v, ← Set.ncard_image_of_injective _ e.injective, himg,
    ncard_neighborSet_induce_supp N (e v)]
  exact hN (e v)

private theorem ncard_neighborSet_le_induce_ball (M : Model) (v : M.Vert) :
    let r := M.G.dist M.root v.val + 1
    let v' : M.G.ball M.root (r + 1) :=
      ⟨v.val, ball_mono (by gcongr; exact Nat.le_succ _) (M.mem_ball_dist_add_one v)⟩
    (M.G.neighborSet v.val).ncard ≤ ((M.ballGraph r).neighborSet v').ncard := by
  intro r v'
  have hsub : M.G.neighborSet v.val ⊆ Subtype.val '' (M.ballGraph r).neighborSet v' := fun w hw ↦
    ⟨⟨w, mem_ball.mpr (by
      calc M.G.edist w M.root ≤ M.G.edist w v.val + M.G.edist v.val M.root := M.G.edist_triangle
        _ < 1 + ((M.G.dist M.root v.val : ℕ∞) + 1) := by
            rw [edist_eq_one_iff_adj.mpr hw.symm]
            exact (ENat.add_lt_add_iff_left (by simp)).mpr (mem_ball.mp (M.mem_ball_dist_add_one v))
        _ = (r : ℕ∞) + 1 := by simp only [r]; push_cast; ring)⟩, hw, rfl⟩
  have hfin : (M.G.ball M.root (r + 1)).Finite := by
    simpa only [Nat.cast_add, Nat.cast_one] using finite_ball M.finite M.root (r + 1)
  have : Finite (M.G.ball M.root (r + 1)) := hfin.to_subtype
  exact (Set.ncard_le_ncard hsub ((Set.toFinite _).image _)).trans_eq
    (Set.ncard_image_of_injective _ Subtype.val_injective)

/-- The bounded-degree set is closed in `Rooted`. -/
theorem isClosed_boundedDegree (d : ℕ) : IsClosed (boundedDegree d) := by
  rw [← isOpen_compl_iff]; refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
  obtain ⟨M, rfl⟩ := x.exists_model
  rw [Set.mem_compl_iff, Model.toRooted_mem_boundedDegree_iff] at hx
  push Not at hx; obtain ⟨v, hv⟩ := hx
  let r := M.G.dist M.root v.val + 1
  refine ⟨cylinder r (M.toRooted.val r), fun y hy ↦ ?_, isOpen_cylinder r _, rfl⟩
  obtain ⟨N, rfl⟩ := y.exists_model
  rw [Set.mem_compl_iff, Model.toRooted_mem_boundedDegree_iff]; push Not
  obtain ⟨e, -, -⟩ := Model.traceAt_eq_traceAt_iff.mp hy.symm
  let v' : M.G.ball M.root (r + 1) :=
    ⟨v.val, ball_mono (by gcongr; exact Nat.le_succ _) (M.mem_ball_dist_add_one v)⟩
  have hle2 := Set.ncard_le_ncard (show Subtype.val '' (e '' (M.ballGraph r).neighborSet v') ⊆
    N.G.neighborSet (e v').val from fun _ ⟨_, ⟨_, hu, h1⟩, h2⟩ ↦ h2 ▸ h1 ▸ e.map_rel_iff.mpr hu)
    (N.finite (e v').val)
  rw [Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_image_of_injective _ e.injective] at hle2
  exact ⟨⟨(e v').val, N.mem_supp_of_mem_ball (e v').property⟩,
    hv.trans_le ((ncard_neighborSet_le_induce_ball M v).trans hle2)⟩

private theorem ball_succ_subset_biUnion (M : Model) (r : ℕ) :
    M.G.ball M.root (((r + 1 : ℕ) : ℕ∞) + 1) ⊆
      ⋃ u ∈ M.G.ball M.root (r + 1), insert u (M.G.neighborSet u) := fun w hw ↦ by
  by_cases hwr : w = M.root
  · exact Set.mem_biUnion (mem_ball_self (by simp)) (hwr ▸ Set.mem_insert _ _)
  · have hdist : M.G.edist w M.root < ((r + 1 : ℕ) : ℕ∞) + 1 := mem_ball.mp hw
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hdist.ne_top
    obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe hk.symm
    cases p with | nil => exact absurd rfl hwr | cons hadj q =>
      rw [← hk, ← hp, Walk.length_cons] at hdist
      exact Set.mem_biUnion (mem_ball.mpr ((edist_le q).trans_lt (by
        exact_mod_cast Nat.lt_of_succ_lt_succ (by exact_mod_cast hdist : q.length + 1 < r + 2))))
        (Set.mem_insert_of_mem _ hadj.symm)

private theorem ncard_ball_le_pow {M : Model} {d : ℕ}
    (hd : ∀ v : M.Vert, (M.G.neighborSet v.val).ncard ≤ d) (r : ℕ) :
    (M.G.ball M.root (r + 1)).ncard ≤ (d + 1) ^ r := by
  induction r with
  | zero => simp [ball_one]
  | succ r ih =>
    classical
    have hfin : (M.G.ball M.root (r + 1)).Finite := by
      simpa only [Nat.cast_add, Nat.cast_one] using finite_ball M.finite M.root (r + 1)
    let S := hfin.toFinset
    have hsub : M.G.ball M.root (((r + 1 : ℕ) : ℕ∞) + 1) ⊆ ⋃ u ∈ S, insert u (M.G.neighborSet u) :=
      (ball_succ_subset_biUnion M r).trans fun w hw ↦
        let ⟨u, hu, hwu⟩ := Set.mem_iUnion₂.mp hw; Set.mem_biUnion (hfin.mem_toFinset.mpr hu) hwu
    have hcard : ∀ T : Finset M.V, (⋃ u ∈ T, insert u (M.G.neighborSet u)).ncard ≤
        ∑ u ∈ T, (insert u (M.G.neighborSet u)).ncard := fun T ↦ by
      induction T using Finset.induction with | empty => simp | insert a T ha ihT =>
        simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, Finset.sum_insert ha]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ihT _)
    calc (M.G.ball M.root (((r + 1 : ℕ) : ℕ∞) + 1)).ncard
        ≤ (⋃ u ∈ S, insert u (M.G.neighborSet u)).ncard :=
          Set.ncard_le_ncard hsub (S.finite_toSet.biUnion fun u _ ↦ (M.finite u).insert u)
      _ ≤ ∑ u ∈ S, (insert u (M.G.neighborSet u)).ncard := hcard S
      _ ≤ ∑ _u ∈ S, (d + 1) := Finset.sum_le_sum fun u hu ↦ (Set.ncard_insert_le u _).trans
          (Nat.add_le_add_right (hd ⟨u, M.mem_supp_of_mem_ball (hfin.mem_toFinset.mp hu)⟩) 1)
      _ = (M.G.ball M.root (r + 1)).ncard * (d + 1) := by simp [← Set.ncard_coe_finset, S]
      _ ≤ (d + 1) ^ (r + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

private theorem finite_eval_boundedDegree (d r : ℕ) :
    ((fun x : Rooted ↦ x.val r) '' boundedDegree d).Finite := by
  let Q := Σ n : Fin ((d + 1) ^ r + 1), SimpleGraph (Fin n.val) × Fin n.val × Option (Fin n.val)
  have hQ : {p : Piece | p.fst ≤ (d + 1) ^ r}.Finite :=
    (Set.finite_range (fun q : Q ↦ (⟨q.fst.val, q.snd⟩ : Piece))).subset fun p hp ↦
      ⟨⟨⟨p.fst, Nat.lt_succ_of_le hp⟩, p.snd⟩, rfl⟩
  refine (hQ.image Piece.number).subset ?_
  rintro _ ⟨_, ⟨M, rfl, hd⟩, rfl⟩
  obtain ⟨p, hp, hpnum⟩ := M.exists_presentation none r
  rw [Model.presents_iff] at hp; obtain ⟨e, -, -⟩ := hp
  exact ⟨p, (show p.fst = (M.G.ball M.root (r + 1)).ncard by
    simpa [Nat.card_coe_set_eq] using Nat.card_congr e.toEquiv).trans_le
    (ncard_ball_le_pow hd r), hpnum⟩

/-- For every `d : ℕ`, `boundedDegree d` is compact in `Rooted`. -/
theorem isCompact_boundedDegree (d : ℕ) : IsCompact (boundedDegree d) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  exact (isCompact_univ_pi fun r ↦ (finite_eval_boundedDegree d r).isCompact).of_isClosed_subset
    (isClosed_range_record.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_boundedDegree d))
    (fun _ ⟨x, hx, h⟩ r _ ↦ h ▸ ⟨x, hx, rfl⟩)

/-! ## Examples and sharpness checks -/

private def starModel (d : ℕ) : Model where
  V := Fin (d + 1); root := 0; finite := fun _ ↦ Set.toFinite _
  G :=
    { Adj := fun u v ↦ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩ }

private theorem pathGraph3_ball_one : (pathGraph 3).ball (0 : Fin 3) ((1 : ℕ) + 1) = {0, 1} := by
  ext v; simp only [mem_ball, Set.mem_insert_iff, Set.mem_singleton_iff]; fin_cases v
  · simp
  · refine iff_of_true ?_ (Or.inr rfl)
    change (pathGraph 3).edist 1 0 < (1 : ℕ∞) + 1
    rw [edist_eq_one_iff_adj.mpr (by simp [pathGraph_adj])]; norm_num
  · suffices ¬(pathGraph 3).edist 2 0 < 2 by simpa [one_add_one_eq_two] using this
    intro hlt; obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
    obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe hk.symm
    have hlen : p.length < 2 := by rw [← hk] at hlt; rw [hp]; exact_mod_cast hlt
    cases p with | cons h q => cases q with
      | nil => exact (by simp [pathGraph_adj] : ¬(pathGraph 3).Adj 2 0) h | cons _ _ => simp at hlen

-- Check 1: an isolated root with any disjoint locally finite graph gives the singleton class.
example {V : Type} (H : SimpleGraph V) (hfin : ∀ v, (H.neighborSet v).Finite) :
    let G : SimpleGraph (Unit ⊕ V) :=
      { Adj := fun u v ↦ match u, v with | Sum.inr a, Sum.inr b => H.Adj a b | _, _ => False
        symm := ⟨fun u v h ↦ by cases u <;> cases v <;> first | exact False.elim h | exact h.symm⟩
        loopless := ⟨fun u h ↦ by
          cases u <;> first | exact False.elim h | exact H.loopless.irrefl _ h⟩ }
    have hGfin : ∀ u, (G.neighborSet u).Finite := fun u ↦ by
      cases u with
      | inl => exact Set.finite_empty.subset fun v hv ↦ by cases v <;> exact hv
      | inr a => exact ((hfin a).image Sum.inr).subset fun v hv ↦
          match v, hv with | Sum.inl _, hv => False.elim hv | Sum.inr b, hv => ⟨b, hv, rfl⟩
    (⟨Unit ⊕ V, G, Sum.inl (), hGfin⟩ : Model).toRooted =
      (⟨Unit, ⊥, (), fun _ ↦ Set.toFinite _⟩ : Model).toRooted := by
  intro G hGfin; refine Model.toRooted_eq_iff.mpr ?_
  let M : Model := ⟨Unit ⊕ V, G, Sum.inl (), hGfin⟩
  let S : Model := ⟨Unit, ⊥, (), fun _ ↦ Set.toFinite _⟩
  have hM : ∀ u : M.Vert, u.val = Sum.inl () := fun ⟨_, hx⟩ ↦ by
    obtain ⟨p⟩ := (ConnectedComponent.exact hx).symm
    cases p with | nil => rfl | cons h _ => exact False.elim h
  exact ⟨⟨⟨fun _ ↦ S.compRoot, fun _ ↦ M.compRoot, fun u ↦ Subtype.ext (hM u).symm,
    fun _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩, fun {u _} ↦ by simp [M, S, G, hM u]⟩, rfl⟩

-- Check 2: the triangle and the middle-rooted three-vertex path have local distance `1`.
example :
    let P : Model := ⟨Fin 3, pathGraph 3, 1, fun _ ↦ Set.toFinite _⟩
    let T : Model := ⟨Fin 3, ⊤, 0, fun _ ↦ Set.toFinite _⟩
    localDist P.toRooted T.toRooted = 1 := by
  intro P T
  have h1 : P.toRooted.val 1 ≠ T.toRooted.val 1 := fun h ↦ by
    obtain ⟨e, -, -⟩ := Model.traceAt_eq_traceAt_iff.mp h
    let a : P.G.ball P.root ((1 : ℕ) + 1) := ⟨0, by simp [P, one_add_one_eq_two, pathGraph_adj]⟩
    let b : P.G.ball P.root ((1 : ℕ) + 1) := ⟨2, by simp [P, one_add_one_eq_two, pathGraph_adj]⟩
    have hab : a ≠ b := fun he ↦ (by decide : (0 : Fin 3) ≠ 2) (congrArg Subtype.val he)
    have hadj : (P.G.induce _).Adj a b := e.map_adj_iff.mp
      (by rw [induce_adj, top_adj]; exact fun he ↦ hab (e.injective (Subtype.ext he)))
    simp [P, a, b, pathGraph_adj] at hadj
  simpa using localDist_eq_inv_of_eq_of_ne (Rooted.val_zero_eq P.toRooted T.toRooted) h1

-- Check 3: a length-two path rooted at an end and an edge rooted at an end have distance `1 / 2`.
example :
    let P : Model := ⟨Fin 3, pathGraph 3, 0, fun _ ↦ Set.toFinite _⟩
    let E : Model := ⟨Fin 2, ⊤, 0, fun _ ↦ Set.toFinite _⟩
    localDist P.toRooted E.toRooted = 1 / 2 := by
  intro P E
  have h1 : P.toRooted.val 1 = E.toRooted.val 1 := Model.traceAt_eq_traceAt_iff.mpr <| by
    let toF : P.G.ball P.root ((1 : ℕ) + 1) → E.G.ball E.root ((1 : ℕ) + 1) := fun v ↦
      ⟨if v.val = 0 then 0 else 1, by split_ifs <;> simp [E, one_add_one_eq_two]⟩
    let invF : E.G.ball E.root ((1 : ℕ) + 1) → P.G.ball P.root ((1 : ℕ) + 1) := fun w ↦
      ⟨if w.val = 0 then 0 else 1, by
        rw [show P.G.ball P.root _ = {0, 1} from pathGraph3_ball_one]; split_ifs <;> simp⟩
    have hPmem : ∀ v : P.G.ball P.root ((1 : ℕ) + 1), v.val = 0 ∨ v.val = 1 := fun ⟨_, hx⟩ ↦ by
      rwa [show P.G.ball P.root ((1 : ℕ) + 1) = {0, 1} from pathGraph3_ball_one] at hx
    refine ⟨⟨⟨toF, invF, fun v ↦ Subtype.ext (by rcases hPmem v with h | h <;> simp [toF, invF, h]),
      fun ⟨w, _⟩ ↦ Subtype.ext (by fin_cases w <;> simp [toF, invF])⟩, fun {u v} ↦ ?_⟩,
      Subtype.ext rfl, by simp⟩
    rcases hPmem u with hu | hu <;> rcases hPmem v with hv | hv <;>
      simp [P, E, toF, hu, hv, pathGraph_adj]
  have h2 : P.toRooted.val 2 ≠ E.toRooted.val 2 := fun h ↦ by
    obtain ⟨e, -, -⟩ := Model.traceAt_eq_traceAt_iff.mp h
    have hP2 : P.G.ball P.root ((2 : ℕ) + 1) = Set.univ := Set.eq_univ_of_forall fun v ↦ by
      fin_cases v; · exact mem_ball_self (by simp)
      · exact (edist_le (Walk.cons (by simp [P, pathGraph_adj] : P.G.Adj 1 0) Walk.nil)).trans_lt
          (by norm_num)
      · exact (edist_le (Walk.cons (by simp [P, pathGraph_adj] : P.G.Adj 2 1)
          (Walk.cons (by simp [P, pathGraph_adj] : P.G.Adj 1 0) Walk.nil))).trans_lt (by norm_num)
    have hE2 : E.G.ball E.root ((2 : ℕ) + 1) = Set.univ := Set.eq_univ_of_forall fun v ↦ by
      fin_cases v; · exact mem_ball_self (by simp)
      · exact (edist_le (Walk.cons (by decide : E.G.Adj 1 0) Walk.nil)).trans_lt (by norm_num)
    have hcard := Nat.card_congr e.toEquiv; rw [hP2, hE2] at hcard; simp [P, E] at hcard
  have hdist := localDist_eq_inv_of_eq_of_ne h1 h2; norm_num at hdist; exact hdist

-- Check 4 (and sharpness of the degree bound in `isCompact_boundedDegree`): stars rooted at
-- their centres with strictly increasing degrees have no convergent subsequence.
example {u : ℕ → ℕ} (hu : StrictMono u) :
    ¬∃ (φ : ℕ → ℕ) (y : Rooted), StrictMono φ ∧
      Tendsto (fun n ↦ (starModel (u (φ n))).toRooted) atTop (𝓝 y) := by
  rintro ⟨φ, y, hφ, htend⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (htend.eventually ((isOpen_cylinder 1 (y.val 1)).mem_nhds rfl))
  obtain ⟨e, -, -⟩ := Model.traceAt_eq_traceAt_iff.mp
    ((hN N le_rfl).trans (hN (N + 1) (Nat.le_succ N)).symm)
  have hball (d : ℕ) : (starModel d).G.ball (starModel d).root ((1 : ℕ) + 1) = Set.univ :=
    Set.eq_univ_of_forall fun v ↦ by
      by_cases hv : v = (starModel d).root
      · subst hv; exact mem_ball_self (by simp)
      · rw [mem_ball, edist_eq_one_iff_adj.mpr (Or.inr ⟨rfl, hv⟩)]; norm_num
  have hcard := Nat.card_congr e.toEquiv; rw [hball, hball] at hcard
  simp only [Nat.card_coe_set_eq, Set.ncard_univ, starModel, Nat.card_fin,
    Nat.add_right_cancel_iff] at hcard
  exact (hu (hφ (Nat.lt_succ_self N))).ne hcard

-- Sharpness of `s ≤ r` in `cylinder_subset_of_le`: at `r = 0 < 1 = s`, the radius-0 cylinder
-- intersects a radius-1 cylinder without being contained in it.
example :
    let S : Model := ⟨Unit, ⊥, (), fun _ ↦ Set.toFinite _⟩
    (cylinder 0 (S.toRooted.val 0) ∩ cylinder 1 (S.toRooted.val 1)).Nonempty ∧
      ¬cylinder 0 (S.toRooted.val 0) ⊆ cylinder 1 (S.toRooted.val 1) := by
  intro S; refine ⟨⟨S.toRooted, rfl, rfl⟩, fun hsub ↦ ?_⟩
  let E : Model := ⟨Fin 2, ⊤, 0, fun _ ↦ Set.toFinite _⟩
  obtain ⟨e, -, -⟩ := Model.traceAt_eq_traceAt_iff.mp
    (show E.traceAt none 1 = S.traceAt none 1 from hsub (Rooted.val_zero_eq E.toRooted S.toRooted))
  have hE : E.G.ball E.root ((1 : ℕ) + 1) = Set.univ := by
    ext v; fin_cases v <;> simp [E, one_add_one_eq_two]
  have hS : S.G.ball S.root ((1 : ℕ) + 1) = Set.univ := by ext v; cases v; simp [S]
  have hcard := Nat.card_congr e.toEquiv; rw [hE, hS] at hcard; simp [E, S] at hcard

end TauCeti.LocalWeakConvergence
