/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Log
public import TauCeti.Combinatorics.Graph.MinorSparse.MergingRound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp

/-!
# The partition theorem for minor-sparse multigraphs

The vertices of a multigraph of bounded degree can be divided into connected parts of bounded size
so that few edges join different parts, when the multigraph is minor-sparse. The parts are found by
iterating merging rounds, starting from the partition into singletons: each round multiplies the
sizes of the parts by a bounded factor, and the number of edges between parts decays geometrically
up to an error linear in the number `n` of vertices and in the additive constant `k` of
minor-sparsity.

The partition is chosen without knowledge of `k`, and it has at most `(n + K k / 2) / a` edges
between parts for a prescribed natural number `a > 0`, where the bound `K` on the size of the parts
depends only on `a`, the degree bound and the density constant `c`. So for
every `ε > 0`, the multigraphs of bounded degree with `c` and `k` bounded are cut into connected
pieces of bounded size by deleting at most `ε n + O(1)` edges.

## Main definitions

* `Graph.IsMergingSequence`: a sequence of labellings obtained by successive merging rounds from
  the partition into singletons.

## Main results

* `Graph.exists_isMergingSequence`: merging sequences of every length exist.
* `Graph.IsMergingSequence.mul_ncard_labelCut_le`: the decay of the number of cut edges.
* `Graph.exists_connected_partition`: the partition theorem.
-/

public section

open Set

namespace Graph

variable {V E : Type*} {G : Graph V E} {C Q R Δ t : ℕ} {p : ℕ → V(G) → V(G)} {c k : ℝ}

/-- A sequence `p 0, …, p R` of labellings of the vertices of a multigraph by vertices, which starts
with the labelling of every vertex by itself and in which each term is obtained from the previous
one by a merging round with constants `C` and `Q`. -/
structure IsMergingSequence (G : Graph V E) (C Q R : ℕ) (p : ℕ → V(G) → V(G)) : Prop where
  /-- The first labelling is the partition into singletons. -/
  zero : p 0 = id
  /-- Each step is a merging round. -/
  succ : ∀ t < R, ∃ f, G.IsMergingRound C Q (p t) f ∧ p (t + 1) = f ∘ p t

/-- Finite multigraphs have merging sequences of every length, for all constants. -/
theorem exists_isMergingSequence [Finite V(G)] (C Q R : ℕ) :
    ∃ p, G.IsMergingSequence C Q R p := by
  choose f hf using exists_isMergingRound (G := G) (ι := V(G)) C Q
  exact ⟨fun t ↦ t.rec id fun _ q ↦ f q ∘ q, rfl, fun t _ ↦ ⟨_, hf _, rfl⟩⟩

/-- Twice the number of non-loop edges is at most the number of vertices times a bound on the
degrees. -/
theorem two_mul_ncard_labelCut_id_le [Finite V(G)] [Finite E(G)]
    (hΔ : ∀ x ∈ V(G), G.nonloopIncidenceCount x ≤ Δ) :
    2 * (G.labelCut id).ncard ≤ Δ * V(G).ncard := by
  have := Fintype.ofFinite V(G)
  have h := sum_labelLoad 1 (id : V(G) → V(G))
  have hle : ∑ x : V(G), G.labelLoad 1 id x ≤ ∑ _x : V(G), (Δ + 1) := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [labelLoad_def, labelPart_id, ncard_edgeCut_singleton, ncard_singleton, one_mul]
    exact Nat.add_le_add_right (hΔ x x.property) 1
  rw [h, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
    smul_eq_mul] at hle
  linarith

namespace IsMergingSequence

/-- All labellings of a merging sequence are connected. -/
theorem isConnectedLabelling (hp : G.IsMergingSequence C Q R p) (ht : t ≤ R) :
    G.IsConnectedLabelling (p t) := by
  induction t with
  | zero => exact hp.zero ▸ isConnectedLabelling_id
  | succ t ih =>
    obtain ⟨f, hf, h⟩ := hp.succ t ht
    exact h ▸ hf.isConnectedLabelling_comp (ih (Nat.le_of_succ_le ht))

/-- In a multigraph of degree at most `Δ`, the loads grow by a factor of at most `C + 1` in each
step of a merging sequence. -/
theorem labelLoad_le [Finite V(G)] [Finite E(G)] (hp : G.IsMergingSequence C Q R p)
    (hΔ : ∀ x ∈ V(G), G.nonloopIncidenceCount x ≤ Δ) (ht : t ≤ R) (i : V(G)) :
    G.labelLoad Q (p t) i ≤ (C + 1) ^ t * (Q * Δ + 1) := by
  induction t generalizing i with
  | zero =>
    rw [hp.zero, labelLoad_def, labelPart_id, ncard_edgeCut_singleton, ncard_singleton, pow_zero,
      one_mul]
    gcongr
    exact hΔ i i.property
  | succ t ih =>
    obtain ⟨f, hf, h⟩ := hp.succ t ht
    rw [h, pow_succ', mul_assoc]
    exact hf.labelLoad_comp_le_mul (ih (Nat.le_of_succ_le ht)) i

/-- In a multigraph of degree at most `Δ`, the parts of a merging sequence of length `R` have at
most `(C + 1) ^ R * (Q * Δ + 1)` vertices. -/
theorem ncard_labelPart_le [Finite V(G)] [Finite E(G)] (hp : G.IsMergingSequence C Q R p)
    (hΔ : ∀ x ∈ V(G), G.nonloopIncidenceCount x ≤ Δ) (i : V(G)) :
    (labelPart (p R) i).ncard ≤ (C + 1) ^ R * (Q * Δ + 1) :=
  (ncard_labelPart_le_labelLoad Q _ i).trans (hp.labelLoad_le hΔ le_rfl i)

/-- **Iterated merging.** Let `G` be a `(c, k)`-minor-sparse multigraph with `n` vertices and
degrees at most `Δ`, and let `C > 2 c`. After `R` merging rounds from the partition into
singletons, `Q` times the number of cut edges is at most `(1 - (C - 2 c) / C²) ^ R` times its
initial value, `Q` times the number of non-loop edges, plus `c (n + K k) / (C - 2 c)`, where
`K = (C + 1) ^ R * (Q Δ + 1)`. -/
theorem mul_ncard_labelCut_le [Finite V(G)] [Finite E(G)] (hp : G.IsMergingSequence C Q R p)
    (hΔ : ∀ x ∈ V(G), G.nonloopIncidenceCount x ≤ Δ) (hG : G.IsMinorSparse c k) (hc : 0 ≤ c)
    (hC : 2 * c < C) :
    (Q * (G.labelCut (p R)).ncard : ℝ) ≤
      (1 - (C - 2 * c) / C ^ 2) ^ R * (Q * (G.labelCut id).ncard) +
        c * (V(G).ncard + ((C + 1) ^ R * (Q * Δ + 1) : ℕ) * k) / (C - 2 * c) := by
  set K : ℕ := (C + 1) ^ R * (Q * Δ + 1)
  set r : ℝ := 1 - (C - 2 * c) / C ^ 2 with hr
  set b : ℝ := c * (V(G).ncard + K * k) with hb
  have hC0 : (0 : ℝ) < C := by linarith
  have hC1 : (1 : ℝ) ≤ C := Nat.one_le_cast.mpr (Nat.cast_pos.mp hC0)
  have hd : (0 : ℝ) < C - 2 * c := by linarith
  have hr' : (C : ℝ) ^ 2 * r = C ^ 2 - C + 2 * c := by rw [hr]; field_simp; ring
  have hr0 : 0 ≤ r := nonneg_of_mul_nonneg_right (a := (C : ℝ) ^ 2)
    (by rw [hr']; nlinarith) (by positivity)
  suffices h : ∀ t ≤ R, (Q * (G.labelCut (p t)).ncard : ℝ) ≤
      r ^ t * (Q * (G.labelCut id).ncard) + b / (C - 2 * c) by exact h R le_rfl
  intro t ht
  have hK : ∀ t ≤ R, ∀ i, G.labelLoad Q (p t) i ≤ K := fun t ht i ↦
    (hp.labelLoad_le hΔ ht i).trans <|
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right C.succ_pos ht)
  have hk : 0 ≤ b := by
    have hck : 0 ≤ c * k := hG.mul_nonneg
    have hcn : 0 ≤ c * V(G).ncard := by positivity
    have hKk : 0 ≤ K * (c * k) := by positivity
    linarith
  induction t with
  | zero => simpa [hp.zero] using div_nonneg hk hd.le
  | succ t ih =>
    obtain ⟨f, hf, h⟩ := hp.succ t ht
    have ht' : t ≤ R := Nat.le_of_succ_le ht
    have hstep := hf.sq_mul_ncard_labelCut_comp_le (hK t ht')
      (hG.isSparseLabelling (hp.isConnectedLabelling ht'))
    rw [← h, ← hr', ← hb] at hstep
    have hfix : (C : ℝ) ^ 2 * (b / (C - 2 * c)) = C ^ 2 * r * (b / (C - 2 * c)) + b := by
      rw [hr']; field_simp; ring
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < C ^ 2)
    calc (C : ℝ) ^ 2 * (Q * (G.labelCut (p (t + 1))).ncard)
        ≤ C ^ 2 * r * (Q * (G.labelCut (p t)).ncard) + b := hstep
      _ ≤ C ^ 2 * r * (r ^ t * (Q * (G.labelCut id).ncard) + b / (C - 2 * c)) + b := by
          gcongr
          exact ih ht'
      _ = C ^ 2 * (r ^ (t + 1) * (Q * (G.labelCut id).ncard) + b / (C - 2 * c)) := by
          rw [mul_add ((C : ℝ) ^ 2), hfix]; ring

end IsMergingSequence

/-- The decay of the number of cut edges over the rounds of the partition theorem. -/
private theorem one_sub_pow_mul_le {c m : ℕ} (hc : c ≠ 0) :
    (1 - 1 / (8 * c) : ℝ) ^ (8 * c * Nat.clog 2 m) * m ≤ 1 := by
  have hc' : (0 : ℝ) < 8 * c := by positivity
  have h1 : (1 : ℝ) ≤ 8 * c := by exact_mod_cast (by omega : 1 ≤ 8 * c)
  have h0 : (0 : ℝ) ≤ 1 - 1 / (8 * c) := by
    rw [sub_nonneg, div_le_one hc']
    exact h1
  have hhalf : (1 - 1 / (8 * c) : ℝ) ^ (8 * c) ≤ 1 / 2 := by
    refine (pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg _) _).trans ?_
    rw [← Real.exp_natCast_mul]
    push_cast
    rw [mul_neg, mul_one_div_cancel hc'.ne']
    exact Real.exp_neg_one_lt_half.le
  have hm : (m : ℝ) ≤ 2 ^ Nat.clog 2 m := by exact_mod_cast Nat.le_pow_clog one_lt_two m
  calc (1 - 1 / (8 * c) : ℝ) ^ (8 * c * Nat.clog 2 m) * m
      ≤ (1 / 2) ^ Nat.clog 2 m * 2 ^ Nat.clog 2 m := by
        rw [pow_mul]
        gcongr
    _ = 1 := by rw [← mul_pow]; norm_num

/-- The partition theorem for labellings of the vertices by vertices. -/
private theorem exists_connected_partition_labelling [Finite V(G)] [Finite E(G)] (c a : ℕ)
    (hΔ : ∀ x ∈ V(G), G.nonloopIncidenceCount x ≤ Δ) :
    ∃ p : V(G) → V(G), G.IsConnectedLabelling p ∧
      (∀ i, (labelPart p i).ncard ≤ (4 * c + 1) ^ (8 * c * Nat.clog 2 (a * Δ)) * (a * Δ + 1)) ∧
      ∀ k : ℝ, 0 ≤ k → G.IsMinorSparse c k → (a : ℝ) * (G.labelCut p).ncard ≤
        V(G).ncard +
          ((4 * c + 1) ^ (8 * c * Nat.clog 2 (a * Δ)) * (a * Δ + 1) : ℕ) * k / 2 := by
  obtain ⟨p, hp⟩ := exists_isMergingSequence (G := G) (4 * c) a (8 * c * Nat.clog 2 (a * Δ))
  refine ⟨p _, hp.isConnectedLabelling le_rfl, hp.ncard_labelPart_le hΔ, fun k hk hG ↦ ?_⟩
  obtain rfl | hc := eq_or_ne c 0
  · -- Without quotient edges the partition into singletons cuts nothing.
    have hcut : G.labelCut (id : V(G) → V(G)) = ∅ := by
      have := Fintype.ofFinite V(G)
      have hs := isSparseLabelling_iff.mp (hG.isSparseLabelling isConnectedLabelling_id) Finset.univ
      rw [Nat.cast_zero, zero_mul, ← Nat.cast_zero, Nat.cast_le, Nat.le_zero,
        ncard_eq_zero (toFinite _)] at hs
      refine eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
      obtain ⟨x, y, hxy, hne⟩ := mem_labelCut.mp he
      have hmem : s(x, y) ∈ (G.toSimpleGraph.map id).edgeSet := (SimpleGraph.map_adj' _ _ _ _).mpr
        ⟨hne, x, y, hxy.toSimpleGraph_adj fun h ↦ hne (Subtype.ext h), rfl, rfl⟩
      exact hs.subset ⟨hmem, by simp⟩
    simp only [mul_zero, zero_mul, hp.zero, hcut, ncard_empty, Nat.cast_zero]
    positivity
  have hcR : (0 : ℝ) < c := by positivity
  have h := hp.mul_ncard_labelCut_le hΔ hG c.cast_nonneg (by push_cast; linarith)
  set K : ℕ := (4 * c + 1) ^ (8 * c * Nat.clog 2 (a * Δ)) * (a * Δ + 1)
  have hrate : (1 - (((4 * c : ℕ) : ℝ) - 2 * c) / ((4 * c : ℕ) : ℝ) ^ 2 : ℝ) = 1 - 1 / (8 * c) := by
    push_cast; field_simp; ring
  have herr : (c * (V(G).ncard + K * k) / (((4 * c : ℕ) : ℝ) - 2 * c) : ℝ) =
      (V(G).ncard + K * k) / 2 := by
    push_cast; field_simp; ring
  rw [hrate, herr] at h
  have hdeg : (2 * (a * (G.labelCut id).ncard) : ℝ) ≤ (a * Δ : ℕ) * V(G).ncard := by
    exact_mod_cast (by nlinarith [two_mul_ncard_labelCut_id_le hΔ] :
      2 * (a * (G.labelCut id).ncard) ≤ a * Δ * V(G).ncard)
  have hdecay := one_sub_pow_mul_le (m := a * Δ) hc
  have h0 : (0 : ℝ) ≤ (1 - 1 / (8 * c) : ℝ) ^ (8 * c * Nat.clog 2 (a * Δ)) := by
    refine pow_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr ?_)) _
    exact_mod_cast (by omega : 1 ≤ 8 * c)
  have h1 := mul_le_mul_of_nonneg_left hdeg h0
  have h2 := mul_le_mul_of_nonneg_right hdecay (Nat.cast_nonneg' (α := ℝ) V(G).ncard)
  linarith

/-- **The partition theorem.** Let `c`, `a` and `Δ` be natural numbers and
`K = (4 c + 1) ^ R * (a Δ + 1)`, where `R = 8 c b` for the least `b` with `a Δ ≤ 2 ^ b`. Every
finite multigraph with `n` vertices and all degrees at most `Δ`, counting non-loop edges with
multiplicity, has a labelling of its vertices whose nonempty parts are connected and have at most
`K` vertices, and such that `a` times the number of edges between different parts is at most
`n + K k / 2` for every real `k ≥ 0` for which the multigraph is `(c, k)`-minor-sparse. The
labelling does not depend on `k`. -/
theorem exists_connected_partition [Finite V(G)] [Finite E(G)] (c a : ℕ)
    (hΔ : ∀ x ∈ V(G), G.nonloopIncidenceCount x ≤ Δ) :
    let K := (4 * c + 1) ^ (8 * c * Nat.clog 2 (a * Δ)) * (a * Δ + 1)
    ∃ p : V → ℕ,
      (∀ i, {x | x ∈ V(G) ∧ p x = i}.Nonempty → (G.induce {x | x ∈ V(G) ∧ p x = i}).Connected) ∧
      (∀ i, {x | x ∈ V(G) ∧ p x = i}.ncard ≤ K) ∧
      ∀ k : ℝ, 0 ≤ k → G.IsMinorSparse c k →
        (a : ℝ) * {e | ∃ x y, G.IsLink e x y ∧ p x ≠ p y}.ncard ≤ V(G).ncard + K * k / 2 := by
  classical
  intro K
  obtain ⟨p, hp, hK, hcut⟩ := exists_connected_partition_labelling (G := G) c a hΔ
  -- Number the labels.
  set g : V(G) ≃ Fin (Nat.card V(G)) := Finite.equivFin V(G)
  set q : V → ℕ := fun x ↦ if hx : x ∈ V(G) then g (p ⟨x, hx⟩) else 0
  have hq : ∀ x : V(G), q x = g (p x) := fun x ↦ dite_eq_left x.property
  have hpart : ∀ y : V(G), {x | x ∈ V(G) ∧ q x = g (p y)} = labelPart p (p y) := fun y ↦ by
    ext x
    refine ⟨fun ⟨hx, h⟩ ↦ mem_labelPart.mpr ⟨hx, ?_⟩, fun hx ↦ ?_⟩
    · exact g.injective (Fin.val_injective ((hq ⟨x, hx⟩).symm.trans h))
    · obtain ⟨hx, h⟩ := mem_labelPart.mp hx
      exact ⟨hx, (hq ⟨x, hx⟩).trans (by rw [h])⟩
  refine ⟨q, fun i hi ↦ ?_, fun i ↦ ?_, fun k hk hG ↦ ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hi
    rw [hq ⟨y, hy⟩, hpart]
    exact isConnectedLabelling_iff.mp hp _ ⟨y, mem_labelPart.mpr ⟨hy, rfl⟩⟩
  · obtain h | ⟨y, hy, rfl⟩ := {x | x ∈ V(G) ∧ q x = i}.eq_empty_or_nonempty
    · simp [h]
    · rw [hq ⟨y, hy⟩, hpart]
      exact hK _
  · convert hcut k hk hG using 4
    ext e
    refine ⟨fun ⟨x, y, hxy, hne⟩ ↦ mem_labelCut.mpr ⟨⟨x, hxy.left_mem⟩, ⟨y, hxy.right_mem⟩, hxy,
      fun h ↦ hne ?_⟩, fun h ↦ ?_⟩
    · rw [hq ⟨x, hxy.left_mem⟩, hq ⟨y, hxy.right_mem⟩, h]
    · obtain ⟨x, y, hxy, hne⟩ := mem_labelCut.mp h
      refine ⟨x, y, hxy, fun h ↦ hne (g.injective (Fin.val_injective ?_))⟩
      rw [← hq, ← hq, h]

end Graph
