/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Basic.NNReal.Basic

/-!
# Weighted GCD graphs

A bipartite graph on positive integers records exact information about the prime
factors of the gcd along each edge. Only the vertex sets are required to be finite.
A subgraph may extend the recorded prime set while retaining the old valuations.

## References

* D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*,
  Definitions 6.1, 6.2, 6.4 and 6.6 and Lemma 6.7.
* PaperLib, `BipartiteGCDGraph` and `isSubgraph`. Here the recorded prime set may be
  infinite. Its valuations prescribe the gcd exponent on every edge and both endpoint
  exponents when they differ.
-/

public section

open Finset
open scoped NNReal

namespace TauCeti

/-- A weighted GCD graph. On recorded primes with different exponents the endpoint
valuations are fixed. Equal exponents allow extra divisibility at one end of an edge. -/
structure GCDGraph where
  /-- Weight of each integer, with no global summability requirement. -/
  μ : ℕ → ℝ≥0
  /-- Left vertices. -/
  V : Finset ℕ
  /-- Right vertices. -/
  W : Finset ℕ
  /-- Edges as ordered pairs. -/
  E : Finset (ℕ × ℕ)
  /-- Recorded primes, possibly infinitely many. -/
  P : Set ℕ
  /-- Lower bound on the left valuation. -/
  fOn : P → ℕ
  /-- Lower bound on the right valuation. -/
  gOn : P → ℕ
  posV : ∀ v ∈ V, 0 < v
  posW : ∀ w ∈ W, 0 < w
  edges : E ⊆ V ×ˢ W
  prime : ∀ p ∈ P, Nat.Prime p
  dvdV : ∀ p (hp : p ∈ P), ∀ v ∈ V, p ^ fOn ⟨p, hp⟩ ∣ v
  dvdW : ∀ p (hp : p ∈ P), ∀ w ∈ W, p ^ gOn ⟨p, hp⟩ ∣ w
  factorization_gcd_eq_min : ∀ p (hp : p ∈ P), ∀ e ∈ E,
    (e.1.gcd e.2).factorization p = min (fOn ⟨p, hp⟩) (gOn ⟨p, hp⟩)
  exactV : ∀ p (hp : p ∈ P), fOn ⟨p, hp⟩ ≠ gOn ⟨p, hp⟩ → ∀ v ∈ V,
    v.factorization p = fOn ⟨p, hp⟩
  exactW : ∀ p (hp : p ∈ P), fOn ⟨p, hp⟩ ≠ gOn ⟨p, hp⟩ → ∀ w ∈ W,
    w.factorization p = gOn ⟨p, hp⟩

namespace GCDGraph

variable (G : GCDGraph)

/-- The left recorded exponent, extended by zero off the recorded primes. -/
noncomputable def f : ℕ → ℕ := Function.extend Subtype.val G.fOn (fun _ ↦ 0)

/-- The right recorded exponent, extended by zero off the recorded primes. -/
noncomputable def g : ℕ → ℕ := Function.extend Subtype.val G.gOn (fun _ ↦ 0)

@[simp] theorem f_of_mem {p : ℕ} (hp : p ∈ G.P) : G.f p = G.fOn ⟨p, hp⟩ :=
  Subtype.val_injective.extend_apply G.fOn (fun _ ↦ 0) ⟨p, hp⟩

@[simp] theorem g_of_mem {p : ℕ} (hp : p ∈ G.P) : G.g p = G.gOn ⟨p, hp⟩ :=
  Subtype.val_injective.extend_apply G.gOn (fun _ ↦ 0) ⟨p, hp⟩

@[simp] theorem f_of_notMem {p : ℕ} (hp : p ∉ G.P) : G.f p = 0 := by
  apply Function.extend_apply' (f := Subtype.val) G.fOn (fun _ ↦ 0) p
  rintro ⟨a, ha⟩
  exact hp (ha ▸ a.property)

@[simp] theorem g_of_notMem {p : ℕ} (hp : p ∉ G.P) : G.g p = 0 := by
  apply Function.extend_apply' (f := Subtype.val) G.gOn (fun _ ↦ 0) p
  rintro ⟨a, ha⟩
  exact hp (ha ▸ a.property)

/-- Once the weights, shores, edge set and recorded prime set agree, the exponents
need only agree on that prime set to establish graph equality. -/
@[ext (iff := false)] theorem ext {G H : GCDGraph} (hμ : G.μ = H.μ) (hV : G.V = H.V)
    (hW : G.W = H.W) (hE : G.E = H.E) (hP : G.P = H.P)
    (hf : Set.EqOn G.f H.f G.P) (hg : Set.EqOn G.g H.g G.P) : G = H := by
  cases G with
  | mk μ V W E P f₁ g₁ _ _ _ _ _ _ _ _ _ =>
    cases H with
    | mk μ' V' W' E' P' f₂ g₂ _ _ _ _ _ _ _ _ _ =>
      dsimp only at hμ hV hW hE hP
      subst μ'; subst V'; subst W'; subst E'; subst P'
      have h₁ : f₁ = f₂ := funext fun p ↦ by
        simpa only [f_of_mem, p.property] using hf p.property
      have h₂ : g₁ = g₂ := funext fun p ↦ by
        simpa only [g_of_mem, p.property] using hg p.property
      cases h₁
      cases h₂
      rfl

/-- The weight of a finite set of vertices on either side. -/
noncomputable def vertexMeasure (s : Finset ℕ) : ℝ := ∑ v ∈ s, (G.μ v : ℝ)

/-- The product weight of the edges. -/
noncomputable def edgeMeasure (s : Finset (ℕ × ℕ)) : ℝ := ∑ e ∈ s, (G.μ e.1 : ℝ) * (G.μ e.2 : ℝ)

/-- Positive edge measure, allowing individual zero weights. -/
def IsNontrivial : Prop := 0 < G.edgeMeasure G.E

/-- Weighted edge density, zero when either shore has zero measure. -/
noncomputable def edgeDensity : ℝ :=
  G.edgeMeasure G.E / (G.vertexMeasure G.V * G.vertexMeasure G.W)

theorem vertexMeasure_def (s : Finset ℕ) : G.vertexMeasure s = ∑ v ∈ s, (G.μ v : ℝ) := (rfl)

theorem edgeMeasure_def (s : Finset (ℕ × ℕ)) :
    G.edgeMeasure s = ∑ e ∈ s, (G.μ e.1 : ℝ) * (G.μ e.2 : ℝ) := (rfl)

theorem edgeDensity_def :
    G.edgeDensity = G.edgeMeasure G.E / (G.vertexMeasure G.V * G.vertexMeasure G.W) := (rfl)

theorem isNontrivial_iff_edgeMeasure_pos : G.IsNontrivial ↔ 0 < G.edgeMeasure G.E := Iff.rfl

@[simp] theorem vertexMeasure_empty : G.vertexMeasure ∅ = 0 := by simp [vertexMeasure_def]

@[simp] theorem edgeMeasure_empty : G.edgeMeasure ∅ = 0 := by simp [edgeMeasure_def]

theorem vertexMeasure_mono {s t : Finset ℕ} (h : s ⊆ t) : G.vertexMeasure s ≤ G.vertexMeasure t :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ NNReal.coe_nonneg _

theorem edgeMeasure_mono {s t : Finset (ℕ × ℕ)} (h : s ⊆ t) : G.edgeMeasure s ≤ G.edgeMeasure t :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦
    mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)

/-- Right neighbours of a left vertex. -/
def nbhdV (v : ℕ) : Finset ℕ := G.W.filter fun w ↦ (v, w) ∈ G.E

/-- Left neighbours of a right vertex. -/
def nbhdW (w : ℕ) : Finset ℕ := G.V.filter fun v ↦ (v, w) ∈ G.E

/-- Unrecorded prime factors of gcds occurring along edges. -/
noncomputable def R : Finset ℕ := by
  classical
  exact (G.E.biUnion fun e ↦ (e.1.gcd e.2).primeFactors).filter fun p ↦ p ∉ G.P

/-- Left vertices with `Nat.factorization` equal to `k` at `p`. For nonprime `p`,
this is the whole left shore when `k = 0` and empty otherwise. -/
def Vpow (p k : ℕ) : Finset ℕ := G.V.filter fun v ↦ v.factorization p = k

/-- Right vertices with `Nat.factorization` equal to `k` at `p`. For nonprime `p`,
this is the whole right shore when `k = 0` and empty otherwise. -/
def Wpow (p k : ℕ) : Finset ℕ := G.W.filter fun w ↦ w.factorization p = k

/-- Residual primes with a common valuation class whose mass fraction on each shore
is at least `1 - 10 ^ 40 / p`. On a shore of zero total mass, the fraction is zero. -/
noncomputable def RSharp : Finset ℕ := by
  classical
  exact G.R.filter fun p ↦ ∃ k : ℕ,
    1 - 10 ^ 40 / (p : ℝ) ≤ G.vertexMeasure (G.Vpow p k) / G.vertexMeasure G.V ∧
    1 - 10 ^ 40 / (p : ℝ) ≤ G.vertexMeasure (G.Wpow p k) / G.vertexMeasure G.W

/-- The residual primes in the finset difference `R \\ RSharp`. -/
noncomputable def RFlat : Finset ℕ := G.R \ G.RSharp

@[simp] theorem mem_nbhdV {v w : ℕ} : w ∈ G.nbhdV v ↔ w ∈ G.W ∧ (v, w) ∈ G.E :=
  mem_filter

@[simp] theorem mem_nbhdW {v w : ℕ} : v ∈ G.nbhdW w ↔ v ∈ G.V ∧ (v, w) ∈ G.E :=
  mem_filter

@[simp] theorem mem_Vpow {p k v : ℕ} : v ∈ G.Vpow p k ↔ v ∈ G.V ∧ v.factorization p = k :=
  mem_filter

@[simp] theorem mem_Wpow {p k w : ℕ} : w ∈ G.Wpow p k ↔ w ∈ G.W ∧ w.factorization p = k :=
  mem_filter

@[grind =] theorem mem_RSharp {p : ℕ} : p ∈ G.RSharp ↔ p ∈ G.R ∧ ∃ k : ℕ,
    1 - 10 ^ 40 / (p : ℝ) ≤ G.vertexMeasure (G.Vpow p k) / G.vertexMeasure G.V ∧
    1 - 10 ^ 40 / (p : ℝ) ≤ G.vertexMeasure (G.Wpow p k) / G.vertexMeasure G.W := by
  classical
  exact mem_filter

@[simp] theorem mem_RFlat {p : ℕ} : p ∈ G.RFlat ↔ p ∈ G.R ∧ p ∉ G.RSharp := mem_sdiff

/-- A GCD subgraph keeps the weights, takes subsets of both shores and the edges, and
extends the recorded prime set while preserving both exponents at every parent prime. -/
structure IsSubgraph (H G : GCDGraph) : Prop where
  weights : H.μ = G.μ
  left : H.V ⊆ G.V
  right : H.W ⊆ G.W
  edges : H.E ⊆ G.E
  primes : G.P ⊆ H.P
  f_eqOn : Set.EqOn H.f G.f G.P
  g_eqOn : Set.EqOn H.g G.g G.P

/-- Every graph is a subgraph of itself. -/
@[refl] theorem IsSubgraph.refl : G.IsSubgraph G :=
  ⟨rfl, Subset.rfl, Subset.rfl, Subset.rfl, Set.Subset.rfl, Set.eqOn_refl _ _, Set.eqOn_refl _ _⟩

variable {G} {H F : GCDGraph}

/-- A fixed vertex set has the same measure in a subgraph and its parent. -/
theorem IsSubgraph.vertexMeasure_eq (h : H.IsSubgraph G) (s : Finset ℕ) :
    H.vertexMeasure s = G.vertexMeasure s := by
  simp only [vertexMeasure_def, h.weights]

/-- A fixed edge set has the same measure in a subgraph and its parent. -/
theorem IsSubgraph.edgeMeasure_eq (h : H.IsSubgraph G) (s : Finset (ℕ × ℕ)) :
    H.edgeMeasure s = G.edgeMeasure s := by
  simp only [edgeMeasure_def, h.weights]

/-- Subgraph inclusions compose, including their valuation data. -/
theorem IsSubgraph.trans (h : F.IsSubgraph H) (h' : H.IsSubgraph G) : F.IsSubgraph G :=
  ⟨h.weights.trans h'.weights, h.left.trans h'.left, h.right.trans h'.right,
    h.edges.trans h'.edges, h'.primes.trans h.primes,
    (Set.EqOn.mono h'.primes h.f_eqOn).trans h'.f_eqOn,
    (Set.EqOn.mono h'.primes h.g_eqOn).trans h'.g_eqOn⟩

/-- Membership in the residual set is witnessed by an actual edge. -/
@[grind =] theorem mem_R {p : ℕ} : p ∈ G.R ↔
    p ∉ G.P ∧ ∃ e ∈ G.E, p ∈ (e.1.gcd e.2).primeFactors := by
  simp only [R, mem_filter, mem_biUnion, and_comm]

/-- Passing to a subgraph cannot create a residual prime. -/
theorem R_subset_of_isSubgraph (h : H.IsSubgraph G) : H.R ⊆ G.R := by
  intro p hp
  obtain ⟨hn, e, he, hd⟩ := mem_R.mp hp
  exact mem_R.mpr ⟨fun h' ↦ hn (h.primes h'), e, h.edges he, hd⟩

variable (G)

/-- At a recorded prime the next power cannot divide the edge gcd. -/
theorem pow_min_add_one_not_dvd_gcd {p : ℕ} (hp : p ∈ G.P) {e : ℕ × ℕ} (he : e ∈ G.E) :
    ¬ p ^ (min (G.f p) (G.g p) + 1) ∣ e.1.gcd e.2 := by
  obtain ⟨hv, _⟩ := mem_product.mp (G.edges he)
  simpa only [G.factorization_gcd_eq_min p hp e he, G.f_of_mem hp, G.g_of_mem hp] using
    Nat.pow_succ_factorization_not_dvd
      (Nat.gcd_pos_of_pos_left e.2 (G.posV _ hv)).ne' (G.prime p hp)

/-- Vertex measures are nonnegative. -/
theorem vertexMeasure_nonneg (s : Finset ℕ) : 0 ≤ G.vertexMeasure s :=
  sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _

/-- Edge measure is nonnegative. -/
theorem edgeMeasure_nonneg (s : Finset (ℕ × ℕ)) : 0 ≤ G.edgeMeasure s :=
  sum_nonneg fun _ _ ↦ mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)

/-- Failure of nontriviality means the edge set has zero total weight. -/
theorem edgeMeasure_eq_zero_of_not_isNontrivial (h : ¬ G.IsNontrivial) : G.edgeMeasure G.E = 0 :=
  le_antisymm (not_lt.mp (fun hp ↦ h (G.isNontrivial_iff_edgeMeasure_pos.mpr hp)))
    (G.edgeMeasure_nonneg G.E)

/-- The complete bipartite graph has maximal edge weight. -/
theorem edgeMeasure_le {s : Finset (ℕ × ℕ)} {U T : Finset ℕ} (h : s ⊆ U ×ˢ T) :
    G.edgeMeasure s ≤ G.vertexMeasure U * G.vertexMeasure T := by
  calc
    _ ≤ G.edgeMeasure (U ×ˢ T) := G.edgeMeasure_mono h
    _ = _ := by simp only [edgeMeasure_def, vertexMeasure_def, sum_product, sum_mul_sum]

/-- Positive edge weight forces both vertex measures to be positive. -/
theorem vertexMeasure_pos_of_isNontrivial (h : G.IsNontrivial) :
    0 < G.vertexMeasure G.V ∧ 0 < G.vertexMeasure G.W := by
  have he := (G.isNontrivial_iff_edgeMeasure_pos.mp h).trans_le (G.edgeMeasure_le G.edges)
  exact ⟨pos_of_mul_pos_left he (G.vertexMeasure_nonneg _),
    pos_of_mul_pos_right he (G.vertexMeasure_nonneg _)⟩

/-- The density of a weighted GCD graph is at most one. -/
theorem edgeDensity_le_one : G.edgeDensity ≤ 1 := by
  rw [edgeDensity_def]
  exact div_le_one_of_le₀ (G.edgeMeasure_le G.edges)
    (mul_nonneg (G.vertexMeasure_nonneg _) (G.vertexMeasure_nonneg _))

/-- The valuation classes partition the total mass of the left shore. -/
theorem sum_vertexMeasure_Vpow (p : ℕ) :
    ∑ k ∈ G.V.image (fun v ↦ v.factorization p), G.vertexMeasure (G.Vpow p k) =
      G.vertexMeasure G.V :=
  Finset.sum_fiberwise_of_maps_to (s := G.V) (g := fun v ↦ v.factorization p)
    (fun _ hv ↦ Finset.mem_image_of_mem (fun v : ℕ ↦ v.factorization p) hv)
    (fun v ↦ (G.μ v : ℝ))

/-- The valuation classes partition the total mass of the right shore. -/
theorem sum_vertexMeasure_Wpow (p : ℕ) :
    ∑ l ∈ G.W.image (fun w ↦ w.factorization p), G.vertexMeasure (G.Wpow p l) =
      G.vertexMeasure G.W :=
  Finset.sum_fiberwise_of_maps_to (s := G.W) (g := fun w ↦ w.factorization p)
    (fun _ hw ↦ Finset.mem_image_of_mem (fun w : ℕ ↦ w.factorization p) hw)
    (fun w ↦ (G.μ w : ℝ))

/-- Splitting both shores by their valuations partitions the edge mass, including
pairs of occupied shore classes with no edge between them. -/
theorem sum_edgeMeasure_inter_Vpow_product_Wpow (p : ℕ) :
    ∑ k ∈ G.V.image (fun v ↦ v.factorization p),
      ∑ l ∈ G.W.image (fun w ↦ w.factorization p),
        G.edgeMeasure (G.E ∩ G.Vpow p k ×ˢ G.Wpow p l) = G.edgeMeasure G.E := by
  classical
  let val (e : ℕ × ℕ) := (e.1.factorization p, e.2.factorization p)
  let classes := G.V.image (fun v ↦ v.factorization p) ×ˢ G.W.image (fun w ↦ w.factorization p)
  have hmap (e : ℕ × ℕ) (he : e ∈ G.E) : val e ∈ classes := by
    obtain ⟨hv, hw⟩ := Finset.mem_product.mp (G.edges he)
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hv, Finset.mem_image_of_mem _ hw⟩
  have hf (kl : ℕ × ℕ) : G.E ∩ G.Vpow p kl.1 ×ˢ G.Wpow p kl.2 =
      G.E.filter (fun e ↦ val e = kl) := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_product, mem_Vpow, mem_Wpow, Finset.mem_filter]
    constructor
    · rintro ⟨he, ⟨_, hk⟩, _, hl⟩
      exact ⟨he, Prod.ext hk hl⟩
    · rintro ⟨he, hkl⟩
      obtain ⟨hv, hw⟩ := Finset.mem_product.mp (G.edges he)
      exact ⟨he, ⟨hv, congrArg Prod.fst hkl⟩, hw, congrArg Prod.snd hkl⟩
  rw [← Finset.sum_product']
  change (∑ kl ∈ classes, G.edgeMeasure (G.E ∩ G.Vpow p kl.1 ×ˢ G.Wpow p kl.2)) = _
  simp_rw [hf]
  exact Finset.sum_fiberwise_of_maps_to hmap (fun e ↦ (G.μ e.1 : ℝ) * (G.μ e.2 : ℝ))

end GCDGraph
end TauCeti
