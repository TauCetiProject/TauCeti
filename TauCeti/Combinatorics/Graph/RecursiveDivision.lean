/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Combinatorics.Graph.FlapWeight
import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Combinatorics.SetFamily.Laminar

/-!
# Recursive division of multigraphs by vertex separators

A balanced vertex separator splits a multigraph into components of at most half the weight. This
file iterates separators inside the components they leave, until every component has weight at most
a given number `a`. Suppose that the heavy connected induced subgraphs on `s` vertices have balanced
separators of at most `β * √s + γ` vertices. The components that are split form a laminar family
whose weights halve, so the separators have at most
`(2 + √2) * β * √(n * W / a) + 2 * γ * W / a` vertices in total, where `n` is the number of vertices
and `W` the total weight.

The hypotheses concern only the induced subgraphs of one multigraph. They hold for every member of a
class of multigraphs that is closed under induced subgraphs and whose members have such separators.

## Main results

* `Graph.exists_flapsWeighAtMost_of_forall_connected`: division into components of weight at most
  `a`.
* `Graph.exists_flapsWeighAtMost_mul_totalWeight`: division into components of weight at most `ε`
  times the total, by at most `(2 + √2) * β * √(n / ε) + 2 * γ / ε` vertices.
* `Graph.exists_flapsWeighAtMost_one`: division into components of at most `r` vertices, by at most
  `(2 + √2) * β * n / √r + 2 * γ * n / r` vertices.

## References

* N. Alon, P. Seymour and R. Thomas, *A separator theorem for nonplanar graphs*,
  J. Amer. Math. Soc. 3 (1990), 801-808, <https://doi.org/10.1090/S0894-0347-1990-1065053-0>,
  for the weighted form with an excluded minor, up to the constant.
-/

public section

open Set

namespace Graph

variable {V E : Type*} {G : Graph V E} {w : V → ℝ} {a β γ : ℝ}

/-- The components left in a finite set `S` of vertices by deleting `Y`, as a family of finite
sets. -/
private theorem exists_finset_components {S : Set V} (hS : S.Finite) (G : Graph V E) (Y : Set V) :
    ∃ 𝒟 : Finset (Finset V), (𝒟 : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ D ∈ 𝒟, (D : Set V) ⊆ S ∧ Disjoint Y D ∧ (G.induce D).Connected) ∧
      ∀ C ⊆ S, Disjoint Y C → (G.induce C).Connected → ∃ D ∈ 𝒟, C ⊆ D := by
  classical
  have : Finite V(G.induce S) := hS.to_subtype
  have hinj : Function.Injective (Subtype.val : V(G.induce S) → V) := Subtype.val_injective
  have hfin (C : Set V(G.induce S)) : (Subtype.val '' C).Finite := toFinite _
  have hconn {C : Set V} (hC : C ⊆ S) : (G.induce C).Connected ↔
      ((G.induce S).toSimpleGraph.induce (Subtype.val ⁻¹' C)).Connected := by
    rw [← G.induce_induce_of_subset hC]
    exact connected_iff_toSimpleGraph_connected.trans
      ((G.induce S).toSimpleGraphInduceIso C hC).connected_iff
  let 𝓕 : Set (Set V(G.induce S)) := {C | (G.induce S).toSimpleGraph.IsFlap (Subtype.val ⁻¹' Y) C}
  refine ⟨(toFinite 𝓕).toFinset.image fun C ↦ (hfin C).toFinset, ?_, ?_, ?_⟩
  · simp only [Finset.coe_image, Finite.coe_toFinset]
    rintro _ ⟨C, hC, rfl⟩ _ ⟨D, hD, rfl⟩ hne
    simp only [Function.onFun, id, Finite.disjoint_toFinset, disjoint_image_iff hinj]
    by_contra h
    exact hne (by rw [hC.eq_of_inter_nonempty hD (not_disjoint_iff_nonempty_inter.mp h)])
  · simp only [Finset.forall_mem_image, Finite.mem_toFinset, Finite.coe_toFinset]
    intro C hC
    have hCS : Subtype.val '' C ⊆ S := Subtype.coe_image_subset _ _
    refine ⟨hCS, ?_, (hconn hCS).mpr ?_⟩
    · rw [disjoint_right, forall_mem_image]
      exact fun v hv hvY ↦ disjoint_left.mp hC.disjoint hvY hv
    · rw [preimage_image_eq _ hinj]
      exact hC.connected
  · intro C hC hYC hCc
    obtain ⟨D, hD, hCD⟩ := SimpleGraph.exists_isFlap_superset ((hconn hC).mp hCc)
      (hYC.preimage Subtype.val)
    refine ⟨_, Finset.mem_image_of_mem _ ((toFinite 𝓕).mem_toFinset.mpr hD), fun v hv ↦ ?_⟩
    rw [Finite.coe_toFinset]
    exact ⟨⟨v, hC hv⟩, hCD hv, rfl⟩

/-- `X` divides the set `S` of vertices: it consists of vertices in `S`, and every connected subset
of `S` avoiding `X` has weight at most `a`. -/
private def Divides (G : Graph V E) (w : V → ℝ) (a : ℝ) (S X : Set V) : Prop :=
  X ⊆ S ∧ ∀ C ⊆ S, Disjoint X C → (G.induce C).Connected → ∑ᶠ v ∈ C, w v ≤ a

private theorem divides_self (S : Set V) : G.Divides w a S S :=
  ⟨subset_rfl, fun _ hC hSC hconn ↦ absurd (hSC.eq_bot_of_ge hC) hconn.nonempty.ne_empty⟩

/-- The least number of vertices that divide `S`. -/
private noncomputable def divisionCost (G : Graph V E) (w : V → ℝ) (a : ℝ) (S : Set V) : ℕ :=
  sInf (ncard '' {X | G.Divides w a S X})

private theorem exists_ncard_eq_divisionCost (G : Graph V E) (w : V → ℝ) (a : ℝ) (S : Set V) :
    ∃ X, G.Divides w a S X ∧ X.ncard = G.divisionCost w a S :=
  Nat.sInf_mem (s := ncard '' {X | G.Divides w a S X}) ⟨_, S, divides_self S, rfl⟩

private theorem Divides.divisionCost_le {S X : Set V} (h : G.Divides w a S X) :
    G.divisionCost w a S ≤ X.ncard :=
  Nat.sInf_le ⟨X, h, rfl⟩

/-- Deleting `Y` from `S` and then dividing the components that are left divides `S`. -/
private theorem divisionCost_le_ncard_add_sum {S Y : Set V} (hY : Y ⊆ S)
    {𝒟 : Finset (Finset V)} (h𝒟 : ∀ D ∈ 𝒟, (D : Set V) ⊆ S)
    (hcover : ∀ C ⊆ S, Disjoint Y C → (G.induce C).Connected → ∃ D ∈ 𝒟, C ⊆ D) :
    G.divisionCost w a S ≤ Y.ncard + ∑ D ∈ 𝒟, G.divisionCost w a D := by
  choose X hX hcard using fun D : Finset V ↦ G.exists_ncard_eq_divisionCost w a D
  have h : G.Divides w a S (Y ∪ ⋃ D ∈ 𝒟, X D) := by
    refine ⟨union_subset hY (iUnion₂_subset fun D hD ↦ (hX D).1.trans (h𝒟 D hD)),
      fun C hC hdisj hconn ↦ ?_⟩
    rw [disjoint_union_left] at hdisj
    obtain ⟨D, hD, hCD⟩ := hcover C hC hdisj.1 hconn
    exact (hX D).2 C hCD (hdisj.2.mono_left (subset_biUnion_of_mem (u := X) hD)) hconn
  calc _ ≤ _ := h.divisionCost_le
    _ ≤ Y.ncard + (⋃ D ∈ 𝒟, X D).ncard := ncard_union_le _ _
    _ ≤ Y.ncard + ∑ D ∈ 𝒟, (X D).ncard := by gcongr; exact 𝒟.set_ncard_biUnion_le X
    _ = _ := by simp only [hcard]

/-- The splitting inequalities for `divisionCost`. A set of vertices is split into its components if
it is disconnected, and into the components left by a balanced separator if it is connected and
heavy. -/
private theorem exists_split (S : Finset V) (hw : ∀ v ∈ S, 0 ≤ w v)
    (h : (G.induce S).Connected → a < (G.induce S).totalWeight w →
      ∃ X ⊆ (S : Set V), (X.ncard : ℝ) ≤ β * √(S : Set V).ncard + γ ∧
        (G.induce S).FlapsWeighAtMost w X ((G.induce S).totalWeight w / 2)) :
    ∃ 𝒟 : Finset (Finset V), (𝒟 : Set (Finset V)).PairwiseDisjoint id ∧
      ((∀ D ∈ 𝒟, D ⊂ S) ∧ (G.divisionCost w a S : ℝ) ≤ ∑ D ∈ 𝒟, (G.divisionCost w a D : ℝ) ∨
        a ≤ ∑ v ∈ S, w v ∧ (∀ D ∈ 𝒟, D ⊆ S ∧ 2 * ∑ v ∈ D, w v ≤ ∑ v ∈ S, w v) ∧
          (G.divisionCost w a S : ℝ) ≤
            β * √S.card + γ + ∑ D ∈ 𝒟, (G.divisionCost w a D : ℝ)) := by
  have hsum (T : Finset V) : ∑ᶠ v ∈ (T : Set V), w v = ∑ v ∈ T, w v := finsum_mem_coe_finset _ _
  have htotal : (G.induce S).totalWeight w = ∑ v ∈ S, w v := by
    rw [totalWeight_def, vertexSet_induce, hsum]
  by_cases hconn : (G.induce S).Connected
  · obtain hSa | hSa := le_or_gt (∑ v ∈ S, w v) a
    · -- A light set costs nothing.
      refine ⟨∅, by simp, .inl ⟨by simp, ?_⟩⟩
      have : G.Divides w a S ∅ := ⟨empty_subset _, fun C hC _ _ ↦
        (TauCeti.finsum_mem_le_finsum_mem_of_subset hC (toFinite _) fun v hv ↦ hw v hv.1).trans
          ((hsum S).trans_le hSa)⟩
      simpa using this.divisionCost_le
    · obtain ⟨Y, hYS, hYcard, hY⟩ := h hconn (htotal ▸ hSa)
      obtain ⟨𝒟, hdisj, h𝒟, hcover⟩ := exists_finset_components S.finite_toSet G Y
      have : Finite V(G.induce S) := S.finite_toSet.to_subtype
      rw [htotal, flapsWeighAtMost_iff_forall_connected fun v hv ↦ hw v hv] at hY
      refine ⟨𝒟, hdisj, .inr ⟨hSa.le, fun D hD ↦ ⟨(h𝒟 D hD).1, ?_⟩, ?_⟩⟩
      · have := hY D (h𝒟 D hD).1 (h𝒟 D hD).2.1
          (by rw [G.induce_induce_of_subset (h𝒟 D hD).1]; exact (h𝒟 D hD).2.2)
        rw [hsum] at this
        linarith
      · have := divisionCost_le_ncard_add_sum (w := w) (a := a) hYS (fun D hD ↦ (h𝒟 D hD).1) hcover
        rw [ncard_coe_finset] at hYcard
        have : (G.divisionCost w a S : ℝ) ≤ Y.ncard + ∑ D ∈ 𝒟, (G.divisionCost w a D : ℝ) := by
          exact_mod_cast this
        linarith
  · obtain ⟨𝒟, hdisj, h𝒟, hcover⟩ := exists_finset_components S.finite_toSet G ∅
    refine ⟨𝒟, hdisj, .inl ⟨fun D hD ↦ Finset.ssubset_iff_subset_ne.mpr ⟨(h𝒟 D hD).1, ?_⟩, ?_⟩⟩
    · rintro rfl
      exact hconn (h𝒟 _ hD).2.2
    · have := divisionCost_le_ncard_add_sum (w := w) (a := a) (empty_subset _)
        (fun D hD ↦ (h𝒟 D hD).1) hcover
      rw [ncard_empty, zero_add] at this
      exact_mod_cast this

/-- **Recursive division of a multigraph by vertex separators.** Let `G` be a multigraph on `n`
vertices with nonnegative weights of total `W`, and let `a > 0`. Suppose that every connected
induced subgraph of weight more than `a` has a balanced vertex separator of at most `β * √s + γ`
vertices, where `s` is its number of vertices. Then at most
`(2 + √2) * β * √(n * W / a) + 2 * γ * W / a` vertices can be deleted from `G` so that every
component of the rest has weight at most `a`. -/
theorem exists_flapsWeighAtMost_of_forall_connected (hw : ∀ v ∈ V(G), 0 ≤ w v) (ha : 0 < a)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (h : ∀ S ⊆ V(G), (G.induce S).Connected → a < (G.induce S).totalWeight w →
      ∃ X ⊆ S, (X.ncard : ℝ) ≤ β * √S.ncard + γ ∧
        (G.induce S).FlapsWeighAtMost w X ((G.induce S).totalWeight w / 2)) :
    ∃ X ⊆ V(G), (X.ncard : ℝ) ≤
        (2 + √2) * β * √(V(G).ncard * G.totalWeight w / a) + 2 * γ * G.totalWeight w / a ∧
      G.FlapsWeighAtMost w X a := by
  have hW := totalWeight_nonneg hw
  obtain hV | hV := V(G).finite_or_infinite.symm
  · exact ⟨V(G), subset_rfl, by rw [hV.ncard, Nat.cast_zero]; positivity,
      flapsWeighAtMost_vertexSet⟩
  have := hV.to_subtype
  obtain ⟨X, hX, hcard⟩ := G.exists_ncard_eq_divisionCost w a V(G)
  refine ⟨X, hX.1, ?_, (flapsWeighAtMost_iff_forall_connected hw).mpr hX.2⟩
  have hsub {S : Finset V} (hS : S ⊆ hV.toFinset) : (S : Set V) ⊆ V(G) := by
    simpa using Finset.coe_subset.mpr hS
  have key := TauCeti.le_of_forall_exists_split (c := fun S ↦ (G.divisionCost w a S : ℝ))
    (fun v hv ↦ hw v (hV.mem_toFinset.mp hv)) ha hβ hγ fun S hS ↦
      exists_split S (fun v hv ↦ hw v (hsub hS hv)) (h S (hsub hS))
  rwa [← finsum_mem_coe_finset, hV.coe_toFinset, ← ncard_eq_toFinset_card _ hV, ← totalWeight_def,
    ← hcard] at key

/-- **Weighted division.** Let `G` be a multigraph on `n` vertices with nonnegative weights.
Suppose that every induced subgraph, on `s` vertices say, has a balanced vertex separator of at most
`β * √s + γ` vertices for these weights. Then for every `ε > 0`, at most
`(2 + √2) * β * √(n / ε) + 2 * γ / ε` vertices can be deleted from `G` so that every component of
the rest has at most `ε` times the total weight. -/
theorem exists_flapsWeighAtMost_mul_totalWeight (hw : ∀ v ∈ V(G), 0 ≤ w v) (hβ : 0 ≤ β)
    (h : ∀ S ⊆ V(G), ∃ X ⊆ S, (X.ncard : ℝ) ≤ β * √S.ncard + γ ∧
      (G.induce S).FlapsWeighAtMost w X ((G.induce S).totalWeight w / 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ X ⊆ V(G), (X.ncard : ℝ) ≤ (2 + √2) * β * √(V(G).ncard / ε) + 2 * γ / ε ∧
      G.FlapsWeighAtMost w X (ε * G.totalWeight w) := by
  -- The hypothesis for the empty set of vertices.
  have hγ : 0 ≤ γ := by
    obtain ⟨X, -, hX, -⟩ := h ∅ (empty_subset _)
    simpa using (Nat.cast_nonneg _).trans hX
  obtain hW | hW := (totalWeight_nonneg hw).eq_or_lt
  · obtain hV | hV := V(G).finite_or_infinite.symm
    · exact ⟨V(G), subset_rfl, by rw [hV.ncard, Nat.cast_zero]; positivity,
        flapsWeighAtMost_vertexSet⟩
    have := hV.to_subtype
    refine ⟨∅, empty_subset _, by rw [ncard_empty, Nat.cast_zero]; positivity, ?_⟩
    rw [← hW, mul_zero, flapsWeighAtMost_iff_forall_connected hw, hW, totalWeight_def]
    exact fun C hC _ _ ↦ TauCeti.finsum_mem_le_finsum_mem_of_subset hC (toFinite _)
      fun v hv ↦ hw v hv.1
  · obtain ⟨X, hXV, hcard, hX⟩ := exists_flapsWeighAtMost_of_forall_connected hw
      (mul_pos hε hW) hβ hγ fun S hS _ _ ↦ h S hS
    exact ⟨X, hXV, by rwa [mul_div_mul_right _ _ hW.ne', mul_div_mul_right _ _ hW.ne'] at hcard, hX⟩

/-- **Division into small components.** Let `G` be a multigraph on `n` vertices, and let
`r > 0`. Suppose that every connected induced subgraph with `s > r` vertices has a set of at most
`β * √s + γ` vertices whose deletion leaves components of at most `s / 2` vertices. Then at most
`(2 + √2) * β * n / √r + 2 * γ * n / r` vertices can be deleted from `G` so that every component of
the rest has at most `r` vertices. -/
theorem exists_flapsWeighAtMost_one (hβ : 0 ≤ β) (hγ : 0 ≤ γ) {r : ℝ} (hr : 0 < r)
    (h : ∀ S ⊆ V(G), (G.induce S).Connected → r < S.ncard →
      ∃ X ⊆ S, (X.ncard : ℝ) ≤ β * √S.ncard + γ ∧
        (G.induce S).FlapsWeighAtMost (fun _ ↦ 1) X (S.ncard / 2)) :
    ∃ X ⊆ V(G), (X.ncard : ℝ) ≤
        (2 + √2) * β * V(G).ncard / √r + 2 * γ * V(G).ncard / r ∧
      G.FlapsWeighAtMost (fun _ ↦ 1) X r := by
  obtain ⟨X, hXV, hcard, hX⟩ := exists_flapsWeighAtMost_of_forall_connected (G := G)
    (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) hr hβ hγ fun S hS hconn hSr ↦ by
      rw [totalWeight_const, mul_one, vertexSet_induce] at hSr ⊢
      exact h S hS hconn hSr
  refine ⟨X, hXV, ?_, hX⟩
  rwa [totalWeight_const, mul_one, Real.sqrt_div (by positivity),
    Real.sqrt_mul_self (by positivity), ← mul_div_assoc] at hcard

end Graph
