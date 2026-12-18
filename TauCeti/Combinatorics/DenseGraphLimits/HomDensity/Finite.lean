/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.SimpleGraph.Counting
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Homomorphism densities in a finite graph

Two densities of a finite pattern graph `F` in a finite host graph `G`:

* `homDensityFin F G = |Hom(F, G)| / |V(G)| ^ |V(F)|` — all homomorphisms;
* `injHomDensity F G = |Inj(F, G)| / (|V(G)|)_{|V(F)|}` — the *injective* ones, normalized by the
  **falling factorial**.

These are the finite-graph front of the sampling theory. Nothing here is about graphons, and nothing
here samples: these are the estimators the later sampling laws are estimators *of*.

## The falling factorial, not the binomial coefficient

`injHomDensity` divides by `(Fintype.card W).descFactorial (Fintype.card V)`, the number of
*ordered* injections of a `|V(F)|`-element set into `V(G)`. Its numerator counts ordered injective
homomorphisms, so the two agree as conventions. Dividing instead by `Nat.choose` would count
unordered images against ordered maps and bias the sampling estimator by `|V(F)|!` — the later
unbiasedness identity would read `k! · t(F, W)` rather than `t(F, W)`. The convention is fixed here
so that no downstream statement has to carry the correction.

## One counting convention, not two

`injHomDensity_eq_labelledCopyCount_div` rewrites the numerator of `injHomDensity` as Mathlib's
`SimpleGraph.labelledCopyCount`, through the counting bridge
`SimpleGraph.card_injective_hom_eq_labelledCopyCount`. Without it, `injHomDensity` would silently
establish a second counting convention alongside Mathlib's. Note that Mathlib puts the **host**
graph first, so the copy count of `F` inside `G` is `G.labelledCopyCount F`.

This settles the *numerator*. Mathlib has no hom-density primitive, so nothing here pins the
`descFactorial` denominator; that convention is chosen here and is pinned later by the unbiasedness
anchor `integral_injHomDensity_sampleGraph`.

## Counting with `Nat.card`

Both densities count with `Nat.card`, which is total: it returns `0` on an infinite type and needs
no `Fintype` instance or decidability on the hom type, on `G`, or on `G.Adj`. The counted types are
finite here, so no generality is lost — but the definitions can be stated and rewritten without
carrying decidability hypotheses that the analytic statements downstream would then inherit.

## Main definitions

* `TauCeti.DenseGraphLimits.homDensityFin` — the homomorphism density `t(F, G)`.
* `TauCeti.DenseGraphLimits.injHomDensity` — the injective homomorphism density `t₀(F, G)`.
Both density bodies stay unexposed; `homDensityFin_def` and `injHomDensity_def` are the unfolding
lemmas downstream modules should use.

## Main results

* `injHomDensity_eq_labelledCopyCount_div` — the injective density in terms of Mathlib's counting
  primitive;
* `injHomDensity_ne_zero_iff` — the injective density is nonzero exactly when an embedded copy of
  the pattern lies in the host;
* `homDensityFin_nonneg`, `homDensityFin_le_one`, `injHomDensity_nonneg`, `injHomDensity_le_one` —
  both densities lie in `[0, 1]`, unconditionally. The degenerate cases are included: when the host
  is empty and the pattern is not, numerator and denominator both vanish and `x / 0 = 0` gives `0`.
* `homDensityFin_bot_left`, `injHomDensity_top_right` — the two normalizations are exact: the
  edgeless pattern has homomorphism density `1` in every nonempty host, and every pattern has
  injective density `1` in a complete host with enough vertices.
* `injHomDensity_top_left_eq_card_hom_div` — the injective density of a complete pattern in terms
  of all its homomorphisms, since every homomorphism out of a complete graph is injective;
* `homDensityFin_top_left`, `injHomDensity_top_left` — the densities of a complete pattern on `k`
  vertices count the `k`-cliques of the host: `t(Kₖ, G) = k! · #cliques / n ^ k` and
  `t₀(Kₖ, G) = #cliques / (n choose k)`.
* `homDensityFin_top_fin_two`, `injHomDensity_top_fin_two`, `homDensityFin_top_fin_three`,
  `injHomDensity_top_fin_three` — the edge and triangle densities in terms of the edges and
  triangles of the host.

## References

* L. Lovász, *Large Networks and Graph Limits*, AMS Colloquium Publications 60 (2012), §5.2.
-/

public section

open Finset SimpleGraph

namespace TauCeti

namespace DenseGraphLimits

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The **homomorphism density** `t(F, G) = |Hom(F, G)| / |V(G)| ^ |V(F)|` of a finite pattern
graph `F` in a finite host graph `G`.

Counted with `Nat.card`, so no `Fintype` or decidability instance on the hom type or on `G` is
required. Use `homDensityFin_def` to unfold. -/
noncomputable def homDensityFin (F : SimpleGraph V) (G : SimpleGraph W) : ℝ :=
  (Nat.card (F →g G) : ℝ) / (Fintype.card W ^ Fintype.card V : ℝ)

/-- The **injective homomorphism density** `t₀(F, G)`: ordered injective homomorphisms over the
falling factorial `(|V(G)|)_{|V(F)|}`.

The denominator counts *ordered* injections `V ↪ W`, matching the ordered numerator. `Nat.choose`
would not: it counts unordered images, and would bias the sampling estimator by `|V(F)|!`. Use
`injHomDensity_def` to unfold. -/
noncomputable def injHomDensity (F : SimpleGraph V) (G : SimpleGraph W) : ℝ :=
  (Nat.card {φ : F →g G // Function.Injective φ} : ℝ) /
    ((Fintype.card W).descFactorial (Fintype.card V) : ℝ)

variable (F : SimpleGraph V) (G : SimpleGraph W)

/-- The defining equation of `homDensityFin`. The definition's body is not exposed, so this is the
lemma downstream modules should rewrite with. -/
theorem homDensityFin_def :
    homDensityFin F G = (Nat.card (F →g G) : ℝ) / (Fintype.card W ^ Fintype.card V : ℝ) := (rfl)

/-- The defining equation of `injHomDensity`. The definition's body is not exposed, so this is the
lemma downstream modules should rewrite with. -/
theorem injHomDensity_def :
    injHomDensity F G = (Nat.card {φ : F →g G // Function.Injective φ} : ℝ) /
      ((Fintype.card W).descFactorial (Fintype.card V) : ℝ) := (rfl)

/-! ### The bridge to Mathlib's counting primitive -/

/-- The injective homomorphism density in terms of Mathlib's labelled copy count. -/
theorem injHomDensity_eq_labelledCopyCount_div :
    injHomDensity F G =
      (G.labelledCopyCount F : ℝ) / ((Fintype.card W).descFactorial (Fintype.card V) : ℝ) := by
  rw [injHomDensity_def, F.card_injective_hom_eq_labelledCopyCount G]

/-- A host graph has nonzero injective homomorphism density exactly when some embedded copy of the
pattern lies in it. -/
theorem injHomDensity_ne_zero_iff :
    injHomDensity F G ≠ 0 ↔ ∃ f : V ↪ W, F.map f ≤ G := by
  classical
  by_cases hVW : Fintype.card V ≤ Fintype.card W
  · have hd : ((Fintype.card W).descFactorial (Fintype.card V) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.mpr hVW).ne'
    rw [injHomDensity_def, SimpleGraph.card_injective_hom_eq_sum_map_le]
    simp [hd]
  · -- no embedding exists, and the falling factorial in the denominator vanishes
    have hz : (Fintype.card W).descFactorial (Fintype.card V) = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.2 (not_le.1 hVW)
    simp only [injHomDensity_def, hz, Nat.cast_zero, div_zero, ne_eq, not_true_eq_false, false_iff,
      not_exists]
    exact fun f _ => hVW (Fintype.card_le_of_embedding f)

/-! ### Both densities lie in `[0, 1]` -/

/-- The homomorphism density is nonnegative. -/
theorem homDensityFin_nonneg : 0 ≤ homDensityFin F G :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

/-- The homomorphism density is at most `1`, since every homomorphism is in particular a function
`V(F) → V(G)`.

No hypothesis is needed. When the host is empty and the pattern is not, numerator and denominator
both vanish and `x / 0 = 0` gives `0`. -/
theorem homDensityFin_le_one : homDensityFin F G ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (pow_nonneg (Nat.cast_nonneg _) _)
  have h := F.card_hom_le G
  simp only [Nat.card_eq_fintype_card] at h
  exact_mod_cast h

/-- The injective homomorphism density is nonnegative. -/
theorem injHomDensity_nonneg : 0 ≤ injHomDensity F G :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The injective homomorphism density is at most `1`, since every injective homomorphism is in
particular an embedding `V(F) ↪ V(G)`, and those are counted by the falling factorial.

No hypothesis is needed; the degenerate cases behave as for `homDensityFin_le_one`. -/
theorem injHomDensity_le_one : injHomDensity F G ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  have h := F.card_injective_hom_le G
  simp only [Nat.card_eq_fintype_card] at h
  exact_mod_cast h

/-! ### Exact normalizations -/

/-- The homomorphism density of an edgeless pattern in a nonempty host is `1`: every vertex map is
a homomorphism, and the power `|V(G)| ^ |V(F)|` counts them. -/
@[simp]
theorem homDensityFin_bot_left [Nonempty W] : homDensityFin (⊥ : SimpleGraph V) G = 1 := by
  rw [homDensityFin_def, G.card_bot_hom, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.cast_pow]
  exact div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero))

/-- The injective homomorphism density in a complete host with at least `|V(F)|` vertices is `1`:
every vertex embedding is a homomorphism, and the falling factorial `(|V(G)|)_{|V(F)|}` counts
them. -/
@[simp]
theorem injHomDensity_top_right (h : Fintype.card V ≤ Fintype.card W) :
    injHomDensity F (⊤ : SimpleGraph W) = 1 := by
  rw [injHomDensity_def, F.card_injective_hom_top, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact div_self (Nat.cast_ne_zero.2 (Nat.descFactorial_eq_zero_iff_lt.not.2 h.not_gt))

/-! ### Complete patterns: cliques, edges and triangles -/

/-- The injective homomorphism density of the complete graph on `V` in terms of all homomorphisms:
every homomorphism out of a complete graph is injective, and the falling factorial
`(|V(G)|)_{|V|}` splits as `|V|!` times the binomial coefficient. -/
theorem injHomDensity_top_left_eq_card_hom_div :
    injHomDensity (⊤ : SimpleGraph V) G =
      (Nat.card ((⊤ : SimpleGraph V) →g G) : ℝ) /
        ((Fintype.card V).factorial * (Fintype.card W).choose (Fintype.card V) : ℝ) := by
  rw [injHomDensity_def, G.card_injective_top_hom, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]

section Clique

variable [DecidableEq W] [DecidableRel G.Adj]

/-- The homomorphism density of the complete graph on `V`: each `|V|`-clique of the host has
`|V|!` orderings, out of `|V(G)| ^ |V|` vertex maps. -/
theorem homDensityFin_top_left :
    homDensityFin (⊤ : SimpleGraph V) G =
      (Fintype.card V).factorial * #(G.cliqueFinset (Fintype.card V)) /
        (Fintype.card W ^ Fintype.card V : ℝ) := by
  rw [homDensityFin_def, G.card_top_hom, Nat.cast_mul]

/-- The injective homomorphism density of the complete graph on `V` is the proportion of the
`|V|`-subsets of the host that are cliques: the falling factorial `(|V(G)|)_{|V|}` is `|V|!` times
the binomial coefficient, and each clique has `|V|!` orderings. -/
theorem injHomDensity_top_left :
    injHomDensity (⊤ : SimpleGraph V) G =
      #(G.cliqueFinset (Fintype.card V)) / ((Fintype.card W).choose (Fintype.card V) : ℝ) := by
  rw [injHomDensity_top_left_eq_card_hom_div, G.card_top_hom, Nat.cast_mul]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))

/-- The triangle density `t(K₃, G)`: six times the number of triangles of `G`, over `|V(G)| ^ 3`. -/
theorem homDensityFin_top_fin_three :
    homDensityFin (⊤ : SimpleGraph (Fin 3)) G =
      6 * #(G.cliqueFinset 3) / (Fintype.card W ^ 3 : ℝ) := by
  rw [homDensityFin_top_left, Fintype.card_fin]
  norm_num [Nat.factorial]

/-- The injective triangle density `t₀(K₃, G)`: the proportion of the `3`-subsets of the host that
are triangles. -/
theorem injHomDensity_top_fin_three :
    injHomDensity (⊤ : SimpleGraph (Fin 3)) G =
      #(G.cliqueFinset 3) / ((Fintype.card W).choose 3 : ℝ) := by
  rw [injHomDensity_top_left, Fintype.card_fin]

end Clique

section Edge

variable [DecidableRel G.Adj]

/-- The edge density `t(K₂, G)`: twice the number of edges of `G`, over `|V(G)| ^ 2`. -/
theorem homDensityFin_top_fin_two :
    homDensityFin (⊤ : SimpleGraph (Fin 2)) G = 2 * #G.edgeFinset / (Fintype.card W ^ 2 : ℝ) := by
  rw [homDensityFin_def, G.card_top_fin_two_hom, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]

/-- The injective edge density `t₀(K₂, G)`: the proportion of the pairs of distinct host vertices
that are edges. -/
theorem injHomDensity_top_fin_two :
    injHomDensity (⊤ : SimpleGraph (Fin 2)) G =
      #G.edgeFinset / ((Fintype.card W).choose 2 : ℝ) := by
  rw [injHomDensity_top_left_eq_card_hom_div, G.card_top_fin_two_hom, Fintype.card_fin,
    Nat.factorial_two, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_div_mul_left _ _ two_ne_zero

end Edge

end DenseGraphLimits

end TauCeti

namespace SimpleGraph

open Finset TauCeti.DenseGraphLimits

/-- The degree sum is the edge homomorphism density times the square of the vertex count. -/
theorem sum_degree_eq_homDensityFin_top_mul {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ x, (G.degree x : ℝ) =
      homDensityFin (⊤ : SimpleGraph (Fin 2)) G * (Fintype.card V : ℝ) ^ 2 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  rw [homDensityFin_top_fin_two,
    div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

end SimpleGraph
