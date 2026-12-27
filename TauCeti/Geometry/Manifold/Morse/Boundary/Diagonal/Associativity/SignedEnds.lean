/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Ends
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Sign
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.ChainMap
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Data.Set.Card
import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.EndSign
import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.InternalEdge

/-!
# The integral Morse cup product is associative on cohomology

Let `f₀`, `f₁`, `f₂`, `f₃`, `g` and `g'` be Morse functions on a compact boundaryless manifold `M`,
with Morse–Smale pseudo-gradients `X₀`, `X₁`, `X₂`, `X₃`, `Y` and `Y'` adapted to them, Morse–Smale
for trees (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree`), with the triples `(X₀; Y, X₃)`,
`(Y; X₁, X₂)`, `(X₀; X₁, Y')` and `(Y'; X₂, X₃)` Morse–Smale, and with orientations of the unstable
manifolds of all critical points. This file proves that the signed counts of the rigid metric flow
trees satisfy the associativity homotopy formula of the integral Morse cup product: the defect
`TauCeti.IsAdaptedPseudoGradient.signedMorseTreeDefect` vanishes. So the integral Morse cup product
is associative on cohomology, with coefficients in any commutative ring.

For critical points with `ind p = ind q + ind r + ind s`, the trees from `p` to `q`, `r` and `s`
form a one-dimensional space, oriented by local coordinates
(`IsMorseSmaleTree.exists_isOrientingCoordinates`). Truncated at lengths in `[-T, T]` for a large
`T`, it has a compactification whose endpoints are the trees broken at the root and at the leaves
and the trees of lengths `T` and `-T`
(`IsMorseSmaleTree.eventually_exists_isTruncatedTreeCompactification`). The signs of these ends add
up to zero (`TauCeti.finsum_eq_zero_of_isEndSign`). They are

* the product of the signs of the trajectory and of the rigid tree, for a tree broken at the root;
* the product of the signs of the rigid tree and of the trajectory, times `1`, `(-1) ^ ind q` and
  `(-1) ^ (ind q + ind r)`, for a tree broken at the first, second and third leaf;
* the sign at fixed length `TauCeti.IsAdaptedPseudoGradient.morseTreeFixedLengthSign`, for a tree of
  length `T`, and its opposite, for a tree of length `-T`.

The sums over the trees broken at the root and at the leaves are the terms of the defect that
involve the rigid trees. For large `T` the signed counts of the trees of lengths `T` and `-T` are
the coefficients of the two bracketings of the cup product
(`eventually_bijective_and_finsum_mem_morseTreeFixedLengthSign_atTop` and its counterpart `atBot`),
the other two terms.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmaleTree.signedMorseTreeDefect_eq_zero`: the defects of the associativity homotopy
  formula vanish for the signed counts of the rigid trees.
* `IsMorseSmaleTree.signedMorseCupProduct_signedMorseCupProduct_sub_eq`: the associativity homotopy
  formula of the integral Morse cup product.
* `IsMorseSmaleTriple.signedMorseCohomologyCupProduct_assoc`: the integral Morse cup product is
  associative on cohomology.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 and Appendix A (the signs of the ends
  of the moduli spaces of metric trees with three leaves and the associativity homotopy).
* K. Fukaya, *Morse homotopy, A∞-category, and Floer homologies*, Proceedings of GARC Workshop on
  Geometry and Topology '93, Seoul National University, 1993 (the associativity of the Morse cup
  product by counting flow trees with three leaves).
-/

public section

universe u

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

/-- The sum over the triples `(i, y, z)` with `P i`, `Q i`, `y ∈ A i` and `z ∈ B i` of products of
weights which may depend on the proofs of `P i` and `Q i`. -/
private theorem finsum_coe_of_mem_iff {ι α β : Type*} [Finite ι] {P Q : ι → Prop}
    {A : ι → Set α} {B : ι → Set β} {S : Set (ι × α × β)}
    {u : ∀ i, P i → α → ℤ} {v : ∀ i, Q i → β → ℤ} {a b : ι → ℤ}
    (hA : ∀ i, P i → (A i).Finite) (hB : ∀ i, Q i → (B i).Finite)
    (ha : ∀ i (h : P i), a i = ∑ᶠ y ∈ A i, u i h y) (ha₀ : ∀ i, ¬P i → a i = 0)
    (hb : ∀ i (h : Q i), b i = ∑ᶠ z ∈ B i, v i h z) (hb₀ : ∀ i, ¬Q i → b i = 0)
    (hS : ∀ x, x ∈ S ↔ P x.1 ∧ Q x.1 ∧ x.2.1 ∈ A x.1 ∧ x.2.2 ∈ B x.1) :
    ∑ᶠ x : S, u x.val.1 ((hS x).1 x.property).1 x.val.2.1 *
        v x.val.1 ((hS x).1 x.property).2.1 x.val.2.2 = ∑ᶠ i, a i * b i := by
  classical
  have := Fintype.ofFinite ι
  refine Eq.trans ?_ ((Set.finsum_mem_setOf_and_and_mem_and_mem
    (g := fun i y ↦ if h : P i then u i h y else 0) (k := fun i z ↦ if h : Q i then v i h z else 0)
    hA hB (fun i h ↦ (ha i h).trans (by simp only [dite_eq_left h])) ha₀
    (fun i h ↦ (hb i h).trans (by simp only [dite_eq_left h])) hb₀).trans
      (finsum_eq_sum_of_fintype _).symm)
  obtain rfl : S = {x | P x.1 ∧ Q x.1 ∧ x.2.1 ∈ A x.1 ∧ x.2.2 ∈ B x.1} := Set.ext hS
  rw [← finsum_set_coe_eq_finsum_mem]
  exact finsum_congr fun x ↦ by
    rw [dite_eq_left ((hS x).1 x.property).1, dite_eq_left ((hS x).1 x.property).2.1]

/-- A sum over a disjoint union of six types, finite in total. -/
private theorem finsum_sumElim₆ {α₁ α₂ α₃ α₄ α₅ α₆ : Type*}
    [hfin : Finite (α₁ ⊕ α₂ ⊕ α₃ ⊕ α₄ ⊕ α₅ ⊕ α₆)] (u₁ : α₁ → ℤ) (u₂ : α₂ → ℤ) (u₃ : α₃ → ℤ)
    (u₄ : α₄ → ℤ) (u₅ : α₅ → ℤ) (u₆ : α₆ → ℤ) :
    ∑ᶠ x, Sum.elim u₁ (Sum.elim u₂ (Sum.elim u₃ (Sum.elim u₄ (Sum.elim u₅ u₆)))) x =
      ∑ᶠ x, u₁ x + (∑ᶠ x, u₂ x + (∑ᶠ x, u₃ x + (∑ᶠ x, u₄ x + (∑ᶠ x, u₅ x + ∑ᶠ x, u₆ x)))) := by
  have hfin₀ := @Finite.sum_right _ _ hfin
  have hfin₁ := @Finite.sum_right _ _ hfin₀
  have hfin₂ := @Finite.sum_right _ _ hfin₁
  have hfin₃ := @Finite.sum_right _ _ hfin₂
  have := @Finite.sum_left _ _ hfin
  have := @Finite.sum_left _ _ hfin₀
  have := @Finite.sum_left _ _ hfin₁
  have := @Finite.sum_left _ _ hfin₂
  have := @Finite.sum_left _ _ hfin₃
  have := @Finite.sum_right _ _ hfin₃
  rw [finsum_sum_type _ (toFinite _) (toFinite _), finsum_sum_type _ (toFinite _) (toFinite _),
    finsum_sum_type _ (toFinite _) (toFinite _), finsum_sum_type _ (toFinite _) (toFinite _),
    finsum_sum_type _ (toFinite _) (toFinite _)]
  simp only [Sum.elim_inl, Sum.elim_inr]

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}

section Count

variable (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁) (𝔬₂ : MorseOrientation f₂ X₂)
  (𝔬₃ : MorseOrientation f₃ X₃) {p : criticalPoints 𝓘(ℝ, E) f₀} {q : criticalPoints 𝓘(ℝ, E) f₁}
  {r : criticalPoints 𝓘(ℝ, E) f₂} {s : criticalPoints 𝓘(ℝ, E) f₃}

variable (hX₀ hX₁ hX₂ hX₃ hY hY') in
/-- The signs of the ends of a truncated tree slice. -/
private noncomputable def truncatedTreeEndSign
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s))) (T : ℝ) :
    TruncatedTreeEnd hX₀ hX₁ hX₂ hX₃ hY hY' p q r s T → ℤ :=
  Sum.elim (fun x ↦
    hX₀.trajectorySign (𝔬₀.chart p) (𝔬₀.chart x.val.1) (𝔬₀.orientation p)
      (𝔬₀.orientation x.val.1) ((mem_morseRootBrokenTreeSet _).1 x.property).1 x.val.2.1 *
    hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart x.val.1) (𝔬₁.chart q) (𝔬₂.chart r)
      (𝔬₃.chart s) (𝔬₀.orientation x.val.1) (𝔬₁.orientation q) (𝔬₂.orientation r)
      (𝔬₃.orientation s)
      ((mem_morseRootBrokenTreeSet _).1 x.property).2.1 x.val.2.2) <|
  Sum.elim (fun x ↦
    hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart p) (𝔬₁.chart x.val.1) (𝔬₂.chart r)
      (𝔬₃.chart s) (𝔬₀.orientation p) (𝔬₁.orientation x.val.1) (𝔬₂.orientation r)
      (𝔬₃.orientation s)
      ((mem_morseFirstLeafBrokenTreeSet _).1 x.property).1 x.val.2.1 *
    hX₁.trajectorySign (𝔬₁.chart x.val.1) (𝔬₁.chart q) (𝔬₁.orientation x.val.1)
      (𝔬₁.orientation q)
      ((mem_morseFirstLeafBrokenTreeSet _).1 x.property).2.1 x.val.2.2) <|
  Sum.elim (fun x ↦ (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
    (hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart x.val.1)
      (𝔬₃.chart s) (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation x.val.1)
      (𝔬₃.orientation s)
      ((mem_morseSecondLeafBrokenTreeSet _).1 x.property).1 x.val.2.1 *
    hX₂.trajectorySign (𝔬₂.chart x.val.1) (𝔬₂.chart r) (𝔬₂.orientation x.val.1)
      (𝔬₂.orientation r)
      ((mem_morseSecondLeafBrokenTreeSet _).1 x.property).2.1 x.val.2.2)) <|
  Sum.elim (fun x ↦ (-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r) *
    (hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart r)
      (𝔬₃.chart x.val.1) (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r)
      (𝔬₃.orientation x.val.1)
      ((mem_morseThirdLeafBrokenTreeSet _).1 x.property).1 x.val.2.1 *
    hX₃.trajectorySign (𝔬₃.chart x.val.1) (𝔬₃.chart s) (𝔬₃.orientation x.val.1)
      (𝔬₃.orientation s)
      ((mem_morseThirdLeafBrokenTreeSet _).1 x.property).2.1 x.val.2.2)) <|
  Sum.elim (fun v ↦
    hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart r)
      (𝔬₃.chart s) (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r) (𝔬₃.orientation s) hk
      (T, v.val))
    fun v ↦
    -hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart r)
      (𝔬₃.chart s) (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r) (𝔬₃.orientation s) hk
      (-T, v.val)

/-- The points of a compactified truncated tree slice near an end, other than the end itself, are
trees. -/
private theorem IsTruncatedTreeCompactification.nhdsNE_le {c₀ c₁ c₂ c₃ T : ℝ}
    [Finite (TruncatedTreeEnd hX₀ hX₁ hX₂ hX₃ hY hY' p q r s T)] {K : Type*} [TopologicalSpace K]
    [T2Space K] {π : K → ℝ × M} {e : TruncatedTreeEnd hX₀ hX₁ hX₂ hX₃ hY hY' p q r s T → K}
    (hK : IsTruncatedTreeCompactification hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T π e) (x) :
    𝓝[≠] e x ≤ 𝓝[π ⁻¹' hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s] e x :=
  le_inf nhdsWithin_le_nhds <| le_principal_iff.2 <| mem_of_superset
    (mem_codiscrete_iff_forall_mem_nhdsNE.1 (finite_range e).compl_mem_codiscrete (e x))
    hK.mem_of_notMem_range

section Ends

variable (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY') (h₀ : hX₀.IsMorseSmale)
  (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale) (h₃ : hX₃.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
  (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
  (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
    (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s))) {c₀ c₁ c₂ c₃ T : ℝ}
  (hc₀ : c₀ < f₀ p) (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀)
  (hc₁ : f₁ q < c₁) (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ q < f₁ x → c₁ < f₁ x)
  (hc₂ : f₂ r < c₂) (hgap₂ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₂, f₂ r < f₂ x → c₂ < f₂ x)
  (hc₃ : f₃ s < c₃) (hgap₃ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₃, f₃ s < f₃ x → c₃ < f₃ x)
  (hT : T ≠ 0)
  (hbij : ∀ x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s, x.1 = T ∨ x.1 = -T →
    Bijective ((hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart p) (𝔬₁.chart q)
      (𝔬₂.chart r) (𝔬₃.chart s) x).toLinearMap ∘ₗ
        LinearMap.inr ℝ ℝ ({i // (𝔬₀.chart p).weight i < 0} → ℝ)))
  [hfin : Finite (TruncatedTreeEnd hX₀ hX₁ hX₂ hX₃ hY hY' p q r s T)] {K : Type*}
  [TopologicalSpace K] [T2Space K] {π : K → ℝ × M}
  {e : TruncatedTreeEnd hX₀ hX₁ hX₂ hX₃ hY hY' p q r s T → K}
  (hK : IsTruncatedTreeCompactification hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T π e)
include h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ hT hbij hfin hK

/-- The ends of a compactified truncated tree slice have the signs `truncatedTreeEndSign`, for
functions `G z` increasing at `z` along the orientation of the tree slice. -/
private theorem isEndSign_truncatedTreeEndSign
    {G : ↥(hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) → ℝ × M → ℝ}
    (hG : ∀ z : ↥(hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s),
      MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) (G z) z ∧
        ∀ (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart p) (𝔬₁.chart q)
            (𝔬₂.chart r) (𝔬₃.chart s) z))
          (b : Basis (Fin 1) ℝ (LinearMap.ker (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY'
            (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart r) (𝔬₃.chart s) z).toLinearMap)),
          b.orientation = hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart p)
              (𝔬₁.chart q) (𝔬₂.chart r) (𝔬₃.chart s) (𝔬₀.orientation p) (𝔬₁.orientation q)
              (𝔬₂.orientation r) (𝔬₃.orientation s) hk z hC →
            0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (G z) z).comp ((ContinuousLinearMap.id ℝ ℝ).prodMap
              (hX₀.unstableFrame (𝔬₀.chart p) (z : ℝ × M).2)) (b 0)) (x) :
    IsEndSign π (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G (e x)
      (truncatedTreeEndSign hX₀ hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ hk T x) := by
  have hle := hK.nhdsNE_le
  have hπ (x) : ContinuousAt π (e x) := hK.continuous.continuousAt
  have hcp := 𝔬₀.coord_mfderiv_chart p
  have hcq := 𝔬₁.coord_mfderiv_chart q
  have hcr := 𝔬₂.coord_mfderiv_chart r
  have hcs := 𝔬₃.coord_mfderiv_chart s
  rcases x with x | x | x | x | v | v
  · obtain ⟨h₁', h₂', h₃', h₄'⟩ := (mem_morseRootBrokenTreeSet _).1 x.property
    rw [mem_morseTrajectorySlice] at h₃'
    have key := isEndSign_of_rootBroken hcp hcq hcr hcs h hf₀ hG (hπ _) (hle _ self_mem_nhdsWithin)
      (𝔬₀.coord_mfderiv_chart x.val.1) h₀ h₁' h₂' (𝔬₀.orientation x.val.1) ⟨h₃'.1, h₃'.2.1⟩
      ((hK.proj_root x).symm ▸ h₄') hc₀ hgap₀ ((hK.tendsto_root x).mono_left (hle _))
    rwa [hK.proj_root x] at key
  · obtain ⟨h₁', h₂', h₃', h₄'⟩ := (mem_morseFirstLeafBrokenTreeSet _).1 x.property
    rw [mem_morseTrajectorySlice] at h₄'
    have key := isEndSign_of_firstLeafBroken hcp hcq hcr hcs h hf₀ hG (hπ _)
      (hle _ self_mem_nhdsWithin) (𝔬₁.coord_mfderiv_chart x.val.1) h₁ hf₁ h₁' h₂'
      (𝔬₁.orientation x.val.1) ((hK.proj_firstLeaf x).symm ▸ h₃') ⟨h₄'.1, h₄'.2.1⟩ hc₁ hgap₁
      ((hK.tendsto_firstLeaf x).mono_left (hle _))
    rwa [hK.proj_firstLeaf x] at key
  · obtain ⟨h₁', h₂', h₃', h₄'⟩ := (mem_morseSecondLeafBrokenTreeSet _).1 x.property
    rw [mem_morseTrajectorySlice] at h₄'
    have key := isEndSign_of_secondLeafBroken hcp hcq hcr hcs h hf₀ hG (hπ _)
      (hle _ self_mem_nhdsWithin) (𝔬₂.coord_mfderiv_chart x.val.1) h₂ hf₂ h₁' h₂'
      (𝔬₂.orientation x.val.1) ((hK.proj_secondLeaf x).symm ▸ h₃') ⟨h₄'.1, h₄'.2.1⟩ hc₂ hgap₂
      ((hK.tendsto_secondLeaf x).mono_left (hle _))
    rwa [hK.proj_secondLeaf x, mul_assoc] at key
  · obtain ⟨h₁', h₂', h₃', h₄'⟩ := (mem_morseThirdLeafBrokenTreeSet _).1 x.property
    rw [mem_morseTrajectorySlice] at h₄'
    have key := isEndSign_of_thirdLeafBroken hcp hcq hcr hcs h hf₀ hG (hπ _)
      (hle _ self_mem_nhdsWithin) (𝔬₃.coord_mfderiv_chart x.val.1) h₃ hf₃ h₁' h₂'
      (𝔬₃.orientation x.val.1) ((hK.proj_thirdLeaf x).symm ▸ h₃') ⟨h₄'.1, h₄'.2.1⟩ hc₃ hgap₃
      ((hK.tendsto_thirdLeaf x).mono_left (hle _))
    rwa [hK.proj_thirdLeaf x, mul_assoc] at key
  · have hv := hK.proj_length v
    have hmem : π (e (.inr (.inr (.inr (.inr (.inl v)))))) ∈
        hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s := by rw [hv]; exact v.property
    have key := (isEndSign_morseTreeFixedLengthSign hcp hcq hcr hcs h hf₀ hG (hπ _)
      (hK.isOpen_preimage.mem_nhds hmem) (by simpa [hv] using hT) (hbij _ hmem (by simp [hv]))).1
        (.of_forall fun w ↦ by simpa [hv] using (abs_le.1 (hK.abs_fst_le w)).2)
    rwa [hv] at key
  · have hv := hK.proj_neg_length v
    have hmem : π (e (.inr (.inr (.inr (.inr (.inr v)))))) ∈
        hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s := by rw [hv]; exact v.property
    have key := (isEndSign_morseTreeFixedLengthSign hcp hcq hcr hcs h hf₀ hG (hπ _)
      (hK.isOpen_preimage.mem_nhds hmem) (by simpa [hv] using hT) (hbij _ hmem (by simp [hv]))).2
        (.of_forall fun w ↦ by simpa [hv] using (abs_le.1 (hK.abs_fst_le w)).1)
    rwa [hv] at key

/-- **The signs of the ends of a compactified truncated tree slice add up to zero.** -/
private theorem finsum_truncatedTreeEndSign_eq_zero [CompactSpace K] :
    ∑ᶠ x, truncatedTreeEndSign hX₀ hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ hk T x = 0 := by
  obtain ⟨U, G, hU, -, hG⟩ := h.exists_isOrientingCoordinates (𝔬₀.coord_mfderiv_chart p)
    (𝔬₁.coord_mfderiv_chart q) (𝔬₂.coord_mfderiv_chart r) (𝔬₃.coord_mfderiv_chart s) hf₀
    (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r) (𝔬₃.orientation s) hk
  exact finsum_eq_zero_of_isEndSign (F := ℝ) (finrank_self ℝ) hU
    (fun x z hz ↦ (hG x z hz).1.continuousAt) hK.continuous hK.isOpen_preimage hK.injOn hK.injective
    hK.exists_homeomorph_Ico hK.exists_homeomorph hK.mem_of_notMem_range
    (isEndSign_truncatedTreeEndSign 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hk hc₀ hgap₀ hc₁ hgap₁
      hc₂ hgap₂ hc₃ hgap₃ hT hbij hK fun z ↦
        ⟨(hG z z (hU.mem z)).1.mdifferentiableAt one_ne_zero, fun _ ↦ (hG z z (hU.mem z)).2⟩)

end Ends

/-- The coefficients of the associativity homotopy of the signed counts of the rigid tree slices are
the sums of the signs of the rigid trees. -/
private theorem signedMorseTreeCoeff_signedMorseTreeSliceCount
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :
    signedMorseTreeCoeff (hX₀.signedMorseTreeSliceCount hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃) p q r s =
      ∑ᶠ x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s,
        hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart r) (𝔬₃.chart s)
          (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r) (𝔬₃.orientation s) hind x := by
  rw [signedMorseTreeCoeff_of_manifoldMorseIndex_eq hind,
    signedMorseTreeSliceCount_eq_signedMorseTreeCount hind, signedMorseTreeCount_def]

section Finite

variable (hS : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
  (r : criticalPoints 𝓘(ℝ, E) f₂) (s : criticalPoints 𝓘(ℝ, E) f₃),
  manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
    manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s →
  (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s).Finite)
include hS

/-- The signs of the trees broken at the root add up to the coefficient of the composite of the
boundary of `f₀` with the associativity homotopy. -/
private theorem finsum_morseRootBrokenTreeSet (h₀ : hX₀.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) :
    ∑ᶠ x : morseRootBrokenTreeSet f₁ f₂ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₀
          p q r s,
        hX₀.trajectorySign (𝔬₀.chart p) (𝔬₀.chart x.val.1) (𝔬₀.orientation p)
          (𝔬₀.orientation x.val.1) ((mem_morseRootBrokenTreeSet _).1 x.property).1 x.val.2.1 *
        hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart x.val.1) (𝔬₁.chart q) (𝔬₂.chart r)
          (𝔬₃.chart s) (𝔬₀.orientation x.val.1) (𝔬₁.orientation q) (𝔬₂.orientation r)
          (𝔬₃.orientation s)
          ((mem_morseRootBrokenTreeSet _).1 x.property).2.1 x.val.2.2 =
      ∑ᶠ c, hX₀.signedMorseBoundaryCoeff 𝔬₀ p c * signedMorseTreeCoeff
        (hX₀.signedMorseTreeSliceCount hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃) c q r s := by
  have := hf₀.finite_criticalPoints.to_subtype
  exact finsum_coe_of_mem_iff (fun (c : criticalPoints 𝓘(ℝ, E) f₀) hc ↦
      h₀.finite_morseTrajectorySlice hf₀ (p := p) (q := c) hc) (fun c ↦ hS c q r s)
    (fun _ h ↦
      (signedMorseBoundaryCoeff_of_morseIndex_eq_add_one h).trans (signedTrajectoryCount_def ..))
    (fun _ ↦ signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one)
    (fun _ ↦ signedMorseTreeCoeff_signedMorseTreeSliceCount 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃)
    (fun _ ↦ signedMorseTreeCoeff_eq_zero_of_manifoldMorseIndex_ne)
    fun _ ↦ mem_morseRootBrokenTreeSet _

/-- The signs of the trees broken at the first leaf add up to the coefficient of the composite of
the boundary of `f₁` with the associativity homotopy. -/
private theorem finsum_morseFirstLeafBrokenTreeSet (h₁ : hX₁.IsMorseSmale)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) :
    ∑ᶠ x : morseFirstLeafBrokenTreeSet f₀ f₂ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₁
          p q r s,
        hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart p) (𝔬₁.chart x.val.1) (𝔬₂.chart r)
          (𝔬₃.chart s) (𝔬₀.orientation p) (𝔬₁.orientation x.val.1) (𝔬₂.orientation r)
          (𝔬₃.orientation s)
          ((mem_morseFirstLeafBrokenTreeSet _).1 x.property).1 x.val.2.1 *
        hX₁.trajectorySign (𝔬₁.chart x.val.1) (𝔬₁.chart q) (𝔬₁.orientation x.val.1)
          (𝔬₁.orientation q)
          ((mem_morseFirstLeafBrokenTreeSet _).1 x.property).2.1 x.val.2.2 =
      ∑ᶠ c, signedMorseTreeCoeff
        (hX₀.signedMorseTreeSliceCount hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃) p c r s *
          hX₁.signedMorseBoundaryCoeff 𝔬₁ c q := by
  have := hf₁.finite_criticalPoints.to_subtype
  exact finsum_coe_of_mem_iff (fun c ↦ hS p c r s) (fun (c : criticalPoints 𝓘(ℝ, E) f₁) hc ↦
      h₁.finite_morseTrajectorySlice hf₁ (p := c) (q := q) hc)
    (fun _ ↦ signedMorseTreeCoeff_signedMorseTreeSliceCount 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃)
    (fun _ ↦ signedMorseTreeCoeff_eq_zero_of_manifoldMorseIndex_ne)
    (fun _ h ↦
      (signedMorseBoundaryCoeff_of_morseIndex_eq_add_one h).trans (signedTrajectoryCount_def ..))
    (fun _ ↦ signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one)
    fun _ ↦ mem_morseFirstLeafBrokenTreeSet _

/-- The signs of the trees broken at the second leaf add up to the coefficient of the composite of
the boundary of `f₂` with the associativity homotopy. -/
private theorem finsum_morseSecondLeafBrokenTreeSet (h₂ : hX₂.IsMorseSmale)
    (hf₂ : IsMorse 𝓘(ℝ, E) f₂) :
    ∑ᶠ x : morseSecondLeafBrokenTreeSet f₀ f₁ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₂
          p q r s,
        hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart x.val.1)
          (𝔬₃.chart s) (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation x.val.1)
          (𝔬₃.orientation s)
          ((mem_morseSecondLeafBrokenTreeSet _).1 x.property).1 x.val.2.1 *
        hX₂.trajectorySign (𝔬₂.chart x.val.1) (𝔬₂.chart r) (𝔬₂.orientation x.val.1)
          (𝔬₂.orientation r)
          ((mem_morseSecondLeafBrokenTreeSet _).1 x.property).2.1 x.val.2.2 =
      ∑ᶠ c, signedMorseTreeCoeff
        (hX₀.signedMorseTreeSliceCount hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃) p q c s *
          hX₂.signedMorseBoundaryCoeff 𝔬₂ c r := by
  have := hf₂.finite_criticalPoints.to_subtype
  exact finsum_coe_of_mem_iff (fun c ↦ hS p q c s) (fun (c : criticalPoints 𝓘(ℝ, E) f₂) hc ↦
      h₂.finite_morseTrajectorySlice hf₂ (p := c) (q := r) hc)
    (fun _ ↦ signedMorseTreeCoeff_signedMorseTreeSliceCount 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃)
    (fun _ ↦ signedMorseTreeCoeff_eq_zero_of_manifoldMorseIndex_ne)
    (fun _ h ↦
      (signedMorseBoundaryCoeff_of_morseIndex_eq_add_one h).trans (signedTrajectoryCount_def ..))
    (fun _ ↦ signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one)
    fun _ ↦ mem_morseSecondLeafBrokenTreeSet _

/-- The signs of the trees broken at the third leaf add up to the coefficient of the composite of
the boundary of `f₃` with the associativity homotopy. -/
private theorem finsum_morseThirdLeafBrokenTreeSet (h₃ : hX₃.IsMorseSmale)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) :
    ∑ᶠ x : morseThirdLeafBrokenTreeSet f₀ f₁ f₂ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₃
          p q r s,
        hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart r)
          (𝔬₃.chart x.val.1) (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r)
          (𝔬₃.orientation x.val.1)
          ((mem_morseThirdLeafBrokenTreeSet _).1 x.property).1 x.val.2.1 *
        hX₃.trajectorySign (𝔬₃.chart x.val.1) (𝔬₃.chart s) (𝔬₃.orientation x.val.1)
          (𝔬₃.orientation s)
          ((mem_morseThirdLeafBrokenTreeSet _).1 x.property).2.1 x.val.2.2 =
      ∑ᶠ c, signedMorseTreeCoeff
        (hX₀.signedMorseTreeSliceCount hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃) p q r c *
          hX₃.signedMorseBoundaryCoeff 𝔬₃ c s := by
  have := hf₃.finite_criticalPoints.to_subtype
  exact finsum_coe_of_mem_iff (fun c ↦ hS p q r c) (fun (c : criticalPoints 𝓘(ℝ, E) f₃) hc ↦
      h₃.finite_morseTrajectorySlice hf₃ (p := c) (q := s) hc)
    (fun _ ↦ signedMorseTreeCoeff_signedMorseTreeSliceCount 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃)
    (fun _ ↦ signedMorseTreeCoeff_eq_zero_of_manifoldMorseIndex_ne)
    (fun _ h ↦
      (signedMorseBoundaryCoeff_of_morseIndex_eq_add_one h).trans (signedTrajectoryCount_def ..))
    (fun _ ↦ signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one)
    fun _ ↦ mem_morseThirdLeafBrokenTreeSet _

end Finite

/-- **The defects of the integral associativity homotopy formula vanish.** Let `X₀`, `X₁`, `X₂`,
`X₃`, `Y` and `Y'` be Morse–Smale pseudo-gradients adapted to Morse functions `f₀`, `f₁`, `f₂`,
`f₃`, `g` and `g'` on a compact boundaryless manifold, Morse–Smale for trees, with the triples
`(X₀; Y, X₃)`, `(Y; X₁, X₂)`, `(X₀; X₁, Y')` and `(Y'; X₂, X₃)` of both bracketings Morse–Smale, and
with orientation data. For all critical points `p`, `q`, `r` and `s` the signed counts of the trees
broken along the internal edge of either shape, at the root and at each leaf, with the Koszul signs
of `TauCeti.IsAdaptedPseudoGradient.signedMorseTreeDefect`, cancel: when
`ind p = ind q + ind r + ind s` they count the ends of the oriented one-dimensional tree slice. -/
theorem IsMorseSmaleTree.signedMorseTreeDefect_eq_zero (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hL : IsMorseSmaleTriple hX₀ hY hX₃) (hL' : IsMorseSmaleTriple hY hX₁ hX₂)
    (hR : IsMorseSmaleTriple hX₀ hX₁ hY') (hR' : IsMorseSmaleTriple hY' hX₂ hX₃)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
    (h₃ : hX₃.IsMorseSmale) (hYs : hY.IsMorseSmale) (hY's : hY'.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hg : IsMorse 𝓘(ℝ, E) g) (hg' : IsMorse 𝓘(ℝ, E) g')
    (𝔬ₑ : MorseOrientation g Y) (𝔬ₑ' : MorseOrientation g' Y')
    (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
    (r : criticalPoints 𝓘(ℝ, E) f₂) (s : criticalPoints 𝓘(ℝ, E) f₃) :
    hX₀.signedMorseTreeDefect hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ 𝔬ₑ 𝔬ₑ'
      (hX₀.signedMorseTreeSliceCount hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃) p q r s = 0 := by
  by_cases hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
    manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s
  swap
  · exact signedMorseTreeDefect_eq_zero_of_manifoldMorseIndex_ne hind
  have hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
    (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)) := by omega
  obtain ⟨c₀, hc₀, hgap₀⟩ := hf₀.exists_lt_forall_lt (f₀ p)
  obtain ⟨c₁, hc₁, hgap₁⟩ := hf₁.exists_gt_forall_gt (f₁ q)
  obtain ⟨c₂, hc₂, hgap₂⟩ := hf₂.exists_gt_forall_gt (f₂ r)
  obtain ⟨c₃, hc₃, hgap₃⟩ := hf₃.exists_gt_forall_gt (f₃ s)
  -- Truncate at a length `T` at which the trees of lengths `±T` count the trees broken along an
  -- internal edge.
  obtain ⟨T, ⟨hfin, K, _, _, _, π, e, hK⟩, ⟨hbij, hsum⟩, ⟨hbij', hsum'⟩, hT⟩ :=
    ((h.eventually_exists_isTruncatedTreeCompactification hL hL' hR hR' h₀ h₁ h₂ h₃ hYs hY's hf₀ hf₁
      hf₂ hf₃ hg hg' hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃).and
      ((eventually_bijective_and_finsum_mem_morseTreeFixedLengthSign_atTop (hY := hY) 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃
        h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hk 𝔬ₑ' hR hR' hY's hg').and
      ((tendsto_neg_atTop_atBot.eventually
        (eventually_bijective_and_finsum_mem_morseTreeFixedLengthSign_atBot (hY' := hY') 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃
          h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hk 𝔬ₑ hL hL' hYs hg)).and (eventually_gt_atTop 0)))).exists
  have hE := finsum_truncatedTreeEndSign_eq_zero (K := K) 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂
    hf₃ hk hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ hT.ne' (by
      rintro ⟨t, v⟩ hx (rfl | rfl)
      exacts [hbij v hx, hbij' v hx]) hK
  have hS (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
      (r : criticalPoints 𝓘(ℝ, E) f₂) (s : criticalPoints 𝓘(ℝ, E) f₃)
      (hi : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
        manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :=
    h.finite_morseTreeSlice hL hL' hR hR' h₀ h₁ h₂ h₃ hYs hY's hf₀ hf₁ hf₂ hf₃ hg hg' hi.le
  rw [truncatedTreeEndSign, finsum_sumElim₆, ← mul_finsum, ← mul_finsum, finsum_neg_distrib,
    finsum_morseRootBrokenTreeSet 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ hS h₀ hf₀,
    finsum_morseFirstLeafBrokenTreeSet 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ hS h₁ hf₁,
    finsum_morseSecondLeafBrokenTreeSet 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ hS h₂ hf₂,
    finsum_morseThirdLeafBrokenTreeSet 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ hS h₃ hf₃] at hE
  rw [signedMorseTreeDefect_def, ← hsum, ← hsum', ← finsum_set_coe_eq_finsum_mem,
    ← finsum_set_coe_eq_finsum_mem]
  linarith

/-- **The associativity homotopy formula of the integral Morse cup product.** Under the hypotheses
of `IsMorseSmaleTree.signedMorseTreeDefect_eq_zero`, the associativity homotopy `H` counting the
rigid metric flow trees with signs satisfies

`(a ∪ b) ∪ c - a ∪ (b ∪ c) = H(a, b, c) ∘ ∂₀ + H(a ∘ ∂₁, b, c) + H(a ∘ σ₁, b ∘ ∂₂, c) +`
`  H(a ∘ σ₁, b ∘ σ₂, c ∘ ∂₃)`

for all linear forms `a`, `b` and `c` on the Morse chains of `f₁`, `f₂` and `f₃` with coefficients
in a commutative ring, the left bracketing through `g` and the right one through `g'`, where `σ`
multiplies a critical point `q` by `(-1) ^ ind q`. -/
theorem IsMorseSmaleTree.signedMorseCupProduct_signedMorseCupProduct_sub_eq
    (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hL : IsMorseSmaleTriple hX₀ hY hX₃) (hL' : IsMorseSmaleTriple hY hX₁ hX₂)
    (hR : IsMorseSmaleTriple hX₀ hX₁ hY') (hR' : IsMorseSmaleTriple hY' hX₂ hX₃)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
    (h₃ : hX₃.IsMorseSmale) (hYs : hY.IsMorseSmale) (hY's : hY'.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hg : IsMorse 𝓘(ℝ, E) g) (hg' : IsMorse 𝓘(ℝ, E) g')
    (𝔬ₑ : MorseOrientation g Y) (𝔬ₑ' : MorseOrientation g' Y') {R : Type*} [CommRing R]
    (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R) (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R)
    (c : (criticalPoints 𝓘(ℝ, E) f₃ →₀ R) →ₗ[R] R) :
    hX₀.signedMorseCupProduct hY hX₃ 𝔬₀ 𝔬ₑ 𝔬₃ hg hf₃ R
        (hY.signedMorseCupProduct hX₁ hX₂ 𝔬ₑ 𝔬₁ 𝔬₂ hf₁ hf₂ R a b) c -
      hX₀.signedMorseCupProduct hX₁ hY' 𝔬₀ 𝔬₁ 𝔬ₑ' hf₁ hg' R a
        (hY'.signedMorseCupProduct hX₂ hX₃ 𝔬ₑ' 𝔬₂ 𝔬₃ hf₂ hf₃ R b c) =
    signedMorseTreeHomotopy hf₁ hf₂ hf₃
          (hX₀.signedMorseTreeSliceCount hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃) R a b c ∘ₗ
        hX₀.signedMorseBoundary 𝔬₀ hf₀ R +
      signedMorseTreeHomotopy hf₁ hf₂ hf₃
        (hX₀.signedMorseTreeSliceCount hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃) R
        (a ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ R) b c +
      signedMorseTreeHomotopy hf₁ hf₂ hf₃
        (hX₀.signedMorseTreeSliceCount hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃) R
        (a ∘ₗ (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
          (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap)
        (b ∘ₗ hX₂.signedMorseBoundary 𝔬₂ hf₂ R) c +
      signedMorseTreeHomotopy hf₁ hf₂ hf₃
        (hX₀.signedMorseTreeSliceCount hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃) R
        (a ∘ₗ (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
          (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap)
        (b ∘ₗ (Finsupp.signEquiv (A := R) R fun r : criticalPoints 𝓘(ℝ, E) f₂ ↦
          (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₂ r).toLinearMap)
        (c ∘ₗ hX₃.signedMorseBoundary 𝔬₃ hf₃ R) :=
  (signedMorseCupProduct_signedMorseCupProduct_sub_eq_iff hf₀ hf₁ hf₂ hf₃ hg hg').2
    (fun p q r s ↦ by
      rw [h.signedMorseTreeDefect_eq_zero 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ hL hL' hR hR' h₀ h₁ h₂ h₃ hYs hY's hf₀ hf₁ hf₂
        hf₃ hg hg', Int.cast_zero]) a b c

/-- **The integral Morse cup product is associative on cohomology.** Let `X₀`, `X₁`, `X₂`, `X₃`, `Y`
and `Y'` be Morse–Smale pseudo-gradients adapted to Morse functions `f₀`, `f₁`, `f₂`, `f₃`, `g` and
`g'` on a compact boundaryless manifold, with orientation data, with Morse–Smale triples
`(X₀; Y, X₃)`, `(Y; X₁, X₂)`, `(X₀; X₁, Y')` and `(Y'; X₂, X₃)`, and Morse–Smale for trees. Then for
classes `α`, `β` and `γ` of degrees `i`, `j` and `k`, `(α ∪ β) ∪ γ = α ∪ (β ∪ γ)` in the Morse
cohomology of `f₀` with coefficients in a commutative ring `R`, the left side bracketed through `g`
and the right side through `g'`. -/
theorem IsMorseSmaleTriple.signedMorseCohomologyCupProduct_assoc
    (hL : IsMorseSmaleTriple hX₀ hY hX₃) (hL' : IsMorseSmaleTriple hY hX₁ hX₂)
    (hR : IsMorseSmaleTriple hX₀ hX₁ hY') (hR' : IsMorseSmaleTriple hY' hX₂ hX₃)
    (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
    (h₃ : hX₃.IsMorseSmale) (hYs : hY.IsMorseSmale) (hY's : hY'.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hg : IsMorse 𝓘(ℝ, E) g) (hg' : IsMorse 𝓘(ℝ, E) g')
    (𝔬ₑ : MorseOrientation g Y) (𝔬ₑ' : MorseOrientation g' Y') {R : Type*} [CommRing R]
    {i j k m l n : ℕ} (him : i + j = m) (hmn : m + k = n) (hjl : j + k = l) (hln : i + l = n)
    (α : (h₁.signedMorseCochainComplex 𝔬₁ hf₁ R).homology i)
    (β : (h₂.signedMorseCochainComplex 𝔬₂ hf₂ R).homology j)
    (γ : (h₃.signedMorseCochainComplex 𝔬₃ hf₃ R).homology k) :
    signedMorseCohomologyCupProduct hX₀ hY hX₃ 𝔬₀ 𝔬ₑ 𝔬₃ hf₀ hg hf₃ R
        (hL.signedMorseDiagonalMap_comp_signedMorseBoundary h₀ hYs h₃ hf₀ hg hf₃ 𝔬₀ 𝔬ₑ 𝔬₃)
        h₀ hYs h₃ m k n hmn
        (signedMorseCohomologyCupProduct hY hX₁ hX₂ 𝔬ₑ 𝔬₁ 𝔬₂ hg hf₁ hf₂ R
          (hL'.signedMorseDiagonalMap_comp_signedMorseBoundary hYs h₁ h₂ hg hf₁ hf₂ 𝔬ₑ 𝔬₁ 𝔬₂)
          hYs h₁ h₂ i j m him α β) γ =
      signedMorseCohomologyCupProduct hX₀ hX₁ hY' 𝔬₀ 𝔬₁ 𝔬ₑ' hf₀ hf₁ hg' R
        (hR.signedMorseDiagonalMap_comp_signedMorseBoundary h₀ h₁ hY's hf₀ hf₁ hg' 𝔬₀ 𝔬₁ 𝔬ₑ')
        h₀ h₁ hY's i l n hln α
        (signedMorseCohomologyCupProduct hY' hX₂ hX₃ 𝔬ₑ' 𝔬₂ 𝔬₃ hg' hf₂ hf₃ R
          (hR'.signedMorseDiagonalMap_comp_signedMorseBoundary hY's h₂ h₃ hg' hf₂ hf₃ 𝔬ₑ' 𝔬₂ 𝔬₃)
          hY's h₂ h₃ j k l hjl β γ) :=
  signedMorseCohomologyCupProduct_assoc_of_signedMorseTreeDefect_eq_zero _ _ _ _ h₀ h₁ h₂ h₃ hYs
    hY's (hX₀.signedMorseTreeSliceCount hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃)
    (fun p q r s _ ↦ by
      rw [h.signedMorseTreeDefect_eq_zero 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ hL hL' hR hR' h₀ h₁ h₂ h₃ hYs hY's hf₀ hf₁ hf₂
        hf₃ hg hg', Int.cast_zero]) him hmn hjl hln α β γ

end Count

end IsAdaptedPseudoGradient

end TauCeti
