/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Cohomology
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Sign
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.ChainMap
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Geometry.Manifold.Boundary.EndpointCoordinate
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.CrossingTime
import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Ends
import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.InternalEdge
import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.LongEdge
import TauCeti.Data.Set.Card
import TauCeti.Topology.Closure

/-!
# Associativity of the integral Morse cup product

Let `f₀`, `f₁`, `f₂`, `f₃`, `g` and `g'` be Morse functions on a compact boundaryless manifold `M`,
with Morse–Smale pseudo-gradients `X₀`, `X₁`, `X₂`, `X₃`, `Y` and `Y'` adapted to them, Morse–Smale
for trees (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree`), with the triples `(X₀; Y, X₃)`,
`(Y; X₁, X₂)`, `(X₀; X₁, Y')` and `(Y'; X₂, X₃)` Morse–Smale, and orientation data of their unstable
manifolds. This file proves that the integral Morse cup product
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCupProduct`) is associative on cohomology,
with coefficients in any commutative ring
(`IsMorseSmaleTriple.signedMorseCohomologyCupProduct_assoc`). It is the integral refinement of
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Ends`.

By `TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_signedMorseCupProduct_sub_eq_iff` the
associativity homotopy counting the rigid metric flow trees with signs satisfies its homotopy
formula exactly when the defects `TauCeti.IsAdaptedPseudoGradient.signedMorseTreeDefect` vanish, and
only those at critical points with `ind p = ind q + ind r + ind s` are in question. There the trees
from `p` to `q`, `r` and `s` form a one-dimensional slice of `ℝ × M`, oriented by the orientation
data, and the defect is the oriented count of its ends:

`Σ left - Σ right - Σ root - Σ leaf₁ - (-1) ^ ind q Σ leaf₂ - (-1) ^ (ind q + ind r) Σ leaf₃ = 0`,

for the trees broken along the internal edge of either shape, at the root and at each leaf, each
counted with the product of the signs of its two parts.

**The proof.** The slice is truncated at lengths `±T`, for a large `T`, and compactified by records
of its trees as in `Ends`. The compact space obtained is locally modelled on the half-line, and it
is oriented by coordinates at the records of trees
(`IsMorseSmaleTree.exists_isOrientingCoordinates`). At each endpoint there is a coordinate
compatible with these, with a local maximum where the orientation points out and a local minimum
where it points in:

* At a tree broken at the root or at a leaf, the coordinate comes from the time at which the broken
  edge crosses a level near its critical point. This time tends to `∓∞`, and by
  `TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.CrossingTime` it orders the slice
  up to the sign of the broken tree.
* At a tree of length `T` or `-T`, the slice is oriented by the length times the sign of the tree at
  fixed length (`TauCeti.IsAdaptedPseudoGradient.morseTreeFixedLengthSign`), and the length has a
  maximum or a minimum there.

The endpoint signs sum to zero (`TauCeti.finsum_mem_eq_zero_of_forall_exists_coordinate`). The trees
of lengths `±T`, counted with their signs at fixed length, are as many as the trees broken along the
internal edges
(`TauCeti.IsAdaptedPseudoGradient.eventually_finsum_mem_morseTreeFixedLengthSign_atTop` and its
negative counterpart), which gives the identity.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmaleTree.signedMorseTreeDefect_eq_zero`: the signed associativity defects vanish.
* `IsMorseSmaleTree.signedMorseCupProduct_signedMorseCupProduct_sub_eq`: the associativity homotopy
  formula of the integral Morse cup product.
* `IsMorseSmaleTriple.signedMorseCohomologyCupProduct_assoc`: the integral Morse cup product is
  associative on cohomology.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 and Appendix A (the oriented boundary
  of the one-dimensional moduli spaces of metric trees with three leaves, and the associativity
  homotopy with its signs).
* K. Fukaya, *Morse homotopy, A∞-category, and Floer homologies*, Proceedings of GARC Workshop on
  Geometry and Topology '93, Seoul National University, 1993 (the associativity of the Morse cup
  product by counting flow trees with three leaves).
* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5 (the boundary points of a compact oriented one-manifold have signs adding up to zero).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-! ### Signs of trees broken at the root or at a leaf -/

section Sign

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (hX₃ : IsAdaptedPseudoGradient f₃ X₃)
  (hY : IsAdaptedPseudoGradient g Y) (hY' : IsAdaptedPseudoGradient g' Y')
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁) (𝔬₂ : MorseOrientation f₂ X₂)
  (𝔬₃ : MorseOrientation f₃ X₃)

/-- The sign of a rigid tree `x` from `p` to `q`, `r` and `s` in the charts and orientations of
orientation data, and `0` when the indices are not those of rigid trees. -/
private noncomputable def treeSign (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
    (s : criticalPoints 𝓘(ℝ, E) f₃) (x : ℝ × M) : ℤ :=
  if h : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s then
    hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart r) (𝔬₃.chart s)
      (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r) (𝔬₃.orientation s) h x
  else 0

/-- The sign of a trajectory from `p` to `q` through `y` in the charts and orientations of
orientation data, and `0` when the indices of `p` and `q` are not consecutive. -/
private noncomputable def edgeSign {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hX : IsAdaptedPseudoGradient f X) (𝔬 : MorseOrientation f X)
    (p q : criticalPoints 𝓘(ℝ, E) f) (y : M) : ℤ :=
  if h : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 then
    hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) h y
  else 0

variable {hX₀ hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃}

/-- The signed count of the rigid trees sums their signs. -/
private theorem signedMorseTreeCoeff_eq_finsum_mem {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) f₁} {r : criticalPoints 𝓘(ℝ, E) f₂}
    {s : criticalPoints 𝓘(ℝ, E) f₃}
    (h : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :
    signedMorseTreeCoeff (hX₀.signedMorseTreeSliceCount hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃) p q r s =
      ∑ᶠ x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s,
        treeSign hX₀ hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ p q r s x := by
  rw [signedMorseTreeCoeff_of_manifoldMorseIndex_eq h,
    signedMorseTreeSliceCount_eq_signedMorseTreeCount h, signedMorseTreeCount_def]
  exact finsum_mem_congr rfl fun _ _ ↦ by rw [treeSign, dite_eq_left h]

variable {p : criticalPoints 𝓘(ℝ, E) f₀} {q : criticalPoints 𝓘(ℝ, E) f₁}
  {r : criticalPoints 𝓘(ℝ, E) f₂} {s : criticalPoints 𝓘(ℝ, E) f₃}
  (hfin : ∀ (a : criticalPoints 𝓘(ℝ, E) f₀) (b : criticalPoints 𝓘(ℝ, E) f₁)
    (c : criticalPoints 𝓘(ℝ, E) f₂) (d : criticalPoints 𝓘(ℝ, E) f₃),
    manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ b +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ c + manifoldMorseIndex 𝓘(ℝ, E) f₃ d →
    (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d).Finite)
include hfin

/-- **The trees broken at the root, counted with signs**: the signs of the trajectory and of the
rigid tree multiply to `Σ ∂₀(p, p') τ(p', q, r, s)`. -/
private theorem finsum_mem_rootBroken (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) :
    ∑ᶠ x ∈ morseRootBrokenTreeSet f₁ f₂ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₀ p q r s,
        edgeSign hX₀ 𝔬₀ p x.1 x.2.1 *
          treeSign hX₀ hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ x.1 q r s x.2.2 =
      ∑ᶠ p', hX₀.signedMorseBoundaryCoeff 𝔬₀ p p' * signedMorseTreeCoeff
        (hX₀.signedMorseTreeSliceCount hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃) p' q r s := by
  have := hf₀.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₀)
  refine Eq.trans ?_ ((finsum_mem_setOf_and_and_mem_and_mem
      (fun _ ↦ h₀.finite_morseTrajectorySlice hf₀)
      (fun _ ↦ hfin _ _ _ _) (fun _ ↦ signedMorseBoundaryCoeff_eq_finsum_mem)
      (fun _ ↦ signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one)
      (fun _ ↦ signedMorseTreeCoeff_eq_finsum_mem)
      (fun _ ↦ signedMorseTreeCoeff_eq_zero_of_manifoldMorseIndex_ne)).trans
      (finsum_eq_sum_of_fintype _).symm)
  exact finsum_mem_congr (Set.ext fun _ ↦ mem_morseRootBrokenTreeSet _) fun _ _ ↦ rfl

/-- **The trees broken at the first leaf, counted with signs**: the signs of the rigid tree and of
the trajectory multiply to `Σ τ(p, q', r, s) ∂₁(q', q)`. -/
private theorem finsum_mem_firstLeafBroken (h₁ : hX₁.IsMorseSmale) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) :
    ∑ᶠ x ∈ morseFirstLeafBrokenTreeSet f₀ f₂ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₁ p q r s,
        treeSign hX₀ hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ p x.1 r s x.2.1 *
          edgeSign hX₁ 𝔬₁ x.1 q x.2.2 =
      ∑ᶠ q', signedMorseTreeCoeff (hX₀.signedMorseTreeSliceCount hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃)
        p q' r s * hX₁.signedMorseBoundaryCoeff 𝔬₁ q' q := by
  have := hf₁.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₁)
  refine Eq.trans ?_ ((finsum_mem_setOf_and_and_mem_and_mem (fun _ ↦ hfin _ _ _ _)
      (fun _ ↦ h₁.finite_morseTrajectorySlice hf₁) (fun _ ↦ signedMorseTreeCoeff_eq_finsum_mem)
      (fun _ ↦ signedMorseTreeCoeff_eq_zero_of_manifoldMorseIndex_ne)
      (fun _ ↦ signedMorseBoundaryCoeff_eq_finsum_mem)
      (fun _ ↦ signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one)).trans
      (finsum_eq_sum_of_fintype _).symm)
  exact finsum_mem_congr (Set.ext fun _ ↦ mem_morseFirstLeafBrokenTreeSet _) fun _ _ ↦ rfl

/-- **The trees broken at the second leaf, counted with signs**: the signs of the rigid tree and of
the trajectory multiply to `Σ τ(p, q, r', s) ∂₂(r', r)`. -/
private theorem finsum_mem_secondLeafBroken (h₂ : hX₂.IsMorseSmale) (hf₂ : IsMorse 𝓘(ℝ, E) f₂) :
    ∑ᶠ x ∈ morseSecondLeafBrokenTreeSet f₀ f₁ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₂
        p q r s,
        treeSign hX₀ hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ p q x.1 s x.2.1 *
          edgeSign hX₂ 𝔬₂ x.1 r x.2.2 =
      ∑ᶠ r', signedMorseTreeCoeff (hX₀.signedMorseTreeSliceCount hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃)
        p q r' s * hX₂.signedMorseBoundaryCoeff 𝔬₂ r' r := by
  have := hf₂.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₂)
  refine Eq.trans ?_ ((finsum_mem_setOf_and_and_mem_and_mem (fun _ ↦ hfin _ _ _ _)
      (fun _ ↦ h₂.finite_morseTrajectorySlice hf₂) (fun _ ↦ signedMorseTreeCoeff_eq_finsum_mem)
      (fun _ ↦ signedMorseTreeCoeff_eq_zero_of_manifoldMorseIndex_ne)
      (fun _ ↦ signedMorseBoundaryCoeff_eq_finsum_mem)
      (fun _ ↦ signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one)).trans
      (finsum_eq_sum_of_fintype _).symm)
  exact finsum_mem_congr (Set.ext fun _ ↦ mem_morseSecondLeafBrokenTreeSet _) fun _ _ ↦ rfl

/-- **The trees broken at the third leaf, counted with signs**: the signs of the rigid tree and of
the trajectory multiply to `Σ τ(p, q, r, s') ∂₃(s', s)`. -/
private theorem finsum_mem_thirdLeafBroken (h₃ : hX₃.IsMorseSmale) (hf₃ : IsMorse 𝓘(ℝ, E) f₃) :
    ∑ᶠ x ∈ morseThirdLeafBrokenTreeSet f₀ f₁ f₂ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₃ p q r s,
        treeSign hX₀ hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ p q r x.1 x.2.1 *
          edgeSign hX₃ 𝔬₃ x.1 s x.2.2 =
      ∑ᶠ s', signedMorseTreeCoeff (hX₀.signedMorseTreeSliceCount hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃)
        p q r s' * hX₃.signedMorseBoundaryCoeff 𝔬₃ s' s := by
  have := hf₃.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₃)
  refine Eq.trans ?_ ((finsum_mem_setOf_and_and_mem_and_mem (fun _ ↦ hfin _ _ _ _)
      (fun _ ↦ h₃.finite_morseTrajectorySlice hf₃) (fun _ ↦ signedMorseTreeCoeff_eq_finsum_mem)
      (fun _ ↦ signedMorseTreeCoeff_eq_zero_of_manifoldMorseIndex_ne)
      (fun _ ↦ signedMorseBoundaryCoeff_eq_finsum_mem)
      (fun _ ↦ signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one)).trans
      (finsum_eq_sum_of_fintype _).symm)
  exact finsum_mem_congr (Set.ext fun _ ↦ mem_morseThirdLeafBrokenTreeSet _) fun _ _ ↦ rfl

omit hfin in
/-- The sign of a rigid tree is `±1`. -/
private theorem treeSign_eq_one_or_eq_neg_one (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) {x : ℝ × M}
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) :
    treeSign hX₀ hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ p q r s x = 1 ∨
      treeSign hX₀ hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ p q r s x = -1 := by
  rw [treeSign, dite_eq_left hind]
  exact h.morseTreeSign_eq_one_or_eq_neg_one (𝔬₀.coord_mfderiv_chart p)
    (𝔬₁.coord_mfderiv_chart q) (𝔬₂.coord_mfderiv_chart r) (𝔬₃.coord_mfderiv_chart s) hf₀ hx

omit hfin in
/-- The sign of a trajectory between critical points of consecutive indices is `±1`. -/
private theorem edgeSign_eq_one_or_eq_neg_one {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    {hX : IsAdaptedPseudoGradient f X} {𝔬 : MorseOrientation f X} (hMS : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) {y : M}
    (hy : y ∈ hX.morseTrajectorySlice p q) :
    edgeSign hX 𝔬 p q y = 1 ∨ edgeSign hX 𝔬 p q y = -1 := by
  rw [mem_morseTrajectorySlice] at hy
  rw [edgeSign, dite_eq_left hpq]
  exact trajectorySign_eq_one_or_eq_neg_one (𝔬.coord_mfderiv_chart p) (𝔬.coord_mfderiv_chart q)
    hMS hf ⟨hy.1, hy.2.1⟩

end Sign

/-! ### Coordinates of the compactified truncated tree slice -/

namespace IsMorseSmaleTree

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}

section Coordinates

/-- A coordinate `ψ` near a point `x` of a set `C` of records: continuous and injective on an open
neighbourhood `V` of `x`, whose other points `z` are records of trees `z.2.1` of the slice `S`, near
which `ψ` orders the records as `G z.2.1` does. -/
private abbrev IsCoordinateNear (S : Set (ℝ × M)) {C : Set (M × (ℝ × M) × M × M × M)}
    (G : ℝ × M → ℝ × M → ℝ) (x : C) (V : Set C) (ψ : C → ℝ) : Prop :=
  IsOpen V ∧ x ∈ V ∧ ContinuousOn ψ V ∧ InjOn ψ V ∧
    ∀ z ∈ V, z ≠ x → z.val.2.1 ∈ S ∧
      ∀ᶠ w in 𝓝 z, (ψ z < ψ w ↔ G z.val.2.1 z.val.2.1 <
        G z.val.2.1 w.val.2.1)

/-- What a coordinate `ψ` at an endpoint `x` says of a sign `σ`: it is `1` with a local maximum,
where the orientation points out, and `-1` with a local minimum, where it points in. -/
private abbrev IsEndpointSign {C : Set (M × (ℝ × M) × M × M × M)} (x : C) (ψ : C → ℝ)
    (σ : ℤ) : Prop :=
  σ = 1 ∧ IsLocalMax ψ x ∨ σ = -1 ∧ IsLocalMin ψ x

/-- The points of `B` lie in `C` and have half-open charts there. -/
private abbrev HasHalfOpenCharts (C B : Set (M × (ℝ × M) × M × M × M)) : Prop :=
  ∀ u ∈ B, ∃ hb : u ∈ C, ∃ N ∈ 𝓝 (⟨u, hb⟩ : C), ∃ (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
    (e ⟨0, left_mem_Ico.2 hδ⟩ : C) = ⟨u, hb⟩

variable (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY') (h₀ : hX₀.IsMorseSmale)
  (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale) (h₃ : hX₃.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
  (hf₃ : IsMorse 𝓘(ℝ, E) f₃) {𝔬₀ : MorseOrientation f₀ X₀} {𝔬₁ : MorseOrientation f₁ X₁}
  {𝔬₂ : MorseOrientation f₂ X₂} {𝔬₃ : MorseOrientation f₃ X₃} {p : criticalPoints 𝓘(ℝ, E) f₀}
  {q : criticalPoints 𝓘(ℝ, E) f₁} {r : criticalPoints 𝓘(ℝ, E) f₂} {s : criticalPoints 𝓘(ℝ, E) f₃}
  (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
    manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) {c₀ c₁ c₂ c₃ T : ℝ}
  (hc₀ : c₀ < f₀ p) (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀)
  (hc₁ : f₁ q < c₁) (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ q < f₁ x → c₁ < f₁ x)
  (hc₂ : f₂ r < c₂) (hgap₂ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₂, f₂ r < f₂ x → c₂ < f₂ x)
  (hc₃ : f₃ s < c₃) (hgap₃ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₃, f₃ s < f₃ x → c₃ < f₃ x)
  {G : ℝ × M → ℝ × M → ℝ}

include h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ in
/-- **The records in the compactified truncated tree slice.** In the closure of the records of the
trees of the slice `S` of lengths in `[-T, T]`, the records `w` with `w.2.1` in `S` form an open
set, on which `w` is the record of `w.2.1`, of length in `[-T, T]`; it contains all the records that
are not broken, and near every point the other points lie in it. -/
private theorem treeRecords_facts
    (hBfin : (brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s).Finite) :
    IsOpen {w : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) |
      w.val.2.1 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s} ∧
    (∀ w : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T),
      w.val.2.1 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s →
        w.val = treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ w.val.2.1 ∧
          |w.val.2.1.1| ≤ T) ∧
    (∀ w : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T),
      w.val ∉ brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s →
        w.val.2.1 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) ∧
    ∀ x : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T),
      ∀ᶠ w : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) in 𝓝[≠] x,
        w.val.2.1 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s := by
  have hcl := h.closure_truncTreeRecords_subset (T := T) h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀ hgap₀
    hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃
  generalize hP : truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T = P at hcl ⊢
  rw [truncTreeRecords_def] at hP
  subst hP
  obtain ⟨ho, hrec, hB, hsep⟩ := isOpen_setOf_mem_and_eventually_mem_of_closure_image_subset
    (π := fun w : M × (ℝ × M) × M × M × M ↦ w.2.1) (fun _ _ ↦ by simp) hcl
    (fun _ hB hw ↦ notMem_morseTreeSlice_of_mem_brokenTreeRecords hB hw.1) hBfin
  -- A record of a tree in the closure has length in `[-T, T]`, as it is not a broken record.
  have hS (w : closure (treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ ''
      (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {x | |x.1| ≤ T})))
      (hw : w.val.2.1 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) :
      w.val.2.1 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {x | |x.1| ≤ T} := by
    obtain ⟨y, hy, hyw⟩ := (hcl w.property).resolve_right fun hB ↦
      notMem_morseTreeSlice_of_mem_brokenTreeRecords hB hw
    rwa [← hyw, treeRecord_apply]
  refine ⟨?_, fun w hw ↦ ⟨hrec w (hS w hw), (hS w hw).2⟩,
    fun w hw ↦ (not_not.1 fun hw' ↦ hw ((hB w).2 hw')).1, fun x ↦ (hsep x).mono fun w hw ↦ hw.1⟩
  convert ho using 1
  exact Set.ext fun w ↦ ⟨hS w, fun hw ↦ hw.1⟩

include h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ in
/-- **The coordinate at a broken tree from a crossing time.** Let the pullbacks of functions `G z`
be coordinates of the records near the records of trees, and `x` the record of a broken tree. If `k
κ → -∞` at `x` along the records of trees, for a sign `k`, and near `x` the function `κ` is
continuous on the tree slice and `ε κ` orders it like `G`, for a sign `ε`, then `x` has a coordinate
with the endpoint sign `-ε k`. -/
private theorem exists_coordinate_of_tendsto_atBot
    (hBfin : (brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s).Finite)
    (hchart : HasHalfOpenCharts
      (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
      (endTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
    {Uref : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) →
      Set (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))}
    (hUref : IsPullbackCoordinates
      (fun w : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) ↦ w.val.2.1)
      (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G Uref)
    (x : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
    (hx : x.val ∈ brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s) {κ : ℝ × M → ℝ}
    {ε k : ℤ} (hε : ε = 1 ∨ ε = -1) (hk : k = 1 ∨ k = -1)
    (hlim : Tendsto (fun u : M × (ℝ × M) × M × M × M ↦ (k : ℝ) * κ u.2.1)
      (𝓝[truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T] x.val) atBot)
    (hκ : ∀ᶠ u in 𝓝[truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T] x.val,
      ContinuousWithinAt κ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) u.2.1 ∧
        ∀ᶠ y in 𝓝[hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s] u.2.1,
          ((ε : ℝ) * κ u.2.1 < ε * κ y ↔ G u.2.1 u.2.1 < G u.2.1 y) ∧
            ((ε : ℝ) * κ y < ε * κ u.2.1 ↔ G u.2.1 y < G u.2.1 u.2.1)) :
    ∃ V ψ, IsCoordinateNear (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G x V ψ ∧
      IsEndpointSign x ψ (-(ε * k)) := by
  obtain ⟨hP'o, hrec, -, hsep⟩ := treeRecords_facts (T := T) h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀
    hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ hBfin
  obtain ⟨_, N, hN, δ, hδ, e, he⟩ := hchart x.val
    ((endTreeRecords_def hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T).superset (.inl hx))
  obtain ⟨V, ψ, hVo, hxV, hψc, hψi, hψ, hmin, hmax⟩ :=
    exists_orientingCoordinate_of_tendsto_comp_atBot hP'o
      (notMem_morseTreeSlice_of_mem_brokenTreeRecords hx) (hsep x) continuous_subtypeVal
      (π := fun u : M × (ℝ × M) × M × M × M ↦ u.2.1) (continuous_fst.comp continuous_snd)
      (fun w hw ↦ (truncTreeRecords_def hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T).superset
        ⟨_, ⟨hw, (hrec w hw).2⟩, (hrec w hw).1.symm⟩) (fun _ hw ↦ hw)
      (fun z hz ↦ have ⟨hUo, hUm, _, hUc, hUi⟩ := hUref z hz; ⟨hUo, hUm, hUc, hUi⟩) hN hδ e he
      (by exact_mod_cast hε) (by exact_mod_cast hk) hlim hκ
  refine ⟨V, ψ, ⟨hVo, hxV, hψc, hψi, hψ⟩, ?_⟩
  rcases Int.isUnit_iff.1 ((Int.isUnit_iff.2 hε).mul (Int.isUnit_iff.2 hk)) with h1 | h1
  · exact .inr ⟨by rw [h1], hmin (by exact_mod_cast h1)⟩
  · exact .inl ⟨by rw [h1, neg_neg], hmax (by exact_mod_cast h1)⟩

include h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ in
/-- **The coordinate at a broken tree from a crossing time tending to `+∞`.** This is
`exists_coordinate_of_tendsto_atBot` for `-κ`: if `κ → ∞` at the record `x` of a broken tree along
the records of trees, and near `x` the function `κ` is continuous on the tree slice and `ε κ` orders
it like `G`, then `x` has a coordinate with the endpoint sign `ε`. -/
private theorem exists_coordinate_of_tendsto_atTop
    (hBfin : (brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s).Finite)
    (hchart : HasHalfOpenCharts
      (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
      (endTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
    {Uref : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) →
      Set (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))}
    (hUref : IsPullbackCoordinates
      (fun w : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) ↦ w.val.2.1)
      (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G Uref)
    (x : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
    (hx : x.val ∈ brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s) {κ : ℝ × M → ℝ}
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hκ : Tendsto (fun u : M × (ℝ × M) × M × M × M ↦ κ u.2.1)
        (𝓝[truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T] x.val) atTop ∧
      ∀ᶠ u in 𝓝[truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T] x.val,
        ContinuousWithinAt κ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) u.2.1 ∧
          ∀ᶠ y in 𝓝[hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s] u.2.1,
            ((ε : ℝ) * κ u.2.1 < ε * κ y ↔ G u.2.1 u.2.1 < G u.2.1 y) ∧
              ((ε : ℝ) * κ y < ε * κ u.2.1 ↔ G u.2.1 y < G u.2.1 u.2.1)) :
    ∃ V ψ, IsCoordinateNear (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G x V ψ ∧
      IsEndpointSign x ψ ε := by
  obtain ⟨V, ψ, hψ, hs⟩ := exists_coordinate_of_tendsto_atBot h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀
    hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ hBfin hchart hUref x hx hε (.inr rfl)
    ((tendsto_neg_atTop_atBot.comp hκ.1).congr fun _ ↦ by simp) hκ.2
  rw [mul_neg_one, neg_neg] at hs
  exact ⟨V, ψ, hψ, hs⟩

/-- Along the records of trees of the slice near a record `u`, the trees tend to `u.2.1`, and a
continuous component `π` of the records, read off from the trees by `ρ`, tends to `π u`. -/
private theorem tendsto_treeRecord (u : M × (ℝ × M) × M × M × M)
    {π : M × (ℝ × M) × M × M × M → M} (hπ : Continuous π) {ρ : ℝ × M → M}
    (hρ : ∀ x, π (treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ x) = ρ x) :
    Tendsto (fun v : M × (ℝ × M) × M × M × M ↦ v.2.1)
        (𝓝[truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T] u) (𝓝 u.2.1) ∧
      (∀ᶠ v in 𝓝[truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T] u,
        v.2.1 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) ∧
      Tendsto (fun v : M × (ℝ × M) × M × M × M ↦ ρ v.2.1)
        (𝓝[truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T] u) (𝓝 (π u)) := by
  have hev : ∀ v ∈ truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T,
      v.2.1 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧ π v = ρ v.2.1 := by
    rw [truncTreeRecords_def]
    rintro _ ⟨y, hy, rfl⟩
    rw [hρ, treeRecord_apply]
    exact ⟨hy.1, rfl⟩
  exact ⟨(by fun_prop : Continuous fun v : M × (ℝ × M) × M × M × M ↦
      v.2.1).continuousWithinAt.tendsto, eventually_nhdsWithin_of_forall fun v hv ↦ (hev v hv).1,
    hπ.continuousWithinAt.tendsto.congr' (eventually_nhdsWithin_of_forall fun v hv ↦ (hev v hv).2)⟩

include h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ in
/-- **The coordinate at a broken tree from a crossing time at a leaf.** Let `u` be the record of a
broken tree, with tree `x₀` and with component `π u = z`, where the continuous component `π` of the
records of trees `x` is `ρ x`. If, along trees of the slice tending to `x₀` with `ρ` tending to `z`,
a function `κ` tends to `∞`, and near them `κ` is continuous on the tree slice and `ε κ` orders it
like `G`, then `u` has a coordinate with the endpoint sign `ε`. -/
private theorem exists_coordinate_of_leafBroken
    (hBfin : (brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s).Finite)
    (hchart : HasHalfOpenCharts
      (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
      (endTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
    {Uref : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) →
      Set (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))}
    (hUref : IsPullbackCoordinates
      (fun w : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) ↦ w.val.2.1)
      (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G Uref)
    (u : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
    (hB : u.val ∈ brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s) {x₀ : ℝ × M}
    (hu₁ : u.val.2.1 = x₀) {π : M × (ℝ × M) × M × M × M → M} (hπ : Continuous π)
    {ρ : ℝ × M → M} (hρ : ∀ x, π (treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ x) = ρ x)
    {z : M} (hu₀ : π u.val = z) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {κ : ℝ × M → ℝ}
    (hκ : Tendsto (fun v : M × (ℝ × M) × M × M × M ↦ v.2.1)
        (𝓝[truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T] u.val) (𝓝 x₀) →
      (∀ᶠ v in 𝓝[truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T] u.val,
        v.2.1 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) →
      Tendsto (fun v : M × (ℝ × M) × M × M × M ↦ ρ v.2.1)
        (𝓝[truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T] u.val) (𝓝 z) →
      Tendsto (fun v : M × (ℝ × M) × M × M × M ↦ κ v.2.1)
          (𝓝[truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T] u.val) atTop ∧
        ∀ᶠ v in 𝓝[truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T] u.val,
          ContinuousWithinAt κ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) v.2.1 ∧
            ∀ᶠ y in 𝓝[hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s] v.2.1,
              ((ε : ℝ) * κ v.2.1 < ε * κ y ↔ G v.2.1 v.2.1 < G v.2.1 y) ∧
                ((ε : ℝ) * κ y < ε * κ v.2.1 ↔ G v.2.1 y < G v.2.1 v.2.1)) :
    ∃ V ψ, IsCoordinateNear (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G u V ψ ∧
      IsEndpointSign u ψ ε := by
  obtain ⟨hw, hwS, hz⟩ := tendsto_treeRecord (hX₀ := hX₀) (hX₁ := hX₁) (hX₂ := hX₂) (hX₃ := hX₃)
    (hY := hY) (hY' := hY') (p := p) (q := q) (r := r) (s := s) (c₀ := c₀) (c₁ := c₁) (c₂ := c₂)
    (c₃ := c₃) (T := T) u.val hπ hρ
  rw [hu₁] at hw
  rw [hu₀] at hz
  exact exists_coordinate_of_tendsto_atTop h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀ hgap₀ hc₁ hgap₁
    hc₂ hgap₂ hc₃ hgap₃ hBfin hchart hUref u hB hε (hκ hw hwS hz)

include h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ in
/-- **The coordinate at a tree broken at the root**: its endpoint sign is the product of the signs
of the trajectory and of the rigid tree. -/
private theorem exists_coordinate_of_rootBroken
    (hBfin : (brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s).Finite)
    (hchart : HasHalfOpenCharts
      (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
      (endTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
    (hG : h.IsIncreasingAlongOrientation (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart q)
      (𝔬₂.coord_mfderiv_chart r) (𝔬₃.coord_mfderiv_chart s) hf₀ (𝔬₀.orientation p)
      (𝔬₁.orientation q) (𝔬₂.orientation r) (𝔬₃.orientation s) (by omega) G)
    {Uref : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) →
      Set (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))}
    (hUref : IsPullbackCoordinates
      (fun w : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) ↦ w.val.2.1)
      (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G Uref)
    {x : criticalPoints 𝓘(ℝ, E) f₀ × M × (ℝ × M)}
    (hx : x ∈ morseRootBrokenTreeSet f₁ f₂ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₀ p q r s)
    (u : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
    (hu : rootRecord hX₁ hX₂ hX₃ hY hY' c₁ c₂ c₃ (hX₀.levelPoint c₀ x.2.1, x.2.2) = u.val) :
    ∃ V ψ, IsCoordinateNear (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G u V ψ ∧
      IsEndpointSign u ψ (edgeSign hX₀ 𝔬₀ p x.1 x.2.1 *
        treeSign hX₀ hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ x.1 q r s x.2.2) := by
  obtain ⟨hpa, hrig, hz, hy⟩ := (mem_morseRootBrokenTreeSet hX₀).1 hx
  have hz' := (hX₀.mem_morseTrajectorySlice).1 hz
  have hsgn := edgeSign_eq_one_or_eq_neg_one (𝔬 := 𝔬₀) h₀ hf₀ hpa hz
  have hsgn' := treeSign_eq_one_or_eq_neg_one (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (𝔬₂ := 𝔬₂) (𝔬₃ := 𝔬₃) h hf₀
    hrig hy
  have hB : u.val ∈ brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s := by
    rw [brokenTreeRecords_eq hX₀ hX₁ hX₂ hX₃ hY hY' p q r s hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃]
    exact .inl (.inl (.inl ⟨x, hx, hu⟩))
  obtain ⟨hw, hwS, hw₀⟩ := tendsto_treeRecord (hX₀ := hX₀) (hX₁ := hX₁) (hX₂ := hX₂)
    (hX₃ := hX₃) (hY := hY) (hY' := hY') (p := p) (q := q) (r := r) (s := s) (c₀ := c₀) (c₁ := c₁)
    (c₂ := c₂) (c₃ := c₃) (T := T) u.val continuous_fst
    (ρ := fun x ↦ hX₀.upperLevelPoint c₀ x.2) fun _ ↦ by rw [treeRecord_apply]
  have hu₁ : u.val.2.1 = x.2.2 := by rw [← hu, rootRecord_apply]
  have hu₀ : u.val.1 = hX₀.levelPoint c₀ x.2.1 := by rw [← hu, rootRecord_apply]
  rw [hu₁] at hw
  rw [hu₀] at hw₀
  have key := h.tendsto_and_eventually_mul_lt_iff_of_rootBroken hf₀ (𝔬₀.coord_mfderiv_chart x.1)
    h₀ hpa hrig (𝔬₀.orientation x.1) hG hc₀ hgap₀ ⟨hz'.1, hz'.2.1⟩ hy hw hwS hw₀ rfl fun _ ↦ rfl
  simp only [edgeSign, treeSign, dite_eq_left hpa, dite_eq_left hrig] at hsgn hsgn' ⊢
  obtain ⟨V, ψ, hψ, hs⟩ := exists_coordinate_of_tendsto_atBot h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀
    hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ hBfin hchart hUref u hB
    (Int.isUnit_iff.1 ((Int.isUnit_iff.2 hsgn).mul (Int.isUnit_iff.2 hsgn')).neg)
    (.inl rfl) (key.1.congr fun _ ↦ by simp) key.2
  rw [mul_one, neg_neg] at hs
  exact ⟨V, ψ, hψ, hs⟩

include h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ in
/-- **The coordinate at a tree broken at the first leaf**: its endpoint sign is the product of the
signs of the rigid tree and of the trajectory. -/
private theorem exists_coordinate_of_firstLeafBroken
    (hBfin : (brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s).Finite)
    (hchart : HasHalfOpenCharts
      (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
      (endTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
    (hG : h.IsIncreasingAlongOrientation (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart q)
      (𝔬₂.coord_mfderiv_chart r) (𝔬₃.coord_mfderiv_chart s) hf₀ (𝔬₀.orientation p)
      (𝔬₁.orientation q) (𝔬₂.orientation r) (𝔬₃.orientation s) (by omega) G)
    {Uref : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) →
      Set (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))}
    (hUref : IsPullbackCoordinates
      (fun w : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) ↦ w.val.2.1)
      (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G Uref)
    {x : criticalPoints 𝓘(ℝ, E) f₁ × (ℝ × M) × M}
    (hx : x ∈ morseFirstLeafBrokenTreeSet f₀ f₂ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₁
      p q r s) (u : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
    (hu : firstLeafRecord hX₀ hX₂ hX₃ hY hY' c₀ c₂ c₃ (x.2.1, hX₁.levelPoint c₁ x.2.2) = u.val) :
    ∃ V ψ, IsCoordinateNear (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G u V ψ ∧
      IsEndpointSign u ψ ((treeSign hX₀ hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ p x.1 r s x.2.1 *
        edgeSign hX₁ 𝔬₁ x.1 q x.2.2)) := by
  obtain ⟨hrig, hb, hy, hz⟩ := (mem_morseFirstLeafBrokenTreeSet hX₁).1 hx
  have hz' := (hX₁.mem_morseTrajectorySlice).1 hz
  have hsgn := edgeSign_eq_one_or_eq_neg_one (𝔬 := 𝔬₁) h₁ hf₁ hb hz
  have hsgn' := treeSign_eq_one_or_eq_neg_one (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (𝔬₂ := 𝔬₂) (𝔬₃ := 𝔬₃) h hf₀
    hrig hy
  have hB : u.val ∈ brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s := by
    rw [brokenTreeRecords_eq hX₀ hX₁ hX₂ hX₃ hY hY' p q r s hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃]
    exact .inl (.inl (.inr ⟨x, hx, hu⟩))
  have hu₀ : u.val.2.2.1 = hX₁.levelPoint c₁ x.2.2 := by rw [← hu, firstLeafRecord_apply]
  simp only [edgeSign, treeSign, dite_eq_left hb, dite_eq_left hrig] at hsgn hsgn' ⊢
  exact exists_coordinate_of_leafBroken h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀ hgap₀ hc₁ hgap₁ hc₂
    hgap₂ hc₃ hgap₃ hBfin hchart hUref u hB (by rw [← hu, firstLeafRecord_apply])
    continuous_snd.snd.fst
    (ρ := fun y ↦ hX₁.lowerLevelPoint c₁ (morseTreeFirstLeafStart hY y))
    (fun _ ↦ by rw [treeRecord_apply]) hu₀
    (Int.isUnit_iff.1 ((Int.isUnit_iff.2 hsgn').mul (Int.isUnit_iff.2 hsgn)))
    fun hw hwS hz₀ ↦ h.tendsto_and_eventually_mul_lt_iff_of_firstLeafBroken hf₀
      (𝔬₁.coord_mfderiv_chart x.1) h₁ hf₁ hrig hb (𝔬₁.orientation x.1) hG hc₁ hgap₁ hy
      ⟨hz'.1, hz'.2.1⟩ hw hwS hz₀ rfl fun _ ↦ rfl

include h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ in
/-- **The coordinate at a tree broken at the second leaf**: its endpoint sign is `(-1) ^ ind q`
times the product of the signs of the rigid tree and of the trajectory. -/
private theorem exists_coordinate_of_secondLeafBroken
    (hBfin : (brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s).Finite)
    (hchart : HasHalfOpenCharts
      (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
      (endTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
    (hG : h.IsIncreasingAlongOrientation (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart q)
      (𝔬₂.coord_mfderiv_chart r) (𝔬₃.coord_mfderiv_chart s) hf₀ (𝔬₀.orientation p)
      (𝔬₁.orientation q) (𝔬₂.orientation r) (𝔬₃.orientation s) (by omega) G)
    {Uref : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) →
      Set (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))}
    (hUref : IsPullbackCoordinates
      (fun w : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) ↦ w.val.2.1)
      (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G Uref)
    {x : criticalPoints 𝓘(ℝ, E) f₂ × (ℝ × M) × M}
    (hx : x ∈ morseSecondLeafBrokenTreeSet f₀ f₁ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₂
      p q r s) (u : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
    (hu : secondLeafRecord hX₀ hX₁ hX₃ hY hY' c₀ c₁ c₃ (x.2.1, hX₂.levelPoint c₂ x.2.2) = u.val) :
    ∃ V ψ, IsCoordinateNear (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G u V ψ ∧
      IsEndpointSign u ψ ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
        (treeSign hX₀ hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ p q x.1 s x.2.1 *
          edgeSign hX₂ 𝔬₂ x.1 r x.2.2)) := by
  obtain ⟨hrig, hb, hy, hz⟩ := (mem_morseSecondLeafBrokenTreeSet hX₂).1 hx
  have hz' := (hX₂.mem_morseTrajectorySlice).1 hz
  have hsgn := edgeSign_eq_one_or_eq_neg_one (𝔬 := 𝔬₂) h₂ hf₂ hb hz
  have hsgn' := treeSign_eq_one_or_eq_neg_one (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (𝔬₂ := 𝔬₂) (𝔬₃ := 𝔬₃) h hf₀
    hrig hy
  have hB : u.val ∈ brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s := by
    rw [brokenTreeRecords_eq hX₀ hX₁ hX₂ hX₃ hY hY' p q r s hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃]
    exact .inl (.inr ⟨x, hx, hu⟩)
  have hu₀ : u.val.2.2.2.1 = hX₂.levelPoint c₂ x.2.2 := by rw [← hu, secondLeafRecord_apply]
  simp only [edgeSign, treeSign, dite_eq_left hb, dite_eq_left hrig] at hsgn hsgn' ⊢
  exact exists_coordinate_of_leafBroken h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀ hgap₀ hc₁ hgap₁ hc₂
    hgap₂ hc₃ hgap₃ hBfin hchart hUref u hB (by rw [← hu, secondLeafRecord_apply])
    continuous_snd.snd.snd.fst
    (ρ := fun y ↦ hX₂.lowerLevelPoint c₂ (morseTreeSecondLeafStart hY hY' y))
    (fun _ ↦ by rw [treeRecord_apply]) hu₀
    (Int.isUnit_iff.1 (((Int.isUnit_iff.2 (.inr rfl)).pow _).mul
      ((Int.isUnit_iff.2 hsgn').mul (Int.isUnit_iff.2 hsgn))))
    fun hw hwS hz₀ ↦ h.tendsto_and_eventually_mul_lt_iff_of_secondLeafBroken hf₀
      (𝔬₂.coord_mfderiv_chart x.1) h₂ hf₂ hrig hb (𝔬₂.orientation x.1) hG hc₂ hgap₂ hy
      ⟨hz'.1, hz'.2.1⟩ hw hwS hz₀ rfl fun _ ↦ rfl

include h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ in
/-- **The coordinate at a tree broken at the third leaf**: its endpoint sign is `(-1) ^ (ind q + ind
r)` times the product of the signs of the rigid tree and of the trajectory. -/
private theorem exists_coordinate_of_thirdLeafBroken
    (hBfin : (brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s).Finite)
    (hchart : HasHalfOpenCharts
      (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
      (endTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
    (hG : h.IsIncreasingAlongOrientation (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart q)
      (𝔬₂.coord_mfderiv_chart r) (𝔬₃.coord_mfderiv_chart s) hf₀ (𝔬₀.orientation p)
      (𝔬₁.orientation q) (𝔬₂.orientation r) (𝔬₃.orientation s) (by omega) G)
    {Uref : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) →
      Set (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))}
    (hUref : IsPullbackCoordinates
      (fun w : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) ↦ w.val.2.1)
      (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G Uref)
    {x : criticalPoints 𝓘(ℝ, E) f₃ × (ℝ × M) × M}
    (hx : x ∈ morseThirdLeafBrokenTreeSet f₀ f₁ f₂ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₃
      p q r s) (u : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
    (hu : thirdLeafRecord hX₀ hX₁ hX₂ hY hY' c₀ c₁ c₂ (x.2.1, hX₃.levelPoint c₃ x.2.2) = u.val) :
    ∃ V ψ, IsCoordinateNear (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G u V ψ ∧
      IsEndpointSign u ψ ((-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
        manifoldMorseIndex 𝓘(ℝ, E) f₂ r) *
        (treeSign hX₀ hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ p q r x.1 x.2.1 *
          edgeSign hX₃ 𝔬₃ x.1 s x.2.2)) := by
  obtain ⟨hrig, hb, hy, hz⟩ := (mem_morseThirdLeafBrokenTreeSet hX₃).1 hx
  have hz' := (hX₃.mem_morseTrajectorySlice).1 hz
  have hsgn := edgeSign_eq_one_or_eq_neg_one (𝔬 := 𝔬₃) h₃ hf₃ hb hz
  have hsgn' := treeSign_eq_one_or_eq_neg_one (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (𝔬₂ := 𝔬₂) (𝔬₃ := 𝔬₃) h hf₀
    hrig hy
  have hB : u.val ∈ brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s := by
    rw [brokenTreeRecords_eq hX₀ hX₁ hX₂ hX₃ hY hY' p q r s hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃]
    exact .inr ⟨x, hx, hu⟩
  have hu₀ : u.val.2.2.2.2 = hX₃.levelPoint c₃ x.2.2 := by rw [← hu, thirdLeafRecord_apply]
  simp only [edgeSign, treeSign, dite_eq_left hb, dite_eq_left hrig] at hsgn hsgn' ⊢
  exact exists_coordinate_of_leafBroken h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀ hgap₀ hc₁ hgap₁ hc₂
    hgap₂ hc₃ hgap₃ hBfin hchart hUref u hB (by rw [← hu, thirdLeafRecord_apply])
    continuous_snd.snd.snd.snd
    (ρ := fun y ↦ hX₃.lowerLevelPoint c₃ (morseTreeThirdLeafStart hY' y))
    (fun _ ↦ by rw [treeRecord_apply]) hu₀
    (Int.isUnit_iff.1 (((Int.isUnit_iff.2 (.inr rfl)).pow _).mul
      ((Int.isUnit_iff.2 hsgn').mul (Int.isUnit_iff.2 hsgn))))
    fun hw hwS hz₀ ↦ h.tendsto_and_eventually_mul_lt_iff_of_thirdLeafBroken hf₀
      (𝔬₃.coord_mfderiv_chart x.1) h₃ hf₃ hrig hb (𝔬₃.orientation x.1) hG hc₃ hgap₃ hy
      ⟨hz'.1, hz'.2.1⟩ hw hwS hz₀ rfl fun _ ↦ rfl

include h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ in
/-- **The coordinate at a tree of length `±T`.** The lengths of the records lie in `[-T, T]`, and
near a tree of length `k T`, `k = ±1`, transverse to the levels of the length, the slice is oriented
by the length times the sign of the tree at fixed length. So a coordinate increasing along the
orientation has at its record the endpoint sign `k` times that sign. -/
private theorem exists_coordinate_of_fst_eq
    (hBfin : (brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s).Finite)
    (hG : h.IsIncreasingAlongOrientation (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart q)
      (𝔬₂.coord_mfderiv_chart r) (𝔬₃.coord_mfderiv_chart s) hf₀ (𝔬₀.orientation p)
      (𝔬₁.orientation q) (𝔬₂.orientation r) (𝔬₃.orientation s) (by omega) G)
    {Uref : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) →
      Set (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))}
    (hUref : IsPullbackCoordinates
      (fun w : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) ↦ w.val.2.1)
      (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G Uref)
    (hcoh : ∀ x : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T),
      x.val.2.1 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s → ∀ z ∈ Uref x, ∀ᶠ w in 𝓝 z,
        (G x.val.2.1 z.val.2.1 < G x.val.2.1 w.val.2.1 ↔
          G z.val.2.1 z.val.2.1 < G z.val.2.1 w.val.2.1))
    (u : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
    (huS : u.val.2.1 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) {k : ℤ}
    (hk : k = 1 ∨ k = -1) (hT : 0 < T) (hut : u.val.2.1.1 = k * T)
    (hbij : Bijective ((hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart p) (𝔬₁.chart q)
        (𝔬₂.chart r) (𝔬₃.chart s) u.val.2.1).toLinearMap ∘ₗ
          LinearMap.inr ℝ ℝ ({i // (𝔬₀.chart p).weight i < 0} → ℝ))) :
    ∃ V ψ, IsCoordinateNear (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G u V ψ ∧
      IsEndpointSign u ψ (k * hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart p)
        (𝔬₁.chart q) (𝔬₂.chart r) (𝔬₃.chart s) (𝔬₀.orientation p) (𝔬₁.orientation q)
        (𝔬₂.orientation r) (𝔬₃.orientation s) (by omega) u.val.2.1) := by
  obtain ⟨hP'o, hrec, -, -⟩ := treeRecords_facts (T := T) h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀
    hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ hBfin
  have hε := morseTreeFixedLengthSign_eq_one_or_eq_neg_one_of_bijective (o₀ := 𝔬₀.orientation p)
    (o₁ := 𝔬₁.orientation q) (o₂ := 𝔬₂.orientation r) (o₃ := 𝔬₃.orientation s) (hk := by omega) hbij
  obtain ⟨hUo, hUm, hUS, hUc, hUi⟩ := hUref u huS
  have hC := surjective_morseTreeComparison (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart q)
    (𝔬₂.coord_mfderiv_chart r) (𝔬₃.coord_mfderiv_chart s) h hf₀ huS
  obtain ⟨b, hb⟩ := exists_basis_orientation_eq_morseTreeSliceOrientation (𝔬₀.orientation p)
    (𝔬₁.orientation q) (𝔬₂.orientation r) (𝔬₃.orientation s) (by omega) hC
  have hpos := (basis_orientation_eq_morseTreeSliceOrientation_iff hbij hC b).1 hb
  have ht : u.val.2.1.1 ≠ 0 := by
    rw [hut]
    rcases hk with rfl | rfl <;> simp [hT.ne']
  -- Near the tree, the slice is ordered by its coordinate as by the signed length.
  have hord := h.eventually_mul_lt_iff_and_of_mvfderiv_pos (𝔬₀.coord_mfderiv_chart p)
    (𝔬₁.coord_mfderiv_chart q) (𝔬₂.coord_mfderiv_chart r) (𝔬₃.coord_mfderiv_chart s) hf₀ (by omega)
    huS ht (G := fun y ↦ (1 : ℝ) * y.1) (κ := fun y ↦ (1 : ℝ) * y.1)
    (mdifferentiableAt_const.mul mdifferentiableAt_fst) (hG.mdifferentiableAt huS) (b 0).property hε
    (hpos.trans_eq (congrArg _ (((mvfderiv_comp_prodMap_apply _ _ _ _).trans
      (mvfderiv_const_mul_fst_apply _ _ _)).trans (one_mul _)).symm))
    (hG.mvfderiv_pos huS b hb) (.of_forall fun _ ↦ ⟨Iff.rfl, Iff.rfl⟩)
  have hev := ((tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.fst.comp
    continuous_subtypeVal).continuousAt, hP'o.mem_nhds huS⟩).eventually hord).and
      (Filter.mem_of_superset (hP'o.mem_nhds huS) fun w hw ↦ abs_le.1 (hrec w hw).2)
  refine ⟨Uref u, fun w ↦ G u.val.2.1 w.val.2.1,
    ⟨hUo, hUm, hUc, hUi, fun z hz _ ↦ ⟨hUS hz, hcoh u huS z hz⟩⟩, ?_⟩
  simp only [Function.comp_apply, one_mul, hut] at hev
  rcases hk with rfl | rfl <;> rcases hε with hε | hε <;> simp only [hε] at hev ⊢ <;>
    push_cast at hev
  · exact .inl ⟨by simp, hev.mono fun w hw ↦ not_lt.1 fun hlt ↦ by linarith [hw.1.1.2 hlt]⟩
  · exact .inr ⟨by simp, hev.mono fun w hw ↦ not_lt.1 fun hlt ↦ by linarith [hw.1.2.2 hlt]⟩
  · exact .inr ⟨by simp, hev.mono fun w hw ↦ not_lt.1 fun hlt ↦ by linarith [hw.1.2.2 hlt]⟩
  · exact .inl ⟨by simp, hev.mono fun w hw ↦ not_lt.1 fun hlt ↦ by linarith [hw.1.1.2 hlt]⟩

include h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ in
/-- **The endpoint signs of the compactified truncated tree slice sum to zero.** Let the pullbacks
of functions `G z` be coordinates of the records near the records of trees, any two of which order
them alike. If every end of the truncated tree slice has a coordinate with endpoint sign `σ u`,
these signs sum to `0`. -/
private theorem finsum_mem_endTreeRecords_eq_zero
    (hBfin : (brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s).Finite)
    (hchart : HasHalfOpenCharts
      (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
      (endTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
    {Uref : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) →
      Set (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))}
    (hUref : IsPullbackCoordinates
      (fun w : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) ↦ w.val.2.1)
      (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G Uref)
    (hcoh : ∀ x : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T),
      x.val.2.1 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s → ∀ z ∈ Uref x, ∀ᶠ w in 𝓝 z,
        (G x.val.2.1 z.val.2.1 < G x.val.2.1 w.val.2.1 ↔
          G z.val.2.1 z.val.2.1 < G z.val.2.1 w.val.2.1))
    (hT : 0 < T) (hfin : (endTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T).Finite)
    {σ : M × (ℝ × M) × M × M × M → ℤ}
    (hσ : ∀ u : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T),
      u.val ∈ endTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T →
        ∃ V ψ, IsCoordinateNear (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G u V ψ ∧
          IsEndpointSign u ψ (σ u.val)) :
    ∑ᶠ u ∈ endTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T, σ u = 0 := by
  obtain ⟨-, -, hnot, -⟩ := treeRecords_facts (T := T) h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀
    hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ hBfin
  have hXm := exists_nhds_homeomorph_of_notMem_endTreeRecords h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀
    hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ hBfin hT
  have hBE : brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s ⊆
      endTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T :=
    (endTreeRecords_def hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s
      T).superset.trans' subset_union_left
  set B := endTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T
  have hBfin' : (Subtype.val ⁻¹' B : Set (closure
      (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))).Finite :=
    hfin.preimage Subtype.val_injective.injOn
  have hsum := finsum_mem_eq_zero_of_forall_exists_coordinate
    (B := (Subtype.val ⁻¹' B : Set (closure
      (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))))
    (Module.finrank_self ℝ) (fun x hx ↦ by
      obtain ⟨_, N, hN, δ, hδ, e, he⟩ := hchart x hx
      exact ⟨N, hN, δ, hδ, e, he⟩) hXm
    (ref := fun z w ↦ G z.val.2.1 w.val.2.1) (Uref := fun z ↦ Uref z ∩ (Subtype.val ⁻¹' B)ᶜ)
    (fun z hz ↦ by
      obtain ⟨hUo, hUm, -, hUc, hUi⟩ := hUref z (hnot z fun hzB ↦ hz (hBE hzB))
      exact ⟨hUo.inter hBfin'.isClosed.isOpen_compl, ⟨hUm, hz⟩, inter_subset_right,
        hUc.mono inter_subset_left, hUi.mono inter_subset_left⟩)
    (fun x hx z hz ↦ hcoh x (hnot x fun hxB ↦ hx (hBE hxB)) z hz.1)
    (σ := fun x ↦ σ x.val) fun x hx ↦ by
      -- Shrink the neighbourhood of the end `x` away from the other ends.
      obtain ⟨V, ψ, ⟨hVo, hxV, hψc, hψi, hψ⟩, hs⟩ := hσ x hx
      refine ⟨V ∩ ((Subtype.val ⁻¹' B) \ {x})ᶜ, ψ, hVo.inter hBfin'.sdiff.isClosed.isOpen_compl,
        ⟨hxV, fun hx' ↦ hx'.2 rfl⟩, hψc.mono inter_subset_left, hψi.mono inter_subset_left,
        fun z hz hzx ↦ ⟨fun hzB ↦ hz.2 ⟨hzB, hzx⟩, (hψ z hz.1 hzx).2⟩, hs⟩
  rw [← finsum_mem_image Subtype.val_injective.injOn, Subtype.image_preimage_coe,
    inter_eq_right.2 fun u hu ↦ (hchart u hu).1] at hsum
  exact hsum

include h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ in
/-- **Increasing coordinates of the records of trees.** There are functions `G z`, increasing at `z`
along the orientation of the tree slice, whose pullbacks are coordinates of the records near the
records of trees, any two of which order them alike. -/
private theorem exists_isPullbackCoordinates
    (hBfin : (brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s).Finite)
    :
    ∃ (G : ℝ × M → ℝ × M → ℝ)
      (Uref : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) →
        Set (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))),
      h.IsIncreasingAlongOrientation (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart q)
      (𝔬₂.coord_mfderiv_chart r) (𝔬₃.coord_mfderiv_chart s) hf₀ (𝔬₀.orientation p)
      (𝔬₁.orientation q) (𝔬₂.orientation r) (𝔬₃.orientation s) (by omega) G ∧
      IsPullbackCoordinates
        (fun w : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) ↦
          w.val.2.1) (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G Uref ∧
      ∀ x : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T),
      x.val.2.1 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s → ∀ z ∈ Uref x, ∀ᶠ w in 𝓝 z,
        (G x.val.2.1 z.val.2.1 < G x.val.2.1 w.val.2.1 ↔
          G z.val.2.1 z.val.2.1 < G z.val.2.1 w.val.2.1) := by
  obtain ⟨ho, hrec, -, -⟩ := treeRecords_facts (T := T) h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀
    hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ hBfin
  obtain ⟨U, g, hU, -, hg⟩ := h.exists_isOrientingCoordinates (𝔬₀.coord_mfderiv_chart p)
    (𝔬₁.coord_mfderiv_chart q) (𝔬₂.coord_mfderiv_chart r) (𝔬₃.coord_mfderiv_chart s) hf₀
    (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r) (𝔬₃.orientation s) (by omega)
  obtain ⟨G, Uref, hG, hUref, hcoh⟩ := exists_extend_pullback_orientingCoordinates hU
    (fun x z hz ↦ (hg x z hz).1.continuousAt)
    (continuous_snd.fst.comp (continuous_subtypeVal (p := (· ∈ closure
      (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))))) ho
    fun w hw w' hw' hww' ↦ Subtype.ext <| (hrec w hw).1.trans <|
      (congrArg _ hww').trans (hrec w' hw').1.symm
  exact ⟨G, Uref, h.isIncreasingAlongOrientation_of_forall_mem hU.mem hg hG, hUref, hcoh⟩

/-- The ends of the truncated tree slice are finitely many when the broken trees and the trees of
lengths `±T` are. -/
private theorem finite_endTreeRecords
    (hBfin : (brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s).Finite)
    (hfinp : {v | (T, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s}.Finite)
    (hfinm : {v | (-T, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s}.Finite) :
    (endTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T).Finite := by
  rw [endTreeRecords_def]
  refine hBfin.union (.union ((hfinp.image fun v ↦ treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃
    (T, v)).subset ?_) ((hfinm.image fun v ↦ treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃
    (-T, v)).subset ?_)) <;>
    rintro _ ⟨⟨t, v⟩, ⟨hv, rfl⟩, rfl⟩ <;> exact ⟨v, hv, rfl⟩

include h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ in
/-- **The signs of the ends of the truncated tree slice sum to zero.** For a one-dimensional tree
slice truncated at lengths `±T`, the products of the signs of the two parts of the trees broken at
the root or at a leaf, with the Koszul signs of the leaves, the signs at fixed length of the trees
of length `T`, and minus those of the trees of length `-T`, sum to `0`. -/
private theorem sum_endpoint_signs_eq_zero
    (hBfin : (brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s).Finite)
    (hchart : HasHalfOpenCharts
      (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
      (endTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
    (hT : 0 < T) (hfinp : {v | (T, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s}.Finite)
    (hfinm : {v | (-T, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s}.Finite)
    (hbijp : ∀ v, (T, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s →
      Bijective ((hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart p) (𝔬₁.chart q)
        (𝔬₂.chart r) (𝔬₃.chart s) (T, v)).toLinearMap ∘ₗ
          LinearMap.inr ℝ ℝ ({i // (𝔬₀.chart p).weight i < 0} → ℝ)))
    (hbijm : ∀ v, (-T, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s →
      Bijective ((hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart p) (𝔬₁.chart q)
        (𝔬₂.chart r) (𝔬₃.chart s) (-T, v)).toLinearMap ∘ₗ
          LinearMap.inr ℝ ℝ ({i // (𝔬₀.chart p).weight i < 0} → ℝ))) :
    ∑ᶠ x ∈ morseRootBrokenTreeSet f₁ f₂ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₀ p q r s,
          edgeSign hX₀ 𝔬₀ p x.1 x.2.1 *
            treeSign hX₀ hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ x.1 q r s x.2.2 +
        ∑ᶠ x ∈ morseFirstLeafBrokenTreeSet f₀ f₂ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₁
          p q r s, treeSign hX₀ hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ p x.1 r s x.2.1 *
            edgeSign hX₁ 𝔬₁ x.1 q x.2.2 +
        ∑ᶠ x ∈ morseSecondLeafBrokenTreeSet f₀ f₁ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₂
          p q r s, (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
            (treeSign hX₀ hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ p q x.1 s x.2.1 *
              edgeSign hX₂ 𝔬₂ x.1 r x.2.2) +
        ∑ᶠ x ∈ morseThirdLeafBrokenTreeSet f₀ f₁ f₂ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₃
          p q r s, (-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r) *
            (treeSign hX₀ hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ p q r x.1 x.2.1 *
              edgeSign hX₃ 𝔬₃ x.1 s x.2.2) +
        ∑ᶠ v ∈ {v | (T, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s},
          1 * hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart p) (𝔬₁.chart q)
            (𝔬₂.chart r) (𝔬₃.chart s) (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r)
            (𝔬₃.orientation s) (by omega) (T, v) +
        ∑ᶠ v ∈ {v | (-T, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s},
          -1 * hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart p) (𝔬₁.chart q)
            (𝔬₂.chart r) (𝔬₃.chart s) (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r)
            (𝔬₃.orientation s) (by omega) (-T, v) = 0 := by
  obtain ⟨G, Uref, hG, hUref, hcoh⟩ := exists_isPullbackCoordinates (T := T) (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁)
    (𝔬₂ := 𝔬₂) (𝔬₃ := 𝔬₃) h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃
    hgap₃ hBfin
  obtain ⟨σ, v₀, v₁, v₂, v₃, vp, vm, hsum⟩ := exists_finsum_mem_endTreeRecords_eq p q r s hc₀ hgap₀
    hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ hT.ne' hBfin hfinp hfinm
    (fun x ↦ edgeSign hX₀ 𝔬₀ p x.1 x.2.1 *
      treeSign hX₀ hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ x.1 q r s x.2.2)
    (fun x ↦ treeSign hX₀ hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ p x.1 r s x.2.1 *
      edgeSign hX₁ 𝔬₁ x.1 q x.2.2)
    (fun x ↦ (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
      (treeSign hX₀ hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ p q x.1 s x.2.1 * edgeSign hX₂ 𝔬₂ x.1 r x.2.2))
    (fun x ↦ (-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r) *
      (treeSign hX₀ hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ p q r x.1 x.2.1 * edgeSign hX₃ 𝔬₃ x.1 s x.2.2))
    (fun v ↦ 1 * hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart p) (𝔬₁.chart q)
      (𝔬₂.chart r) (𝔬₃.chart s) (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r)
      (𝔬₃.orientation s) (by omega) (T, v))
    (fun v ↦ -1 * hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart p) (𝔬₁.chart q)
      (𝔬₂.chart r) (𝔬₃.chart s) (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r)
      (𝔬₃.orientation s) (by omega) (-T, v))
  refine hsum.symm.trans <| finsum_mem_endTreeRecords_eq_zero h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀
    hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ hBfin hchart hUref hcoh hT
    (finite_endTreeRecords hBfin hfinp hfinm) fun u hu ↦ ?_
  rw [endTreeRecords_def, brokenTreeRecords_eq hX₀ hX₁ hX₂ hX₃ hY hY' p q r s hc₀ hgap₀ hc₁ hgap₁
    hc₂ hgap₂ hc₃ hgap₃] at hu
  rcases hu with (((⟨x, hx, hxu⟩ | ⟨x, hx, hxu⟩) | ⟨x, hx, hxu⟩) | ⟨x, hx, hxu⟩) |
    ⟨⟨t, v⟩, ⟨hv, ht : t = T⟩, hvu⟩ | ⟨⟨t, v⟩, ⟨hv, ht : t = -T⟩, hvu⟩
  · rw [← hxu, v₀ x hx]
    exact exists_coordinate_of_rootBroken h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀ hgap₀ hc₁ hgap₁ hc₂
      hgap₂ hc₃ hgap₃ hBfin hchart hG hUref hx u hxu
  · rw [← hxu, v₁ x hx]
    exact exists_coordinate_of_firstLeafBroken h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀ hgap₀ hc₁
      hgap₁ hc₂ hgap₂ hc₃ hgap₃ hBfin hchart hG hUref hx u hxu
  · rw [← hxu, v₂ x hx]
    exact exists_coordinate_of_secondLeafBroken h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀ hgap₀ hc₁
      hgap₁ hc₂ hgap₂ hc₃ hgap₃ hBfin hchart hG hUref hx u hxu
  · rw [← hxu, v₃ x hx]
    exact exists_coordinate_of_thirdLeafBroken h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀ hgap₀ hc₁
      hgap₁ hc₂ hgap₂ hc₃ hgap₃ hBfin hchart hG hUref hx u hxu
  · rw [ht] at hv hvu
    have huv : u.val.2.1 = (T, v) := by rw [← hvu, treeRecord_apply]
    have := exists_coordinate_of_fst_eq h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀ hgap₀ hc₁ hgap₁ hc₂
      hgap₂ hc₃ hgap₃ hBfin hG hUref hcoh u (huv ▸ hv) (.inl rfl) hT (by simp [huv])
      (huv ▸ hbijp v hv)
    rwa [huv, ← vp v hv, hvu] at this
  · rw [ht] at hv hvu
    have huv : u.val.2.1 = (-T, v) := by rw [← hvu, treeRecord_apply]
    have := exists_coordinate_of_fst_eq h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀ hgap₀ hc₁ hgap₁ hc₂
      hgap₂ hc₃ hgap₃ hBfin hG hUref hcoh u (huv ▸ hv) (.inr rfl) hT (by simp [huv])
      (huv ▸ hbijm v hv)
    rwa [huv, ← vm v hv, hvu] at this

end Coordinates

end IsMorseSmaleTree

/-! ### The associativity homotopy formula -/

section Associativity

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}
  (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY') (hL : IsMorseSmaleTriple hX₀ hY hX₃)
  (hL' : IsMorseSmaleTriple hY hX₁ hX₂) (hR : IsMorseSmaleTriple hX₀ hX₁ hY')
  (hR' : IsMorseSmaleTriple hY' hX₂ hX₃) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (h₂ : hX₂.IsMorseSmale) (h₃ : hX₃.IsMorseSmale) (hYs : hY.IsMorseSmale) (hY's : hY'.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
  (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hg : IsMorse 𝓘(ℝ, E) g) (hg' : IsMorse 𝓘(ℝ, E) g')
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁) (𝔬₂ : MorseOrientation f₂ X₂)
  (𝔬₃ : MorseOrientation f₃ X₃) (𝔬ₑ : MorseOrientation g Y) (𝔬ₑ' : MorseOrientation g' Y')

include h hL hL' hR hR' h₀ h₁ h₂ h₃ hYs hY's hf₀ hf₁ hf₂ hf₃ hg hg'

/-- **The signed associativity defects vanish.** Let `X₀`, `X₁`, `X₂`, `X₃`, `Y` and `Y'` be
Morse–Smale pseudo-gradients adapted to Morse functions `f₀`, `f₁`, `f₂`, `f₃`, `g` and `g'` on a
compact boundaryless manifold, Morse–Smale for trees, with the triples `(X₀; Y, X₃)`,
`(Y; X₁, X₂)`, `(X₀; X₁, Y')` and `(Y'; X₂, X₃)` of both bracketings Morse–Smale. For any
orientation data and all critical points `p`, `q`, `r` and `s`, the signed counts of the trees
broken along the internal edge of either shape, at the root and at each leaf cancel, when the rigid
trees are counted by `signedMorseTreeSliceCount`: the broken trees are the oriented ends of the
one-dimensional tree slice. -/
theorem IsMorseSmaleTree.signedMorseTreeDefect_eq_zero (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
    (s : criticalPoints 𝓘(ℝ, E) f₃) :
    hX₀.signedMorseTreeDefect hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ 𝔬ₑ 𝔬ₑ'
      (hX₀.signedMorseTreeSliceCount hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃) p q r s = 0 := by
  by_cases hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s
  swap
  · exact signedMorseTreeDefect_eq_zero_of_manifoldMorseIndex_ne hind
  -- Truncate the tree slice at a large length `T`.
  obtain ⟨c₀, hc₀, hgap₀⟩ := hf₀.exists_lt_forall_lt (f₀ p)
  obtain ⟨c₁, hc₁, hgap₁⟩ := hf₁.exists_gt_forall_gt (f₁ q)
  obtain ⟨c₂, hc₂, hgap₂⟩ := hf₂.exists_gt_forall_gt (f₂ r)
  obtain ⟨c₃, hc₃, hgap₃⟩ := hf₃.exists_gt_forall_gt (f₃ s)
  have hBfin := finite_brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' p q r s hc₀ hgap₀ hc₁ hgap₁ hc₂
    hgap₂ hc₃ hgap₃ h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ fun a b c d habcd ↦
      h.finite_morseTreeSlice hL hL' hR hR' h₀ h₁ h₂ h₃ hYs hY's hf₀ hf₁ hf₂ hf₃ hg hg' habcd.le
  have hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)) := by omega
  obtain ⟨T, hT, hpfin, hmfin, hchart, hbijp, hbijm, hsp, hsm⟩ := ((eventually_gt_atTop 0).and <|
    (eventually_finite_setOf_mk_mem_morseTreeSlice_atTop (hY := hY) hR hR' h₀ h₁ h₂ h₃ hY's hf₀
      hf₁ hf₂ hf₃ hg' hind).and <|
    (tendsto_neg_atTop_atBot.eventually (eventually_finite_setOf_mk_mem_morseTreeSlice_atBot
      (hY' := hY') hL hL' h₀ h₁ h₂ h₃ hYs hf₀ hf₁ hf₂ hf₃ hg hind)).and <|
    (h.eventually_forall_mem_endTreeRecords_exists_homeomorph_Ico hL hL' hR hR' h₀ h₁ h₂ h₃ hYs
      hY's hf₀ hf₁ hf₂ hf₃ hg hg' hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃).and <|
    (eventually_forall_bijective_morseTreeComparison_comp_inr_atTop (hY := hY) 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ h₀ h₁ h₂
      h₃ hf₀ hf₁ hf₂ hf₃ hk hR hR' hY's hg').and <|
    (tendsto_neg_atTop_atBot.eventually
      (eventually_forall_bijective_morseTreeComparison_comp_inr_atBot (hY' := hY') 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ h₀
        h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hk hL hL' hYs hg)).and <|
    (eventually_finsum_mem_morseTreeFixedLengthSign_atTop (hY := hY) 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ h₀ h₁ h₂ h₃ hf₀
      hf₁ hf₂ hf₃ hk 𝔬ₑ' hR hR' hY's hg').and <|
    tendsto_neg_atTop_atBot.eventually
      (eventually_finsum_mem_morseTreeFixedLengthSign_atBot (hY' := hY') 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ h₀ h₁ h₂ h₃
        hf₀ hf₁ hf₂ hf₃ hk 𝔬ₑ hL hL' hYs hg)).exists
  -- The endpoint signs sum to zero; sorting the ends by their kind gives the terms of the defect.
  have hsum := IsMorseSmaleTree.sum_endpoint_signs_eq_zero h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀
    hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ hBfin hchart hT hpfin hmfin hbijp hbijm
  have hfin (a : criticalPoints 𝓘(ℝ, E) f₀) (b : criticalPoints 𝓘(ℝ, E) f₁)
      (c : criticalPoints 𝓘(ℝ, E) f₂) (d : criticalPoints 𝓘(ℝ, E) f₃)
      (habcd : manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ b +
        manifoldMorseIndex 𝓘(ℝ, E) f₂ c + manifoldMorseIndex 𝓘(ℝ, E) f₃ d) :=
    h.finite_morseTreeSlice hL hL' hR hR' h₀ h₁ h₂ h₃ hYs hY's hf₀ hf₁ hf₂ hf₃ hg hg' habcd.le
  simp only [← mul_finsum_mem] at hsum
  rw [finsum_mem_rootBroken hfin h₀ hf₀, finsum_mem_firstLeafBroken hfin h₁ hf₁,
    finsum_mem_secondLeafBroken hfin h₂ hf₂, finsum_mem_thirdLeafBroken hfin h₃ hf₃, hsp,
    hsm] at hsum
  rw [signedMorseTreeDefect_def]
  linarith

/-- **The associativity homotopy formula of the integral Morse cup product.** In the setting of
`IsMorseSmaleTree.signedMorseTreeDefect_eq_zero`, for all linear forms `a`, `b` and `c` on the Morse
chains of `f₁`, `f₂` and `f₃` with coefficients in a commutative ring `R`,

`(a ∪ b) ∪ c - a ∪ (b ∪ c) = H(a, b, c) ∘ ∂₀ + H(a ∘ ∂₁, b, c) + H(a ∘ σ₁, b ∘ ∂₂, c) +
  H(a ∘ σ₁, b ∘ σ₂, c ∘ ∂₃)`,

where `H` is the associativity homotopy counting the rigid metric flow trees with signs, and `σᵢ`
multiplies a critical point by `(-1)` to its index. -/
theorem IsMorseSmaleTree.signedMorseCupProduct_signedMorseCupProduct_sub_eq
    {R : Type*} [CommRing R] (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R)
    (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R)
    (c : (criticalPoints 𝓘(ℝ, E) f₃ →₀ R) →ₗ[R] R) :
    letI τ := hX₀.signedMorseTreeSliceCount hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃
    hX₀.signedMorseCupProduct hY hX₃ 𝔬₀ 𝔬ₑ 𝔬₃ hg hf₃ R
        (hY.signedMorseCupProduct hX₁ hX₂ 𝔬ₑ 𝔬₁ 𝔬₂ hf₁ hf₂ R a b) c -
      hX₀.signedMorseCupProduct hX₁ hY' 𝔬₀ 𝔬₁ 𝔬ₑ' hf₁ hg' R a
        (hY'.signedMorseCupProduct hX₂ hX₃ 𝔬ₑ' 𝔬₂ 𝔬₃ hf₂ hf₃ R b c) =
    signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R a b c ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R +
      signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R (a ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ R) b c +
      signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R
        (a ∘ₗ (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
          (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap)
        (b ∘ₗ hX₂.signedMorseBoundary 𝔬₂ hf₂ R) c +
      signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R
        (a ∘ₗ (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
          (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap)
        (b ∘ₗ (Finsupp.signEquiv (A := R) R fun r : criticalPoints 𝓘(ℝ, E) f₂ ↦
          (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₂ r).toLinearMap)
        (c ∘ₗ hX₃.signedMorseBoundary 𝔬₃ hf₃ R) :=
  (signedMorseCupProduct_signedMorseCupProduct_sub_eq_iff hf₀ hf₁ hf₂ hf₃ hg hg').2
    (fun p q r s ↦ by
      rw [h.signedMorseTreeDefect_eq_zero hL hL' hR hR' h₀ h₁ h₂ h₃ hYs hY's hf₀ hf₁ hf₂ hf₃ hg hg'
        𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ 𝔬ₑ 𝔬ₑ' p q r s, Int.cast_zero]) a b c

/-- **The integral Morse cup product is associative on cohomology.** Let `X₀`, `X₁`, `X₂`, `X₃`,
`Y` and `Y'` be Morse–Smale pseudo-gradients adapted to Morse functions `f₀`, `f₁`, `f₂`, `f₃`, `g`
and `g'` on a compact boundaryless manifold, with Morse–Smale triples `(X₀; Y, X₃)`, `(Y; X₁, X₂)`,
`(X₀; X₁, Y')` and `(Y'; X₂, X₃)`, and Morse–Smale for trees. Then for any orientation data, any
commutative ring `R`, and classes `α`, `β` and `γ` of degrees `i`, `j` and `k`,
`(α ∪ β) ∪ γ = α ∪ (β ∪ γ)` in the Morse cohomology of `f₀` with coefficients in `R`, the left side
bracketed through `g` and the right side through `g'`. -/
theorem IsMorseSmaleTriple.signedMorseCohomologyCupProduct_assoc
    {R : Type*} [CommRing R] {i j k m l n : ℕ} (him : i + j = m) (hmn : m + k = n)
    (hjl : j + k = l) (hln : i + l = n)
    (α : (h₁.signedMorseCochainComplex 𝔬₁ hf₁ R).homology i)
    (β : (h₂.signedMorseCochainComplex 𝔬₂ hf₂ R).homology j)
    (γ : (h₃.signedMorseCochainComplex 𝔬₃ hf₃ R).homology k) :
    signedMorseCohomologyCupProduct hX₀ hY hX₃ 𝔬₀ 𝔬ₑ 𝔬₃ hf₀ hg hf₃ R
        (hL.signedMorseDiagonalMap_comp_signedMorseBoundary h₀ hYs h₃ hf₀ hg hf₃ 𝔬₀ 𝔬ₑ 𝔬₃) h₀ hYs h₃
        m k n hmn
        (signedMorseCohomologyCupProduct hY hX₁ hX₂ 𝔬ₑ 𝔬₁ 𝔬₂ hg hf₁ hf₂ R
          (hL'.signedMorseDiagonalMap_comp_signedMorseBoundary hYs h₁ h₂ hg hf₁ hf₂ 𝔬ₑ 𝔬₁ 𝔬₂) hYs h₁
          h₂ i j m him α β) γ =
      signedMorseCohomologyCupProduct hX₀ hX₁ hY' 𝔬₀ 𝔬₁ 𝔬ₑ' hf₀ hf₁ hg' R
        (hR.signedMorseDiagonalMap_comp_signedMorseBoundary h₀ h₁ hY's hf₀ hf₁ hg' 𝔬₀ 𝔬₁ 𝔬ₑ') h₀ h₁
        hY's i l n hln α
        (signedMorseCohomologyCupProduct hY' hX₂ hX₃ 𝔬ₑ' 𝔬₂ 𝔬₃ hg' hf₂ hf₃ R
          (hR'.signedMorseDiagonalMap_comp_signedMorseBoundary hY's h₂ h₃ hg' hf₂ hf₃ 𝔬ₑ' 𝔬₂ 𝔬₃)
          hY's h₂ h₃ j k l hjl β γ) :=
  signedMorseCohomologyCupProduct_assoc_of_signedMorseTreeDefect_eq_zero _ _ _ _ h₀ h₁ h₂ h₃ hYs
    hY's (hX₀.signedMorseTreeSliceCount hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃)
    (fun p q r s _ ↦ by
      rw [h.signedMorseTreeDefect_eq_zero hL hL' hR hR' h₀ h₁ h₂ h₃ hYs hY's hf₀ hf₁ hf₂ hf₃ hg hg'
        𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ 𝔬ₑ 𝔬ₑ' p q r s, Int.cast_zero])
    him hmn hjl hln α β γ

end Associativity

end IsAdaptedPseudoGradient

end TauCeti
