/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.CrossingTime
import TauCeti.Data.Set.Card
import TauCeti.Geometry.Manifold.Boundary.EndpointCoordinate

/-!
# The integral Morse diagonal is a chain map

Let `f₀`, `f₁` and `f₂` be Morse functions on a compact boundaryless manifold `M`, with Morse–Smale
pseudo-gradients `X₀`, `X₁` and `X₂` adapted to them forming a Morse–Smale triple
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple`), and orientation data `𝔬₀`, `𝔬₁` and `𝔬₂`
orienting their unstable manifolds. The integral Morse diagonal
`Δ = TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalMap` counts with signs the Y-flow lines
from a critical point `p` of `f₀` to critical points `q` of `f₁` and `r` of `f₂`. By
`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalMap_comp_signedMorseBoundary_eq_iff`, it
commutes with the Koszul tensor differential, `Δ ∘ ∂₀ = (∂₁ ⊗ 1 + ε₁ ⊗ ∂₂) ∘ Δ` with
`ε₁ q = (-1) ^ ind q q`, exactly when for all `p`, `q` and `r` the signed counts of the Y-flow lines
broken at the root, at the first leaf and at the second leaf satisfy

`Σ root = Σ first leaf + (-1) ^ ind q Σ second leaf`.

This file proves that they do
(`IsMorseSmaleTriple.finsum_mem_morseRootBrokenDiagonalSign_eq_add_neg_one_pow_mul`), so the
integral Morse diagonal is a chain map over every commutative ring
(`IsMorseSmaleTriple.signedMorseDiagonalMap_comp_signedMorseBoundary`) and the integral Morse cup
product satisfies the Leibniz rule `δ(a ∪ b) = δa ∪ b + (a ∘ ε₁) ∪ δb`
(`IsMorseSmaleTriple.signedMorseCupProduct_comp_signedMorseBoundary`). This is the integral
refinement of `IsMorseSmaleTriple.morseDiagonalMap_comp_morseBoundary`.

For `ind p = ind q + ind r + 1`, the broken Y-flow lines are the endpoints of the compactified
one-dimensional Y-slice `S = W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`, built from records in
`M × M × M × M` in `TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.ChainMap`. The orientation of
`S` by `𝔬₀`, `𝔬₁` and `𝔬₂` (`TauCeti.IsAdaptedPseudoGradient.morseYSliceOrientation`) is given by
local coordinates (`IsMorseSmaleTriple.exists_isOrientingCoordinates`), and the oriented count of
the endpoints of a compact space oriented by coordinates
(`TauCeti.ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico`) gives
the identity, once a coordinate is found at each endpoint, compatible with those of `S`, with a
local maximum or minimum there according to the sign of the broken Y-flow line.

**The coordinate at an endpoint.** By
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.CrossingTime`, near a Y-flow line broken at the
root, of sign `ε`, the times `σ` at which the `X₀`-orbits of the points of `S` cross the level `c₀`
of the record tend to `-∞`, and `ε σ` orders `S` as its orientation does. The coordinate is then
`ε exp σ`, set to `0` at the endpoint, with a local minimum there when `ε = 1` and a local maximum
when `ε = -1`. Near a Y-flow line broken at the first leaf, of sign `ε`, the crossing times `τ` of
the level `c₁` along the orbits of `X₁` tend to `+∞` and `ε τ` orders `S`; the coordinate
`-ε exp (-τ)` has a local maximum when `ε = 1`. At the second leaf the same holds for the orbits of
`X₂`, with the sign `(-1) ^ ind q ε` in place of `ε`. So the outgoing endpoints are the Y-flow lines
broken at the root of sign `-1` and at the leaves of (Koszul-twisted) sign `1`, the incoming ones
the others, and their equal numbers give the identity.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple`:

* `finsum_mem_morseRootBrokenDiagonalSign_eq_add_neg_one_pow_mul`: the Y-flow lines broken at the
  root have the signed count of those broken at the first leaf plus `(-1) ^ ind q` times that of
  those broken at the second leaf.
* `signedMorseDiagonalMap_comp_signedMorseBoundary`: the integral Morse diagonal is a chain map
  for the Koszul tensor differential, over every commutative ring.
* `signedMorseCupProduct_comp_signedMorseBoundary`: the Leibniz rule of the integral Morse cup
  product.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 and Appendix A (the boundary of the
  one-dimensional moduli spaces of Y-flow lines, its orientation, and the Leibniz rule).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations and the signed count of the ends of the
  one-dimensional moduli spaces).
* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5 (the boundary points of a compact oriented one-manifold have signs adding up to zero).
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ : M → ℝ} {X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂}

namespace IsMorseSmaleTriple

/-! ### The compactified Y-slice oriented by coordinates -/

section Ends

variable (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (h₂ : hX₂.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
  (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
  (𝔬₂ : MorseOrientation f₂ X₂) {p : criticalPoints 𝓘(ℝ, E) f₀}
  {q : criticalPoints 𝓘(ℝ, E) f₁} {r : criticalPoints 𝓘(ℝ, E) f₂}
  (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
    manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r + 1)
  {c₀ c₁ c₂ : ℝ} (hc₀ : c₀ < f₀ p)
  (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀)
  (hc₁ : f₁ q < c₁) (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ q < f₁ x → c₁ < f₁ x)
  (hc₂ : f₂ r < c₂) (hgap₂ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₂, f₂ r < f₂ x → c₂ < f₂ x)

variable (hX₀ hX₁ hX₂) in
/-- The compactified one-dimensional Y-slice: the closure of the records
(`TauCeti.IsAdaptedPseudoGradient.yRecord`) of the points of
`W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`. -/
private noncomputable abbrev yRecordClosure (p q r : M) (c₀ c₁ c₂ : ℝ) : Set (M × M × M × M) :=
  closure (hX₀.yRecord hX₁ hX₂ c₀ c₁ c₂ '' hX₀.morseYSlice hX₁ hX₂ p q r)

variable (hX₀ hX₁ hX₂) in
/-- The records of the broken Y-flow lines, at the root, at the first leaf or at the second leaf. -/
private abbrev brokenRecords (p q r : M) (c₀ c₁ c₂ : ℝ) : Set (M × M × M × M) :=
  hX₀.rootBrokenRecords hX₁ hX₂ p q r c₀ c₁ c₂ ∪ hX₀.firstLeafBrokenRecords hX₁ hX₂ p q r c₀ c₁ c₂ ∪
    hX₀.secondLeafBrokenRecords hX₁ hX₂ p q r c₀ c₁ c₂

include hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ in
/-- The record of a broken Y-flow line does not have its second component in
`S = W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`: it lies on `W^u_{X₀}(a)` with `a ≠ p`, or on
`W^s_{X₁}(b)` with `b ≠ q`, or on `W^s_{X₂}(c)` with `c ≠ r`. -/
private theorem notMem_morseYSlice_of_mem_brokenRecords {w : M × M × M × M}
    (hw : w ∈ brokenRecords hX₀ hX₁ hX₂ p q r c₀ c₁ c₂) :
    w.2.1 ∉ hX₀.morseYSlice hX₁ hX₂ p q r := by
  intro hwS
  obtain ⟨hwp, hwq, hwr⟩ := (hX₀.mem_morseYSlice hX₁ hX₂).1 hwS
  rcases hw with (hw | hw) | hw
  · rw [hX₀.rootBrokenRecords_eq_image hX₁ hX₂ hc₀ hgap₀] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    obtain ⟨hpa, -, -, hy⟩ := (mem_morseRootBrokenDiagonalSet hX₀).1 hx
    exact (Flow.disjoint_unstableSet (x := (p : M)) (y := x.1)
      (fun hpa' ↦ by rw [hpa'] at hpa; omega)).notMem_of_mem_left hwp
      ((hX₀.mem_morseYSlice hX₁ hX₂).1 hy).1
  · rw [hX₀.firstLeafBrokenRecords_eq_image hX₁ hX₂ hc₁ hgap₁] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    obtain ⟨-, hbq, hy, -⟩ := (mem_morseFirstLeafBrokenDiagonalSet hX₁).1 hx
    exact (Flow.disjoint_stableSet (x := (x.1 : M)) (y := q)
      (fun hbq' ↦ by rw [hbq'] at hbq; omega)).notMem_of_mem_left
      ((hX₀.mem_morseYSlice hX₁ hX₂).1 hy).2.1 hwq
  · rw [hX₀.secondLeafBrokenRecords_eq_image hX₁ hX₂ hc₂ hgap₂] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    obtain ⟨-, hcr, hy, -⟩ := (mem_morseSecondLeafBrokenDiagonalSet hX₂).1 hx
    exact (Flow.disjoint_stableSet (x := (x.1 : M)) (y := r)
      (fun hcr' ↦ by rw [hcr'] at hcr; omega)).notMem_of_mem_left
      ((hX₀.mem_morseYSlice hX₁ hX₂).1 hy).2.2 hwr

include h h₀ h₁ h₂ hf₀ hf₁ hf₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ in
/-- **The records in the compactified Y-slice.** In the closure of the records of the points of
`S = W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`, the records whose second component lies in `S` form
an open set, on which a record is the record of its second component. The other records are those
of broken Y-flow lines, and near every record the other records have their second component in
`S`. -/
private theorem yRecords_facts :
    IsOpen {w : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ |
      (w : M × M × M × M).2.1 ∈ hX₀.morseYSlice hX₁ hX₂ p q r} ∧
    (∀ w : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂,
      (w : M × M × M × M).2.1 ∈ hX₀.morseYSlice hX₁ hX₂ p q r →
        (w : M × M × M × M) = hX₀.yRecord hX₁ hX₂ c₀ c₁ c₂ (w : M × M × M × M).2.1) ∧
    (∀ w : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂,
      (w : M × M × M × M) ∈ brokenRecords hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ ↔
        (w : M × M × M × M).2.1 ∉ hX₀.morseYSlice hX₁ hX₂ p q r) ∧
    ∀ x : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂,
      ∀ᶠ w : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ in 𝓝[≠] x,
        (w : M × M × M × M).2.1 ∈ hX₀.morseYSlice hX₁ hX₂ p q r := by
  set S := hX₀.morseYSlice hX₁ hX₂ p q r
  set P := hX₀.yRecord hX₁ hX₂ c₀ c₁ c₂ '' S
  have hcl := h.closure_yRecords_subset h₀ h₁ h₂ hf₀ hf₁ hf₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂
  have hB : ∀ w : closure P,
      (w : M × M × M × M) ∈ brokenRecords hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ ↔
        (w : M × M × M × M).2.1 ∉ S := fun w ↦
    ⟨notMem_morseYSlice_of_mem_brokenRecords hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂, fun hw ↦
      (hcl w.property).resolve_left fun ⟨x, hx, hxw⟩ ↦ hw (by rw [← hxw, yRecord_apply]; exact hx)⟩
  have hfin : ((↑) ⁻¹' brokenRecords hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ : Set (closure P)).Finite :=
    (h.finite_brokenRecords h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂).preimage
      Subtype.val_injective.injOn
  refine ⟨?_, fun w hw ↦ ?_, hB, fun x ↦ ?_⟩
  · have : {w : closure P | (w : M × M × M × M).2.1 ∈ S} =
        ((↑) ⁻¹' brokenRecords hX₀ hX₁ hX₂ p q r c₀ c₁ c₂)ᶜ := by
      ext w
      exact ((not_congr (hB w)).trans not_not).symm
    rw [this]
    exact hfin.isClosed.isOpen_compl
  · rcases hcl w.property with ⟨x, -, hxw⟩ | hw'
    · rw [← hxw]
      simp only [yRecord_apply]
    · exact absurd hw ((hB w).1 hw')
  · -- The other endpoints are finitely many, so they avoid a neighbourhood of `x`.
    have hBx := (hfin.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds fun hx ↦ hx.2 rfl
    filter_upwards [nhdsWithin_le_nhds hBx, self_mem_nhdsWithin] with w hw hwx
    by_contra hwS
    exact hw ⟨(hB w).2 hwS, hwx⟩

/-- Coordinates of the records near the records of points of
`S = W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`, read through functions `g z` on `M`: for each such
record `z`, the function `w ↦ g z.2.1 w.2.1` is continuous and injective on an open neighbourhood
`Uref z` of `z` made of records of points of `S`. -/
private abbrev IsRecordCoordinates (g : M → M → ℝ)
    (Uref : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ →
      Set (yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂)) : Prop :=
  ∀ z ∈ {w : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ |
      (w : M × M × M × M).2.1 ∈ hX₀.morseYSlice hX₁ hX₂ p q r},
    IsOpen (Uref z) ∧ z ∈ Uref z ∧
      Uref z ⊆ {w | (w : M × M × M × M).2.1 ∈ hX₀.morseYSlice hX₁ hX₂ p q r} ∧
      ContinuousOn (fun w : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ ↦
        g (z : M × M × M × M).2.1 (w : M × M × M × M).2.1) (Uref z) ∧
      InjOn (fun w : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ ↦
        g (z : M × M × M × M).2.1 (w : M × M × M × M).2.1) (Uref z)

/-- What the coordinate `ψ` at the record `x` of a broken Y-flow line says about its sign: at the
root, a local minimum for the sign `1` and a local maximum for `-1`; at the first leaf, a local
maximum for the sign `1` and a local minimum for `-1`; at the second leaf, the same for the sign
twisted by the Koszul sign `(-1) ^ ind q`. -/
private abbrev IsEndpointCoordinate (x : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂)
    (ψ : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ → ℝ) : Prop :=
  (∀ c ∈ morseRootBrokenDiagonalSet f₁ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₀ p q r,
    (x : M × M × M × M) = (hX₀.levelPoint c₀ c.2.1, c.2.2, hX₁.lowerLevelPoint c₁ c.2.2,
      hX₂.lowerLevelPoint c₂ c.2.2) →
    (hX₀.morseRootBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c = 1 → IsLocalMin ψ x) ∧
      (hX₀.morseRootBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c = -1 → IsLocalMax ψ x)) ∧
  (∀ c ∈ morseFirstLeafBrokenDiagonalSet f₀ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₁ p q r,
    (x : M × M × M × M) = (hX₀.upperLevelPoint c₀ c.2.1, c.2.1, hX₁.levelPoint c₁ c.2.2,
      hX₂.lowerLevelPoint c₂ c.2.1) →
    (hX₀.morseFirstLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c = 1 → IsLocalMax ψ x) ∧
      (hX₀.morseFirstLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c = -1 → IsLocalMin ψ x)) ∧
  ∀ c ∈ morseSecondLeafBrokenDiagonalSet f₀ f₁ (hX₀.morseYSlice hX₁ hX₂) hX₂ p q r,
    (x : M × M × M × M) = (hX₀.upperLevelPoint c₀ c.2.1, c.2.1, hX₁.lowerLevelPoint c₁ c.2.1,
      hX₂.levelPoint c₂ c.2.2) →
    ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
        hX₀.morseSecondLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c = 1 → IsLocalMax ψ x) ∧
      ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
        hX₀.morseSecondLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c = -1 → IsLocalMin ψ x)

include h h₂ hf₀ hf₂ in
/-- The sign of a Y-flow line broken at the second leaf, twisted by the Koszul sign `(-1) ^ ind q`,
is `±1`. -/
private theorem neg_one_pow_mul_morseSecondLeafBrokenDiagonalSign_eq_one_or_eq_neg_one
    {x : criticalPoints 𝓘(ℝ, E) f₂ × M × M}
    (hx : x ∈ morseSecondLeafBrokenDiagonalSet f₀ f₁ (hX₀.morseYSlice hX₁ hX₂) hX₂ p q r) :
    (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
        hX₀.morseSecondLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x = 1 ∨
      (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
        hX₀.morseSecondLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x = -1 := by
  rcases h.morseSecondLeafBrokenDiagonalSign_eq_one_or_eq_neg_one h₂ hf₀ hf₂ (𝔬₀ := 𝔬₀)
      (𝔬₁ := 𝔬₁) (𝔬₂ := 𝔬₂) hx with hs | hs <;>
    rcases neg_one_pow_eq_or ℤ (manifoldMorseIndex 𝓘(ℝ, E) f₁ q) with hk | hk <;>
    simp [hs, hk]

/-- A coordinate `ψ` of the compactified Y-slice near the record `x` of a broken Y-flow line:
continuous and injective on an open neighbourhood `V` of `x`, whose other points are records of
points of `S = W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`, near which `ψ` orders the records as the
functions `g` do. -/
private abbrev IsCoordinateNear (g : M → M → ℝ) (x : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂)
    (V : Set (yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂))
    (ψ : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ → ℝ) : Prop :=
  IsOpen V ∧ x ∈ V ∧ ContinuousOn ψ V ∧ InjOn ψ V ∧
    ∀ z ∈ V, z ≠ x → (z : M × M × M × M).2.1 ∈ hX₀.morseYSlice hX₁ hX₂ p q r ∧
      ∀ᶠ w in 𝓝 z, (ψ z < ψ w ↔ g (z : M × M × M × M).2.1 (z : M × M × M × M).2.1 <
        g (z : M × M × M × M).2.1 (w : M × M × M × M).2.1)

include h h₀ h₁ h₂ hf₀ hf₁ hf₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ in
/-- **The coordinate at a Y-flow line broken at the root.** Let `g z` be functions increasing along
the orientation of `S = W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`, whose pullbacks are coordinates of
the records near the records of points of `S`. At the record `x` of a Y-flow line broken at the
root, of sign `ε`, the crossing times `σ` of the level `c₀` along the orbits of `X₀` tend to `-∞`
and `ε σ` orders the records like `g`; the resulting coordinate has a local minimum at `x` if
`ε = 1` and a local maximum if `ε = -1`. -/
private theorem exists_coordinate_of_mem_morseRootBrokenDiagonalSet {g : M → M → ℝ}
    (hg : h.IsIncreasingAlongOrientation (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart q)
      (𝔬₂.coord_mfderiv_chart r) hf₀ (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r)
      (hind.trans (add_comm _ _)) g)
    {Uref : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ →
      Set (yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂)}
    (hUref : IsRecordCoordinates g Uref) (x : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂)
    (hx : (x : M × M × M × M).2.1 ∉ hX₀.morseYSlice hX₁ hX₂ p q r)
    {c : criticalPoints 𝓘(ℝ, E) f₀ × M × M}
    (hc : c ∈ morseRootBrokenDiagonalSet f₁ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₀ p q r)
    (hcx : (hX₀.levelPoint c₀ c.2.1, c.2.2, hX₁.lowerLevelPoint c₁ c.2.2,
      hX₂.lowerLevelPoint c₂ c.2.2) = (x : M × M × M × M)) :
    ∃ V ψ, IsCoordinateNear g x V ψ ∧
      (hX₀.morseRootBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c = 1 → IsLocalMin ψ x) ∧
      (hX₀.morseRootBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c = -1 → IsLocalMax ψ x) := by
  obtain ⟨hP'o, hrec, -, hsep⟩ :=
    yRecords_facts h h₀ h₁ h₂ hf₀ hf₁ hf₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂
  have hPR : ∀ w ∈ {w : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ |
      (w : M × M × M × M).2.1 ∈ hX₀.morseYSlice hX₁ hX₂ p q r},
      (w : M × M × M × M) ∈ hX₀.yRecord hX₁ hX₂ c₀ c₁ c₂ '' hX₀.morseYSlice hX₁ hX₂ p q r :=
    fun w hw ↦ (hrec w hw) ▸ mem_image_of_mem _ hw
  have hxs : (x : M × M × M × M) ∈ hX₀.rootBrokenRecords hX₁ hX₂ p q r c₀ c₁ c₂ :=
    (hX₀.rootBrokenRecords_eq_image hX₁ hX₂ hc₀ hgap₀).symm.subset (hcx ▸ mem_image_of_mem _ hc)
  obtain ⟨_, N, hN, δ, hδ, e, he⟩ := h.exists_homeomorph_Ico_of_mem_rootBrokenRecords h₀ h₁ h₂
    hf₀ hf₁ hf₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hxs
  have hA := tendsto_of_mem_morseRootBrokenDiagonalSet (c₁ := c₁) (c₂ := c₂) hc₀ hgap₀ hc
  have hB := eventually_eventually_mul_lt_iff_of_mem_morseRootBrokenDiagonalSet h h₀ hf₀ 𝔬₀ 𝔬₁
    𝔬₂ hind hc₀ hgap₀ (c₁ := c₁) (c₂ := c₂) hg hc
  rw [hcx] at hA hB
  have hε : (hX₀.morseRootBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c : ℝ) = 1 ∨
      (hX₀.morseRootBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c : ℝ) = -1 := by
    rcases h.morseRootBrokenDiagonalSign_eq_one_or_eq_neg_one h₀ hf₀ hc (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁)
      (𝔬₂ := 𝔬₂) with h' | h' <;> simp [h']
  obtain ⟨V, ψ, hVo, hxV, hψc, hψi, hψ, hmin, hmax⟩ :=
    exists_orientingCoordinate_of_tendsto_comp_atBot hP'o hx (hsep x) continuous_subtypeVal
      (π := fun w : M × M × M × M ↦ w.2.1) (continuous_fst.comp continuous_snd)
      hPR (fun _ hw ↦ hw)
      (fun z hz ↦ have ⟨hUo, hUm, _, hUc, hUi⟩ := hUref z hz; ⟨hUo, hUm, hUc, hUi⟩) hN hδ e he
      (κ := Flow.levelCrossingTime hX₀.flow f₀ c₀)
      (ε := hX₀.morseRootBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c)
      hε (.inl rfl)
      (hA.1.congr fun w ↦ (one_mul _).symm) (by
        filter_upwards [hA.2.2, hB] with w ⟨hwS, hwc⟩ hwB
        refine ⟨(hX₀.continuousOn_levelCrossingTime_unstableSet hc₀ hgap₀ _
          ⟨((hX₀.mem_morseYSlice hX₁ hX₂).1 hwS).1, hwc.trans hc₀⟩).mono_of_mem_nhdsWithin ?_,
          hwB⟩
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          ((hX₀.mdifferentiable.continuous.tendsto _).eventually (gt_mem_nhds (hwc.trans hc₀)))]
          with y hyS hy
        exact ⟨((hX₀.mem_morseYSlice hX₁ hX₂).1 hyS).1, hy⟩)
  exact ⟨V, ψ, ⟨hVo, hxV, hψc, hψi, hψ⟩, fun h' ↦ hmin (by simp [h']),
    fun h' ↦ hmax (by simp [h'])⟩

include h h₀ h₁ h₂ hf₀ hf₁ hf₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ in
/-- **The coordinate at a Y-flow line broken at the first leaf.** Let `g z` be functions increasing
along the orientation of `S = W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`, whose pullbacks are
coordinates of the records near the records of points of `S`. At the record `x` of a Y-flow line
broken at the first leaf, of sign `ε`, the crossing times `τ` of the level `c₁` along the orbits of
`X₁` tend to `∞` and `ε τ` orders the records like `g`; the resulting coordinate has a local
maximum at `x` if `ε = 1` and a local minimum if `ε = -1`. -/
private theorem exists_coordinate_of_mem_morseFirstLeafBrokenDiagonalSet {g : M → M → ℝ}
    (hg : h.IsIncreasingAlongOrientation (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart q)
      (𝔬₂.coord_mfderiv_chart r) hf₀ (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r)
      (hind.trans (add_comm _ _)) g)
    {Uref : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ →
      Set (yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂)}
    (hUref : IsRecordCoordinates g Uref) (x : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂)
    (hx : (x : M × M × M × M).2.1 ∉ hX₀.morseYSlice hX₁ hX₂ p q r)
    {c : criticalPoints 𝓘(ℝ, E) f₁ × M × M}
    (hc : c ∈ morseFirstLeafBrokenDiagonalSet f₀ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₁ p q r)
    (hcx : (hX₀.upperLevelPoint c₀ c.2.1, c.2.1, hX₁.levelPoint c₁ c.2.2,
      hX₂.lowerLevelPoint c₂ c.2.1) = (x : M × M × M × M)) :
    ∃ V ψ, IsCoordinateNear g x V ψ ∧
      (hX₀.morseFirstLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c = 1 → IsLocalMax ψ x) ∧
      (hX₀.morseFirstLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c = -1 → IsLocalMin ψ x) := by
  obtain ⟨hP'o, hrec, -, hsep⟩ :=
    yRecords_facts h h₀ h₁ h₂ hf₀ hf₁ hf₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂
  have hPR : ∀ w ∈ {w : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ |
      (w : M × M × M × M).2.1 ∈ hX₀.morseYSlice hX₁ hX₂ p q r},
      (w : M × M × M × M) ∈ hX₀.yRecord hX₁ hX₂ c₀ c₁ c₂ '' hX₀.morseYSlice hX₁ hX₂ p q r :=
    fun w hw ↦ (hrec w hw) ▸ mem_image_of_mem _ hw
  have hxs : (x : M × M × M × M) ∈ hX₀.firstLeafBrokenRecords hX₁ hX₂ p q r c₀ c₁ c₂ :=
    (hX₀.firstLeafBrokenRecords_eq_image hX₁ hX₂ hc₁ hgap₁).symm.subset
      (hcx ▸ mem_image_of_mem _ hc)
  obtain ⟨_, N, hN, δ, hδ, e, he⟩ := h.exists_homeomorph_Ico_of_mem_firstLeafBrokenRecords h₀ h₁
    h₂ hf₀ hf₁ hf₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hxs
  have hA := tendsto_of_mem_morseFirstLeafBrokenDiagonalSet (c₀ := c₀) (c₂ := c₂) hc₁ hgap₁ hc
  have hB := eventually_eventually_mul_lt_iff_of_mem_morseFirstLeafBrokenDiagonalSet h h₁ hf₀ hf₁
    𝔬₀ 𝔬₁ 𝔬₂ hind hc₁ hgap₁ (c₀ := c₀) (c₂ := c₂) hg hc
  rw [hcx] at hA hB
  have hε : (hX₀.morseFirstLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c : ℝ) = 1 ∨
      (hX₀.morseFirstLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c : ℝ) = -1 := by
    rcases h.morseFirstLeafBrokenDiagonalSign_eq_one_or_eq_neg_one h₁ hf₀ hf₁ hc (𝔬₀ := 𝔬₀)
      (𝔬₁ := 𝔬₁) (𝔬₂ := 𝔬₂) with h' | h' <;> simp [h']
  obtain ⟨V, ψ, hVo, hxV, hψc, hψi, hψ, hmin, hmax⟩ :=
    exists_orientingCoordinate_of_tendsto_comp_atBot hP'o hx (hsep x) continuous_subtypeVal
      (π := fun w : M × M × M × M ↦ w.2.1) (continuous_fst.comp continuous_snd)
      hPR (fun _ hw ↦ hw)
      (fun z hz ↦ have ⟨hUo, hUm, _, hUc, hUi⟩ := hUref z hz; ⟨hUo, hUm, hUc, hUi⟩) hN hδ e he
      (κ := Flow.levelCrossingTime hX₁.flow f₁ c₁)
      (ε := hX₀.morseFirstLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c)
      hε (.inr rfl)
      ((tendsto_neg_atTop_atBot.comp hA.1).congr fun w ↦ (neg_one_mul _).symm) (by
        filter_upwards [hA.2.2, hB] with w ⟨hwS, hwc⟩ hwB
        refine ⟨(hX₁.continuousOn_levelCrossingTime_stableSet hc₁ hgap₁ _
          ⟨((hX₀.mem_morseYSlice hX₁ hX₂).1 hwS).2.1, hc₁.trans hwc⟩).mono_of_mem_nhdsWithin ?_,
          hwB⟩
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          ((hX₁.mdifferentiable.continuous.tendsto _).eventually (lt_mem_nhds (hc₁.trans hwc)))]
          with y hyS hy
        exact ⟨((hX₀.mem_morseYSlice hX₁ hX₂).1 hyS).2.1, hy⟩)
  exact ⟨V, ψ, ⟨hVo, hxV, hψc, hψi, hψ⟩, fun h' ↦ hmax (by simp [h']),
    fun h' ↦ hmin (by simp [h'])⟩

include h h₀ h₁ h₂ hf₀ hf₁ hf₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ in
/-- **The coordinate at a Y-flow line broken at the second leaf.** Let `g z` be functions
increasing along the orientation of `S = W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`, whose pullbacks
are coordinates of the records near the records of points of `S`. At the record `x` of a Y-flow
line broken at the second leaf, of sign `ε`, the crossing times `τ` of the level `c₂` along the
orbits of `X₂` tend to `∞` and `(-1) ^ ind q ε τ` orders the records like `g`; the resulting
coordinate has a local maximum at `x` if `(-1) ^ ind q ε = 1` and a local minimum if it is `-1`. -/
private theorem exists_coordinate_of_mem_morseSecondLeafBrokenDiagonalSet {g : M → M → ℝ}
    (hg : h.IsIncreasingAlongOrientation (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart q)
      (𝔬₂.coord_mfderiv_chart r) hf₀ (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r)
      (hind.trans (add_comm _ _)) g)
    {Uref : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ →
      Set (yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂)}
    (hUref : IsRecordCoordinates g Uref) (x : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂)
    (hx : (x : M × M × M × M).2.1 ∉ hX₀.morseYSlice hX₁ hX₂ p q r)
    {c : criticalPoints 𝓘(ℝ, E) f₂ × M × M}
    (hc : c ∈ morseSecondLeafBrokenDiagonalSet f₀ f₁ (hX₀.morseYSlice hX₁ hX₂) hX₂ p q r)
    (hcx : (hX₀.upperLevelPoint c₀ c.2.1, c.2.1, hX₁.lowerLevelPoint c₁ c.2.1,
      hX₂.levelPoint c₂ c.2.2) = (x : M × M × M × M)) :
    ∃ V ψ, IsCoordinateNear g x V ψ ∧
      ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
        hX₀.morseSecondLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c = 1 → IsLocalMax ψ x) ∧
      ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
        hX₀.morseSecondLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c = -1 → IsLocalMin ψ x) := by
  obtain ⟨hP'o, hrec, -, hsep⟩ :=
    yRecords_facts h h₀ h₁ h₂ hf₀ hf₁ hf₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂
  have hPR : ∀ w ∈ {w : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ |
      (w : M × M × M × M).2.1 ∈ hX₀.morseYSlice hX₁ hX₂ p q r},
      (w : M × M × M × M) ∈ hX₀.yRecord hX₁ hX₂ c₀ c₁ c₂ '' hX₀.morseYSlice hX₁ hX₂ p q r :=
    fun w hw ↦ (hrec w hw) ▸ mem_image_of_mem _ hw
  have hxs : (x : M × M × M × M) ∈ hX₀.secondLeafBrokenRecords hX₁ hX₂ p q r c₀ c₁ c₂ :=
    (hX₀.secondLeafBrokenRecords_eq_image hX₁ hX₂ hc₂ hgap₂).symm.subset
      (hcx ▸ mem_image_of_mem _ hc)
  obtain ⟨_, N, hN, δ, hδ, e, he⟩ := h.exists_homeomorph_Ico_of_mem_secondLeafBrokenRecords h₀ h₁
    h₂ hf₀ hf₁ hf₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hxs
  have hA := tendsto_of_mem_morseSecondLeafBrokenDiagonalSet (c₀ := c₀) (c₁ := c₁) hc₂ hgap₂ hc
  have hB := eventually_eventually_mul_lt_iff_of_mem_morseSecondLeafBrokenDiagonalSet h h₂ hf₀
    hf₂ 𝔬₀ 𝔬₁ 𝔬₂ hind hc₂ hgap₂ (c₀ := c₀) (c₁ := c₁) hg hc
  rw [hcx] at hA hB
  have hε : (((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
        hX₀.morseSecondLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c : ℤ) : ℝ) = 1 ∨
      (((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
        hX₀.morseSecondLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c : ℤ) : ℝ) = -1 := by
    rcases neg_one_pow_mul_morseSecondLeafBrokenDiagonalSign_eq_one_or_eq_neg_one h h₂ hf₀ hf₂ 𝔬₀
      𝔬₁ 𝔬₂ hc with h' | h' <;> simp [h']
  obtain ⟨V, ψ, hVo, hxV, hψc, hψi, hψ, hmin, hmax⟩ :=
    exists_orientingCoordinate_of_tendsto_comp_atBot hP'o hx (hsep x) continuous_subtypeVal
      (π := fun w : M × M × M × M ↦ w.2.1) (continuous_fst.comp continuous_snd)
      hPR (fun _ hw ↦ hw)
      (fun z hz ↦ have ⟨hUo, hUm, _, hUc, hUi⟩ := hUref z hz; ⟨hUo, hUm, hUc, hUi⟩) hN hδ e he
      (κ := Flow.levelCrossingTime hX₂.flow f₂ c₂)
      (ε := ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
        hX₀.morseSecondLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c : ℤ))
      hε (.inr rfl)
      ((tendsto_neg_atTop_atBot.comp hA.1).congr fun w ↦ (neg_one_mul _).symm) (by
        filter_upwards [hA.2.2, hB] with w ⟨hwS, hwc⟩ hwB
        refine ⟨(hX₂.continuousOn_levelCrossingTime_stableSet hc₂ hgap₂ _
          ⟨((hX₀.mem_morseYSlice hX₁ hX₂).1 hwS).2.2, hc₂.trans hwc⟩).mono_of_mem_nhdsWithin ?_,
          hwB⟩
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          ((hX₂.mdifferentiable.continuous.tendsto _).eventually (lt_mem_nhds (hc₂.trans hwc)))]
          with y hyS hy
        exact ⟨((hX₀.mem_morseYSlice hX₁ hX₂).1 hyS).2.2, hy⟩)
  exact ⟨V, ψ, ⟨hVo, hxV, hψc, hψi, hψ⟩, fun h' ↦ hmax (by simp [h']),
    fun h' ↦ hmin (by simp [h'])⟩

include h h₀ h₁ h₂ hf₀ hf₁ hf₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ in
/-- **Coordinates at the endpoints of the compactified Y-slice.** Let `g z` be functions increasing
along the orientation of `S = W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)` at each point `z` of `S`,
whose pullbacks are coordinates of the records near the records of points of `S`. Every record `x`
whose second component is not in `S` has a coordinate `ψ`, continuous and injective near it,
ordering the records near every other nearby record `z` as `g z.2.1` does, with a local minimum or
maximum at `x` according to the sign of the broken Y-flow line it records. -/
private theorem exists_coordinate_of_notMem {g : M → M → ℝ}
    (hg : h.IsIncreasingAlongOrientation (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart q)
      (𝔬₂.coord_mfderiv_chart r) hf₀ (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r)
      (hind.trans (add_comm _ _)) g)
    {Uref : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ →
      Set (yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂)}
    (hUref : IsRecordCoordinates g Uref) (x : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂)
    (hx : (x : M × M × M × M).2.1 ∉ hX₀.morseYSlice hX₁ hX₂ p q r) :
    ∃ V ψ, IsCoordinateNear g x V ψ ∧ IsEndpointCoordinate 𝔬₀ 𝔬₁ 𝔬₂ x ψ := by
  have hR₀ := hX₀.rootBrokenRecords_eq_image hX₁ hX₂ (q := q) (r := r) (c₁ := c₁) (c₂ := c₂) hc₀
    hgap₀
  have hR₁ := hX₀.firstLeafBrokenRecords_eq_image hX₁ hX₂ (p := p) (r := r) (c₀ := c₀) (c₂ := c₂)
    hc₁ hgap₁
  have hR₂ := hX₀.secondLeafBrokenRecords_eq_image hX₁ hX₂ (p := p) (q := q) (c₀ := c₀) (c₁ := c₁)
    hc₂ hgap₂
  obtain ⟨hd₀₁, hd₂⟩ := hX₀.disjoint_brokenRecords hX₁ hX₂ p q r c₀ c₁ c₂
  -- A record lies in at most one of the three families of records of broken Y-flow lines.
  have hm₀ {c}
      (hc : c ∈ morseRootBrokenDiagonalSet f₁ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₀ p q r) :=
    hR₀.symm.subset (mem_image_of_mem _ hc)
  have hm₁ {c}
      (hc : c ∈ morseFirstLeafBrokenDiagonalSet f₀ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₁ p q r) :=
    hR₁.symm.subset (mem_image_of_mem _ hc)
  have hm₂ {c}
      (hc : c ∈ morseSecondLeafBrokenDiagonalSet f₀ f₁ (hX₀.morseYSlice hX₁ hX₂) hX₂ p q r) :=
    hR₂.symm.subset (mem_image_of_mem _ hc)
  obtain ⟨-, -, hBr, -⟩ :=
    yRecords_facts h h₀ h₁ h₂ hf₀ hf₁ hf₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂
  rcases (hBr x).2 hx with (hx₀ | hx₁) | hx₂
  · obtain ⟨c, hc, hcx⟩ := hR₀.subset hx₀
    obtain ⟨V, ψ, hψ, hmin, hmax⟩ := exists_coordinate_of_mem_morseRootBrokenDiagonalSet h h₀ h₁
      h₂ hf₀ hf₁ hf₂ 𝔬₀ 𝔬₁ 𝔬₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hg hUref x hx hc hcx
    refine ⟨V, ψ, hψ, fun c' hc' hc'x ↦ ?_, fun c' hc' hc'x ↦ ?_, fun c' hc' hc'x ↦ ?_⟩
    · obtain rfl : c' = c := hX₀.injOn_rootBrokenRecords hX₁ hX₂ hc₀ hgap₀ hc' hc
        (hc'x.symm.trans hcx.symm)
      exact ⟨hmin, hmax⟩
    · exact absurd hc'x (hd₀₁.ne_of_mem hx₀ (hm₁ hc'))
    · exact absurd hc'x (hd₂.ne_of_mem (.inl hx₀) (hm₂ hc'))
  · obtain ⟨c, hc, hcx⟩ := hR₁.subset hx₁
    obtain ⟨V, ψ, hψ, hmax, hmin⟩ := exists_coordinate_of_mem_morseFirstLeafBrokenDiagonalSet h h₀
      h₁ h₂ hf₀ hf₁ hf₂ 𝔬₀ 𝔬₁ 𝔬₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hg hUref x hx hc hcx
    refine ⟨V, ψ, hψ, fun c' hc' hc'x ↦ ?_, fun c' hc' hc'x ↦ ?_, fun c' hc' hc'x ↦ ?_⟩
    · exact absurd hc'x.symm (hd₀₁.ne_of_mem (hm₀ hc') hx₁)
    · obtain rfl : c' = c := hX₀.injOn_firstLeafBrokenRecords hX₁ hX₂ hc₁ hgap₁ hc' hc
        (hc'x.symm.trans hcx.symm)
      exact ⟨hmax, hmin⟩
    · exact absurd hc'x (hd₂.ne_of_mem (.inr hx₁) (hm₂ hc'))
  · obtain ⟨c, hc, hcx⟩ := hR₂.subset hx₂
    obtain ⟨V, ψ, hψ, hmax, hmin⟩ := exists_coordinate_of_mem_morseSecondLeafBrokenDiagonalSet h h₀
      h₁ h₂ hf₀ hf₁ hf₂ 𝔬₀ 𝔬₁ 𝔬₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hg hUref x hx hc hcx
    refine ⟨V, ψ, hψ, fun c' hc' hc'x ↦ ?_, fun c' hc' hc'x ↦ ?_, fun c' hc' hc'x ↦ ?_⟩
    · exact absurd hc'x.symm (hd₂.ne_of_mem (.inl (hm₀ hc')) hx₂)
    · exact absurd hc'x.symm (hd₂.ne_of_mem (.inr (hm₁ hc')) hx₂)
    · obtain rfl : c' = c := hX₀.injOn_secondLeafBrokenRecords hX₁ hX₂ hc₂ hgap₂ hc' hc
        (hc'x.symm.trans hcx.symm)
      exact ⟨hmax, hmin⟩

include h h₀ h₁ h₂ hf₀ hf₁ hf₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ in
/-- **The compactified Y-slice is oriented.** The closure of the records of the points of
`W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)` is oriented by coordinates
(`TauCeti.IsOrientingCoordinates`) extending the orientation of the Y-slice given by `𝔬₀`, `𝔬₁`
and `𝔬₂`. At the record of a broken Y-flow line, the coordinate has a local minimum or maximum
according to its sign. -/
private theorem exists_isOrientingCoordinates_yRecordClosure :
    ∃ (U : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ →
        Set (yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂))
      (φ : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ →
        yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ → ℝ),
      IsOrientingCoordinates U φ ∧ ∀ x : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂,
        (x : M × M × M × M).2.1 ∉ hX₀.morseYSlice hX₁ hX₂ p q r →
          IsEndpointCoordinate 𝔬₀ 𝔬₁ 𝔬₂ x (φ x) := by
  obtain ⟨hP'o, hrec, -, -⟩ :=
    yRecords_facts h h₀ h₁ h₂ hf₀ hf₁ hf₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂
  -- The orienting coordinates of the Y-slice, extended by `0` off it.
  obtain ⟨US, g, hg, hgp⟩ := exists_isOrientingCoordinates (𝔬₀.coord_mfderiv_chart p)
    (𝔬₁.coord_mfderiv_chart q) (𝔬₂.coord_mfderiv_chart r) h hf₀ (𝔬₀.orientation p)
    (𝔬₁.orientation q) (𝔬₂.orientation r) (hind.trans (add_comm _ _))
  classical
  set G : M → M → ℝ := fun z ↦
    if hz : z ∈ hX₀.morseYSlice hX₁ hX₂ p q r then g ⟨z, hz⟩ else fun _ ↦ 0 with hG_def
  have hG (z : M) (hz : z ∈ hX₀.morseYSlice hX₁ hX₂ p q r) : G z = g ⟨z, hz⟩ := by
    rw [hG_def]
    dsimp only
    split_ifs
    rfl
  have hgG : IsOrientingCoordinates US fun x z ↦ G x z := by
    convert hg using 3 with x z
    rw [hG x x.property]
  -- Read on the records, and completed by the coordinates at the endpoints.
  obtain ⟨Uref, hUref, hcoh⟩ := exists_pullback_orientingCoordinates
    (Y := yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂) (π := fun w ↦ (w : M × M × M × M).2.1) hgG
    (fun x z hz ↦ by rw [hG x x.property]; exact (hgp x z hz).1.continuousAt)
    ((continuous_fst.comp continuous_snd).comp continuous_subtypeVal) hP'o
    fun w hw w' hw' hww' ↦ by
      -- `hww'` equates the second components of `w` and `w'`.
      have hmid : (w : M × M × M × M).2.1 = (w' : M × M × M × M).2.1 := hww'
      exact Subtype.ext ((hrec w hw).trans (by rw [hmid]; exact (hrec w' hw').symm))
  refine exists_isOrientingCoordinates_of_forall_notMem hUref hcoh _ fun x hx ↦ ?_
  obtain ⟨V, ψ, ⟨hVo, hxV, hψc, hψi, hψ⟩, hQ⟩ := exists_coordinate_of_notMem h h₀ h₁ h₂ hf₀ hf₁
    hf₂ 𝔬₀ 𝔬₁ 𝔬₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂
    (isIncreasingAlongOrientation_of_forall_mem hg.mem hgp hG) hUref x hx
  exact ⟨V, ψ, hVo, hxV, hψc, hψi, hψ, hQ⟩

include h h₀ h₁ h₂ hf₀ hf₁ hf₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ in
/-- **Local models of the compactified Y-slice.** The closure of the records of the points of
`W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)` is compact; its points recording broken Y-flow lines have
half-open charts sending `0` to them, and the others have neighbourhoods homeomorphic to open sets
of `ℝ`. -/
private theorem yRecordClosure_localModels :
    CompactSpace (yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂) ∧
    (∀ x ∈ ((↑) ⁻¹' brokenRecords hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ :
        Set (yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂)),
      ∃ N ∈ 𝓝 x, ∃ (ε : ℝ) (hε : 0 < ε) (e : Ico (0 : ℝ) ε ≃ₜ N),
        (e ⟨0, left_mem_Ico.2 hε⟩ : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂) = x) ∧
    ∀ x ∉ ((↑) ⁻¹' brokenRecords hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ :
        Set (yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂)),
      ∃ N ∈ 𝓝 x, ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N) := by
  refine ⟨isCompact_iff_compactSpace.1 isClosed_closure.isCompact, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨_, N, hN, δ, hδ, e, he⟩ :=
      h.exists_homeomorph_Ico_of_mem_brokenRecords h₀ h₁ h₂ hf₀ hf₁ hf₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂
        hgap₂ hx
    exact ⟨N, hN, δ, hδ, e, he⟩
  · exact h.exists_nhds_homeomorph_of_mem_yRecords h₀ h₁ h₂ hf₀ hf₁ hf₂ hind hc₀ hgap₀ hc₁ hgap₁
      hc₂ hgap₂ x.property ((h.closure_yRecords_subset h₀ h₁ h₂ hf₀ hf₁ hf₂ hind hc₀ hgap₀ hc₁
        hgap₁ hc₂ hgap₂ x.property).resolve_right hx)

include h h₀ h₁ h₂ hf₀ hf₁ hf₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ in
/-- **Counting the records of broken Y-flow lines through the broken Y-flow lines.** If a predicate
`P` on the compactified Y-slice agrees, at the records of the Y-flow lines broken at the root, at
the first leaf and at the second leaf, with predicates `P₀`, `P₁` and `P₂` on these Y-flow lines,
then the records of broken Y-flow lines satisfying `P` are counted by the broken Y-flow lines
satisfying `P₀`, `P₁` or `P₂`. -/
private theorem ncard_sep_brokenRecords (P : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ → Prop)
    {P₀ : criticalPoints 𝓘(ℝ, E) f₀ × M × M → Prop} {P₁ : criticalPoints 𝓘(ℝ, E) f₁ × M × M → Prop}
    {P₂ : criticalPoints 𝓘(ℝ, E) f₂ × M × M → Prop}
    (hP₀ : ∀ y : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂,
      ∀ c ∈ morseRootBrokenDiagonalSet f₁ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₀ p q r,
      (y : M × M × M × M) = (hX₀.levelPoint c₀ c.2.1, c.2.2, hX₁.lowerLevelPoint c₁ c.2.2,
        hX₂.lowerLevelPoint c₂ c.2.2) → (P y ↔ P₀ c))
    (hP₁ : ∀ y : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂,
      ∀ c ∈ morseFirstLeafBrokenDiagonalSet f₀ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₁ p q r,
      (y : M × M × M × M) = (hX₀.upperLevelPoint c₀ c.2.1, c.2.1, hX₁.levelPoint c₁ c.2.2,
        hX₂.lowerLevelPoint c₂ c.2.1) → (P y ↔ P₁ c))
    (hP₂ : ∀ y : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂,
      ∀ c ∈ morseSecondLeafBrokenDiagonalSet f₀ f₁ (hX₀.morseYSlice hX₁ hX₂) hX₂ p q r,
      (y : M × M × M × M) = (hX₀.upperLevelPoint c₀ c.2.1, c.2.1, hX₁.lowerLevelPoint c₁ c.2.1,
        hX₂.levelPoint c₂ c.2.2) → (P y ↔ P₂ c)) :
    {y ∈ ((↑) ⁻¹' brokenRecords hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ :
        Set (yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂)) | P y}.ncard =
      {c ∈ morseRootBrokenDiagonalSet f₁ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₀ p q r | P₀ c}.ncard +
        {c ∈ morseFirstLeafBrokenDiagonalSet f₀ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₁ p q r |
          P₁ c}.ncard +
        {c ∈ morseSecondLeafBrokenDiagonalSet f₀ f₁ (hX₀.morseYSlice hX₁ hX₂) hX₂ p q r |
          P₂ c}.ncard := by
  have hS {p' q' r'} (hp' : manifoldMorseIndex 𝓘(ℝ, E) f₀ p' =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q' + manifoldMorseIndex 𝓘(ℝ, E) f₂ r') :=
    h.finite_morseYSlice h₀ h₁ h₂ hf₀ hf₁ hf₂ hp'.le
  have hR₀ := hX₀.rootBrokenRecords_eq_image hX₁ hX₂ (q := q) (r := r) (c₁ := c₁) (c₂ := c₂) hc₀
    hgap₀
  have hR₁ := hX₀.firstLeafBrokenRecords_eq_image hX₁ hX₂ (p := p) (r := r) (c₀ := c₀) (c₂ := c₂)
    hc₁ hgap₁
  have hR₂ := hX₀.secondLeafBrokenRecords_eq_image hX₁ hX₂ (p := p) (q := q) (c₀ := c₀) (c₁ := c₁)
    hc₂ hgap₂
  obtain ⟨hd₀₁, hd₂⟩ := hX₀.disjoint_brokenRecords hX₁ hX₂ p q r c₀ c₁ c₂
  have hfin := h.finite_brokenRecords h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂
  -- Every record of a broken Y-flow line lies in the compactified Y-slice.
  have hcl : brokenRecords hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ ⊆ yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ :=
    fun w hw ↦ (h.exists_homeomorph_Ico_of_mem_brokenRecords h₀ h₁ h₂ hf₀ hf₁ hf₂
      hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hw).1
  -- Split the records into those broken at the root or the first leaf, and at the second leaf.
  have hsplit : {y ∈ ((↑) ⁻¹' brokenRecords hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ :
      Set (yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂)) | P y} =
      {y ∈ ((↑) ⁻¹' (hX₀.rootBrokenRecords hX₁ hX₂ p q r c₀ c₁ c₂ ∪
          hX₀.firstLeafBrokenRecords hX₁ hX₂ p q r c₀ c₁ c₂) :
        Set (yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂)) | P y} ∪
      {y ∈ ((↑) ⁻¹' hX₀.secondLeafBrokenRecords hX₁ hX₂ p q r c₀ c₁ c₂ :
        Set (yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂)) | P y} := by
    rw [brokenRecords, preimage_union]
    exact sep_union
  have hfin' (t : Set (M × M × M × M)) (ht : t ⊆ brokenRecords hX₀ hX₁ hX₂ p q r c₀ c₁ c₂) :
      ({y ∈ ((↑) ⁻¹' t : Set (yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂)) | P y}).Finite :=
    ((hfin.subset ht).preimage Subtype.val_injective.injOn).subset (sep_subset _ _)
  have himage (t : Set (M × M × M × M)) (ht : t ⊆ brokenRecords hX₀ hX₁ hX₂ p q r c₀ c₁ c₂) :
      ((↑) : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ → M × M × M × M) '' ((↑) ⁻¹' t) = t := by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 (ht.trans hcl)]
  rw [hsplit, ncard_union_eq ((hd₂.preimage Subtype.val).mono (sep_subset _ _) (sep_subset _ _))
      (hfin' _ subset_union_left) (hfin' _ subset_union_right),
    ncard_sep_eq_add (ι := Subtype.val) Subtype.val_injective
      (finite_morseRootBrokenDiagonalSet h₀ hf₀ p q r fun _ ↦ hS)
      (finite_morseFirstLeafBrokenDiagonalSet h₁ hf₁ p q r fun _ ↦ hS)
      (hX₀.injOn_rootBrokenRecords hX₁ hX₂ hc₀ hgap₀)
      (hX₀.injOn_firstLeafBrokenRecords hX₁ hX₂ hc₁ hgap₁) (by rwa [← hR₀, ← hR₁])
      (by rw [himage (hX₀.rootBrokenRecords hX₁ hX₂ p q r c₀ c₁ c₂ ∪
        hX₀.firstLeafBrokenRecords hX₁ hX₂ p q r c₀ c₁ c₂) subset_union_left, hR₀, hR₁])
      (fun y _ c hc hyc ↦ hP₀ y c hc hyc) fun y _ c hc hyc ↦ hP₁ y c hc hyc,
    ncard_sep_eq (ι := Subtype.val) Subtype.val_injective
      (hX₀.injOn_secondLeafBrokenRecords hX₁ hX₂ hc₂ hgap₂)
      (by rw [himage (hX₀.secondLeafBrokenRecords hX₁ hX₂ p q r c₀ c₁ c₂) subset_union_right,
        hR₂]) fun y _ c hc hyc ↦ hP₂ y c hc hyc]

include h h₀ h₁ h₂ hf₀ hf₁ hf₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ in
/-- **The direction of the orientation at the broken Y-flow lines.** For coordinates `φ` orienting
the compactified Y-slice with the behaviour `IsEndpointCoordinate` at the records of broken Y-flow
lines, the coordinate `φ y` at such a record `y` has a local maximum exactly when the orientation
points out there: at the root for the sign `-1`, at the first leaf for the sign `1`, and at the
second leaf for the Koszul-twisted sign `1`; and a local minimum exactly in the other cases. -/
private theorem isLocalMax_iff_and_isLocalMin_iff_of_isEndpointCoordinate
    {U : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ →
      Set (yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂)}
    {φ : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ →
      yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ → ℝ}
    (hφ : IsOrientingCoordinates U φ) (hQ : ∀ x : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂,
      (x : M × M × M × M).2.1 ∉ hX₀.morseYSlice hX₁ hX₂ p q r →
        IsEndpointCoordinate 𝔬₀ 𝔬₁ 𝔬₂ x (φ x)) :
    (∀ y : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂,
      ∀ c ∈ morseRootBrokenDiagonalSet f₁ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₀ p q r,
      (y : M × M × M × M) = (hX₀.levelPoint c₀ c.2.1, c.2.2, hX₁.lowerLevelPoint c₁ c.2.2,
        hX₂.lowerLevelPoint c₂ c.2.2) →
      (IsLocalMax (φ y) y ↔ hX₀.morseRootBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c = -1) ∧
        (IsLocalMin (φ y) y ↔ hX₀.morseRootBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c = 1)) ∧
    (∀ y : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂,
      ∀ c ∈ morseFirstLeafBrokenDiagonalSet f₀ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₁ p q r,
      (y : M × M × M × M) = (hX₀.upperLevelPoint c₀ c.2.1, c.2.1, hX₁.levelPoint c₁ c.2.2,
        hX₂.lowerLevelPoint c₂ c.2.1) →
      (IsLocalMax (φ y) y ↔ hX₀.morseFirstLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c = 1) ∧
        (IsLocalMin (φ y) y ↔
          hX₀.morseFirstLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c = -1)) ∧
    ∀ y : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂,
      ∀ c ∈ morseSecondLeafBrokenDiagonalSet f₀ f₁ (hX₀.morseYSlice hX₁ hX₂) hX₂ p q r,
      (y : M × M × M × M) = (hX₀.upperLevelPoint c₀ c.2.1, c.2.1, hX₁.lowerLevelPoint c₁ c.2.1,
        hX₂.levelPoint c₂ c.2.2) →
      (IsLocalMax (φ y) y ↔ (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
          hX₀.morseSecondLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c = 1) ∧
        (IsLocalMin (φ y) y ↔ (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
          hX₀.morseSecondLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c = -1) := by
  obtain ⟨-, hBm, hXm⟩ :=
    yRecordClosure_localModels h h₀ h₁ h₂ hf₀ hf₁ hf₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂
  -- At the record `y` of a broken Y-flow line, a local maximum of `φ y` excludes a local minimum,
  -- so the conditions forcing either one characterize them.
  have hdir (y : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂)
      (hy : (y : M × M × M × M) ∈ brokenRecords hX₀ hX₁ hX₂ p q r c₀ c₁ c₂) {A A' : Prop}
      (hAA : A ∨ A') (hA : A → IsLocalMax (φ y) y) (hA' : A' → IsLocalMin (φ y) y) :=
    hφ.isLocalMax_iff_and_isLocalMin_iff_of_forall_exists_homeomorph_Ico (Module.finrank_self ℝ)
      hBm hXm (x := y) hy hAA hA hA'
  have hQ' (y : yRecordClosure hX₀ hX₁ hX₂ p q r c₀ c₁ c₂)
      (hy : (y : M × M × M × M) ∈ brokenRecords hX₀ hX₁ hX₂ p q r c₀ c₁ c₂) :=
    hQ y (notMem_morseYSlice_of_mem_brokenRecords hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hy)
  refine ⟨fun y c hc hyc ↦ ?_, fun y c hc hyc ↦ ?_, fun y c hc hyc ↦ ?_⟩
  · have hy : (y : M × M × M × M) ∈ brokenRecords hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ := .inl (.inl
      (hyc ▸ (hX₀.rootBrokenRecords_eq_image hX₁ hX₂ hc₀ hgap₀).symm.subset
        (mem_image_of_mem _ hc)))
    obtain ⟨hmin, hmax⟩ := (hQ' y hy).1 c hc hyc
    exact hdir y hy (h.morseRootBrokenDiagonalSign_eq_one_or_eq_neg_one h₀ hf₀ hc).symm hmax hmin
  · have hy : (y : M × M × M × M) ∈ brokenRecords hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ := .inl (.inr
      (hyc ▸ (hX₀.firstLeafBrokenRecords_eq_image hX₁ hX₂ hc₁ hgap₁).symm.subset
        (mem_image_of_mem _ hc)))
    obtain ⟨hmax, hmin⟩ := (hQ' y hy).2.1 c hc hyc
    exact hdir y hy (h.morseFirstLeafBrokenDiagonalSign_eq_one_or_eq_neg_one h₁ hf₀ hf₁ hc) hmax
      hmin
  · have hy : (y : M × M × M × M) ∈ brokenRecords hX₀ hX₁ hX₂ p q r c₀ c₁ c₂ := .inr
      (hyc ▸ (hX₀.secondLeafBrokenRecords_eq_image hX₁ hX₂ hc₂ hgap₂).symm.subset
        (mem_image_of_mem _ hc))
    obtain ⟨hmax, hmin⟩ := (hQ' y hy).2.2 c hc hyc
    exact hdir y hy (neg_one_pow_mul_morseSecondLeafBrokenDiagonalSign_eq_one_or_eq_neg_one h h₂
      hf₀ hf₂ 𝔬₀ 𝔬₁ 𝔬₂ hc) hmax hmin

include h h₀ h₁ h₂ hf₀ hf₁ hf₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ in
/-- **The oriented count of the broken Y-flow lines.** The Y-flow lines broken at the root of sign
`-1`, at the first leaf of sign `1` and at the second leaf of Koszul-twisted sign
`(-1) ^ ind q ε = 1`, where the orientation of the compactified Y-slice points out, are as many as
the others, where it points in. -/
private theorem ncard_add_ncard_add_ncard_eq :
    {c ∈ morseRootBrokenDiagonalSet f₁ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₀ p q r |
          hX₀.morseRootBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c = -1}.ncard +
        {c ∈ morseFirstLeafBrokenDiagonalSet f₀ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₁ p q r |
          hX₀.morseFirstLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c = 1}.ncard +
        {c ∈ morseSecondLeafBrokenDiagonalSet f₀ f₁ (hX₀.morseYSlice hX₁ hX₂) hX₂ p q r |
          (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
            hX₀.morseSecondLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c = 1}.ncard =
      {c ∈ morseRootBrokenDiagonalSet f₁ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₀ p q r |
          hX₀.morseRootBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c = 1}.ncard +
        {c ∈ morseFirstLeafBrokenDiagonalSet f₀ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₁ p q r |
          hX₀.morseFirstLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c = -1}.ncard +
        {c ∈ morseSecondLeafBrokenDiagonalSet f₀ f₁ (hX₀.morseYSlice hX₁ hX₂) hX₂ p q r |
          (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
            hX₀.morseSecondLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r c = -1}.ncard := by
  obtain ⟨_, hBm, hXm⟩ :=
    yRecordClosure_localModels h h₀ h₁ h₂ hf₀ hf₁ hf₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂
  obtain ⟨U, φ, hφ, hQ⟩ := exists_isOrientingCoordinates_yRecordClosure h h₀ h₁ h₂ hf₀ hf₁ hf₂ 𝔬₀
    𝔬₁ 𝔬₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂
  obtain ⟨h₀', h₁', h₂'⟩ := isLocalMax_iff_and_isLocalMin_iff_of_isEndpointCoordinate h h₀ h₁ h₂
    hf₀ hf₁ hf₂ 𝔬₀ 𝔬₁ 𝔬₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hφ hQ
  -- Count the local maxima and the local minima at the endpoints through the broken Y-flow lines.
  rw [← ncard_sep_brokenRecords h h₀ h₁ h₂ hf₀ hf₁ hf₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂
      (fun y ↦ IsLocalMax (φ y) y) (fun y c hc hyc ↦ (h₀' y c hc hyc).1)
      (fun y c hc hyc ↦ (h₁' y c hc hyc).1) fun y c hc hyc ↦ (h₂' y c hc hyc).1,
    ← ncard_sep_brokenRecords h h₀ h₁ h₂ hf₀ hf₁ hf₂ hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂
      (fun y ↦ IsLocalMin (φ y) y) (fun y c hc hyc ↦ (h₀' y c hc hyc).2)
      (fun y c hc hyc ↦ (h₁' y c hc hyc).2) fun y c hc hyc ↦ (h₂' y c hc hyc).2]
  exact ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico
    (Module.finrank_self ℝ) hBm hXm hφ

end Ends

/-! ### The signed counts of broken Y-flow lines -/

variable (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (h₂ : hX₂.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
  (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
  (𝔬₂ : MorseOrientation f₂ X₂)
include h h₀ h₁ h₂ hf₀ hf₁ hf₂

/-- **Broken Y-flow lines cancel with signs.** Let `(X₀, X₁, X₂)` be a Morse–Smale triple of
Morse–Smale pseudo-gradients adapted to Morse functions on a compact boundaryless manifold, with
orientation data `𝔬₀`, `𝔬₁` and `𝔬₂`. Between any critical points `p` of `f₀`, `q` of `f₁` and `r`
of `f₂`, the signs of the Y-flow lines broken at the root sum to the sum of the signs of those
broken at the first leaf plus `(-1) ^ ind q` times the sum of the signs of those broken at the
second leaf. When `ind p = ind q + ind r + 1` these Y-flow lines are the endpoints of the
compactified one-dimensional Y-slice `W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`, oriented by `𝔬₀`,
`𝔬₁` and `𝔬₂`, and the (Koszul-twisted) sign of each says whether the orientation points into the
Y-slice or out of it there. -/
theorem finsum_mem_morseRootBrokenDiagonalSign_eq_add_neg_one_pow_mul
    (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
    (r : criticalPoints 𝓘(ℝ, E) f₂) :
    ∑ᶠ x ∈ morseRootBrokenDiagonalSet f₁ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₀ p q r,
        hX₀.morseRootBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x =
      ∑ᶠ x ∈ morseFirstLeafBrokenDiagonalSet f₀ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₁ p q r,
          hX₀.morseFirstLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x +
        (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
          ∑ᶠ x ∈ morseSecondLeafBrokenDiagonalSet f₀ f₁ (hX₀.morseYSlice hX₁ hX₂) hX₂ p q r,
            hX₀.morseSecondLeafBrokenDiagonalSign hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r x := by
  by_cases hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
    manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r + 1
  swap
  · -- Without an index drop by one, no Y-flow line breaks.
    have hroot : morseRootBrokenDiagonalSet f₁ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₀ p q r = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ by
        obtain ⟨hp, hq, -⟩ := (mem_morseRootBrokenDiagonalSet hX₀).1 hx
        omega
    have hfirst : morseFirstLeafBrokenDiagonalSet f₀ f₂ (hX₀.morseYSlice hX₁ hX₂) hX₁ p q r = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ by
        obtain ⟨hp, hq, -⟩ := (mem_morseFirstLeafBrokenDiagonalSet hX₁).1 hx
        omega
    have hsecond :
        morseSecondLeafBrokenDiagonalSet f₀ f₁ (hX₀.morseYSlice hX₁ hX₂) hX₂ p q r = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ by
        obtain ⟨hp, hq, -⟩ := (mem_morseSecondLeafBrokenDiagonalSet hX₂).1 hx
        omega
    simp [hroot, hfirst, hsecond]
  -- Record the points of the Y-slice on levels `c₀` below `p`, `c₁` above `q` and `c₂` above `r`,
  -- and count the endpoints of the compactified Y-slice with their orientation.
  obtain ⟨c₀, hc₀, hgap₀⟩ := hf₀.exists_lt_forall_lt (f₀ p)
  obtain ⟨c₁, hc₁, hgap₁⟩ := hf₁.exists_gt_forall_gt (f₁ q)
  obtain ⟨c₂, hc₂, hgap₂⟩ := hf₂.exists_gt_forall_gt (f₂ r)
  have hcount := ncard_add_ncard_add_ncard_eq h h₀ h₁ h₂ hf₀ hf₁ hf₂ 𝔬₀ 𝔬₁ 𝔬₂ hind hc₀ hgap₀ hc₁
    hgap₁ hc₂ hgap₂
  have hS {p' q' r'} (hp' : manifoldMorseIndex 𝓘(ℝ, E) f₀ p' =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q' + manifoldMorseIndex 𝓘(ℝ, E) f₂ r') :=
    h.finite_morseYSlice h₀ h₁ h₂ hf₀ hf₁ hf₂ hp'.le
  have hfs₂ := finite_morseSecondLeafBrokenDiagonalSet h₂ hf₂ p q r fun _ ↦ hS
  rw [finsum_mem_eq_ncard_sub_ncard (finite_morseRootBrokenDiagonalSet h₀ hf₀ p q r fun _ ↦ hS)
      fun x hx ↦ h.morseRootBrokenDiagonalSign_eq_one_or_eq_neg_one h₀ hf₀ hx,
    finsum_mem_eq_ncard_sub_ncard (finite_morseFirstLeafBrokenDiagonalSet h₁ hf₁ p q r fun _ ↦ hS)
      fun x hx ↦ h.morseFirstLeafBrokenDiagonalSign_eq_one_or_eq_neg_one h₁ hf₀ hf₁ hx,
    mul_finsum_mem' _ _ hfs₂, finsum_mem_eq_ncard_sub_ncard hfs₂ fun x hx ↦
      neg_one_pow_mul_morseSecondLeafBrokenDiagonalSign_eq_one_or_eq_neg_one h h₂ hf₀ hf₂ 𝔬₀ 𝔬₁ 𝔬₂
        hx]
  omega

/-- **The integral Morse diagonal is a chain map.** For a Morse–Smale triple `(X₀, X₁, X₂)` of
Morse–Smale pseudo-gradients adapted to Morse functions on a compact boundaryless manifold, and any
orientation data, the integral Morse diagonal `Δ` with coefficients in any commutative ring `R`
commutes with the Koszul tensor differential: `Δ ∘ ∂₀ = (∂₁ ⊗ 1 + ε₁ ⊗ ∂₂) ∘ Δ`, where
`ε₁ : q ↦ (-1) ^ ind q • q`. -/
theorem signedMorseDiagonalMap_comp_signedMorseBoundary {R : Type*} [CommRing R] :
    hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
      ((hX₁.signedMorseBoundary 𝔬₁ hf₁ R).rTensor _ + TensorProduct.map
        (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
          (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap
        (hX₂.signedMorseBoundary 𝔬₂ hf₂ R)) ∘ₗ
        hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R :=
  (signedMorseDiagonalMap_comp_signedMorseBoundary_eq_iff h₀ hf₀ h₁ hf₁ h₂ hf₂
    fun _ _ _ hpqr ↦ h.finite_morseYSlice h₀ h₁ h₂ hf₀ hf₁ hf₂ hpqr.le).2 fun p q r ↦ by
      rw [h.finsum_mem_morseRootBrokenDiagonalSign_eq_add_neg_one_pow_mul h₀ h₁ h₂ hf₀ hf₁ hf₂ 𝔬₀
        𝔬₁ 𝔬₂ p q r, add_sub_cancel_left, sub_self, Int.cast_zero]

/-- **The Leibniz rule of the integral Morse cup product.** For a Morse–Smale triple
`(X₀, X₁, X₂)` of Morse–Smale pseudo-gradients adapted to Morse functions on a compact boundaryless
manifold, and any orientation data, the integral cup product with coefficients in any commutative
ring `R` satisfies `δ(a ∪ b) = δa ∪ b + (a ∘ ε₁) ∪ δb` for all linear forms `a` and `b` on the Morse
chains, where `δa = a ∘ ∂` is the Morse coboundary and `ε₁ : q ↦ (-1) ^ ind q • q` the Koszul
sign. -/
theorem signedMorseCupProduct_comp_signedMorseBoundary {R : Type*} [CommRing R]
    (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R)
    (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R) :
    hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R a b ∘ₗ
        hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
      hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R
          (a ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ R) b +
        hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R
          (a ∘ₗ (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
            (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap)
          (b ∘ₗ hX₂.signedMorseBoundary 𝔬₂ hf₂ R) :=
  (signedMorseCupProduct_comp_signedMorseBoundary_eq_iff_signedMorseDiagonalMap_comp_eq hf₁ hf₂
    hf₀).2 (h.signedMorseDiagonalMap_comp_signedMorseBoundary h₀ h₁ h₂ hf₀ hf₁ hf₂ 𝔬₀ 𝔬₁ 𝔬₂) a b

end IsMorseSmaleTriple

end IsAdaptedPseudoGradient

end TauCeti
