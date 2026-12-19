/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Basic
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Basic
import TauCeti.Data.Set.Card
import TauCeti.LinearAlgebra.DirectSum.Finsupp

/-!
# The continuation homotopy of the mod-two Morse cup product

Let `f₀`, `f₁` and `f₂` be Morse functions on a compact boundaryless manifold `M`, with
pseudo-gradients `X₀`, `X₁` and `X₂` adapted to them, and let `g₀`, `g₁` and `g₂` be a second triple
of Morse functions, with pseudo-gradients `Y₀`, `Y₁` and `Y₂`. Each triple has a mod-two Morse cup
product (`TauCeti.morseCupProduct`), counting the Y-flow lines of a slice family: `S` for the first
triple and `S'` for the second. Fields `V₀`, `V₁` and `V₂` on `M × ℝ` have continuation maps
`Φᵢ = TauCeti.morseContinuationMap` from the mod-two Morse chains of `fᵢ` to those of `gᵢ`. The cup
product is natural under continuation on cohomology: for linear forms `a` and `b` on the Morse
chains of `g₁` and `g₂`, the forms `(a ∪' b) ∘ Φ₀` and `(a ∘ Φ₁) ∪ (b ∘ Φ₂)` on the Morse chains
of `f₀` differ by a coboundary when `a` and `b` are cocycles. This file develops the chain homotopy
between them, which counts Y-flow lines along which the continuation moves from the root to the
leaves.

**Continuation Y-flow lines.** In a one-parameter family of Y-shaped flow lines, the root edge
changes from `X₀` to `Y₀` along a continuation, and the two leaf edges change from `X₁` to `Y₁` and
from `X₂` to `Y₂`; the parameter slides the three continuations along the edges, from far out on the
root, before the vertex, at one end of the family, to far out on the leaves, after the vertex, at
the other. Such a flow line runs from a critical point `p` of `f₀` to critical points
`q` and `r` of `g₁` and `g₂`, and for generic data these flow lines form a manifold of dimension
`ind p - ind q - ind r + 1`, finite when `ind p + 1 = ind q + ind r`. As for the Morse diagonal
(`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Basic`), this file develops, for an arbitrary
family `T : M → M → M → Set β` of such slices, the part of the argument that does not depend on what
the slices are.

**The continuation homotopy.** The **continuation homotopy**
`K = TauCeti.morseCupContinuationHomotopy f₀ hg₁ hg₂ T` is the bilinear map sending linear forms `a`
and `b` on the mod-two Morse chains of `g₁` and `g₂` to the linear form on those of `f₀` whose value
at `p` is the sum, over the pairs `(q, r)` with `ind q + ind r = ind p + 1`, of the number of points
of `T p q r` modulo two times `a q * b r` (`TauCeti.morseCupContinuationHomotopy_apply_single`). It
lowers the total degree by one.

**Ends of the family.** For `ind p = ind q + ind r` the continuation Y-flow lines form a
one-dimensional space, whose ends are of five kinds:

* at the end of the family where the continuations sit at the root
  (`TauCeti.morseRootContinuationDiagonalSet`): a trajectory of `V₀` from `p` to a critical point
  `p'` of `g₀` of the same index, followed by a point of `S' p' q r`; they count the coefficients of
  `(a ∪' b) ∘ Φ₀`;
* at the end where they sit at the leaves (`TauCeti.morseLeafContinuationDiagonalSet`): a point of
  `S p q' r'`, for critical points `q'` and `r'` of `f₁` and `f₂` of the indices of `q` and `r`,
  followed by trajectories of `V₁` from `q'` to `q` and of `V₂` from `r'` to `r`; they count the
  coefficients of `(a ∘ Φ₁) ∪ (b ∘ Φ₂)`;
* broken at the root (`TauCeti.morseRootBrokenCupContinuationSet`), counting `K(a, b) ∘ ∂₀`;
* broken at the first or second leaf (`TauCeti.morseFirstLeafBrokenCupContinuationSet`,
  `TauCeti.morseSecondLeafBrokenCupContinuationSet`), counting `K(a ∘ ∂₁', b)` and
  `K(a, b ∘ ∂₂')` for the Morse boundaries `∂₁'` and `∂₂'` of `Y₁` and `Y₂`.

When the slices are finite, the continuation homotopy therefore satisfies

`(a ∪' b) ∘ Φ₀ + (a ∘ Φ₁) ∪ (b ∘ Φ₂) = K(a, b) ∘ ∂₀ + K(a ∘ ∂₁', b) + K(a, b ∘ ∂₂')`

for all linear forms `a` and `b` exactly when the ends of the five kinds are evenly many in total
(`TauCeti.morseCupProduct_comp_morseContinuationMap_add_eq_iff`). Over `ZMod 2` the signs of the
homotopy formula play no role. Only the pseudo-gradients `X₀`, `Y₁` and `Y₂` enter through their
Morse boundaries, so only they are assumed Morse–Smale. The geometric half, that for the geometric
slices the ends are those of compactified one-dimensional spaces of continuation Y-flow lines and so
come in pairs, needs the compactness and gluing of these spaces and is not proved here. Given it,
the formula makes `(a ∪' b) ∘ Φ₀` and `(a ∘ Φ₁) ∪ (b ∘ Φ₂)` differ by the coboundary
`K(a, b) ∘ ∂₀` for cocycles `a` and `b`, which is the naturality of the cup product under
continuation on cohomology.

## Main declarations

* `TauCeti.morseCupContinuationCoeff`, `TauCeti.morseCupContinuationHomotopy`: the coefficients of
  the continuation homotopy of a slice family, and the homotopy.
* `TauCeti.morseRootContinuationDiagonalSet`, `TauCeti.morseLeafContinuationDiagonalSet`: the ends
  of the family where the continuations sit at the root and at the leaves.
* `TauCeti.morseRootBrokenCupContinuationSet`, `TauCeti.morseFirstLeafBrokenCupContinuationSet`,
  `TauCeti.morseSecondLeafBrokenCupContinuationSet`: the continuation Y-flow lines broken at the
  root and at the leaves.
* `TauCeti.morseCupProduct_comp_morseContinuationMap_add_eq_iff`: the continuation homotopy formula
  holds exactly when the ends are evenly many.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4 (continuation maps and their chain homotopies count the ends
  of one-parameter families of trajectories).
* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  arXiv:1611.07916, §§1–5 (Y-flow lines with perturbed edges and the independence of the Morse cup
  product from its data).
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {α β : Type*}

/-! ### The continuation homotopy -/

section Definitions

variable {f₀ f₁ f₂ g₀ g₁ g₂ : M → ℝ} {S S' : M → M → M → Set α} {T : M → M → M → Set β}
  {V₀ V₁ V₂ : (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z}

variable (f₀ g₁ g₂ T) in
/-- The coefficient of `(q, r)` in the continuation homotopy of the slice family `T` at `p`, for
critical points `p`, `q` and `r` of `f₀`, `g₁` and `g₂`: the number of points of `T p q r` modulo
two when `ind p + 1 = ind q + ind r`, and `0` otherwise. It is a count of continuation Y-flow lines
only when `T p q r` is finite; an infinite slice contributes `0`. -/
noncomputable def morseCupContinuationCoeff (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) g₁) (r : criticalPoints 𝓘(ℝ, E) g₂) : ZMod 2 :=
  if manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 =
      manifoldMorseIndex 𝓘(ℝ, E) g₁ q + manifoldMorseIndex 𝓘(ℝ, E) g₂ r then
    (T p q r).ncard
  else 0

/-- When `ind p + 1 = ind q + ind r`, the coefficient of the continuation homotopy is the number of
points of the slice modulo two. -/
theorem morseCupContinuationCoeff_eq_ncard {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) g₁} {r : criticalPoints 𝓘(ℝ, E) g₂}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 =
      manifoldMorseIndex 𝓘(ℝ, E) g₁ q + manifoldMorseIndex 𝓘(ℝ, E) g₂ r) :
    morseCupContinuationCoeff f₀ g₁ g₂ T p q r = (T p q r).ncard :=
  ite_eq_left hind

/-- When `ind p + 1 ≠ ind q + ind r`, the coefficient of the continuation homotopy vanishes. -/
@[simp]
theorem morseCupContinuationCoeff_eq_zero_of_manifoldMorseIndex_ne
    {p : criticalPoints 𝓘(ℝ, E) f₀} {q : criticalPoints 𝓘(ℝ, E) g₁}
    {r : criticalPoints 𝓘(ℝ, E) g₂}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 ≠
      manifoldMorseIndex 𝓘(ℝ, E) g₁ q + manifoldMorseIndex 𝓘(ℝ, E) g₂ r) :
    morseCupContinuationCoeff f₀ g₁ g₂ T p q r = 0 :=
  ite_eq_right hind

/-! ### The ends of the family -/

variable (g₀) in
/-- The continuation Y-flow lines from `p` to `q` and `r` at the end of the family where the
continuations sit at the root: triples `(p', z, y)` of a critical point `p'` of `g₀` with
`ind p = ind p'` and `ind p' = ind q + ind r`, a point `z` on the middle level of the trajectories
of `V₀` from `(p, 0)` to `(p', 1)`, and a point `y` of the slice `S' p' q r`. -/
def morseRootContinuationDiagonalSet (V₀ : (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z)
    (S' : M → M → M → Set α) (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) g₁)
    (r : criticalPoints 𝓘(ℝ, E) g₂) : Set (criticalPoints 𝓘(ℝ, E) g₀ × M × α) :=
  {x | manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) g₀ x.1 ∧
    manifoldMorseIndex 𝓘(ℝ, E) g₀ x.1 =
      manifoldMorseIndex 𝓘(ℝ, E) g₁ q + manifoldMorseIndex 𝓘(ℝ, E) g₂ r ∧
    x.2.1 ∈ morseContinuationSlice V₀ p x.1 ∧ x.2.2 ∈ S' x.1 q r}

/-- Membership in the set of continuation Y-flow lines with the continuations at the root. -/
@[simp]
theorem mem_morseRootContinuationDiagonalSet {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) g₁} {r : criticalPoints 𝓘(ℝ, E) g₂}
    {x : criticalPoints 𝓘(ℝ, E) g₀ × M × α} :
    x ∈ morseRootContinuationDiagonalSet g₀ V₀ S' p q r ↔
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) g₀ x.1 ∧
        manifoldMorseIndex 𝓘(ℝ, E) g₀ x.1 =
          manifoldMorseIndex 𝓘(ℝ, E) g₁ q + manifoldMorseIndex 𝓘(ℝ, E) g₂ r ∧
        x.2.1 ∈ morseContinuationSlice V₀ p x.1 ∧ x.2.2 ∈ S' x.1 q r :=
  Iff.rfl

variable (f₁ f₂) in
/-- The continuation Y-flow lines from `p` to `q` and `r` at the end of the family where the
continuations sit at the leaves: triples `((q', r'), y, (z₁, z₂))` of critical points `q'` and `r'`
of `f₁` and `f₂` with `ind p = ind q' + ind r'`, `ind q' = ind q` and `ind r' = ind r`, a point `y`
of the slice `S p q' r'`, and points `z₁` and `z₂` on the middle levels of the trajectories of `V₁`
from `(q', 0)` to `(q, 1)` and of `V₂` from `(r', 0)` to `(r, 1)`. -/
def morseLeafContinuationDiagonalSet (S : M → M → M → Set α)
    (V₁ V₂ : (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z) (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) g₁) (r : criticalPoints 𝓘(ℝ, E) g₂) :
    Set ((criticalPoints 𝓘(ℝ, E) f₁ × criticalPoints 𝓘(ℝ, E) f₂) × α × (M × M)) :=
  {x | manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ x.1.1 + manifoldMorseIndex 𝓘(ℝ, E) f₂ x.1.2 ∧
    (manifoldMorseIndex 𝓘(ℝ, E) f₁ x.1.1 = manifoldMorseIndex 𝓘(ℝ, E) g₁ q ∧
      manifoldMorseIndex 𝓘(ℝ, E) f₂ x.1.2 = manifoldMorseIndex 𝓘(ℝ, E) g₂ r) ∧
    x.2.1 ∈ S p x.1.1 x.1.2 ∧
    x.2.2 ∈ morseContinuationSlice V₁ x.1.1 q ×ˢ morseContinuationSlice V₂ x.1.2 r}

/-- Membership in the set of continuation Y-flow lines with the continuations at the leaves. -/
@[simp]
theorem mem_morseLeafContinuationDiagonalSet {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) g₁} {r : criticalPoints 𝓘(ℝ, E) g₂}
    {x : (criticalPoints 𝓘(ℝ, E) f₁ × criticalPoints 𝓘(ℝ, E) f₂) × α × (M × M)} :
    x ∈ morseLeafContinuationDiagonalSet f₁ f₂ S V₁ V₂ p q r ↔
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
          manifoldMorseIndex 𝓘(ℝ, E) f₁ x.1.1 + manifoldMorseIndex 𝓘(ℝ, E) f₂ x.1.2 ∧
        (manifoldMorseIndex 𝓘(ℝ, E) f₁ x.1.1 = manifoldMorseIndex 𝓘(ℝ, E) g₁ q ∧
          manifoldMorseIndex 𝓘(ℝ, E) f₂ x.1.2 = manifoldMorseIndex 𝓘(ℝ, E) g₂ r) ∧
        x.2.1 ∈ S p x.1.1 x.1.2 ∧ x.2.2.1 ∈ morseContinuationSlice V₁ x.1.1 q ∧
          x.2.2.2 ∈ morseContinuationSlice V₂ x.1.2 r :=
  Iff.rfl

variable [CompactSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]

variable (f₀) in
/-- **The continuation homotopy** of a slice family `T`: the bilinear map sending linear forms `a`
and `b` on the mod-two Morse chains of `g₁` and `g₂` to the linear form on those of `f₀` whose value
at a critical point `p` is the sum, over the pairs `(q, r)` with `ind q + ind r = ind p + 1`, of the
number of points of `T p q r` modulo two times `a q * b r`
(`TauCeti.morseCupContinuationHomotopy_apply_single`), an infinite slice counting `0`. It is the
cup product `LinearMap.cupProduct` along the map sending `p` to the sum of the tensors `q ⊗ r`
weighted by `TauCeti.morseCupContinuationCoeff`. -/
noncomputable def morseCupContinuationHomotopy (hg₁ : IsMorse 𝓘(ℝ, E) g₁)
    (hg₂ : IsMorse 𝓘(ℝ, E) g₂) (T : M → M → M → Set β) :
    ((criticalPoints 𝓘(ℝ, E) g₁ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2]
      ((criticalPoints 𝓘(ℝ, E) g₂ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2]
        ((criticalPoints 𝓘(ℝ, E) f₀ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
  haveI := hg₁.finite_criticalPoints.to_subtype
  haveI := hg₂.finite_criticalPoints.to_subtype
  LinearMap.cupProduct <| (finsuppTensorFinsupp' (ZMod 2) _ _).symm.toLinearMap ∘ₗ
    Finsupp.linearCombination (ZMod 2) fun p ↦
      Finsupp.ofSupportFinite (fun x ↦ morseCupContinuationCoeff f₀ g₁ g₂ T p x.1 x.2) (toFinite _)

/-- **The continuation homotopy on a critical point.** The value of `K(a, b)` at a critical point
`p` of `f₀` is the sum, over the critical points `q` and `r` of `g₁` and `g₂`, of the coefficient
`morseCupContinuationCoeff` times `a q * b r`. -/
theorem morseCupContinuationHomotopy_apply_single [Fintype (criticalPoints 𝓘(ℝ, E) g₁)]
    [Fintype (criticalPoints 𝓘(ℝ, E) g₂)] (hg₁ : IsMorse 𝓘(ℝ, E) g₁) (hg₂ : IsMorse 𝓘(ℝ, E) g₂)
    (a : (criticalPoints 𝓘(ℝ, E) g₁ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (b : (criticalPoints 𝓘(ℝ, E) g₂ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (p : criticalPoints 𝓘(ℝ, E) f₀) :
    morseCupContinuationHomotopy f₀ hg₁ hg₂ T a b (Finsupp.single p 1) =
      ∑ q, ∑ r, morseCupContinuationCoeff f₀ g₁ g₂ T p q r *
        (a (Finsupp.single q 1) * b (Finsupp.single r 1)) := by
  rw [morseCupContinuationHomotopy, LinearMap.cupProduct_apply_eq_sum, Fintype.sum_prod_type]
  simp [Finsupp.ofSupportFinite_coe]

/-- **Finitely many continuation Y-flow lines with the continuations at the root**, when the
middle-level slices of `V₀` between critical points of equal index and the slices `S' p' q r` with
`ind p' = ind q + ind r` are finite. -/
theorem finite_morseRootContinuationDiagonalSet (hg₀ : IsMorse 𝓘(ℝ, E) g₀)
    (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) g₁)
    (r : criticalPoints 𝓘(ℝ, E) g₂)
    (hV₀ : ∀ p' : criticalPoints 𝓘(ℝ, E) g₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) g₀ p' → (morseContinuationSlice V₀ p p').Finite)
    (hS' : ∀ p' : criticalPoints 𝓘(ℝ, E) g₀, manifoldMorseIndex 𝓘(ℝ, E) g₀ p' =
      manifoldMorseIndex 𝓘(ℝ, E) g₁ q + manifoldMorseIndex 𝓘(ℝ, E) g₂ r → (S' p' q r).Finite) :
    (morseRootContinuationDiagonalSet g₀ V₀ S' p q r).Finite := by
  have := hg₀.finite_criticalPoints.to_subtype
  exact finite_setOf_and_and_mem_and_mem hV₀ hS'

/-- **Finitely many continuation Y-flow lines with the continuations at the leaves**, when the
slices `S p q' r'` with `ind p = ind q' + ind r'` and the middle-level slices of `V₁` and `V₂`
between critical points of equal index are finite. -/
theorem finite_morseLeafContinuationDiagonalSet (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) g₁)
    (r : criticalPoints 𝓘(ℝ, E) g₂)
    (hS : ∀ (q' : criticalPoints 𝓘(ℝ, E) f₁) (r' : criticalPoints 𝓘(ℝ, E) f₂),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
        manifoldMorseIndex 𝓘(ℝ, E) f₁ q' + manifoldMorseIndex 𝓘(ℝ, E) f₂ r' → (S p q' r').Finite)
    (hV₁ : ∀ q' : criticalPoints 𝓘(ℝ, E) f₁, manifoldMorseIndex 𝓘(ℝ, E) f₁ q' =
      manifoldMorseIndex 𝓘(ℝ, E) g₁ q → (morseContinuationSlice V₁ q' q).Finite)
    (hV₂ : ∀ r' : criticalPoints 𝓘(ℝ, E) f₂, manifoldMorseIndex 𝓘(ℝ, E) f₂ r' =
      manifoldMorseIndex 𝓘(ℝ, E) g₂ r → (morseContinuationSlice V₂ r' r).Finite) :
    (morseLeafContinuationDiagonalSet f₁ f₂ S V₁ V₂ p q r).Finite := by
  have := hf₁.finite_criticalPoints.to_subtype
  have := hf₂.finite_criticalPoints.to_subtype
  exact finite_setOf_and_and_mem_and_mem
    (P := fun y : criticalPoints 𝓘(ℝ, E) f₁ × criticalPoints 𝓘(ℝ, E) f₂ ↦
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
        manifoldMorseIndex 𝓘(ℝ, E) f₁ y.1 + manifoldMorseIndex 𝓘(ℝ, E) f₂ y.2)
    (Q := fun y ↦ manifoldMorseIndex 𝓘(ℝ, E) f₁ y.1 = manifoldMorseIndex 𝓘(ℝ, E) g₁ q ∧
      manifoldMorseIndex 𝓘(ℝ, E) f₂ y.2 = manifoldMorseIndex 𝓘(ℝ, E) g₂ r)
    (fun y h ↦ hS y.1 y.2 h) fun y h ↦ (hV₁ y.1 h.1).prod (hV₂ y.2 h.2)

/-- **`(a ∪' b) ∘ Φ₀` counts continuation Y-flow lines with the continuations at the root.** When
they are finitely many, the value of `(a ∪' b) ∘ Φ₀` at `p`, for the cup product of `S'` and the
continuation map `Φ₀` of `V₀`, is the sum over `(q, r)` of their number modulo two times
`a q * b r`. -/
theorem morseCupProduct_apply_morseContinuationMap_single (hg₀ : IsMorse 𝓘(ℝ, E) g₀)
    (hg₁ : IsMorse 𝓘(ℝ, E) g₁) (hg₂ : IsMorse 𝓘(ℝ, E) g₂) [Fintype (criticalPoints 𝓘(ℝ, E) g₁)]
    [Fintype (criticalPoints 𝓘(ℝ, E) g₂)]
    (a : (criticalPoints 𝓘(ℝ, E) g₁ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (b : (criticalPoints 𝓘(ℝ, E) g₂ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) (p : criticalPoints 𝓘(ℝ, E) f₀)
    (hfin : ∀ (q : criticalPoints 𝓘(ℝ, E) g₁) (r : criticalPoints 𝓘(ℝ, E) g₂),
      (morseRootContinuationDiagonalSet g₀ V₀ S' p q r).Finite) :
    morseCupProduct g₀ hg₁ hg₂ S' a b (morseContinuationMap f₀ hg₀ V₀ (Finsupp.single p 1)) =
      ∑ q : criticalPoints 𝓘(ℝ, E) g₁, ∑ r : criticalPoints 𝓘(ℝ, E) g₂,
        ((morseRootContinuationDiagonalSet g₀ V₀ S' p q r).ncard : ZMod 2) *
          (a (Finsupp.single q 1) * b (Finsupp.single r 1)) := by
  classical
  have := hg₀.finite_criticalPoints.to_subtype
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) g₀)
  -- Expand the continuation of `p` in the critical points `p'` of `g₀`.
  simp_rw [apply_morseContinuationMap_single hg₀, smul_eq_mul, morseCupProduct_apply_single,
    Fintype.sum_prod_type]
  -- Sort the continuation Y-flow lines by the critical point `p'` of `g₀` at which the root
  -- continuation ends.
  have key (q : criticalPoints 𝓘(ℝ, E) g₁) (r : criticalPoints 𝓘(ℝ, E) g₂) :
      ((morseRootContinuationDiagonalSet g₀ V₀ S' p q r).ncard : ZMod 2) =
        ∑ p', morseContinuationCoeff f₀ g₀ V₀ p p' * morseDiagonalCoeff g₀ g₁ g₂ S' p' q r :=
    natCast_ncard_setOf_and_and_mem_and_mem
      (P := fun p' : criticalPoints 𝓘(ℝ, E) g₀ ↦
        manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) g₀ p')
      (Q := fun p' ↦ manifoldMorseIndex 𝓘(ℝ, E) g₀ p' =
        manifoldMorseIndex 𝓘(ℝ, E) g₁ q + manifoldMorseIndex 𝓘(ℝ, E) g₂ r)
      (A := (morseContinuationSlice V₀ p ·)) (B := (S' · q r))
      (fun _ ↦ morseContinuationCoeff_eq_ncard)
      (fun _ ↦ morseContinuationCoeff_eq_zero_of_manifoldMorseIndex_ne)
      (fun _ ↦ morseDiagonalCoeff_eq_ncard)
      (fun _ ↦ morseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne) (hfin q r)
  -- Distribute the products over the sums.
  simp only [key, Finset.sum_mul, Finset.mul_sum]
  -- Reorder the sums on the left from `p', q, r` to `q, r, p'`, the nesting on the right.
  refine (Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  exact Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦
    by ring

/-- **`(a ∘ Φ₁) ∪ (b ∘ Φ₂)` counts continuation Y-flow lines with the continuations at the
leaves.** When they are finitely many, the value of `(a ∘ Φ₁) ∪ (b ∘ Φ₂)` at `p`, for the cup
product of `S` and the continuation maps `Φ₁` and `Φ₂` of `V₁` and `V₂`, is the sum over `(q, r)` of
their number modulo two times `a q * b r`. -/
theorem morseCupProduct_comp_morseContinuationMap_apply_single (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hg₁ : IsMorse 𝓘(ℝ, E) g₁) (hg₂ : IsMorse 𝓘(ℝ, E) g₂)
    [Fintype (criticalPoints 𝓘(ℝ, E) g₁)] [Fintype (criticalPoints 𝓘(ℝ, E) g₂)]
    (a : (criticalPoints 𝓘(ℝ, E) g₁ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (b : (criticalPoints 𝓘(ℝ, E) g₂ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) (p : criticalPoints 𝓘(ℝ, E) f₀)
    (hfin : ∀ (q : criticalPoints 𝓘(ℝ, E) g₁) (r : criticalPoints 𝓘(ℝ, E) g₂),
      (morseLeafContinuationDiagonalSet f₁ f₂ S V₁ V₂ p q r).Finite) :
    morseCupProduct f₀ hf₁ hf₂ S (a ∘ₗ morseContinuationMap f₁ hg₁ V₁)
        (b ∘ₗ morseContinuationMap f₂ hg₂ V₂) (Finsupp.single p 1) =
      ∑ q : criticalPoints 𝓘(ℝ, E) g₁, ∑ r : criticalPoints 𝓘(ℝ, E) g₂,
        ((morseLeafContinuationDiagonalSet f₁ f₂ S V₁ V₂ p q r).ncard : ZMod 2) *
          (a (Finsupp.single q 1) * b (Finsupp.single r 1)) := by
  classical
  have := hf₁.finite_criticalPoints.to_subtype
  have := hf₂.finite_criticalPoints.to_subtype
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₁)
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₂)
  -- Expand the continuations of the leaf critical points `q'` and `r'` of `f₁` and `f₂`.
  rw [morseCupProduct_apply_single]
  simp_rw [LinearMap.comp_apply, apply_morseContinuationMap_single hg₁,
    apply_morseContinuationMap_single hg₂, smul_eq_mul, Finset.sum_mul_sum]
  -- Sort the continuation Y-flow lines by the pair `(q', r')` of critical points at which the leaf
  -- continuations start.
  have key (q : criticalPoints 𝓘(ℝ, E) g₁) (r : criticalPoints 𝓘(ℝ, E) g₂) :
      ((morseLeafContinuationDiagonalSet f₁ f₂ S V₁ V₂ p q r).ncard : ZMod 2) =
        ∑ y : criticalPoints 𝓘(ℝ, E) f₁ × criticalPoints 𝓘(ℝ, E) f₂,
          morseDiagonalCoeff f₀ f₁ f₂ S p y.1 y.2 *
            (morseContinuationCoeff f₁ g₁ V₁ y.1 q * morseContinuationCoeff f₂ g₂ V₂ y.2 r) :=
    natCast_ncard_setOf_and_and_mem_and_mem
      (P := fun y : criticalPoints 𝓘(ℝ, E) f₁ × criticalPoints 𝓘(ℝ, E) f₂ ↦
        manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
          manifoldMorseIndex 𝓘(ℝ, E) f₁ y.1 + manifoldMorseIndex 𝓘(ℝ, E) f₂ y.2)
      (Q := fun y ↦ manifoldMorseIndex 𝓘(ℝ, E) f₁ y.1 = manifoldMorseIndex 𝓘(ℝ, E) g₁ q ∧
        manifoldMorseIndex 𝓘(ℝ, E) f₂ y.2 = manifoldMorseIndex 𝓘(ℝ, E) g₂ r)
      (A := fun y ↦ S p y.1 y.2)
      (B := fun y ↦ morseContinuationSlice V₁ y.1 q ×ˢ morseContinuationSlice V₂ y.2 r)
      (fun _ ↦ morseDiagonalCoeff_eq_ncard)
      (fun _ ↦ morseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne)
      (fun _ h ↦ by
        rw [morseContinuationCoeff_eq_ncard h.1, morseContinuationCoeff_eq_ncard h.2, ncard_prod,
          Nat.cast_mul])
      (fun _ h ↦ by
        rcases not_and_or.1 h with h | h
        · rw [morseContinuationCoeff_eq_zero_of_manifoldMorseIndex_ne h, zero_mul]
        · rw [morseContinuationCoeff_eq_zero_of_manifoldMorseIndex_ne h, mul_zero])
      (hfin q r)
  -- Distribute the products over the sums.
  simp only [key, Finset.sum_mul, Finset.mul_sum]
  -- Reorder the sums on the left from `(q', r'), q, r` to `q, r, (q', r')`, the nesting on the
  -- right.
  refine (Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  exact Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦
    by ring

end Definitions

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ g₀ g₁ g₂ : M → ℝ} {X₀ Y₁ Y₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {S S' : M → M → M → Set α} {T : M → M → M → Set β}
  {V₀ V₁ V₂ : (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z}

/-! ### Broken continuation Y-flow lines -/

section BrokenSets

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hY₁ : IsAdaptedPseudoGradient g₁ Y₁)
  (hY₂ : IsAdaptedPseudoGradient g₂ Y₂)

variable (g₁ g₂ T) in
/-- The continuation Y-flow lines of the slice family `T` from `p` to `q` and `r` broken at the
root: triples `(p', z, y)` of a critical point `p'` of `f₀` with `ind p = ind p' + 1` and
`ind p' + 1 = ind q + ind r`, a point `z` on the middle-level slice of the trajectories of `X₀` from
`p` to `p'`, and a point `y` of the slice `T p' q r`. -/
def morseRootBrokenCupContinuationSet (p q r : M) : Set (criticalPoints 𝓘(ℝ, E) f₀ × M × β) :=
  {x | manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ x.1 + 1 ∧
    manifoldMorseIndex 𝓘(ℝ, E) f₀ x.1 + 1 =
      manifoldMorseIndex 𝓘(ℝ, E) g₁ q + manifoldMorseIndex 𝓘(ℝ, E) g₂ r ∧
    x.2.1 ∈ hX₀.morseTrajectorySlice p x.1 ∧ x.2.2 ∈ T x.1 q r}

/-- Membership in the set of continuation Y-flow lines broken at the root. -/
@[simp]
theorem mem_morseRootBrokenCupContinuationSet {p q r : M}
    {x : criticalPoints 𝓘(ℝ, E) f₀ × M × β} :
    x ∈ morseRootBrokenCupContinuationSet g₁ g₂ T hX₀ p q r ↔
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ x.1 + 1 ∧
        manifoldMorseIndex 𝓘(ℝ, E) f₀ x.1 + 1 =
          manifoldMorseIndex 𝓘(ℝ, E) g₁ q + manifoldMorseIndex 𝓘(ℝ, E) g₂ r ∧
        x.2.1 ∈ hX₀.morseTrajectorySlice p x.1 ∧ x.2.2 ∈ T x.1 q r :=
  Iff.rfl

variable (f₀ g₂ T) in
/-- The continuation Y-flow lines of the slice family `T` from `p` to `q` and `r` broken at the
first leaf: triples `(q', y, z)` of a critical point `q'` of `g₁` with `ind p + 1 = ind q' + ind r`
and `ind q' = ind q + 1`, a point `y` of the slice `T p q' r`, and a point `z` on the middle-level
slice of the trajectories of `Y₁` from `q'` to `q`. -/
def morseFirstLeafBrokenCupContinuationSet (p q r : M) :
    Set (criticalPoints 𝓘(ℝ, E) g₁ × β × M) :=
  {x | manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 =
      manifoldMorseIndex 𝓘(ℝ, E) g₁ x.1 + manifoldMorseIndex 𝓘(ℝ, E) g₂ r ∧
    manifoldMorseIndex 𝓘(ℝ, E) g₁ x.1 = manifoldMorseIndex 𝓘(ℝ, E) g₁ q + 1 ∧
    x.2.1 ∈ T p x.1 r ∧ x.2.2 ∈ hY₁.morseTrajectorySlice x.1 q}

/-- Membership in the set of continuation Y-flow lines broken at the first leaf. -/
@[simp]
theorem mem_morseFirstLeafBrokenCupContinuationSet {p q r : M}
    {x : criticalPoints 𝓘(ℝ, E) g₁ × β × M} :
    x ∈ morseFirstLeafBrokenCupContinuationSet f₀ g₂ T hY₁ p q r ↔
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 =
          manifoldMorseIndex 𝓘(ℝ, E) g₁ x.1 + manifoldMorseIndex 𝓘(ℝ, E) g₂ r ∧
        manifoldMorseIndex 𝓘(ℝ, E) g₁ x.1 = manifoldMorseIndex 𝓘(ℝ, E) g₁ q + 1 ∧
        x.2.1 ∈ T p x.1 r ∧ x.2.2 ∈ hY₁.morseTrajectorySlice x.1 q :=
  Iff.rfl

variable (f₀ g₁ T) in
/-- The continuation Y-flow lines of the slice family `T` from `p` to `q` and `r` broken at the
second leaf: triples `(r', y, z)` of a critical point `r'` of `g₂` with `ind p + 1 = ind q + ind r'`
and `ind r' = ind r + 1`, a point `y` of the slice `T p q r'`, and a point `z` on the middle-level
slice of the trajectories of `Y₂` from `r'` to `r`. -/
def morseSecondLeafBrokenCupContinuationSet (p q r : M) :
    Set (criticalPoints 𝓘(ℝ, E) g₂ × β × M) :=
  {x | manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 =
      manifoldMorseIndex 𝓘(ℝ, E) g₁ q + manifoldMorseIndex 𝓘(ℝ, E) g₂ x.1 ∧
    manifoldMorseIndex 𝓘(ℝ, E) g₂ x.1 = manifoldMorseIndex 𝓘(ℝ, E) g₂ r + 1 ∧
    x.2.1 ∈ T p q x.1 ∧ x.2.2 ∈ hY₂.morseTrajectorySlice x.1 r}

/-- Membership in the set of continuation Y-flow lines broken at the second leaf. -/
@[simp]
theorem mem_morseSecondLeafBrokenCupContinuationSet {p q r : M}
    {x : criticalPoints 𝓘(ℝ, E) g₂ × β × M} :
    x ∈ morseSecondLeafBrokenCupContinuationSet f₀ g₁ T hY₂ p q r ↔
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 =
          manifoldMorseIndex 𝓘(ℝ, E) g₁ q + manifoldMorseIndex 𝓘(ℝ, E) g₂ x.1 ∧
        manifoldMorseIndex 𝓘(ℝ, E) g₂ x.1 = manifoldMorseIndex 𝓘(ℝ, E) g₂ r + 1 ∧
        x.2.1 ∈ T p q x.1 ∧ x.2.2 ∈ hY₂.morseTrajectorySlice x.1 r :=
  Iff.rfl

end BrokenSets

section Finite

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hY₁ : IsAdaptedPseudoGradient g₁ Y₁}
  {hY₂ : IsAdaptedPseudoGradient g₂ Y₂}

/-- **Finitely many continuation Y-flow lines broken at the root**, when the slices `T p' q r` with
`ind p' + 1 = ind q + ind r` are finite. -/
theorem finite_morseRootBrokenCupContinuationSet (h₀ : hX₀.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) g₁) (r : criticalPoints 𝓘(ℝ, E) g₂)
    (hT : ∀ p' : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ p' + 1 =
      manifoldMorseIndex 𝓘(ℝ, E) g₁ q + manifoldMorseIndex 𝓘(ℝ, E) g₂ r → (T p' q r).Finite) :
    (morseRootBrokenCupContinuationSet g₁ g₂ T hX₀ p q r).Finite := by
  have := hf₀.finite_criticalPoints.to_subtype
  exact finite_setOf_and_and_mem_and_mem (fun _ ↦ h₀.finite_morseTrajectorySlice hf₀) hT

/-- **Finitely many continuation Y-flow lines broken at the first leaf**, when the slices
`T p q' r` with `ind p + 1 = ind q' + ind r` are finite. -/
theorem finite_morseFirstLeafBrokenCupContinuationSet (k₁ : hY₁.IsMorseSmale)
    (hg₁ : IsMorse 𝓘(ℝ, E) g₁) (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) g₁) (r : criticalPoints 𝓘(ℝ, E) g₂)
    (hT : ∀ q' : criticalPoints 𝓘(ℝ, E) g₁, manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 =
      manifoldMorseIndex 𝓘(ℝ, E) g₁ q' + manifoldMorseIndex 𝓘(ℝ, E) g₂ r → (T p q' r).Finite) :
    (morseFirstLeafBrokenCupContinuationSet f₀ g₂ T hY₁ p q r).Finite := by
  have := hg₁.finite_criticalPoints.to_subtype
  exact finite_setOf_and_and_mem_and_mem hT fun _ ↦ k₁.finite_morseTrajectorySlice hg₁

/-- **Finitely many continuation Y-flow lines broken at the second leaf**, when the slices
`T p q r'` with `ind p + 1 = ind q + ind r'` are finite. -/
theorem finite_morseSecondLeafBrokenCupContinuationSet (k₂ : hY₂.IsMorseSmale)
    (hg₂ : IsMorse 𝓘(ℝ, E) g₂) (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) g₁) (r : criticalPoints 𝓘(ℝ, E) g₂)
    (hT : ∀ r' : criticalPoints 𝓘(ℝ, E) g₂, manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 =
      manifoldMorseIndex 𝓘(ℝ, E) g₁ q + manifoldMorseIndex 𝓘(ℝ, E) g₂ r' → (T p q r').Finite) :
    (morseSecondLeafBrokenCupContinuationSet f₀ g₁ T hY₂ p q r).Finite := by
  have := hg₂.finite_criticalPoints.to_subtype
  exact finite_setOf_and_and_mem_and_mem hT fun _ ↦ k₂.finite_morseTrajectorySlice hg₂

end Finite

/-! ### Counting broken continuation Y-flow lines -/

section Count

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hY₁ : IsAdaptedPseudoGradient g₁ Y₁}
  {hY₂ : IsAdaptedPseudoGradient g₂ Y₂}
  (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (k₁ : hY₁.IsMorseSmale) (hg₁ : IsMorse 𝓘(ℝ, E) g₁)
  (k₂ : hY₂.IsMorseSmale) (hg₂ : IsMorse 𝓘(ℝ, E) g₂)
  [Fintype (criticalPoints 𝓘(ℝ, E) g₁)] [Fintype (criticalPoints 𝓘(ℝ, E) g₂)]
  (a : (criticalPoints 𝓘(ℝ, E) g₁ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
  (b : (criticalPoints 𝓘(ℝ, E) g₂ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)

include h₀ in
/-- **`K(a, b) ∘ ∂₀` counts continuation Y-flow lines broken at the root.** When they are finitely
many, the value of `K(a, b)` on the Morse boundary of `p` is the sum over `(q, r)` of their number
modulo two times `a q * b r`. -/
theorem morseCupContinuationHomotopy_apply_morseBoundary_single (p : criticalPoints 𝓘(ℝ, E) f₀)
    (hfin : ∀ (q : criticalPoints 𝓘(ℝ, E) g₁) (r : criticalPoints 𝓘(ℝ, E) g₂),
      (morseRootBrokenCupContinuationSet g₁ g₂ T hX₀ p q r).Finite) :
    morseCupContinuationHomotopy f₀ hg₁ hg₂ T a b (h₀.morseBoundary hf₀ (Finsupp.single p 1)) =
      ∑ q : criticalPoints 𝓘(ℝ, E) g₁, ∑ r : criticalPoints 𝓘(ℝ, E) g₂,
        ((morseRootBrokenCupContinuationSet g₁ g₂ T hX₀ p q r).ncard : ZMod 2) *
          (a (Finsupp.single q 1) * b (Finsupp.single r 1)) := by
  classical
  have := hf₀.finite_criticalPoints.to_subtype
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₀)
  -- Expand the boundary of `p` in the critical points `p'` of `f₀`.
  simp_rw [h₀.apply_morseBoundary_single, smul_eq_mul, morseCupContinuationHomotopy_apply_single]
  -- Sort the broken continuation Y-flow lines by the critical point `p'` of `f₀` at which they
  -- break.
  have key (q : criticalPoints 𝓘(ℝ, E) g₁) (r : criticalPoints 𝓘(ℝ, E) g₂) :
      ((morseRootBrokenCupContinuationSet g₁ g₂ T hX₀ p q r).ncard : ZMod 2) =
        ∑ p', h₀.morseBoundaryCoeff hf₀ p p' * morseCupContinuationCoeff f₀ g₁ g₂ T p' q r :=
    natCast_ncard_setOf_and_and_mem_and_mem
      (P := fun p' : criticalPoints 𝓘(ℝ, E) f₀ ↦
        manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ p' + 1)
      (Q := fun p' ↦ manifoldMorseIndex 𝓘(ℝ, E) f₀ p' + 1 =
        manifoldMorseIndex 𝓘(ℝ, E) g₁ q + manifoldMorseIndex 𝓘(ℝ, E) g₂ r)
      (A := (hX₀.morseTrajectorySlice p ·)) (B := (T · q r))
      (fun _ ↦ h₀.morseBoundaryCoeff_eq_ncard hf₀)
      (fun _ ↦ h₀.morseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hf₀)
      (fun _ ↦ morseCupContinuationCoeff_eq_ncard)
      (fun _ ↦ morseCupContinuationCoeff_eq_zero_of_manifoldMorseIndex_ne) (hfin q r)
  -- Distribute the products over the sums.
  simp only [key, Finset.sum_mul, Finset.mul_sum]
  -- Reorder the sums on the left from `p', q, r` to `q, r, p'`, the nesting on the right.
  refine (Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  exact Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦
    by ring

include k₁ in
/-- **`K(a ∘ ∂₁', b)` counts continuation Y-flow lines broken at the first leaf.** When they are
finitely many, the value of `K(a ∘ ∂₁', b)` at `p` is the sum over `(q, r)` of their number modulo
two times `a q * b r`. -/
theorem morseCupContinuationHomotopy_comp_morseBoundary_left_apply_single
    (p : criticalPoints 𝓘(ℝ, E) f₀)
    (hfin : ∀ (q : criticalPoints 𝓘(ℝ, E) g₁) (r : criticalPoints 𝓘(ℝ, E) g₂),
      (morseFirstLeafBrokenCupContinuationSet f₀ g₂ T hY₁ p q r).Finite) :
    morseCupContinuationHomotopy f₀ hg₁ hg₂ T (a ∘ₗ k₁.morseBoundary hg₁) b (Finsupp.single p 1) =
      ∑ q : criticalPoints 𝓘(ℝ, E) g₁, ∑ r : criticalPoints 𝓘(ℝ, E) g₂,
        ((morseFirstLeafBrokenCupContinuationSet f₀ g₂ T hY₁ p q r).ncard : ZMod 2) *
          (a (Finsupp.single q 1) * b (Finsupp.single r 1)) := by
  classical
  rw [morseCupContinuationHomotopy_apply_single]
  -- Expand the boundary of each critical point `q'` of `g₁` in the critical points `q`.
  simp_rw [LinearMap.comp_apply, k₁.apply_morseBoundary_single, smul_eq_mul]
  -- Sort the broken continuation Y-flow lines by the critical point `q'` of `g₁` at which they
  -- break.
  have key (q : criticalPoints 𝓘(ℝ, E) g₁) (r : criticalPoints 𝓘(ℝ, E) g₂) :
      ((morseFirstLeafBrokenCupContinuationSet f₀ g₂ T hY₁ p q r).ncard : ZMod 2) =
        ∑ q', morseCupContinuationCoeff f₀ g₁ g₂ T p q' r * k₁.morseBoundaryCoeff hg₁ q' q :=
    natCast_ncard_setOf_and_and_mem_and_mem
      (P := fun q' : criticalPoints 𝓘(ℝ, E) g₁ ↦ manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 =
        manifoldMorseIndex 𝓘(ℝ, E) g₁ q' + manifoldMorseIndex 𝓘(ℝ, E) g₂ r)
      (Q := fun q' ↦ manifoldMorseIndex 𝓘(ℝ, E) g₁ q' = manifoldMorseIndex 𝓘(ℝ, E) g₁ q + 1)
      (A := (T p · r)) (B := (hY₁.morseTrajectorySlice · q))
      (fun _ ↦ morseCupContinuationCoeff_eq_ncard)
      (fun _ ↦ morseCupContinuationCoeff_eq_zero_of_manifoldMorseIndex_ne)
      (fun _ ↦ k₁.morseBoundaryCoeff_eq_ncard hg₁)
      (fun _ ↦ k₁.morseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hg₁) (hfin q r)
  -- Distribute the products over the sums.
  simp only [key, Finset.sum_mul, Finset.mul_sum]
  -- Reorder the sums on the left from `q', r, q` to `q, r, q'`, the nesting on the right.
  refine ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans <|
    Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  exact Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦
    by ring

include k₂ in
/-- **`K(a, b ∘ ∂₂')` counts continuation Y-flow lines broken at the second leaf.** When they are
finitely many, the value of `K(a, b ∘ ∂₂')` at `p` is the sum over `(q, r)` of their number modulo
two times `a q * b r`. -/
theorem morseCupContinuationHomotopy_comp_morseBoundary_right_apply_single
    (p : criticalPoints 𝓘(ℝ, E) f₀)
    (hfin : ∀ (q : criticalPoints 𝓘(ℝ, E) g₁) (r : criticalPoints 𝓘(ℝ, E) g₂),
      (morseSecondLeafBrokenCupContinuationSet f₀ g₁ T hY₂ p q r).Finite) :
    morseCupContinuationHomotopy f₀ hg₁ hg₂ T a (b ∘ₗ k₂.morseBoundary hg₂) (Finsupp.single p 1) =
      ∑ q : criticalPoints 𝓘(ℝ, E) g₁, ∑ r : criticalPoints 𝓘(ℝ, E) g₂,
        ((morseSecondLeafBrokenCupContinuationSet f₀ g₁ T hY₂ p q r).ncard : ZMod 2) *
          (a (Finsupp.single q 1) * b (Finsupp.single r 1)) := by
  classical
  rw [morseCupContinuationHomotopy_apply_single]
  -- Expand the boundary of each critical point `r'` of `g₂` in the critical points `r`.
  simp_rw [LinearMap.comp_apply, k₂.apply_morseBoundary_single, smul_eq_mul]
  -- Sort the broken continuation Y-flow lines by the critical point `r'` of `g₂` at which they
  -- break.
  have key (q : criticalPoints 𝓘(ℝ, E) g₁) (r : criticalPoints 𝓘(ℝ, E) g₂) :
      ((morseSecondLeafBrokenCupContinuationSet f₀ g₁ T hY₂ p q r).ncard : ZMod 2) =
        ∑ r', morseCupContinuationCoeff f₀ g₁ g₂ T p q r' * k₂.morseBoundaryCoeff hg₂ r' r :=
    natCast_ncard_setOf_and_and_mem_and_mem
      (P := fun r' : criticalPoints 𝓘(ℝ, E) g₂ ↦ manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 =
        manifoldMorseIndex 𝓘(ℝ, E) g₁ q + manifoldMorseIndex 𝓘(ℝ, E) g₂ r')
      (Q := fun r' ↦ manifoldMorseIndex 𝓘(ℝ, E) g₂ r' = manifoldMorseIndex 𝓘(ℝ, E) g₂ r + 1)
      (A := (T p q ·)) (B := (hY₂.morseTrajectorySlice · r))
      (fun _ ↦ morseCupContinuationCoeff_eq_ncard)
      (fun _ ↦ morseCupContinuationCoeff_eq_zero_of_manifoldMorseIndex_ne)
      (fun _ ↦ k₂.morseBoundaryCoeff_eq_ncard hg₂)
      (fun _ ↦ k₂.morseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hg₂) (hfin q r)
  -- Distribute the products over the sums.
  simp only [key, Finset.sum_mul, Finset.mul_sum]
  -- Reorder the inner sums on the left from `r', r` to `r, r'`, the nesting on the right.
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  exact Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦
    by ring

end Count

/-! ### The continuation homotopy formula -/

section Formula

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hY₁ : IsAdaptedPseudoGradient g₁ Y₁}
  {hY₂ : IsAdaptedPseudoGradient g₂ Y₂}
  (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hg₀ : IsMorse 𝓘(ℝ, E) g₀)
  (k₁ : hY₁.IsMorseSmale) (hg₁ : IsMorse 𝓘(ℝ, E) g₁)
  (k₂ : hY₂.IsMorseSmale) (hg₂ : IsMorse 𝓘(ℝ, E) g₂)

/-- The continuation homotopy formula at the coefficient of `(q, r)` in the image of `p`: the counts
of the ends of the family agree modulo two with the counts of the broken continuation Y-flow lines
exactly when all of them are evenly many, or the indices do not fit. -/
private theorem natCast_ncard_add_eq_iff (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) g₁) (r : criticalPoints 𝓘(ℝ, E) g₂) :
    ((morseRootContinuationDiagonalSet g₀ V₀ S' p q r).ncard : ZMod 2) +
        (morseLeafContinuationDiagonalSet f₁ f₂ S V₁ V₂ p q r).ncard =
      (morseRootBrokenCupContinuationSet g₁ g₂ T hX₀ p q r).ncard +
        (morseFirstLeafBrokenCupContinuationSet f₀ g₂ T hY₁ p q r).ncard +
        (morseSecondLeafBrokenCupContinuationSet f₀ g₁ T hY₂ p q r).ncard ↔
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
        manifoldMorseIndex 𝓘(ℝ, E) g₁ q + manifoldMorseIndex 𝓘(ℝ, E) g₂ r →
      Even ((morseRootContinuationDiagonalSet g₀ V₀ S' p q r).ncard +
        (morseLeafContinuationDiagonalSet f₁ f₂ S V₁ V₂ p q r).ncard +
        (morseRootBrokenCupContinuationSet g₁ g₂ T hX₀ p q r).ncard +
        (morseFirstLeafBrokenCupContinuationSet f₀ g₂ T hY₁ p q r).ncard +
        (morseSecondLeafBrokenCupContinuationSet f₀ g₁ T hY₂ p q r).ncard)) := by
  by_cases hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) g₁ q + manifoldMorseIndex 𝓘(ℝ, E) g₂ r
  · rw [imp_iff_right hind, ← ZMod.natCast_eq_zero_iff_even, ← CharTwo.add_eq_zero]
    push_cast
    convert Iff.rfl using 2
    ring
  · -- When the indices do not fit, there are no ends of any kind.
    have hroot : morseRootContinuationDiagonalSet g₀ V₀ S' p q r = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hind (by
        rw [mem_morseRootContinuationDiagonalSet] at hx; omega)
    have hleaf : morseLeafContinuationDiagonalSet f₁ f₂ S V₁ V₂ p q r = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hind (by
        rw [mem_morseLeafContinuationDiagonalSet] at hx; omega)
    have hrootBroken : morseRootBrokenCupContinuationSet g₁ g₂ T hX₀ p q r = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hind (by
        rw [mem_morseRootBrokenCupContinuationSet] at hx; omega)
    have hfirst : morseFirstLeafBrokenCupContinuationSet f₀ g₂ T hY₁ p q r = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hind (by
        rw [mem_morseFirstLeafBrokenCupContinuationSet] at hx; omega)
    have hsecond : morseSecondLeafBrokenCupContinuationSet f₀ g₁ T hY₂ p q r = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hind (by
        rw [mem_morseSecondLeafBrokenCupContinuationSet] at hx; omega)
    simp [hroot, hleaf, hrootBroken, hfirst, hsecond, hind]

include h₀ hf₀ k₁ k₂ in
/-- Both sides of the continuation homotopy formula, evaluated at a critical point `p`, are sums
over `(q, r)` of counts of ends times `a q * b r`. -/
private theorem morseCupContinuationHomotopy_formula_apply_single_iff
    [Fintype (criticalPoints 𝓘(ℝ, E) g₁)] [Fintype (criticalPoints 𝓘(ℝ, E) g₂)]
    (hS : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
      (r : criticalPoints 𝓘(ℝ, E) f₂), manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
        manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r → (S p q r).Finite)
    (hS' : ∀ (p : criticalPoints 𝓘(ℝ, E) g₀) (q : criticalPoints 𝓘(ℝ, E) g₁)
      (r : criticalPoints 𝓘(ℝ, E) g₂), manifoldMorseIndex 𝓘(ℝ, E) g₀ p =
        manifoldMorseIndex 𝓘(ℝ, E) g₁ q + manifoldMorseIndex 𝓘(ℝ, E) g₂ r → (S' p q r).Finite)
    (hT : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) g₁)
      (r : criticalPoints 𝓘(ℝ, E) g₂), manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 =
        manifoldMorseIndex 𝓘(ℝ, E) g₁ q + manifoldMorseIndex 𝓘(ℝ, E) g₂ r → (T p q r).Finite)
    (hV₀ : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (p' : criticalPoints 𝓘(ℝ, E) g₀),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) g₀ p' →
        (morseContinuationSlice V₀ p p').Finite)
    (hV₁ : ∀ (q' : criticalPoints 𝓘(ℝ, E) f₁) (q : criticalPoints 𝓘(ℝ, E) g₁),
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q' = manifoldMorseIndex 𝓘(ℝ, E) g₁ q →
        (morseContinuationSlice V₁ q' q).Finite)
    (hV₂ : ∀ (r' : criticalPoints 𝓘(ℝ, E) f₂) (r : criticalPoints 𝓘(ℝ, E) g₂),
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r' = manifoldMorseIndex 𝓘(ℝ, E) g₂ r →
        (morseContinuationSlice V₂ r' r).Finite)
    (a : (criticalPoints 𝓘(ℝ, E) g₁ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (b : (criticalPoints 𝓘(ℝ, E) g₂ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (p : criticalPoints 𝓘(ℝ, E) f₀) :
    (morseCupProduct g₀ hg₁ hg₂ S' a b ∘ₗ morseContinuationMap f₀ hg₀ V₀ +
        morseCupProduct f₀ hf₁ hf₂ S (a ∘ₗ morseContinuationMap f₁ hg₁ V₁)
          (b ∘ₗ morseContinuationMap f₂ hg₂ V₂)) (Finsupp.single p 1) =
      (morseCupContinuationHomotopy f₀ hg₁ hg₂ T a b ∘ₗ h₀.morseBoundary hf₀ +
        morseCupContinuationHomotopy f₀ hg₁ hg₂ T (a ∘ₗ k₁.morseBoundary hg₁) b +
        morseCupContinuationHomotopy f₀ hg₁ hg₂ T a (b ∘ₗ k₂.morseBoundary hg₂))
        (Finsupp.single p 1) ↔
    ∑ q : criticalPoints 𝓘(ℝ, E) g₁, ∑ r : criticalPoints 𝓘(ℝ, E) g₂,
      ((morseRootContinuationDiagonalSet g₀ V₀ S' p q r).ncard +
        (morseLeafContinuationDiagonalSet f₁ f₂ S V₁ V₂ p q r).ncard : ZMod 2) *
          (a (Finsupp.single q 1) * b (Finsupp.single r 1)) =
      ∑ q : criticalPoints 𝓘(ℝ, E) g₁, ∑ r : criticalPoints 𝓘(ℝ, E) g₂,
        ((morseRootBrokenCupContinuationSet g₁ g₂ T hX₀ p q r).ncard +
          (morseFirstLeafBrokenCupContinuationSet f₀ g₂ T hY₁ p q r).ncard +
          (morseSecondLeafBrokenCupContinuationSet f₀ g₁ T hY₂ p q r).ncard : ZMod 2) *
            (a (Finsupp.single q 1) * b (Finsupp.single r 1)) := by
  simp only [LinearMap.add_apply, LinearMap.comp_apply,
    morseCupProduct_apply_morseContinuationMap_single hg₀ hg₁ hg₂ a b p fun q r ↦
      finite_morseRootContinuationDiagonalSet hg₀ p q r (hV₀ p ·) (hS' · q r),
    morseCupProduct_comp_morseContinuationMap_apply_single hf₁ hf₂ hg₁ hg₂ a b p fun q r ↦
      finite_morseLeafContinuationDiagonalSet hf₁ hf₂ p q r (hS p) (hV₁ · q) (hV₂ · r),
    morseCupContinuationHomotopy_apply_morseBoundary_single h₀ hf₀ hg₁ hg₂ a b p fun q r ↦
      finite_morseRootBrokenCupContinuationSet h₀ hf₀ p q r (hT · q r),
    morseCupContinuationHomotopy_comp_morseBoundary_left_apply_single k₁ hg₁ hg₂ a b p
      fun q r ↦ finite_morseFirstLeafBrokenCupContinuationSet k₁ hg₁ p q r (hT p · r),
    morseCupContinuationHomotopy_comp_morseBoundary_right_apply_single hg₁ k₂ hg₂ a b p
      fun q r ↦ finite_morseSecondLeafBrokenCupContinuationSet k₂ hg₂ p q r (hT p q ·),
    ← Finset.sum_add_distrib, ← add_mul]

include h₀ hf₀ k₁ k₂ in
/-- **The continuation homotopy formula holds exactly when the ends come in pairs.** Let `S` and
`S'` be slice families whose slices are finite for fitting indices, defining the cup products `∪`
of `(f₀; f₁, f₂)` and `∪'` of `(g₀; g₁, g₂)`, let the continuation maps `Φᵢ` from the Morse chains
of `fᵢ` to those of `gᵢ` be those of fields `Vᵢ` whose middle-level slices between critical points
of equal index are finite, and let `T` be a slice family whose slices `T p q r` with
`ind p + 1 = ind q + ind r` are finite. Then the continuation homotopy `K` of `T` satisfies

`(a ∪' b) ∘ Φ₀ + (a ∘ Φ₁) ∪ (b ∘ Φ₂) = K(a, b) ∘ ∂₀ + K(a ∘ ∂₁', b) + K(a, b ∘ ∂₂')`

for all linear forms `a` and `b` on the Morse chains of `g₁` and `g₂` exactly when, for all critical
points `p`, `q` and `r` of `f₀`, `g₁` and `g₂` with `ind p = ind q + ind r`, the continuation Y-flow
lines from `p` to `q` and `r` at the two ends of the family, broken at the root and broken at each
leaf are evenly many in total. Here `∂₀` is the Morse boundary of `X₀`, and `∂₁'` and `∂₂'` are
those of `Y₁` and `Y₂`. -/
theorem morseCupProduct_comp_morseContinuationMap_add_eq_iff
    (hS : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
      (r : criticalPoints 𝓘(ℝ, E) f₂), manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
        manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r → (S p q r).Finite)
    (hS' : ∀ (p : criticalPoints 𝓘(ℝ, E) g₀) (q : criticalPoints 𝓘(ℝ, E) g₁)
      (r : criticalPoints 𝓘(ℝ, E) g₂), manifoldMorseIndex 𝓘(ℝ, E) g₀ p =
        manifoldMorseIndex 𝓘(ℝ, E) g₁ q + manifoldMorseIndex 𝓘(ℝ, E) g₂ r → (S' p q r).Finite)
    (hT : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) g₁)
      (r : criticalPoints 𝓘(ℝ, E) g₂), manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 =
        manifoldMorseIndex 𝓘(ℝ, E) g₁ q + manifoldMorseIndex 𝓘(ℝ, E) g₂ r → (T p q r).Finite)
    (hV₀ : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (p' : criticalPoints 𝓘(ℝ, E) g₀),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) g₀ p' →
        (morseContinuationSlice V₀ p p').Finite)
    (hV₁ : ∀ (q' : criticalPoints 𝓘(ℝ, E) f₁) (q : criticalPoints 𝓘(ℝ, E) g₁),
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q' = manifoldMorseIndex 𝓘(ℝ, E) g₁ q →
        (morseContinuationSlice V₁ q' q).Finite)
    (hV₂ : ∀ (r' : criticalPoints 𝓘(ℝ, E) f₂) (r : criticalPoints 𝓘(ℝ, E) g₂),
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r' = manifoldMorseIndex 𝓘(ℝ, E) g₂ r →
        (morseContinuationSlice V₂ r' r).Finite) :
    (∀ (a : (criticalPoints 𝓘(ℝ, E) g₁ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
        (b : (criticalPoints 𝓘(ℝ, E) g₂ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2),
        morseCupProduct g₀ hg₁ hg₂ S' a b ∘ₗ morseContinuationMap f₀ hg₀ V₀ +
            morseCupProduct f₀ hf₁ hf₂ S (a ∘ₗ morseContinuationMap f₁ hg₁ V₁)
              (b ∘ₗ morseContinuationMap f₂ hg₂ V₂) =
          morseCupContinuationHomotopy f₀ hg₁ hg₂ T a b ∘ₗ h₀.morseBoundary hf₀ +
            morseCupContinuationHomotopy f₀ hg₁ hg₂ T (a ∘ₗ k₁.morseBoundary hg₁) b +
            morseCupContinuationHomotopy f₀ hg₁ hg₂ T a (b ∘ₗ k₂.morseBoundary hg₂)) ↔
      ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) g₁)
        (r : criticalPoints 𝓘(ℝ, E) g₂), manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
          manifoldMorseIndex 𝓘(ℝ, E) g₁ q + manifoldMorseIndex 𝓘(ℝ, E) g₂ r →
        Even ((morseRootContinuationDiagonalSet g₀ V₀ S' p q r).ncard +
          (morseLeafContinuationDiagonalSet f₁ f₂ S V₁ V₂ p q r).ncard +
          (morseRootBrokenCupContinuationSet g₁ g₂ T hX₀ p q r).ncard +
          (morseFirstLeafBrokenCupContinuationSet f₀ g₂ T hY₁ p q r).ncard +
          (morseSecondLeafBrokenCupContinuationSet f₀ g₁ T hY₂ p q r).ncard) := by
  classical
  have := hg₁.finite_criticalPoints.to_subtype
  have := hg₂.finite_criticalPoints.to_subtype
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) g₁)
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) g₂)
  refine ⟨fun h p q r ↦ ?_, fun h a b ↦ Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring ?_⟩
  · -- Test the formula against the coordinate forms at `q` and `r`, which pick out the coefficient
    -- of `(q, r)` from a sum over `(q', r')` of coefficients times `a q' * b r'`.
    have hsum (F : criticalPoints 𝓘(ℝ, E) g₁ → criticalPoints 𝓘(ℝ, E) g₂ → ZMod 2) :
        ∑ q', ∑ r', F q' r' * (FunLike.evalLinearMap (ZMod 2) _ q (Finsupp.single q' 1) *
          FunLike.evalLinearMap (ZMod 2) _ r (Finsupp.single r' 1)) = F q r := by
      simp [Finsupp.single_apply]
    refine (natCast_ncard_add_eq_iff p q r).1 ?_
    have := (morseCupContinuationHomotopy_formula_apply_single_iff h₀ hf₀ hf₁ hf₂ hg₀ k₁ hg₁ k₂
      hg₂ hS hS' hT hV₀ hV₁ hV₂ (FunLike.evalLinearMap (ZMod 2) (_ →₀ ZMod 2) q)
      (FunLike.evalLinearMap (ZMod 2) (_ →₀ ZMod 2) r) p).1
      congr($(h (FunLike.evalLinearMap (ZMod 2) (_ →₀ ZMod 2) q)
        (FunLike.evalLinearMap (ZMod 2) (_ →₀ ZMod 2) r)) (Finsupp.single p 1))
    rwa [hsum, hsum] at this
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
      morseCupContinuationHomotopy_formula_apply_single_iff h₀ hf₀ hf₁ hf₂ hg₀ k₁ hg₁ k₂ hg₂ hS hS'
        hT hV₀ hV₁ hV₂]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [(natCast_ncard_add_eq_iff p q r).2 (h p q r)]

end Formula

end TauCeti
