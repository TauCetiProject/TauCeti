/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.GraphStep.Iterated

/-!
# `W^{k,2}(Ω; X)` as a closed subspace of a Hilbert space

Let `X` be a real Hilbert space, `Ω` an open set in a finite-dimensional real normed space `E`,
and `b` a basis of `E` indexed by a finite linearly ordered type. The graph norm of the
Banach-valued Sobolev space `W^{k,2}(Ω; X)` (`TauCeti.sobolevGraph μ Ω 2 X k`) is built from
operator norms of fields of multilinear maps, so it is not a Hilbert norm. This file identifies
`W^{k,2}(Ω; X)` with a closed subspace of a Hilbert space whose norm is the square-sum norm: the
square root of the sum of the squared `L²` norms of the weak partial derivatives `∂ᵅu`,
`|α| ≤ k`, in the coordinates of `b`, each multi-index counted once.

The weak partial derivatives form a continuous linear map
`TauCeti.sobolevGraphL2CoordinatesL` into the `ℓ²` product of copies of `L²(Ω; X)`, a Hilbert
space whose squared norm is that sum (`TauCeti.norm_sobolevGraphL2CoordinatesL_apply_sq`) and
whose inner product is the sum of the `L²` inner products of the partial derivatives
(`TauCeti.inner_sobolevGraphL2CoordinatesL_apply`). Since the coordinate map into the plain
product is antilipschitz with closed range (`TauCeti.antilipschitz_sobolevGraphCoordinatesL`,
`TauCeti.isClosed_range_sobolevGraphCoordinatesL`), this map is injective with closed range, and
its range is a Hilbert space. The resulting continuous linear equivalence
`TauCeti.sobolevGraphL2CoordinatesEquiv` identifies `W^{k,2}(Ω; X)` with this closed subspace of a
Hilbert space; through it the norm of the range is the square-sum norm, equivalent to the graph
norm, and its inner product is the sum of the `L²` inner products. The file does not put a new
norm or inner product on the carrier of `W^{k,2}(Ω; X)` itself.

## Main declarations

* `TauCeti.sobolevGraphL2CoordinatesL`: the weak partial derivatives of order at most `k`, as a
  continuous linear map into `PiLp 2` of copies of `L²(Ω; X)`.
* `TauCeti.norm_sobolevGraphL2CoordinatesL_apply_sq`,
  `TauCeti.inner_sobolevGraphL2CoordinatesL_apply`: the square-sum norm and the sum of the `L²`
  inner products.
* `TauCeti.sobolevGraphL2CoordinatesL_injective`,
  `TauCeti.isClosed_range_sobolevGraphL2CoordinatesL`: the coordinates determine the element and
  have closed range.
* `TauCeti.sobolevGraphL2CoordinatesEquiv`: the isomorphism of `W^{k,2}(Ω; X)` with the range, a
  closed subspace of a Hilbert space, with `TauCeti.norm_sobolevGraphL2CoordinatesEquiv_apply_sq`
  and `TauCeti.inner_sobolevGraphL2CoordinatesEquiv_apply`.

## References

* L. C. Evans, *Partial Differential Equations*, Chapter 5, §5.2.2 (`H^k = W^{k,2}` is a Hilbert
  space) and §5.2.3, Theorem 2 (`W^{k,p}` is a Banach space).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Section 2.5 (weak derivatives of Bochner functions).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {Ω : Opens E}
  {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {ι : Type*} [LinearOrder ι] {k : ℕ}

/-- **The weak partial derivatives as an element of an `ℓ²` product.** For a basis `b` of `E`
indexed by a linearly ordered type, this maps an element `u` of `W^{k,2}(Ω; X)` to its weak
partial derivatives `∂ᵅu`, `|α| ≤ k`, in the coordinates of `b`, each multi-index listed once as a
nondecreasing word (as in `TauCeti.sobolevGraphCoordinatesL`), in the `ℓ²` product `PiLp 2` of
copies of `L²(Ω; X)`. When `b` is finite, this product is a Hilbert space. -/
def sobolevGraphL2CoordinatesL (b : Module.Basis ι ℝ E) (k : ℕ) :
    (sobolevGraph μ Ω 2 X k).Carrier →L[ℝ]
      PiLp 2 (fun _ : Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w} =>
        Lp X 2 (μ.restrict Ω)) :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (sobolevGraphCoordinatesL b k)

/-- Each coordinate is a weak iterated line derivative along a nondecreasing basis word. -/
@[simp]
theorem sobolevGraphL2CoordinatesL_apply (b : Module.Basis ι ℝ E)
    (u : (sobolevGraph μ Ω 2 X k).Carrier)
    (a : Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w}) :
    sobolevGraphL2CoordinatesL b k u a =
      sobolevGraphIteratedLineDerivL a.1.is_le (b ∘ a.2.val) u := by
  simp [sobolevGraphL2CoordinatesL]

section Fintype

variable [Fintype ι]

/-- **The square-sum norm.** The squared norm of the coordinates of `u` is the sum of the squared
`L²` norms of its weak partial derivatives `∂ᵅu`, `|α| ≤ k`. -/
theorem norm_sobolevGraphL2CoordinatesL_apply_sq (b : Module.Basis ι ℝ E)
    (u : (sobolevGraph μ Ω 2 X k).Carrier) :
    ‖sobolevGraphL2CoordinatesL b k u‖ ^ 2 =
      ∑ a : Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w},
        ‖sobolevGraphIteratedLineDerivL a.1.is_le (b ∘ a.2.val) u‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, sobolevGraphL2CoordinatesL_apply]

/-- **The inner product of the coordinates** is the sum of the `L²` inner products of the weak
partial derivatives `∂ᵅu` and `∂ᵅv`, `|α| ≤ k`. -/
theorem inner_sobolevGraphL2CoordinatesL_apply (b : Module.Basis ι ℝ E)
    (u v : (sobolevGraph μ Ω 2 X k).Carrier) :
    ⟪sobolevGraphL2CoordinatesL b k u, sobolevGraphL2CoordinatesL b k v⟫_ℝ =
      ∑ a : Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w},
        ⟪sobolevGraphIteratedLineDerivL a.1.is_le (b ∘ a.2.val) u,
          sobolevGraphIteratedLineDerivL a.1.is_le (b ∘ a.2.val) v⟫_ℝ := by
  simp only [PiLp.inner_apply, sobolevGraphL2CoordinatesL_apply]

end Fintype

section Finite

variable [Finite ι] [BorelSpace E]

/-- An element of `W^{k,2}(Ω; X)` is determined by its weak partial derivatives of order at most
`k` in the coordinates of a finite basis. -/
theorem sobolevGraphL2CoordinatesL_injective (b : Module.Basis ι ℝ E) :
    Function.Injective (sobolevGraphL2CoordinatesL (μ := μ) (Ω := Ω) (X := X) b k) :=
  have := Fintype.ofFinite ι
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.injective.comp
    (antilipschitz_sobolevGraphCoordinatesL b).injective

/-- **The coordinate map has closed range** in the `ℓ²` product of copies of `L²(Ω; X)`. -/
theorem isClosed_range_sobolevGraphL2CoordinatesL (b : Module.Basis ι ℝ E) :
    IsClosed (Set.range (sobolevGraphL2CoordinatesL (μ := μ) (Ω := Ω) (X := X) b k)) := by
  rw [sobolevGraphL2CoordinatesL, ContinuousLinearMap.coe_comp, Set.range_comp]
  exact (PiLp.continuousLinearEquiv 2 ℝ _).symm.toHomeomorph.isClosedMap _
    (isClosed_range_sobolevGraphCoordinatesL b k)

/-- The range of the coordinate map, a closed subspace of a Hilbert space, is complete, hence a
Hilbert space. -/
instance completeSpace_range_sobolevGraphL2CoordinatesL (b : Module.Basis ι ℝ E) :
    CompleteSpace (sobolevGraphL2CoordinatesL (μ := μ) (Ω := Ω) (X := X) b k).range := by
  have := Fintype.ofFinite ι
  refine IsClosed.isComplete ?_ |>.completeSpace_coe
  rw [LinearMap.coe_range]
  exact isClosed_range_sobolevGraphL2CoordinatesL b

/-- **`W^{k,2}(Ω; X)` as a closed subspace of a Hilbert space.** The weak partial derivatives
`∂ᵅu`, `|α| ≤ k`, in the coordinates of a finite basis `b` identify `W^{k,2}(Ω; X)`, with its graph
norm, isomorphically with a closed subspace of the `ℓ²` product of copies of `L²(Ω; X)`, a Hilbert
space. The norm of the image of `u` is the square root of `∑ ‖∂ᵅu‖²`
(`TauCeti.norm_sobolevGraphL2CoordinatesEquiv_apply_sq`) and the inner product of the images of
`u` and `v` is `∑ ⟪∂ᵅu, ∂ᵅv⟫` (`TauCeti.inner_sobolevGraphL2CoordinatesEquiv_apply`). Being a
continuous linear equivalence, it shows that this square-sum norm is equivalent to the graph
norm. -/
def sobolevGraphL2CoordinatesEquiv (b : Module.Basis ι ℝ E) (k : ℕ) :
    (sobolevGraph μ Ω 2 X k).Carrier ≃L[ℝ]
      (sobolevGraphL2CoordinatesL (μ := μ) (Ω := Ω) (X := X) b k).range :=
  -- `ContinuousLinearMap.equivRange` would build the same map, but its range carries the
  -- topology of the normed structure on `PiLp`, and unifying it with the range stated here is
  -- slow. Building the map from `LinearEquiv.ofInjective` keeps the stated range.
  letI := Fintype.ofFinite ι
  (LinearEquiv.ofInjective (sobolevGraphL2CoordinatesL (μ := μ) (Ω := Ω) (X := X) b k).toLinearMap
      (sobolevGraphL2CoordinatesL_injective (μ := μ) (Ω := Ω) (X := X) (k := k) b)
    ).toContinuousLinearEquivOfContinuous <|
    (sobolevGraphL2CoordinatesL (μ := μ) (Ω := Ω) (X := X) b k).continuous.codRestrict
      fun u => LinearMap.mem_range_self _ u

/-- The isomorphism `TauCeti.sobolevGraphL2CoordinatesEquiv` sends `u` to its coordinates. -/
@[simp]
theorem coe_sobolevGraphL2CoordinatesEquiv_apply (b : Module.Basis ι ℝ E)
    (u : (sobolevGraph μ Ω 2 X k).Carrier) :
    (sobolevGraphL2CoordinatesEquiv (μ := μ) (Ω := Ω) (X := X) b k u :
      PiLp 2 (fun _ : Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w} =>
        Lp X 2 (μ.restrict Ω))) =
      sobolevGraphL2CoordinatesL b k u :=
  (rfl)

end Finite

variable [Fintype ι] [BorelSpace E]

/-- The squared norm of the image of `u` under `TauCeti.sobolevGraphL2CoordinatesEquiv` in the
range subspace is `∑ ‖∂ᵅu‖²` over `|α| ≤ k`. The carrier itself keeps its graph norm. -/
theorem norm_sobolevGraphL2CoordinatesEquiv_apply_sq (b : Module.Basis ι ℝ E)
    (u : (sobolevGraph μ Ω 2 X k).Carrier) :
    ‖sobolevGraphL2CoordinatesEquiv (μ := μ) (Ω := Ω) (X := X) b k u‖ ^ 2 =
      ∑ a : Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w},
        ‖sobolevGraphIteratedLineDerivL a.1.is_le (b ∘ a.2.val) u‖ ^ 2 := by
  rw [← Submodule.norm_coe, coe_sobolevGraphL2CoordinatesEquiv_apply,
    norm_sobolevGraphL2CoordinatesL_apply_sq]

/-- The inner product of the images of `u` and `v` under `TauCeti.sobolevGraphL2CoordinatesEquiv`
in the range subspace is `∑ ⟪∂ᵅu, ∂ᵅv⟫` over `|α| ≤ k`, with the `L²(Ω; X)` inner product. -/
theorem inner_sobolevGraphL2CoordinatesEquiv_apply (b : Module.Basis ι ℝ E)
    (u v : (sobolevGraph μ Ω 2 X k).Carrier) :
    ⟪sobolevGraphL2CoordinatesEquiv (μ := μ) (Ω := Ω) (X := X) b k u,
      sobolevGraphL2CoordinatesEquiv b k v⟫_ℝ =
      ∑ a : Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w},
        ⟪sobolevGraphIteratedLineDerivL a.1.is_le (b ∘ a.2.val) u,
          sobolevGraphIteratedLineDerivL a.1.is_le (b ∘ a.2.val) v⟫_ℝ := by
  rw [Submodule.coe_inner, coe_sobolevGraphL2CoordinatesEquiv_apply,
    coe_sobolevGraphL2CoordinatesEquiv_apply, inner_sobolevGraphL2CoordinatesL_apply]

end TauCeti
