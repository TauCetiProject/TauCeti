/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Subdifferential.Sum.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Convex.Subdifferential.InnerProduct
import TauCeti.Analysis.Convex.Subdifferential.Nonempty

/-!
# The sum rule for the inner product pairing

On a real Hilbert space `E` the subdifferential `subdifferential (innerₗ E) f x ⊆ E` for the
inner product is carried by the Riesz isomorphism onto the subdifferential for the evaluation
pairing, so the Moreau–Rockafellar sum rule `TauCeti.subdifferential_add_of_continuousAt`
transfers to it. On a finite-dimensional space every real function convex on all of `E` is
continuous, so the continuity qualification always holds there: the subdifferential of a finite
sum of such functions is the sum of their subdifferentials, and the subdifferential of `c * g`
is `c • ∂g` for every `c ≥ 0`. For `c > 0` the latter holds for every pairing and every real
function.

## Main results

* `TauCeti.subdifferential_coe_const_mul`: `∂(c * g)(x) = c • ∂g(x)` for `c > 0`, for every
  pairing.
* `TauCeti.subdifferential_innerₗ_zero`: the only subgradient of the zero function for the inner
  product is `0`.
* `TauCeti.subdifferential_innerₗ_add_of_continuousAt`: **the sum rule** for the inner product
  pairing on a real Hilbert space, under a continuity qualification.
* `ConvexOn.continuous_coe_ereal`: on a finite-dimensional space a real function convex on all of
  `E` is continuous as an extended-real function.
* `TauCeti.subdifferential_innerₗ_coe_const_mul`: `∂(c * g)(x) = c • ∂g(x)` for `c ≥ 0` and `g`
  convex on a finite-dimensional space.
* `TauCeti.subdifferential_innerₗ_coe_finsetSum`: on a finite-dimensional space,
  `∂(∑ i ∈ s, g i)(x) = ∑ i ∈ s, ∂(g i)(x)` for real functions `g i` convex on all of `E`.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Theorem 23.8 (the sum
  rule in `ℝⁿ`) and Theorem 10.1 (convex functions are continuous).
-/

public section

namespace TauCeti

open Set InnerProductSpace
open scoped Pointwise RealInnerProductSpace

/-- For `c > 0` the subgradients of `c * g` at `x`, for any pairing, are the `c`-multiples of the
subgradients of `g` at `x`. -/
theorem subdifferential_coe_const_mul {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {c : ℝ} (hc : 0 < c) (g : E → ℝ)
    (x : E) :
    subdifferential B (fun z => ((c * g z : ℝ) : EReal)) x =
      c • subdifferential B (fun z => (g z : EReal)) x := by
  ext y
  rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_subdifferential_coe_iff,
    mem_subdifferential_coe_iff]
  refine forall_congr' fun z => ?_
  have h : c * (g x + B (z - x) (c⁻¹ • y)) = c * g x + B (z - x) y := by
    rw [map_smul, smul_eq_mul, mul_add, mul_inv_cancel_left₀ hc.ne']
  rw [← h, mul_le_mul_iff_right₀ hc]

/-- For the inner product, the only subgradient of the zero function is `0`. -/
@[simp]
theorem subdifferential_innerₗ_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) : subdifferential (innerₗ E) (0 : E → EReal) x = {0} := by
  ext y
  rw [mem_subdifferential_zero_iff, mem_singleton_iff]
  refine ⟨fun h => inner_self_eq_zero.1 (h y), fun h z => ?_⟩
  rw [h, map_zero]

/-- **The sum rule for the inner product pairing** (Moreau–Rockafellar). Let `f g : E → EReal`
have convex real epigraphs on a real Hilbert space. If `g` is continuous at a point `x₀` with
`f x₀ ≠ ⊤` and `g x₀ ≠ ⊤`, then at every `x` the subgradients of `f + g` for the inner product are
the sums of those of `f` and of `g`. -/
theorem subdifferential_innerₗ_add_of_continuousAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f g : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) {x₀ : E}
    (hfx₀ : f x₀ ≠ ⊤) (hgx₀ : g x₀ ≠ ⊤) (hc : ContinuousAt g x₀) (x : E) :
    subdifferential (innerₗ E) (f + g) x =
      subdifferential (innerₗ E) f x + subdifferential (innerₗ E) g x := by
  have h := subdifferential_add_of_continuousAt hf hg hfx₀ hgx₀ hc x
  simp only [subdifferential_topDualPairing_flip_eq_image_toDual] at h
  rw [← image_add] at h
  exact (toDual ℝ E).injective.image_injective h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional space a real function convex on all of `E` is continuous, also when
viewed as an extended-real function. -/
theorem _root_.ConvexOn.continuous_coe_ereal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {g : V → ℝ} (hg : ConvexOn ℝ univ g) :
    Continuous fun z => (g z : EReal) :=
  continuous_coe_real_ereal.comp (continuousOn_univ.1 (hg.continuousOn isOpen_univ))

/-- On a finite-dimensional space, for a real function `g` convex on all of `E` and `c ≥ 0`, the
subgradients of `c * g` at `x` for the inner product are the `c`-multiples of those of `g`. For
`c = 0` both sides are `{0}`, since `g` has a subgradient at `x`. -/
theorem subdifferential_innerₗ_coe_const_mul {c : ℝ} (hc : 0 ≤ c) {g : E → ℝ}
    (hg : ConvexOn ℝ univ g) (x : E) :
    subdifferential (innerₗ E) (fun z => ((c * g z : ℝ) : EReal)) x =
      c • subdifferential (innerₗ E) (fun z => (g z : EReal)) x := by
  obtain hc | rfl := hc.lt_or_eq
  · exact subdifferential_coe_const_mul _ hc g x
  have hne := nonempty_subdifferential_of_continuousAt (f := fun z => (g z : EReal)) (x := x)
    hg.convex_epigraph_coe (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
    hg.continuous_coe_ereal.continuousAt
  rw [subdifferential_topDualPairing_flip_eq_image_toDual] at hne
  simp only [zero_mul, EReal.coe_zero, zero_smul_set hne.of_image]
  rw [← Pi.zero_def, subdifferential_innerₗ_zero, singleton_zero]

/-- **The sum rule for finitely many real convex functions** on a finite-dimensional space: for
real functions `g i` convex on all of `E`, the subgradients of `∑ i ∈ s, g i` at `x` for the inner
product are the sums of subgradients of the `g i` at `x`. -/
theorem subdifferential_innerₗ_coe_finsetSum {ι : Type*} (s : Finset ι) {g : ι → E → ℝ}
    (hg : ∀ i ∈ s, ConvexOn ℝ univ (g i)) (x : E) :
    subdifferential (innerₗ E) (fun z => ((∑ i ∈ s, g i z : ℝ) : EReal)) x =
      ∑ i ∈ s, subdifferential (innerₗ E) (fun z => (g i z : EReal)) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, EReal.coe_zero]
    rw [← Pi.zero_def, subdifferential_innerₗ_zero, singleton_zero]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, ConvexOn ℝ univ (g i) := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    -- the remaining sum is convex, hence continuous
    have hconv : ConvexOn ℝ univ fun z => ∑ i ∈ s, g i z := convexOn_sum convex_univ hs
    have h := subdifferential_innerₗ_add_of_continuousAt (f := fun z => (g a z : EReal))
      (g := fun z => ((∑ i ∈ s, g i z : ℝ) : EReal))
      (hg a (Finset.mem_insert_self a s)).convex_epigraph_coe hconv.convex_epigraph_coe
      (x₀ := x) (EReal.coe_ne_top _) (EReal.coe_ne_top _) hconv.continuous_coe_ereal.continuousAt x
    rw [Finset.sum_insert ha, ← ih hs, ← h, Pi.add_def]
    simp only [Finset.sum_insert ha, EReal.coe_add]

end TauCeti
