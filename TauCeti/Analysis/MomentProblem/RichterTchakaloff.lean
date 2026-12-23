/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Analysis.Convex.Cone.Integral

/-!
# The Richter–Tchakaloff theorem

Let `μ` be a measure on `X` and `V` a finite-dimensional space of `μ`-integrable real functions on
`X`. The **Richter–Tchakaloff theorem** (Schmüdgen, Theorem 1.24 and Corollary 1.25) says that
for every set `Y` carrying `μ` there are at most `dim V` points `xⱼ ∈ Y` and weights `wⱼ > 0` with
`∫ f dμ = ∑ⱼ wⱼ f(xⱼ)` for every `f ∈ V`: integration on `V` is a positive cubature rule with nodes
in `Y`. No finiteness of `μ` and no measurability of `Y` is needed. If `V = 0`, or `μ = 0`, no
points are needed.

The proof applies the vector form `MeasureTheory.exists_finset_integral_eq_sum_smul` of
`TauCeti.Analysis.Convex.Cone.Integral` to `E = ℝⁿ` and `v(x) = (b₁(x), …, bₙ(x))` for a basis `b`
of `V`.

## Main results

* `MeasureTheory.Measure.exists_finset_integral_eq_sum`: the Richter–Tchakaloff theorem.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Theorem 1.24 (p. 23) and Corollary 1.25 (p. 24).
-/

public section

open Module Set

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {Y : Set X}

/-- **The Richter–Tchakaloff theorem** (Schmüdgen, Theorem 1.24 and Corollary 1.25). Let `V` be a
finite-dimensional space of `μ`-integrable real functions on `X` and `Y` a set carrying `μ`. Then
there are at most `dim V` points `x ∈ Y` and weights `w x > 0` with `∫ f dμ = ∑ₓ w x f(x)` for
every `f ∈ V`. -/
theorem Measure.exists_finset_integral_eq_sum (μ : Measure X) (V : Submodule ℝ (X → ℝ))
    [FiniteDimensional ℝ V] (hV : ∀ f ∈ V, Integrable f μ) (hY : μ Yᶜ = 0) :
    ∃ s : Finset X, (s : Set X) ⊆ Y ∧ s.card ≤ finrank ℝ V ∧
      ∃ w : X → ℝ, (∀ x ∈ s, 0 < w x) ∧ ∀ f ∈ V, ∫ x, f x ∂μ = ∑ x ∈ s, w x * f x := by
  set b := Module.finBasis ℝ V
  let v : X → Fin (finrank ℝ V) → ℝ := fun x i ↦ (b i : X → ℝ) x
  have hv : Integrable v μ := integrable_pi_iff.2 fun i ↦ hV _ (b i).property
  obtain ⟨s, hsY, hcard, w, hw, heq⟩ := exists_finset_integral_eq_sum_smul (v := v) (ae_iff.2 hY)
  refine ⟨s, hsY, by simpa using hcard, w, hw, fun f hf ↦ ?_⟩
  -- `f = L ∘ v` for the coordinate functional `L` of `f` in the basis `b`
  let L : (Fin (finrank ℝ V) → ℝ) →L[ℝ] ℝ :=
    ∑ i, b.repr ⟨f, hf⟩ i • ContinuousLinearMap.proj i
  have hfL (x : X) : f x = L (v x) := by
    have h := congrArg (fun g : V ↦ (g : X → ℝ) x) (b.sum_repr ⟨f, hf⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    rw [← h]
    simp [L, v]
  simp only [hfL, L.integral_comp_comm hv, heq, _root_.map_sum, map_smul, smul_eq_mul]

end MeasureTheory
