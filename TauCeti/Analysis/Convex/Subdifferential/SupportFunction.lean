/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SupportFunction
import TauCeti.Analysis.Convex.Extrema
import TauCeti.Analysis.Convex.Extreme

/-!
# The subdifferential of a support function

Let `E` and `F` be real vector spaces paired by `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`, and let
`σ_C y = ⨆ x ∈ C, B x y` be the support function of a set `C ⊆ E`. Its subgradients at `y : F` are
points of `E`, for the transposed pairing `B.flip`. If `E` is locally convex and `B` represents its
continuous linear functionals, then `∂σ_C(y)` is the set of points of the closed convex hull of `C`
at which `B · y` takes the value `σ_C y`, that is, the face of the closed convex hull exposed by
`y`. If the convex hull of `C` is closed, for instance if `C` is finite, or compact in finite
dimension, then `∂σ_C(y)` is the convex hull of the points of `C` itself at which `B · y` takes the
value `σ_C y`.

A maximum of linear functions is a support function, so the second statement computes its
subgradients from the functions that attain the maximum.

On a real Hilbert space the file also bounds the set of all subgradients of a function `u` that is
compared with the support function `h_K` of a set `K`. If `u ≤ h_K + C`, then every subgradient of
`u` lies in the closed convex hull of `K`; if `K` is bounded, `u` is continuous, the space is
finite-dimensional and `h_K - C ≤ u`, then every interior point of `K` is a subgradient of `u`.

## Main results

* `TauCeti.mem_subdifferential_flip_supportFunction_iff`: the subgradients of `σ_C` at `y`, for any
  pairing.
* `TauCeti.subdifferential_flip_supportFunction`: `∂σ_C(y)` as a face of the closed convex hull;
  `TauCeti.subdifferential_innerₗ_supportFunction_innerₗ` is the Hilbert space case.
* `TauCeti.subdifferential_flip_supportFunction_eq_convexHull`: `∂σ_C(y)` as the convex hull of the
  maximizers in `C`, when the convex hull of `C` is closed;
  `TauCeti.subdifferential_innerₗ_supportFunction_innerₗ_eq_convexHull` is the Hilbert space case.
* `Set.Nonempty.subgradientImage_univ_subset_closure_convexHull` and
  `Bornology.IsBounded.interior_subset_subgradientImage_univ`: bounds on the set of all subgradients
  of a function at bounded distance from a support function.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970, Corollary 23.5.3.
* J.-B. Hiriart-Urruty and C. Lemaréchal, *Convex Analysis and Minimization Algorithms I*,
  Grundlehren der mathematischen Wissenschaften 305, Springer 1993, Chapter VI.
-/

public section

open Filter InnerProductSpace Metric Set
open scoped RealInnerProductSpace

namespace TauCeti

section Pairing

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {C : Set E} {x : E} {y : F}

/-- A point `x` is a subgradient of the support function `σ_C` at `y` exactly when `B x ≤ σ_C`
everywhere, with equality at `y`. -/
theorem mem_subdifferential_flip_supportFunction_iff :
    x ∈ subdifferential B.flip (supportFunction B C) y ↔
      (∀ z, (B x z : EReal) ≤ supportFunction B C z) ∧ supportFunction B C y = B x y := by
  simp only [mem_subdifferential_iff_of_forall_smul B.flip
    fun _ ht ↦ supportFunction_smul B C ht y, LinearMap.flip_apply]

end Pairing

section DualPairing

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [AddCommGroup F] [Module ℝ F]
  {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {C : Set E}

/-- **The subdifferential of a support function.** For a pairing `B` that represents every
continuous linear functional on the locally convex space `E` and makes every functional `B · y`
continuous, the subgradients of `σ_C` at `y` are the points of the closed convex hull of `C` at
which `B · y` takes the value `σ_C y`. -/
theorem subdifferential_flip_supportFunction (hB : ∀ ℓ : E →L[ℝ] ℝ, ∃ y, ∀ x, B x y = ℓ x)
    (hBc : ∀ y, Continuous fun x ↦ B x y) (C : Set E) (y : F) :
    subdifferential B.flip (supportFunction B C) y =
      {x ∈ closure (convexHull ℝ C) | (B x y : EReal) = supportFunction B C y} := by
  ext x
  rw [mem_subdifferential_flip_supportFunction_iff,
    ← mem_closure_convexHull_iff_forall_le_supportFunction hB hBc, eq_comm]
  rfl

/-- **The subdifferential of a maximum of linear functions.** Let `B` be a pairing that represents
every continuous linear functional on the locally convex space `E` and makes every functional
`B · y` continuous. If the convex hull of `C` is closed, the subdifferential of `σ_C` at `y` is the
convex hull of the points of `C` at which `B · y` takes the value `σ_C y`. -/
theorem subdifferential_flip_supportFunction_eq_convexHull
    (hB : ∀ ℓ : E →L[ℝ] ℝ, ∃ y, ∀ x, B x y = ℓ x) (hBc : ∀ y, Continuous fun x ↦ B x y)
    (hC : IsClosed (convexHull ℝ C)) (y : F) :
    subdifferential B.flip (supportFunction B C) y =
      convexHull ℝ {x ∈ C | (B x y : EReal) = supportFunction B C y} := by
  rw [subdifferential_flip_supportFunction hB hBc, hC.closure_eq]
  by_cases hσ : ∃ c : ℝ, supportFunction B C y = c
  · obtain ⟨c, hc⟩ := hσ
    have hle : ∀ x ∈ C, B.flip y x ≤ c := fun x hx ↦
      EReal.coe_le_coe_iff.1 (hc ▸ le_supportFunction B hx y)
    simpa only [hc, EReal.coe_eq_coe_iff, LinearMap.flip_apply] using
      (B.flip y).setOf_mem_convexHull_eq_of_le hle
  · -- An infinite value is not attained, so both sides are empty.
    have hne (x : E) : (B x y : EReal) ≠ supportFunction B C y := fun h ↦ hσ ⟨_, h.symm⟩
    simp only [hne, and_false, ofPred_false, convexHull_empty]

end DualPairing

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On a real Hilbert space, the subgradients of the support function `σ_C` at `y` are the points
`x` of the closed convex hull of `C` with `⟪x, y⟫ = σ_C y`. -/
theorem subdifferential_innerₗ_supportFunction_innerₗ (C : Set H) (y : H) :
    subdifferential (innerₗ H) (supportFunction (innerₗ H) C) y =
      {x ∈ closure (convexHull ℝ C) | (innerₗ H x y : EReal) = supportFunction (innerₗ H) C y} := by
  simpa only [flip_innerₗ] using
    subdifferential_flip_supportFunction exists_innerₗ_eq continuous_innerₗ_apply_left C y

/-- On a real Hilbert space, if the convex hull of `C` is closed, the subdifferential of the support
function `σ_C` at `y` is the convex hull of the points `x ∈ C` with `⟪x, y⟫ = σ_C y`. -/
theorem subdifferential_innerₗ_supportFunction_innerₗ_eq_convexHull {C : Set H}
    (hC : IsClosed (convexHull ℝ C)) (y : H) :
    subdifferential (innerₗ H) (supportFunction (innerₗ H) C) y =
      convexHull ℝ {x ∈ C | (innerₗ H x y : EReal) = supportFunction (innerₗ H) C y} := by
  simpa only [flip_innerₗ] using subdifferential_flip_supportFunction_eq_convexHull
    exists_innerₗ_eq continuous_innerₗ_apply_left hC y

end Hilbert

section Comparison

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : Set H} {u : H → ℝ} {C : ℝ}

/-- If `u` exceeds the real support function of a nonempty set `K` by at most a constant, then every
subgradient of `u` lies in the closed convex hull of `K`. -/
theorem _root_.Set.Nonempty.subgradientImage_univ_subset_closure_convexHull [CompleteSpace H]
    (hne : K.Nonempty) (hu : ∀ x, u x ≤ realSupportFunction K x + C) :
    subgradientImage (innerₗ H) (fun x => (u x : EReal)) univ ⊆ closure (convexHull ℝ K) := by
  intro y hy
  obtain ⟨x, -, hx⟩ := (mem_subgradientImage_iff _).1 hy
  rw [mem_subdifferential_coe_iff] at hx
  rw [mem_closure_convexHull_iff_forall_inner_le_supportFunction]
  intro v
  by_cases hv : BddAbove ((fun z => ⟪z, v⟫) '' K)
  swap
  · -- In a direction in which `K` is unbounded the support function is `⊤`.
    have htop : supportFunction (innerₗ H) K v = ⊤ := by
      by_contra h
      exact hv ((supportFunction_ne_top_iff _).1 h)
    exact htop ▸ le_top
  rw [← coe_realSupportFunction hne hv, EReal.coe_le_coe_iff]
  -- Test the subgradient inequality at `t • v` and let `t → ∞`.
  by_contra! hlt
  set D := C - u x + ⟪x, y⟫
  obtain ⟨t, ht⟩ := exists_gt (max 0 (D / (⟪y, v⟫ - realSupportFunction K v)))
  have ht0 : 0 < t := (le_max_left _ _).trans_lt ht
  have h₁ := (div_lt_iff₀ (sub_pos.2 hlt)).1 ((le_max_right _ _).trans_lt ht)
  have h₂ := (hx (t • v)).trans (hu (t • v))
  rw [realSupportFunction_smul_right K ht0.le, innerₗ_apply_apply, inner_sub_left,
    real_inner_smul_left, real_inner_comm y v] at h₂
  simp only [D] at h₁
  linarith

/-- If a continuous function `u` is at least the support function of a bounded set `K` minus a
constant, then every interior point of `K` is a subgradient of `u`. -/
theorem _root_.Bornology.IsBounded.interior_subset_subgradientImage_univ [FiniteDimensional ℝ H]
    (hb : Bornology.IsBounded K) (hc : Continuous u)
    (hu : ∀ x, realSupportFunction K x - C ≤ u x) :
    interior K ⊆ subgradientImage (innerₗ H) (fun x => (u x : EReal)) univ := by
  intro y hy
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  -- `u - ⟪·, y⟫` grows at least like `ε ‖·‖`, so it has a minimum, where `y` is a subgradient.
  have hgrow (z : H) : ε * ‖z‖ - C ≤ u z - ⟪z, y⟫ := by
    have h := realSupportFunction_mono (nonempty_closedBall.2 hε.le) hball
      (hb.image_inner z).bddAbove
    rw [realSupportFunction_closedBall y z hε.le, real_inner_comm] at h
    linarith [hu z]
  obtain ⟨x, hx⟩ := Continuous.exists_forall_le (f := fun z => u z - ⟪z, y⟫) (by fun_prop)
    (tendsto_atTop_mono hgrow (tendsto_atTop_add_const_right _ _
      (tendsto_norm_cocompact_atTop.const_mul_atTop hε)))
  refine (mem_subgradientImage_iff _).2 ⟨x, mem_univ x, ?_⟩
  exact (mem_subdifferential_coe_iff_isMinOn_sub _ _).2 fun z _ => hx z

end Comparison

end TauCeti
