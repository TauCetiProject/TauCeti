/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SupportFunction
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
compared with the real support function `h_K` of a set `K` (`Set.realSupportFunction`). If `K` is
nonempty and `u ≤ h_K + C`, then every subgradient of `u` lies in the closed convex hull of `K`; if
`K` is bounded, `u` is lower semicontinuous, the space is finite-dimensional and `h_K - C ≤ u`, then
every interior point of `K` is a subgradient of `u`.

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

open InnerProductSpace Metric Set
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
  by_contra hyK
  -- Conjugation reverses `u ≤ h_K + C`, and the conjugate of `h_K` is `⊤` off the closed hull.
  have hle : (fun x => (u x : EReal)) ≤ fun x => supportFunction (innerₗ H) K x + (C : EReal) :=
    fun x => (EReal.coe_le_coe_iff.2 (hu x)).trans <| by
      rw [EReal.coe_add, realSupportFunction_def]
      exact add_le_add (EReal.coe_toReal_le (supportFunction_ne_bot _ hne x)) le_rfl
  have h := fenchelConjugate_antitone (innerₗ H) hle y
  rw [fenchelConjugate_add_const, fenchelConjugate_innerₗ_supportFunction_innerₗ,
    constraintIndicator_of_notMem hyK, EReal.top_sub_coe, top_le_iff] at h
  exact fenchelConjugate_ne_top_of_mem_subdifferential _ hx h

/-- If a lower semicontinuous function `u` is at least the support function of a bounded set `K`
minus a constant, then every interior point of `K` is a subgradient of `u`. -/
theorem _root_.Bornology.IsBounded.interior_subset_subgradientImage_univ [FiniteDimensional ℝ H]
    (hb : Bornology.IsBounded K) (hc : LowerSemicontinuous u)
    (hu : ∀ x, realSupportFunction K x - C ≤ u x) :
    interior K ⊆ subgradientImage (innerₗ H) (fun x => (u x : EReal)) univ := by
  intro y hy
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  -- `u - ⟪·, y⟫` grows at least like `ε ‖·‖`, so its minimum over a large ball is a global
  -- minimum, where `y` is a subgradient.
  have hgrow (z : H) : ε * ‖z‖ - C ≤ u z - ⟪z, y⟫ := by
    have h := realSupportFunction_mono (nonempty_closedBall.2 hε.le) hball
      (hb.image_inner z).bddAbove
    rw [realSupportFunction_closedBall y z hε.le, real_inner_comm] at h
    linarith [hu z]
  have hlsc : LowerSemicontinuous fun z => u z - ⟪z, y⟫ := by
    simpa only [sub_eq_add_neg] using
      hc.add (g := fun z => -⟪z, y⟫) (Continuous.lowerSemicontinuous (by fun_prop))
  have h0 : (0 : H) ∈ closedBall 0 ((u 0 + C) / ε) := by
    refine mem_closedBall_self (div_nonneg ?_ hε.le)
    simpa [neg_le_iff_add_nonneg] using hgrow 0
  obtain ⟨x, -, hx⟩ := (hlsc.lowerSemicontinuousOn _).exists_isMinOn ⟨0, h0⟩
    (isCompact_closedBall 0 _)
  refine (mem_subgradientImage_iff _).2 ⟨x, mem_univ x, ?_⟩
  refine (mem_subdifferential_coe_iff_isMinOn_sub _ _).2 fun z _ => ?_
  by_cases hz : z ∈ closedBall 0 ((u 0 + C) / ε)
  · exact hx hz
  · rw [mem_closedBall_zero_iff, not_le, div_lt_iff₀' hε] at hz
    have hx0 : u x - ⟪x, y⟫ ≤ u 0 := by simpa using hx h0
    exact hx0.trans ((le_sub_iff_add_le.2 hz.le).trans (hgrow z))

end Comparison

end TauCeti
