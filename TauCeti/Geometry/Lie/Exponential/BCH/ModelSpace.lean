/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.LocalInverse
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Basic
import TauCeti.Geometry.Lie.Exponential.LocalInverse.ContMDiff
import TauCeti.Geometry.Lie.Exponential.Smoothness

/-!
# The local group law on the model space

The local Baker--Campbell--Hausdorff germ `TauCeti.lieLocalBCH` records the local group law
`x ∗ y = log (exp x * exp y)` of a Lie group as a germ at the origin. This file spells it out as a
function on the model space `E` of the group, in exponential coordinates
(`TauCeti.mulInvariantLocalMul`), with `log` the local logarithm `mulInvariantLog`, and shows that
on an open neighbourhood of the origin of `E × E` it is smooth, has surjective derivative, and
exponentiates to the product of the exponentials.

Smoothness comes from that of the local logarithm near the identity
(`eventually_contMDiffAt_mulInvariantLog`). The derivative is surjective near the origin because
`0 ∗ y = y` for `y` near `0`, so its partial derivative in the second variable is the identity at
the origin, and surjectivity onto a finite-dimensional space is an open condition
(`TauCeti.isOpen_setOf_surjective`).

## Main definitions

* `TauCeti.mulInvariantLocalMul I G`: the local group law `(x, y) ↦ log (exp x * exp y)` in
  exponential coordinates on the model space.

## Main results

* `TauCeti.eventually_mulInvariantLocalMul_zero_left`,
  `TauCeti.eventually_mulInvariantLocalMul_zero_right`, `TauCeti.mulInvariantLocalMul_zero_zero`:
  the origin is a two-sided identity of the local group law near the origin.
* `TauCeti.exists_isOpen_mulInvariantLocalMul`: on an open neighbourhood of the origin the local
  group law is smooth, has surjective derivative, and exponentiates to the product of the
  exponentials.
* `TauCeti.eventually_mulInvariantLocalMul_eq_add`: for a commutative group the local group law is
  addition near the origin.
-/

public section

noncomputable section

open Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [BoundarylessManifold I G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

variable (I G) in
/-- The **local group law** `x ∗ y = log (exp x * exp y)` of `G` in exponential coordinates on the
model space `E`, with `log` the local logarithm `mulInvariantLog`. Its values carry meaning only
near the origin, where the logarithm inverts the exponential
(`TauCeti.exists_isOpen_mulInvariantLocalMul`). -/
def mulInvariantLocalMul (p : E × E) : E :=
  mulInvariantLog (I := I) (G := G)
    (mulInvariantExp (I := I) (G := G) p.1 * mulInvariantExp (I := I) (G := G) p.2)

/-- Unfolding the local group law. -/
theorem mulInvariantLocalMul_def (p : E × E) :
    mulInvariantLocalMul I G p =
      mulInvariantLog (I := I) (G := G)
        (mulInvariantExp (I := I) (G := G) p.1 * mulInvariantExp (I := I) (G := G) p.2) :=
  (rfl)

/-- The origin is a left identity of the local group law near the origin: `0 ∗ y = y`. -/
theorem eventually_mulInvariantLocalMul_zero_left :
    ∀ᶠ y in 𝓝 (0 : E), mulInvariantLocalMul I G (0, y) = y := by
  have hexp0 : mulInvariantExp (I := I) (G := G) (0 : E) = 1 := mulInvariantExp_zero
  filter_upwards [eventually_mulInvariantLog_exp (I := I) (G := G)] with y hy
  simp only [mulInvariantLocalMul_def, hexp0, one_mul]
  exact hy

/-- The origin is a right identity of the local group law near the origin: `x ∗ 0 = x`. -/
theorem eventually_mulInvariantLocalMul_zero_right :
    ∀ᶠ x in 𝓝 (0 : E), mulInvariantLocalMul I G (x, 0) = x := by
  have hexp0 : mulInvariantExp (I := I) (G := G) (0 : E) = 1 := mulInvariantExp_zero
  filter_upwards [eventually_mulInvariantLog_exp (I := I) (G := G)] with x hx
  simp only [mulInvariantLocalMul_def, hexp0, mul_one]
  exact hx

/-- The local group law sends the origin to the origin: `0 ∗ 0 = 0`. -/
@[simp]
theorem mulInvariantLocalMul_zero_zero : mulInvariantLocalMul I G ((0 : E), (0 : E)) = 0 :=
  eventually_mulInvariantLocalMul_zero_left.self_of_nhds

/-- Near the origin the local group law is smooth, has surjective derivative, and exponentiates to
the product of the exponentials. -/
theorem exists_isOpen_mulInvariantLocalMul :
    ∃ Ω : Set (E × E), IsOpen Ω ∧ ((0 : E), (0 : E)) ∈ Ω ∧
      ContDiffOn ℝ ∞ (mulInvariantLocalMul I G) Ω ∧
      (∀ p ∈ Ω, Function.Surjective (fderiv ℝ (mulInvariantLocalMul I G) p)) ∧
      ∀ p ∈ Ω, mulInvariantExp (I := I) (G := G) (mulInvariantLocalMul I G p : E) =
        mulInvariantExp (I := I) (G := G) p.1 * mulInvariantExp (I := I) (G := G) p.2 := by
  set m : E × E → G := fun p ↦ mulInvariantExp (I := I) (G := G) p.1 *
    mulInvariantExp (I := I) (G := G) p.2
  have hexp := contMDiff_mulInvariantExp (I := I) (G := G)
  have hexp0 : mulInvariantExp (I := I) (G := G) (0 : E) = 1 := mulInvariantExp_zero
  have hm : ContMDiff 𝓘(ℝ, E × E) I ∞ m :=
    (hexp.comp contDiff_fst.contMDiff).mul (hexp.comp contDiff_snd.contMDiff)
  obtain ⟨N, hN, hNopen, h1N⟩ := eventually_nhds_iff.1
    ((eventually_contMDiffAt_mulInvariantLog (I := I) (G := G)).and
      (eventually_mulInvariantExp_log (I := I) (G := G)))
  set S := m ⁻¹' N
  have hSopen : IsOpen S := hNopen.preimage hm.continuous
  have h0S : ((0 : E), (0 : E)) ∈ S := by
    simpa [S, m, hexp0] using h1N
  have hsmooth : ContDiffOn ℝ ∞ (mulInvariantLocalMul I G) S := fun p hp ↦
    (contMDiffAt_iff_contDiffAt.1 ((hN _ hp).1.comp p hm.contMDiffAt)).contDiffWithinAt
  -- The partial derivative in the second variable is the identity at the origin, since
  -- `0 ∗ y = y` near `0`; surjectivity of the derivative is an open condition.
  have hD0 : (fderiv ℝ (mulInvariantLocalMul I G) ((0 : E), (0 : E))).comp
      (ContinuousLinearMap.inr ℝ E E) = ContinuousLinearMap.id ℝ E := by
    have hslice : (fun y : E ↦ mulInvariantLocalMul I G (0, y)) =ᶠ[𝓝 0] id :=
      eventually_mulInvariantLocalMul_zero_left
    have hdiff : DifferentiableAt ℝ (mulInvariantLocalMul I G) ((0 : E), (0 : E)) :=
      (hsmooth.contDiffAt (hSopen.mem_nhds h0S)).differentiableAt (by simp)
    rw [← TauCeti.fderiv_slice_right hdiff, hslice.fderiv_eq, fderiv_id]
  refine ⟨S ∩ fderiv ℝ (mulInvariantLocalMul I G) ⁻¹' {A | Function.Surjective A},
    (hsmooth.continuousOn_fderiv_of_isOpen hSopen (by simp)).isOpen_inter_preimage hSopen
      isOpen_setOf_surjective, ⟨h0S, fun z ↦ ⟨(0, z), congrArg (· z) hD0⟩⟩,
    hsmooth.mono inter_subset_left, fun p hp ↦ hp.2, fun p hp ↦ (hN _ hp.1).2⟩

/-- For a commutative group the local group law is addition near the origin: `x ∗ y = x + y`,
since the exponential is then a homomorphism and the logarithm inverts it near the origin. -/
theorem eventually_mulInvariantLocalMul_eq_add [IsMulCommutative G] :
    ∀ᶠ p in 𝓝 ((0 : E), (0 : E)), mulInvariantLocalMul I G p = p.1 + p.2 := by
  have hadd : Tendsto (fun p : E × E ↦ p.1 + p.2) (𝓝 ((0 : E), (0 : E))) (𝓝 0) := by
    simpa using (continuous_add (M := E)).tendsto ((0 : E), (0 : E))
  filter_upwards [hadd.eventually (eventually_mulInvariantLog_exp (I := I) (G := G))] with p hp
  have hexp : mulInvariantExp (I := I) (G := G) p.1 * mulInvariantExp (I := I) (G := G) p.2 =
      mulInvariantExp (I := I) (G := G) (p.1 + p.2) :=
    (GroupLieAlgebra.mulInvariantExp_add (I := I) (G := G) p.1 p.2).symm
  rw [mulInvariantLocalMul_def, hexp]
  exact hp

end TauCeti
