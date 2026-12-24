/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Cone
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.Discrepancy
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.ODE
import TauCeti.Analysis.Calculus.TangentCone.Convex

/-!
# Böhm–Wilking deformations of invariant cones

Let `V` be a real inner product space of dimension `n ≥ 3` and `Q = reactionTensor` the reaction
term of the curvature evolution `R' = Q(R)` under Ricci flow. Böhm and Wilking produce new closed
convex cones of curvature tensors invariant under this ODE by deforming known ones with the linear
map `ℓ_(a,b) = boehmWilkingDeformation a b`, which rescales the scalar and trace-free Ricci parts
of a curvature tensor and fixes its Weyl part. Their Proposition 3.2 is the starting point of the
pinching families that drive the proof that a closed manifold with 2-positive curvature operator
carries a metric of constant positive curvature.

Let `C` be a closed convex cone of algebraic curvature tensors, invariant under `R' = Q(R)`, whose
elements have nonnegative Ricci curvature, and which contains every plane curvature tensor
`planeCurvature u v`, which for orthonormal `u, v` is the curvature tensor of `S² × ℝⁿ⁻²` along
the plane of `u, v` (these are the nonnegative rank-one curvature operators). For `0 ≤ b` with
`2 a = 2 b + (n - 2) b²` and `n (n - 2) b² + 4 b ≤ 2`, that is
`b ≤ (√(2 n (n - 2) + 4) - 2) / (n (n - 2))`, the deformed cone `ℓ_(a,b)(C)` is again invariant.

The proof transports the tangency condition of Nagumo's criterion through the linear automorphism
`ℓ_(a,b)`: since `ℓ_(a,b)⁻¹ Q(ℓ_(a,b) r) = Q(r) + 2 D_(a,b)(r)`, with `D_(a,b)` the Böhm–Wilking
discrepancy, it suffices that `Q(r) + 2 D_(a,b)(r)` is a positive tangent vector of `C` at each
`r ∈ C`. Here `Q(r)` is tangent because `C` is invariant, and `D_(a,b)(r)` lies in `C`, because it
is a nonnegative combination of plane curvature tensors
(`TauCeti.FourTensor.exists_boehmWilkingDiscrepancy_eq_sum_planeCurvature`); adding an element of
a convex cone preserves positive tangency (`Convex.add_mem_posTangentConeAt`).

## Main statements

* `TauCeti.FourTensor.boehmWilkingDiscrepancy_mem_of_forall_planeCurvature_mem`: on the parameter
  curve, the discrepancy of a tensor with nonnegative Ricci curvature lies in every convex cone
  containing the plane curvature tensors, in particular
  (`TauCeti.FourTensor.boehmWilkingDiscrepancy_mem_nonnegCurvatureOperatorCone`) it has
  nonnegative curvature operator.
* `TauCeti.FourTensor.isReactionInvariant_image_boehmWilkingDeformation`: Böhm and Wilking's
  Proposition 3.2, invariance of the deformed cone `ℓ_(a,b)(C)`.

## References

* C. Böhm and B. Wilking, *Manifolds with positive curvature operators are space forms*, Ann. of
  Math. (2) 167 (2008), 1079–1097, Section 3, Proposition 3.2.
-/

public section

open scoped InnerProductSpace

noncomputable section

namespace TauCeti.FourTensor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- On the parameter curve `2 a = 2 b + (n - 2) b²` with
`0 ≤ b ≤ (√(2 n (n - 2) + 4) - 2) / (n (n - 2))`, the Böhm–Wilking discrepancy `D_(a,b)(r)` of an
algebraic curvature tensor `r` with nonnegative Ricci curvature lies in every convex cone `C` of
algebraic curvature tensors that contains all plane curvature tensors `planeCurvature u v`. -/
theorem boehmWilkingDiscrepancy_mem_of_forall_planeCurvature_mem
    {C : PointedCone ℝ (algebraicCurvatureSubmodule V)}
    (hC : ∀ u v : V, (⟨planeCurvature u v, mem_algebraicCurvatureSubmodule.mpr
      (isAlgebraicCurvature_planeCurvature u v)⟩ :
      algebraicCurvatureSubmodule V) ∈ C)
    {r : FourTensor V} (hr : IsAlgebraicCurvature r) (hric : ∀ u, 0 ≤ ricci r u u)
    (hn : 2 < Module.finrank ℝ V) {a b : ℝ} (hb : 0 ≤ b)
    (hab : 2 * a = 2 * b + ((Module.finrank ℝ V : ℝ) - 2) * b ^ 2)
    (hb' : (Module.finrank ℝ V : ℝ) * ((Module.finrank ℝ V : ℝ) - 2) * b ^ 2 + 4 * b ≤ 2) :
    (⟨boehmWilkingDiscrepancy V a b r, mem_algebraicCurvatureSubmodule.mpr
      (hr.boehmWilkingDiscrepancy a b)⟩ :
      algebraicCurvatureSubmodule V) ∈ C := by
  obtain ⟨e, -, c, -, hc, hD⟩ :=
    exists_boehmWilkingDiscrepancy_eq_sum_planeCurvature hr hric hn hb hab hb'
  have : (⟨boehmWilkingDiscrepancy V a b r, mem_algebraicCurvatureSubmodule.mpr
      (hr.boehmWilkingDiscrepancy a b)⟩ :
      algebraicCurvatureSubmodule V) = ∑ i, ∑ j, c i j •
        (⟨planeCurvature (e i) (e j), mem_algebraicCurvatureSubmodule.mpr
          (isAlgebraicCurvature_planeCurvature _ _)⟩ :
          algebraicCurvatureSubmodule V) := by
    ext1; simp [hD]
  rw [this]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    C.smul_mem (hc i j) (hC _ _)

/-- On the parameter curve `2 a = 2 b + (n - 2) b²` with
`0 ≤ b ≤ (√(2 n (n - 2) + 4) - 2) / (n (n - 2))`, the Böhm–Wilking discrepancy of an algebraic
curvature tensor with nonnegative Ricci curvature has nonnegative curvature operator. -/
theorem boehmWilkingDiscrepancy_mem_nonnegCurvatureOperatorCone
    {r : FourTensor V} (hr : IsAlgebraicCurvature r) (hric : ∀ u, 0 ≤ ricci r u u)
    (hn : 2 < Module.finrank ℝ V) {a b : ℝ} (hb : 0 ≤ b)
    (hab : 2 * a = 2 * b + ((Module.finrank ℝ V : ℝ) - 2) * b ^ 2)
    (hb' : (Module.finrank ℝ V : ℝ) * ((Module.finrank ℝ V : ℝ) - 2) * b ^ 2 + 4 * b ≤ 2) :
    (⟨boehmWilkingDiscrepancy V a b r, mem_algebraicCurvatureSubmodule.mpr
      (hr.boehmWilkingDiscrepancy a b)⟩ :
      algebraicCurvatureSubmodule V) ∈ nonnegCurvatureOperatorCone V :=
  boehmWilkingDiscrepancy_mem_of_forall_planeCurvature_mem
    (C := (nonnegCurvatureOperatorCone V).toPointedCone)
    planeCurvature_mem_nonnegCurvatureOperatorCone hr hric hn hb hab hb'

/-- **Böhm–Wilking, Proposition 3.2 (invariance).** Let `C` be a closed convex cone of algebraic
curvature tensors on a space of dimension `n ≥ 3` which is invariant under the reaction ODE
`R' = Q(R)`, whose elements have nonnegative Ricci curvature, and which contains every plane
curvature tensor `planeCurvature u v`. If `0 ≤ b`, `2 a = 2 b + (n - 2) b²` and
`n (n - 2) b² + 4 b ≤ 2`, that is `b ≤ (√(2 n (n - 2) + 4) - 2) / (n (n - 2))`, then the deformed
cone `ℓ_(a,b)(C)` is invariant under `R' = Q(R)`. -/
theorem isReactionInvariant_image_boehmWilkingDeformation
    {C : ProperCone ℝ (algebraicCurvatureSubmodule V)} (hCric : C ≤ nonnegRicciCone V)
    (hCplane : ∀ u v : V, (⟨planeCurvature u v, mem_algebraicCurvatureSubmodule.mpr
      (isAlgebraicCurvature_planeCurvature u v)⟩ :
      algebraicCurvatureSubmodule V) ∈ C)
    (hCinv : IsReactionInvariant (Subtype.val '' (C : Set (algebraicCurvatureSubmodule V))))
    (hn : 2 < Module.finrank ℝ V) {a b : ℝ} (hb : 0 ≤ b)
    (hab : 2 * a = 2 * b + ((Module.finrank ℝ V : ℝ) - 2) * b ^ 2)
    (hb' : (Module.finrank ℝ V : ℝ) * ((Module.finrank ℝ V : ℝ) - 2) * b ^ 2 + 4 * b ≤ 2) :
    IsReactionInvariant (boehmWilkingDeformation a b ''
      (Subtype.val '' (C : Set (algebraicCurvatureSubmodule V)))) := by
  obtain ⟨ha, hb0⟩ := boehmWilking_denominators_pos_of_two_mul_eq
    (by exact_mod_cast hn.le : (2 : ℝ) ≤ Module.finrank ℝ V) hb hab
  replace ha := ha.ne'
  replace hb0 := hb0.ne'
  set S := Subtype.val '' (C : Set (algebraicCurvatureSubmodule V))
  have hSconv : Convex ℝ S := C.convex.linear_image (algebraicCurvatureSubmodule V).subtype
  have hScl : IsClosed S :=
    isClosed_algebraicCurvatureSubmodule.isClosedEmbedding_subtypeVal.isClosedMap _ C.isClosed
  -- `ℓ_(a,b)` is a linear homeomorphism `e`, so `ℓ_(a,b)(S)` is closed and convex.
  set e := boehmWilkingDeformationEquiv ha hb0
  have himage : boehmWilkingDeformation a b '' S = e '' S := by simp [e]
  have heconv : Convex ℝ (e '' S) := by
    simpa using hSconv.linear_image e.toLinearEquiv.toLinearMap
  rw [himage, isReactionInvariant_iff_forall_mem_posTangentConeAt heconv
    (e.toHomeomorph.isClosedMap _ hScl)]
  rintro _ ⟨_, ⟨ρ, hρC, rfl⟩, rfl⟩
  -- Write `Q(ℓ r) = ℓ (Q(r) + 2 D(r))`; then `Q(r)` is tangent to `S` at `r` by invariance, and
  -- `2 D(r)` is the direction from `r` to `r + 2 D(r) ∈ S`.
  have hD := boehmWilkingDiscrepancy_mem_of_forall_planeCurvature_mem (C := C.toPointedCone)
    hCplane
    (mem_algebraicCurvatureSubmodule.mp ρ.property) (mem_nonnegRicciCone.mp (hCric hρC)) hn hb hab
    hb'
  have hy : ρ.val + (2 : ℝ) • boehmWilkingDiscrepancy V a b ρ.val ∈ S :=
    ⟨_, C.add_mem hρC (C.smul_mem hD zero_le_two), rfl⟩
  have hQ := (isReactionInvariant_iff_forall_mem_posTangentConeAt hSconv hScl).mp hCinv ρ.val
    ⟨ρ, hρC, rfl⟩
  have := hSconv.add_mem_posTangentConeAt hQ
    (sub_mem_posTangentConeAt_of_segment_subset (hSconv.segment_subset ⟨ρ, hρC, rfl⟩ hy))
  rw [add_sub_cancel_left, ← boehmWilkingDeformationEquiv_symm_reactionTensor ha hb0,
    ← boehmWilkingDeformationEquiv_apply ha hb0] at this
  rw [← e.apply_symm_apply (reactionTensor _)]
  exact e.mem_posTangentConeAt_image_iff.mpr this

end TauCeti.FourTensor
