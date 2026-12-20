/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Section
public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Measure.Parametrization
import TauCeti.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.TangentLattice
import TauCeti.Geometry.Manifold.Measure.Differentiable
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# The Liouville measure in angle coordinates over a parametrized section

Let a connected commutative Lie group `G` with Lie algebra `𝔤`, such as a torus, with `n = dim G`,
so that every element of `G` is an exponential `exp ξ`, act smoothly on a manifold `M` of dimension
`2 (r + n)`, preserving a two-form `σ`, with moment map `μ : M → 𝔤*`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData`). Let `s : 𝔤* × ℝ^{2r} → M` be a smooth
*section* of the moment map over an open set `U`: `μ (s (c, b)) = c`, with free orbits through its
values, meeting every orbit at most once. The extra coordinates `b ∈ ℝ^{2r}` parametrize the section
within each level, as a chart of the reduced space does.

Fix vectors `Rᵢ` of the Lie algebra forming a basis of the period lattice
`{ξ | exp (2π ξ) = 1}`, and the dual covectors `Dⱼ`. The **angle map** of the section
(`TauCeti.sectionAngleMap`) is

`Φ(θ, a, b) = exp (∑ᵢ θᵢ Rᵢ) • s (∑ⱼ aⱼ Dⱼ, b)`.

It is the angle map `TauCeti.torusAngleMap` of `s` read in the linear coordinates
`(θ, a, b) ↦ (∑ᵢ θᵢ Rᵢ, ∑ⱼ aⱼ Dⱼ, b)`, and sweeps the section around by the group. This file
computes the Liouville measure `|σ^(r+n)| / (r+n)!` of the saturation `{g • s p | p ∈ U}` of the
section in these coordinates
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.liouvilleMeasure_restrict_eq_map_withDensity`): it is
the image under `Φ` of Lebesgue measure on

`{(θ, a, b) | θ ∈ (0, 2π)ⁿ, (∑ⱼ aⱼ Dⱼ, b) ∈ U}`

weighted by the *fibre volume density* `|J(∑ⱼ aⱼ Dⱼ, b)|`, where `J(p)` is the symplectic volume
`σ^r / r!` at `s p` of the images under `ds_p` of the standard basis of the parameter directions
(`TauCeti.SmoothTwoForm.fiberVolumeDensity`). Pushing forward along the moment map, the
Duistermaat–Heckman measure of the saturation is `(2π)ⁿ` times the image under
`(a, b) ↦ ∑ⱼ aⱼ Dⱼ` of the measure `|J(∑ⱼ aⱼ Dⱼ, b)| da db`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_eq`): the orbits
contribute the volume `(2π)ⁿ` of the box of angles, and the parameter directions the fibre volume.

The computation is pointwise. In the frame `(∂_θ₁, ∂_a₁, …, ∂_θₙ, ∂_aₙ, ∂_b₁, …, ∂_b₂ᵣ)`, the
differential of `Φ` sends `∂_θᵢ` to the fundamental vector field of `Rᵢ`, and `∂_aⱼ` and `∂_bₗ`
to the images under the action of `ds(Dⱼ, 0)` and `ds(0, eₗ)`. The orbits are isotropic, since
`μ` is invariant, and an orbit direction `ξ_M` pairs with the image of `ds u` to
`dμ(ds u)(ξ) = u.1 ξ`, since `μ ∘ s` is the first projection. So the angle directions pair with
the action directions by `Dⱼ(Rᵢ) = δᵢⱼ` and vanish against the parameter directions, and the
symplectic volume on this frame is the volume `σ^r / r!` of the parameter directions
(`ContinuousAlternatingMap.inv_factorial_mul_wedgePow_add_apply_append`), moved back to the section
by the invariance of `σ`. On the open box `θ ∈ (0, 2π)ⁿ` the angle map is injective
(`TauCeti.injOn_sectionAngleMap`), since two angles with the same image differ by a period, whose
coordinates are integers; it covers the saturation up to the image of the boundary of the box
(`TauCeti.setOf_smul_subset_image_sectionAngleMap`), which is Liouville-null.

For `r = 0`, when the fibre volume density is `1` (`TauCeti.SmoothTwoForm.fiberVolumeDensity_zero`),
this computes the Duistermaat–Heckman measure of a symplectic toric manifold over the interior of
its moment polytope
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.duistermaatHeckmanMeasure_eq_smul_restrict`). When the
parameters `b` chart the reduced spaces of the levels, the density `J` is the density of their
reduced volumes, which is the local content of the Duistermaat–Heckman theorem that the density of
the Duistermaat–Heckman measure over a set of regular values with free action is `(2π)ⁿ` times the
reduced volume.

## Main definitions

* `TauCeti.sectionAngleMap I G R D s`: the angle map `(θ, a, b) ↦ exp (∑ᵢ θᵢ Rᵢ) • s (∑ⱼ aⱼ Dⱼ, b)`
  of a map `s : 𝔤* × ℝ^{2r} → M`.
* `TauCeti.SmoothTwoForm.fiberVolumeDensity σ r s p`: the symplectic volume `σ^r / r!` at `s p` of
  the images under `ds_p` of the standard basis of the parameter directions.

## Main results

* `TauCeti.mfderiv_sectionAngleMap_angle`, `TauCeti.mfderiv_sectionAngleMap_section`: the
  differential of the angle map.
* `TauCeti.SmoothTwoForm.continuousOn_fiberVolumeDensity`: the fibre volume density is continuous.
* `TauCeti.SmoothTwoForm.aemeasurable_ofReal_abs_fiberVolumeDensity` and
  `TauCeti.measurableSet_setOf_sum_smul_mem_and_mem`: in action coordinates, the fibre volume
  density is measurable and so is the part of a section landing in a measurable set.
* `TauCeti.SmoothTwoForm.aemeasurable_indicator_ofReal_abs_fiberVolumeDensity`: so is the fibre
  volume density extended by zero off that part.
* `TauCeti.injOn_sectionAngleMap`: the angle map is injective on the open box of angles.
* `TauCeti.setOf_smul_subset_image_sectionAngleMap`: the angle map covers the saturation of the
  section.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.liouvilleMeasure_restrict_eq_map_withDensity`: the
  Liouville measure of the saturation of the section is the image under the angle map of Lebesgue
  measure on the box, weighted by the fibre volume density.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_eq`: the
  Duistermaat–Heckman measure of the saturation of the section.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_inter_eq`: the same
  for the part of the saturation in a measurable invariant set.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 2.
-/

public section

noncomputable section

open Filter Function MeasureTheory Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
  [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  {n r : ℕ}

/-! ### The angle map of a parametrized section -/

variable (I G) in
/-- The **angle map** `(θ, a, b) ↦ exp (∑ᵢ θᵢ Rᵢ) • s (∑ⱼ aⱼ Dⱼ, b)` of a map
`s : 𝔤* × ℝ^{2r} → M`, typically a section of a moment map, for vectors `Rᵢ` of the Lie algebra
`𝔤 = E` and covectors `Dⱼ` of `𝔤*`: the angle map `TauCeti.torusAngleMap` of `s` in the linear
coordinates `(θ, a, b) ↦ (∑ᵢ θᵢ Rᵢ, ∑ⱼ aⱼ Dⱼ, b)`. -/
def sectionAngleMap (R : Fin n → E) (D : Fin n → StrongDual ℝ E)
    (s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M)
    (w : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) : M :=
  mulInvariantExp (I := I) (G := G) (∑ i, w.1 i • R i : E) • s (∑ j, w.2.1 j • D j, w.2.2)

omit [TopologicalSpace M] in
/-- The angle map sends `(θ, a, b)` to `exp (∑ᵢ θᵢ Rᵢ) • s (∑ⱼ aⱼ Dⱼ, b)`. -/
@[simp]
theorem sectionAngleMap_apply (R : Fin n → E) (D : Fin n → StrongDual ℝ E)
    (s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M) (θ a : Fin n → ℝ) (b : Fin (2 * r) → ℝ) :
    sectionAngleMap I G R D s (θ, a, b) =
      mulInvariantExp (I := I) (G := G) (∑ i, θ i • R i : E) • s (∑ j, a j • D j, b) :=
  (rfl)

variable {R : Fin n → E} {D : Fin n → StrongDual ℝ E}
  {s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} {U : Set (StrongDual ℝ E × (Fin (2 * r) → ℝ))}

/-- The linear coordinates `(θ, a, b) ↦ (∑ᵢ θᵢ Rᵢ, ∑ⱼ aⱼ Dⱼ, b)` of `𝔤 × 𝔤* × ℝ^{2r}` given by
vectors `Rᵢ` of the Lie algebra `𝔤` and covectors `Dⱼ` of `𝔤*`. -/
private def angleCoord (R : Fin n → E) (D : Fin n → StrongDual ℝ E) :
    ((Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) →L[ℝ]
      E × StrongDual ℝ E × (Fin (2 * r) → ℝ) :=
  LinearMap.toContinuousLinearMap ((Fintype.linearCombination ℝ R).prodMap
    ((Fintype.linearCombination ℝ D).prodMap LinearMap.id))

omit [FiniteDimensional ℝ E] in
/-- The linear coordinates send `(θ, a, b)` to `(∑ᵢ θᵢ Rᵢ, ∑ⱼ aⱼ Dⱼ, b)`. -/
private theorem angleCoord_apply (w : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) :
    angleCoord R D w = (∑ i, w.1 i • R i, ∑ j, w.2.1 j • D j, w.2.2) :=
  rfl

omit [TopologicalSpace M] in
/-- The angle map is `TauCeti.torusAngleMap` read in the linear coordinates. -/
private theorem sectionAngleMap_eq_comp :
    sectionAngleMap I G R D s = torusAngleMap I G s ∘ angleCoord R D :=
  funext fun _ ↦ (torusAngleMap_apply (I := I) (G := G) s _ _).symm

omit [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ M] in
/-- The angle map is smooth wherever the section is. -/
theorem contMDiffOn_sectionAngleMap
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U) :
    ContMDiffOn 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞
      (sectionAngleMap I G R D s) {w | (∑ j, w.2.1 j • D j, w.2.2) ∈ U} := by
  rw [sectionAngleMap_eq_comp]
  exact (contMDiffOn_torusAngleMap hs).comp (angleCoord R D).contMDiffOn
    fun _ hw ↦ ⟨mem_univ _, hw⟩

omit [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ M] in
/-- The angle map is differentiable over the open domain of a smooth section. -/
theorem mdifferentiableAt_sectionAngleMap (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U)
    {w : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)} (hw : (∑ j, w.2.1 j • D j, w.2.2) ∈ U) :
    MDifferentiableAt 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E')
      (sectionAngleMap I G R D s) w := by
  rw [sectionAngleMap_eq_comp]
  exact (mdifferentiableAt_torusAngleMap hU hs hw _).comp w (angleCoord R D).mdifferentiableAt

omit [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ M] in
/-- By the chain rule, the differential of the angle map is the differential of
`TauCeti.torusAngleMap` read in the linear coordinates. -/
private theorem mfderiv_sectionAngleMap (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U)
    {w : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)} (hw : (∑ j, w.2.1 j • D j, w.2.2) ∈ U)
    (v : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) :
    mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E')
        (sectionAngleMap I G R D s) w v =
      mfderiv 𝓘(ℝ, E × StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') (torusAngleMap I G s)
        (angleCoord R D w) (angleCoord R D v) := by
  rw [sectionAngleMap_eq_comp]
  exact (mfderiv_comp_apply w (mdifferentiableAt_torusAngleMap hU hs hw _)
    (angleCoord R D).mdifferentiableAt v).trans
      (congrArg _ (congrArg (fun L : ((Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) →L[ℝ]
        E × StrongDual ℝ E × (Fin (2 * r) → ℝ) ↦ L v) ((angleCoord R D).mfderiv_eq (x := w))))

omit [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ M] in
/-- **The angle directions.** In a direction `(θ', 0, 0)`, the angle map moves its points along
the fundamental vector field of `∑ᵢ θ'ᵢ Rᵢ`. -/
theorem mfderiv_sectionAngleMap_angle (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U)
    {w : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)} (hw : (∑ j, w.2.1 j • D j, w.2.2) ∈ U)
    (θ' : Fin n → ℝ) :
    mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E')
        (sectionAngleMap I G R D s) w (θ', 0, 0) =
      fundamentalVectorField (I := I) (G := G) 𝓘(ℝ, E') (∑ i, θ' i • R i : E)
        (sectionAngleMap I G R D s w) := by
  rw [mfderiv_sectionAngleMap hU hs hw, sectionAngleMap_eq_comp, comp_apply, angleCoord_apply,
    angleCoord_apply]
  -- The direction `(θ', 0, 0)` reads `(∑ᵢ θ'ᵢ Rᵢ, 0)` in `𝔤 × (𝔤* × ℝ^{2r})`.
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, Prod.mk_zero_zero]
  exact mfderiv_torusAngleMap_inl hU hs hw _ _

omit [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ M] in
/-- **The section directions.** In a direction `(0, a', b')`, the angle map at `(θ, a, b)` is the
section followed by the action of `exp (∑ᵢ θᵢ Rᵢ)`: its differential is the image under that
action of `ds (∑ⱼ a'ⱼ Dⱼ, b')`. -/
theorem mfderiv_sectionAngleMap_section (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U)
    {w : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)} (hw : (∑ j, w.2.1 j • D j, w.2.2) ∈ U)
    (a' : Fin n → ℝ) (b' : Fin (2 * r) → ℝ) :
    mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E')
        (sectionAngleMap I G R D s) w (0, a', b') =
      mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E')
        (fun x : M ↦ mulInvariantExp (I := I) (G := G) (∑ i, w.1 i • R i : E) • x)
        (s (∑ j, w.2.1 j • D j, w.2.2))
        (mfderiv 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') s
          (∑ j, w.2.1 j • D j, w.2.2) (∑ j, a' j • D j, b')) := by
  rw [mfderiv_sectionAngleMap hU hs hw, angleCoord_apply, angleCoord_apply]
  -- The direction `(0, a', b')` reads `(0, (∑ⱼ a'ⱼ Dⱼ, b'))` in `𝔤 × (𝔤* × ℝ^{2r})`.
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
  exact mfderiv_torusAngleMap_inr hU hs hw _ _

/-! ### The fibre volume density -/

namespace SmoothTwoForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (r) in
/-- The **fibre volume density** of a map `s : F × ℝ^{2r} → M` at `p`: the symplectic volume
`σ^r / r!` at `s p` of the images under `ds_p` of the standard basis `(0, eₗ)` of the parameter
directions `ℝ^{2r}`. For a section of a moment map whose parameters run through a level, it is the
density of the reduced volume in these parameters. -/
def fiberVolumeDensity (σ : SmoothTwoForm 𝓘(ℝ, E') M) (s : F × (Fin (2 * r) → ℝ) → M)
    (p : F × (Fin (2 * r) → ℝ)) : ℝ :=
  (σ.volumeForm r).val (s p) fun l ↦
    mfderiv 𝓘(ℝ, F × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') s p (0, Pi.single l 1)

omit [FiniteDimensional ℝ E'] in
variable (r) in
/-- The fibre volume density is the symplectic volume of the parameter directions. -/
theorem fiberVolumeDensity_apply (σ : SmoothTwoForm 𝓘(ℝ, E') M) (s : F × (Fin (2 * r) → ℝ) → M)
    (p : F × (Fin (2 * r) → ℝ)) :
    σ.fiberVolumeDensity r s p = (σ.volumeForm r).val (s p) fun l ↦
      mfderiv 𝓘(ℝ, F × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') s p (0, Pi.single l 1) :=
  (rfl)

omit [FiniteDimensional ℝ E'] in
/-- With no parameter directions, the fibre volume density is the constant `1`, the value of the
empty wedge power. -/
@[simp]
theorem fiberVolumeDensity_zero (σ : SmoothTwoForm 𝓘(ℝ, E') M) (s : F × (Fin (2 * 0) → ℝ) → M)
    (p : F × (Fin (2 * 0) → ℝ)) : σ.fiberVolumeDensity 0 s p = 1 := by
  rw [fiberVolumeDensity_apply, volumeForm_apply, smul_apply,
    ContinuousAlternatingMap.wedgePow_zero_apply]
  simp

omit [FiniteDimensional ℝ E'] in
/-- **The fibre volume density is continuous** on an open set on which `s` is `C¹`. -/
theorem continuousOn_fiberVolumeDensity (σ : SmoothTwoForm 𝓘(ℝ, E') M)
    {s : F × (Fin (2 * r) → ℝ) → M} {U : Set (F × (Fin (2 * r) → ℝ))} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, F × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') 1 s U) :
    ContinuousOn (σ.fiberVolumeDensity r s) U :=
  (((σ.volumeForm r).isSmoothForm.of_le (by simp)).continuousOn_mpullback_apply hU hs
    fun l ↦ (0, Pi.single l 1)).congr fun p _ ↦
    (mpullback_apply s (σ.volumeForm r).val p fun l ↦ (0, Pi.single l 1)).symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- **The fibre volume density is measurable in action coordinates.** For a `C¹` family of maps
`s` over an open set `U`, the absolute fibre volume density of `s` at `(∑ⱼ aⱼ Bⱼ, b)` is almost
everywhere measurable in `(a, b)` on every set of coordinates whose points `(∑ⱼ aⱼ Bⱼ, b)` lie in
`U`. -/
theorem aemeasurable_ofReal_abs_fiberVolumeDensity (σ : SmoothTwoForm 𝓘(ℝ, E') M)
    (B : Fin n → StrongDual ℝ E) {s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M}
    {U : Set (StrongDual ℝ E × (Fin (2 * r) → ℝ))} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') 1 s U)
    {W : Set ((Fin n → ℝ) × (Fin (2 * r) → ℝ))} (hW : ∀ q ∈ W, (∑ j, q.1 j • B j, q.2) ∈ U) :
    AEMeasurable (fun q : (Fin n → ℝ) × (Fin (2 * r) → ℝ) ↦
      ENNReal.ofReal |σ.fiberVolumeDensity r s (∑ j, q.1 j • B j, q.2)|) (volume.restrict W) := by
  have hK : Continuous fun q : (Fin n → ℝ) × (Fin (2 * r) → ℝ) ↦ (∑ j, q.1 j • B j, q.2) := by
    fun_prop
  exact (ENNReal.measurable_ofReal.comp continuous_abs.measurable).comp_aemeasurable
    (((σ.continuousOn_fiberVolumeDensity hU hs).comp hK.continuousOn fun _ hq ↦ hq).aemeasurable
      (hU.preimage hK).measurableSet |>.mono_measure
        (Measure.restrict_mono (fun q (hq : q ∈ W) ↦ hW q hq) le_rfl))

end SmoothTwoForm

/-! ### The coordinate frame -/

/-- The standard frame `(e₁, f₁, …, eₙ, fₙ)` of `ℝⁿ × ℝⁿ`, indexed by pairs: `(i, 0) ↦ (eᵢ, 0)` and
`(i, 1) ↦ (0, eᵢ)`. -/
private def stdFrame (p : Fin n × Fin 2) : (Fin n → ℝ) × (Fin n → ℝ) :=
  if p.2 = 0 then (Pi.single p.1 1, 0) else (0, Pi.single p.1 1)

/-- The frame vector `(i, 0)` is the angle direction `(eᵢ, 0)`. -/
private theorem stdFrame_zero (i : Fin n) : stdFrame (i, 0) = (Pi.single i 1, 0) := by
  simp [stdFrame]

/-- The frame vector `(j, 1)` is the action direction `(0, eⱼ)`. -/
private theorem stdFrame_one (j : Fin n) : stdFrame (j, 1) = (0, Pi.single j 1) := by
  simp [stdFrame]

variable (n) in
/-- The standard frame `(eᵢ, 0), (0, eᵢ)` of `ℝⁿ × ℝⁿ` as a basis. -/
private def stdBasis : Basis (Fin n × Fin 2) ℝ ((Fin n → ℝ) × (Fin n → ℝ)) :=
  ((Pi.basisFun ℝ (Fin n)).prod (Pi.basisFun ℝ (Fin n))).reindex
    ((Equiv.prodCongr (Equiv.refl (Fin n)) finTwoEquiv).trans
      ((Equiv.prodComm _ _).trans (Equiv.boolProdEquivSum _))).symm

private theorem coe_stdBasis : ⇑(stdBasis n) = stdFrame := by
  funext ⟨i, k⟩
  fin_cases k <;> simp [stdBasis, stdFrame, finTwoEquiv, Equiv.boolProdEquivSum]

/-- The standard frame normalizes Lebesgue measure. -/
private theorem addHaar_stdBasis : (stdBasis n).addHaar = volume := by
  rw [stdBasis, Basis.addHaar_reindex, Basis.prod_addHaar, Basis.addHaar_basisFun,
    Measure.volume_eq_prod]

variable (n r) in
/-- The indices of the coordinate frame: the `n` pairs `(θᵢ, aᵢ)` in the interleaved order, then
the `2r` parameters. -/
private def frameEquiv : (Fin n × Fin 2) ⊕ Fin (2 * r) ≃ Fin (2 * (r + n)) :=
  (Equiv.sumCongr (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))) (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

variable (n r) in
/-- The coordinate frame `(∂_θ₁, ∂_a₁, …, ∂_θₙ, ∂_aₙ, ∂_b₁, …, ∂_b₂ᵣ)` of the angle coordinates
`(θ, a, b)`. -/
private def frameBasis :
    Basis (Fin (2 * (r + n))) ℝ ((Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) :=
  (((stdBasis n).prod (Pi.basisFun ℝ (Fin (2 * r)))).reindex (frameEquiv n r)).map
    (ContinuousLinearEquiv.prodAssoc ℝ (Fin n → ℝ) (Fin n → ℝ) (Fin (2 * r) → ℝ)).toLinearEquiv

/-- The coordinate frame normalizes Lebesgue measure. -/
private theorem addHaar_frameBasis : (frameBasis n r).addHaar = volume := by
  rw [frameBasis, ← Module.Basis.map_addHaar, Basis.addHaar_reindex, Basis.prod_addHaar,
    addHaar_stdBasis, Basis.addHaar_basisFun]
  -- The linear and the measurable reassociations are the same map.
  exact Measure.prodAssoc_prod (μ := (volume : Measure (Fin n → ℝ)))
    (ν := (volume : Measure (Fin n → ℝ))) (τ := (volume : Measure (Fin (2 * r) → ℝ)))

/-- The coordinate frame lists the pairs of the standard frame of `ℝⁿ × ℝⁿ`, followed by the
standard basis of the parameters. -/
private theorem frameBasis_apply (t : Fin (2 * (r + n))) :
    frameBasis n r t = Fin.append
      (fun t' ↦ (((stdFrame (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) t'))).1,
        (stdFrame (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) t'))).2, 0) :
        (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)))
      (fun l ↦ (0, 0, Pi.single l 1)) (Fin.cast (by omega) t) := by
  have hc : 2 * (r + n) = 2 * n + 2 * r := by omega
  obtain ⟨u, rfl⟩ : ∃ u, Fin.cast hc.symm u = t := ⟨Fin.cast hc t, by simp⟩
  rw [Fin.cast_cast, Fin.cast_eq_self, frameBasis, Module.Basis.map_apply, Basis.reindex_apply]
  refine Fin.addCases (fun i ↦ ?_) (fun l ↦ ?_) u
  · have he : (frameEquiv n r).symm (Fin.cast hc.symm (Fin.castAdd (2 * r) i)) =
        Sum.inl (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) i)) := by
      rw [Equiv.symm_apply_eq]
      ext
      simp [frameEquiv]
      omega
    rw [he, Fin.append_left]
    ext : 1
    · simp [coe_stdBasis]
    · ext : 1
      · simp [coe_stdBasis]
      · simp
  · have he : (frameEquiv n r).symm (Fin.cast hc.symm (Fin.natAdd (2 * n) l)) = Sum.inr l := by
      rw [Equiv.symm_apply_eq]
      ext
      simp [frameEquiv]
    rw [he, Fin.append_right]
    ext : 1
    · simp
    · ext : 1
      · simp
      · simp

/-! ### The angle map over a fundamental box -/

omit [TopologicalSpace M] in
/-- **The angle map is injective on a fundamental box.** Over a set `U` on which the map `s` lands
in free orbits and meets every orbit at most once, two points with angles in `(0, 2π)ⁿ` and the
same image agree: their points of `U` agree, and their angles differ by a period of the exponential,
whose coordinates are integers. -/
theorem injOn_sectionAngleMap (hfree : ∀ p ∈ U, MulAction.stabilizer G (s p) = ⊥)
    (hinj : ∀ p ∈ U, ∀ p' ∈ U, ∀ g : G, g • s p = s p' → p = p')
    (hRD : ∀ i j, D j (R i) = if i = j then 1 else 0)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, D j v = k) :
    InjOn (sectionAngleMap I G R D s)
      {w | w.1 ∈ univ.pi (fun _ ↦ Ioo 0 (2 * Real.pi)) ∧ (∑ j, w.2.1 j • D j, w.2.2) ∈ U} := by
  rintro ⟨θ, a, b⟩ ⟨hθ, hp⟩ ⟨θ', a', b'⟩ ⟨hθ', hp'⟩ heq
  simp only [sectionAngleMap_apply] at heq hp hp'
  set A : E := ∑ i, θ i • R i
  set A' : E := ∑ i, θ' i • R i
  set g := mulInvariantExp (I := I) (G := G) (A : GroupLieAlgebra I G)
  set g' := mulInvariantExp (I := I) (G := G) (A' : GroupLieAlgebra I G)
  -- The two points of `U` lie in one orbit, hence agree.
  have hpp := hinj _ hp _ hp' (g'⁻¹ * g) (by rw [mul_smul, heq, inv_smul_smul])
  obtain ⟨ha, rfl⟩ := Prod.ext_iff.1 hpp
  obtain rfl : a = a' := funext fun j ↦ by
    simpa [hRD] using congrArg (fun L : StrongDual ℝ E ↦ L (R j)) ha
  -- So `g` and `g'` agree on a point of a free orbit, and the exponentials of the angles agree.
  have hgg : g = g' := MulAction.smul_left_injective_of_stabilizer_eq_bot (hfree _ hp) heq
  have hstab : mulInvariantExp (I := I) (G := G) (A - A' : E) = 1 :=
    mul_eq_right.1 (((GroupLieAlgebra.mulInvariantExp_add _ _).symm.trans
      (congrArg mulInvariantExp (sub_add_cancel A A'))).trans hgg)
  refine Prod.ext (funext fun i ↦ ?_) rfl
  obtain ⟨k, hk⟩ := hlat ((2 * Real.pi)⁻¹ • (A - A')) (by
    rwa [smul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul]) i
  -- The coordinates of `∑ₖ cₖ Rₖ` against the dual covectors are the `cₖ`.
  have hc (c : Fin n → ℝ) : D i (∑ k, c k • R k) = c i := by simp [map_sum, hRD]
  rw [map_smul, map_sub, hc, hc, smul_eq_mul] at hk
  -- An integer `k = (θᵢ - θ'ᵢ) / 2π` of absolute value less than one vanishes.
  have hθi := hθ i (mem_univ i)
  have hθ'i := hθ' i (mem_univ i)
  have hlt : |(k : ℝ)| < 1 := by
    rw [← hk, abs_mul, abs_inv, abs_of_pos Real.two_pi_pos, inv_mul_lt_iff₀ Real.two_pi_pos,
      mul_one, abs_sub_lt_iff]
    constructor <;> linarith [hθi.1, hθi.2, hθ'i.1, hθ'i.2]
  have hk0 : k = 0 := by
    have h1 : |k| < 1 := by exact_mod_cast hlt
    rw [abs_lt] at h1
    omega
  rw [hk0, Int.cast_zero, mul_eq_zero, inv_eq_zero] at hk
  exact sub_eq_zero.1 (hk.resolve_left Real.two_pi_pos.ne')

omit [TopologicalSpace M] in
/-- **The angle map covers the saturation of `s(U)`.** If every group element is an exponential,
every point `g • s p` with `p ∈ U` is the image of a point with angles in `[0, 2π)ⁿ`: reduce the
coordinates of the exponent modulo the periods. -/
theorem setOf_smul_subset_image_sectionAngleMap
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hsum : ∀ ξ : E, ∑ i, D i ξ • R i = ξ)
    (hdual : ∀ y : StrongDual ℝ E, ∑ j, y (R j) • D j = y) :
    {x | ∃ g : G, ∃ p ∈ U, g • s p = x} ⊆ sectionAngleMap I G R D s ''
      {w | w.1 ∈ univ.pi (fun _ ↦ Ico 0 (2 * Real.pi)) ∧ (∑ j, w.2.1 j • D j, w.2.2) ∈ U} := by
  rintro x ⟨g, p, hp, rfl⟩
  obtain ⟨ξ, rfl⟩ := hexp g
  have hpi := Real.two_pi_pos
  -- Each coordinate of `ξ` is its reduction modulo `2π` plus an integer multiple of `2π`.
  have hξ : ξ = (∑ i, toIcoMod hpi 0 (D i ξ) • R i) +
      ∑ i, toIcoDiv hpi 0 (D i ξ) • ((2 * Real.pi) • R i) := by
    conv_lhs => rw [← hsum ξ]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [← toIcoMod_add_toIcoDiv_zsmul hpi 0 (D i ξ)]
    rw [add_smul, smul_assoc]
  have hexpξ : mulInvariantExp (I := I) (G := G) ξ =
      mulInvariantExp (I := I) (G := G) (∑ i, toIcoMod hpi 0 (D i ξ) • R i : E) := by
    conv_lhs => rw [hξ]
    exact (GroupLieAlgebra.mulInvariantExp_add _ _).trans
      ((congrArg _ (mulInvariantExp_sum_zsmul_eq_one Finset.univ
        (v := fun i ↦ (2 * Real.pi) • R i) (fun i _ ↦ hper i) _)).trans (mul_one _))
  have hpD : ((∑ j, p.1 (R j) • D j, p.2) : StrongDual ℝ E × (Fin (2 * r) → ℝ)) = p := by
    rw [hdual]
  refine ⟨(fun i ↦ toIcoMod hpi 0 (D i ξ), fun j ↦ p.1 (R j), p.2),
    ⟨fun i _ ↦ toIcoMod_mem_Ico' hpi _, by simpa only [hpD] using hp⟩, ?_⟩
  simp only [sectionAngleMap_apply, hpD]
  rw [← hexpξ]

/-! ### The symplectic volume in angle coordinates -/

namespace SmoothTwoForm.HamiltonianTorusData

variable {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

omit [I.Boundaryless] [T2Space G] [FiniteDimensional ℝ E] [CommGroup G] [LieGroup I ∞ G]
  [IsManifold 𝓘(ℝ, E') ∞ M] [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M] in
/-- A linear map applied to the coordinate frame lists the images of the pairs of the standard
frame of `ℝⁿ × ℝⁿ`, followed by the images of the standard basis of the parameters. -/
private theorem apply_frameBasis {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : ((Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) →ₗ[ℝ] V) :
    (fun t ↦ L (frameBasis n r t)) = fun t ↦ Fin.append
      (fun t' ↦ L ((stdFrame (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) t'))).1,
        (stdFrame (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) t'))).2, 0))
      (fun l ↦ L (0, 0, Pi.single l 1)) (Fin.cast (by omega) t) := by
  funext t
  rw [frameBasis_apply]
  exact congrFun (Fin.comp_append_comp_cast L _ _ (by omega)) t

omit [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ M] in
/-- The angle direction `(i, 0)` of the coordinate frame is sent to the fundamental vector field
of `Rᵢ`. -/
private theorem mfderiv_sectionAngleMap_stdFrame_zero (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U)
    {w : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)} (hw : (∑ j, w.2.1 j • D j, w.2.2) ∈ U)
    (i : Fin n) :
    mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E')
        (sectionAngleMap I G R D s) w
        ((stdFrame (i, 0)).1, (stdFrame (i, 0)).2, 0) =
      fundamentalVectorField (I := I) (G := G) 𝓘(ℝ, E') (R i : E)
        (sectionAngleMap I G R D s w) := by
  simp only [stdFrame_zero]
  rw [mfderiv_sectionAngleMap_angle hU hs hw]
  simp

omit [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ M] in
/-- The action direction `(j, 1)` of the coordinate frame is sent to the image of `ds (Dⱼ, 0)`
under the action. -/
private theorem mfderiv_sectionAngleMap_stdFrame_one (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U)
    {w : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)} (hw : (∑ j, w.2.1 j • D j, w.2.2) ∈ U)
    (j : Fin n) :
    mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E')
        (sectionAngleMap I G R D s) w
        ((stdFrame (j, 1)).1, (stdFrame (j, 1)).2, 0) =
      mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E')
        (fun x : M ↦ mulInvariantExp (I := I) (G := G) (∑ i, w.1 i • R i : E) • x)
        (s (∑ j, w.2.1 j • D j, w.2.2))
        (mfderiv 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') s
          (∑ j, w.2.1 j • D j, w.2.2) (D j, 0)) := by
  simp only [stdFrame_one]
  rw [mfderiv_sectionAngleMap_section hU hs hw]
  congr 3
  simp

/-- **The symplectic volume in angle coordinates.** At a point over the open domain `U` of a
section `s` of the moment map, with the `Dⱼ` dual to the `Rᵢ`, the symplectic volume form
`σ^(r+n) / (r+n)!` takes on the image of the coordinate frame under the differential of the angle
map the value of the fibre volume density: the angle directions span an isotropic subspace, pair
with the action directions by `δᵢⱼ` and vanish against the parameter directions. -/
private theorem volumeForm_sectionAngleMap (h : σ.HamiltonianTorusData μ) (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U)
    (hμs : ∀ p ∈ U, (LinearMap.toContinuousLinearMap (μ (s p)) : StrongDual ℝ E) = p.1)
    (hRD : ∀ i j, D j (R i) = if i = j then 1 else 0)
    {w : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)} (hw : (∑ j, w.2.1 j • D j, w.2.2) ∈ U) :
    (σ.volumeForm (r + n)).val (sectionAngleMap I G R D s w)
        (fun t ↦ mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E')
          (sectionAngleMap I G R D s) w (frameBasis n r t)) =
      σ.fiberVolumeDensity r s (∑ j, w.2.1 j • D j, w.2.2) := by
  set p : StrongDual ℝ E × (Fin (2 * r) → ℝ) := (∑ j, w.2.1 j • D j, w.2.2)
  set g := mulInvariantExp (I := I) (G := G) (∑ i, w.1 i • R i : E)
  set A := mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (fun x : M ↦ g • x) (s p)
  set Φ' := mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E')
    (sectionAngleMap I G R D s) w
  set B : Fin n × Fin 2 → TangentSpace 𝓘(ℝ, E') (sectionAngleMap I G R D s w) :=
    fun q ↦ Φ' ((stdFrame q).1, (stdFrame q).2, 0)
  set K : Fin (2 * r) → TangentSpace 𝓘(ℝ, E') (sectionAngleMap I G R D s w) :=
    fun l ↦ Φ' (0, 0, Pi.single l 1)
  have hframe : (fun t ↦ Φ' (frameBasis n r t)) = fun t ↦ Fin.append
      (fun t' ↦ B (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) t'))) K
      (Fin.cast (by omega) t) :=
    apply_frameBasis Φ'.toLinearMap
  -- The frame vectors: orbit directions, and the images of the section directions.
  have hB0 (i : Fin n) : B (i, 0) = fundamentalVectorField (I := I) (G := G) 𝓘(ℝ, E') (R i : E)
      (sectionAngleMap I G R D s w) := mfderiv_sectionAngleMap_stdFrame_zero hU hs hw i
  have hB1 (j : Fin n) :
      B (j, 1) = A (mfderiv 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') s p (D j, 0)) :=
    mfderiv_sectionAngleMap_stdFrame_one hU hs hw j
  have hK (l : Fin (2 * r)) :
      K l = A (mfderiv 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') s p
        (0, Pi.single l 1)) :=
    (mfderiv_sectionAngleMap_section hU hs hw 0 (Pi.single l 1)).trans (by congr 3; simp)
  -- An orbit direction pairs with the image of `ds u` to `u.1 ξ`.
  have hpair (ξ : GroupLieAlgebra I G) (u : StrongDual ℝ E × (Fin (2 * r) → ℝ)) :
      σ.val (sectionAngleMap I G R D s w)
          ![fundamentalVectorField (I := I) (G := G) 𝓘(ℝ, E') ξ (sectionAngleMap I G R D s w),
            A (mfderiv 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') s p u)] = u.1 ξ :=
    (SmoothBundleForm.eval₂_apply σ _ _ _).symm.trans
      ((h.eval₂_fundamentalVectorField_mfderiv_smul g (s p) ξ _).trans
        (h.differential_mfderiv_section hU hs (ContinuousLinearMap.fst ℝ _ _) hμs hw u ξ))
  have h₀₀ (i j : Fin n) : σ.val (sectionAngleMap I G R D s w) ![B (i, 0), B (j, 0)] = 0 := by
    rw [hB0, hB0]
    exact (SmoothBundleForm.eval₂_apply σ _ _ _).symm.trans
      (h.eval₂_fundamentalVectorField_fundamentalVectorField _ _ _)
  have h₀₁ (i j : Fin n) : σ.val (sectionAngleMap I G R D s w) ![B (i, 0), B (j, 1)] =
      if i = j then 1 else 0 := by
    rw [hB0, hB1]
    exact (hpair _ _).trans (hRD i j)
  have hk (i : Fin n) (l : Fin (2 * r)) :
      σ.val (sectionAngleMap I G R D s w) ![B (i, 0), K l] = 0 := by
    rw [hB0, hK]
    exact (hpair _ _).trans (zero_apply _)
  rw [volumeForm_apply, smul_apply, hframe, smul_eq_mul,
    ContinuousAlternatingMap.inv_factorial_mul_wedgePow_add_apply_append _ B K h₀₀ h₀₁ hk,
    ← smul_eq_mul, ← smul_apply, ← volumeForm_apply, fiberVolumeDensity_apply]
  -- The fibre volume is moved back to the section by the invariance of `σ` under `g`.
  have hinv := congrFun (SmoothTwoForm.mpullback_volumeForm (n := r)
    ((SmoothForm.coe_mpullback _ _ σ).symm.trans (congrArg Subtype.val (h.mpullback_smul g))))
    (s p)
  rw [← hinv, TauCeti.mpullback_apply]
  exact congrArg _ (funext hK)

/-! ### The Liouville measure in angle coordinates -/

/-- **The boundary of the fundamental box is Liouville-null**: its image under the smooth angle
map is a null set of `M`. -/
private theorem liouvilleMeasure_image_sectionAngleMap_eq_zero [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] [Fact (finrank ℝ E' = 2 * (r + n))]
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U) :
    σ.liouvilleMeasure (r + n) (sectionAngleMap I G R D s ''
      {w | w.1 ∈ Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi) \ univ.pi (fun _ ↦ Ioo 0 (2 * Real.pi)) ∧
        (∑ j, w.2.1 j • D j, w.2.2) ∈ U}) = 0 := by
  let _ : MeasurableSpace E' := borel E'
  have : BorelSpace E' := ⟨rfl⟩
  -- The boundary of the closed box `[0, 2π]ⁿ` is Lebesgue-null.
  have hbox : volume (Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi) \
      univ.pi fun _ ↦ Ioo 0 (2 * Real.pi)) = 0 :=
    (ae_eq_set.1 (Measure.univ_pi_Ioo_ae_eq_Icc (f := (0 : Fin n → ℝ))
      (g := fun _ ↦ 2 * Real.pi))).2
  have hnull : IsNullSet 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ))
      {w : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ) |
        w.1 ∈ Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi) \ univ.pi (fun _ ↦ Ioo 0 (2 * Real.pi)) ∧
        (∑ j, w.2.1 j • D j, w.2.2) ∈ U} := by
    rw [isNullSet_modelWithCornersSelf_iff (frameBasis n r).addHaar, addHaar_frameBasis]
    refine measure_mono_null (t := (Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi) \
        univ.pi fun _ ↦ Ioo 0 (2 * Real.pi)) ×ˢ (univ : Set ((Fin n → ℝ) × (Fin (2 * r) → ℝ))))
      (fun w hw ↦ ⟨hw.1, mem_univ _⟩) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, hbox, zero_mul]
  have hdim : finrank ℝ ((Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) ≤ finrank ℝ E' := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      (Fact.out : finrank ℝ E' = 2 * (r + n))]
    omega
  rw [SmoothTwoForm.liouvilleMeasure_def]
  exact RoughForm.measure_eq_zero_of_isNullSet _ (hnull.image_of_mdifferentiableOn hdim
    (((contMDiffOn_sectionAngleMap hs).mdifferentiableOn (by simp)).mono fun _ hw ↦ hw.2))

/-- **The Liouville measure in angle coordinates.** On an open set `W` of angle coordinates over
`U` on which it is injective, the angle map carries Lebesgue measure, weighted by the absolute
value of the fibre volume density, to the Liouville measure of its image. -/
private theorem map_withDensity_restrict_sectionAngleMap [T2Space M] [MeasurableSpace M]
    [BorelSpace M] [LindelofSpace M] [Fact (finrank ℝ E' = 2 * (r + n))]
    (h : σ.HamiltonianTorusData μ) (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U)
    (hμs : ∀ p ∈ U, (LinearMap.toContinuousLinearMap (μ (s p)) : StrongDual ℝ E) = p.1)
    (hRD : ∀ i j, D j (R i) = if i = j then 1 else 0)
    {W : Set ((Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ))} (hWo : IsOpen W)
    (hW : ∀ w ∈ W, (∑ j, w.2.1 j • D j, w.2.2) ∈ U) (hinj : InjOn (sectionAngleMap I G R D s) W) :
    ((volume.restrict W).withDensity fun w ↦
        ENNReal.ofReal |σ.fiberVolumeDensity r s (∑ j, w.2.1 j • D j, w.2.2)|).map
        (sectionAngleMap I G R D s) =
      (σ.liouvilleMeasure (r + n)).restrict (sectionAngleMap I G R D s '' W) := by
  -- The general change of variables in the coordinate frame, whose Haar measure is Lebesgue
  -- measure, with the coefficient of the volume form computed by `volumeForm_sectionAngleMap`.
  rw [SmoothTwoForm.liouvilleMeasure_def, ← RoughForm.map_withDensity_restrict_eq_restrict_image _
    (frameBasis n r) hWo (fun w hw ↦ (mdifferentiableAt_sectionAngleMap hU hs
      (hW w hw)).mdifferentiableWithinAt) hinj, addHaar_frameBasis]
  refine congrArg _ (withDensity_congr_ae ((ae_restrict_iff' hWo.measurableSet).2
    (Filter.Eventually.of_forall fun w hw ↦ ?_)))
  dsimp only
  rw [volumeForm_sectionAngleMap h hU hs hμs hRD (hW w hw)]

end SmoothTwoForm.HamiltonianTorusData

/-- **The Liouville measure of the saturation of a section in angle coordinates.** Let `s` be a
smooth section of the moment map over an open set `U ⊆ 𝔤* × ℝ^{2r}`, `μ (s p) = p.1`, landing in
free orbits and meeting every orbit at most once, on a manifold of dimension `2 N` with
`N = r + n`, `n = dim G`, and suppose that every element of `G` is an exponential. Let the `Rᵢ` be
a basis of the period lattice `{ξ | exp (2π ξ) = 1}`
and `B` the dual basis of `𝔤*`. Then
the Liouville measure `|σ^N| / N!` of the saturation `{g • s p | p ∈ U}` is the image under
the angle map `(θ, a, b) ↦ exp (∑ᵢ θᵢ Rᵢ) • s (∑ⱼ aⱼ Bⱼ, b)` of Lebesgue measure on the box
`θ ∈ (0, 2π)ⁿ`, `(∑ⱼ aⱼ Bⱼ, b) ∈ U`, weighted by the absolute value of the fibre volume density
`σ^r / r!` of the parameter directions. -/
theorem SmoothTwoForm.HamiltonianTorusData.liouvilleMeasure_restrict_eq_map_withDensity
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {N : ℕ} [Fact (finrank ℝ E' = 2 * N)] {σ : SmoothTwoForm 𝓘(ℝ, E') M}
    {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} (h : σ.HamiltonianTorusData μ)
    (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    {s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U)
    (hμs : ∀ p ∈ U, (LinearMap.toContinuousLinearMap (μ (s p)) : StrongDual ℝ E) = p.1)
    (hfree : ∀ p ∈ U, MulAction.stabilizer G (s p) = ⊥)
    (hinj : ∀ p ∈ U, ∀ p' ∈ U, ∀ g : G, g • s p = s p' → p = p')
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) (hN : r + n = N) :
    (σ.liouvilleMeasure N).restrict {x | ∃ g : G, ∃ p ∈ U, g • s p = x} =
      ((volume.restrict
          {w | w.1 ∈ univ.pi (fun _ ↦ Ioo 0 (2 * Real.pi)) ∧
            (∑ j, w.2.1 j • B j, w.2.2) ∈ U}).withDensity
        fun w ↦ ENNReal.ofReal |σ.fiberVolumeDensity r s (∑ j, w.2.1 j • B j, w.2.2)|).map
        (sectionAngleMap I G R B s) := by
  subst hN
  set W := {w : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ) |
    w.1 ∈ univ.pi (fun _ ↦ Ioo 0 (2 * Real.pi)) ∧ (∑ j, w.2.1 j • B j, w.2.2) ∈ U}
  have hWo : IsOpen W := by
    exact ((isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).preimage
      continuous_fst).inter (hU.preimage (by fun_prop))
  rw [map_withDensity_restrict_sectionAngleMap h hU hs hμs hRB hWo (fun _ hw ↦ hw.2)
    (injOn_sectionAngleMap hfree hinj hRB hlat)]
  refine Measure.restrict_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
  · -- Off the image of the open box, the saturation lies in the null image of its boundary.
    refine measure_mono_null (fun x hx ↦ ?_)
      (liouvilleMeasure_image_sectionAngleMap_eq_zero (I := I) (G := G) (σ := σ) (R := R)
        (D := ⇑B) hs)
    obtain ⟨⟨θ, a, b⟩, ⟨hθ, hp⟩, rfl⟩ := setOf_smul_subset_image_sectionAngleMap hexp hper
      (B.sum_apply_smul_eq_of_dual hRB) (B.sum_apply_smul_self_eq_of_dual hRB) hx.1
    refine ⟨(θ, a, b), ⟨⟨⟨fun i ↦ (hθ i (mem_univ i)).1, fun i ↦ (hθ i (mem_univ i)).2.le⟩,
      fun hθ' ↦ hx.2 ⟨(θ, a, b), ⟨hθ', hp⟩, rfl⟩⟩, hp⟩, rfl⟩
  · -- The image of the box lies in the saturation.
    refine (measure_mono_null (fun x hx ↦ ?_) measure_empty)
    obtain ⟨⟨⟨θ, a, b⟩, ⟨-, hp⟩, rfl⟩, hx⟩ := hx
    exact (hx ⟨_, _, hp, rfl⟩).elim

/-- **The Liouville measure of an invariant part of the saturation of a section in angle
coordinates.** In the setting of
`TauCeti.SmoothTwoForm.HamiltonianTorusData.liouvilleMeasure_restrict_eq_map_withDensity`, let `D`
be a measurable `G`-invariant set. The Liouville measure of the part of the saturation
`{g • s p | p ∈ U}` in `D` is the image under the angle map of the weighted Lebesgue measure on the
angle coordinates `(θ, a, b)` with `θ ∈ (0, 2π)ⁿ`, `(∑ⱼ aⱼ Bⱼ, b) ∈ U` and `s (∑ⱼ aⱼ Bⱼ, b) ∈ D`. -/
theorem SmoothTwoForm.HamiltonianTorusData.liouvilleMeasure_restrict_inter_eq_map_withDensity
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {N : ℕ} [Fact (finrank ℝ E' = 2 * N)] {σ : SmoothTwoForm 𝓘(ℝ, E') M}
    {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} (h : σ.HamiltonianTorusData μ)
    (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    {s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U)
    (hμs : ∀ p ∈ U, (LinearMap.toContinuousLinearMap (μ (s p)) : StrongDual ℝ E) = p.1)
    (hfree : ∀ p ∈ U, MulAction.stabilizer G (s p) = ⊥)
    (hinj : ∀ p ∈ U, ∀ p' ∈ U, ∀ g : G, g • s p = s p' → p = p')
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) (hN : r + n = N) {D : Set M} (hD : MeasurableSet D)
    (hDG : ∀ (g : G) (x : M), g • x ∈ D ↔ x ∈ D) :
    (σ.liouvilleMeasure N).restrict ({x | ∃ g : G, ∃ p ∈ U, g • s p = x} ∩ D) =
      ((volume.restrict
          {w | w.1 ∈ univ.pi (fun _ ↦ Ioo 0 (2 * Real.pi)) ∧
            (∑ j, w.2.1 j • B j, w.2.2) ∈ U ∧ s (∑ j, w.2.1 j • B j, w.2.2) ∈ D}).withDensity
        fun w ↦ ENNReal.ofReal |σ.fiberVolumeDensity r s (∑ j, w.2.1 j • B j, w.2.2)|).map
        (sectionAngleMap I G R B s) := by
  set W := {w : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ) |
    w.1 ∈ univ.pi (fun _ ↦ Ioo 0 (2 * Real.pi)) ∧ (∑ j, w.2.1 j • B j, w.2.2) ∈ U}
  have hWo : IsOpen W := ((isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).preimage
    continuous_fst).inter (hU.preimage (by fun_prop))
  have hΦ : AEMeasurable (sectionAngleMap I G R B s) ((volume.restrict W).withDensity
      fun w ↦ ENNReal.ofReal |σ.fiberVolumeDensity r s (∑ j, w.2.1 j • B j, w.2.2)|) :=
    (((contMDiffOn_sectionAngleMap hs).continuousOn.mono fun w (hw : w ∈ W) ↦ hw.2).aemeasurable
      hWo.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  -- Over `W`, the angle map lands in `D` exactly when the section does, since `D` is invariant.
  have hpre : sectionAngleMap I G R B s ⁻¹' D ∩ W =
      {w | w.1 ∈ univ.pi (fun _ ↦ Ioo 0 (2 * Real.pi)) ∧
        (∑ j, w.2.1 j • B j, w.2.2) ∈ U ∧ s (∑ j, w.2.1 j • B j, w.2.2) ∈ D} := by
    ext w
    simp only [mem_inter_iff, mem_preimage, sectionAngleMap, hDG, W, mem_ofPred_eq]
    tauto
  rw [inter_comm, ← Measure.restrict_restrict hD,
    liouvilleMeasure_restrict_eq_map_withDensity h B hU hs hμs hfree hinj hexp hRB hper hlat hN,
    Measure.restrict_map_of_aemeasurable hΦ hD, restrict_withDensity' _ _,
    Measure.restrict_restrict' hWo.measurableSet, hpre]

omit [FiniteDimensional ℝ E] in
/-- **The part of a family of sections in a measurable set is measurable in action
coordinates.** For a family of maps `s` continuous on an open set `U` and a measurable set `D`, the
coordinates `(a, b)` with `(∑ⱼ aⱼ Bⱼ, b) ∈ U` and `s (∑ⱼ aⱼ Bⱼ, b) ∈ D` form a measurable set. -/
theorem measurableSet_setOf_sum_smul_mem_and_mem [MeasurableSpace M] [BorelSpace M]
    (B : Fin n → StrongDual ℝ E) {s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M}
    {U : Set (StrongDual ℝ E × (Fin (2 * r) → ℝ))} (hU : IsOpen U) (hs : ContinuousOn s U)
    {D : Set M} (hD : MeasurableSet D) :
    MeasurableSet {q : (Fin n → ℝ) × (Fin (2 * r) → ℝ) |
      (∑ j, q.1 j • B j, q.2) ∈ U ∧ s (∑ j, q.1 j • B j, q.2) ∈ D} := by
  have hK : Continuous fun q : (Fin n → ℝ) × (Fin (2 * r) → ℝ) ↦ (∑ j, q.1 j • B j, q.2) := by
    fun_prop
  convert (hs.comp hK.continuousOn fun _ hq ↦ hq).measurableSet_preimage_inter
    (hU.preimage hK).measurableSet hD using 1
  ext q
  exact and_comm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- **The fibre volume density on the part of a section in a measurable set is measurable in
action coordinates.** For a `C¹` family of maps `s` over an open set `U` and a measurable set `D`,
the absolute fibre volume density of `s` at `(∑ⱼ aⱼ Bⱼ, b)`, extended by zero off the coordinates
`(a, b)` with `(∑ⱼ aⱼ Bⱼ, b) ∈ U` and `s (∑ⱼ aⱼ Bⱼ, b) ∈ D`, is almost everywhere measurable. -/
theorem SmoothTwoForm.aemeasurable_indicator_ofReal_abs_fiberVolumeDensity [MeasurableSpace M]
    [BorelSpace M] (σ : SmoothTwoForm 𝓘(ℝ, E') M) (B : Fin n → StrongDual ℝ E)
    {s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} {U : Set (StrongDual ℝ E × (Fin (2 * r) → ℝ))}
    (hU : IsOpen U) (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') 1 s U)
    {D : Set M} (hD : MeasurableSet D) :
    AEMeasurable ({q : (Fin n → ℝ) × (Fin (2 * r) → ℝ) |
      (∑ j, q.1 j • B j, q.2) ∈ U ∧ s (∑ j, q.1 j • B j, q.2) ∈ D}.indicator fun q ↦
        ENNReal.ofReal |σ.fiberVolumeDensity r s (∑ j, q.1 j • B j, q.2)|) volume :=
  (aemeasurable_indicator_iff (measurableSet_setOf_sum_smul_mem_and_mem B hU hs.continuousOn hD)).2
    (σ.aemeasurable_ofReal_abs_fiberVolumeDensity B hU hs fun _ hq ↦ hq.1)

/-- **The Duistermaat–Heckman measure of an invariant part of the saturation of a section.** In
the setting of
`TauCeti.SmoothTwoForm.HamiltonianTorusData.liouvilleMeasure_restrict_eq_map_withDensity`, let `D`
be a measurable `G`-invariant set. The pushforward along the moment map of the Liouville measure of
the part of the saturation `{g • s p | p ∈ U}` in `D` is `(2π)ⁿ` times the image under
`(a, b) ↦ ∑ⱼ aⱼ Bⱼ` of Lebesgue measure on `{(a, b) | (∑ⱼ aⱼ Bⱼ, b) ∈ U, s (∑ⱼ aⱼ Bⱼ, b) ∈ D}`
weighted by the absolute value of the fibre volume density. -/
theorem SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_inter_eq
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {N : ℕ} [Fact (finrank ℝ E' = 2 * N)] [MeasurableSpace (StrongDual ℝ E)]
    [BorelSpace (StrongDual ℝ E)] {σ : SmoothTwoForm 𝓘(ℝ, E') M}
    {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} (h : σ.HamiltonianTorusData μ)
    (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    {s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U)
    (hμs : ∀ p ∈ U, (LinearMap.toContinuousLinearMap (μ (s p)) : StrongDual ℝ E) = p.1)
    (hfree : ∀ p ∈ U, MulAction.stabilizer G (s p) = ⊥)
    (hinj : ∀ p ∈ U, ∀ p' ∈ U, ∀ g : G, g • s p = s p' → p = p')
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) (hN : r + n = N) {D : Set M} (hD : MeasurableSet D)
    (hDG : ∀ (g : G) (x : M), g • x ∈ D ↔ x ∈ D) :
    ((σ.liouvilleMeasure N).restrict ({x | ∃ g : G, ∃ p ∈ U, g • s p = x} ∩ D)).map
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) =
      ENNReal.ofReal (2 * Real.pi) ^ n •
        ((volume.restrict
          {q : (Fin n → ℝ) × (Fin (2 * r) → ℝ) |
            (∑ j, q.1 j • B j, q.2) ∈ U ∧ s (∑ j, q.1 j • B j, q.2) ∈ D}).withDensity
          fun q ↦ ENNReal.ofReal |σ.fiberVolumeDensity r s (∑ j, q.1 j • B j, q.2)|).map
          fun q ↦ ∑ j, q.1 j • B j := by
  set box : Set (Fin n → ℝ) := univ.pi fun _ ↦ Ioo 0 (2 * Real.pi)
  set K : (Fin n → ℝ) × (Fin (2 * r) → ℝ) → StrongDual ℝ E × (Fin (2 * r) → ℝ) :=
    fun q ↦ (∑ j, q.1 j • B j, q.2)
  have hL : Continuous fun q : (Fin n → ℝ) × (Fin (2 * r) → ℝ) ↦ ∑ j, q.1 j • B j := by fun_prop
  set V' := {q : (Fin n → ℝ) × (Fin (2 * r) → ℝ) | K q ∈ U ∧ s (K q) ∈ D}
  set f : (Fin n → ℝ) × (Fin (2 * r) → ℝ) → ENNReal :=
    fun q ↦ ENNReal.ofReal |σ.fiberVolumeDensity r s (K q)|
  have hbV : MeasurableSet (box ×ˢ V') :=
    (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet.prod
      (measurableSet_setOf_sum_smul_mem_and_mem B hU hs.continuousOn hD)
  have hf : AEMeasurable f (volume.restrict V') :=
    σ.aemeasurable_ofReal_abs_fiberVolumeDensity B hU (hs.of_le (by simp)) fun _ hq ↦ hq.1
  have hμ : Measurable fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) :=
    h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous.measurable
  have hW : {w : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ) |
      w.1 ∈ box ∧ (∑ j, w.2.1 j • B j, w.2.2) ∈ U ∧ s (∑ j, w.2.1 j • B j, w.2.2) ∈ D} =
      box ×ˢ V' := Set.ext fun w ↦ by simp only [mem_ofPred_eq, mem_prod, V', K]
  -- The weighted Lebesgue measure on the box is a product.
  have hprod : (volume.restrict (box ×ˢ V')).withDensity (fun w ↦ f w.2) =
      (volume.restrict box).prod ((volume.restrict V').withDensity f) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, prod_withDensity_right₀ hf]
  rw [h.liouvilleMeasure_restrict_inter_eq_map_withDensity B hU hs hμs hfree hinj hexp hRB hper
    hlat hN hD hDG, hW, hprod]
  have hΦ' : AEMeasurable (sectionAngleMap I G R B s)
      ((volume.restrict box).prod ((volume.restrict V').withDensity f)) := by
    rw [← hprod]
    exact (((contMDiffOn_sectionAngleMap hs).continuousOn.mono fun w (hw : w ∈ box ×ˢ V') ↦
      hw.2.1).aemeasurable hbV).mono_ac (withDensity_absolutelyContinuous _ _)
  -- On the box, the moment map reads off the action coordinates.
  have hcoord : (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ∘
      sectionAngleMap I G R B s =ᵐ[(volume.restrict box).prod ((volume.restrict V').withDensity f)]
      (fun q ↦ ∑ j, q.1 j • B j) ∘ Prod.snd := by
    rw [← hprod]
    refine (ae_restrict_iff' hbV).2 (Filter.Eventually.of_forall
      fun w (hw : w ∈ box ×ˢ V') ↦ ?_) |>.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    simpa [sectionAngleMap, h.apply_smul_eq] using hμs _ hw.2.1
  rw [AEMeasurable.map_map_of_aemeasurable hμ.aemeasurable hΦ', Measure.map_congr hcoord,
    ← Measure.map_map hL.measurable measurable_snd, Measure.map_snd_prod, Measure.map_smul,
    Measure.restrict_apply_univ, Real.volume_pi_Ioo]
  · simp [Finset.prod_const]
  · exact hL.measurable.aemeasurable

/-- **The Duistermaat–Heckman measure of the saturation of a section.** In the setting of
`TauCeti.SmoothTwoForm.HamiltonianTorusData.liouvilleMeasure_restrict_eq_map_withDensity`, the
pushforward along the moment map of the Liouville measure of the saturation `{g • s p | p ∈ U}` is
`(2π)ⁿ` times the image under `(a, b) ↦ ∑ⱼ aⱼ Bⱼ` of Lebesgue measure on
`{(a, b) | (∑ⱼ aⱼ Bⱼ, b) ∈ U}` weighted by the absolute value of the fibre volume density: the
orbits contribute the volume `(2π)ⁿ` of the angle box, and the parameter directions the fibre
volume. -/
theorem SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_eq
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {N : ℕ} [Fact (finrank ℝ E' = 2 * N)] [MeasurableSpace (StrongDual ℝ E)]
    [BorelSpace (StrongDual ℝ E)] {σ : SmoothTwoForm 𝓘(ℝ, E') M}
    {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} (h : σ.HamiltonianTorusData μ)
    (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    {s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U)
    (hμs : ∀ p ∈ U, (LinearMap.toContinuousLinearMap (μ (s p)) : StrongDual ℝ E) = p.1)
    (hfree : ∀ p ∈ U, MulAction.stabilizer G (s p) = ⊥)
    (hinj : ∀ p ∈ U, ∀ p' ∈ U, ∀ g : G, g • s p = s p' → p = p')
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) (hN : r + n = N) :
    ((σ.liouvilleMeasure N).restrict {x | ∃ g : G, ∃ p ∈ U, g • s p = x}).map
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) =
      ENNReal.ofReal (2 * Real.pi) ^ n •
        ((volume.restrict
          {q : (Fin n → ℝ) × (Fin (2 * r) → ℝ) | (∑ j, q.1 j • B j, q.2) ∈ U}).withDensity
          fun q ↦ ENNReal.ofReal |σ.fiberVolumeDensity r s (∑ j, q.1 j • B j, q.2)|).map
          fun q ↦ ∑ j, q.1 j • B j := by
  simpa using h.map_liouvilleMeasure_restrict_inter_eq B hU hs hμs hfree hinj hexp hRB hper hlat
    hN MeasurableSet.univ fun _ _ ↦ Iff.rfl

end TauCeti
