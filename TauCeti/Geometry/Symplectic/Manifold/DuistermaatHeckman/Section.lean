/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Section
public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure
import TauCeti.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Geometry.Lie.Exponential.Smoothness
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.TangentLattice
import TauCeti.Geometry.Manifold.Measure.Differentiable
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Translation
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Block
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# The Liouville measure in angle coordinates over a parametrized section

Let a commutative Lie group `G` with Lie algebra `𝔤`, such as a torus, with `n = dim G`, act
smoothly on a manifold `M` of dimension `2 (r + n)`, preserving a two-form `σ`, with moment map
`μ : M → 𝔤*` (`TauCeti.SmoothTwoForm.HamiltonianTorusData`). Let `s : 𝔤* × ℝ^{2r} → M` be a smooth
*section* of the moment map over an open set `U`: `μ (s (c, b)) = c`, with free orbits through its
values, meeting every orbit at most once. The extra coordinates `b ∈ ℝ^{2r}` parametrize the section
within each level, as a chart of the reduced space does.

Fix vectors `Rᵢ` of the Lie algebra forming a basis of the period lattice
`{ξ | exp (2π ξ) = 1}`, and the dual covectors `Dⱼ`. The **angle map** of the section
(`TauCeti.sectionAngleMap`) is

`Φ(θ, a, b) = exp (∑ᵢ θᵢ Rᵢ) • s (∑ⱼ aⱼ Dⱼ, b)`.

It sweeps the section around by the group. This file computes the Liouville measure
`|σ^(r+n)| / (r+n)!` of the saturation `{g • s p | p ∈ U}` of the section in these coordinates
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
* `TauCeti.injOn_sectionAngleMap`: the angle map is injective on the open box of angles.
* `TauCeti.setOf_smul_subset_image_sectionAngleMap`: the angle map covers the saturation of the
  section.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.liouvilleMeasure_restrict_eq_map_withDensity`: the
  Liouville measure of the saturation of the section is the image under the angle map of Lebesgue
  measure on the box, weighted by the fibre volume density.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_eq`: the
  Duistermaat–Heckman measure of the saturation of the section.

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
`𝔤 = E` and covectors `Dⱼ` of `𝔤*`. -/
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

/-- The point `(∑ⱼ aⱼ Dⱼ, b)` of the domain of the section at the coordinates `(θ, a, b)`. -/
private def sectionCoord (D : Fin n → StrongDual ℝ E)
    (w : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) : StrongDual ℝ E × (Fin (2 * r) → ℝ) :=
  (∑ j, w.2.1 j • D j, w.2.2)

omit [FiniteDimensional ℝ E] in
private theorem contDiff_sectionCoord :
    ContDiff ℝ ∞ (sectionCoord (r := r) D) := by
  unfold sectionCoord
  fun_prop

omit [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ M] in
/-- The angle map is smooth wherever the section is. -/
theorem contMDiffOn_sectionAngleMap
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U) :
    ContMDiffOn 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞
      (sectionAngleMap I G R D s) {w | (∑ j, w.2.1 j • D j, w.2.2) ∈ U} := by
  have hX : ContDiff ℝ ∞ fun w : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ) ↦
      (∑ i, w.1 i • R i : E) := by
    fun_prop
  have hexp : ContMDiff 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) I ∞
      fun w : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ) ↦
        mulInvariantExp (I := I) (G := G) (∑ i, w.1 i • R i : E) :=
    contMDiff_mulInvariantExp.comp (contMDiff_iff_contDiff.2 hX)
  have hsec : ContMDiffOn 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞
      (fun w ↦ s (sectionCoord D w)) {w | (∑ j, w.2.1 j • D j, w.2.2) ∈ U} :=
    hs.comp (contMDiff_iff_contDiff.2 contDiff_sectionCoord).contMDiffOn fun _ hw ↦ hw
  exact (contMDiff_smul (I := I) (I' := 𝓘(ℝ, E')) (n := ∞)).comp_contMDiffOn
    (hexp.contMDiffOn.prodMk hsec)

omit [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ M] in
/-- The angle map is differentiable over the open domain of a smooth section. -/
theorem mdifferentiableAt_sectionAngleMap (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U)
    {w : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)} (hw : (∑ j, w.2.1 j • D j, w.2.2) ∈ U) :
    MDifferentiableAt 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E')
      (sectionAngleMap I G R D s) w :=
  ((contMDiffOn_sectionAngleMap hs).contMDiffAt
    ((hU.preimage (contDiff_sectionCoord (D := D)).continuous).mem_nhds hw)).mdifferentiableAt
    (by simp)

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
  set y := s (∑ j, w.2.1 j • D j, w.2.2)
  set X : E := ∑ i, w.1 i • R i
  set Y : E := ∑ i, θ' i • R i
  set v : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ) := (θ', 0, 0)
  have hd0 : MDifferentiableAt 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E')
      (sectionAngleMap I G R D s) (w + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact mdifferentiableAt_sectionAngleMap hU hs hw
  have hline := hd0.mfderiv_comp_add_smul_apply_one
  rw [zero_smul, add_zero] at hline
  -- Along the line, only the angle moves: the curve is `t ↦ exp (X + t Y) • y`.
  have hF : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E')
      (fun X' : E ↦ mulInvariantExp (I := I) (G := G) (X' : GroupLieAlgebra I G) • y)
      (X + (0 : ℝ) • Y) :=
    ((contMDiff_smul (I := I) (I' := 𝓘(ℝ, E')) (n := ∞)).comp
      (contMDiff_mulInvariantExp.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have hlineF := hF.mfderiv_comp_add_smul_apply_one
  beta_reduce at hlineF
  rw [zero_smul, add_zero] at hlineF
  have hcurve : (fun t : ℝ ↦ sectionAngleMap I G R D s (w + t • v)) =
      fun t ↦ mulInvariantExp (I := I) (G := G) ((X + t • Y : E) : GroupLieAlgebra I G) • y := by
    funext t
    simp [sectionAngleMap, v, X, Y, y, Finset.sum_add_distrib, add_smul, Finset.smul_sum,
      smul_smul]
  rw [← hline, hcurve]
  exact hlineF.trans (mfderiv_mulInvariantExp_smul_const (I := I) (G := G) y X Y)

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
  set g := mulInvariantExp (I := I) (G := G) (∑ i, w.1 i • R i : E)
  set p : StrongDual ℝ E × (Fin (2 * r) → ℝ) := (∑ j, w.2.1 j • D j, w.2.2)
  set u : StrongDual ℝ E × (Fin (2 * r) → ℝ) := (∑ j, a' j • D j, b')
  set v : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ) := (0, a', b')
  have hd0 : MDifferentiableAt 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E')
      (sectionAngleMap I G R D s) (w + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact mdifferentiableAt_sectionAngleMap hU hs hw
  have hline := hd0.mfderiv_comp_add_smul_apply_one
  rw [zero_smul, add_zero] at hline
  -- Along the line, only the point of the section moves.
  have hcurve : (fun t : ℝ ↦ sectionAngleMap I G R D s (w + t • v)) =
      (fun x : M ↦ g • x) ∘ fun t ↦ s (p + t • u) := by
    funext t
    simp [sectionAngleMap, v, g, p, u, Finset.sum_add_distrib, add_smul, Finset.smul_sum,
      smul_smul]
  have hp0 : p + (0 : ℝ) • u = p := by simp
  have hsp : MDifferentiableAt 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') s
      (p + (0 : ℝ) • u) := by
    rw [hp0]
    exact (hs.contMDiffAt (hU.mem_nhds hw)).mdifferentiableAt (by simp)
  have hg : HasMFDerivAt 𝓘(ℝ, E') 𝓘(ℝ, E') (fun x : M ↦ g • x) (s (p + (0 : ℝ) • u))
      (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (fun x : M ↦ g • x) (s p)) := by
    rw [hp0]
    exact ((ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) g).mdifferentiableAt
      (by simp)).hasMFDerivAt
  rw [← hline, hcurve, (hg.comp (0 : ℝ) hsp.hasMFDerivAt_comp_add_smul).mfderiv]
  -- Unfold the composite applied to `1`; `rw` cannot see through the tangent-space types.
  change mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (fun x : M ↦ g • x) (s p)
    (mfderiv 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') s (p + (0 : ℝ) • u)
      ((1 : ℝ) • u)) = _
  rw [one_smul, hp0]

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
    ContinuousOn (σ.fiberVolumeDensity r s) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((σ.volumeForm r).isSmoothForm.of_le (by simp)).continuous_apply (f := fun y : U ↦ s y)
    (v := fun y l ↦ mfderiv 𝓘(ℝ, F × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') s y (0, Pi.single l 1))
    (continuousOn_iff_continuous_domRestrict.1 hs.continuousOn) fun l ↦ ?_
  -- The derivatives along a fixed vector are a continuous tangent field along `s` on `U`.
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  have hinner : Continuous fun z : U ↦ (tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, F × (Fin (2 * r) → ℝ))).symm ((z : F × (Fin (2 * r) → ℝ)), (0, Pi.single l 1)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F × (Fin (2 * r) → ℝ))).symm.continuous.comp
      (continuous_subtypeVal.prodMk continuous_const)
  exact ((hs.contMDiffAt (hU.mem_nhds y.property)).continuousAt_tangentMap
    (x₀ := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F × (Fin (2 * r) → ℝ))).symm
      ((y : F × (Fin (2 * r) → ℝ)), (0, Pi.single l 1))) le_rfl).comp
    (f := fun z : U ↦ (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F × (Fin (2 * r) → ℝ))).symm
      ((z : F × (Fin (2 * r) → ℝ)), (0, Pi.single l 1))) hinner.continuousAt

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
  -- So `g'⁻¹ g` fixes a point of a free orbit, and the exponentials of the angles agree.
  have hgg : g'⁻¹ * g ∈ MulAction.stabilizer G (s (∑ j, a j • D j, b)) := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, heq, inv_smul_smul]
  rw [hfree _ hp, Subgroup.mem_bot, inv_mul_eq_one] at hgg
  have hstab : mulInvariantExp (I := I) (G := G) (A - A' : E) = 1 :=
    mul_eq_right.1 (((GroupLieAlgebra.mulInvariantExp_add _ _).symm.trans
      (congrArg mulInvariantExp (sub_add_cancel A A'))).trans hgg.symm)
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

omit [I.Boundaryless] [T2Space G] in
/-- **The moment map along a section.** If `μ (s p) = p.1` on an open set `U`, then
`dμ(ds_p u)(ξ) = u.1 ξ` for `p ∈ U`: the differential of `μ ∘ s` is the first projection. -/
private theorem differential_mfderiv_section (h : σ.HamiltonianTorusData μ) (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U)
    (hμs : ∀ p ∈ U, (LinearMap.toContinuousLinearMap (μ (s p)) : StrongDual ℝ E) = p.1)
    {p : StrongDual ℝ E × (Fin (2 * r) → ℝ)} (hp : p ∈ U)
    (u : StrongDual ℝ E × (Fin (2 * r) → ℝ)) (ξ : GroupLieAlgebra I G) :
    h.toIsMomentMap.differential (s p)
      (mfderiv 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') s p u) ξ = u.1 ξ := by
  set f : M → ℝ := fun x ↦ μ x ξ
  have hf : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ) ∞ f := h.contMDiff ξ
  have hsp : MDifferentiableAt 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') s p :=
    (hs.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  -- Near `p`, the component `μ_ξ ∘ s` is the evaluation `p' ↦ p'.1 ξ`.
  have hloc : f ∘ s =ᶠ[𝓝 p] fun p' : StrongDual ℝ E × (Fin (2 * r) → ℝ) ↦ p'.1 ξ :=
    eventually_of_mem (hU.mem_nhds hp) fun p' hp' ↦
      congrArg (fun L : StrongDual ℝ E ↦ L ξ) (hμs p' hp')
  rw [h.toIsMomentMap.differential_apply]
  refine (mvfderiv_comp_apply p (hf.mdifferentiableAt (by simp)) hsp u).symm.trans ?_
  rw [hloc.mvfderiv_eq]
  refine (mvfderiv_eq_fderiv_apply _ p u).trans ?_
  -- `ξ` lives in `𝔤 = T₁G`, read as a vector of the model space `E` to evaluate covectors.
  have hev := ((ContinuousLinearMap.apply ℝ ℝ (show E from ξ)).comp
    (ContinuousLinearMap.fst ℝ (StrongDual ℝ E) (Fin (2 * r) → ℝ))).hasFDerivAt (x := p)
  exact congrArg (fun L : StrongDual ℝ E × (Fin (2 * r) → ℝ) →L[ℝ] ℝ ↦ L u) hev.fderiv

omit [I.Boundaryless] [T2Space G] in
/-- **The group acts by symplectic linear maps on tangent spaces**: `σ_{g • y}` pulled back along
`d(g •)_y` is `σ_y`. -/
private theorem compContinuousLinearMap_mfderiv_smul (h : σ.HamiltonianTorusData μ) (g : G)
    (y : M) :
    (σ.val (g • y)).compContinuousLinearMap (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (fun x : M ↦ g • x) y) =
      σ.val y := by
  ext v
  have hg := congrArg (fun φ : SmoothForm 𝓘(ℝ, E') M ℝ 2 ↦ φ.val y v) (h.mpullback_smul g)
  simp only [SmoothForm.mpullback_apply] at hg
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact hg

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
  have hc : 2 * (r + n) = 2 * n + 2 * r := by omega
  obtain ⟨u, rfl⟩ : ∃ u, Fin.cast hc.symm u = t := ⟨Fin.cast hc t, by simp⟩
  rw [Fin.cast_cast, Fin.cast_eq_self]
  refine Fin.addCases (fun i ↦ ?_) (fun l ↦ ?_) u
  · rw [Fin.append_left, Fin.append_left]
  · rw [Fin.append_right, Fin.append_right]

omit [I.Boundaryless] [T2Space G] in
/-- **The group preserves the symplectic volume of tangent vectors**: the `r`-th wedge power of
`σ` at `g • y` on the images of vectors under `d(g •)_y` is its value at `y` on the vectors. -/
private theorem wedgePow_mfderiv_smul (h : σ.HamiltonianTorusData μ) (g : G) (y : M)
    (v : Fin (2 * r) → TangentSpace 𝓘(ℝ, E') y) :
    (σ.val (g • y)).wedgePow r
        (fun l ↦ mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (fun x : M ↦ g • x) y (v l)) =
      (σ.val y).wedgePow r v := by
  rw [← compContinuousLinearMap_mfderiv_smul h g y,
    ← ContinuousAlternatingMap.wedgePow_compContinuousLinearMap,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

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
        (differential_mfderiv_section h hU hs hμs hw u ξ))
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
    fiberVolumeDensity_apply, volumeForm_apply, smul_apply, smul_eq_mul]
  congr 1
  -- The fibre volume is moved back to the section by the invariance of `σ`.
  exact (congrArg _ (funext hK)).trans (wedgePow_mfderiv_smul h g (s p) _)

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

variable (n r) in
/-- The top form `J · det` of the angle coordinates, for the determinant in the coordinate frame. -/
private def densityForm (J : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ) → ℝ) :
    RoughForm 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ))
      ((Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) ℝ
      (2 * (r + n)) :=
  fun w ↦ J w • (frameBasis n r).continuousDet

omit [FiniteDimensional ℝ E] in
private theorem densityForm_apply_frameBasis (J : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ) → ℝ)
    (w : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) :
    densityForm n r J w (frameBasis n r) = J w :=
  -- The value of `J w • det` on the frame is `J w * det (frame) = J w`, by definition of `•`.
  (congrArg (J w * ·) (((frameBasis n r).continuousDet_apply _).trans
    (frameBasis n r).det_self)).trans (mul_one _)

omit [FiniteDimensional ℝ E] in
/-- The measure of `J · det` is Lebesgue measure weighted by `|J|`. -/
private theorem measure_densityForm
    [Fact (finrank ℝ ((Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) = 2 * (r + n))]
    (J : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ) → ℝ) :
    (densityForm n r J).measure = volume.withDensity fun w ↦ ENNReal.ofReal |J w| := by
  rw [RoughForm.measure_eq_withDensity_addHaar _ (frameBasis n r), addHaar_frameBasis]
  simp_rw [densityForm_apply_frameBasis]

/-- **The angle map pulls the symplectic volume form back to `J · det`** on an open set `W` of
angle coordinates over `U`, for the fibre volume density `J`. -/
private theorem mpullback_volumeForm_sectionAngleMap (h : σ.HamiltonianTorusData μ)
    (hU : IsOpen U) (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U)
    (hμs : ∀ p ∈ U, (LinearMap.toContinuousLinearMap (μ (s p)) : StrongDual ℝ E) = p.1)
    (hRD : ∀ i j, D j (R i) = if i = j then 1 else 0)
    (W : TopologicalSpace.Opens ((Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)))
    (hW : ∀ w ∈ W, (∑ j, w.2.1 j • D j, w.2.2) ∈ U) :
    TauCeti.mpullback 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E')
        (fun w : W ↦ sectionAngleMap I G R D s w)
        (σ.volumeForm (r + n)).val =
      TauCeti.mpullback 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ))
        𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ))
        (Subtype.val : W → (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ))
        (densityForm n r fun w ↦ σ.fiberVolumeDensity r s (∑ j, w.2.1 j • D j, w.2.2)) := by
  funext w
  have key (φ φ' : ((Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) [⋀^Fin (2 * (r + n))]→L[ℝ] ℝ)
      (hφ : φ (frameBasis n r) = φ' (frameBasis n r)) : φ = φ' :=
    (frameBasis n r).topFormEquiv.injective (by
      rw [Module.Basis.topFormEquiv_apply, Module.Basis.topFormEquiv_apply, hφ])
  have hcomp (v : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) :
      mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E')
          (fun w : W ↦ sectionAngleMap I G R D s w) w v =
        mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E')
          (sectionAngleMap I G R D s) w v :=
    (mfderiv_comp_apply (g := sectionAngleMap I G R D s) w
      (mdifferentiableAt_sectionAngleMap hU hs (hW w w.property))
      ((contMDiff_subtypeVal (n := 1)).mdifferentiableAt one_ne_zero) v).trans
        (congrArg _ (TauCeti.Manifold.mfderiv_subtype_val_apply w v))
  refine key _ _ ((TauCeti.mpullback_apply _ _ w _).trans ((congrArg _
    (funext fun t ↦ hcomp _)).trans ((volumeForm_sectionAngleMap h hU hs hμs hRD
      (hW w w.property)).trans ?_)))
  refine ((TauCeti.mpullback_apply _ _ w _).trans ?_).symm
  exact (congrArg (densityForm n r _ w)
    (funext fun t ↦ TauCeti.Manifold.mfderiv_subtype_val_apply w _)).trans
    (densityForm_apply_frameBasis (n := n) (r := r) _ w.val)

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
  set WO : TopologicalSpace.Opens ((Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) := ⟨W, hWo⟩
  have : Fact (finrank ℝ ((Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) = 2 * (r + n)) :=
    ⟨by rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun,
      Module.finrank_fin_fun]; ring⟩
  have : PolishSpace WO := hWo.polishSpace
  set J : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ) → ℝ :=
    fun w ↦ σ.fiberVolumeDensity r s (∑ j, w.2.1 j • D j, w.2.2)
  set f : WO → M := fun w ↦ sectionAngleMap I G R D s w
  have hfd : MDifferentiable 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') f :=
    fun w ↦
    (mdifferentiableAt_sectionAngleMap hU hs (hW w w.property)).comp w
      ((contMDiff_subtypeVal (n := 1)).mdifferentiableAt one_ne_zero)
  have hf : MeasurableEmbedding f :=
    hfd.continuous.measurableEmbedding fun a b hab ↦ Subtype.ext (hinj a.property b.property hab)
  have hval : MeasurableEmbedding
      (Subtype.val : WO → (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) :=
    MeasurableEmbedding.subtypeVal hWo.measurableSet
  have hrange : range f = sectionAngleMap I G R D s '' W := by
    ext x
    simp [f, WO]
  set ρ : Measure ((Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) :=
    volume.withDensity fun w ↦ ENNReal.ofReal |J w|
  have hrest : ρ.restrict W =
      (ρ.comap (Subtype.val : WO → (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ))).map
        Subtype.val := by
    rw [hval.map_comap, Subtype.range_coe_subtype, SetLike.setOfPred_mem_eq,
      TopologicalSpace.Opens.coe_mk]
  -- The measure of `J · det`, pulled back to `W`, is the measure of the pulled-back form.
  have hcomap : ρ.comap (Subtype.val : WO → (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) =
      (TauCeti.mpullback 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') f
        (σ.volumeForm (r + n)).val).measure := by
    rw [mpullback_volumeForm_sectionAngleMap h hU hs hμs hRD WO hW,
      hval.measure_mpullback ((contMDiff_subtypeVal (n := 1)).mdifferentiable one_ne_zero),
      measure_densityForm]
  have hΦ : AEMeasurable (sectionAngleMap I G R D s) (ρ.restrict W) :=
    (((contMDiffOn_sectionAngleMap hs).mono hW).continuousOn.aemeasurable
      hWo.measurableSet).mono_ac
        ((restrict_withDensity hWo.measurableSet _).symm ▸ withDensity_absolutelyContinuous _ _)
  rw [← restrict_withDensity hWo.measurableSet, hrest, AEMeasurable.map_map_of_aemeasurable
      (by rwa [← hrest]) hval.measurable.aemeasurable,
    hcomap, SmoothTwoForm.liouvilleMeasure_def, ← hrange]
  exact hf.map_measure_mpullback hfd _

end SmoothTwoForm.HamiltonianTorusData

/-- **The Liouville measure of the saturation of a section in angle coordinates.** Let `s` be a
smooth section of the moment map over an open set `U ⊆ 𝔤* × ℝ^{2r}`, `μ (s p) = p.1`, landing in
free orbits and meeting every orbit at most once, on a manifold of dimension `2 N` with
`N = r + n`, `n = dim G`. Let the `Rᵢ` be a basis of the period lattice `{ξ | exp (2π ξ) = 1}`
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
    refine ((isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).preimage
      continuous_fst).inter (hU.preimage ?_)
    exact (contDiff_sectionCoord (D := ⇑B)).continuous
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
  subst hN
  set V := {q : (Fin n → ℝ) × (Fin (2 * r) → ℝ) | (∑ j, q.1 j • B j, q.2) ∈ U}
  set box : Set (Fin n → ℝ) := univ.pi fun _ ↦ Ioo 0 (2 * Real.pi)
  set K : (Fin n → ℝ) × (Fin (2 * r) → ℝ) → StrongDual ℝ E × (Fin (2 * r) → ℝ) :=
    fun q ↦ (∑ j, q.1 j • B j, q.2)
  have hK : Continuous K := by fun_prop
  have hL : Continuous fun q : (Fin n → ℝ) × (Fin (2 * r) → ℝ) ↦ ∑ j, q.1 j • B j := by fun_prop
  set f : (Fin n → ℝ) × (Fin (2 * r) → ℝ) → ENNReal :=
    fun q ↦ ENNReal.ofReal |σ.fiberVolumeDensity r s (K q)|
  have hV : MeasurableSet V := (hU.preimage hK).measurableSet
  have hf : AEMeasurable f (volume.restrict V) :=
    (ENNReal.measurable_ofReal.comp continuous_abs.measurable).comp_aemeasurable
      (((σ.continuousOn_fiberVolumeDensity hU (hs.of_le (by simp))).comp hK.continuousOn
        fun _ hq ↦ hq).aemeasurable hV)
  have hμ : Measurable fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) :=
    h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous.measurable
  have hW : {w : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2 * r) → ℝ) |
      w.1 ∈ box ∧ (∑ j, w.2.1 j • B j, w.2.2) ∈ U} = box ×ˢ V := rfl
  have hWo : IsOpen (box ×ˢ V) := (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).prod
    (hU.preimage hK)
  -- The weighted Lebesgue measure on the box is a product.
  have hprod : (volume.restrict (box ×ˢ V)).withDensity (fun w ↦ f w.2) =
      (volume.restrict box).prod ((volume.restrict V).withDensity f) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, prod_withDensity_right₀ hf]
  rw [liouvilleMeasure_restrict_eq_map_withDensity h B hU hs hμs hfree hinj hexp hRB hper hlat rfl,
    hW, hprod]
  have hΦ : AEMeasurable (sectionAngleMap I G R B s)
      ((volume.restrict box).prod ((volume.restrict V).withDensity f)) := by
    rw [← hprod]
    exact (((contMDiffOn_sectionAngleMap hs).mono
      fun w (hw : w ∈ box ×ˢ V) ↦ hw.2).continuousOn.aemeasurable
      hWo.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  -- On the box, the moment map reads off the action coordinates.
  have hcoord : (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ∘
      sectionAngleMap I G R B s =ᵐ[(volume.restrict box).prod ((volume.restrict V).withDensity f)]
      (fun q ↦ ∑ j, q.1 j • B j) ∘ Prod.snd := by
    rw [← hprod]
    refine (ae_restrict_iff' hWo.measurableSet).2 (Filter.Eventually.of_forall
      fun w (hw : w ∈ box ×ˢ V) ↦ ?_) |>.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    simp [sectionAngleMap, h.apply_smul_eq, hμs _ hw.2]
  rw [AEMeasurable.map_map_of_aemeasurable hμ.aemeasurable hΦ, Measure.map_congr hcoord,
    ← Measure.map_map hL.measurable measurable_snd, Measure.map_snd_prod, Measure.map_smul,
    Measure.restrict_apply_univ, Real.volume_pi_Ioo]
  · simp [Finset.prod_const]
  · exact hL.measurable.aemeasurable

end TauCeti
