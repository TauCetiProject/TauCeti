/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Sphere
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.MeasureTheory.Group.Action

/-!
# The uniform law on the sphere under `SO(n)`

The uniform law `uniformSphereMeasure` on the unit sphere `S^{n-1}` of `EuclideanSpace ℝ ι`, the
surface measure normalized to total mass one, is invariant under the special orthogonal group
`SO(n) = Matrix.specialOrthogonalGroup ι ℝ`, with `n` the cardinality of `ι`. For `n ≥ 2` the
group acts transitively on the sphere, so the uniform law is the image of the Haar probability
measure of `SO(n)` under every orbit map `g ↦ g η`, and it is the only `SO(n)`-invariant
probability measure on the sphere.

## Main results

* `TauCeti.Probability.integral_comp_smul_uniformSphereMeasure`: `∫ f(g x) dσ(x) = ∫ f dσ` for
  `g ∈ SO(n)`.
* `TauCeti.Probability.map_smul_haarProb_specialOrthogonalGroup`: for `n ≥ 2`, the image of the
  Haar probability measure of `SO(n)` under `g ↦ g η` is the uniform law.
* `TauCeti.Probability.integral_haarProb_smul_specialOrthogonalGroup`: integration along the
  orbit of any unit vector against Haar probability equals integration against the uniform law.
* `TauCeti.Probability.eq_measure_univ_smul_uniformSphereMeasure_of_specialOrthogonalGroup`: for
  `n ≥ 2`, every s-finite `SO(n)`-invariant measure on the sphere is a multiple of the uniform law.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §9.1.9, p. 22.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, (9.1.3), p. 323.
-/

public section

noncomputable section

open MeasureTheory Metric Set Matrix
open scoped InnerProductSpace Real

namespace TauCeti.Probability

section SpecialOrthogonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The uniform law on the unit sphere of `EuclideanSpace ℝ ι` is invariant under `SO(n)`. -/
instance smulInvariantMeasure_specialOrthogonalGroup_uniformSphereMeasure :
    SMulInvariantMeasure (specialOrthogonalGroup ι ℝ) (sphere (0 : EuclideanSpace ℝ ι) 1)
      (uniformSphereMeasure (EuclideanSpace ℝ ι)) where
  measure_preimage_smul g s hs := by
    set e := UnitaryGroup.toLinearIsometryEquiv
      (⟨g.val, (mem_specialOrthogonalGroup_iff.mp g.property).1⟩ : orthogonalGroup ι ℝ)
    have hg : (g • · : sphere (0 : EuclideanSpace ℝ ι) 1 → sphere (0 : EuclideanSpace ℝ ι) 1) =
        Subtype.map e fun x hx ↦ by simpa using hx := by
      funext x
      apply Subtype.ext
      rw [coe_specialUnitaryGroup_smul_unitSphere_eq_smul]
      exact SpecialUnitaryGroup.smul_eq_toLinearIsometryEquiv g x
    rw [hg, ← Measure.map_apply (e.continuous.measurable.subtype_map _) hs,
      e.map_uniformSphereMeasure]

/-- **Invariance of the uniform law on the sphere** under `SO(n)`:
`∫ f(g x) dσ(x) = ∫ f dσ`. -/
theorem integral_comp_smul_uniformSphereMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : specialOrthogonalGroup ι ℝ) (f : EuclideanSpace ℝ ι → F) :
    ∫ x : sphere (0 : EuclideanSpace ℝ ι) 1, f (g • (x : EuclideanSpace ℝ ι))
        ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
      ∫ x : sphere (0 : EuclideanSpace ℝ ι) 1, f x ∂uniformSphereMeasure (EuclideanSpace ℝ ι) := by
  simp_rw [SpecialUnitaryGroup.smul_eq_toLinearIsometryEquiv]
  exact LinearIsometryEquiv.integral_comp_uniformSphereMeasure _ f

/-- **The Haar measure of `SO(n)` pushes forward to the uniform law on the sphere.** For `n ≥ 2`
and a point `x` of the unit sphere, the image of the Haar probability measure of `SO(n)` under
`g ↦ g x` is the uniform law. -/
theorem map_smul_haarProb_specialOrthogonalGroup (hn : 2 ≤ Fintype.card ι)
    (x : sphere (0 : EuclideanSpace ℝ ι) 1) :
    (haarProb (specialOrthogonalGroup ι ℝ)).map (· • x) =
      uniformSphereMeasure (EuclideanSpace ℝ ι) := by
  have := SpecialOrthogonalGroup.isPretransitive_sphere hn
  have : Nontrivial (EuclideanSpace ℝ ι) :=
    ⟨⟨x, 0, ne_zero_of_mem_sphere one_ne_zero x⟩⟩
  have h := eq_measure_univ_smul_map_smul_const (haarProb (specialOrthogonalGroup ι ℝ))
    (uniformSphereMeasure (EuclideanSpace ℝ ι)) x
  rwa [measure_univ, one_smul, eq_comm] at h

/-- **Integration over `SO(n)` agrees with integration over the unit sphere.** For `n ≥ 2`
and a unit vector `η`, averaging `f (g • η)` against Haar probability gives the uniform sphere
average of `f`, provided its restriction to the sphere is a.e.-strongly measurable. -/
theorem integral_haarProb_smul_specialOrthogonalGroup {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hn : 2 ≤ Fintype.card ι) {η : EuclideanSpace ℝ ι} (hη : ‖η‖ = 1)
    (f : EuclideanSpace ℝ ι → F)
    (hf : AEStronglyMeasurable (fun x : sphere (0 : EuclideanSpace ℝ ι) 1 ↦ f x)
      (uniformSphereMeasure (EuclideanSpace ℝ ι))) :
    ∫ g : specialOrthogonalGroup ι ℝ, f (g • η) ∂haarProb (specialOrthogonalGroup ι ℝ) =
      ∫ x : sphere (0 : EuclideanSpace ℝ ι) 1, f x
        ∂uniformSphereMeasure (EuclideanSpace ℝ ι) := by
  let x : sphere (0 : EuclideanSpace ℝ ι) 1 := ⟨η, by simpa using hη⟩
  have hmap := map_smul_haarProb_specialOrthogonalGroup hn x
  rw [← hmap] at hf ⊢
  simpa only [coe_specialUnitaryGroup_smul_unitSphere_eq_smul] using
    (integral_map (by fun_prop) hf).symm

/-- **Uniqueness of the uniform law on the sphere** under `SO(n)`. For `n ≥ 2`, every s-finite
`SO(n)`-invariant measure on the unit sphere is its total mass times the uniform law. -/
theorem eq_measure_univ_smul_uniformSphereMeasure_of_specialOrthogonalGroup
    (hn : 2 ≤ Fintype.card ι) (ν : Measure (sphere (0 : EuclideanSpace ℝ ι) 1)) [SFinite ν]
    [SMulInvariantMeasure (specialOrthogonalGroup ι ℝ) (sphere (0 : EuclideanSpace ℝ ι) 1) ν] :
    ν = ν univ • uniformSphereMeasure (EuclideanSpace ℝ ι) := by
  have := SpecialOrthogonalGroup.isPretransitive_sphere hn
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let x : sphere (0 : EuclideanSpace ℝ ι) 1 :=
    ⟨EuclideanSpace.single (Classical.arbitrary ι) 1, by simp⟩
  rw [← map_smul_haarProb_specialOrthogonalGroup hn x]
  exact eq_measure_univ_smul_map_smul_const _ ν x

end SpecialOrthogonal

end TauCeti.Probability
