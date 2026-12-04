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
public import Mathlib.Probability.Distributions.Beta
import TauCeti.MeasureTheory.Group.Action
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# The uniform law on the sphere under `SO(n)`

The uniform law `uniformSphereMeasure` on the unit sphere `S^{n-1}` of `EuclideanSpace ℝ ι`, the
surface measure normalized to total mass one, is invariant under the special orthogonal group
`SO(n) = Matrix.specialOrthogonalGroup ι ℝ`, with `n` the cardinality of `ι`. For `n ≥ 2` the
group acts transitively on the sphere, so the uniform law is the image of the Haar probability
measure of `SO(n)` under every orbit map `g ↦ g η`, and it is the only `SO(n)`-invariant
probability measure on the sphere.

On any real inner product space of dimension `n ≥ 2`, the inner product `⟪η, x⟫` of a uniform
point `x` with a unit vector `η` has the density `c_n (1 - t²)^{(n-3)/2}` on `(-1, 1)`, with
`c_n = Γ(n/2) / (√π Γ((n - 1)/2))` (`TauCeti.Probability.polarConstant`).

## Main results

* `TauCeti.Probability.integral_smul_uniformSphereMeasure`: `∫ f(g x) dσ(x) = ∫ f dσ` for
  `g ∈ SO(n)`.
* `TauCeti.Probability.map_smul_haarProb_specialOrthogonalGroup`,
  `TauCeti.Probability.integral_haarProb_smul`: for `n ≥ 2`, the image of the Haar probability
  measure of `SO(n)` under `g ↦ g η` is the uniform law.
* `TauCeti.Probability.eq_measure_univ_smul_uniformSphereMeasure_of_specialOrthogonalGroup`: for
  `n ≥ 2`, every s-finite `SO(n)`-invariant measure on the sphere is a multiple of the uniform law.
* `TauCeti.Probability.integral_inner_uniformSphereMeasure`: the polar-angle density,
  `∫ f(⟪η, x⟫) dσ(x) = c_n ∫_{-1}^{1} f(t) (1 - t²)^{(n-3)/2} dt`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §9.1.9, p. 22.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, (9.1.3), p. 323.

The polar-angle density is adapted from lean-SFVK (https://github.com/bjbraams/lean-SFVK),
`SFVK/Spheres/SphereMeasure.lean`.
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
        Subtype.map e fun x hx ↦ by simpa using hx :=
      funext fun x ↦ Subtype.ext (SpecialOrthogonalGroup.smul_eq_toLinearIsometryEquiv g x)
    rw [hg, ← Measure.map_apply (e.continuous.measurable.subtype_map _) hs,
      e.map_uniformSphereMeasure]

/-- **Invariance of the uniform law on the sphere** under `SO(n)`:
`∫ f(g x) dσ(x) = ∫ f dσ`. -/
theorem integral_smul_uniformSphereMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : specialOrthogonalGroup ι ℝ) (f : EuclideanSpace ℝ ι → F) :
    ∫ x : sphere (0 : EuclideanSpace ℝ ι) 1, f (g • (x : EuclideanSpace ℝ ι))
        ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
      ∫ x : sphere (0 : EuclideanSpace ℝ ι) 1, f x ∂uniformSphereMeasure (EuclideanSpace ℝ ι) := by
  simp_rw [← SpecialOrthogonalGroup.coe_smul_sphere]
  exact (measurePreserving_smul g _).integral_comp (MeasurableEquiv.smul g).measurableEmbedding
    (fun x : sphere (0 : EuclideanSpace ℝ ι) 1 ↦ f x)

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

/-- **Haar integrals of orbit maps.** For `n ≥ 2`, a unit vector `η` and `f` a.e.-strongly
measurable for the uniform law, `∫ f(g η) dg = ∫ f dσ`, with `dg` the Haar probability measure of
`SO(n)`. -/
theorem integral_haarProb_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hn : 2 ≤ Fintype.card ι) {η : EuclideanSpace ℝ ι} (hη : ‖η‖ = 1)
    {f : EuclideanSpace ℝ ι → F}
    (hf : AEStronglyMeasurable (fun x : sphere (0 : EuclideanSpace ℝ ι) 1 ↦ f x)
      (uniformSphereMeasure (EuclideanSpace ℝ ι))) :
    ∫ g : specialOrthogonalGroup ι ℝ, f (g • η) ∂haarProb (specialOrthogonalGroup ι ℝ) =
      ∫ x : sphere (0 : EuclideanSpace ℝ ι) 1, f x ∂uniformSphereMeasure (EuclideanSpace ℝ ι) := by
  let x : sphere (0 : EuclideanSpace ℝ ι) 1 := ⟨η, by simpa using hη⟩
  have hmap := map_smul_haarProb_specialOrthogonalGroup hn x
  rw [← hmap] at hf ⊢
  exact (integral_map (measurable_smul_const x).aemeasurable hf).symm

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

/-! ### The polar-angle density -/

/-- The constant `c_n = Γ(n/2) / (√π Γ((n - 1)/2))` of the density `c_n (1 - t²)^{(n-3)/2}` of
`⟪η, x⟫` for a uniform point `x` of `S^{n-1}` and a unit vector `η`. -/
def polarConstant (n : ℕ) : ℝ := Real.Gamma ((n : ℝ) / 2) / (√π * Real.Gamma (((n : ℝ) - 1) / 2))

/-- The defining formula of `polarConstant`. -/
theorem polarConstant_def (n : ℕ) :
    polarConstant n = Real.Gamma ((n : ℝ) / 2) / (√π * Real.Gamma (((n : ℝ) - 1) / 2)) :=
  (rfl)

/-- `c_n` is the reciprocal of the Beta function `B(1/2, (n - 1)/2)`. -/
theorem polarConstant_eq_inv_beta (n : ℕ) :
    polarConstant n = (ProbabilityTheory.beta (1 / 2) (((n : ℝ) - 1) / 2))⁻¹ := by
  rw [polarConstant_def, ProbabilityTheory.beta, Real.Gamma_one_half_eq, inv_div]
  congr 2
  ring

/-- `c_2 = 1/π`: the inner product with a fixed unit vector of a uniform point of the circle has
the arcsine density `1 / (π √(1 - t²))`. -/
@[simp]
theorem polarConstant_two : polarConstant 2 = π⁻¹ := by
  rw [polarConstant_def, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num,
    show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, Real.Gamma_one, Real.Gamma_one_half_eq,
    ← sq, Real.sq_sqrt Real.pi_pos.le, one_div]

/-- `c_3 = 1/2`: by Archimedes, the inner product with a fixed unit vector of a uniform point of
`S²` is uniform on `(-1, 1)`. -/
@[simp]
theorem polarConstant_three : polarConstant 3 = 2⁻¹ := by
  have : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [polarConstant_def, show ((3 : ℕ) : ℝ) / 2 = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num, show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The polar-angle density.** For a real inner product space of dimension `n ≥ 2`, a unit
vector `η` and `f` a.e.-strongly measurable on `(-1, 1)`,
`∫ f(⟪η, x⟫) dσ(x) = c_n ∫_{-1}^{1} f(t) (1 - t²)^{(n-3)/2} dt`, where `σ` is the uniform law on
the unit sphere (Vilenkin–Klimyk, §9.1.9). -/
theorem integral_inner_uniformSphereMeasure (hn : 2 ≤ Module.finrank ℝ E) {η : E} (hη : ‖η‖ = 1)
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Ioo (-1) 1))) :
    ∫ x : sphere (0 : E) 1, f ⟪η, (x : E)⟫_ℝ ∂uniformSphereMeasure E =
      polarConstant (Module.finrank ℝ E) *
        ∫ t in Ioo (-1 : ℝ) 1, f t * (1 - t ^ 2) ^ (((Module.finrank ℝ E : ℝ) - 3) / 2) := by
  set n := Module.finrank ℝ E
  set a : ℝ := ((n : ℝ) - 1) / 2
  let W (t : ℝ) := (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)
  let d := (Ioo (-1 : ℝ) 1).indicator fun t ↦
    ENNReal.ofReal (W t / ProbabilityTheory.beta (1 / 2) a)
  have hshape : a - 1 = ((n : ℝ) - 3) / 2 := by ring
  -- the law of `⟪η, x⟫` has the density `d`
  have hmap : (uniformSphereMeasure E).map (fun x : sphere (0 : E) 1 ↦ ⟪η, (x : E)⟫_ℝ) =
      volume.withDensity d := by
    rw [map_inner_uniformSphereMeasure hn η, hη]
    simp only [one_mul]
    rw [TauCeti.Probability.betaMeasure_map_centered_eq_withDensity, hshape]
  have hmeas : Measurable fun x : sphere (0 : E) 1 ↦ ⟪η, (x : E)⟫_ℝ :=
    (continuous_const.inner continuous_subtypeVal).measurable
  have hd : Measurable d := by
    refine Measurable.indicator ?_ measurableSet_Ioo
    fun_prop
  have hac : volume.withDensity d ≪ volume.restrict (Ioo (-1 : ℝ) 1) := by
    rw [withDensity_indicator measurableSet_Ioo]
    exact withDensity_absolutelyContinuous _ _
  have hfinite : ∀ᵐ t ∂(volume : Measure ℝ), d t < ⊤ :=
    Filter.Eventually.of_forall fun t ↦ by by_cases ht : t ∈ Ioo (-1 : ℝ) 1 <;> simp [d, ht]
  have hβ : 0 < ProbabilityTheory.beta (1 / 2) a := by
    have : 0 < a := by
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    unfold ProbabilityTheory.beta
    positivity
  calc
    _ = ∫ t, f t ∂volume.withDensity d := by
      rw [← hmap]
      exact (integral_map hmeas.aemeasurable (hmap ▸ hf.mono_ac hac)).symm
    _ = ∫ t, (Ioo (-1 : ℝ) 1).indicator
          (fun t ↦ (ProbabilityTheory.beta (1 / 2) a)⁻¹ * (f t * W t)) t := by
      rw [integral_withDensity_eq_integral_toReal_smul hd hfinite]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Ioo (-1 : ℝ) 1
      · have hbase : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        simp only [d]
        rw [indicator_of_mem ht, indicator_of_mem ht,
          ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg hbase _) hβ.le), smul_eq_mul]
        ring
      · simp [d, ht]
    _ = _ := by
      rw [integral_indicator measurableSet_Ioo, integral_const_mul, polarConstant_eq_inv_beta]

end TauCeti.Probability
