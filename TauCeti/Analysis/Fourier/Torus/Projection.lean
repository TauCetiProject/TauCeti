/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Analysis.InnerProductSpace.Euclidean.IntegerPoints
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.UnitCube
import TauCeti.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# The projection from Euclidean space onto the torus

The projection `π : ℝᵈ → 𝕋ᵈ` (`TauCeti.UnitAddTorus.proj`) reduces each coordinate of a point of
`EuclideanSpace ℝ d` modulo one. It is the map `x ↦ fun i ↦ (x i : UnitAddCircle)` on `d → ℝ` of
`TauCeti.UnitAddTorus.isOpenQuotientMap_coe`, read on the Euclidean space, whose inner product
turns the Fourier modes of the torus into plane waves: `eₙ (π y) = 𝐞 ⟪y, n⟫` for the lattice point
`n ∈ ℤᵈ` (`TauCeti.UnitAddTorus.mFourier_proj`). This is how Fourier multipliers on `ℝᵈ` with
Schwartz kernels are transferred to the torus.

The projection is a continuous additive homomorphism whose kernel is the lattice `ℤᵈ`
(`TauCeti.UnitAddTorus.proj_eq_zero_iff`). It has the right inverse
`UnitAddTorus.toEuclideanSpaceIoc : 𝕋ᵈ → (0, 1]ᵈ ⊆ ℝᵈ`, choosing the representative of each point
in the fundamental domain `(0, 1]ᵈ`, which carries the measure of the torus onto the closed unit
cube `[0, 1]ᵈ` (`UnitAddTorus.measurePreserving_toEuclideanSpaceIoc`), so integrals over the torus
are integrals of periodic functions over the unit cube
(`TauCeti.UnitAddTorus.setLIntegral_cube_comp_proj_add`), or over any of its translates. This
representative map takes a point of the torus, so it and its lemmas live in Mathlib's
`UnitAddTorus` namespace, where dot notation finds them.

## Main declarations

* `TauCeti.UnitAddTorus.proj`: the projection `ℝᵈ → 𝕋ᵈ`, as a continuous additive homomorphism.
* `TauCeti.UnitAddTorus.proj_eq_zero_iff`, `TauCeti.UnitAddTorus.proj_eq_proj_iff`: its kernel
  is the lattice `ℤᵈ`.
* `TauCeti.UnitAddTorus.quasiMeasurePreserving_proj`: preimages of null sets are null, so
  almost-everywhere representatives of torus functions lift to `ℝᵈ`.
* `TauCeti.UnitAddTorus.quasiMeasurePreserving_sub_proj`: so does `(x, y) ↦ x - π y` from
  `𝕋ᵈ × ℝᵈ`, which makes averages over `ℝᵈ` of translates of torus functions well defined.
* `TauCeti.UnitAddTorus.mFourier_proj`: the Fourier modes read on `ℝᵈ` are plane waves.
* `UnitAddTorus.toEuclideanSpaceIoc`, `UnitAddTorus.proj_toEuclideanSpaceIoc`,
  `UnitAddTorus.toEuclideanSpaceIoc_proj`, `TauCeti.UnitAddTorus.proj_surjective`: the
  representative map `𝕋ᵈ → (0, 1]ᵈ`, a right inverse of the projection and its inverse on
  `(0, 1]ᵈ`.
* `UnitAddTorus.measurableEmbedding_toEuclideanSpaceIoc`,
  `UnitAddTorus.measurePreserving_toEuclideanSpaceIoc`: the representative map is a measurable
  embedding carrying the measure of the torus onto the unit cube.
* `UnitAddTorus.measurable_smul_toEuclideanSpaceIoc_sub`: so its centred and scaled versions are
  measurable.
* `UnitAddTorus.map_volume_smul_toEuclideanSpaceIoc_sub`: centred and scaled by `R > 0`, the
  representative map carries the volume of the torus to `R⁻ᵈ` times Lebesgue measure on the cube
  `[-R/2, R/2]ᵈ`.
* `TauCeti.UnitAddTorus.mFourierCoeff_comp_smul_toEuclideanSpaceIoc_sub`: read through these
  scaled centred representatives, a function on `ℝᵈ` has as Fourier coefficients `R⁻ᵈ` times a
  phase times the samples at `R⁻¹ n` of the Fourier transform of its cut-off to that cube.
* `TauCeti.UnitAddTorus.eLpNorm_comp_smul_toEuclideanSpaceIoc_sub`: read through the same
  representatives, a function on `ℝᵈ` has `Lᵖ` norm `R^(-d/p)` times its `Lᵖ` norm on that cube.
* `TauCeti.UnitAddTorus.setLIntegral_cube_comp_proj_add`,
  `TauCeti.UnitAddTorus.setLIntegral_box_comp_proj_le`: a periodic function integrates over every
  translate of the unit cube to its integral over the torus. Over the half-open cube `(a, b]ᵈ`
  with integers `a, b`, the integral is at most the number of unit cells times it.
* `TauCeti.UnitAddTorus.lintegral_eq_setLIntegral_tsum_add_latticePoint`: unfolding, the integral
  over `ℝᵈ` is the integral over the half-open unit cube `(0, 1]ᵈ` of the sum over the lattice
  translates, since these translates of the cube tile `ℝᵈ`.
* `TauCeti.UnitAddTorus.setOf_forall_mem_Ioc_ae_eq_Icc`,
  `TauCeti.UnitAddTorus.volume_setOf_forall_mem_Ioc`: the half-open unit cube `(0, 1]ᵈ` agrees
  almost everywhere with the closed unit cube `[0, 1]ᵈ` and has volume one.
* `TauCeti.UnitAddTorus.lintegral_eq_setLIntegral_comp_proj`: integrals over the torus are
  integrals of lifts over `(0, 1]ᵈ`.
* `UnitAddTorus.measurePreserving_toEuclideanSpaceIoc_volume`,
  `TauCeti.UnitAddTorus.integral_comp_toEuclideanSpaceIoc`,
  `TauCeti.UnitAddTorus.eLpNorm_comp_toEuclideanSpaceIoc`: a function `f` on `ℝᵈ` vanishing
  outside `(0, 1]ᵈ` is carried to the function `f ∘ toEuclideanSpaceIoc` on the torus with the
  same integral and the same `Lᵖ` seminorms.
* `TauCeti.UnitAddTorus.mFourierCoeff_comp_toEuclideanSpaceIoc`: the Fourier coefficients of that
  function on the torus are the values `𝓕 f n` of the Fourier transform of `f` at the lattice
  points.
* `TauCeti.UnitAddTorus.forall_notMem_cube_comp_smul_sub`: a function vanishing outside a closed
  ball becomes, after a translation and a dilation, a function vanishing outside `(0, 1]ᵈ`.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped ENNReal Real RealInnerProductSpace FourierTransform

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*}

/-! ### The projection -/

/-- The projection `π : ℝᵈ → 𝕋ᵈ`, reducing each coordinate modulo one. -/
def proj : EuclideanSpace ℝ d →ₜ+ UnitAddTorus d where
  toFun v i := (v i : UnitAddCircle)
  map_zero' := by
    ext i
    simp
  map_add' v w := by
    ext i
    simp
  continuous_toFun :=
    continuous_pi fun i ↦ (AddCircle.continuous_mk' 1).comp (PiLp.continuous_apply 2 _ i)

@[simp]
theorem proj_apply (v : EuclideanSpace ℝ d) (i : d) : proj v i = (v i : UnitAddCircle) :=
  (rfl)

/-- The torus projection is coordinatewise reduction modulo one. -/
theorem proj_eq_coe (x : EuclideanSpace ℝ d) :
    proj x = fun i ↦ (x i : UnitAddCircle) :=
  funext (proj_apply x)

/-- A function on the torus is continuous exactly when its lift through the projection is. -/
theorem continuous_comp_proj_iff {X : Type*} [TopologicalSpace X] {f : UnitAddTorus d → X} :
    Continuous (fun x ↦ f (proj x)) ↔ Continuous f :=
  ⟨fun hf ↦ continuous_comp_coe_iff.1 <| by
      simpa only [Function.comp_def, proj_eq_coe] using hf.comp (PiLp.continuous_toLp 2 _),
    fun hf ↦ hf.comp proj.continuous⟩

/-- The kernel of the projection is the lattice `ℤᵈ`. -/
theorem proj_eq_zero_iff {v : EuclideanSpace ℝ d} :
    proj v = 0 ↔ ∃ n : d → ℤ, latticePoint n = v := by
  simp only [funext_iff, proj_apply, Pi.zero_apply, AddCircle.coe_eq_zero_iff, zsmul_eq_mul,
    mul_one, Classical.skolem]
  refine exists_congr fun n ↦ ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · ext i
    rw [latticePoint_apply, h i]
  · rw [← h, latticePoint_apply]

@[simp]
theorem proj_latticePoint (n : d → ℤ) : proj (latticePoint n) = 0 :=
  proj_eq_zero_iff.2 ⟨n, rfl⟩

/-- Two points of `ℝᵈ` have the same projection exactly when they differ by a lattice point. -/
theorem proj_eq_proj_iff {v w : EuclideanSpace ℝ d} :
    proj v = proj w ↔ ∃ n : d → ℤ, latticePoint n = v - w := by
  rw [← sub_eq_zero, ← map_sub, proj_eq_zero_iff]

/-- The Fourier mode `eₙ`, read on `ℝᵈ`, is the plane wave `y ↦ 𝐞 ⟪y, n⟫`. -/
theorem mFourier_proj [Fintype d] (n : d → ℤ) (y : EuclideanSpace ℝ d) :
    mFourier n (proj y) = (𝐞 ⟪y, latticePoint n⟫ : ℂ) := by
  rw [proj_eq_coe, mFourier_coe_apply, Real.fourierChar_apply]
  congr 1
  simp only [PiLp.inner_apply, latticePoint_apply, RCLike.inner_apply, conj_trivial]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-! ### Representatives in the unit cube -/

/-- The representative map `𝕋ᵈ → (0, 1]ᵈ ⊆ ℝᵈ`, sending each point of the torus to its
representative in the fundamental domain `(0, 1]ᵈ`; a right inverse of the projection. -/
def _root_.UnitAddTorus.toEuclideanSpaceIoc (t : UnitAddTorus d) : EuclideanSpace ℝ d :=
  WithLp.toLp 2 ((measurableEquivPiIoc 0 t : _) : d → ℝ)

theorem _root_.UnitAddTorus.toEuclideanSpaceIoc_apply (t : UnitAddTorus d) (i : d) :
    toEuclideanSpaceIoc t i = ((measurableEquivPiIoc 0 t : _) : d → ℝ) i :=
  (rfl)

/-- The coordinates of the representative lie in `(0, 1]`. -/
theorem _root_.UnitAddTorus.toEuclideanSpaceIoc_apply_mem_Ioc (t : UnitAddTorus d) (i : d) :
    toEuclideanSpaceIoc t i ∈ Ioc (0 : ℝ) 1 := by
  have h := (measurableEquivPiIoc 0 t).property i
  simp only [Pi.zero_apply, zero_add] at h
  rwa [toEuclideanSpaceIoc_apply]

@[simp]
theorem _root_.UnitAddTorus.proj_toEuclideanSpaceIoc (t : UnitAddTorus d) :
    proj (toEuclideanSpaceIoc t) = t := by
  ext i
  simp [toEuclideanSpaceIoc_apply]

/-- A point of the fundamental domain `(0, 1]ᵈ` is the representative of its projection. -/
theorem _root_.UnitAddTorus.toEuclideanSpaceIoc_proj {v : EuclideanSpace ℝ d}
    (hv : ∀ i, v i ∈ Ioc (0 : ℝ) 1) : toEuclideanSpaceIoc (proj v) = v := by
  ext i
  simp only [toEuclideanSpaceIoc_apply, coe_measurableEquivPiIoc_apply, Pi.zero_apply, proj_apply]
  exact AddCircle.equivIoc_coe_of_mem (by simpa using hv i)

theorem proj_surjective : Function.Surjective (proj (d := d)) :=
  fun t ↦ ⟨toEuclideanSpaceIoc t, proj_toEuclideanSpaceIoc t⟩

theorem _root_.UnitAddTorus.measurableEmbedding_toEuclideanSpaceIoc [Countable d] :
    MeasurableEmbedding (toEuclideanSpaceIoc (d := d)) :=
  (MeasurableEquiv.toLp 2 (d → ℝ)).measurableEmbedding.comp
    measurableEmbedding_coe_measurableEquivPiIoc

/-- The representative map, centred and scaled to `t ↦ R • (toEuclideanSpaceIoc t - (1/2, …, 1/2))`,
is measurable. -/
theorem _root_.UnitAddTorus.measurable_smul_toEuclideanSpaceIoc_sub [Finite d] (R : ℝ) :
    Measurable fun t : UnitAddTorus d ↦
      R • (toEuclideanSpaceIoc t - WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)) := by
  have := Fintype.ofFinite d
  exact (measurable_const_smul R).comp
    (measurableEmbedding_toEuclideanSpaceIoc.measurable.sub_const _)

-- The torus carries the product of the Haar probability measures on its circle factors, the
-- measure on which Mathlib's `mFourierBasis` is defined.
attribute [local instance 2000] instMeasureSpaceUnitAddCircle in
/-- The representative map carries the product of the Haar probability measures on the circle
factors of the torus onto Lebesgue measure on the closed unit cube `[0, 1]ᵈ`. -/
theorem _root_.UnitAddTorus.measurePreserving_toEuclideanSpaceIoc [Fintype d] :
    MeasurePreserving (toEuclideanSpaceIoc (d := d)) volume
      (volume.restrict {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Icc (0 : ℝ) 1}) := by
  have h := (PiLp.volume_preserving_toLp d).restrict_preimage
    (PiLp.measurableSet_setOf_forall_mem fun _ ↦
      measurableSet_Icc (a := (0 : ℝ)) (b := 1))
  have hpre : (WithLp.toLp 2 : (d → ℝ) → EuclideanSpace ℝ d) ⁻¹'
      {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Icc (0 : ℝ) 1} = univ.pi fun _ ↦ Icc (0 : ℝ) 1 := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi]
  rw [hpre] at h
  exact h.comp measurePreserving_coe_measurableEquivPiIoc

/-- **The torus as a cube of side `R`.** For `R > 0`, the representative map, centred and scaled
to `t ↦ R • (toEuclideanSpaceIoc t - (1/2, …, 1/2))`, carries the volume of the torus to `R⁻ᵈ`
times Lebesgue measure on the cube `[-R/2, R/2]ᵈ`. -/
theorem _root_.UnitAddTorus.map_volume_smul_toEuclideanSpaceIoc_sub [Fintype d] {R : ℝ}
    (hR : 0 < R) :
    (volume : Measure (UnitAddTorus d)).map
        (fun t ↦ R • (toEuclideanSpaceIoc t - WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ))) =
      ENNReal.ofReal ((R ^ Fintype.card d)⁻¹) •
        volume.restrict {y : EuclideanSpace ℝ d | ∀ i, y i ∈ Icc (-(R / 2)) (R / 2)} := by
  set c : EuclideanSpace ℝ d := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  set ψ : EuclideanSpace ℝ d → EuclideanSpace ℝ d := fun y ↦ R • (y - c)
  have hψ : Measurable ψ := (measurable_const_smul R).comp (measurable_sub_const c)
  have hpre : ψ ⁻¹' {y : EuclideanSpace ℝ d | ∀ i, y i ∈ Icc (-(R / 2)) (R / 2)} =
      {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Icc (0 : ℝ) 1} := by
    ext y
    simp only [ψ, c, mem_preimage, mem_ofPred_eq, mem_Icc, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]
    refine forall_congr' fun i ↦ ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ ⟨?_, ?_⟩⟩ <;> nlinarith [h.1, h.2]
  have hrep : (volume : Measure (UnitAddTorus d)).map toEuclideanSpaceIoc =
      volume.restrict {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Icc (0 : ℝ) 1} := by
    rw [volume_eq_pi_haarAddCircle]
    exact (measurePreserving_toEuclideanSpaceIoc (d := d)).map_eq
  have hmap : (volume : Measure (EuclideanSpace ℝ d)).map ψ =
      ENNReal.ofReal ((R ^ Fintype.card d)⁻¹) • volume := by
    have h₁ : (volume : Measure (EuclideanSpace ℝ d)).map ψ =
        ((volume : Measure (EuclideanSpace ℝ d)).map (· - c)).map (R • ·) :=
      (Measure.map_map (measurable_const_smul R) (measurable_sub_const c)).symm
    rw [h₁, map_sub_right_eq_self, Measure.map_addHaar_smul _ hR.ne', finrank_euclideanSpace,
      abs_of_pos (by positivity)]
  have hcomp : (fun t ↦ R • (toEuclideanSpaceIoc t - c)) = ψ ∘ toEuclideanSpaceIoc := rfl
  rw [hcomp, ← Measure.map_map hψ measurableEmbedding_toEuclideanSpaceIoc.measurable, hrep, ← hpre,
    ← Measure.restrict_map hψ (PiLp.measurableSet_setOf_forall_mem fun _ ↦ measurableSet_Icc),
    hmap, Measure.restrict_smul]

/-- **Fourier coefficients on the torus as a cube of side `R`.** For `R > 0`, read a function `f` on
`ℝᵈ` on the torus through the centred representatives scaled by `R`. Its `n`-th Fourier coefficient
is `R⁻ᵈ` times the phase `𝐞 (-⟪(1/2, …, 1/2), n⟫)` times the Fourier transform of `f` cut off to
the cube `[-R/2, R/2]ᵈ`, sampled at the point `R⁻¹ n` of the dilated lattice. -/
theorem mFourierCoeff_comp_smul_toEuclideanSpaceIoc_sub [Fintype d] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : EuclideanSpace ℝ d → E}
    (hf : AEStronglyMeasurable f volume) {R : ℝ} (hR : 0 < R) (n : d → ℤ) :
    mFourierCoeff (fun t ↦ f (R • (toEuclideanSpaceIoc t - WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)))) n =
      (R ^ Fintype.card d)⁻¹ •
        (𝐞 (-⟪WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ), latticePoint n⟫) : ℂ) •
          𝓕 ({y : EuclideanSpace ℝ d | ∀ i, y i ∈ Icc (-(R / 2)) (R / 2)}.indicator f)
            (R⁻¹ • latticePoint n) := by
  set c : EuclideanSpace ℝ d := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  set ρ : UnitAddTorus d → EuclideanSpace ℝ d := fun t ↦ R • (toEuclideanSpaceIoc t - c)
  set ξ : EuclideanSpace ℝ d := R⁻¹ • latticePoint n
  set u : ℂ := ((𝐞 (-⟪c, latticePoint n⟫) : Circle) : ℂ)
  set F : EuclideanSpace ℝ d → E := fun y ↦ u • (𝐞 (-⟪y, ξ⟫) • f y)
  -- On the torus, `e₋ₙ (t) = 𝐞 (-⟪c, n⟫) 𝐞 (-⟪y, ξ⟫)` at the scaled representative `y` of `t`.
  have hpt (t : UnitAddTorus d) : mFourier (-n) t • f (ρ t) = F (ρ t) := by
    have hrep : toEuclideanSpaceIoc t = R⁻¹ • ρ t + c := by
      rw [inv_smul_smul₀ hR.ne', sub_add_cancel]
    have hm : mFourier (-n) t = 𝐞 ⟪R⁻¹ • ρ t + c, latticePoint (-n)⟫ := by
      rw [← hrep, ← mFourier_proj, proj_toEuclideanSpaceIoc]
    -- The phase splits as `-⟪c, n⟫ - ⟪y, ξ⟫`, by linearity of the inner product.
    have harg : ⟪R⁻¹ • ρ t + c, latticePoint (-n)⟫ = -⟪c, latticePoint n⟫ + -⟪ρ t, ξ⟫ := by
      simp only [ξ, latticePoint_neg, inner_neg_right, inner_add_left, real_inner_smul_left,
        real_inner_smul_right]
      ring
    rw [hm, harg, AddChar.map_add_eq_mul, Circle.coe_mul]
    simp only [F, u, Circle.smul_def, smul_smul]
  have hρ : AEMeasurable ρ (volume : Measure (UnitAddTorus d)) :=
    (measurable_smul_toEuclideanSpaceIoc_sub R).aemeasurable
  have hF : AEStronglyMeasurable F ((volume : Measure (UnitAddTorus d)).map ρ) := by
    rw [map_volume_smul_toEuclideanSpaceIoc_sub hR]
    exact ((((Real.continuous_fourierChar.comp (by fun_prop)).aestronglyMeasurable).smul
      hf).const_smul u).restrict.smul_measure _
  rw [mFourierCoeff_eq_integral_volume, integral_congr_ae (ae_of_all _ hpt),
    ← integral_map hρ hF, map_volume_smul_toEuclideanSpaceIoc_sub hR, integral_smul_measure,
    integral_smul, ← integral_indicator
      (PiLp.measurableSet_setOf_forall_mem fun _ ↦ measurableSet_Icc), Real.fourier_eq]
  simp_rw [indicator_smul_apply]
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- **`Lᵖ` norms on the torus as a cube of side `R`.** For `R > 0`, read a function `f` on `ℝᵈ` on
the torus through the centred representatives scaled by `R`. Its `Lᵖ` norm is `R^(-d/p)` times the
`Lᵖ` norm of `f` on the cube `[-R/2, R/2]ᵈ`. -/
theorem eLpNorm_comp_smul_toEuclideanSpaceIoc_sub [Fintype d] {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ d → E} (hf : AEStronglyMeasurable f volume) {R : ℝ} (hR : 0 < R)
    (p : ℝ≥0∞) :
    eLpNorm (fun t ↦ f (R • (toEuclideanSpaceIoc t - WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)))) p
        volume =
      ENNReal.ofReal ((R ^ Fintype.card d)⁻¹) ^ (1 / p).toReal *
        eLpNorm f p
          (volume.restrict {y : EuclideanSpace ℝ d | ∀ i, y i ∈ Icc (-(R / 2)) (R / 2)}) := by
  have hmap := map_volume_smul_toEuclideanSpaceIoc_sub (d := d) hR
  have hf' : AEStronglyMeasurable f ((volume : Measure (UnitAddTorus d)).map
      fun t ↦ R • (toEuclideanSpaceIoc t - WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ))) := by
    rw [hmap]
    exact hf.restrict.smul_measure _
  have h :=
    eLpNorm_map_measure (p := p) hf' (measurable_smul_toEuclideanSpaceIoc_sub R).aemeasurable
  rw [hmap, eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne',
    smul_eq_mul, Function.comp_def] at h
  exact h.symm

/-! ### Integrals of periodic functions over the unit cube -/

section Integral

-- The torus carries the product of the Haar probability measures on its circle factors, the
-- measure on which Mathlib's `mFourierBasis` is defined; the scope also records that it is a Haar
-- measure.
open scoped TauCeti.UnitAddTorus.Haar

variable [Fintype d]

/-- A periodic function integrates over every translate of the closed unit cube `[0, 1]ᵈ` to its
integral over the torus. -/
theorem setLIntegral_cube_comp_proj_add (H : UnitAddTorus d → ℝ≥0∞) (z : EuclideanSpace ℝ d) :
    ∫⁻ w in {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Icc (0 : ℝ) 1}, H (proj (w + z)) =
      ∫⁻ t, H t := by
  rw [← measurePreserving_toEuclideanSpaceIoc.lintegral_comp_emb
    measurableEmbedding_toEuclideanSpaceIoc]
  simp_rw [map_add, proj_toEuclideanSpaceIoc]
  exact lintegral_add_right_eq_self H (proj z)

end Integral

/-- A point lies in the translate of the half-open unit cube `(0, 1]ᵈ` by the lattice point `n`
exactly when each `nᵢ` is the ceiling of its `i`-th coordinate minus one. -/
private theorem forall_sub_latticePoint_mem_Ioc_iff {y : EuclideanSpace ℝ d} {n : d → ℤ} :
    (∀ i, (y - latticePoint n) i ∈ Ioc (0 : ℝ) 1) ↔ n = fun i ↦ ⌈y i⌉ - 1 := by
  simp only [funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [eq_sub_iff_add_eq, eq_comm, Int.ceil_eq_iff]
  simp only [PiLp.sub_apply, latticePoint_apply, mem_Ioc, Int.cast_add, Int.cast_one]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

section IntegralBox

variable [Fintype d]

/-- The integral of a periodic nonnegative function over the half-open cube `(a, b]ᵈ`,
with integers `a, b`, is bounded by the number of unit cells times its Haar integral. -/
theorem setLIntegral_box_comp_proj_le (H : UnitAddTorus d → ℝ≥0∞) (a b : ℤ) :
    ∫⁻ y in {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Ioc (a : ℝ) b}, H (proj y) ≤
      ((b - a).toNat : ℝ≥0∞) ^ Fintype.card d * ∫⁻ t, H t := by
  classical
  let cube := {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Icc (0 : ℝ) 1}
  let S := Fintype.piFinset fun _ : d ↦ Finset.Ico a b
  have hcover : {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Ioc (a : ℝ) b} ⊆
      ⋃ ℓ : S, (fun y ↦ y - latticePoint (ℓ : d → ℤ)) ⁻¹' cube := by
    intro y hy
    refine mem_iUnion.mpr ⟨⟨fun i ↦ ⌈y i⌉ - 1, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩, ?_⟩
    · have h₁ : a < ⌈y i⌉ := Int.lt_ceil.mpr (by exact_mod_cast (hy i).1)
      have h₂ : ⌈y i⌉ ≤ b := Int.ceil_le.mpr (by exact_mod_cast (hy i).2)
      simp only [Finset.mem_Ico]
      omega
    · exact fun i ↦ Ioc_subset_Icc_self (forall_sub_latticePoint_mem_Ioc_iff.2 rfl i)
  have htrans (ℓ : d → ℤ) : ∫⁻ y in (fun y ↦ y - latticePoint ℓ) ⁻¹' cube, H (proj y) =
      ∫⁻ t, H t := by
    have h := (measurePreserving_sub_right volume (latticePoint ℓ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.subRight (latticePoint ℓ)).measurableEmbedding
      (fun w ↦ H (proj (w + latticePoint ℓ))) cube
    simp only [sub_add_cancel] at h
    rw [h, volume_eq_pi_haarAddCircle]
    exact setLIntegral_cube_comp_proj_add H (latticePoint ℓ)
  calc
    _ ≤ ∫⁻ y in ⋃ ℓ : S, (fun y ↦ y - latticePoint (ℓ : d → ℤ)) ⁻¹' cube, H (proj y) :=
      lintegral_mono_set hcover
    _ ≤ ∑' ℓ : S, ∫⁻ y in (fun y ↦ y - latticePoint (ℓ : d → ℤ)) ⁻¹' cube, H (proj y) :=
      lintegral_iUnion_le _ _
    _ = _ := by
      simp_rw [htrans]
      have hcard : S.card = (b - a).toNat ^ Fintype.card d := by
        simp only [S, Fintype.card_piFinset, Int.card_Ico, Finset.prod_const, Finset.card_univ]
      simp only [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        Fintype.card_coe, hcard, Nat.cast_pow]

end IntegralBox

/-! ### Unfolding integrals over `ℝᵈ` to the torus -/

section Unfolding

variable [Fintype d]

/-- **Unfolding**: the integral of `F` over `ℝᵈ` is the integral over the half-open unit cube
`(0, 1]ᵈ` of the sum of `F` over the lattice translates, since these translates of the cube tile
`ℝᵈ`. -/
theorem lintegral_eq_setLIntegral_tsum_add_latticePoint {F : EuclideanSpace ℝ d → ℝ≥0∞}
    (hF : AEMeasurable F) :
    ∫⁻ v, F v = ∫⁻ v in {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Ioc (0 : ℝ) 1},
      ∑' n : d → ℤ, F (v + latticePoint n) := by
  set cube := {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Ioc (0 : ℝ) 1}
  have hcube : MeasurableSet cube :=
    PiLp.measurableSet_setOf_forall_mem fun _ ↦ measurableSet_Ioc
  set S : (d → ℤ) → Set (EuclideanSpace ℝ d) := fun n ↦ (fun y ↦ y - latticePoint n) ⁻¹' cube
  have hS (n : d → ℤ) : MeasurableSet (S n) := hcube.preimage (measurable_sub_const _)
  have hunion : ⋃ n, S n = univ := eq_univ_of_forall fun y ↦
    mem_iUnion.2 ⟨_, forall_sub_latticePoint_mem_Ioc_iff.2 rfl⟩
  have hdisj : Pairwise (Function.onFun Disjoint S) := fun n m hnm ↦ disjoint_left.2 fun y hn hm ↦
    hnm ((forall_sub_latticePoint_mem_Ioc_iff.1 hn).trans
      (forall_sub_latticePoint_mem_Ioc_iff.1 hm).symm)
  have htrans (n : d → ℤ) : ∫⁻ y in S n, F y = ∫⁻ v in cube, F (v + latticePoint n) := by
    have h := (measurePreserving_sub_right volume (latticePoint n)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.subRight (latticePoint n)).measurableEmbedding
      (fun w ↦ F (w + latticePoint n)) cube
    simpa only [sub_add_cancel] using h
  rw [← setLIntegral_univ, ← hunion, lintegral_iUnion hS hdisj]
  simp_rw [htrans]
  exact (lintegral_tsum fun n ↦
    (hF.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume (latticePoint n)).quasiMeasurePreserving).restrict).symm

/-- The half-open unit cube `(0, 1]ᵈ` agrees almost everywhere with the closed unit cube
`[0, 1]ᵈ`. -/
theorem setOf_forall_mem_Ioc_ae_eq_Icc :
    {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Ioc (0 : ℝ) 1} =ᵐ[volume]
      {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Icc (0 : ℝ) 1} := by
  have h := (PiLp.volume_preserving_ofLp d).quasiMeasurePreserving.preimage_ae_eq
    (Measure.pi_Ioc_ae_eq_pi_Icc (s := univ) (f := fun _ ↦ (0 : ℝ)) (g := fun _ ↦ 1))
  convert h using 1 <;> ext v <;> simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi]

/-- The half-open unit cube `(0, 1]ᵈ` has volume one. -/
theorem volume_setOf_forall_mem_Ioc :
    volume {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Ioc (0 : ℝ) 1} = 1 := by
  have h := (PiLp.volume_preserving_ofLp d).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc (a := (0 : ℝ)) (b := 1)).nullMeasurableSet
  rw [Real.volume_pi_Ioc] at h
  simpa [preimage, mem_univ_pi] using h

/-- The integral of a function over the torus is the integral of its lift over the half-open unit
cube `(0, 1]ᵈ`. -/
theorem lintegral_eq_setLIntegral_comp_proj (H : UnitAddTorus d → ℝ≥0∞) :
    ∫⁻ t, H t = ∫⁻ v in {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Ioc (0 : ℝ) 1}, H (proj v) := by
  have h := setLIntegral_cube_comp_proj_add H 0
  simp only [add_zero] at h
  rw [Measure.restrict_congr_set setOf_forall_mem_Ioc_ae_eq_Icc, h, volume_eq_pi_haarAddCircle]
  -- `setLIntegral_cube_comp_proj_add` is stated for the instance its section opens,
  -- `instMeasureSpaceUnitAddCircle`, Mathlib's file-local normalization `volume = haarAddCircle`
  -- on `UnitAddCircle`, whose product measure is by definition the measure above.
  rfl

/-- Reducing Euclidean coordinates modulo one preserves null sets. In particular arbitrary
almost-everywhere representatives of torus functions can be lifted to Euclidean space. -/
theorem quasiMeasurePreserving_proj :
    QuasiMeasurePreserving (proj (d := d)) volume volume := by
  have hp : Measurable (proj (d := d)) := proj.continuous.measurable
  let : (Measure.map (proj (d := d)) volume).IsAddLeftInvariant :=
    isAddLeftInvariant_map proj.toAddMonoidHom.toAddHom hp proj_surjective
  exact ⟨hp.aemeasurable, absolutelyContinuous_of_isAddLeftInvariant _ _
    (IsProbabilityMeasure.ne_zero volume)⟩

/-- The map `(x, y) ↦ x - π y` from `𝕋ᵈ × ℝᵈ` to the torus is quasi-measure-preserving, so
averages over `ℝᵈ` of translates of an almost-everywhere defined torus function are defined. -/
theorem quasiMeasurePreserving_sub_proj :
    QuasiMeasurePreserving (fun z : UnitAddTorus d × EuclideanSpace ℝ d ↦ z.1 - proj z.2)
      (volume.prod volume) volume :=
  .prod_of_left (measurable_fst.sub (proj.continuous.measurable.comp measurable_snd)).aemeasurable
    (.of_forall fun y ↦ (measurePreserving_sub_right volume (proj y)).quasiMeasurePreserving)

end Unfolding

/-! ### Functions supported in the unit cube -/

section Cube

variable [Fintype d]

/-- The representative map carries the volume of the torus onto Lebesgue measure on the half-open
unit cube `(0, 1]ᵈ`. -/
theorem _root_.UnitAddTorus.measurePreserving_toEuclideanSpaceIoc_volume :
    MeasurePreserving (toEuclideanSpaceIoc (d := d)) volume
      (volume.restrict {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Ioc (0 : ℝ) 1}) := by
  rw [volume_eq_pi_haarAddCircle, Measure.restrict_congr_set setOf_forall_mem_Ioc_ae_eq_Icc]
  -- `measurePreserving_toEuclideanSpaceIoc` is stated for the instance
  -- `instMeasureSpaceUnitAddCircle`, Mathlib's file-local normalization `volume = haarAddCircle`
  -- on `UnitAddCircle`, whose product measure is by definition the measure above.
  exact measurePreserving_toEuclideanSpaceIoc

/-- A function on `ℝᵈ` vanishing outside the half-open unit cube `(0, 1]ᵈ` has the same integral
as its restriction to the representatives `UnitAddTorus.toEuclideanSpaceIoc`, read on the
torus. -/
theorem integral_comp_toEuclideanSpaceIoc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ d → E}
    (hf : ∀ v, v ∉ {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Ioc (0 : ℝ) 1} → f v = 0) :
    ∫ t, f (toEuclideanSpaceIoc t) = ∫ v, f v := by
  rw [measurePreserving_toEuclideanSpaceIoc_volume.integral_comp
    measurableEmbedding_toEuclideanSpaceIoc, setIntegral_eq_integral_of_forall_compl_eq_zero hf]

/-- A function on `ℝᵈ` vanishing outside the half-open unit cube `(0, 1]ᵈ` has the same `Lᵖ`
seminorm as its restriction to the representatives `UnitAddTorus.toEuclideanSpaceIoc`, read on
the torus. -/
theorem eLpNorm_comp_toEuclideanSpaceIoc {ε : Type*} [TopologicalSpace ε] [ENormedAddMonoid ε]
    {f : EuclideanSpace ℝ d → ε} (p : ℝ≥0∞) (hfm : AEStronglyMeasurable f volume)
    (hf : ∀ v, v ∉ {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Ioc (0 : ℝ) 1} → f v = 0) :
    eLpNorm (fun t ↦ f (toEuclideanSpaceIoc t)) p volume = eLpNorm f p volume := by
  have h : eLpNorm f p (volume.map toEuclideanSpaceIoc) =
      eLpNorm (fun t : UnitAddTorus d ↦ f (toEuclideanSpaceIoc t)) p volume :=
    measurableEmbedding_toEuclideanSpaceIoc.eLpNorm_map_measure
  rw [measurePreserving_toEuclideanSpaceIoc_volume.map_eq] at h
  rw [← h]
  exact eLpNorm_restrict_eq_of_support_subset hfm fun v hv ↦ by_contra fun h ↦ hv (hf v h)

/-- **Fourier coefficients of a function supported in the unit cube.** If `f` vanishes outside the
half-open unit cube `(0, 1]ᵈ`, the Fourier coefficients of its restriction to the
representatives `UnitAddTorus.toEuclideanSpaceIoc`, read on the torus, are the values of the
Fourier transform `𝓕 f` at the lattice points. -/
theorem mFourierCoeff_comp_toEuclideanSpaceIoc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : EuclideanSpace ℝ d → E}
    (hf : ∀ v, v ∉ {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Ioc (0 : ℝ) 1} → f v = 0)
    (n : d → ℤ) :
    mFourierCoeff (fun t ↦ f (toEuclideanSpaceIoc t)) n = 𝓕 f (latticePoint n) := by
  have hpt (t : UnitAddTorus d) : mFourier (-n) t • f (toEuclideanSpaceIoc t) =
      𝐞 (-⟪toEuclideanSpaceIoc t, latticePoint n⟫) • f (toEuclideanSpaceIoc t) := by
    have hm := mFourier_proj (-n) (toEuclideanSpaceIoc t)
    rw [proj_toEuclideanSpaceIoc, latticePoint_neg, inner_neg_right] at hm
    rw [hm, Circle.smul_def]
  rw [mFourierCoeff_eq_integral_volume]
  simp_rw [hpt]
  rw [integral_comp_toEuclideanSpaceIoc (f := fun v ↦ 𝐞 (-⟪v, latticePoint n⟫) • f v)
    fun v hv ↦ by simp [hf v hv], Real.fourier_eq]

/-- If `f` vanishes outside the closed ball of radius `R ≥ 0`, then `y ↦ f (c • y - a)` vanishes
outside the half-open unit cube `(0, 1]ᵈ`, for `c = 2 R + 2` and `a = (R + 1, …, R + 1)`. -/
theorem forall_notMem_cube_comp_smul_sub {Y : Type*} [Zero Y] {f : EuclideanSpace ℝ d → Y} {R : ℝ}
    (hR : 0 ≤ R) (hsupp : ∀ v, R < ‖v‖ → f v = 0) :
    ∀ v, v ∉ {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Ioc (0 : ℝ) 1} →
      f ((2 * R + 2) • v - WithLp.toLp 2 fun _ ↦ R + 1) = 0 := by
  intro v hv
  simp only [mem_ofPred_eq, not_forall] at hv
  obtain ⟨i, hi⟩ := hv
  -- The `i`-th coordinate `(2 R + 2) vᵢ - (R + 1)` alone has modulus larger than `R`.
  refine hsupp _ (lt_of_lt_of_le ?_ (PiLp.norm_apply_le _ i))
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, mem_Ioc,
    not_and_or, not_lt, not_le] at hi ⊢
  rcases hi with hi | hi
  · rw [abs_of_neg (by nlinarith)]
    nlinarith
  · rw [abs_of_pos (by nlinarith)]
    nlinarith

end Cube

end TauCeti.UnitAddTorus
