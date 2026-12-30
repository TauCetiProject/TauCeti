/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Cayley
public import TauCeti.MeasureTheory.Measure.Haar.Matrix.SkewAdjoint
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
import TauCeti.MeasureTheory.Measure.Haar.ZeroLocus
import TauCeti.LinearAlgebra.Matrix.Determinant.Pencil
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# The Cayley measure is a Haar measure on the unitary group of a Hermitian form

Let `A` be an invertible Hermitian complex matrix of size `n`, for instance a Hermitian involution
`J = diag(±1)`, and `U(A) = Matrix.unitaryGroupOf A` the group of matrices `g` with `gᴴ A g = A`,
such as `U(p, q)`. The Cayley chart `φ(S) = (1 + A⁻¹ S / 2) (1 - A⁻¹ S / 2)⁻¹`
(`Matrix.unitaryGroupOf.cayleyChart`) parametrizes the elements `g` of `U(A)` with `1 + g`
invertible by the skew-Hermitian matrices `S` with `D(S) = 1 - A⁻¹ S / 2` invertible. Given a
measure `μ` on the skew-Hermitian matrices, the **Cayley measure** `μ^c` on `U(A)`
(`Matrix.unitaryGroupOf.cayleyMeasure`) is the image under `φ` of the measure of density
`|det D(S)|^(-2 n)` (`Matrix.unitaryGroupOf.cayleyDensity`) with respect to `μ`. When `μ` is an
additive Haar measure, `μ^c` is a left and right Haar measure on `U(A)`. For
`A = J = diag(±1)`, taking for `μ` the Lebesgue measure in the coordinates `Im S_aa`, `Re S_ab`,
`Im S_ab` (`a < b`) divided by the volume `∏_{1 ≤ i ≤ n} 2 π^i / (i - 1)!` of `U(n)` gives the
compact-dual normalization of Haar measure on `U(p, q)`, whose density at the identity in Cayley
coordinates does not depend on the signature.

The density is the determinant of the logarithmic derivative `S ↦ φ(S)ᴴ A dφ_S` of the chart
(`Matrix.unitaryGroupOf.det_codRestrict_mulLeft_comp_fderiv_cayleyChart`). This pull-back of the
Maurer–Cartan form is invariant under left multiplication by `a ∈ U(A)`, so the transition map
`τ = φ⁻¹ ∘ (a ·) ∘ φ` has Jacobian `|det dτ_S| = |det D(S)|^(-2 n) / |det D(τ(S))|^(-2 n)`, and
the change of variables formula gives left invariance. The total map `τ` represents the chart
transition on `transitionSource a`, where `S ∈ cayleyChartSource A` and `1 + a φ(S)` is invertible.
Within `cayleyChartSource A`, the excluded points are precisely the zeros of the polynomial
`S ↦ det ((1 + a) + (a - 1) A⁻¹ S / 2)`, which does not vanish identically, so they form a null
set (`MeasureTheory.Measure.addHaar_setOf_det_add_eq_zero`). In Cayley coordinates inversion is
`S ↦ -S`, which preserves the density, so `μ^c` is invariant under inversion and hence right
invariant. A compact neighbourhood of the identity inside the image of the chart has positive
finite measure, so `μ^c` is a Haar measure.

Derivatives are taken for the Frobenius norm on matrices, whose topology is the topology of
entries; measures and statements use the topology of entries.

## Main definitions

* `Matrix.unitaryGroupOf.cayleyDensity A S`: the density `|det (1 - A⁻¹ S / 2)|^(-2 n)`.
* `Matrix.unitaryGroupOf.cayleyMeasure A μ`: the Cayley measure on `U(A)`.

## Main results

* `Matrix.unitaryGroupOf.measurableEmbedding_cayleyChartUnitary`: the chart embeds measurably.
* `Matrix.unitaryGroupOf.ofReal_abs_det_eq_abs_det_fderiv_mul_cayleyDensity`: chart Jacobians.
* `Matrix.unitaryGroupOf.lintegral_cayleyMeasure`: integrals for the Cayley measure in Cayley
  coordinates, for functions that need not be measurable.
* `Matrix.unitaryGroupOf.setLIntegral_cayleyMeasure`: set integrals over open sets of matrices in
  Cayley coordinates.
* `Matrix.unitaryGroupOf.ae_isUnit_one_add_cayleyMeasure`: the Cayley measure lives on the image
  of the chart, the `g` with `1 + g` invertible.
* `Matrix.unitaryGroupOf.isMulLeftInvariant_cayleyMeasure`,
  `Matrix.unitaryGroupOf.isInvInvariant_cayleyMeasure`,
  `Matrix.unitaryGroupOf.isMulRightInvariant_cayleyMeasure`: for an additive Haar measure `μ`, the
  Cayley measure is invariant under left multiplication, inversion and right multiplication;
  invariance under inversion only needs `μ` to be invariant under negation.
* `Matrix.unitaryGroupOf.isHaarMeasure_cayleyMeasure`: it is a Haar measure.
* `Matrix.unitaryGroupOf.integrable_cayleyMeasure_of_continuous`: on a compact unitary group,
  continuous functions are integrable for it.

## Provenance

The measure and its invariance correspond to `New.haarU`, `New.lintegral_eq_cayleyChart` and
`New.measurePreserving_haarU` (file `src/Lib/DiscreteSeries/Haar/CayleyChart.lean`) in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), for a Hermitian
involution and the normalized Lebesgue measure; there the Jacobian of a translation is computed
through a congruence of skew-Hermitian matrices, and the points outside a chart are moved into it
by rotating with a generic scalar. Here the measure is built from any additive Haar measure on the
skew-Hermitian matrices and for every invertible Hermitian `A`, the Jacobian comes from the
invariance of the logarithmic derivative, the points of `cayleyChartSource A` excluded from the
translated chart are a polynomial zero set within that source, and right invariance is deduced
from invariance under inversion.

The Jacobian lemma adapts `New.differentiableAt_cayleyChartInv_mul` and part of
`New.cayleyChart_jacobian` (same file, at `72fead1`), stated there for maps rotated by a scalar;
`lintegral_cayleyMeasure` extends `New.lintegral_eq_cayleyChart` to all `F`.

## References

* H. Weyl, *The Classical Groups*, Princeton University Press, 1939, Chapter II, §10.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Birkhäuser, 2002, §VIII.2.
-/

public section

open MeasureTheory Complex TauCeti Set Filter Topology
open scoped ENNReal

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace unitaryGroupOf

variable {A : Matrix n n ℂ} {S : skewAdjoint.submodule ℝ (Matrix n n ℂ)}

/-- The Cayley chart with values in the unitary group is measurable. -/
theorem measurable_cayleyChartUnitary [MeasurableSpace (unitaryGroupOf A)]
    [BorelSpace (unitaryGroupOf A)] (hA : A.IsHermitian) :
    Measurable (cayleyChartUnitary A) := by
  classical
  have h : cayleyChartUnitary A = (cayleyChartSource A).piecewise (cayleyChartUnitary A) 1 := by
    ext1 S
    by_cases hS : S ∈ cayleyChartSource A
    · simp [hS]
    · simp [hS]
  rw [h]
  exact (continuousOn_cayleyChartUnitary hA).measurable_piecewise continuousOn_const
    isOpen_cayleyChartSource.measurableSet

/-- The Cayley chart on its source is a measurable embedding into the unitary group. -/
theorem measurableEmbedding_cayleyChartUnitary [MeasurableSpace (unitaryGroupOf A)]
    [BorelSpace (unitaryGroupOf A)] (hA : A.IsHermitian) (hA' : IsUnit A) :
    MeasurableEmbedding fun S : cayleyChartSource A ↦ cayleyChartUnitary A S := by
  have hW : IsOpen {g : unitaryGroupOf A | IsUnit (1 + ((g : GL n ℂ) : Matrix n n ℂ))} :=
    IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range.preimage (by fun_prop)
  convert (MeasurableEmbedding.subtypeVal hW.measurableSet).comp
    (cayleyChartHomeomorph hA hA').measurableEmbedding with S
  exact (coe_cayleyChartHomeomorph_apply hA hA' S).symm

/-- The **Cayley density** `|det (1 - A⁻¹ S / 2)|^(-2 n)` of the skew-Hermitian `S`, where
`n` is the size of the matrices. For an invertible Hermitian `A` and `S` in the source of the
chart, it is the determinant of the logarithmic derivative of the Cayley chart
(`Matrix.unitaryGroupOf.det_codRestrict_mulLeft_comp_fderiv_cayleyChart`). It vanishes off the
source of the chart. -/
noncomputable def cayleyDensity (A : Matrix n n ℂ)
    (S : skewAdjoint.submodule ℝ (Matrix n n ℂ)) : ℝ≥0∞ :=
  ENNReal.ofReal (normSq (1 - (2 : ℂ)⁻¹ • (A⁻¹ * (S : Matrix n n ℂ))).det ^ Fintype.card n)⁻¹

/-- The defining formula of the Cayley density. -/
theorem cayleyDensity_def (A : Matrix n n ℂ) (S : skewAdjoint.submodule ℝ (Matrix n n ℂ)) :
    cayleyDensity A S = ENNReal.ofReal
      (normSq (1 - (2 : ℂ)⁻¹ • (A⁻¹ * (S : Matrix n n ℂ))).det ^ Fintype.card n)⁻¹ :=
  (rfl)

/-- The Cayley density vanishes off the source of the chart. -/
@[simp]
theorem cayleyDensity_of_notMem (hS : S ∉ cayleyChartSource A) : cayleyDensity A S = 0 := by
  have hn : Nonempty n := by
    by_contra h
    have : IsEmpty n := not_nonempty_iff.1 h
    exact hS (mem_cayleyChartSource.2 (isUnit_of_subsingleton _))
  have hdet : (1 - (2 : ℂ)⁻¹ • (A⁻¹ * (S : Matrix n n ℂ))).det = 0 := by
    simpa only [mem_cayleyChartSource_iff_det_ne_zero, not_not] using hS
  simp [cayleyDensity_def, hdet, Fintype.card_ne_zero]

/-- The Cayley density is `1` at the origin of the chart. -/
@[simp]
theorem cayleyDensity_zero (A : Matrix n n ℂ) : cayleyDensity A 0 = 1 := by
  simp [cayleyDensity_def]

/-- For a singular matrix `A`, the density of the Cayley measure is constantly `1`. -/
theorem cayleyDensity_eq_one_of_not_isUnit (hA : ¬ IsUnit A) : cayleyDensity A = 1 :=
  funext fun S ↦ by
    simp [cayleyDensity_def, nonsing_inv_apply_not_isUnit A (mt (isUnit_iff_isUnit_det A).2 hA)]

/-- The Cayley density is positive on the source of the chart. -/
theorem cayleyDensity_pos (hS : S ∈ cayleyChartSource A) : 0 < cayleyDensity A S := by
  simpa [cayleyDensity_def] using normSq_det_pow_pos_of_mem_cayleyChartSource hS

/-- The Cayley density is continuous on the source of the chart. -/
theorem continuousOn_cayleyDensity :
    ContinuousOn (cayleyDensity A) (cayleyChartSource A) := by
  refine ENNReal.continuous_ofReal.comp_continuousOn
    (ContinuousOn.inv₀ ((Continuous.pow (by fun_prop) _).continuousOn) ?_)
  intro S hS
  exact (normSq_det_pow_pos_of_mem_cayleyChartSource hS).ne'

/-- The Cayley density is measurable. -/
theorem measurable_cayleyDensity : Measurable (cayleyDensity A) :=
  ((Continuous.measurable (Continuous.pow (by fun_prop) _)).inv).ennreal_ofReal

/-- The Cayley density is invariant under `S ↦ -S`. -/
@[simp]
theorem cayleyDensity_neg (hA : A.IsHermitian) (S : skewAdjoint.submodule ℝ (Matrix n n ℂ)) :
    cayleyDensity A (-S) = cayleyDensity A S := by
  rw [cayleyDensity_def, cayleyDensity_def, det_one_sub_smul_inv_mul_neg hA, Complex.star_def,
    normSq_conj]

open scoped Matrix.Norms.Frobenius in
/-- **The Jacobian in rotated chart coordinates.** For `Φ` with derivative `dΦ` at `S` (Frobenius
norm), `a ∈ U(A)` with `1 + a Φ(S)` invertible, `Ψ(q) = φ⁻¹(a Φ(q))` and `L : v ↦ Φ(S)ᴴ A dΦ(v)`,
`|det L| = |det dΨ_S| · |det (1 - A⁻¹ Ψ(S) / 2)|^(-2 n)`. -/
theorem ofReal_abs_det_eq_abs_det_fderiv_mul_cayleyDensity (hA : A.IsHermitian)
    (hA' : IsUnit A) {Φ : skewAdjoint.submodule ℝ (Matrix n n ℂ) → unitaryGroupOf A}
    {dΦ : skewAdjoint.submodule ℝ (Matrix n n ℂ) →L[ℝ] Matrix n n ℂ}
    (hd : HasFDerivAt (fun q ↦ ((Φ q : GL n ℂ) : Matrix n n ℂ)) dΦ S) (a : unitaryGroupOf A)
    (ha : IsUnit (1 + (((a * Φ S : unitaryGroupOf A) : GL n ℂ) : Matrix n n ℂ)))
    {L : skewAdjoint.submodule ℝ (Matrix n n ℂ) →ₗ[ℝ] skewAdjoint.submodule ℝ (Matrix n n ℂ)}
    (hL : ∀ v, (L v : Matrix n n ℂ) = star ((Φ S : GL n ℂ) : Matrix n n ℂ) * A * dΦ v) :
    ENNReal.ofReal |LinearMap.det L| = ENNReal.ofReal |(fderiv ℝ (fun q ↦ cayleyChartInv A
      (((a * Φ q : unitaryGroupOf A) : GL n ℂ) : Matrix n n ℂ)) S).det| *
      cayleyDensity A
        (cayleyChartInv A (((a * Φ S : unitaryGroupOf A) : GL n ℂ) : Matrix n n ℂ)) := by
  set Ψ : skewAdjoint.submodule ℝ (Matrix n n ℂ) → skewAdjoint.submodule ℝ (Matrix n n ℂ) :=
    fun q ↦ cayleyChartInv A (((a * Φ q : unitaryGroupOf A) : GL n ℂ) : Matrix n n ℂ)
  have hsrc : IsUnit (1 - (2 : ℂ)⁻¹ • (A⁻¹ * (Ψ S : Matrix n n ℂ))) :=
    mem_cayleyChartSource.1 (cayleyChartInv_mem_cayleyChartSource hA _ ha)
  have haΦ : HasFDerivAt (fun q ↦ (((a * Φ q : unitaryGroupOf A) : GL n ℂ) : Matrix n n ℂ))
      ((((a : unitaryGroupOf A) : GL n ℂ) : Matrix n n ℂ) • dΦ) S := hd.const_mul _
  -- Near `S`, `φ ∘ Ψ = a Φ`; differentiating gives `dφ_{Ψ(S)} ∘ dΨ_S = a dΦ`.
  have hnhds : ∀ᶠ q in 𝓝 S, (((a * Φ q : unitaryGroupOf A) : GL n ℂ) : Matrix n n ℂ) =
      cayleyChart A (Ψ q) :=
    mem_of_superset ((continuousAt_const.add haΦ.continuousAt).preimage_mem_nhds
      (Units.isOpen.mem_nhds ha)) fun q hq ↦ (cayleyChart_cayleyChartInv hA hA' _ hq).symm
  have hD := DFunLike.congr_fun (((differentiableAt_cayleyChart hsrc).hasFDerivAt.comp S
    ((differentiableAt_cayleyChartInv ha).comp S haΦ.differentiableAt).hasFDerivAt).unique
    (haΦ.congr_of_eventuallyEq (hnhds.mono fun _ h ↦ h.symm)))
  -- As `a ∈ U(A)`, `L` is the logarithmic derivative of the chart at `Ψ(S)` composed with `dΨ_S`.
  have hjac : L = LinearMap.codRestrict _
      (LinearMap.mulLeft ℝ (star (cayleyChart A (Ψ S)) * A) ∘ₗ
        (fderiv ℝ (cayleyChart A) (Ψ S) :
          skewAdjoint.submodule ℝ (Matrix n n ℂ) →ₗ[ℝ] Matrix n n ℂ))
      (star_cayleyChart_mul_mul_fderiv_cayleyChart_mem hA hA' hsrc) ∘ₗ
      (fderiv ℝ Ψ S : skewAdjoint.submodule ℝ (Matrix n n ℂ) →ₗ[ℝ] _) := by
    refine LinearMap.ext fun v ↦ Subtype.ext ?_
    -- The composites mix Frobenius and default matrix instances, so the `_apply` lemmas of the
    -- linear maps do not fire; the goal and `hD v` are restated by unfolding.
    change (L v : Matrix n n ℂ) = star (cayleyChart A (Ψ S)) * A *
      fderiv ℝ (cayleyChart A) (Ψ S) (fderiv ℝ Ψ S v)
    have hD' : fderiv ℝ (cayleyChart A) (Ψ S) (fderiv ℝ Ψ S v) =
        ((a : GL n ℂ) : Matrix n n ℂ) * dΦ v := hD v
    rw [hL v, hD', (cayleyChart_cayleyChartInv hA hA' _ ha : cayleyChart A (Ψ S) = _),
      Subgroup.coe_mul, Units.val_mul, star_mul]
    calc _ = star ((Φ S : GL n ℂ) : Matrix n n ℂ) * (star ((a : GL n ℂ) : Matrix n n ℂ) * A *
          ((a : GL n ℂ) : Matrix n n ℂ)) * dΦ v := by rw [mem_unitaryGroupOf_iff.1 a.property]
      _ = _ := by simp only [Matrix.mul_assoc]
  have h := inv_pos.2 (normSq_det_pow_pos_of_mem_cayleyChartSource
    (mem_cayleyChartSource.2 hsrc))
  rw [hjac, LinearMap.det_comp, det_codRestrict_mulLeft_comp_fderiv_cayleyChart hA hA' hsrc]
  simp only [abs_mul, abs_of_pos h, ENNReal.ofReal_mul h.le, cayleyDensity_def,
    ContinuousLinearMap.det]
  exact mul_comm _ _

section Transition

variable (hA : A.IsHermitian) (hA' : IsUnit A) (a : unitaryGroupOf A)
include hA hA'

/-- The points of the source of the Cayley chart whose image stays in the image of the chart after
left multiplication by `a`. -/
private def transitionSource (a : unitaryGroupOf A) :
    Set (skewAdjoint.submodule ℝ (Matrix n n ℂ)) :=
  {S | S ∈ cayleyChartSource A ∧ IsUnit (1 + ((a : GL n ℂ) : Matrix n n ℂ) * cayleyChart A S)}

omit hA hA' in
private theorem isOpen_transitionSource : IsOpen (transitionSource a) := by
  exact ContinuousOn.isOpen_inter_preimage
    (continuousOn_const.add (continuousOn_const.mul continuousOn_cayleyChart))
    isOpen_cayleyChartSource IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range

omit hA' in
/-- On `transitionSource a`, the product `a φ(S)` lies in the image of the chart. -/
private theorem isUnit_one_add_mul_cayleyChartUnitary {S} (hS : S ∈ transitionSource a) :
    IsUnit (1 + (((a * cayleyChartUnitary A S : unitaryGroupOf A) : GL n ℂ) : Matrix n n ℂ)) := by
  simpa [coe_cayleyChartUnitary hA hS.1] using hS.2

omit hA hA' in
/-- The **transition map** `S ↦ φ⁻¹(a φ(S))` of the Cayley chart `φ` under left multiplication
by `a`. -/
private noncomputable def cayleyTransition (a : unitaryGroupOf A)
    (S : skewAdjoint.submodule ℝ (Matrix n n ℂ)) : skewAdjoint.submodule ℝ (Matrix n n ℂ) :=
  cayleyChartInv A (((a * cayleyChartUnitary A S : unitaryGroupOf A) : GL n ℂ) : Matrix n n ℂ)

omit hA' in
private theorem cayleyTransition_mem {S} (hS : S ∈ transitionSource a) :
    cayleyTransition a S ∈ cayleyChartSource A :=
  cayleyChartInv_mem_cayleyChartSource hA _ (isUnit_one_add_mul_cayleyChartUnitary hA a hS)

private theorem cayleyChartUnitary_cayleyTransition {S} (hS : S ∈ transitionSource a) :
    cayleyChartUnitary A (cayleyTransition a S) = a * cayleyChartUnitary A S :=
  cayleyChartUnitary_cayleyChartInv hA hA' _ (isUnit_one_add_mul_cayleyChartUnitary hA a hS)

/-- The transition map is injective on `transitionSource a`. -/
private theorem injOn_cayleyTransition : InjOn (cayleyTransition a) (transitionSource a) :=
  fun S hS S' hS' h ↦ by
    have := congrArg (cayleyChartUnitary A) h
    rw [cayleyChartUnitary_cayleyTransition hA hA' a hS,
      cayleyChartUnitary_cayleyTransition hA hA' a hS', mul_right_inj] at this
    exact injOn_cayleyChartUnitary hA hA' hS.1 hS'.1 this

/-- The image of `transitionSource a` under the transition map contains `transitionSource a⁻¹`:
`τ_a (τ_{a⁻¹} S) = S` there. -/
private theorem transitionSource_inv_subset_image :
    transitionSource a⁻¹ ⊆ cayleyTransition a '' transitionSource a := by
  intro S' hS'
  have hT := cayleyTransition_mem hA a⁻¹ hS'
  have hfT := cayleyChartUnitary_cayleyTransition hA hA' a⁻¹ hS'
  have hT' : cayleyTransition a⁻¹ S' ∈ transitionSource a := by
    refine ⟨hT, ?_⟩
    have h := isUnit_one_add_cayleyChart A S'
    rwa [← coe_cayleyChartUnitary hA hS'.1, ← mul_inv_cancel_left a (cayleyChartUnitary A S'),
      ← hfT, Subgroup.coe_mul, Units.val_mul, coe_cayleyChartUnitary hA hT] at h
  refine ⟨_, hT', ?_⟩
  apply injOn_cayleyChartUnitary hA hA' (cayleyTransition_mem hA a hT') hS'.1
  rw [cayleyChartUnitary_cayleyTransition hA hA' a hT', hfT, mul_inv_cancel_left]

omit hA' in
open scoped Matrix.Norms.Frobenius in
/-- On the source of the chart, the chart with values in `U(A)` has the derivative of the chart. -/
private theorem hasFDerivAt_cayleyChartUnitary {S} (hS : S ∈ cayleyChartSource A) :
    HasFDerivAt (fun S ↦ ((cayleyChartUnitary A S : GL n ℂ) : Matrix n n ℂ))
      (fderiv ℝ (cayleyChart A) S) S :=
  (differentiableAt_cayleyChart (mem_cayleyChartSource.1 hS)).hasFDerivAt.congr_of_eventuallyEq
    (eventually_of_mem (isOpen_cayleyChartSource.mem_nhds hS) fun _ ↦ coe_cayleyChartUnitary hA)

omit hA' in
open scoped Matrix.Norms.Frobenius in
private theorem differentiableAt_cayleyTransition {S} (hS : S ∈ transitionSource a) :
    DifferentiableAt ℝ (cayleyTransition a) S :=
  (differentiableAt_cayleyChartInv (isUnit_one_add_mul_cayleyChartUnitary hA a hS)).comp S
    ((hasFDerivAt_cayleyChartUnitary hA hS.1).const_mul _).differentiableAt

open scoped Matrix.Norms.Frobenius in
/-- The Cayley density transforms under the transition map by its Jacobian. -/
private theorem ofReal_abs_det_mul_cayleyDensity {S} (hS : S ∈ transitionSource a) :
    ENNReal.ofReal |(fderiv ℝ (cayleyTransition a) S).det| *
      cayleyDensity A (cayleyTransition a S) = cayleyDensity A S := by
  conv_rhs => rw [cayleyDensity_def, ← abs_of_pos (inv_pos.2
    (normSq_det_pow_pos_of_mem_cayleyChartSource hS.1)),
    ← det_codRestrict_mulLeft_comp_fderiv_cayleyChart hA hA' (mem_cayleyChartSource.1 hS.1)]
  exact Eq.symm (ofReal_abs_det_eq_abs_det_fderiv_mul_cayleyDensity hA hA'
    (hasFDerivAt_cayleyChartUnitary hA hS.1) a (isUnit_one_add_mul_cayleyChartUnitary hA a hS)
    -- `rfl`: the mixed Frobenius and default matrix instances block the maps' `_apply` lemmas.
    fun v ↦ by rw [coe_cayleyChartUnitary hA hS.1]; rfl)

end Transition

/-- The **Cayley measure** on the unitary group of `A` attached to a measure `μ` on the
skew-Hermitian matrices: the image under the Cayley chart of the measure of density
`|det (1 - A⁻¹ S / 2)|^(-2 n)` with respect to `μ`. For an invertible Hermitian `A` and an additive
Haar measure `μ` it is a left and right Haar measure on the unitary group of `A`
(`Matrix.unitaryGroupOf.isHaarMeasure_cayleyMeasure`). -/
noncomputable def cayleyMeasure (A : Matrix n n ℂ) [MeasurableSpace (unitaryGroupOf A)]
    (μ : Measure (skewAdjoint.submodule ℝ (Matrix n n ℂ))) : Measure (unitaryGroupOf A) :=
  (μ.withDensity (cayleyDensity A)).map (cayleyChartUnitary A)

variable {A : Matrix n n ℂ} (μ : Measure (skewAdjoint.submodule ℝ (Matrix n n ℂ)))
  [MeasurableSpace (unitaryGroupOf A)] [BorelSpace (unitaryGroupOf A)]

omit [BorelSpace (unitaryGroupOf A)] in
/-- The defining formula of the Cayley measure. -/
theorem cayleyMeasure_def :
    cayleyMeasure A μ = (μ.withDensity (cayleyDensity A)).map (cayleyChartUnitary A) :=
  (rfl)

omit [BorelSpace (unitaryGroupOf A)] in
/-- For a singular matrix `A`, the Cayley measure `cayleyMeasure A μ` is the pushforward of `μ`
along the constant map to `1`. -/
theorem cayleyMeasure_eq_of_not_isUnit (hA : ¬ IsUnit A) :
    cayleyMeasure A μ = μ.map (fun _ ↦ (1 : unitaryGroupOf A)) := by
  simp [cayleyMeasure_def, funext (cayleyChartUnitary_eq_one_of_not_isUnit hA),
    cayleyDensity_eq_one_of_not_isUnit hA]

/-- **Integrals for the Cayley measure** in Cayley coordinates:
`∫ F dμ^c = ∫ |det (1 - A⁻¹ S / 2)|^(-2 n) F (φ(S)) dμ(S)`, for every `F`, measurable or not. -/
theorem lintegral_cayleyMeasure (hA : A.IsHermitian) (F : unitaryGroupOf A → ℝ≥0∞) :
    ∫⁻ g, F g ∂cayleyMeasure A μ = ∫⁻ S, cayleyDensity A S * F (cayleyChartUnitary A S) ∂μ := by
  by_cases hA' : IsUnit A
  swap
  · rw [cayleyMeasure_eq_of_not_isUnit μ hA']
    simp [cayleyDensity_eq_one_of_not_isUnit hA', cayleyChartUnitary_eq_one_of_not_isUnit hA',
      Measure.map_const, lintegral_dirac, mul_comm]
  set ν := μ.withDensity (cayleyDensity A)
  have hs := (isOpen_cayleyChartSource (A := A)).measurableSet
  -- `ν` lives on the source of the chart, off which the density vanishes.
  have hν : (ν.comap Subtype.val).map (Subtype.val : cayleyChartSource A → _) = ν := by
    rw [map_comap_subtypeVal hs, Measure.restrict_eq_self_of_ae_mem]
    exact (ae_withDensity_iff measurable_cayleyDensity).2 (ae_of_all _ fun S hS ↦
      by_contra fun h ↦ hS (cayleyDensity_of_notMem h))
  have hc : cayleyMeasure A μ = (ν.comap Subtype.val).map
      (cayleyChartUnitary A ∘ (Subtype.val : cayleyChartSource A → _)) := by
    rw [cayleyMeasure_def, ← Measure.map_map (measurable_cayleyChartUnitary hA)
      measurable_subtypeVal, hν]
  calc ∫⁻ g, F g ∂cayleyMeasure A μ
      = ∫⁻ S : cayleyChartSource A, F (cayleyChartUnitary A S) ∂ν.comap Subtype.val := by
        rw [hc]; exact (measurableEmbedding_cayleyChartUnitary hA hA').lintegral_map F
    _ = ∫⁻ S, F (cayleyChartUnitary A S) ∂ν := by
        conv_rhs => rw [← hν]
        exact ((MeasurableEmbedding.subtypeVal hs).lintegral_map
          fun S ↦ F (cayleyChartUnitary A S)).symm
    _ = _ := lintegral_withDensity_eq_lintegral_mul_non_measurable _ measurable_cayleyDensity
        (ae_of_all _ fun _ ↦ by simp [cayleyDensity_def]) _

/-- **Set integrals for the Cayley measure** in Cayley coordinates: for an open set `V` of
matrices, `∫_{g ∈ V} f(g) dμ^c = ∫_{S ∈ φ⁻¹(V)} |det (1 - A⁻¹ S / 2)|^(-2 n) f (φ(S)) dμ(S)`, the
right side over the source of the Cayley chart `φ`, for every `f`, measurable or not. -/
theorem setLIntegral_cayleyMeasure (hA : A.IsHermitian) {V : Set (Matrix n n ℂ)} (hV : IsOpen V)
    (f : Matrix n n ℂ → ℝ≥0∞) :
    ∫⁻ g in {g : unitaryGroupOf A | ((g : GL n ℂ) : Matrix n n ℂ) ∈ V},
        f ((g : GL n ℂ) : Matrix n n ℂ) ∂cayleyMeasure A μ =
      ∫⁻ S in cayleyChartSource A ∩ cayleyChart A ⁻¹' V,
        cayleyDensity A S * f (cayleyChart A S) ∂μ := by
  have hU : MeasurableSet {g : unitaryGroupOf A | ((g : GL n ℂ) : Matrix n n ℂ) ∈ V} :=
    (hV.preimage (Units.continuous_val.comp continuous_subtypeVal)).measurableSet
  have hP : IsOpen (cayleyChartSource A ∩ cayleyChart A ⁻¹' V) :=
    continuousOn_cayleyChart.isOpen_inter_preimage isOpen_cayleyChartSource hV
  rw [← lintegral_indicator hU, lintegral_cayleyMeasure μ hA,
    ← lintegral_indicator hP.measurableSet]
  refine lintegral_congr fun S ↦ ?_
  by_cases hS : S ∈ cayleyChartSource A
  · have hc := coe_cayleyChartUnitary hA hS
    have hmem : cayleyChartUnitary A S ∈
        {g : unitaryGroupOf A | ((g : GL n ℂ) : Matrix n n ℂ) ∈ V} ↔ cayleyChart A S ∈ V := by
      rw [mem_ofPred_eq, hc]
    by_cases hy : cayleyChart A S ∈ V
    · rw [indicator_of_mem (mem_inter hS hy), indicator_of_mem (hmem.2 hy), hc]
    · rw [indicator_of_notMem fun h : S ∈ cayleyChartSource A ∩ cayleyChart A ⁻¹' V ↦ hy h.2,
        indicator_of_notMem (mt hmem.1 hy), mul_zero]
  · rw [cayleyDensity_of_notMem hS, zero_mul,
      indicator_of_notMem fun h : S ∈ cayleyChartSource A ∩ cayleyChart A ⁻¹' V ↦ hS h.1]

/-- **The Cayley measure lives on the image of the chart**: almost every `g` for the Cayley measure
has `1 + g` invertible. -/
theorem ae_isUnit_one_add_cayleyMeasure (hA : A.IsHermitian) :
    ∀ᵐ g : unitaryGroupOf A ∂cayleyMeasure A μ, IsUnit (1 + ((g : GL n ℂ) : Matrix n n ℂ)) := by
  have hopen : IsOpen {g : unitaryGroupOf A | IsUnit (1 + ((g : GL n ℂ) : Matrix n n ℂ))} :=
    IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range.preimage
      (continuous_const.add continuous_val)
  rw [cayleyMeasure_def, ae_map_iff (measurable_cayleyChartUnitary hA).aemeasurable
    hopen.measurableSet]
  refine ae_of_all _ fun S ↦ ?_
  by_cases hS : S ∈ cayleyChartSource A
  · rw [coe_cayleyChartUnitary hA hS]
    exact isUnit_one_add_cayleyChart A S
  · rw [cayleyChartUnitary_of_notMem hS, OneMemClass.coe_one, Units.val_one]
    simpa using isUnit_one_add_cayleyChart A 0

section Neg

variable [μ.IsNegInvariant]

/-- Inversion invariance of integrals for the Cayley measure: `∫ F(g⁻¹) dμ^c = ∫ F dμ^c`.
In Cayley coordinates inversion is `S ↦ -S`, which preserves the density and, since `μ` is
invariant under negation, also `μ`. -/
private theorem lintegral_inv_cayleyMeasure (hA : A.IsHermitian)
    (F : unitaryGroupOf A → ℝ≥0∞) :
    ∫⁻ g, F g⁻¹ ∂cayleyMeasure A μ = ∫⁻ g, F g ∂cayleyMeasure A μ := by
  rw [lintegral_cayleyMeasure μ hA fun g ↦ F g⁻¹, lintegral_cayleyMeasure μ hA F,
    ← lintegral_neg_eq_self (μ := μ) (fun S ↦ cayleyDensity A S * F (cayleyChartUnitary A S))]
  simp only [cayleyDensity_neg hA, cayleyChartUnitary_neg hA]

/-- **The Cayley measure is invariant under inversion.** This holds for every measure `μ` invariant
under negation, in particular for every additive Haar measure. -/
theorem isInvInvariant_cayleyMeasure (hA : A.IsHermitian) :
    (cayleyMeasure A μ).IsInvInvariant :=
  ⟨Measure.ext_of_lintegral _ fun F hF ↦ by
    rw [Measure.inv, lintegral_map hF measurable_inv, lintegral_inv_cayleyMeasure μ hA F]⟩

end Neg

section Invariance

variable [μ.IsAddHaarMeasure]

omit [MeasurableSpace (unitaryGroupOf A)] [BorelSpace (unitaryGroupOf A)] in
/-- For an invertible matrix `a`, the set of points `S` of the source of the chart at which
`1 + a φ(S)` is singular is null. It is contained in the zero set of
`S ↦ det ((1 + a) + (a - 1) A⁻¹ S / 2)`, which does not vanish at `S = i s A` for all but finitely
many real `s`. -/
private theorem measure_setOf_not_isUnit_one_add_mul_cayleyChart (hA : A.IsHermitian)
    (hA' : IsUnit A) (a : GL n ℂ) :
    μ {S | S ∈ cayleyChartSource A ∧ ¬IsUnit (1 + (a : Matrix n n ℂ) * cayleyChart A S)} = 0 := by
  have hd : IsUnit A.det := (isUnit_iff_isUnit_det A).1 hA'
  let L : skewAdjoint.submodule ℝ (Matrix n n ℂ) →ₗ[ℝ] Matrix n n ℂ :=
    LinearMap.mulLeft ℝ ((2 : ℂ)⁻¹ • (((a : Matrix n n ℂ) - 1) * A⁻¹)) ∘ₗ
      (skewAdjoint.submodule ℝ (Matrix n n ℂ)).subtype
  have hL (S : skewAdjoint.submodule ℝ (Matrix n n ℂ)) :
      L S = ((a : Matrix n n ℂ) - 1) * ((2 : ℂ)⁻¹ • (A⁻¹ * (S : Matrix n n ℂ))) := by
    simp [L, Matrix.mul_assoc]
  refine measure_mono_null (fun S hS ↦ ?_)
    (Measure.addHaar_setOf_det_add_eq_zero μ (1 + (a : Matrix n n ℂ)) L ?_)
  · -- `(1 + a φ(S)) (1 - X) = (1 + a) + (a - 1) X` with `X = A⁻¹ S / 2`.
    obtain ⟨hS, hS'⟩ := hS
    have hD := isUnit_iff_ne_zero.2 (mem_cayleyChartSource_iff_det_ne_zero.1 hS)
    have key : (1 + (a : Matrix n n ℂ) * cayleyChart A S) *
        (1 - (2 : ℂ)⁻¹ • (A⁻¹ * (S : Matrix n n ℂ))) = 1 + (a : Matrix n n ℂ) + L S := by
      rw [cayleyChart_eq, hL, add_mul, one_mul, Matrix.mul_assoc, Matrix.mul_assoc,
        nonsing_inv_mul _ hD, Matrix.mul_one]
      generalize (2 : ℂ)⁻¹ • (A⁻¹ * (S : Matrix n n ℂ)) = X
      noncomm_ring
    have h0 : (1 + (a : Matrix n n ℂ) * cayleyChart A S).det = 0 := by
      rwa [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hS'
    simp only [mem_ofPred_eq, ← key, det_mul, h0, zero_mul]
  · -- `S = i s A` gives `(1 + a) + (a - 1) X = (1 - i s / 2) + (1 + i s / 2) a`.
    have hfinite := finite_setOf_det_smul_add_eq_zero
      ((a : Matrix n n ℂ) - 1) (1 + (a : Matrix n n ℂ)) ⟨-1, by
        have h : (-1 : ℂ) • ((a : Matrix n n ℂ) - 1) + (1 + (a : Matrix n n ℂ)) =
            (2 : ℂ) • (1 : Matrix n n ℂ) := by module
        rw [h, det_smul, det_one, mul_one]
        exact pow_ne_zero _ (by norm_num)⟩
    obtain ⟨s, -, hs⟩ := Set.infinite_univ.exists_notMem_finite
      (hfinite.preimage
        (f := fun s : ℝ ↦ I * s / 2) (fun x _ y _ h ↦ by simpa using h))
    simp only [mem_preimage, mem_ofPred_eq] at hs
    have hmem : (I * s) • A ∈ skewAdjoint.submodule ℝ (Matrix n n ℂ) := by
      -- Membership in the submodule of skew-Hermitian matrices is membership in `skewAdjoint`.
      change (I * s) • A ∈ skewAdjoint (Matrix n n ℂ)
      rw [skewAdjoint.mem_iff, star_smul, star_eq_conjTranspose A, hA.eq]
      simp
    refine ⟨⟨_, hmem⟩, ?_⟩
    rw [hL]
    convert hs using 2
    simp only [Matrix.mul_smul, nonsing_inv_mul _ hd, Matrix.mul_one,
      smul_smul]
    module

open scoped Matrix.Norms.Frobenius in
/-- Left invariance of integrals for the Cayley measure. For an invertible Hermitian `A`, an
additive Haar measure `μ` and `a` in the unitary group of `A`,
`∫ F(a g) dμ^c(g) = ∫ F dμ^c`. -/
private theorem lintegral_mul_left_cayleyMeasure (hA : A.IsHermitian) (hA' : IsUnit A)
    (a : unitaryGroupOf A) (F : unitaryGroupOf A → ℝ≥0∞) :
    ∫⁻ g, F (a * g) ∂cayleyMeasure A μ = ∫⁻ g, F g ∂cayleyMeasure A μ := by
  rw [lintegral_cayleyMeasure μ hA fun g ↦ F (a * g), lintegral_cayleyMeasure μ hA F]
  -- The transition map `τ = φ⁻¹ ∘ (a ·) ∘ φ` is a diffeomorphism from `transitionSource a`
  -- onto a set containing `transitionSource a⁻¹`, and both sets have null complements in the
  -- source of the chart, off which the density vanishes.
  have hsupp {G : unitaryGroupOf A → ℝ≥0∞} {T : Set (skewAdjoint.submodule ℝ (Matrix n n ℂ))}
      (b : unitaryGroupOf A) (hT : transitionSource b ⊆ T) :
      ∫⁻ S, cayleyDensity A S * G (cayleyChartUnitary A S) ∂μ =
        ∫⁻ S in T, cayleyDensity A S * G (cayleyChartUnitary A S) ∂μ := by
    rw [← Measure.restrict_congr_set (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2
      (measure_setOf_not_isUnit_one_add_mul_cayleyChart μ hA hA' (b : GL n ℂ))))]
    refine (setLIntegral_eq_of_support_subset fun S hS ↦ ?_).symm
    have hS' : S ∈ cayleyChartSource A := by
      by_contra h
      simp [Function.mem_support, cayleyDensity_of_notMem h] at hS
    by_cases hb : IsUnit (1 + ((b : GL n ℂ) : Matrix n n ℂ) * cayleyChart A S)
    · exact Or.inl (hT ⟨hS', hb⟩)
    · exact Or.inr ⟨hS', hb⟩
  rw [hsupp a⁻¹ (transitionSource_inv_subset_image hA hA' a),
    μ.lintegral_image_eq_lintegral_abs_det_fderiv_mul_skewAdjoint
    (isOpen_transitionSource a).measurableSet
    (fun S hS ↦ (differentiableAt_cayleyTransition hA a hS).hasFDerivAt.hasFDerivWithinAt)
    (injOn_cayleyTransition hA hA' a),
    hsupp (G := fun g ↦ F (a * g)) a subset_rfl]
  refine setLIntegral_congr_fun (isOpen_transitionSource a).measurableSet fun S hS ↦ ?_
  rw [← mul_assoc, ofReal_abs_det_mul_cayleyDensity hA hA' a hS,
    cayleyChartUnitary_cayleyTransition hA hA' a hS]

/-- **The Cayley measure is left invariant.** For an invertible Hermitian `A` and an additive
Haar measure `μ`, the Cayley measure on the unitary group of `A` is invariant under left
multiplication. -/
theorem isMulLeftInvariant_cayleyMeasure (hA : A.IsHermitian) (hA' : IsUnit A) :
    (cayleyMeasure A μ).IsMulLeftInvariant :=
  ⟨fun a ↦ Measure.ext_of_lintegral _ fun F hF ↦ by
    rw [lintegral_map hF (measurable_const_mul a), lintegral_mul_left_cayleyMeasure μ hA hA' a F]⟩

/-- **The Cayley measure is right invariant.** -/
theorem isMulRightInvariant_cayleyMeasure (hA : A.IsHermitian) (hA' : IsUnit A) :
    (cayleyMeasure A μ).IsMulRightInvariant := by
  have := isMulLeftInvariant_cayleyMeasure μ hA hA'
  have := isInvInvariant_cayleyMeasure μ hA
  rw [← Measure.inv_eq_self (cayleyMeasure A μ)]
  infer_instance

/-- **The Cayley measure is a Haar measure.** For an invertible Hermitian `A` and an additive Haar
measure `μ` on the skew-Hermitian matrices, the Cayley measure is a left Haar measure on the
unitary group of `A`; it is also right invariant
(`Matrix.unitaryGroupOf.isMulRightInvariant_cayleyMeasure`). -/
theorem isHaarMeasure_cayleyMeasure (hA : A.IsHermitian) (hA' : IsUnit A) :
    (cayleyMeasure A μ).IsHaarMeasure := by
  have := isMulLeftInvariant_cayleyMeasure μ hA hA'
  obtain ⟨K₀, hK₀, h0, hK₀s⟩ :=
    exists_compact_subset isOpen_cayleyChartSource (zero_mem_cayleyChartSource (A := A))
  have hf := continuousOn_cayleyChartUnitary hA
  have hfm := measurable_cayleyChartUnitary hA
  set K := cayleyChartUnitary A '' K₀
  have hK : IsCompact K := hK₀.image_of_continuousOn (hf.mono hK₀s)
  have hopen := isOpen_image_cayleyChartUnitary hA hA' isOpen_interior (interior_subset.trans hK₀s)
  have h1 : (1 : unitaryGroupOf A) ∈ interior K := by
    refine interior_maximal (image_mono interior_subset) hopen ⟨0, h0, ?_⟩
    exact cayleyChartUnitary_zero A
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hmeas : cayleyMeasure A μ K = ∫⁻ S in cayleyChartUnitary A ⁻¹' K, cayleyDensity A S ∂μ := by
    rw [cayleyMeasure_def, Measure.map_apply hfm hKm, withDensity_apply _ (hfm hKm)]
  refine Measure.isHaarMeasure_of_isCompact_nonempty_interior _ K hK ⟨1, h1⟩ ?_ ?_
  · -- `K` has positive measure: the density is positive on `K₀`, which has positive measure.
    rw [hmeas]
    refine ((setLIntegral_pos_iff measurable_cayleyDensity).2 ?_).ne'
    refine (Measure.measure_pos_of_nonempty_interior μ ⟨0, h0⟩).trans_le
      (measure_mono fun S hS ↦ ?_)
    exact ⟨(cayleyDensity_pos (hK₀s hS)).ne', mem_image_of_mem _ hS⟩
  · -- `K` has finite measure: the points of `φ⁻¹(K)` at which the density is nonzero lie in `K₀`,
    -- on which the density is bounded.
    rw [hmeas]
    refine (lt_of_le_of_lt (b := ∫⁻ S in K₀, cayleyDensity A S ∂μ) ?_ ?_).ne
    · rw [← lintegral_indicator (hfm hKm), ← lintegral_indicator hK₀.isClosed.measurableSet]
      refine lintegral_mono fun S ↦ ?_
      by_cases hS : S ∈ cayleyChartUnitary A ⁻¹' K
      · by_cases hS' : S ∈ cayleyChartSource A
        · rw [indicator_of_mem hS]
          obtain ⟨S₀, hS₀, hS₀'⟩ : cayleyChartUnitary A S ∈ cayleyChartUnitary A '' K₀ := hS
          have : S₀ = S := injOn_cayleyChartUnitary hA hA' (hK₀s hS₀) hS' hS₀'
          rw [indicator_of_mem (this ▸ hS₀)]
        · rw [indicator_of_mem hS, cayleyDensity_of_notMem hS']
          exact bot_le
      · simp [indicator_of_notMem hS]
    · obtain ⟨S₁, -, hmax⟩ := hK₀.exists_isMaxOn ⟨0, interior_subset h0⟩
        (continuousOn_cayleyDensity.mono hK₀s)
      calc ∫⁻ S in K₀, cayleyDensity A S ∂μ ≤ ∫⁻ _ in K₀, cayleyDensity A S₁ ∂μ :=
            setLIntegral_mono measurable_const fun S hS ↦ hmax hS
        _ = cayleyDensity A S₁ * μ K₀ := setLIntegral_const _ _
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK₀.measure_lt_top

/-- **Continuous functions are integrable** for the Cayley measure of a compact unitary group: for
an invertible Hermitian `A` with `U(A)` compact and an additive Haar measure `μ`, every continuous
function on `U(A)` is integrable for the Cayley measure. -/
theorem integrable_cayleyMeasure_of_continuous [CompactSpace (unitaryGroupOf A)]
    (hA : A.IsHermitian) (hA' : IsUnit A) {E : Type*} [NormedAddCommGroup E]
    {f : unitaryGroupOf A → E} (hf : Continuous f) : Integrable f (cayleyMeasure A μ) :=
  have := isHaarMeasure_cayleyMeasure μ hA hA'
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end Invariance

end unitaryGroupOf
end Matrix
