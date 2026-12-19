/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.RingTheory.PowerSeries.HasFPowerSeriesOnBall
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Radius
public import TauCeti.Topology.MetricSpace.Ultra.EBall
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval
import TauCeti.RingTheory.PowerSeries.OpenDisc.Primitive

/-!
# Analytic functions on an open disc

Let `K` be a complete normed field, `a ∈ K` and `r ∈ ℝ≥0∞`. A function on the open disc
`D⁻(a, r) = Metric.eball a r` is *analytic on the disc* when it is given on the whole disc by a
single power series in `z - a` whose radius of convergence is at least `r`. These functions form
the `K`-subalgebra `TauCeti.discAnalytic K a r` of all functions `Metric.eball a r → K`; the radius
`r = ⊤` gives the entire functions.

This is stronger than local analyticity (`AnalyticOnNhd`): over a nonarchimedean field the open
disc is the disjoint union of smaller open discs, so a locally constant function that is not
constant, such as the indicator of a smaller disc, is locally analytic but, by the identity
principle below, not analytic on the disc. Analyticity on the whole disc is the
condition that makes primitives unique up to a single constant, which is what Coleman integration
needs on residue discs.

Over a complete ultrametric field every point `b` of the disc is a centre of it, and the Taylor
translate of the series to `b` converges on the whole disc. Hence the subalgebra does not depend
on the chosen centre, restriction to a smaller disc about an interior point preserves it, and a
function analytic on the disc that vanishes near one point vanishes everywhere. Over a nontrivially
normed field and for `0 < r`, membership is exactly Mathlib's `HasFPowerSeriesOnBall` on the ball
and the series is unique; derivatives of functions analytic on the disc are again analytic on the
disc.

Over a complete field of characteristic zero, a function with a power series on the whole disc and
derivative zero there is constant on the disc, even though an ultrametric disc is totally
disconnected. Since termwise integration does not shrink the radius of convergence, every function
analytic on the disc therefore has a primitive analytic on the disc with any prescribed value at a
chosen base point, and that primitive is unique.

## Main definitions

* `TauCeti.discAnalytic K a r`: the subalgebra of functions on `Metric.eball a r` given by one
  power series in `z - a` of radius at least `r`.
* `TauCeti.discAnalytic.series f`: a power series in `z - a` representing `f`, its coefficient
  sequence at the centre `a`.
* `TauCeti.discAnalytic.seriesAlgHom K a hr`: for `0 < r`, the coefficient map as a `K`-algebra
  homomorphism to `K⟦X⟧`.

## Main results

* `TauCeti.mem_discAnalytic_iff`: the defining property; `TauCeti.evalAt_sub_mem_discAnalytic`
  and `PowerSeries.IsRestricted.evalAt_sub_mem_discAnalytic`: series of radius at least `r`, in
  particular series restricted at a radius at least `r`, define elements.
* `TauCeti.domRestrict_mem_discAnalytic_iff`: for `0 < r`, the restriction of `F : K → K` to the
  disc is analytic on the disc exactly when `F` has a power series on the ball
  (`HasFPowerSeriesOnBall`).
* `TauCeti.discAnalytic.series_eq` and `TauCeti.existsUnique_series_of_mem_discAnalytic`: for
  `0 < r`, the representing series is unique; `TauCeti.discAnalytic.series_add`,
  `TauCeti.discAnalytic.series_mul` and `TauCeti.discAnalytic.series_algebraMap`: it is
  compatible with the algebra operations; `TauCeti.discAnalytic.series_injective`: a function
  analytic on the disc is determined by its series.
* `TauCeti.comp_inclusion_mem_discAnalytic` and `TauCeti.comp_inclusion_mem_discAnalytic_iff`:
  over an ultrametric field, restriction to the disc of radius `r' ≤ r` about an interior point
  preserves analyticity, and analyticity on the disc does not depend on the centre.
* `TauCeti.discAnalytic.eq_zero_of_eventuallyEq_zero` and `TauCeti.discAnalytic.eq_of_eqOn`: the
  identity principle on the disc.
* `TauCeti.domRestrict_deriv_mem_discAnalytic`: the derivative of a function analytic on the disc
  is analytic on the disc; `TauCeti.discAnalytic.series_deriv`: for `0 < r`, its series is the
  formal derivative of the series.
* `HasFPowerSeriesOnBall.is_const_of_deriv_eq_zero` and `HasFPowerSeriesOnBall.eqOn_of_deriv_eq`:
  in characteristic zero, a function with a power series on a ball and derivative zero there is
  constant on the ball, so two such functions with equal derivatives that agree at one point agree.
* `HasFPowerSeriesOnBall.existsUnique_primitive`: the unique primitive on the disc with a chosen
  value at a base point.

## References

* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §I.4.
* A. Besser, *Heidelberg lectures on Coleman integration* (2010), §1.3.1.
* A. Besser, *Coleman integration using the Tannakian formalism*, Math. Ann. 322 (2002), §5.
-/

public section

open Filter Metric PowerSeries
open scoped ENNReal Topology

namespace TauCeti

section NormedField

variable {K : Type*} [NormedField K]

variable [CompleteSpace K]

variable (K) in
/-- **Analytic functions on an open disc.** The functions on the open disc `Metric.eball a r`
given on the whole disc by one power series `g` in `z - a` whose radius of convergence is at least
`r`. For `r = ⊤` these are the entire functions. -/
def discAnalytic (a : K) (r : ℝ≥0∞) : Subalgebra K (eball a r → K) where
  carrier := {f | ∃ g : K⟦X⟧, r ≤ g.radius ∧ ∀ z : eball a r, f z = g.evalAt ((z : K) - a)}
  mul_mem' := by
    rintro f₁ f₂ ⟨g₁, hg₁, h₁⟩ ⟨g₂, hg₂, h₂⟩
    refine ⟨g₁ * g₂, (le_min hg₁ hg₂).trans (min_radius_le_radius_mul g₁ g₂), fun z ↦ ?_⟩
    rw [Pi.mul_apply, h₁, h₂, evalAt_mul_of_le_radius hg₁ hg₂ (mem_eball_iff_eNorm.mp z.property)]
  add_mem' := by
    rintro f₁ f₂ ⟨g₁, hg₁, h₁⟩ ⟨g₂, hg₂, h₂⟩
    refine ⟨g₁ + g₂, (le_min hg₁ hg₂).trans (min_radius_le_radius_add g₁ g₂), fun z ↦ ?_⟩
    rw [Pi.add_apply, h₁, h₂, evalAt_add_of_le_radius hg₁ hg₂ (mem_eball_iff_eNorm.mp z.property)]
  algebraMap_mem' c := ⟨C c, by simp [radius_eq_top_iff.mpr (isEntire_C c)], fun z ↦ by simp⟩

/-- A function on the open disc is analytic on the disc exactly when it is the value at `z - a` of
one power series whose radius is at least `r`. -/
theorem mem_discAnalytic_iff {a : K} {r : ℝ≥0∞} {f : eball a r → K} :
    f ∈ discAnalytic K a r ↔
      ∃ g : K⟦X⟧, r ≤ g.radius ∧ ∀ z : eball a r, f z = g.evalAt ((z : K) - a) :=
  Iff.rfl

/-- **The coefficient sequence at the centre.** A power series in `z - a` of radius at least `r`
representing a function analytic on the open disc of radius `r` about `a`. For `0 < r` it is the
unique such series (`TauCeti.discAnalytic.series_eq`). -/
noncomputable def discAnalytic.series {a : K} {r : ℝ≥0∞} (f : discAnalytic K a r) : K⟦X⟧ :=
  f.property.choose

/-- The representing series of a function analytic on the disc has radius at least `r`. -/
theorem discAnalytic.le_radius_series {a : K} {r : ℝ≥0∞} (f : discAnalytic K a r) :
    r ≤ (discAnalytic.series f).radius :=
  f.property.choose_spec.1

/-- A function analytic on the disc is the value at `z - a` of its representing series. -/
theorem discAnalytic.apply_eq_evalAt_series {a : K} {r : ℝ≥0∞} (f : discAnalytic K a r)
    (z : eball a r) : (f : eball a r → K) z = (discAnalytic.series f).evalAt ((z : K) - a) :=
  f.property.choose_spec.2 z

/-- A power series whose radius is at least `r` defines a function analytic on the open disc of
radius `r` about any centre. -/
theorem evalAt_sub_mem_discAnalytic {a : K} {r : ℝ≥0∞} {g : K⟦X⟧} (hg : r ≤ g.radius) :
    (fun z : eball a r ↦ g.evalAt ((z : K) - a)) ∈ discAnalytic K a r :=
  ⟨g, hg, fun _ ↦ rfl⟩

/-- A function analytic on the disc is determined by its representing series. -/
theorem discAnalytic.series_injective {a : K} {r : ℝ≥0∞} :
    Function.Injective (discAnalytic.series : discAnalytic K a r → K⟦X⟧) := fun f g h ↦
  Subtype.ext <| funext fun z ↦ by
    rw [discAnalytic.apply_eq_evalAt_series, discAnalytic.apply_eq_evalAt_series, h]

/-- Two functions analytic on the disc with the same representing series are equal. -/
theorem discAnalytic.ext_series {a : K} {r : ℝ≥0∞} {f g : discAnalytic K a r}
    (h : discAnalytic.series f = discAnalytic.series g) : f = g :=
  discAnalytic.series_injective h

/-- A power series restricted at a radius `ρ` with `r ≤ |ρ|`, for instance an element of a Tate
or dagger algebra at a radius at least `r`, defines a function analytic on the open disc of radius
`r`. -/
theorem _root_.PowerSeries.IsRestricted.evalAt_sub_mem_discAnalytic {a : K} {r : ℝ≥0∞}
    {g : K⟦X⟧} {ρ : ℝ} (hg : g.IsRestricted ρ) (hr : r ≤ ‖ρ‖ₑ) :
    (fun z : eball a r ↦ g.evalAt ((z : K) - a)) ∈ discAnalytic K a r :=
  TauCeti.evalAt_sub_mem_discAnalytic (hr.trans (le_radius_of_isRestricted hg))

end NormedField

section Ultrametric

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

variable [CompleteSpace K]

/-- **Restriction to a smaller disc.** Over a complete ultrametric field, if `b` lies in the open
disc of radius `r` about `a` and `r' ≤ r`, then the restriction of a function analytic on
`Metric.eball a r` to `Metric.eball b r'` is analytic there. -/
theorem comp_inclusion_mem_discAnalytic {a b : K} {r r' : ℝ≥0∞} {f : eball a r → K}
    (hf : f ∈ discAnalytic K a r) (hb : b ∈ eball a r) (hr : r' ≤ r) :
    f ∘ Set.inclusion (IsUltrametricDist.eball_subset_eball_of_mem hb hr) ∈
      discAnalytic K b r' := by
  obtain ⟨g, hg, hfg⟩ := hf
  refine ⟨taylor (b - a) g, hr.trans (le_radius_taylor_sub hg hb), fun z ↦ ?_⟩
  rw [Function.comp_apply, hfg, Set.coe_inclusion, evalAt_sub_eq_evalAt_taylor_sub hg hb
    (IsUltrametricDist.eball_subset_eball_of_mem hb hr z.property)]

/-- **Independence of the centre.** Over a complete ultrametric field, every point `b` of the open
disc `Metric.eball a r` is a centre of it, and a function on the disc is analytic on the disc about
`a` exactly when it is analytic on the disc about `b`. -/
theorem comp_inclusion_mem_discAnalytic_iff {a b : K} {r : ℝ≥0∞} {f : eball a r → K}
    (hb : b ∈ eball a r) :
    f ∘ Set.inclusion (IsUltrametricDist.eball_subset_eball_of_mem hb le_rfl) ∈
      discAnalytic K b r ↔ f ∈ discAnalytic K a r := by
  refine ⟨fun h ↦ ?_, fun h ↦ comp_inclusion_mem_discAnalytic h hb le_rfl⟩
  convert comp_inclusion_mem_discAnalytic h (mem_eball_comm.mp hb) le_rfl using 1
  ext z
  simp

end Ultrametric

section NontriviallyNormedField

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]

/-- **Comparison with `HasFPowerSeriesOnBall`.** For `0 < r`, the restriction of `F : K → K` to the
open disc of radius `r` about `a` is analytic on the disc exactly when `F` has a power series on
the ball of radius `r` about `a`. -/
theorem domRestrict_mem_discAnalytic_iff {a : K} {r : ℝ≥0∞} (hr : 0 < r) {F : K → K} :
    (eball a r).domRestrict F ∈ discAnalytic K a r ↔
      ∃ P : FormalMultilinearSeries K K K, HasFPowerSeriesOnBall F P a r := by
  refine ⟨fun ⟨g, hg, hF⟩ ↦ ⟨_, hasFPowerSeriesOnBall_of_forall_eq_evalAt_sub hr hg hF⟩,
    fun ⟨P, hP⟩ ↦ ⟨mk P.coeff, hP.le_radius_mk_coeff, fun z ↦ ?_⟩⟩
  exact (hP.evalAt_mk_coeff_sub z.property).symm

/-- For `0 < r`, a function analytic on the open disc of radius `r` about `a` determines its power
series in `z - a`. -/
theorem existsUnique_series_of_mem_discAnalytic {a : K} {r : ℝ≥0∞} (hr : 0 < r)
    {f : eball a r → K} (hf : f ∈ discAnalytic K a r) :
    ∃! g : K⟦X⟧, r ≤ g.radius ∧ ∀ z : eball a r, f z = g.evalAt ((z : K) - a) := by
  obtain ⟨g, hg, hfg⟩ := hf
  exact ⟨g, ⟨hg, hfg⟩, fun g' ⟨hg', hfg'⟩ ↦
    eq_of_forall_evalAt_sub_eq hr hg' hg fun z ↦ (hfg' z).symm.trans (hfg z)⟩

/-- For `0 < r`, the representing series of a function analytic on the disc is any series of
radius at least `r` that represents it. -/
theorem discAnalytic.series_eq {a : K} {r : ℝ≥0∞} (hr : 0 < r) (f : discAnalytic K a r)
    {g : K⟦X⟧} (hg : r ≤ g.radius)
    (hfg : ∀ z : eball a r, (f : eball a r → K) z = g.evalAt ((z : K) - a)) :
    discAnalytic.series f = g :=
  eq_of_forall_evalAt_sub_eq hr (discAnalytic.le_radius_series f) hg fun z ↦
    (discAnalytic.apply_eq_evalAt_series f z).symm.trans (hfg z)

/-- For `0 < r`, the representing series of the element given by a series `g` of radius at least
`r` is `g`. -/
@[simp]
theorem discAnalytic.series_evalAt_sub {a : K} {r : ℝ≥0∞} (hr : 0 < r) {g : K⟦X⟧}
    (hg : r ≤ g.radius) :
    discAnalytic.series ⟨_, evalAt_sub_mem_discAnalytic (a := a) hg⟩ = g :=
  discAnalytic.series_eq hr _ hg fun _ ↦ rfl

/-- For `0 < r`, the representing series of the constant function `c` is the constant series. -/
@[simp]
theorem discAnalytic.series_algebraMap {a : K} {r : ℝ≥0∞} (hr : 0 < r) (c : K) :
    discAnalytic.series (algebraMap K (discAnalytic K a r) c) = C c :=
  discAnalytic.series_eq hr _ (by simp [radius_eq_top_iff.mpr (isEntire_C c)]) fun z ↦ by simp

/-- For `0 < r`, the representing series of the zero function is `0`. -/
@[simp]
theorem discAnalytic.series_zero {a : K} {r : ℝ≥0∞} (hr : 0 < r) :
    discAnalytic.series (0 : discAnalytic K a r) = 0 := by
  simpa using discAnalytic.series_algebraMap (a := a) hr 0

/-- For `0 < r`, the representing series of the constant function `1` is `1`. -/
@[simp]
theorem discAnalytic.series_one {a : K} {r : ℝ≥0∞} (hr : 0 < r) :
    discAnalytic.series (1 : discAnalytic K a r) = 1 := by
  simpa using discAnalytic.series_algebraMap (a := a) hr 1

/-- For `0 < r`, the representing series of a sum is the sum of the representing series. -/
@[simp]
theorem discAnalytic.series_add {a : K} {r : ℝ≥0∞} (hr : 0 < r) (f g : discAnalytic K a r) :
    discAnalytic.series (f + g) = discAnalytic.series f + discAnalytic.series g := by
  have hf := discAnalytic.le_radius_series f
  have hg := discAnalytic.le_radius_series g
  refine discAnalytic.series_eq hr _ ((le_min hf hg).trans (min_radius_le_radius_add _ _))
    fun z ↦ ?_
  rw [Subalgebra.coe_add, Pi.add_apply, discAnalytic.apply_eq_evalAt_series f,
    discAnalytic.apply_eq_evalAt_series g,
    evalAt_add_of_le_radius hf hg (mem_eball_iff_eNorm.mp z.property)]

/-- For `0 < r`, the representing series of a product is the product of the representing
series. -/
@[simp]
theorem discAnalytic.series_mul {a : K} {r : ℝ≥0∞} (hr : 0 < r) (f g : discAnalytic K a r) :
    discAnalytic.series (f * g) = discAnalytic.series f * discAnalytic.series g := by
  have hf := discAnalytic.le_radius_series f
  have hg := discAnalytic.le_radius_series g
  refine discAnalytic.series_eq hr _ ((le_min hf hg).trans (min_radius_le_radius_mul _ _))
    fun z ↦ ?_
  rw [Subalgebra.coe_mul, Pi.mul_apply, discAnalytic.apply_eq_evalAt_series f,
    discAnalytic.apply_eq_evalAt_series g,
    evalAt_mul_of_le_radius hf hg (mem_eball_iff_eNorm.mp z.property)]

variable (K) in
/-- **The coefficient map as an algebra homomorphism.** For `0 < r`, taking the representing
series at the centre is an injective `K`-algebra homomorphism from the functions analytic on the
disc to the power series (`TauCeti.discAnalytic.series_injective`). -/
noncomputable def discAnalytic.seriesAlgHom (a : K) {r : ℝ≥0∞} (hr : 0 < r) :
    discAnalytic K a r →ₐ[K] K⟦X⟧ where
  toFun := discAnalytic.series
  map_one' := discAnalytic.series_one hr
  map_mul' := discAnalytic.series_mul hr
  map_zero' := discAnalytic.series_zero hr
  map_add' := discAnalytic.series_add hr
  commutes' := discAnalytic.series_algebraMap hr

/-- The coefficient homomorphism sends a function analytic on the disc to its representing
series. -/
@[simp]
theorem discAnalytic.seriesAlgHom_apply {a : K} {r : ℝ≥0∞} (hr : 0 < r)
    (f : discAnalytic K a r) : discAnalytic.seriesAlgHom K a hr f = discAnalytic.series f :=
  (rfl)

/-- For `0 < r`, the representing series of a negation is the negated representing series. -/
@[simp]
theorem discAnalytic.series_neg {a : K} {r : ℝ≥0∞} (hr : 0 < r) (f : discAnalytic K a r) :
    discAnalytic.series (-f) = -discAnalytic.series f :=
  map_neg (discAnalytic.seriesAlgHom K a hr) f

/-- For `0 < r`, the representing series of a difference is the difference of the representing
series. -/
@[simp]
theorem discAnalytic.series_sub {a : K} {r : ℝ≥0∞} (hr : 0 < r) (f g : discAnalytic K a r) :
    discAnalytic.series (f - g) = discAnalytic.series f - discAnalytic.series g :=
  map_sub (discAnalytic.seriesAlgHom K a hr) f g

/-- For `0 < r`, the representing series of a scalar multiple is the scalar multiple of the
representing series. -/
@[simp]
theorem discAnalytic.series_smul {a : K} {r : ℝ≥0∞} (hr : 0 < r) (c : K)
    (f : discAnalytic K a r) :
    discAnalytic.series (c • f) = c • discAnalytic.series f :=
  map_smul (discAnalytic.seriesAlgHom K a hr) c f

/-- For `0 < r`, the representing series of a power is the power of the representing series. -/
@[simp]
theorem discAnalytic.series_pow {a : K} {r : ℝ≥0∞} (hr : 0 < r) (f : discAnalytic K a r)
    (n : ℕ) : discAnalytic.series (f ^ n) = discAnalytic.series f ^ n :=
  map_pow (discAnalytic.seriesAlgHom K a hr) f n

/-- **Derivatives.** The derivative of a function whose restriction to an open disc is analytic on
the disc again restricts to a function analytic on the disc. -/
theorem domRestrict_deriv_mem_discAnalytic {a : K} {r : ℝ≥0∞} {F : K → K}
    (hF : (eball a r).domRestrict F ∈ discAnalytic K a r) :
    (eball a r).domRestrict (deriv F) ∈ discAnalytic K a r := by
  rcases eq_zero_or_pos r with rfl | hr
  · exact ⟨0, zero_le, fun z ↦ absurd z.property (by simp)⟩
  obtain ⟨g, hg, hFg⟩ := hF
  exact (domRestrict_mem_discAnalytic_iff hr).mpr
    ⟨_, (hasFPowerSeriesOnBall_of_forall_eq_evalAt_sub hr hg hFg).deriv_ofScalars⟩

/-- **Termwise differentiation.** For `0 < r`, the representing series of the derivative of a
function analytic on the open disc is the formal derivative of its representing series. -/
theorem discAnalytic.series_deriv {a : K} {r : ℝ≥0∞} (hr : 0 < r) {F : K → K}
    (hF : (eball a r).domRestrict F ∈ discAnalytic K a r) :
    discAnalytic.series ⟨_, domRestrict_deriv_mem_discAnalytic hF⟩ =
      d⁄dX (discAnalytic.series ⟨_, hF⟩) := by
  have hD := (hasFPowerSeriesOnBall_of_forall_eq_evalAt_sub hr
    (discAnalytic.le_radius_series ⟨_, hF⟩)
    (discAnalytic.apply_eq_evalAt_series ⟨_, hF⟩)).deriv_ofScalars
  rw [discAnalytic.series_eq hr _ hD.le_radius_mk_coeff
    fun z ↦ (hD.evalAt_mk_coeff_sub z.property).symm]
  ext n
  simp [coeff_derivative, mul_comm]

variable [IsUltrametricDist K]

/-- **The identity principle on an open disc.** Over a complete ultrametric nontrivially normed
field, a function analytic on an open disc that vanishes on a neighbourhood of one point of the
disc vanishes on the whole disc. -/
theorem discAnalytic.eq_zero_of_eventuallyEq_zero {a : K} {r : ℝ≥0∞} {f : eball a r → K}
    (hf : f ∈ discAnalytic K a r) {z₀ : eball a r} (h : f =ᶠ[𝓝 z₀] 0) : f = 0 := by
  obtain ⟨g, hg, hfg⟩ := hf
  have hr : 0 < r := pos_of_gt z₀.property
  -- Expand at `z₀`: the translate `g₀` of `g` represents `f` about `z₀` on the whole disc.
  set g₀ := taylor ((z₀ : K) - a) g
  have hg₀ : r ≤ g₀.radius := le_radius_taylor_sub hg z₀.property
  have hfg₀ (z : eball a r) : f z = g₀.evalAt ((z : K) - (z₀ : K)) := by
    rw [hfg, evalAt_sub_eq_evalAt_taylor_sub hg z₀.property z.property]
  have hP := hasFPowerSeriesOnBall_of_forall_eq_evalAt_sub (a := (z₀ : K)) hr hg₀
    (F := fun z ↦ g₀.evalAt (z - (z₀ : K))) fun _ ↦ rfl
  -- The function `z ↦ g₀(z - z₀)` vanishes near `z₀` in `K`, so all coefficients of `g₀` vanish.
  have hzero : (fun z ↦ g₀.evalAt (z - (z₀ : K))) =ᶠ[𝓝 (z₀ : K)] 0 := by
    have hopen : eball a r ∈ 𝓝 (z₀ : K) := isOpen_eball.mem_nhds z₀.property
    rw [nhds_subtype, EventuallyEq, eventually_comap] at h
    filter_upwards [h, hopen] with z hz hzr
    rw [← hfg₀ ⟨z, hzr⟩]
    exact hz ⟨z, hzr⟩ rfl
  have hcoeff : (fun n ↦ coeff n g₀) = 0 := by
    simpa using hP.hasFPowerSeriesAt.eq_zero_of_eventually hzero
  have hg₀0 : g₀ = 0 := by
    ext n
    simpa using congrFun hcoeff n
  ext z
  rw [hfg₀, hg₀0, evalAt_zero, Pi.zero_apply]

/-- **The identity principle on an open disc.** Over a complete ultrametric nontrivially normed
field, two functions analytic on an open disc that agree on a nonempty open subset of the disc are
equal. -/
theorem discAnalytic.eq_of_eqOn {a : K} {r : ℝ≥0∞} {f g : eball a r → K}
    (hf : f ∈ discAnalytic K a r) (hg : g ∈ discAnalytic K a r) {U : Set (eball a r)}
    (hU : IsOpen U) (hne : U.Nonempty) (h : Set.EqOn f g U) : f = g := by
  obtain ⟨z₀, hz₀⟩ := hne
  refine sub_eq_zero.mp
    (discAnalytic.eq_zero_of_eventuallyEq_zero (sub_mem hf hg) (z₀ := z₀) ?_)
  filter_upwards [hU.mem_nhds hz₀] with z hz
  simp [h hz]

end NontriviallyNormedField

section Primitive

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]

/-- **Zero derivative on a disc of convergence.** Over a complete nontrivially normed field of
characteristic zero, a function with a power series on an open ball whose derivative vanishes on
the ball is constant on the ball. Over an ultrametric field the ball is totally disconnected, so
this uses that `f` is one power series on the whole ball, not only local analyticity. -/
theorem _root_.HasFPowerSeriesOnBall.is_const_of_deriv_eq_zero {f : K → K}
    {P : FormalMultilinearSeries K K K} {a : K} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f P a r)
    (hf' : (eball a r).EqOn (deriv f) 0) {x y : K} (hx : x ∈ eball a r) (hy : y ∈ eball a r) :
    f x = f y := by
  set g : K⟦X⟧ := mk P.coeff
  have hg : r ≤ g.radius := hf.le_radius_mk_coeff
  -- On the ball, `deriv f` is the value of the formal derivative of the series of `f`.
  have hderiv (z : eball a r) : deriv f z = (d⁄dX g).evalAt ((z : K) - a) := by
    have hz := mem_eball_iff_eNorm.mp z.property
    refine (((hasDerivAt_evalAt (hz.trans_le hg)).comp_sub_const _ a).congr_of_eventuallyEq
      ?_).deriv
    filter_upwards [isOpen_eball.mem_nhds z.property] with w hw
    exact (hf.evalAt_mk_coeff_sub hw).symm
  -- So the formal derivative of the series vanishes, and the series is a constant.
  have hd : d⁄dX g = 0 :=
    eq_of_forall_evalAt_sub_eq (pos_of_gt hx) (hg.trans_eq (radius_derivative g).symm)
      (by simp) fun z ↦ by rw [← hderiv, hf' z.property, evalAt_zero, Pi.zero_apply]
  obtain ⟨k, hk⟩ : ∃ k, mk P.coeff = C k :=
    ⟨constantCoeff g, by simpa using eq_C_add_primitive_iff.mpr ⟨hd, rfl⟩⟩
  rw [← hf.evalAt_mk_coeff_sub hx, ← hf.evalAt_mk_coeff_sub hy, hk, evalAt_C, evalAt_C]

/-- **Uniqueness of primitives on a disc of convergence.** Over a complete nontrivially normed
field of characteristic zero, two functions with power series on the same open ball whose
derivatives agree on the ball and whose values agree at one point of the ball agree on the whole
ball. This is the analogue of `IsOpen.eqOn_of_deriv_eq` without a connectedness hypothesis. -/
theorem _root_.HasFPowerSeriesOnBall.eqOn_of_deriv_eq {f g : K → K}
    {P Q : FormalMultilinearSeries K K K} {a : K} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f P a r)
    (hg : HasFPowerSeriesOnBall g Q a r) (hfg' : (eball a r).EqOn (deriv f) (deriv g)) {x : K}
    (hx : x ∈ eball a r) (hfgx : f x = g x) : (eball a r).EqOn f g := by
  intro y hy
  have hdiff {h : K → K} {R : FormalMultilinearSeries K K K} (hh : HasFPowerSeriesOnBall h R a r)
      {z : K} (hz : z ∈ eball a r) : DifferentiableAt K h z :=
    hh.differentiableOn.differentiableAt (isOpen_eball.mem_nhds hz)
  have h := (hf.sub hg).is_const_of_deriv_eq_zero (fun z hz ↦ ?_) hy hx
  · rwa [Pi.sub_apply, Pi.sub_apply, hfgx, sub_self, sub_eq_zero] at h
  · rw [Pi.zero_apply, deriv_sub (hdiff hf hz) (hdiff hg hz), hfg' hz, sub_self]

/-- **The primitive on an open disc with a chosen base value.** Over a complete nontrivially
normed field of characteristic zero, let `f` have a power series on the open disc `D⁻(a, r)`, let
`b` be a point of the disc and `c ∈ K`. Then `f` has a primitive `F` on the disc that is again given
by one power series on the whole disc and takes the value `c` at `b`, and any other such primitive
agrees with `F` on the disc. Explicitly `F z = k + ∑ fₙ (z - a) ^ (n + 1) / (n + 1)`, where
`f z = ∑ fₙ (z - a) ^ n` and the constant `k` is fixed by `F b = c`: termwise integration does not
shrink the disc of convergence (`PowerSeries.radius_primitive`).

Over an ultrametric field the uniqueness genuinely needs one power series on the whole disc: the
indicator function of a smaller disc is locally analytic with derivative zero but not constant. -/
theorem _root_.HasFPowerSeriesOnBall.existsUnique_primitive {a : K} {r : ℝ≥0∞} {f : K → K}
    {P : FormalMultilinearSeries K K K} (hf : HasFPowerSeriesOnBall f P a r) {b : K}
    (hb : b ∈ eball a r) (c : K) :
    ∃ F : K → K, (∃ Q : FormalMultilinearSeries K K K, HasFPowerSeriesOnBall F Q a r) ∧
      (∀ z ∈ eball a r, HasDerivAt F (f z) z) ∧ F b = c ∧
      ∀ G : K → K, (∃ Q : FormalMultilinearSeries K K K, HasFPowerSeriesOnBall G Q a r) →
        (∀ z ∈ eball a r, HasDerivAt G (f z) z) → G b = c → (eball a r).EqOn G F := by
  have hr : 0 < r := pos_of_gt hb
  -- The series `g` of `f` about `a`, and the series `G = k + ∫ g dX` with `G (b - a) = c`.
  set g : K⟦X⟧ := mk P.coeff
  have hg : r ≤ g.radius := hf.le_radius_mk_coeff
  have hg' : r ≤ (primitive g).radius := by rwa [radius_primitive]
  have hC (k : K) : r ≤ (C k).radius := by simp [radius_eq_top_iff.mpr (isEntire_C k)]
  set G : K⟦X⟧ := C (c - (primitive g).evalAt (b - a)) + primitive g
  have hG : r ≤ G.radius := (le_min (hC _) hg').trans (min_radius_le_radius_add _ _)
  have hF : HasFPowerSeriesOnBall (fun z ↦ G.evalAt (z - a))
      (FormalMultilinearSeries.ofScalars K fun n ↦ coeff n G) a r :=
    hasFPowerSeriesOnBall_of_forall_eq_evalAt_sub hr hG fun _ ↦ rfl
  -- `G` is a primitive of `g`.
  have hdG : d⁄dX G = g := (eq_C_add_primitive_iff.mp rfl).1
  have hderiv (z : K) (hz : z ∈ eball a r) : HasDerivAt (fun z ↦ G.evalAt (z - a)) (f z) z := by
    have hz' : ‖z - a‖ₑ < G.radius := (mem_eball_iff_eNorm.mp hz).trans_le hG
    have h := (hasDerivAt_evalAt hz').comp_sub_const z a
    rwa [hdG, hf.evalAt_mk_coeff_sub hz] at h
  have hFb : G.evalAt (b - a) = c := by
    rw [evalAt_add_of_le_radius (hC _) hg' (mem_eball_iff_eNorm.mp hb), evalAt_C,
      Algebra.algebraMap_self_apply, sub_add_cancel]
  refine ⟨_, ⟨_, hF⟩, hderiv, hFb, fun F' ⟨Q', hF'⟩ hF'deriv hF'b ↦ ?_⟩
  refine hF'.eqOn_of_deriv_eq hF (fun z hz ↦ ?_) hb (hF'b.trans hFb.symm)
  rw [(hF'deriv z hz).deriv, (hderiv z hz).deriv]

end Primitive

end TauCeti
