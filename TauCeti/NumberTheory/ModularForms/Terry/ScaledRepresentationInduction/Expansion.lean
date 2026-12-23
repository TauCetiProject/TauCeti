/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.ScaledRepresentationInduction.Forms
public import TauCeti.NumberTheory.ModularForms.QExpansion.Growth
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Semisimple cusp expansion of scaled induced forms

This module uses semisimple cusp data to obtain normally convergent shifted expansions
with a finite common principal part from monodromy, holomorphy and exponential growth.
`CuspExpansion` derives those inputs for the actual scaled induced forms, including their
identity block `F(Mτ)` and the exact local-parameter scaling `q ↦ q^M`.

The semisimple shifted Laurent expansions are required by `ModularFormsPartII` §§7.8 and 8.5,
whose Examples and Suppliers explicitly use `QSeriesPartitionsAndMockModularForms` §8.4a
(semisimple monodromy, arbitrary complex exponents and a finite principal part). This is the
component-expansion input after the §7.3 induction construction; no unitary multiplier is assumed.
Roadmap source: `TauCetiRoadmap` commit `f8794a74caba33ee158cd3dc6c5d07e324397bd8`,
`ModularFormsPartII/README.md`, Examples following §7.3 and Suppliers §8.4a.

-/

public noncomputable section

open Asymptotics Filter Function Matrix Matrix.SpecialLinearGroup Set UpperHalfPlane
open scoped Manifold MatrixGroups Topology

namespace TauCeti.ScaledRepresentationInduction.Expansion

/-- Semisimple cusp data attached to the induced translation operator. -/
structure InducedSemisimpleCuspData (ι : Type*) [Fintype ι] where
  /-- The positive real translation width of the cusp. -/
  width : ℝ
  width_pos : 0 < width
  /-- The linear monodromy induced by translation through one cusp width. -/
  monodromy : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)
  /-- A linear eigenbasis for the cusp monodromy. -/
  eigenbasis : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)
  /-- The normalized logarithmic monodromy shift in each eigencomponent. -/
  shift : ι → ℂ
  shift_re_nonneg : ∀ j, 0 ≤ (shift j).re
  shift_re_lt_one : ∀ j, (shift j).re < 1
  eigenbasis_monodromy : ∀ v j,
    eigenbasis (monodromy v) j =
      Complex.exp (2 * Real.pi * Complex.I * shift j) * eigenbasis v j

namespace InducedSemisimpleCuspData

variable {ι : Type*} [Fintype ι] (D : InducedSemisimpleCuspData ι)

/-- The `j`-th component in the selected eigenbasis. -/
@[expose] def component (F : ℍ → ι → ℂ) (j : ι) (τ : ℍ) : ℂ := D.eigenbasis (F τ) j

/-- The exponential gauge removing the `j`-th monodromy eigenvalue. -/
@[expose] def gauge (F : ℍ → ι → ℂ) (j : ι) (τ : ℍ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I * D.shift j * (τ : ℂ) / D.width)) *
    D.component F j τ

/-- The vector-valued function transforms by the selected monodromy under cusp translation. -/
@[expose] def HasMonodromy (F : ℍ → ι → ℂ) : Prop :=
  ∀ τ : ℍ, F (D.width +ᵥ τ) = D.monodromy (F τ)

/-- Exponential boundedness on a fundamental cusp strip above some height. -/
@[expose] def IsExpBoundedOnStrip (f : ℍ → ℂ) (C : ℝ) : Prop :=
  ∃ A Y : ℝ, 0 ≤ A ∧ ∀ τ : ℍ, Y ≤ τ.im → τ.re ∈ Set.Ico 0 D.width →
    ‖f τ‖ ≤ A * Real.exp (C * τ.im)

/-- Uniform exponential boundedness of all eigenbasis components on a fundamental cusp strip. -/
@[expose] def AreComponentsExpBoundedOnStrip (F : ℍ → ι → ℂ) (C : ℝ) : Prop :=
  ∃ A Y : ℝ, 0 ≤ A ∧ ∀ (j : ι) (τ : ℍ), Y ≤ τ.im → τ.re ∈ Set.Ico 0 D.width →
    ‖D.component F j τ‖ ≤ A * Real.exp (C * τ.im)

/-- Multiplication by the normalized exponential gauge transports the common component strip
bound without requiring real or unitary shifts. -/
theorem isExpBoundedOnStrip_gauge_of_components {F : ℍ → ι → ℂ} {C : ℝ}
    (hbound : D.AreComponentsExpBoundedOnStrip F C) (j : ι) :
    D.IsExpBoundedOnStrip (D.gauge F j)
      (C + 2 * Real.pi * (D.shift j).re / D.width) := by
  rcases hbound with ⟨A, Y, hA, hbound⟩
  refine ⟨A * Real.exp (2 * Real.pi * |(D.shift j).im|), Y,
    mul_nonneg hA (Real.exp_pos _).le, fun τ hY hτ ↦ ?_⟩
  have hx0 : 0 ≤ τ.re := hτ.1
  have hx1 : τ.re / D.width ≤ 1 := (div_le_one D.width_pos).2 hτ.2.le
  have hxdiv : 0 ≤ τ.re / D.width := div_nonneg hx0 D.width_pos.le
  have him : (D.shift j).im * (τ.re / D.width) ≤ |(D.shift j).im| := by
    calc
      (D.shift j).im * (τ.re / D.width) ≤
          |(D.shift j).im| * (τ.re / D.width) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hxdiv
      _ ≤ |(D.shift j).im| := by nlinarith [abs_nonneg (D.shift j).im]
  have hre : (-(2 * (Real.pi : ℂ) * Complex.I * D.shift j * (τ : ℂ) / D.width)).re =
      2 * Real.pi * ((D.shift j).re * τ.im / D.width +
        (D.shift j).im * (τ.re / D.width)) := by
    simp
    ring
  rw [gauge, norm_mul, Complex.norm_exp, hre]
  calc
    Real.exp (2 * Real.pi * ((D.shift j).re * τ.im / D.width +
        (D.shift j).im * (τ.re / D.width))) * ‖D.component F j τ‖ ≤
        Real.exp (2 * Real.pi * ((D.shift j).re * τ.im / D.width +
          |(D.shift j).im|)) * (A * Real.exp (C * τ.im)) := by
      gcongr
      exact hbound j τ hY hτ
    _ = A * Real.exp (2 * Real.pi * ((D.shift j).re * τ.im / D.width +
        |(D.shift j).im|) + C * τ.im) := by
      rw [Real.exp_add]
      ring
    _ = A * Real.exp (2 * Real.pi * |(D.shift j).im| +
        (C + 2 * Real.pi * (D.shift j).re / D.width) * τ.im) := by
      congr 2
      ring
    _ = (A * Real.exp (2 * Real.pi * |(D.shift j).im|)) *
        Real.exp ((C + 2 * Real.pi * (D.shift j).re / D.width) * τ.im) := by
      rw [Real.exp_add]
      ring

/-- Periodicity propagates a strip exponential bound over the whole high half-plane. -/
theorem isBigO_exp_of_isExpBoundedOnStrip {f : ℍ → ℂ}
    (hper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) D.width) {C : ℝ}
    (hbound : D.IsExpBoundedOnStrip f C) :
    f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  rcases hbound with ⟨A, Y, _hA, hbound⟩
  refine IsBigO.of_bound A ((atImInfty_mem _).mpr ⟨Y, fun τ hτ ↦ ?_⟩)
  let φ : ℝ → ℂ := fun x ↦ f (UpperHalfPlane.ofComplex ((x : ℂ) + τ.im * Complex.I))
  have hφ : Function.Periodic φ D.width := by
    intro x
    change f (UpperHalfPlane.ofComplex (((x + D.width : ℝ) : ℂ) + τ.im * Complex.I)) =
      f (UpperHalfPlane.ofComplex ((x : ℂ) + τ.im * Complex.I))
    rw [show (((x + D.width : ℝ) : ℂ) + τ.im * Complex.I) =
      ((x : ℂ) + τ.im * Complex.I) + D.width by push_cast; ring]
    exact hper ((x : ℂ) + τ.im * Complex.I)
  obtain ⟨x, hx, hxval⟩ := hφ.exists_mem_Ico₀ D.width_pos τ.re
  have hzpos : 0 < (((x : ℂ) + τ.im * Complex.I).im) := by simpa using τ.im_pos
  let τ' : ℍ := ⟨(x : ℂ) + τ.im * Complex.I, hzpos⟩
  have hre : τ'.re = x := by simp [τ']
  have him : τ'.im = τ.im := by simp [τ']
  have hself : UpperHalfPlane.ofComplex ((τ.re : ℂ) + τ.im * Complex.I) = τ := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using τ.im_pos)]
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp
  have hrep : UpperHalfPlane.ofComplex ((x : ℂ) + τ.im * Complex.I) = τ' := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hzpos]
  have heq : f τ = f τ' := by
    simpa only [φ, hself, hrep] using hxval
  change ‖f τ‖ ≤ A * ‖Real.exp (C * τ.im)‖
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), heq]
  exact (hbound τ' (by simpa [him] using hτ) (by simpa [hre] using hx)).trans_eq (by rw [him])

theorem gauge_periodic {F : ℍ → ι → ℂ} (hF : D.HasMonodromy F) (j : ι) :
    Function.Periodic (D.gauge F j ∘ UpperHalfPlane.ofComplex) D.width := by
  rw [UpperHalfPlane.periodic_comp_ofComplex_iff]
  intro τ
  simp only [gauge, component, coe_vadd]
  rw [hF τ, D.eigenbasis_monodromy]
  rw [← mul_assoc, ← Complex.exp_add]
  have hw : (D.width : ℂ) ≠ 0 := by exact_mod_cast D.width_pos.ne'
  congr 2
  field_simp [hw]
  ring

theorem mdiff_gauge {F : ℍ → ι → ℂ} {j : ι} (hF : MDiff (D.component F j)) :
    MDiff (D.gauge F j) := by
  have hinner : MDiff fun τ : ℍ ↦
      -(2 * Real.pi * Complex.I * D.shift j * (τ : ℂ) / D.width) := by
    exact ((mdifferentiable_const.mul UpperHalfPlane.mdifferentiable_coe).div
      mdifferentiable_const (fun _ ↦ by exact_mod_cast D.width_pos.ne')).neg
  exact (Complex.differentiable_exp.comp_mdifferentiable hinner).mul hF

theorem meromorphicAt_cuspFunction_gauge {F : ℍ → ι → ℂ} (hmon : D.HasMonodromy F)
    (hhol : ∀ j, MDiff (D.component F j)) (j : ι) {C : ℝ}
    (hgrowth : D.gauge F j =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    MeromorphicAt (cuspFunction D.width (D.gauge F j)) 0 :=
  UpperHalfPlane.meromorphicAt_cuspFunction_of_isBigO_exp D.width_pos
    (D.gauge_periodic hmon j) (.of_forall (D.mdiff_gauge (hhol j))) hgrowth

theorem meromorphicAt_cuspFunction_gauge_of_strip {F : ℍ → ι → ℂ}
    (hmon : D.HasMonodromy F) (hhol : ∀ j, MDiff (D.component F j)) (j : ι) {C : ℝ}
    (hgrowth : D.IsExpBoundedOnStrip (D.gauge F j) C) :
    MeromorphicAt (cuspFunction D.width (D.gauge F j)) 0 :=
  D.meromorphicAt_cuspFunction_gauge hmon hhol j
    (D.isBigO_exp_of_isExpBoundedOnStrip (D.gauge_periodic hmon j) hgrowth)

/-- The `n`-th Laurent coefficient of the gauged `j`-th eigencomponent. -/
def coeff (F : ℍ → ι → ℂ) (j : ι) (n : ℤ) : ℂ :=
  (UpperHalfPlane.laurentQExpansion D.width (D.gauge F j)).coeff n

theorem eventually_hasSum_coeff {F : ℍ → ι → ℂ} (hmon : D.HasMonodromy F)
    (hhol : ∀ j, MDiff (D.component F j)) (hgrowth : ∀ j, ∃ C : ℝ,
      D.gauge F j =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) (j : ι) :
    ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun n : ℤ ↦ D.coeff F j n * Function.Periodic.qParam D.width τ ^ n)
        (D.gauge F j τ) := by
  obtain ⟨C, hC⟩ := hgrowth j
  exact UpperHalfPlane.hasSum_laurentQExpansion D.width_pos (D.gauge_periodic hmon j)
    (D.meromorphicAt_cuspFunction_gauge hmon hhol j hC)

theorem eventually_hasSum_component {F : ℍ → ι → ℂ} (hmon : D.HasMonodromy F)
    (hhol : ∀ j, MDiff (D.component F j)) (hgrowth : ∀ j, ∃ C : ℝ,
      D.gauge F j =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) (j : ι) :
    ∀ᶠ τ : ℍ in atImInfty, HasSum
      (fun n : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * D.shift j * (τ : ℂ) / D.width) *
        (D.coeff F j n * Function.Periodic.qParam D.width τ ^ n))
      (D.component F j τ) := by
  filter_upwards [D.eventually_hasSum_coeff hmon hhol hgrowth j] with τ hτ
  convert hτ.mul_left
    (Complex.exp (2 * Real.pi * Complex.I * D.shift j * (τ : ℂ) / D.width)) using 1
  simp only [gauge]
  rw [← mul_assoc, ← Complex.exp_add]
  simp

theorem eventually_hasSum_component_of_componentsStrip {F : ℍ → ι → ℂ}
    (hmon : D.HasMonodromy F) (hhol : ∀ j, MDiff (D.component F j)) {C : ℝ}
    (hgrowth : D.AreComponentsExpBoundedOnStrip F C) (j : ι) :
    ∀ᶠ τ : ℍ in atImInfty, HasSum
      (fun n : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * D.shift j * (τ : ℂ) / D.width) *
        (D.coeff F j n * Function.Periodic.qParam D.width τ ^ n))
      (D.component F j τ) := by
  apply D.eventually_hasSum_component hmon hhol
  intro q
  refine ⟨C + 2 * Real.pi * (D.shift q).re / D.width, ?_⟩
  exact D.isBigO_exp_of_isExpBoundedOnStrip (D.gauge_periodic hmon q)
    (D.isExpBoundedOnStrip_gauge_of_components hgrowth q)

/-- A common lower index below which every component Laurent coefficient vanishes. -/
def commonLowerBound (F : ℍ → ι → ℂ) : ℤ :=
  -∑ j, |(UpperHalfPlane.laurentQExpansion D.width (D.gauge F j)).order|

theorem coeff_eq_zero_of_lt_commonLowerBound (F : ℍ → ι → ℂ) (j : ι) {n : ℤ}
    (hn : n < D.commonLowerBound F) : D.coeff F j n = 0 := by
  apply HahnSeries.coeff_eq_zero_of_lt_order
  apply lt_of_lt_of_le hn
  simp only [commonLowerBound]
  have hj : |(UpperHalfPlane.laurentQExpansion D.width (D.gauge F j)).order| ≤
      ∑ q, |(UpperHalfPlane.laurentQExpansion D.width (D.gauge F q)).order| :=
    Finset.single_le_sum (fun q _ ↦ abs_nonneg
      (UpperHalfPlane.laurentQExpansion D.width (D.gauge F q)).order) (Finset.mem_univ j)
  calc
    -∑ q, |(UpperHalfPlane.laurentQExpansion D.width (D.gauge F q)).order| ≤
        -|(UpperHalfPlane.laurentQExpansion D.width (D.gauge F j)).order| := neg_le_neg hj
    _ ≤ (UpperHalfPlane.laurentQExpansion D.width (D.gauge F j)).order := neg_abs_le _

theorem exists_common_lowerBound (F : ℍ → ι → ℂ) :
    ∃ N : ℤ, ∀ j n, n < N → D.coeff F j n = 0 :=
  ⟨D.commonLowerBound F, fun j _ hn ↦ D.coeff_eq_zero_of_lt_commonLowerBound F j hn⟩

theorem exists_locallyUniform_twistedExpansion {F : ℍ → ι → ℂ} (j : ι)
    (hmero : MeromorphicAt (cuspFunction D.width (D.gauge F j)) 0) {k : ℕ}
    (hk : ((-k : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (cuspFunction D.width (D.gauge F j)) 0) :
    ∃ (p : FormalMultilinearSeries ℂ ℂ ℂ) (r : ENNReal),
      HasFPowerSeriesOnBall
        (cuspFunction D.width fun τ ↦ Function.Periodic.qParam D.width τ ^ k * D.gauge F j τ)
        p 0 r ∧
      UpperHalfPlane.laurentQExpansion D.width (D.gauge F j) =
        HahnSeries.single (-(k : ℤ)) 1 *
          (UpperHalfPlane.qExpansion D.width fun τ ↦
            Function.Periodic.qParam D.width τ ^ k * D.gauge F j τ : LaurentSeries ℂ) ∧
      TendstoLocallyUniformlyOn (fun n q ↦ p.partialSum n q)
        (cuspFunction D.width fun τ ↦
          Function.Periodic.qParam D.width τ ^ k * D.gauge F j τ)
        atTop (Metric.eball 0 r) := by
  have han := UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hmero hk
  rcases han with ⟨p, r, hr⟩
  refine ⟨p, r, hr, UpperHalfPlane.laurentQExpansion_eq D.width_pos hmero hk, ?_⟩
  simpa using hr.tendstoLocallyUniformlyOn

end InducedSemisimpleCuspData

section FiniteGrowth

open Asymptotics Filter

variable {α ι : Type*} [Fintype ι] {l : Filter α}

/-- Finitely many coordinatewise exponential bounds can be dominated by one exponential rate.
The sum of the absolute values of the individual rates is a canonical choice that also covers
negative rates and an empty index type. -/
theorem finite_pi_isBigO_exp_of_each (height : α → ℝ) (hheight : ∀ x, 0 ≤ height x)
    {W : Type*} [NormedAddCommGroup W] (F : α → ι → W)
    (hF : ∀ i, ∃ C : ℝ, (fun x ↦ F x i) =O[l] fun x ↦ Real.exp (C * height x)) :
    ∃ C : ℝ, F =O[l] fun x ↦ Real.exp (C * height x) := by
  choose C hC using hF
  let B : ℝ := ∑ i, |C i|
  refine ⟨B, isBigO_pi.mpr fun i ↦ (hC i).trans ?_⟩
  refine isBigO_iff.mpr ⟨1, .of_forall fun x ↦ ?_⟩
  have hiB : C i ≤ B := (le_abs_self (C i)).trans <|
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (C j)) (Finset.mem_univ i)
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul] using
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hiB (hheight x))

/-- A finite-dimensional coordinate equivalence preserves an already assembled asymptotic
bound.  This is an application of Mathlib's general bounded-linear-map `IsBigO` theorem. -/
theorem isBigO_linearEquiv_comp {W Z : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (e : (ι → W) ≃ₗ[ℂ] Z) {F : α → ι → W} {g : α → ℝ}
    (hF : F =O[l] g) : (fun x ↦ e (F x)) =O[l] g := by
  let ec : (ι → W) ≃L[ℂ] Z := e.toContinuousLinearEquiv
  exact (ec.toContinuousLinearMap.isBoundedLinearMap.isBigO_comp l).trans hF

end FiniteGrowth

section FiniteHolomorphy

variable {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℂ W]

omit [Fintype ι] in
/-- A finite-dimensional change of coordinates preserves the assembled holomorphy.  In the
eventual source, `e` is the eigenbasis coordinate equivalence for the semisimple translation
operator, so this transports the already-proved native induced coordinates without introducing
a new analytic hypothesis. -/
theorem mdifferentiable_linearEquiv_comp [Finite ι] {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [FiniteDimensional ℂ W] (e : (ι → W) ≃ₗ[ℂ] Z) (F : ℍ → ι → W)
    (hF : ∀ i, MDiff fun τ ↦ F τ i) : MDiff fun τ ↦ e (F τ) := by
  let : Fintype ι := Fintype.ofFinite _
  let ec : (ι → W) ≃L[ℂ] Z := e.toContinuousLinearEquiv
  have hec : MDiff fun _ : ℍ ↦ (ec : (ι → W) →L[ℂ] Z) := mdifferentiable_const
  convert hec.clm_apply (mdifferentiable_pi_space_iff.mpr hF) using 1
  rfl

end FiniteHolomorphy

section LiteralGrowth

open Asymptotics Filter UpperHalfPlane

variable {W : Type*} [SeminormedAddCommGroup W]

/-- Turn a strip exponential bound at `i∞` into a literal inequality on that vertical strip.  The
nonnegative leading constant is obtained without strengthening the asymptotic hypothesis. -/
theorem literal_exp_bound_of_isBigO {F : ℍ → W} {C a b : ℝ}
    (hF : F =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im)) :
    ∃ A Y : ℝ, 0 ≤ A ∧ ∀ τ : ℍ, Y ≤ τ.im → τ.re ∈ Set.Icc a b →
      ‖F τ‖ ≤ A * Real.exp (C * τ.im) := by
  rw [isBigO_iff] at hF
  rcases hF with ⟨c, hc⟩
  obtain ⟨Y, hY⟩ := eventually_atImInftyOnStrip hc
  refine ⟨max c 0, Y, le_max_right _ _, fun τ hτ hstrip ↦ ?_⟩
  calc
    ‖F τ‖ ≤ c * ‖Real.exp (C * τ.im)‖ := hY τ hτ hstrip
    _ ≤ max c 0 * ‖Real.exp (C * τ.im)‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ = max c 0 * Real.exp (C * τ.im) := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- A vector-valued exponential bound in the finite product norm supplies one uniform literal
bound for every component. -/
theorem finite_pi_components_literal_exp_bound {ι : Type*} [Fintype ι]
    {F : ℍ → ι → ℂ} {C a b : ℝ}
    (hF : F =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im)) :
    ∃ A Y : ℝ, 0 ≤ A ∧ ∀ (j : ι) (τ : ℍ), Y ≤ τ.im → τ.re ∈ Set.Icc a b →
      ‖F τ j‖ ≤ A * Real.exp (C * τ.im) := by
  obtain ⟨A, Y, hA, hbound⟩ := literal_exp_bound_of_isBigO hF
  exact ⟨A, Y, hA, fun j τ hτ hstrip ↦ (norm_le_pi_norm (F τ) j).trans (hbound τ hτ hstrip)⟩

end LiteralGrowth

end TauCeti.ScaledRepresentationInduction.Expansion
