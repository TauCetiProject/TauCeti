/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Growth
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Semisimple vector-valued Laurent expansions at a cusp

This file turns a semisimple translation law into honest scalar Laurent expansions.  If `P`
diagonalizes the monodromy and `r j` is a logarithm of its `j`-th eigenvalue, multiplication of
the `j`-th transformed component by `exp (-2π i r_j τ / w)` removes the multiplier.  The resulting
gauge is periodic.  Exponential growth then makes its cusp function meromorphic, so the native
Laurent expansion converges back to the gauge sufficiently high in the upper half-plane.

The shifts are allowed to be complex.  Consequently none of the general results below claims
finite-order monodromy.  A separate real-shift predicate records the extra conclusion supplied by
a positive invariant Hermitian form.

## Main declarations

* `TauCeti.SemisimpleCuspData`: a finite semisimple monodromy with normalized complex shifts.
* `TauCeti.SemisimpleCuspData.gauge_periodic`: the actual monodromy cancellation.
* `TauCeti.SemisimpleCuspData.meromorphicAt_cuspFunction_gauge`: exponential growth gives a
  meromorphic descended gauge.
* `TauCeti.SemisimpleCuspData.coeff`: the unique native Laurent coefficients of a gauge.
* `TauCeti.SemisimpleCuspData.hasSum_coeff`: the actual high-half-plane expansion.
* `TauCeti.SemisimpleCuspData.eventually_hasSum_component_of_componentsStrip`: component growth
  on one standard strip gives the actual shifted expansion of every transformed component.
* `TauCeti.SemisimpleCuspData.exists_common_lowerBound`: a common finite lower support bound for
  all components, including repeated eigenvalues and the zero-dimensional case.
-/

public noncomputable section

open Asymptotics Filter Function Set UpperHalfPlane
open scoped Manifold Topology

namespace TauCeti

/-- Finite semisimple translation data at a cusp of positive width.  The linear equivalence is
the chosen eigenbasis `P`; `eigenbasis_monodromy` is the diagonalization identity. -/
structure SemisimpleCuspData (ι : Type*) [Fintype ι] where
  /-- The positive translation width of the cusp. -/
  width : ℝ
  width_pos : 0 < width
  /-- The translation monodromy acting on vector-valued functions. -/
  monodromy : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)
  /-- A chosen linear eigenbasis for the monodromy. -/
  eigenbasis : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)
  /-- The normalized complex logarithmic shift of each eigenvalue. -/
  shift : ι → ℂ
  shift_re_nonneg : ∀ j, 0 ≤ (shift j).re
  shift_re_lt_one : ∀ j, (shift j).re < 1
  eigenbasis_monodromy : ∀ v j,
    eigenbasis (monodromy v) j = Complex.exp (2 * Real.pi * Complex.I * shift j) * eigenbasis v j

namespace SemisimpleCuspData

variable {ι : Type*} [Fintype ι] (D : SemisimpleCuspData ι)

/-- The `j`-th component after applying the chosen eigenbasis. -/
def component (F : ℍ → (ι → ℂ)) (j : ι) (τ : ℍ) : ℂ := D.eigenbasis (F τ) j

/-- The exponential gauge which removes the `j`-th monodromy eigenvalue. -/
def gauge (F : ℍ → (ι → ℂ)) (j : ι) (τ : ℍ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I * D.shift j * (τ : ℂ) / D.width)) * D.component F j τ

/-- The actual vector-valued translation law at the cusp. -/
def HasMonodromy (F : ℍ → (ι → ℂ)) : Prop :=
  ∀ τ : ℍ, F (D.width +ᵥ τ) = D.monodromy (F τ)

/-- A literal exponential bound on the standard period strip. -/
def IsExpBoundedOnStrip (f : ℍ → ℂ) (C : ℝ) : Prop :=
  ∃ A Y : ℝ, 0 ≤ A ∧ ∀ τ : ℍ, Y ≤ τ.im → τ.re ∈ Ico 0 D.width →
    ‖f τ‖ ≤ A * Real.exp (C * τ.im)

/-- A uniform exponential bound for every transformed component on one standard period strip. -/
def AreComponentsExpBoundedOnStrip (F : ℍ → (ι → ℂ)) (C : ℝ) : Prop :=
  ∃ A Y : ℝ, 0 ≤ A ∧ ∀ (j : ι) (τ : ℍ), Y ≤ τ.im → τ.re ∈ Ico 0 D.width →
    ‖D.component F j τ‖ ≤ A * Real.exp (C * τ.im)

/-- A component bound on the standard strip gives the required gauge bound there.  Complex shifts
are retained: their real parts alter the height rate and their imaginary parts contribute only a
bounded factor because `0 ≤ Re τ < width`. -/
theorem isExpBoundedOnStrip_gauge_of_components {F : ℍ → (ι → ℂ)} {C : ℝ}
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

/-- For a periodic function, an exponential bound on one period strip is the corresponding
global bound at `i∞`.  This is the explicit strip-reindexing step used below. -/
theorem isBigO_exp_of_isExpBoundedOnStrip {f : ℍ → ℂ}
    (hper : Periodic (f ∘ ofComplex) D.width) {C : ℝ}
    (hbound : D.IsExpBoundedOnStrip f C) :
    f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  rcases hbound with ⟨A, Y, _, hbound⟩
  refine IsBigO.of_bound A ((atImInfty_mem _).mpr ⟨Y, fun τ hτ ↦ ?_⟩)
  let φ : ℝ → ℂ := fun x ↦ f (ofComplex ((x : ℂ) + τ.im * Complex.I))
  have hφ : Periodic φ D.width := by
    intro x
    change f (ofComplex (((x + D.width : ℝ) : ℂ) + τ.im * Complex.I)) =
      f (ofComplex ((x : ℂ) + τ.im * Complex.I))
    rw [show (((x + D.width : ℝ) : ℂ) + τ.im * Complex.I) =
      ((x : ℂ) + τ.im * Complex.I) + D.width by push_cast; ring]
    exact hper ((x : ℂ) + τ.im * Complex.I)
  obtain ⟨x, hx, hxval⟩ := hφ.exists_mem_Ico₀ D.width_pos τ.re
  have hzpos : 0 < (((x : ℂ) + τ.im * Complex.I).im) := by simpa using τ.im_pos
  let τ' : ℍ := ⟨(x : ℂ) + τ.im * Complex.I, hzpos⟩
  have hre : τ'.re = x := by simp [τ']
  have him : τ'.im = τ.im := by simp [τ']
  have hself : ofComplex ((τ.re : ℂ) + τ.im * Complex.I) = τ := by
    rw [ofComplex_apply_of_im_pos (by simpa using τ.im_pos)]
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp
  have hrep : ofComplex ((x : ℂ) + τ.im * Complex.I) = τ' := by
    rw [ofComplex_apply_of_im_pos hzpos]
  have heq : f τ = f τ' := by
    simpa only [φ, hself, hrep] using hxval
  change ‖f τ‖ ≤ A * ‖Real.exp (C * τ.im)‖
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), heq]
  exact (hbound τ' (by simpa [him] using hτ) (by simpa [hre] using hx)).trans_eq (by rw [him])

/-- Cancellation of the semisimple monodromy makes every exponential gauge periodic. -/
theorem gauge_periodic {F : ℍ → (ι → ℂ)} (hF : D.HasMonodromy F) (j : ι) :
    Periodic (D.gauge F j ∘ ofComplex) D.width := by
  rw [UpperHalfPlane.periodic_comp_ofComplex_iff]
  intro τ
  simp only [gauge, component, coe_vadd]
  rw [hF τ, D.eigenbasis_monodromy]
  rw [← mul_assoc, ← Complex.exp_add]
  have hw : (D.width : ℂ) ≠ 0 := by exact_mod_cast D.width_pos.ne'
  congr 2
  field_simp [hw]
  ring

/-- Holomorphy of a transformed component implies holomorphy of its exponential gauge. -/
theorem mdiff_gauge {F : ℍ → (ι → ℂ)} {j : ι} (hF : MDiff (D.component F j)) :
    MDiff (D.gauge F j) := by
  have hinner : MDiff fun τ : ℍ ↦
      -(2 * Real.pi * Complex.I * D.shift j * (τ : ℂ) / D.width) := by
    exact ((mdifferentiable_const.mul UpperHalfPlane.mdifferentiable_coe).div
      mdifferentiable_const (fun _ ↦ by exact_mod_cast D.width_pos.ne')).neg
  exact (Complex.differentiable_exp.comp_mdifferentiable hinner).mul hF

/-- Exponential growth of a gauge makes its descended punctured-disc function meromorphic. -/
theorem meromorphicAt_cuspFunction_gauge {F : ℍ → (ι → ℂ)} (hmon : D.HasMonodromy F)
    (hhol : ∀ j, MDiff (D.component F j)) (j : ι) {C : ℝ}
    (hgrowth : D.gauge F j =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    MeromorphicAt (cuspFunction D.width (D.gauge F j)) 0 :=
  UpperHalfPlane.meromorphicAt_cuspFunction_of_isBigO_exp D.width_pos
    (D.gauge_periodic hmon j) (.of_forall (D.mdiff_gauge (hhol j))) hgrowth

/-- A bound stated only on the standard period strip already gives the meromorphic descended
gauge; no global growth hypothesis is needed. -/
theorem meromorphicAt_cuspFunction_gauge_of_strip {F : ℍ → (ι → ℂ)}
    (hmon : D.HasMonodromy F) (hhol : ∀ j, MDiff (D.component F j)) (j : ι) {C : ℝ}
    (hgrowth : D.IsExpBoundedOnStrip (D.gauge F j) C) :
    MeromorphicAt (cuspFunction D.width (D.gauge F j)) 0 :=
  D.meromorphicAt_cuspFunction_gauge hmon hhol j
    (D.isBigO_exp_of_isExpBoundedOnStrip (D.gauge_periodic hmon j) hgrowth)

/-- Native Laurent coefficients of the periodic gauge.  Their definition is independent of any
particular exponential growth bound. -/
def coeff (F : ℍ → (ι → ℂ)) (j : ι) (n : ℤ) : ℂ :=
  (UpperHalfPlane.laurentQExpansion D.width (D.gauge F j)).coeff n

/-- The native Laurent expansion converges to the actual gauge sufficiently high in the upper
half-plane. -/
theorem eventually_hasSum_coeff {F : ℍ → (ι → ℂ)} (hmon : D.HasMonodromy F)
    (hhol : ∀ j, MDiff (D.component F j)) (hgrowth : ∀ j, ∃ C : ℝ,
      D.gauge F j =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) (j : ι) :
    ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun n : ℤ ↦ D.coeff F j n * Function.Periodic.qParam D.width τ ^ n)
        (D.gauge F j τ) := by
  obtain ⟨C, hC⟩ := hgrowth j
  exact UpperHalfPlane.hasSum_laurentQExpansion D.width_pos (D.gauge_periodic hmon j)
    (D.meromorphicAt_cuspFunction_gauge hmon hhol j hC)

/-- After undoing the gauge, the Laurent series is the actual eigenbasis component of `F`. -/
theorem eventually_hasSum_component {F : ℍ → (ι → ℂ)} (hmon : D.HasMonodromy F)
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

/-- The full component expansion from hypotheses stated on a single standard period strip. -/
theorem eventually_hasSum_component_of_strip {F : ℍ → (ι → ℂ)}
    (hmon : D.HasMonodromy F) (hhol : ∀ j, MDiff (D.component F j))
    (hgrowth : ∀ j, ∃ C : ℝ, D.IsExpBoundedOnStrip (D.gauge F j) C) (j : ι) :
    ∀ᶠ τ : ℍ in atImInfty, HasSum
      (fun n : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * D.shift j * (τ : ℂ) / D.width) *
        (D.coeff F j n * Function.Periodic.qParam D.width τ ^ n))
      (D.component F j τ) := by
  apply D.eventually_hasSum_component hmon hhol
  intro k
  obtain ⟨C, hC⟩ := hgrowth k
  exact ⟨C, D.isBigO_exp_of_isExpBoundedOnStrip (D.gauge_periodic hmon k) hC⟩

/-- The final component expansion directly from a uniform exponential bound on the transformed
components on one standard period strip. -/
theorem eventually_hasSum_component_of_componentsStrip {F : ℍ → (ι → ℂ)}
    (hmon : D.HasMonodromy F) (hhol : ∀ j, MDiff (D.component F j)) {C : ℝ}
    (hgrowth : D.AreComponentsExpBoundedOnStrip F C) (j : ι) :
    ∀ᶠ τ : ℍ in atImInfty, HasSum
      (fun n : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * D.shift j * (τ : ℂ) / D.width) *
        (D.coeff F j n * Function.Periodic.qParam D.width τ ^ n))
      (D.component F j τ) :=
  D.eventually_hasSum_component_of_strip hmon hhol
    (fun k ↦ ⟨C + 2 * Real.pi * (D.shift k).re / D.width,
      D.isExpBoundedOnStrip_gauge_of_components hgrowth k⟩) j

/-- A uniform explicit lower support bound for all components.  The sum-of-absolute-orders choice
is deliberately canonical and also works when the index type is empty. -/
def commonLowerBound (F : ℍ → (ι → ℂ)) : ℤ :=
  -∑ j, |(UpperHalfPlane.laurentQExpansion D.width (D.gauge F j)).order|

/-- Every coefficient below `commonLowerBound` vanishes. -/
theorem coeff_eq_zero_of_lt_commonLowerBound (F : ℍ → (ι → ℂ)) (j : ι) {n : ℤ}
    (hn : n < D.commonLowerBound F) : D.coeff F j n = 0 := by
  apply HahnSeries.coeff_eq_zero_of_lt_order
  apply lt_of_lt_of_le hn
  simp only [commonLowerBound]
  have hj : |(UpperHalfPlane.laurentQExpansion D.width (D.gauge F j)).order| ≤
      ∑ k, |(UpperHalfPlane.laurentQExpansion D.width (D.gauge F k)).order| :=
    Finset.single_le_sum (fun k _ ↦ abs_nonneg
      (UpperHalfPlane.laurentQExpansion D.width (D.gauge F k)).order) (Finset.mem_univ j)
  calc
    -∑ k, |(UpperHalfPlane.laurentQExpansion D.width (D.gauge F k)).order| ≤
        -|(UpperHalfPlane.laurentQExpansion D.width (D.gauge F j)).order| := neg_le_neg hj
    _ ≤ (UpperHalfPlane.laurentQExpansion D.width (D.gauge F j)).order := neg_abs_le _

/-- The finite family has a common lower Laurent support bound. -/
theorem exists_common_lowerBound (F : ℍ → (ι → ℂ)) :
    ∃ N : ℤ, ∀ j n, n < N → D.coeff F j n = 0 :=
  ⟨D.commonLowerBound F, fun j _ hn ↦ D.coeff_eq_zero_of_lt_commonLowerBound F j hn⟩

private theorem qExpansion_coeff_unique_of_eventually {f : ℍ → ℂ} {c : ℕ → ℂ} {h : ℝ}
    (hh : 0 < h) (hfanalytic : AnalyticAt ℂ (cuspFunction h f) 0)
    (hf : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun m ↦ c m • Function.Periodic.qParam h τ ^ m) (f τ))
    (m : ℕ) : c m = (UpperHalfPlane.qExpansion h f).coeff m := by
  let g := update (cuspFunction h f) 0 (c 0)
  have hpunct : ∀ᶠ q : ℂ in 𝓝[≠] 0,
      HasSum (fun m ↦ c m • q ^ m) (cuspFunction h f q) := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds 0 one_pos),
      (tendsto_comap_im_ofComplex.comp (Function.Periodic.invQParam_tendsto hh)).eventually hf]
      with q hq hqball hsum
    have hqnorm : ‖q‖ < 1 := by simpa [Metric.mem_ball] using hqball
    have hqim := Function.Periodic.im_invQParam_pos_of_norm_lt_one hh hqnorm (by simpa using hq)
    have hcusp := Function.Periodic.cuspFunction_eq_of_ne_zero h (f ∘ ofComplex) hq
    have hcusp' : cuspFunction h f q = f (ofComplex (Function.Periodic.invQParam h q)) := by
      simpa [UpperHalfPlane.cuspFunction] using hcusp
    rw [hcusp']
    simpa [UpperHalfPlane.ofComplex_apply_of_im_pos hqim,
      Function.Periodic.qParam_right_inv hh.ne' (by simpa using hq)] using hsum
  have hg : HasFPowerSeriesAt g (.ofScalars ℂ c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    rw [eventually_nhdsWithin_iff] at hpunct
    filter_upwards [hpunct] with q hq
    by_cases hq0 : q = 0
    · subst q
      simpa +contextual [g, zero_pow_eq] using hasSum_ite_eq 0 (c 0)
    · simpa [g, update_of_ne hq0, mul_comm] using hq hq0
  have hzero : c 0 = cuspFunction h f 0 := by
    have heq : g =ᶠ[𝓝[≠] 0] cuspFunction h f := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact update_of_ne hq _ _
    have hcont :=
      (hg.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hfanalytic.continuousAt).mp heq
    simpa [g, update_self] using hcont.eq_of_nhds
  have hg' : HasFPowerSeriesAt (cuspFunction h f) (.ofScalars ℂ c) 0 := by
    have hgeq : g = cuspFunction h f := by
      unfold g
      exact update_eq_self_iff.mpr hzero
    rw [hgeq] at hg
    exact hg
  simpa [UpperHalfPlane.qExpansion_coeff, div_eq_mul_inv, mul_comm] using
    congr(FormalMultilinearSeries.coeff
      $(hg'.eq_formalMultilinearSeries hfanalytic.hasFPowerSeriesAt) m)

/-- **Uniqueness on a high half-plane.** Any lower-bounded Laurent series which sums to the
gauge sufficiently high in the upper half-plane has the native Laurent coefficients. -/
theorem coeff_unique_of_eventually {F : ℍ → (ι → ℂ)} (j : ι)
    (hmero : MeromorphicAt (cuspFunction D.width (D.gauge F j)) 0) {k : ℕ}
    (hk : ((-k : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (cuspFunction D.width (D.gauge F j)) 0)
    {c : ℤ → ℂ} (hc : ∀ n < -(k : ℤ), c n = 0)
    (hsum : ∀ᶠ τ : ℍ in atImInfty, HasSum
      (fun n : ℤ ↦ c n * Function.Periodic.qParam D.width τ ^ n) (D.gauge F j τ))
    (n : ℤ) : c n = D.coeff F j n := by
  by_cases hn : n < -(k : ℤ)
  · rw [hc n hn, coeff, UpperHalfPlane.laurentQExpansion_coeff_eq_zero_of_lt_neg hk hn]
  · let m := (n + k).toNat
    have hm : (m : ℤ) - k = n := by
      simp only [m]
      omega
    rw [← hm, coeff, UpperHalfPlane.laurentQExpansion_coeff_natCast_sub D.width_pos hmero hk]
    refine qExpansion_coeff_unique_of_eventually (c := fun m : ℕ ↦ c ((m : ℤ) - k)) D.width_pos
      (UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hmero hk) ?_ m
    filter_upwards [hsum] with τ hs
    have hs' := (hasSum_int_iff_natCast_sub fun n hn ↦ by rw [hc n hn, zero_mul]).mp hs
    simpa only [smul_eq_mul, zpow_natCast, mul_comm] using
      (hasSum_mul_zpow_natCast_sub_iff
        (Function.Periodic.qParam_ne_zero τ) (k : ℤ)).mp hs'

/-- **Uniqueness of the actual coefficients.** The everywhere-convergent form is a convenience
specialization of high-half-plane uniqueness. -/
theorem coeff_unique {F : ℍ → (ι → ℂ)} (j : ι)
    (hmero : MeromorphicAt (cuspFunction D.width (D.gauge F j)) 0) {k : ℕ}
    (hk : ((-k : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (cuspFunction D.width (D.gauge F j)) 0)
    {c : ℤ → ℂ} (hc : ∀ n < -(k : ℤ), c n = 0)
    (hsum : ∀ τ : ℍ, HasSum
      (fun n : ℤ ↦ c n * Function.Periodic.qParam D.width τ ^ n) (D.gauge F j τ))
    (n : ℤ) : c n = D.coeff F j n :=
  D.coeff_unique_of_eventually j hmero hk hc (.of_forall hsum) n

/-- **Local uniform convergence certificate.**  After the finite Laurent shift `q^k`, the
descended gauge is represented by a power series whose partial sums converge locally uniformly
on an actual disc about the cusp.  The displayed Laurent identity ties that uniformly convergent
power series to `coeff`; pulling the disc back by `qParam` is the sufficiently high half-plane.
-/
theorem exists_locallyUniform_twistedExpansion {F : ℍ → (ι → ℂ)} (j : ι)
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

/-- Extra datum supplied by a positive invariant Hermitian form: all normalized logarithms may be
chosen real.  This is intentionally separate from the general complex-shift theory. -/
def HasRealShifts : Prop := ∀ j, (D.shift j).im = 0

/-- The exact norm-square properties of a supplied positive Hermitian form needed at the cusp.
This interface avoids choosing coordinates for the form: its diagonal is nonnegative and
definite, scales by the squared complex norm, and is preserved by monodromy. -/
def PreservesPositiveHermitianNorm : Prop :=
  ∃ H : (ι → ℂ) → ℝ,
    (∀ v, 0 ≤ H v) ∧
    (∀ v, H v = 0 ↔ v = 0) ∧
    (∀ c : ℂ, ∀ v, H (c • v) = ‖c‖ ^ 2 * H v) ∧
    (∀ v, H (D.monodromy v) = H v)

/-- Unimodular eigenvalues force the chosen normalized logarithms to be real.  Preservation by a
positive definite Hermitian form supplies the norm-one premise for every eigenspace. -/
theorem shift_im_eq_zero_of_norm_exp_eq_one (j : ι)
    (hunitary : ‖Complex.exp (2 * Real.pi * Complex.I * D.shift j)‖ = 1) :
    (D.shift j).im = 0 := by
  rw [Complex.norm_exp] at hunitary
  have hre : (2 * (Real.pi : ℂ) * Complex.I * D.shift j).re =
      -2 * Real.pi * (D.shift j).im := by
    simp
  rw [hre, Real.exp_eq_one_iff] at hunitary
  nlinarith [Real.pi_pos]

/-- A norm-one eigenvalue condition on every eigenspace supplies real normalized shifts. -/
theorem hasRealShifts_of_norm_exp_eq_one
    (hunitary : ∀ j, ‖Complex.exp (2 * Real.pi * Complex.I * D.shift j)‖ = 1) :
    D.HasRealShifts := fun j ↦ D.shift_im_eq_zero_of_norm_exp_eq_one j (hunitary j)

/-- Monodromy preserving a supplied positive Hermitian norm forces every eigenvalue to have norm
one, hence the normalized complex shifts are actually real. -/
theorem hasRealShifts_of_preservesPositiveHermitianNorm
    (hunitary : D.PreservesPositiveHermitianNorm) : D.HasRealShifts := by
  classical
  rcases hunitary with ⟨H, hnonneg, hdef, hsmul, hinv⟩
  apply D.hasRealShifts_of_norm_exp_eq_one
  intro j
  let e : ι → ℂ := Pi.single j 1
  let v : ι → ℂ := D.eigenbasis.symm e
  have he_ne : e ≠ 0 := by
    intro he
    have hzero : e j = 0 := congrFun he j
    have hone : e j = 1 := by simp [e]
    exact one_ne_zero (hone.symm.trans hzero)
  have hv_ne : v ≠ 0 := by
    intro hv
    apply he_ne
    calc
      e = D.eigenbasis v := by simp [v]
      _ = 0 := by rw [hv]; simp
  have heigen : D.monodromy v =
      Complex.exp (2 * Real.pi * Complex.I * D.shift j) • v := by
    apply D.eigenbasis.injective
    funext k
    rw [D.eigenbasis_monodromy]
    rw [map_smul]
    simp only [v, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hjk : j = k
    · subst k
      rfl
    · simp [e, hjk]
  have hH_ne : H v ≠ 0 := fun h ↦ hv_ne ((hdef v).mp h)
  have hH_pos : 0 < H v := lt_of_le_of_ne (hnonneg v) (Ne.symm hH_ne)
  have hsq : ‖Complex.exp (2 * Real.pi * Complex.I * D.shift j)‖ ^ 2 = 1 := by
    have h := hinv v
    rw [heigen, hsmul] at h
    nlinarith
  nlinarith [norm_nonneg (Complex.exp (2 * Real.pi * Complex.I * D.shift j))]

end SemisimpleCuspData

end TauCeti
