/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
public import TauCeti.NumberTheory.ModularForms.QExpansion.Growth
public import TauCeti.NumberTheory.ModularForms.QExpansion.LaurentUniqueness
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Semisimple vector-valued Laurent expansions at a cusp

For a vector-valued function satisfying the cusp translation law, the chosen eigenbasis
gives scalar components. Multiplying the `j`-th component by `exp (-2π i r_j τ / w)`, where
`r_j` is its normalized logarithmic shift and `w` is the cusp width, gives a periodic gauge.
If the component is holomorphic sufficiently high in the upper half-plane and the gauge
has exponential growth there, its descended cusp function is meromorphic at zero and its
Laurent expansion converges to the gauge sufficiently high. Undoing the exponential factor
gives the shifted expansion of the component.

The stored shifts can be complex. A monodromy-invariant definite function with norm-square
scaling implies that these shifts are real. The diagonal of an invariant positive-definite
Hermitian form supplies such a function.

The expansion convention follows Knopp–Mason, §2.2, Lemma 2.1, Theorem 2.2, and Lemma 2.3. Their
general formulas include Jordan-polynomial terms, which semisimplicity removes here. The
exponential-growth hypothesis used here to obtain finite lower support is an additional assumption.

## References

* Marvin Knopp and Geoffrey Mason, *Logarithmic vector-valued modular forms*,
  [arXiv:0910.3976v1](https://arxiv.org/abs/0910.3976v1), §2.2, Lemma 2.1 (p. 4),
  Theorem 2.2 and Lemma 2.3 (p. 5), and equations (12)–(13) (p. 6).

## Main declarations

* `TauCeti.SemisimpleCuspData`: semisimple monodromy with normalized complex shifts.
* `TauCeti.SemisimpleCuspData.gauge_periodic`: the actual monodromy cancellation.
* `TauCeti.SemisimpleCuspData.meromorphicAt_cuspFunction_gauge`: meromorphy at zero from
  the translation law, eventual component holomorphy, and exponential gauge growth.
* `TauCeti.SemisimpleCuspData.coeff`: canonical scalar Laurent coefficients of the gauge.
* `TauCeti.SemisimpleCuspData.eventually_hasSum_coeff`: Laurent convergence under the same
  translation, holomorphy, and growth hypotheses.
* `TauCeti.SemisimpleCuspData.eventually_hasSum_component_of_isExpBoundedOnStrip_component`:
  the shifted expansion under the translation law, eventual component holomorphy,
  and exponential growth of the component on one standard period strip.
* `TauCeti.SemisimpleCuspData.eventually_hasSum_component_of_isExpBoundedOnStrip_gauge`:
  the shifted expansion when the bound on the standard strip is on the gauge.
* `TauCeti.SemisimpleCuspData.exists_common_lowerBound`: a common finite lower support bound for
  all components, including repeated eigenvalues and the zero-dimensional case.
-/

public noncomputable section

open Asymptotics Filter Function Set UpperHalfPlane
open scoped Manifold Topology

namespace TauCeti

/-- Semisimple translation data at a cusp of positive width.  The linear equivalence is
the chosen eigenbasis `P`; `eigenbasis_monodromy` is the diagonalization identity. -/
structure SemisimpleCuspData (ι : Type*) where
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

variable {ι : Type*} (D : SemisimpleCuspData ι)

/-- The `j`-th component after applying the chosen eigenbasis. -/
def component (F : ℍ → (ι → ℂ)) (j : ι) (τ : ℍ) : ℂ := D.eigenbasis (F τ) j

/-- The `j`-th eigenbasis component of `F` multiplied by the inverse exponential
factor `exp (-2π i r_j τ / w)`. It is periodic of period `D.width` when `D.HasMonodromy F`. -/
def gauge (F : ℍ → (ι → ℂ)) (j : ι) (τ : ℍ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I * D.shift j * (τ : ℂ) / D.width)) * D.component F j τ

/-- The actual vector-valued translation law at the cusp. -/
def HasMonodromy (F : ℍ → (ι → ℂ)) : Prop :=
  ∀ τ : ℍ, F (D.width +ᵥ τ) = D.monodromy (F τ)

/-- A uniform exponential bound for every transformed component on one standard period strip. -/
def AreComponentsExpBoundedOnStrip (F : ℍ → (ι → ℂ)) (C : ℝ) : Prop :=
  ∃ A Y : ℝ, 0 ≤ A ∧ ∀ (j : ι) (τ : ℍ), Y ≤ τ.im → τ.re ∈ Ico 0 D.width →
    ‖D.component F j τ‖ ≤ A * Real.exp (C * τ.im)

/-- Evaluation of an eigenbasis component. -/
@[simp] theorem component_apply (F : ℍ → (ι → ℂ)) (j : ι) (τ : ℍ) :
    D.component F j τ = D.eigenbasis (F τ) j := by rfl

/-- The gauge at `τ` equals the `j`-th eigenbasis component at `τ` times
`exp (-2π i r_j τ / w)`. -/
theorem gauge_apply (F : ℍ → (ι → ℂ)) (j : ι) (τ : ℍ) :
    D.gauge F j τ =
      Complex.exp (-(2 * Real.pi * Complex.I * D.shift j * (τ : ℂ) / D.width)) *
        D.component F j τ := by rfl

/-- The monodromy predicate is precisely the vector-valued translation law. -/
theorem hasMonodromy_iff {F : ℍ → (ι → ℂ)} :
    D.HasMonodromy F ↔ ∀ τ : ℍ, F (D.width +ᵥ τ) = D.monodromy (F τ) := Iff.rfl

/-- A uniform component strip bound consists of one common constant and starting height. -/
theorem areComponentsExpBoundedOnStrip_iff {F : ℍ → (ι → ℂ)} {C : ℝ} :
    D.AreComponentsExpBoundedOnStrip F C ↔
      ∃ A Y : ℝ, 0 ≤ A ∧ ∀ (j : ι) (τ : ℍ), Y ≤ τ.im → τ.re ∈ Ico 0 D.width →
        ‖D.component F j τ‖ ≤ A * Real.exp (C * τ.im) := Iff.rfl

/-- A component bound on the standard strip gives the required gauge bound there.  Complex shifts
are retained: their real parts alter the height rate and their imaginary parts contribute only a
bounded factor because `0 ≤ Re τ < width`. -/
theorem isExpBoundedOnStrip_gauge_of_component {F : ℍ → (ι → ℂ)} {C : ℝ}
    (j : ι)
    (hbound : UpperHalfPlane.IsExpBoundedOnStrip D.width (D.component F j) C) :
    UpperHalfPlane.IsExpBoundedOnStrip D.width (D.gauge F j)
      (C + 2 * Real.pi * (D.shift j).re / D.width) := by
  obtain ⟨A, Y, hbound⟩ := UpperHalfPlane.isExpBoundedOnStrip_iff.mp hbound
  refine UpperHalfPlane.isExpBoundedOnStrip_iff.mpr
    ⟨|A| * Real.exp (2 * Real.pi * |(D.shift j).im|), Y, fun τ hY hτ ↦ ?_⟩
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
    simp only [Complex.neg_re, Complex.div_ofReal_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, add_zero, zero_add, mul_one]
    norm_num
    ring
  rw [gauge, norm_mul, Complex.norm_exp, hre]
  calc
    Real.exp (2 * Real.pi * ((D.shift j).re * τ.im / D.width +
        (D.shift j).im * (τ.re / D.width))) * ‖D.component F j τ‖ ≤
        Real.exp (2 * Real.pi * ((D.shift j).re * τ.im / D.width +
          |(D.shift j).im|)) * (|A| * Real.exp (C * τ.im)) := by
      gcongr
      exact (hbound τ hY hτ).trans
        (mul_le_mul_of_nonneg_right (le_abs_self A) (Real.exp_pos _).le)
    _ = |A| * Real.exp (2 * Real.pi * ((D.shift j).re * τ.im / D.width +
        |(D.shift j).im|) + C * τ.im) := by
      rw [Real.exp_add]
      ring
    _ = |A| * Real.exp (2 * Real.pi * |(D.shift j).im| +
        (C + 2 * Real.pi * (D.shift j).re / D.width) * τ.im) := by
      congr 2
      ring
    _ = (|A| * Real.exp (2 * Real.pi * |(D.shift j).im|)) *
        Real.exp ((C + 2 * Real.pi * (D.shift j).re / D.width) * τ.im) := by
      rw [Real.exp_add]
      ring

/-- The gauge of a component of a function satisfying the cusp translation law
is periodic of period `D.width`. -/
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

/-- Holomorphy at a point of a transformed component gives holomorphy of its gauge there. -/
theorem mdifferentiableAt_gauge {F : ℍ → (ι → ℂ)} {j : ι} {τ : ℍ}
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D.component F j) τ) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D.gauge F j) τ := by
  have hinner : MDiff fun τ : ℍ ↦
      -(2 * Real.pi * Complex.I * D.shift j * (τ : ℂ) / D.width) := by
    exact ((mdifferentiable_const.mul UpperHalfPlane.mdifferentiable_coe).div
      mdifferentiable_const (fun _ ↦ by exact_mod_cast D.width_pos.ne')).neg
  exact ((Complex.differentiable_exp.comp_mdifferentiable hinner) τ).mul hF

/-- Under the cusp translation law, eventual holomorphy of the component and
exponential growth of its gauge give meromorphy at zero of the descended cusp function. -/
theorem meromorphicAt_cuspFunction_gauge {F : ℍ → (ι → ℂ)} (hmon : D.HasMonodromy F)
    (j : ι)
    (hhol : ∀ᶠ τ in atImInfty, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D.component F j) τ) {C : ℝ}
    (hgrowth : D.gauge F j =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    MeromorphicAt (cuspFunction D.width (D.gauge F j)) 0 :=
  UpperHalfPlane.meromorphicAt_cuspFunction_of_isBigO_exp D.width_pos
    (D.gauge_periodic hmon j) (hhol.mono fun _ hτ ↦ D.mdifferentiableAt_gauge hτ) hgrowth

/-- Under the cusp translation law, eventual holomorphy of the component and an exponential
bound on its gauge on the standard strip give meromorphy at zero after cusp descent. -/
theorem meromorphicAt_cuspFunction_gauge_of_isExpBoundedOnStrip {F : ℍ → (ι → ℂ)}
    (hmon : D.HasMonodromy F) (j : ι)
    (hhol : ∀ᶠ τ in atImInfty, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D.component F j) τ) {C : ℝ}
    (hgrowth : UpperHalfPlane.IsExpBoundedOnStrip D.width (D.gauge F j) C) :
    MeromorphicAt (cuspFunction D.width (D.gauge F j)) 0 :=
  D.meromorphicAt_cuspFunction_gauge hmon j hhol
    (UpperHalfPlane.isBigO_exp_of_isExpBoundedOnStrip D.width_pos
      (D.gauge_periodic hmon j) hgrowth)

/-- The coefficient at integer index `n` of the canonical scalar Laurent series of the gauge.
The definition takes no monodromy, holomorphy, or growth hypotheses. -/
def coeff (F : ℍ → (ι → ℂ)) (j : ι) (n : ℤ) : ℂ :=
  (UpperHalfPlane.laurentQExpansion D.width (D.gauge F j)).coeff n

/-- The coefficient API agrees with the canonical scalar Laurent expansion. -/
@[simp] theorem coeff_eq (F : ℍ → (ι → ℂ)) (j : ι) (n : ℤ) :
    D.coeff F j n = (UpperHalfPlane.laurentQExpansion D.width (D.gauge F j)).coeff n := by rfl

/-- Under the cusp translation law, eventual component holomorphy and exponential
gauge growth give convergence of the Laurent series to the gauge sufficiently high. -/
theorem eventually_hasSum_coeff {F : ℍ → (ι → ℂ)} (hmon : D.HasMonodromy F)
    (j : ι)
    (hhol : ∀ᶠ τ in atImInfty, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D.component F j) τ)
    (hgrowth : ∃ C : ℝ, D.gauge F j =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun n : ℤ ↦ D.coeff F j n * Function.Periodic.qParam D.width τ ^ n)
        (D.gauge F j τ) := by
  obtain ⟨C, hC⟩ := hgrowth
  exact UpperHalfPlane.hasSum_laurentQExpansion D.width_pos (D.gauge_periodic hmon j)
    (D.meromorphicAt_cuspFunction_gauge hmon j hhol hC)

/-- Under the cusp translation law, eventual component holomorphy and exponential
gauge growth give convergence of the shifted Laurent series to the component sufficiently high. -/
theorem eventually_hasSum_component {F : ℍ → (ι → ℂ)} (hmon : D.HasMonodromy F)
    (j : ι)
    (hhol : ∀ᶠ τ in atImInfty, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D.component F j) τ)
    (hgrowth : ∃ C : ℝ, D.gauge F j =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    ∀ᶠ τ : ℍ in atImInfty, HasSum
      (fun n : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * D.shift j * (τ : ℂ) / D.width) *
        (D.coeff F j n * Function.Periodic.qParam D.width τ ^ n))
      (D.component F j τ) := by
  filter_upwards [D.eventually_hasSum_coeff hmon j hhol hgrowth] with τ hτ
  convert hτ.mul_left
    (Complex.exp (2 * Real.pi * Complex.I * D.shift j * (τ : ℂ) / D.width)) using 1
  simp only [gauge]
  rw [← mul_assoc, ← Complex.exp_add]
  simp

/-- Under the cusp translation law, eventual holomorphy of the component and an exponential
bound on its gauge on the standard strip give the shifted expansion sufficiently high. -/
theorem eventually_hasSum_component_of_isExpBoundedOnStrip_gauge {F : ℍ → (ι → ℂ)}
    (hmon : D.HasMonodromy F) (j : ι)
    (hhol : ∀ᶠ τ in atImInfty, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D.component F j) τ)
    (hgrowth : ∃ C : ℝ, UpperHalfPlane.IsExpBoundedOnStrip D.width (D.gauge F j) C) :
    ∀ᶠ τ : ℍ in atImInfty, HasSum
      (fun n : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * D.shift j * (τ : ℂ) / D.width) *
        (D.coeff F j n * Function.Periodic.qParam D.width τ ^ n))
      (D.component F j τ) := by
  obtain ⟨C, hC⟩ := hgrowth
  exact D.eventually_hasSum_component hmon j hhol
    ⟨C, UpperHalfPlane.isBigO_exp_of_isExpBoundedOnStrip D.width_pos
      (D.gauge_periodic hmon j) hC⟩

/-- Under the cusp translation law, eventual holomorphy and an exponential bound on the
component on the standard strip give its shifted expansion sufficiently high. -/
theorem eventually_hasSum_component_of_isExpBoundedOnStrip_component {F : ℍ → (ι → ℂ)}
    (hmon : D.HasMonodromy F) (j : ι)
    (hhol : ∀ᶠ τ in atImInfty, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D.component F j) τ) {C : ℝ}
    (hgrowth : UpperHalfPlane.IsExpBoundedOnStrip D.width (D.component F j) C) :
    ∀ᶠ τ : ℍ in atImInfty, HasSum
      (fun n : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * D.shift j * (τ : ℂ) / D.width) *
        (D.coeff F j n * Function.Periodic.qParam D.width τ ^ n))
      (D.component F j τ) :=
  D.eventually_hasSum_component_of_isExpBoundedOnStrip_gauge hmon j hhol
    ⟨C + 2 * Real.pi * (D.shift j).re / D.width,
      D.isExpBoundedOnStrip_gauge_of_component j hgrowth⟩

/-- A uniform explicit lower support bound for all components.  The sum-of-absolute-orders choice
is deliberately canonical and also works when the index type is empty. -/
def commonLowerBound [Fintype ι] (F : ℍ → (ι → ℂ)) : ℤ :=
  -∑ j, |(UpperHalfPlane.laurentQExpansion D.width (D.gauge F j)).order|

/-- The canonical common lower support bound is the negative sum of absolute orders. -/
theorem commonLowerBound_eq [Fintype ι] (F : ℍ → (ι → ℂ)) :
    D.commonLowerBound F =
      -∑ j, |(UpperHalfPlane.laurentQExpansion D.width (D.gauge F j)).order| := by rfl

/-- Every coefficient below `commonLowerBound` vanishes. -/
theorem coeff_eq_zero_of_lt_commonLowerBound [Fintype ι] (F : ℍ → (ι → ℂ)) (j : ι) {n : ℤ}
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
theorem exists_common_lowerBound [Finite ι] (F : ℍ → (ι → ℂ)) :
    ∃ N : ℤ, ∀ j n, n < N → D.coeff F j n = 0 := by
  let : Fintype ι := Fintype.ofFinite ι
  exact ⟨D.commonLowerBound F, fun j _ hn ↦ D.coeff_eq_zero_of_lt_commonLowerBound F j hn⟩

/-- Every normalized shift stored in `D` has zero imaginary part. -/
def HasRealShifts : Prop := ∀ j, (D.shift j).im = 0

/-- There exists a nonnegative real-valued function `H` that vanishes exactly at zero, is
invariant under monodromy, and satisfies `H (c • v) = ‖c‖² * H v`. The real diagonal
of a monodromy-invariant positive-definite Hermitian form is one example. -/
def HasInvariantDefiniteNormSq : Prop :=
  ∃ H : (ι → ℂ) → ℝ,
    (∀ v, 0 ≤ H v) ∧
    (∀ v, H v = 0 ↔ v = 0) ∧
    (∀ c : ℂ, ∀ v, H (c • v) = ‖c‖ ^ 2 * H v) ∧
    (∀ v, H (D.monodromy v) = H v)

/-- The real-shift predicate is coordinatewise vanishing of imaginary parts. -/
theorem hasRealShifts_iff : D.HasRealShifts ↔ ∀ j, (D.shift j).im = 0 := Iff.rfl

/-- Characterization by the existence of a nonnegative definite real-valued function
with norm-square scaling and monodromy invariance. -/
theorem hasInvariantDefiniteNormSq_iff :
    D.HasInvariantDefiniteNormSq ↔ ∃ H : (ι → ℂ) → ℝ,
      (∀ v, 0 ≤ H v) ∧ (∀ v, H v = 0 ↔ v = 0) ∧
      (∀ c : ℂ, ∀ v, H (c • v) = ‖c‖ ^ 2 * H v) ∧
      (∀ v, H (D.monodromy v) = H v) := Iff.rfl

/-- A norm-one eigenvalue condition on every eigenspace supplies real normalized shifts. -/
theorem hasRealShifts_of_norm_exp_eq_one
    (hunitary : ∀ j, ‖Complex.exp (2 * Real.pi * Complex.I * D.shift j)‖ = 1) :
    D.HasRealShifts := fun j ↦ Complex.norm_exp_two_pi_mul_I_mul_eq_one_iff.mp (hunitary j)

/-- A monodromy-invariant definite function with norm-square scaling forces the stored
shifts to be real, through the norm-one condition on each eigenvalue. -/
theorem hasRealShifts_of_hasInvariantDefiniteNormSq
    (hunitary : D.HasInvariantDefiniteNormSq) : D.HasRealShifts := by
  classical
  rcases hunitary with ⟨H, hnonneg, hdef, hsmul, hinv⟩
  apply D.hasRealShifts_of_norm_exp_eq_one
  intro j
  let e : ι → ℂ := Pi.single j 1
  let v : ι → ℂ := D.eigenbasis.symm e
  have he_ne : e ≠ 0 := by simp [e]
  have hv_ne : v ≠ 0 := D.eigenbasis.symm.map_ne_zero_iff.mpr he_ne
  have heigen : D.monodromy v =
      Complex.exp (2 * Real.pi * Complex.I * D.shift j) • v := by
    apply D.eigenbasis.injective
    funext k
    rw [D.eigenbasis_monodromy]
    rw [map_smul]
    simp only [v, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hjk : j = k
    · subst k
      simp [e]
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
