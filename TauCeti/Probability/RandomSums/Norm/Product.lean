/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm.Double
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.Probability.RandomSums.Norm.Index

/-!
# Random norms of arrays with products of several independent families

For an array `x : (Fin d → ι) → E` indexed by `d`-tuples,
`MeasureTheory.Measure.productNorm ν s x` is the extended Lˢ norm of the random sum
`∑ i, (∏ j, ε j (i j)) • x i`, where `(ε j k)_{k : ι}` for `j : Fin d` are `d` independent
families of independent coefficients of law `ν`. One family gives the random norm
`MeasureTheory.Measure.lawNorm` (`MeasureTheory.Measure.productNorm_fin_one`), and two families
give the double random sums of `MeasureTheory.Measure.doubleNorm`.

The basic tool is Fubini's theorem in the first family
(`MeasureTheory.Measure.productNorm_succ`): the product norm with `d + 1` families is the Lˢ norm,
over the first family `a`, of the product norms with `d` families of the arrays
`i ↦ ∑ k, a k • x (Fin.cons k i)`. Comparing the random norms at the two levels of this formula
lets one merge two families at a time.

For a unimodular probability law, an array supported on a single two-dimensional slice, where
all but the first two indices are fixed, has the double random norm of that slice
(`MeasureTheory.Measure.productNorm_extend_cons_cons_const`): the coefficients of the fixed
indices only multiply the random sum by a scalar of modulus one.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.5.a, pp. 130–135.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 E ι : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
  {ν : Measure 𝕜} {s : ℝ≥0∞} {d : ℕ}

/-- The extended Lˢ norm of the random sum `∑ i, (∏ j, ε j (i j)) • x i` of an array indexed by
`d`-tuples, where `(ε j k)_{k : ι}` for `j : Fin d` are `d` independent families of independent
coefficients of law `ν`. -/
def productNorm (ν : Measure 𝕜) (s : ℝ≥0∞) (x : (Fin d → ι) → E) : ℝ≥0∞ :=
  eLpNorm (fun z : Fin d → ι → 𝕜 ↦ ∑ i, (∏ j, z j (i j)) • x i) s
    (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ ν)

/-- The product-measure formula for the random norm with products of several families. -/
theorem productNorm_def (ν : Measure 𝕜) (s : ℝ≥0∞) (x : (Fin d → ι) → E) :
    productNorm ν s x =
      eLpNorm (fun z : Fin d → ι → 𝕜 ↦ ∑ i, (∏ j, z j (i j)) • x i) s
        (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ ν) := (rfl)

/-- The zero array has product random norm zero at every exponent. -/
@[simp]
theorem productNorm_zero : productNorm ν s (0 : (Fin d → ι) → E) = 0 := by
  simp [productNorm_def]

section Measurable

variable [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]

/-- The random sum `∑ i, (∏ j, z j (i j)) • x i` is strongly measurable as a function of the
coefficients of all families. -/
theorem _root_.MeasureTheory.stronglyMeasurable_sum_prod_smul (x : (Fin d → ι) → E) :
    StronglyMeasurable (fun z : Fin d → ι → 𝕜 ↦ ∑ i, (∏ j, z j (i j)) • x i) :=
  (by fun_prop : Continuous fun z : Fin d → ι → 𝕜 ↦ ∑ i, (∏ j, z j (i j)) • x i).stronglyMeasurable

/-- One family: the product random norm is the random norm of the array as a tuple. -/
theorem productNorm_fin_one (x : (Fin 1 → ι) → E) : productNorm ν s x = lawNorm ν s x := by
  let e := Equiv.funUnique (Fin 1) ι
  have h := eLpNorm_comp_measurePreserving (p := s)
    (Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
      (measurable_pi_apply k).stronglyMeasurable.smul_const (x (e.symm k))).aestronglyMeasurable
    (measurePreserving_funUnique (Measure.pi fun _ : ι ↦ ν) (Fin 1))
  rw [← lawNorm_comp_equiv e.symm x, lawNorm_def]
  simp only [Function.comp_apply]
  rw [← h, productNorm_def]
  congr 1
  funext z
  simp only [Fin.prod_univ_one, Function.comp_apply, MeasurableEquiv.funUnique_apply]
  exact (e.symm.sum_comp fun i ↦ z 0 (i 0) • x i).symm

/-- The product random norms of the arrays `i ↦ ∑ k, a k • x (Fin.cons k i)` depend measurably on
the coefficients `a` of the first family. -/
theorem measurable_productNorm_sum_smul_cons [SigmaFinite ν] (x : (Fin (d + 1) → ι) → E) :
    Measurable fun a : ι → 𝕜 ↦
      productNorm ν s fun i : Fin d → ι ↦ ∑ k, a k • x (Fin.cons k i) := by
  have hf : Measurable fun w : (ι → 𝕜) × (Fin d → ι → 𝕜) ↦
      ‖∑ i : Fin d → ι, (∏ j, w.2 j (i j)) • ∑ k, w.1 k • x (Fin.cons k i)‖ₑ :=
    (by fun_prop : Continuous fun w : (ι → 𝕜) × (Fin d → ι → 𝕜) ↦
      ‖∑ i : Fin d → ι, (∏ j, w.2 j (i j)) • ∑ k, w.1 k • x (Fin.cons k i)‖ₑ).measurable
  convert hf.eLpNorm_prod_right (p := s)
    (ν := Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : ι ↦ ν) using 1
  funext a
  rw [productNorm_def, eLpNorm_eNorm _ (by fun_prop)]

/-- **Fubini in the first family.** The product random norm with `d + 1` families is the Lˢ norm,
over the coefficients `a` of the first family, of the product random norms with `d` families of
the arrays `i ↦ ∑ k, a k • x (Fin.cons k i)`, at every exponent. -/
theorem productNorm_succ [SigmaFinite ν] (x : (Fin (d + 1) → ι) → E) :
    productNorm ν s x = eLpNorm (fun a : ι → 𝕜 ↦
      productNorm ν s fun i : Fin d → ι ↦ ∑ k, a k • x (Fin.cons k i)) s
        (Measure.pi fun _ : ι ↦ ν) := by
  set μ := Measure.pi fun _ : ι ↦ ν
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ι → 𝕜) 0
  have he : MeasurePreserving e.symm (μ.prod (Measure.pi fun _ : Fin d ↦ μ))
      (Measure.pi fun _ : Fin (d + 1) ↦ μ) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ μ) 0).symm
  have hF := (stronglyMeasurable_sum_prod_smul (𝕜 := 𝕜) x).aestronglyMeasurable
    (μ := Measure.pi fun _ : Fin (d + 1) ↦ μ)
  rw [productNorm_def, ← eLpNorm_comp_measurePreserving hF he,
    TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (hF.comp_measurePreserving he)]
  congr 1
  funext a
  rw [productNorm_def]
  congr 1
  funext z
  have hcons : e.symm (a, z) = Fin.cons a z := by simp [e, MeasurableEquiv.piFinSuccAbove]
  -- Split each `d + 1`-tuple into its first entry and its tail.
  rw [Function.comp_apply, hcons, ← (Fin.consEquiv fun _ : Fin (d + 1) ↦ ι).sum_comp,
    Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm (a _)]

end Measurable

section UnitLaw

variable [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜] [IsProbabilityMeasure ν]

omit [Fintype ι] in
/-- The embedding of a two-dimensional array into the slice of `d + 2`-tuples whose remaining
indices all equal `c`. -/
private theorem injective_cons_cons_const (c : ι) :
    Function.Injective fun p : ι × ι ↦ (Fin.cons p.1 (Fin.cons p.2 fun _ : Fin d ↦ c) :
      Fin (d + 2) → ι) := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Fin.cons_zero] at h0
  simp only [show (1 : Fin (d + 2)) = Fin.succ 0 from rfl, Fin.cons_succ, Fin.cons_zero] at h1
  exact Prod.ext h0 h1

/-- **Slices.** For a unimodular probability law, an array indexed by `d + 2`-tuples and
supported on the slice where all indices after the first two equal `c` has the double random
norm of that slice, at every exponent. -/
theorem productNorm_extend_cons_cons_const (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (c : ι) (y : ι × ι → E) :
    productNorm ν s (Function.extend
      (fun p : ι × ι ↦ (Fin.cons p.1 (Fin.cons p.2 fun _ : Fin d ↦ c) : Fin (d + 2) → ι))
      y 0) = doubleNorm ν s y := by
  classical
  set φ : ι × ι → Fin (d + 2) → ι := fun p ↦ Fin.cons p.1 (Fin.cons p.2 fun _ : Fin d ↦ c)
  have hφ : Function.Injective φ := injective_cons_cons_const c
  set μ := Measure.pi fun _ : ι ↦ ν
  set P := Measure.pi fun _ : Fin (d + 2) ↦ μ
  -- The coefficients of the first two families are distributed as the row and column
  -- coefficients of a double random sum.
  let emb : Fin 2 ↪ Fin (d + 2) := Fin.castLEEmb (by omega)
  have hπ : MeasurePreserving (fun z : Fin (d + 2) → ι → 𝕜 ↦ (z 0, z 1)) P (μ.prod μ) := by
    have h₁ := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin (d + 2) ↦ μ) emb
    have h₂ := measurePreserving_piFinTwo (fun _ : Fin 2 ↦ μ)
    convert h₂.comp h₁ using 1
    funext z
    rfl
  set D : (ι → 𝕜) × (ι → 𝕜) → E := fun w ↦ ∑ i, ∑ j, (w.1 i * w.2 j) • y (i, j)
  have hD : AEStronglyMeasurable D (μ.prod μ) :=
    (stronglyMeasurable_sum_sum_mul_smul y).aestronglyMeasurable
  -- The coefficients of the fixed indices multiply the double random sum by a unimodular scalar.
  have hunit : ∀ᵐ z ∂P, ∀ j k, ‖z j k‖ = 1 :=
    Measure.ae_pi_of_ae fun _ ↦ Measure.ae_pi_of_ae fun _ ↦ hν
  have hsum (z : Fin (d + 2) → ι → 𝕜) :
      ∑ i, (∏ j, z j (i j)) • Function.extend φ y 0 i =
        (∏ j : Fin d, z j.succ.succ c) • D (z 0, z 1) := by
    rw [← Fintype.sum_of_injective φ hφ (fun p ↦ (∏ j, z j (φ p j)) • y p) _
      (fun i hi ↦ by rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, smul_zero])
      (fun p ↦ by rw [hφ.extend_apply])]
    simp only [φ, D, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one,
      Fintype.sum_prod_type, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    ring
  rw [productNorm_def, doubleNorm_def, ← eLpNorm_comp_measurePreserving hD hπ]
  refine eLpNorm_congr_eNorm_ae (stronglyMeasurable_sum_prod_smul _).aestronglyMeasurable
    (hD.comp_measurePreserving hπ) ?_
  filter_upwards [hunit] with z hz
  have hw : ‖∏ j : Fin d, z j.succ.succ c‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun j _ ↦ hz _ _
  rw [hsum, eNorm_smul, Function.comp_apply, ← ofReal_norm, hw, ENNReal.ofReal_one, one_mul]

/-- An array of a two-dimensional slice of `d + 2`-tuples, extended by zero, has the random norm
of the slice, for a probability coefficient law and at every exponent. -/
@[simp]
theorem lawNorm_extend_cons_cons_const (c : ι) (y : ι × ι → E) :
    lawNorm ν s (Function.extend
      (fun p : ι × ι ↦ (Fin.cons p.1 (Fin.cons p.2 fun _ : Fin d ↦ c) : Fin (d + 2) → ι))
      y 0) = lawNorm ν s y :=
  lawNorm_extend_zero ⟨_, injective_cons_cons_const c⟩ y

end UnitLaw

end MeasureTheory.Measure
