/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# `L²` contraction bounds for product integral operators

This file defines `TauCeti.IsL2Contraction` for finite families of integral-operator kernels and
proves invariance under measure-preserving reindexing, closure under bounded measurable input
multipliers with a squared-norm density, and closure under products of measure spaces.

## Main declarations

* `TauCeti.IsL2Contraction`, `TauCeti.isL2Contraction_iff`: the `L²` contraction predicate.
* `TauCeti.IsL2Contraction.of_comp_equiv`: invariance under index and measure-preserving maps.
* `TauCeti.IsL2Contraction.mul_left_withDensity`: finitely many bounded measurable multipliers
  on the input variable give a contraction against their sum-of-squares density.
* `TauCeti.IsL2Contraction.prod`: closure under binary products of s-finite measure spaces.
* `TauCeti.IsL2Contraction.pi`: closure under finite dependent products of `SigmaFinite` spaces.

## References

Adapted from `New.IsL2Contraction`, `of_comp_equiv`, `prod`, and `pi` in
`grh/src/Lib/General/Measure/IntegralOperators.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to normed (commutative) real algebras and
dependent families of measure spaces.

The multiplier result abstracts the column step of `New.isL2Contraction_of_columns` in
`src/New/Spanning/Bessel/OpenCellBound.lean` of
[riemann-hypothesis][rh] (commit `bc0e48a9c6`, Apache 2.0), which descends from grh-lean.

[rh]: https://github.com/leanprover-community/riemann-hypothesis
-/

public section

namespace TauCeti
open MeasureTheory Finset

section Basic
variable {𝕜 X Y I : Type*} [NonUnitalNormedRing 𝕜] [NormedSpace ℝ 𝕜]
  [MeasurableSpace 𝕜] [MeasurableSpace X] [MeasurableSpace Y] [Fintype I]

/-- A finite family of kernels `k i : X → Y → 𝕜` is an `L²` contraction for `(m, μ, n)` when
`∫⁻ x, ∑ i, ‖∫ y, φ y * k i x y ∂μ‖ₑ ^ 2 ∂m ≤ ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂n` for every bounded measurable
`φ : Y → 𝕜`. Note that Lean's Bochner integral defaults to `0` when `𝕜` is not complete, so that
the predicate then holds for every `k`, and also when `y ↦ φ y * k i x y` is not `μ`-integrable.
For complete `𝕜`, `μ`-integrability of every `k i x` rules out both defaults when `𝕜` is second
countable with its Borel `σ`-algebra; `IsL2Contraction.prod` and `IsL2Contraction.pi` assume such
kernels. It is not necessary for a meaningful bound: if `k i x` is not `μ`-integrable, its products
with some nonzero `φ` can still be. -/
def IsL2Contraction (m : Measure X) (μ n : Measure Y) (k : I → X → Y → 𝕜) : Prop :=
  ∀ (φ : Y → 𝕜) (C : ℝ), Measurable φ → (∀ y : Y, ‖φ y‖ ≤ C) →
    ∫⁻ x : X, ∑ i : I, ‖∫ y : Y, φ y * k i x y ∂μ‖ₑ ^ 2 ∂m ≤ ∫⁻ y : Y, ‖φ y‖ₑ ^ 2 ∂n

/-- Unfolds `IsL2Contraction` for modules that import it. -/
theorem isL2Contraction_iff {m : Measure X} {μ n : Measure Y} {k : I → X → Y → 𝕜} :
    IsL2Contraction m μ n k ↔ ∀ (φ : Y → 𝕜) (C : ℝ), Measurable φ → (∀ y : Y, ‖φ y‖ ≤ C) →
      ∫⁻ x : X, ∑ i : I, ‖∫ y : Y, φ y * k i x y ∂μ‖ₑ ^ 2 ∂m ≤ ∫⁻ y : Y, ‖φ y‖ₑ ^ 2 ∂n := Iff.rfl

/-- `IsL2Contraction` is invariant under index and measure-preserving measurable equivalences. -/
theorem IsL2Contraction.of_comp_equiv {X' Y' I' : Type*} [MeasurableSpace X'] [MeasurableSpace Y']
    [Fintype I'] {m : Measure X} {m' : Measure X'} {μ n : Measure Y} {μ' n' : Measure Y'}
    {k : I → X → Y → 𝕜} {k' : I' → X' → Y' → 𝕜} (EI : I' ≃ I) {EX : X' ≃ᵐ X} {EY : Y' ≃ᵐ Y}
    (hm : MeasurePreserving EX m' m) (hμ : MeasurePreserving EY μ' μ)
    (hn : MeasurePreserving EY n' n) (h_kernel : ∀ i x y, k (EI i) (EX x) (EY y) = k' i x y)
    (h : IsL2Contraction m' μ' n' k') : IsL2Contraction m μ n k := by
  intro φ C hφ hC
  simp only [← hm.map_eq, ← hμ.map_eq, ← hn.map_eq, lintegral_map_equiv, integral_map_equiv,
    ← EI.sum_comp, h_kernel]
  exact h (fun y ↦ φ (EY y)) C (hφ.comp EY.measurable) fun y ↦ hC (EY y)

/-- For jointly measurable contraction kernels with an s-finite integration measure `μ`,
multiplying on the left by finitely many bounded measurable functions `w j` of the input
variable gives a contraction with reference measure weighted by `∑ j, ‖w j y‖ₑ ^ 2`. -/
theorem IsL2Contraction.mul_left_withDensity [BorelSpace 𝕜] [SecondCountableTopology 𝕜]
    {J : Type*} [Fintype J] {m : Measure X} {μ n : Measure Y} [SFinite μ]
    {k : I → X → Y → 𝕜} (h : IsL2Contraction m μ n k)
    (hk : ∀ i, Measurable (Function.uncurry (k i))) {w : J → Y → 𝕜}
    (hw : ∀ j, Measurable (w j)) {B : J → ℝ} (hB : ∀ j y, ‖w j y‖ ≤ B j) :
    IsL2Contraction m μ (n.withDensity fun y ↦ ∑ j, ‖w j y‖ₑ ^ 2)
      (fun (ji : J × I) x y ↦ w ji.1 y * k ji.2 x y) := by
  rw [isL2Contraction_iff]
  intro φ C hφ hC
  have htest (j : J) : Measurable (fun y ↦ φ y * w j y) := hφ.mul (hw j)
  have hbound (j : J) (y : Y) : ‖φ y * w j y‖ ≤ C * B j :=
    norm_mul_le_of_le (hC y) (hB j y)
  have hmeas (j : J) (i : I) :
      Measurable (fun x ↦ ‖∫ y, (φ y * w j y) * k i x y ∂μ‖ₑ ^ 2) :=
    (((htest j).comp measurable_snd).mul (hk i)).stronglyMeasurable.integral_prod_right'
      |>.measurable.eNorm.pow_const 2
  simp only [Fintype.sum_prod_type, ← mul_assoc]
  calc
    _ = ∑ j, ∫⁻ x, ∑ i, ‖∫ y, (φ y * w j y) * k i x y ∂μ‖ₑ ^ 2 ∂m :=
      lintegral_finsetSum _ fun j _ ↦ Finset.measurable_sum _ fun i _ ↦ hmeas j i
    _ ≤ ∑ j, ∫⁻ y, ‖φ y * w j y‖ₑ ^ 2 ∂n :=
      Finset.sum_le_sum fun j _ ↦ (isL2Contraction_iff.mp h) _ _ (htest j) (hbound j)
    _ ≤ ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂n.withDensity (fun y ↦ ∑ j, ‖w j y‖ₑ ^ 2) := by
      rw [← lintegral_finsetSum _ (fun j _ ↦ (htest j).eNorm.pow_const 2),
        lintegral_withDensity_eq_lintegral_mul n
          (Finset.measurable_sum _ fun j _ ↦ (hw j).eNorm.pow_const 2) (hφ.eNorm.pow_const 2)]
      refine lintegral_mono fun y ↦ ?_
      simp only [Pi.mul_apply, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← mul_pow, mul_comm ‖w j y‖ₑ]
      exact pow_le_pow_left (eNorm_mul_le _ _) 2
end Basic

section Prod
variable {𝕜 X Y I X' Y' I' : Type*} [NormedRing 𝕜] [NormedAlgebra ℝ 𝕜]
  [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SecondCountableTopology 𝕜]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
  [Fintype I] [Fintype I']

/-- Pointwise products of two finite families of measurable, last-variable-integrable `L²`
contraction kernels form an `L²` contraction for the product measures, when the measures involved
are s-finite. -/
theorem IsL2Contraction.prod {m : Measure X} {m' : Measure X'} {μ n : Measure Y}
    {μ' n' : Measure Y'} [SFinite m] [SFinite μ] [SFinite μ'] [SFinite n] [SFinite n']
    {k : I → X → Y → 𝕜} {k' : I' → X' → Y' → 𝕜}
    (hk : ∀ i, Measurable (Function.uncurry (k i)))
    (hk' : ∀ i, Measurable (Function.uncurry (k' i)))
    (hi : ∀ i x, Integrable (k i x) μ) (hi' : ∀ i x, Integrable (k' i x) μ')
    (h : IsL2Contraction m μ n k) (h' : IsL2Contraction m' μ' n' k') :
    IsL2Contraction (m.prod m') (μ.prod μ') (n.prod n')
      fun (i : I × I') (x : X × X') (y : Y × Y') ↦ k i.1 x.1 y.1 * k' i.2 x.2 y.2 := by
  intro φ C hφ hC
  let ψ (i : I) (x : X) (y' : Y') : 𝕜 := ∫ y : Y, φ (y, y') * k i x y ∂μ
  have hψ_meas (i : I) : Measurable (fun p : X × Y' ↦ ψ i p.1 p.2) :=
    ((hφ.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).mul
      ((hk i).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
        |>.integral_prod_right.measurable
  have hψ (i : I) (x : X) (y' : Y') : ‖ψ i x y'‖ ≤ ∫ y : Y, C * ‖k i x y‖ ∂μ :=
    norm_integral_le_of_norm_le ((hi i x).norm.const_mul C) (.of_forall fun y ↦
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hC (y, y')) (norm_nonneg _)))
  have h_fubini (i : I) (i' : I') (x : X × X') :
      ∫ y : Y × Y', φ y * (k i x.1 y.1 * k' i' x.2 y.2) ∂μ.prod μ' =
        ∫ y' : Y', ψ i x.1 y' * k' i' x.2 y' ∂μ' := by
    rw [integral_prod_symm _
      (((hi i x.1).mul_prod (hi' i' x.2)).bdd_mul hφ.aestronglyMeasurable (.of_forall hC))]
    exact integral_congr_ae (.of_forall fun y' ↦ by
      simpa only [ψ, ← mul_assoc, Function.comp_apply, id_eq] using integral_mul_const_of_integrable
        ((hi i x.1).bdd_mul (hφ.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (.of_forall fun y ↦ hC (y, y'))))
  have h_int_meas (i : I) (i' : I') (x : X) :
      Measurable (fun x' : X' ↦ ‖∫ y' : Y', ψ i x y' * k' i' x' y' ∂μ'‖ₑ ^ 2) :=
    (((hψ_meas i).comp (measurable_const.prodMk measurable_snd)).mul (hk' i')).stronglyMeasurable
      |>.integral_prod_right.measurable.eNorm.pow_const 2
  simp only [h_fubini, Fintype.sum_prod_type]
  calc ∫⁻ x : X × X', ∑ i, ∑ i', ‖∫ y', ψ i x.1 y' * k' i' x.2 y' ∂μ'‖ₑ ^ 2 ∂m.prod m'
    _ ≤ ∫⁻ x, ∫⁻ x', ∑ i, ∑ i', ‖∫ y', ψ i x y' * k' i' x' y' ∂μ'‖ₑ ^ 2 ∂m' ∂m :=
      lintegral_prod_le _
    _ = ∫⁻ x, ∑ i, ∫⁻ x', ∑ i', ‖∫ y', ψ i x y' * k' i' x' y' ∂μ'‖ₑ ^ 2 ∂m' ∂m :=
      lintegral_congr fun x ↦ lintegral_finsetSum _ fun i _ ↦
        Finset.measurable_sum _ fun i' _ ↦ h_int_meas i i' x
    _ ≤ ∫⁻ x, ∑ i, ∫⁻ y', ‖ψ i x y'‖ₑ ^ 2 ∂n' ∂m := lintegral_mono fun x ↦
      Finset.sum_le_sum fun i _ ↦ h' (ψ i x) (∫ y, C * ‖k i x y‖ ∂μ)
        ((hψ_meas i).comp (measurable_const.prodMk measurable_id)) (hψ i x)
    _ = ∫⁻ x, ∫⁻ y', ∑ i, ‖ψ i x y'‖ₑ ^ 2 ∂n' ∂m := lintegral_congr fun x ↦
      (lintegral_finsetSum _ fun i _ ↦
        ((hψ_meas i).comp (measurable_const.prodMk measurable_id)).eNorm.pow_const 2).symm
    _ = ∫⁻ y', ∫⁻ x, ∑ i, ‖ψ i x y'‖ₑ ^ 2 ∂m ∂n' := lintegral_lintegral_swap
      (Finset.measurable_sum _ fun i _ ↦ (hψ_meas i).eNorm.pow_const 2).aemeasurable
    _ ≤ ∫⁻ y', ∫⁻ y, ‖φ (y, y')‖ₑ ^ 2 ∂n ∂n' := lintegral_mono fun y' ↦ h (fun y ↦ φ (y, y')) C
      (hφ.comp (measurable_id.prodMk measurable_const)) fun y ↦ hC (y, y')
    _ = ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂n.prod n' :=
      (lintegral_prod_symm (fun y ↦ ‖φ y‖ₑ ^ 2) (hφ.eNorm.pow_const 2).aemeasurable).symm
end Prod

section Pi
variable {𝕜 : Type*} [NormedCommRing 𝕜] [NormedAlgebra ℝ 𝕜]
  [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SecondCountableTopology 𝕜]

private theorem IsL2Contraction.pi_fin {N : ℕ} {X Y I : Fin N → Type*}
    [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSpace (Y j)] [∀ j, Fintype (I j)]
    {m : ∀ j, Measure (X j)} {μ n : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (m j)]
    [∀ j, SigmaFinite (μ j)] [∀ j, SigmaFinite (n j)] {k : ∀ j, I j → X j → Y j → 𝕜}
    (hk : ∀ j i, Measurable (Function.uncurry (k j i))) (hi : ∀ j i x, Integrable (k j i x) (μ j))
    (h : ∀ j, IsL2Contraction (m j) (μ j) (n j) (k j)) :
    IsL2Contraction (Measure.pi m) (Measure.pi μ) (Measure.pi n)
      fun (i : ∀ j, I j) x y ↦ ∏ j, k j (i j) (x j) (y j) := by
  induction N with
  | zero =>
    intro φ _ _ _
    simp only [Measure.pi_of_empty m, Measure.pi_of_empty μ, Measure.pi_of_empty n,
      lintegral_dirac, Finset.univ_eq_empty, Finset.prod_empty, mul_one, Finset.univ_unique,
      Finset.sum_singleton]
    exact pow_le_pow_left ((eNorm_integral_le_lintegral_eNorm φ).trans_eq (lintegral_dirac _ _)) 2
  | succ N ih =>
    let k' (i : ∀ j : Fin N, I j.succ) (x : ∀ j : Fin N, X j.succ) (y : ∀ j : Fin N, Y j.succ) :
        𝕜 := ∏ j : Fin N, k j.succ (i j) (x j) (y j)
    have hk' (i : ∀ j : Fin N, I j.succ) : Measurable (Function.uncurry (k' i)) :=
      Finset.measurable_prod _ fun j _ ↦ (hk j.succ (i j)).comp
        (f := fun p : (∀ j : Fin N, X j.succ) × (∀ j : Fin N, Y j.succ) ↦ (p.1 j, p.2 j))
        (((measurable_pi_apply j).comp measurable_fst).prodMk
          ((measurable_pi_apply j).comp measurable_snd))
    exact .of_comp_equiv (Fin.insertNthEquiv I 0) (measurePreserving_piFinSuccAbove m 0).symm
      (measurePreserving_piFinSuccAbove μ 0).symm (measurePreserving_piFinSuccAbove n 0).symm
      (fun i x y ↦ by
        simp only [Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, ← Fin.succAbove_zero,
          Fin.insertNth_apply_succAbove, k'])
      ((h 0).prod (hk 0) hk' (hi 0) (fun i x ↦ Integrable.fintype_prod_dep
        (μ := fun j : Fin N ↦ μ j.succ) fun j ↦ hi j.succ (i j) (x j))
        (ih (fun j ↦ hk j.succ) (fun j ↦ hi j.succ) fun j ↦ h j.succ))

/-- Pointwise products of measurable, last-variable-integrable `L²` contraction kernels, over a
finite index type `ι` and dependent `SigmaFinite` measure spaces, form an `L²` contraction for the
product measures. -/
theorem IsL2Contraction.pi {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y I : ι → Type*}
    [∀ v, MeasurableSpace (X v)] [∀ v, MeasurableSpace (Y v)] [∀ v, Fintype (I v)]
    {m : ∀ v, Measure (X v)} {μ n : ∀ v, Measure (Y v)} [∀ v, SigmaFinite (m v)]
    [∀ v, SigmaFinite (μ v)] [∀ v, SigmaFinite (n v)] {k : ∀ v, I v → X v → Y v → 𝕜}
    (hk : ∀ v i, Measurable (Function.uncurry (k v i))) (hi : ∀ v i x, Integrable (k v i x) (μ v))
    (h : ∀ v, IsL2Contraction (m v) (μ v) (n v) (k v)) :
    IsL2Contraction (Measure.pi m) (Measure.pi μ) (Measure.pi n)
      fun (i : ∀ v, I v) x y ↦ ∏ v, k v (i v) (x v) (y v) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  exact .of_comp_equiv (e.piCongrLeft I) (measurePreserving_piCongrLeft m e)
    (measurePreserving_piCongrLeft μ e) (measurePreserving_piCongrLeft n e)
    (fun i x y ↦ by
      simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply])
    (pi_fin (fun j ↦ hk (e j)) (fun j ↦ hi (e j)) fun j ↦ h (e j))
end Pi
end TauCeti
