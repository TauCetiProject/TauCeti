/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.MeasureTheory.Constructions.BorelSpace.LpSpace
public import TauCeti.Probability.Exchangeability.Arrays.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.AverageProduct
import TauCeti.MeasureTheory.Function.Lp.Curry.StronglyMeasurable
import TauCeti.MeasureTheory.Function.Lp.Kernel
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Exchangeability.Arrays.AldousHoover.RowLaw
import TauCeti.Probability.ProductMeasure.Integral
import TauCeti.Probability.ProductMeasure.Prod
import TauCeti.Probability.RandomField.GaussianField.Measurability

/-!
# The Dovbysh–Sudakov representation

Let `R = (R i j)` be a random infinite symmetric matrix that is almost surely positive semidefinite,
and whose law does not change when a permutation of `ℕ` is applied to its rows and columns
simultaneously. The **Dovbysh–Sudakov theorem** says that `R` is the Gram matrix of a random sample,
up to a term on the diagonal: there is a random probability measure `η` on `H × [0, ∞)`, where `H`
is an infinite-dimensional real Hilbert space, such that, for `(x l, a l)` drawn
independently from `η`,

`R i j = ⟪x i, x j⟫ + a i` if `i = j`, and `R i j = ⟪x i, x j⟫` otherwise, in law.

The diagonal term is needed: the identity matrix is represented by `x l = 0` and `a l = 1`. The
matrix must be infinite: a `3 × 3` matrix with diagonal entries `1` and all other entries `-1/2` is
positive semidefinite and invariant, while in the theorem `R i j` with `i ≠ j` has nonnegative mean
if it is integrable, because `x i` and `x j` are conditionally independent with the same law.

In the Sherrington–Kirkpatrick model `R` is a limit of the matrices of overlaps between replicas,
and `η` is the asymptotic Gibbs measure.

## Main results

* `TauCeti.Probability.exists_isMarkovKernel_eq_bind_map_gram`: the Dovbysh–Sudakov theorem, for
  `H = ℓ²(ℕ, ℝ)`.
* `TauCeti.Probability.exists_isMarkovKernel_eq_bind_map_gram_of_not_finiteDimensional`: the same
  for every infinite-dimensional real Hilbert space `H`.
* `TauCeti.Probability.exists_measurable_map_gram_eq`: the functional form, in which `(x l, a l)`
  is a measurable function of a common uniform variable and of the `l`-th term of an i.i.d. uniform
  sequence.

## Implementation notes

As in Panchenko's proof, let the rows of an auxiliary array be conditionally independent centred
Gaussian sequences with covariance `R`. The row law, which is a random measure on `ℕ → ℝ`, is
invariant under permutations of the coordinates, so by the Aldous–Hoover theorem it is the law of
`j ↦ F (w, s, v j, x j)`, where `w` and the `v j` are fixed and `s` and the `x j` are integrated
out. Panchenko recovers `R` from the array by the strong law of large numbers. Here `R` is instead
recovered as the matrix of second moments of the row law, which is a measurable function of that
law: no limit is needed. With `h (w, v, s) = ∫ F (w, s, v, x) dx`, Fubini's theorem gives

`R i j = ∫ h (w, v i, s) * h (w, v j, s) ds` for `i ≠ j`.

So `x l` is the class of `h (w, v l, ·)` in `L²([0, 1])`, transported to `H` by an isometry, and
`a l` is `∫∫ F (w, s, v l, x)² dx ds - ‖x l‖²`.

## References

* L. N. Dovbysh and V. N. Sudakov, *Gram–de Finetti matrices*, Zap. Nauchn. Sem. Leningrad. Otdel.
  Mat. Inst. Steklov. (LOMI) **119** (1982), 77–86.
* D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer, 2013, Theorem 1.7.

Panchenko's proof is formalized in LML (<https://github.com/anhhuyalex/LML> at commit
477c577e8a38291ddc5917668cc0c93abcb08267, Apache 2.0), directory
`LeanMachineLearning/ForMathlib/Probability/Exchangeable/DovbyshSudakov`
(`exists_dovbysh_sudakov_representation`, `exists_dovbysh_sudakov_measure`).
-/

public section

open MeasureTheory ProbabilityTheory TopologicalSpace unitInterval
open scoped ENNReal InnerProductSpace NNReal lp

namespace TauCeti

namespace Probability

/-! ### Second moments of a coded row -/

/-- The second moments of the coordinates of a law on `ℕ → ℝ`. -/
private noncomputable def secondMoment (P : ProbabilityMeasure (ℕ → ℝ)) (p : ℕ × ℕ) : ℝ :=
  ∫ x, x p.1 * x p.2 ∂(P : Measure (ℕ → ℝ))

private theorem measurable_secondMoment : Measurable secondMoment :=
  Measurable.of_eval fun p ↦ (StronglyMeasurable.integral_probabilityMeasure
    (by fun_prop : Measurable fun x : ℕ → ℝ ↦ x p.1 * x p.2).stronglyMeasurable).measurable

private theorem measurableSet_setOf_forall_memLp :
    MeasurableSet {P : ProbabilityMeasure (ℕ → ℝ) |
      ∀ l, MemLp (fun x : ℕ → ℝ ↦ x l) 2 (P : Measure (ℕ → ℝ))} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun l ↦
    (measurable_pi_apply l).stronglyMeasurable.measurableSet_setOf_memLp_kernel
      ⟨Subtype.val, measurable_subtypeVal⟩

/-- A jointly exchangeable positive semidefinite array is the array of second moments of a coded
row, whose coordinates are square integrable. -/
private theorem exists_map_secondMoment_eq {ρ : Measure (ℕ × ℕ → ℝ)} [IsProbabilityMeasure ρ]
    (hexch : JointlyExchangeable ρ fun p r ↦ r p)
    (hpsd : ∀ᵐ r ∂ρ, (Matrix.of fun i j ↦ r (i, j)).PosSemidef) :
    ∃ F : I × I × I × I → ℝ, Measurable F ∧
      ((volume : Measure I).prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))).map
        (fun z ↦ secondMoment (AldousHoover.separateRowLaw F z)) = ρ ∧
      ∀ᵐ z ∂(volume : Measure I).prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)),
        ∀ l, MemLp (fun x : ℕ → ℝ ↦ x l) 2
          (AldousHoover.separateRowLaw F z : Measure (ℕ → ℝ)) := by
  -- Given the array `r`, let `γ r` be the centred Gaussian law with covariance `r`.
  let γ (r : ℕ × ℕ → ℝ) : ProbabilityMeasure (ℕ → ℝ) :=
    ⟨gaussianFieldLaw 0 fun i j ↦ r (i, j), inferInstance⟩
  have hγ : Measurable γ :=
    (measurable_gaussianFieldLaw.comp (measurable_const.prodMk (by fun_prop))).subtype_mk
  have hlaw {r : ℕ × ℕ → ℝ} (hr : (Matrix.of fun i j ↦ r (i, j)).PosSemidef) :
      IsGaussianFieldLaw 0 (fun i j ↦ r (i, j)) (γ r : Measure (ℕ → ℝ)) :=
    isGaussianFieldLaw_gaussianFieldLaw 0 hr
  obtain ⟨F, hF, hFγ⟩ := AldousHoover.exists_map_separateRowLaw_eq (ρ.map γ) fun τ ↦ by
    have hτ : (fun r ↦ (γ r).map (permReindex τ)) =ᵐ[ρ] fun r ↦ γ (pairReindex τ τ r) := by
      filter_upwards [hpsd] with r hr
      refine ProbabilityMeasure.toMeasure_injective ?_
      have hτ' : (permReindex τ : (ℕ → ℝ) → ℕ → ℝ) = fun x t ↦ x (τ t) := by
        funext x t
        rw [permReindex_apply]
      have h : (γ (pairReindex τ τ r) : Measure (ℕ → ℝ)) =
          (γ r : Measure (ℕ → ℝ)).map fun x t ↦ x (τ t) := by
        -- By definition of `γ`, the left side is the Gaussian law of the reindexed covariance.
        change gaussianFieldLaw 0 (fun i j ↦ pairReindex τ τ r (i, j)) = _
        simpa only [pairReindex_apply, Pi.zero_apply, ← Pi.zero_def] using
          ((hlaw hr).map_comp τ).eq_gaussianFieldLaw.symm
      rw [ProbabilityMeasure.toMeasure_map, hτ', h]
    have hmap : Measurable fun P : ProbabilityMeasure (ℕ → ℝ) ↦ P.map (permReindex τ) :=
      TauCeti.MeasureTheory.measurable_probabilityMeasure_map (measurable_reindex τ)
    calc (ρ.map γ).map (fun P ↦ P.map (permReindex τ))
      _ = ρ.map fun r ↦ (γ r).map (permReindex τ) := Measure.map_map hmap hγ
      _ = ρ.map fun r ↦ γ (pairReindex τ τ r) := Measure.map_congr hτ
      _ = (ρ.map (pairReindex τ τ)).map γ := (Measure.map_map hγ (by fun_prop)).symm
      _ = ρ.map γ := by rw [hexch.map_pairReindex]
  refine ⟨F, hF, ?_, ?_⟩
  · refine (Measure.map_map measurable_secondMoment
      (AldousHoover.measurable_separateRowLaw hF)).symm.trans ?_
    rw [hFγ, Measure.map_map measurable_secondMoment hγ]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [hpsd] with r hr
    funext p
    simpa [secondMoment] using (hlaw hr).integral_eval_mul_eval p.1 p.2
  · have h : ∀ᵐ P : ProbabilityMeasure (ℕ → ℝ) ∂ρ.map γ,
        ∀ l, MemLp (fun x : ℕ → ℝ ↦ x l) 2 (P : Measure (ℕ → ℝ)) := by
      rw [ae_map_iff hγ.aemeasurable measurableSet_setOf_forall_memLp]
      exact hpsd.mono fun r hr l ↦ (hlaw hr).memLp_eval l ENNReal.ofNat_ne_top
    rwa [← hFγ, ae_map_iff (AldousHoover.measurable_separateRowLaw hF).aemeasurable
      measurableSet_setOf_forall_memLp] at h

/-- The second moments of a coded row. Two coordinates are conditionally independent given the row
variable, so off the diagonal the cell variables can be integrated out first. -/
private theorem secondMoment_separateRowLaw {F : I × I × I × I → ℝ} (hF : Measurable F) {w : I}
    {v : ℕ → I} (h : ∀ l, MemLp (fun x : ℕ → ℝ ↦ x l) 2
      (AldousHoover.separateRowLaw F (w, v) : Measure (ℕ → ℝ))) (p : ℕ × ℕ) :
    (∀ l, MemLp (fun y : I × I ↦ F (w, y.1, v l, y.2)) 2 volume) ∧
      secondMoment (AldousHoover.separateRowLaw F (w, v)) p =
        if p.1 = p.2 then ∫ y : I × I, F (w, y.1, v p.1, y.2) ^ 2
        else ∫ s, (∫ x, F (w, s, v p.1, x)) * ∫ x, F (w, s, v p.2, x) := by
  have hf (l : ℕ) : Measurable fun y : I × I ↦ F (w, y.1, v l, y.2) := hF.comp (by fun_prop)
  have hrow : Measurable fun (r : I × (ℕ → I)) j ↦ F (w, r.1, v j, r.2 j) :=
    Measurable.of_eval fun j ↦ hF.comp (by fun_prop)
  have hmem (l : ℕ) : MemLp (fun y : I × I ↦ F (w, y.1, v l, y.2)) 2 volume := by
    have hl := h l
    rw [AldousHoover.separateRowLaw_toMeasure,
      memLp_map_measure_iff (measurable_pi_apply l).aestronglyMeasurable hrow.aemeasurable] at hl
    have hpres := measurePreserving_prodMk_eval_infinitePi (μ := (volume : Measure I))
      (fun _ : ℕ ↦ (volume : Measure I)) l
    rw [Measure.volume_eq_prod, ← hpres.map_eq,
      memLp_map_measure_iff (hf l).aestronglyMeasurable (by fun_prop)]
    simpa only [Function.comp_def] using hl
  refine ⟨hmem, ?_⟩
  rw [secondMoment, AldousHoover.separateRowLaw_toMeasure, integral_map hrow.aemeasurable
    ((measurable_pi_apply p.1).fun_mul (measurable_pi_apply p.2)).aestronglyMeasurable]
  split_ifs with hp
  · have hmap := integral_map (μ := (volume : Measure I).prod (Measure.infinitePi fun _ : ℕ ↦
        (volume : Measure I))) (φ := fun r ↦ (r.1, r.2 p.1)) (by fun_prop)
      ((hf p.1).pow_const 2).aestronglyMeasurable
    rw [(measurePreserving_prodMk_eval_infinitePi _ p.1).map_eq] at hmap
    rw [Measure.volume_eq_prod, hmap]
    simp only [← hp, sq]
  · exact integral_mul_eval_prod_infinitePi_of_ne (P := fun _ : ℕ ↦ (volume : Measure I)) hp
      (hmem p.1) (hmem p.2)

/-! ### The representation -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]

/-- **The Dovbysh–Sudakov representation, functional form.** Let `ρ` be the law of a jointly
exchangeable array that is almost surely positive semidefinite, and `H` an
infinite-dimensional real Hilbert space, separable or not. Then there are measurable functions `Φ`
and `a ≥ 0` such that, for independent uniform variables `w, v 0, v 1, …`, the array with entries
`⟪Φ (w, v i), Φ (w, v j)⟫`, plus `a (w, v i)` on the diagonal, has law `ρ`. -/
theorem exists_measurable_map_gram_eq (hH : ¬ FiniteDimensional ℝ H)
    {ρ : Measure (ℕ × ℕ → ℝ)} [IsProbabilityMeasure ρ]
    (hexch : JointlyExchangeable ρ fun p r ↦ r p)
    (hpsd : ∀ᵐ r ∂ρ, (Matrix.of fun i j ↦ r (i, j)).PosSemidef) :
    ∃ (Φ : I × I → H) (a : I × I → ℝ≥0), Measurable Φ ∧ Measurable a ∧
      ((volume : Measure I).prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))).map
        (fun z p ↦ ⟪Φ (z.1, z.2 p.1), Φ (z.1, z.2 p.2)⟫_ℝ +
          if p.1 = p.2 then (a (z.1, z.2 p.1) : ℝ) else 0) = ρ := by
  obtain ⟨F, hF, hFρ, hF₂⟩ := exists_map_secondMoment_eq hexch hpsd
  -- `f q` is the coding with the global and column variables `q` fixed, and `h (q, ·)` its average
  -- over the cell variable.
  let f (q : I × I) (y : I × I) : ℝ := F (q.1, y.1, q.2, y.2)
  let h (y : (I × I) × I) : ℝ := ∫ x, f y.1 (y.2, x)
  have hf : Measurable (Function.uncurry f) := hF.comp (by fun_prop)
  have hh : Measurable h := (StronglyMeasurable.integral_prod_right (ν := (volume : Measure I))
    (f := fun (y : (I × I) × I) x ↦ f y.1 (y.2, x))
    (hf.comp (f := fun y : ((I × I) × I) × I ↦ (y.1.1, y.1.2, y.2))
      (by fun_prop)).stronglyMeasurable).measurable
  have hfh {q : I × I} (hq : MemLp (f q) 2 volume) : MemLp (fun s ↦ h (q, s)) 2 volume :=
    MemLp.integral_prod_left one_le_two hq
  -- The separable space `L²([0, 1])` has a linear isometry into `H`.
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨U⟩ := nonempty_linearIsometry_of_separableSpace_of_not_finiteDimensional
    (E := Lp ℝ 2 (volume : Measure I)) hH
  let Φ (q : I × I) : H := U (curryLp 2 volume h q)
  have hΦ : Measurable Φ := (U.continuous.comp_stronglyMeasurable
    hh.stronglyMeasurable.stronglyMeasurable_curryLp).measurable
  let a (q : I × I) : ℝ≥0 := ((∫ y, f q y ^ 2) - ‖Φ q‖ ^ 2).toNNReal
  have hf₂ : Measurable fun q ↦ ∫ y, f q y ^ 2 :=
    (StronglyMeasurable.integral_prod_right (ν := (volume : Measure (I × I)))
      (f := fun q y ↦ f q y ^ 2) (hf.pow_const 2).stronglyMeasurable).measurable
  have ha : Measurable a := (hf₂.fun_sub (hΦ.norm.pow_const 2)).real_toNNReal
  refine ⟨Φ, a, hΦ, ha, ?_⟩
  rw [← hFρ]
  refine Measure.map_congr ?_
  filter_upwards [hF₂] with ⟨w, v⟩ hz
  funext p
  obtain ⟨hmem, hM⟩ := secondMoment_separateRowLaw hF hz p
  have hinner (k l : ℕ) : ⟪Φ (w, v k), Φ (w, v l)⟫_ℝ = ∫ s, h ((w, v k), s) * h ((w, v l), s) := by
    rw [U.inner_map_map, curryLp_of_memLp (hfh (hmem k)), curryLp_of_memLp (hfh (hmem l)),
      L2.toLp_inner_of_ae_eq _ (MemLp.coeFn_toLp _)]
    simp only [Real.inner_apply]
  rw [hM]
  split_ifs with hp
  · -- `a` is nonnegative because averaging over the cell variable contracts the `L²` norm.
    have hsq : ∫ y, f (w, v p.1) y ^ 2 = ‖(hmem p.1).toLp _‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.toLp_inner_of_ae_eq _ (MemLp.coeFn_toLp _)]
      simp only [f, sq, Real.inner_apply]
    have hle : ‖Φ (w, v p.1)‖ ≤ ‖(hmem p.1).toLp _‖ := by
      rw [U.norm_map, curryLp_of_memLp (hfh (hmem p.1)), Lp.norm_toLp, Lp.norm_toLp]
      exact ENNReal.toReal_mono (hmem p.1).eLpNorm_ne_top
        (eLpNorm_integral_prod_left_le one_le_two (f (w, v p.1)))
    have ha₀ : 0 ≤ (∫ y, f (w, v p.1) y ^ 2) - ‖Φ (w, v p.1)‖ ^ 2 := by
      rw [hsq, sub_nonneg]
      gcongr
    rw [← hp, real_inner_self_eq_norm_sq, Real.coe_toNNReal _ ha₀, add_sub_cancel]
  · rw [add_zero, hinner]

private theorem measurable_gram_add_diag : Measurable fun (s : ℕ → ℓ²(ℕ, ℝ) × ℝ≥0) (p : ℕ × ℕ) ↦
    ⟪(s p.1).1, (s p.2).1⟫_ℝ + if p.1 = p.2 then ((s p.1).2 : ℝ) else 0 := by
  have ⟨_, _⟩ := nonempty_linearIsometryEquiv_lp_nat_iff.1
    ⟨LinearIsometryEquiv.refl ℝ ℓ²(ℕ, ℝ)⟩
  have : SecondCountableTopology ℓ²(ℕ, ℝ) := UniformSpace.secondCountable_of_separable _
  refine Measurable.of_eval fun p ↦ ?_
  split_ifs <;> fun_prop

/-- **The Dovbysh–Sudakov representation.** If `ρ` is the law of a jointly exchangeable array that
is almost surely positive semidefinite, there is a Markov kernel `η` from the unit interval to
`ℓ²(ℕ, ℝ) × [0, ∞)` such that `ρ` is the law of the following array: draw `w` uniformly and, given
`w`, an i.i.d. sequence `(x l, a l)` with law `η w`; the entry at `(i, j)` is `⟪x i, x j⟫`, plus
`a i` if `i = j`. -/
theorem exists_isMarkovKernel_eq_bind_map_gram (ρ : Measure (ℕ × ℕ → ℝ)) [IsProbabilityMeasure ρ]
    (hexch : JointlyExchangeable ρ fun p r ↦ r p)
    (hpsd : ∀ᵐ r ∂ρ, (Matrix.of fun i j ↦ r (i, j)).PosSemidef) :
    ∃ (η : Kernel I (ℓ²(ℕ, ℝ) × ℝ≥0)) (_ : IsMarkovKernel η),
      ρ = (volume : Measure I).bind fun w ↦ (Measure.infinitePi fun _ : ℕ ↦ η w).map
        fun s p ↦ ⟪(s p.1).1, (s p.2).1⟫_ℝ + if p.1 = p.2 then ((s p.1).2 : ℝ) else 0 := by
  have ⟨_, hH⟩ := nonempty_linearIsometryEquiv_lp_nat_iff.1
    ⟨LinearIsometryEquiv.refl ℝ ℓ²(ℕ, ℝ)⟩
  have : SecondCountableTopology ℓ²(ℕ, ℝ) := UniformSpace.secondCountable_of_separable _
  obtain ⟨Φ, a, hΦ, ha, hρ⟩ := exists_measurable_map_gram_eq hH hexch hpsd
  have hΦa : Measurable fun q ↦ (Φ q, a q) := hΦ.prodMk ha
  refine ⟨⟨fun w ↦ (volume : Measure I).map fun v ↦ (Φ (w, v), a (w, v)),
    TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry hΦa⟩,
    ⟨fun w ↦ by dsimp; infer_instance⟩, ?_⟩
  have hm : Measurable fun (z : I × (ℕ → I)) (p : ℕ × ℕ) ↦
      ⟪Φ (z.1, z.2 p.1), Φ (z.1, z.2 p.2)⟫_ℝ +
        if p.1 = p.2 then (a (z.1, z.2 p.1) : ℝ) else 0 := by
    refine Measurable.of_eval fun p ↦ ?_
    split_ifs <;> fun_prop
  rw [← hρ, Measure.prod_eq_of_sfinite,
    Measure.map_bind Measurable.map_prodMk_left.aemeasurable hm.aemeasurable]
  congr 1 with w : 1
  have hw : Measurable fun v ↦ (Φ (w, v), a (w, v)) := hΦa.comp measurable_prodMk_left
  rw [Measure.map_map hm measurable_prodMk_left, Kernel.coe_mk,
    ← Measure.infinitePi_map_pi (fun _ : ℕ ↦ (volume : Measure I)) fun _ ↦ hw,
    Measure.map_map measurable_gram_add_diag (by fun_prop)]
  simp only [Function.comp_def]

/-- **The Dovbysh–Sudakov representation** in an infinite-dimensional real Hilbert space `H`,
separable or not. If `ρ` is the law of a jointly exchangeable array that is almost surely positive
semidefinite,
there is a Markov kernel `η` from the unit interval to `H × [0, ∞)` such that `ρ` is the law of the
following array: draw `w` uniformly and, given `w`, an i.i.d. sequence `(x l, a l)` with law `η w`;
the entry at `(i, j)` is `⟪x i, x j⟫`, plus `a i` if `i = j`. -/
theorem exists_isMarkovKernel_eq_bind_map_gram_of_not_finiteDimensional
    (hH : ¬ FiniteDimensional ℝ H) (ρ : Measure (ℕ × ℕ → ℝ)) [IsProbabilityMeasure ρ]
    (hexch : JointlyExchangeable ρ fun p r ↦ r p)
    (hpsd : ∀ᵐ r ∂ρ, (Matrix.of fun i j ↦ r (i, j)).PosSemidef) :
    ∃ (η : Kernel I (H × ℝ≥0)) (_ : IsMarkovKernel η),
      ρ = (volume : Measure I).bind fun w ↦ (Measure.infinitePi fun _ : ℕ ↦ η w).map
        fun s p ↦ ⟪(s p.1).1, (s p.2).1⟫_ℝ + if p.1 = p.2 then ((s p.1).2 : ℝ) else 0 := by
  obtain ⟨η, _, hρ⟩ := exists_isMarkovKernel_eq_bind_map_gram ρ hexch hpsd
  -- Transport `η` along a linear isometry `J : ℓ² → H`.
  have ⟨_, _⟩ := nonempty_linearIsometryEquiv_lp_nat_iff.1
    ⟨LinearIsometryEquiv.refl ℝ ℓ²(ℕ, ℝ)⟩
  obtain ⟨J⟩ := nonempty_linearIsometry_of_separableSpace_of_not_finiteDimensional
    (E := ℓ²(ℕ, ℝ)) hH
  have hT : MeasurableEmbedding (Prod.map J id : ℓ²(ℕ, ℝ) × ℝ≥0 → H × ℝ≥0) :=
    J.isometry.isClosedEmbedding.measurableEmbedding.prodMap .id
  refine ⟨η.map (Prod.map J id), Kernel.IsMarkovKernel.map _ hT.measurable, ?_⟩
  rw [hρ]
  congr 1 with t : 1
  -- For nonseparable `H` the inner product need not be measurable on `H × H`. It is almost
  -- everywhere measurable here, because the samples lie in the range of `J`.
  have hTs : MeasurableEmbedding (Pi.map fun _ : ℕ ↦ (Prod.map J id : ℓ²(ℕ, ℝ) × ℝ≥0 → H × ℝ≥0)) :=
    .piMap (fun _ ↦ hT) (Set.to_countable _)
  have hcomp : (fun (s : ℕ → H × ℝ≥0) (p : ℕ × ℕ) ↦
        ⟪(s p.1).1, (s p.2).1⟫_ℝ + if p.1 = p.2 then ((s p.1).2 : ℝ) else 0) ∘
      (Pi.map fun _ : ℕ ↦ (Prod.map J id : ℓ²(ℕ, ℝ) × ℝ≥0 → H × ℝ≥0)) =
        fun s p ↦ ⟪(s p.1).1, (s p.2).1⟫_ℝ + if p.1 = p.2 then ((s p.1).2 : ℝ) else 0 := by
    funext s p
    simp only [Function.comp_apply, Pi.map_apply, Prod.map, J.inner_map_map, id]
  have hmap : (Measure.infinitePi fun _ : ℕ ↦ η.map (Prod.map J id) t) =
      (Measure.infinitePi fun _ : ℕ ↦ η t).map (Pi.map fun _ : ℕ ↦ Prod.map J id) := by
    simp only [Kernel.map_apply _ hT.measurable]
    exact (Measure.infinitePi_map_pi (fun _ : ℕ ↦ η t) fun _ ↦ hT.measurable).symm
  rw [hmap, AEMeasurable.map_map_of_aemeasurable ?_ hTs.measurable.aemeasurable, hcomp]
  rw [hTs.aemeasurable_map_iff, hcomp]
  exact measurable_gram_add_diag.aemeasurable

end Probability

end TauCeti
