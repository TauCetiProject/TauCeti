/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Martingale.Convergence
import TauCeti.Combinatorics.SetFamily.FourFunctions
import TauCeti.Probability.ProductMeasure
import TauCeti.Probability.ProductMeasure.CondExp

/-!
# Harris's inequality for product measures on `Prop`

Let `μ` be a product of probability measures on `Prop`, indexed by a countable type `ι`: the
coordinates of a random point of `ι → Prop` are independent, each true with its own probability.
*Harris's inequality* says that two measurable increasing events `S` and `T` (upper sets for the
pointwise order) are positively correlated: `μ S * μ T ≤ μ (S ∩ T)`. The Bernoulli random subsets
`setBer(u, p)` of a countable set are an instance.

## Main results

* `TauCeti.integral_mul_integral_le_integral_mul_pi`: Harris's inequality for monotone functions
  under a finite product of probability measures on `Prop`.
* `TauCeti.infinitePi_mul_le_of_isUpperSet`: Harris's inequality for measurable upper sets under a
  countable product of probability measures on `Prop`.
* `ProbabilityTheory.setBernoulli_mul_le_of_isUpperSet`: Harris's inequality for Bernoulli random
  subsets of a countable set.

## Implementation notes

The proof follows the classical route. For finitely many coordinates the product weights
satisfy the lattice condition of the Fortuin–Kasteleyn–Ginibre inequality with equality, so the
FKG inequality applies (`TauCeti.fkg_of_monotone`, Mathlib's `fkg` for functions of either
sign). For all coordinates, enumerate `ι`; the conditional expectations of the indicators
of `S` and `T` given the first `n` coordinates are increasing functions of these coordinates, to
which the finite case applies, and Lévy's upward theorem makes them converge in `L¹` to the
indicators.

## References

* T. E. Harris, *A lower bound for the critical probability in a certain percolation process*,
  Proc. Cambridge Philos. Soc. 56 (1960), Lemma 4.1.
* H. Duminil-Copin, *Introduction to Bernoulli percolation*, lecture notes, IHÉS, 2018,
  Proposition 2.3.
* G. Grimmett, *Probability on Graphs*, 2nd ed., Cambridge University Press, 2018, Section 4.2
  and Exercise 4.2.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TauCeti

/-- **Harris's inequality on finitely many coordinates.** Under a finite product of probability
measures on `Prop`, two functions that are monotone for the pointwise order are positively
correlated. -/
theorem integral_mul_integral_le_integral_mul_pi {κ : Type*} [Fintype κ] (P : κ → Measure Prop)
    [∀ i, IsProbabilityMeasure (P i)] {f g : (κ → Prop) → ℝ} (hf : Monotone f)
    (hg : Monotone g) :
    (∫ a, f a ∂Measure.pi P) * ∫ a, g a ∂Measure.pi P ≤ ∫ a, f a * g a ∂Measure.pi P := by
  classical
  have hsum : ∀ h : (κ → Prop) → ℝ, ∫ a, h a ∂Measure.pi P = ∑ a, (Measure.pi P).real {a} * h a :=
    fun h ↦ by simp [integral_fintype Integrable.of_finite]
  rw [hsum, hsum, hsum]
  -- The product weights satisfy the lattice condition of the FKG inequality with equality,
  -- coordinatewise.
  have := fkg_of_monotone (μ := fun a ↦ (Measure.pi P).real {a}) (fun _ ↦ measureReal_nonneg)
    hf hg fun a b ↦ le_of_eq ?_
  · simpa using this
  simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases ha : a i <;> by_cases hb : b i <;> simp [ha, hb, mul_comm]

variable {ι : Type*} [DecidableEq ι] (P : ι → Measure Prop) [∀ i, IsProbabilityMeasure (P i)]

/-- For an upper set `A`, the probability that `A` holds once the coordinates outside `F` are
resampled is monotone in the starting point. -/
private theorem monotone_measureReal_piecewise_mem (F : Finset ι) {A : Set (ι → Prop)}
    (hA : IsUpperSet A) :
    Monotone fun x ↦ (Measure.infinitePi P).real {y | F.piecewise x y ∈ A} := by
  intro x x' hx
  refine measureReal_mono (fun y hy ↦ hA (fun i ↦ ?_) hy)
  by_cases hi : i ∈ F <;> simp [Finset.piecewise, hi, hx i]

/-- The probability that `A` holds once the coordinates outside `F` are resampled is a version of
the conditional expectation of the indicator of `A` given the coordinates in `F`. -/
private theorem measureReal_piecewise_mem_ae_eq_condExp (F : Finset ι) {A : Set (ι → Prop)}
    (hA : MeasurableSet A) :
    (fun x ↦ (Measure.infinitePi P).real {y | F.piecewise x y ∈ A}) =ᵐ[Measure.infinitePi P]
      (Measure.infinitePi P)[A.indicator 1 | Filtration.piFinset F] := by
  have hmp := measurePreserving_piecewise_infinitePi P (F : Set ι)
  simp only [Finset.piecewise_coe] at hmp
  refine ((condExp_piFinset_infinitePi_ae_eq P F (f := A.indicator 1)
    ((integrable_const (1 : ℝ)).indicator hA)).trans
    (ae_of_all _ fun x ↦ ?_)).symm
  have hx : Measurable fun y ↦ F.piecewise x y := hmp.measurable.comp measurable_prodMk_left
  simp_rw [← Set.indicator_comp_right (g := (1 : (ι → Prop) → ℝ)) (fun y ↦ F.piecewise x y)]
  exact integral_indicator_one (hx hA)

/-- The resampling average of the indicator of `A` integrates to the probability of `A`. -/
private theorem integral_measureReal_piecewise_mem (F : Finset ι) {A : Set (ι → Prop)}
    (hA : MeasurableSet A) :
    ∫ x, (Measure.infinitePi P).real {y | F.piecewise x y ∈ A} ∂Measure.infinitePi P =
      (Measure.infinitePi P).real A := by
  rw [integral_congr_ae (measureReal_piecewise_mem_ae_eq_condExp P F hA),
    integral_condExp (Filtration.le _ F), integral_indicator_one hA]

/-- The resampling average of the indicator of a measurable `A` is a measurable function. -/
private theorem measurable_measureReal_piecewise_mem (F : Finset ι) {A : Set (ι → Prop)}
    (hA : MeasurableSet A) :
    Measurable fun x ↦ (Measure.infinitePi P).real {y | F.piecewise x y ∈ A} := by
  have hmp := measurePreserving_piecewise_infinitePi P (F : Set ι)
  simp only [Finset.piecewise_coe] at hmp
  exact (measurable_measure_prodMk_left (hmp.measurable hA)).ennreal_toReal

/-- **Harris's inequality for the resampling averages.** For measurable upper sets `A` and `B`,
the averages of their indicators over the coordinates outside a finite set `F` satisfy the
finite form of Harris's inequality. -/
private theorem measureReal_mul_le_integral_mul (F : Finset ι) {A B : Set (ι → Prop)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAu : IsUpperSet A) (hBu : IsUpperSet B) :
    (Measure.infinitePi P).real A * (Measure.infinitePi P).real B ≤
      ∫ x, (Measure.infinitePi P).real {y | F.piecewise x y ∈ A} *
        (Measure.infinitePi P).real {y | F.piecewise x y ∈ B} ∂Measure.infinitePi P := by
  set μ := Measure.infinitePi P
  -- Each average is a function of the coordinates in `F`, read through `ext`.
  let ext : (F → Prop) → ι → Prop := fun a i ↦ if h : i ∈ F then a ⟨i, h⟩ else False
  have hext : Monotone ext := fun a a' h i ↦ by
    by_cases hi : i ∈ F <;> simp only [ext, hi, dite_true, dite_false]
    · exact h _
    · exact le_rfl
  let Φ : Set (ι → Prop) → (F → Prop) → ℝ := fun C a ↦ μ.real {y | F.piecewise (ext a) y ∈ C}
  have hΦ : ∀ C x, Φ C (F.restrict x) = μ.real {y | F.piecewise x y ∈ C} := fun C x ↦ by
    have : ∀ y, F.piecewise (ext (F.restrict x)) y = F.piecewise x y := fun y ↦ by
      funext i
      by_cases hi : i ∈ F <;> simp [ext, hi]
    simp only [Φ, this]
  have hmap : ∀ h : (F → Prop) → ℝ,
      ∫ a, h a ∂Measure.pi (fun i : F ↦ P i) = ∫ x, h (F.restrict x) ∂μ := fun h ↦ by
    rw [← Measure.infinitePi_map_restrict, integral_map (Finset.measurable_restrict F).aemeasurable
      (measurable_of_finite h).aestronglyMeasurable]
  have hmono : ∀ C : Set (ι → Prop), IsUpperSet C → Monotone (Φ C) := fun C hC ↦
    (monotone_measureReal_piecewise_mem P F hC).comp hext
  calc μ.real A * μ.real B
      = (∫ a, Φ A a ∂Measure.pi fun i : F ↦ P i) * ∫ a, Φ B a ∂Measure.pi fun i : F ↦ P i := by
        simp only [hmap, hΦ]
        exact congrArg₂ (· * ·) (integral_measureReal_piecewise_mem P F hA).symm
          (integral_measureReal_piecewise_mem P F hB).symm
    _ ≤ ∫ a, Φ A a * Φ B a ∂Measure.pi fun i : F ↦ P i :=
        integral_mul_integral_le_integral_mul_pi _ (hmono A hAu) (hmono B hBu)
    _ = _ := by simp only [hmap, hΦ]

/-- **Lévy's upward theorem for the resampling averages.** Along finite sets `F n` that increase
to all of `ι`, the average of the indicator of a measurable `A` over the coordinates outside
`F n` converges to the indicator of `A` in `L¹`. -/
private theorem tendsto_lintegral_enorm_measureReal_piecewise_mem_sub {F : ℕ → Finset ι}
    (hF : Monotone F) (hcover : ∀ i, ∃ n, i ∈ F n) {A : Set (ι → Prop)} (hA : MeasurableSet A) :
    Tendsto (fun n ↦ ∫⁻ x, ‖(Measure.infinitePi P).real {y | (F n).piecewise x y ∈ A} -
      A.indicator 1 x‖ₑ ∂Measure.infinitePi P) atTop (𝓝 0) := by
  let ℱ : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ι → Prop)) :=
    ⟨fun n ↦ Filtration.piFinset (F n), fun _ _ h ↦ Filtration.mono _ (hF h),
      fun n ↦ Filtration.le _ (F n)⟩
  -- The coordinates in the sets `F n` generate the product σ-algebra.
  have hsup : (MeasurableSpace.pi : MeasurableSpace (ι → Prop)) ≤ ⨆ n, ℱ n := by
    refine iSup_le fun i ↦ ?_
    obtain ⟨n, hn⟩ := hcover i
    have hi : Measurable[ℱ n] fun x : ι → Prop ↦ x i := by
      have hr : Measurable[MeasurableSpace.comap (F n).restrict MeasurableSpace.pi]
          ((F n).restrict : (ι → Prop) → F n → Prop) := comap_measurable _
      have he : Measurable fun a : F n → Prop ↦ a ⟨i, hn⟩ := measurable_pi_apply _
      have h := he.comp hr
      simp only [Function.comp_def, Finset.restrict_def] at h
      exact h
    exact le_iSup_of_le n hi.comap_le
  have hlim := ((integrable_const (μ := Measure.infinitePi P) (1 : ℝ)).indicator
    hA).tendsto_eLpNorm_condExp (ℱ := ℱ)
    (stronglyMeasurable_const.indicator (hsup _ hA))
  refine hlim.congr fun n ↦ ?_
  rw [eLpNorm_one_eq_lintegral_eNorm (stronglyMeasurable_condExp.aestronglyMeasurable.mono
    (ℱ.le n) |>.sub (stronglyMeasurable_const.indicator hA).aestronglyMeasurable)]
  refine lintegral_congr_ae ?_
  filter_upwards [measureReal_piecewise_mem_ae_eq_condExp P (F n) hA] with x hx
  simp only [Pi.sub_apply, hx, Pi.one_def]
  -- `ℱ n` is `Filtration.piFinset (F n)` by construction.
  rfl

/-- Since the resampling averages take values in `[0, 1]`, the `L¹` convergence of the averages
for `S` and for `T` gives the convergence of the integrals of their products to the probability
of `S ∩ T`. -/
private theorem tendsto_integral_mul_measureReal_piecewise_mem {F : ℕ → Finset ι}
    (hF : Monotone F) (hcover : ∀ i, ∃ n, i ∈ F n) {S T : Set (ι → Prop)} (hS : MeasurableSet S)
    (hT : MeasurableSet T) :
    Tendsto (fun n ↦ ∫ x, (Measure.infinitePi P).real {y | (F n).piecewise x y ∈ S} *
      (Measure.infinitePi P).real {y | (F n).piecewise x y ∈ T} ∂Measure.infinitePi P) atTop
      (𝓝 ((Measure.infinitePi P).real (S ∩ T))) := by
  set μ := Measure.infinitePi P
  set φ : ℕ → (ι → Prop) → ℝ := fun n x ↦ μ.real {y | (F n).piecewise x y ∈ S}
  set ψ : ℕ → (ι → Prop) → ℝ := fun n x ↦ μ.real {y | (F n).piecewise x y ∈ T}
  have hφm : ∀ n, Measurable (φ n) := fun n ↦ measurable_measureReal_piecewise_mem P (F n) hS
  have hψm : ∀ n, Measurable (ψ n) := fun n ↦ measurable_measureReal_piecewise_mem P (F n) hT
  have hφ1 : ∀ n x, |φ n x| ≤ 1 := fun n x ↦
    (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one
  have hψ1 : ∀ n x, |ψ n x| ≤ 1 := fun n x ↦
    (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one
  have hbound : ∀ n x, ‖φ n x * ψ n x - (S ∩ T).indicator 1 x‖ₑ ≤
      ‖φ n x - S.indicator 1 x‖ₑ + ‖ψ n x - T.indicator 1 x‖ₑ := fun n x ↦ by
    have hs : |S.indicator (1 : (ι → Prop) → ℝ) x| ≤ 1 := by
      by_cases hx : x ∈ S <;> simp [hx]
    rw [Set.inter_indicator_one, Pi.mul_apply, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show φ n x * ψ n x - S.indicator 1 x * T.indicator 1 x =
      (φ n x - S.indicator 1 x) * ψ n x + S.indicator 1 x * (ψ n x - T.indicator 1 x) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact mul_le_of_le_one_right (abs_nonneg _) (hψ1 n x)
    · exact mul_le_of_le_one_left (abs_nonneg _) hs
  rw [← integral_indicator_one (hS.inter hT)]
  refine tendsto_integral_of_L1 _
    (stronglyMeasurable_const.indicator (hS.inter hT)).aestronglyMeasurable
    (Eventually.of_forall fun n ↦ ?_) ?_
  · refine Integrable.of_bound ((hφm n).mul (hψm n)).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hφ1 n x) (hψ1 n x) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · have hsum := (tendsto_lintegral_enorm_measureReal_piecewise_mem_sub P hF hcover hS).add
      (tendsto_lintegral_enorm_measureReal_piecewise_mem_sub P hF hcover hT)
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
      fun n ↦ ?_
    exact (lintegral_mono (hbound n)).trans (lintegral_add_left
      (f := fun x ↦ ‖φ n x - S.indicator 1 x‖ₑ)
      ((hφm n).sub (measurable_const.indicator hS)).eNorm _).le

omit [DecidableEq ι] in
/-- **Harris's inequality.** Under a product of probability measures on `Prop` indexed by a
countable type, two measurable upper sets `S` and `T` of `ι → Prop` are positively correlated:
`μ S * μ T ≤ μ (S ∩ T)`. -/
theorem infinitePi_mul_le_of_isUpperSet [Countable ι] {S T : Set (ι → Prop)}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hSu : IsUpperSet S) (hTu : IsUpperSet T) :
    Measure.infinitePi P S * Measure.infinitePi P T ≤ Measure.infinitePi P (S ∩ T) := by
  classical
  let := Encodable.ofCountable ι
  -- Exhaust `ι` by the finite sets of indices with code below `n`.
  let F : ℕ → Finset ι := fun n ↦
    (Finset.range n).preimage Encodable.encode Encodable.encode_injective.injOn
  have hF : Monotone F := fun m n hmn i hi ↦ by
    simp only [F, Finset.mem_preimage, Finset.mem_range] at hi ⊢
    omega
  have hcover : ∀ i, ∃ n, i ∈ F n := fun i ↦ ⟨Encodable.encode i + 1, by simp [F]⟩
  have hreal := ge_of_tendsto' (tendsto_integral_mul_measureReal_piecewise_mem P hF hcover hS hT)
    fun n ↦ measureReal_mul_le_integral_mul P (F n) hS hT hSu hTu
  rwa [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul,
    ENNReal.toReal_le_toReal (by finiteness) (by finiteness)] at hreal

end TauCeti

namespace ProbabilityTheory

open unitInterval

variable {ι : Type*} [Countable ι] {u : Set ι} {S T : Set (Set ι)}

/-- **Harris's inequality for Bernoulli random sets.** For a countable type `ι`, `u : Set ι` and
`p ∈ [0, 1]`, two measurable increasing families of subsets of `ι` are positively correlated under
`setBer(u, p)`: `setBer(u, p) S * setBer(u, p) T ≤ setBer(u, p) (S ∩ T)`. -/
theorem setBernoulli_mul_le_of_isUpperSet (p : I) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hSu : IsUpperSet S) (hTu : IsUpperSet T) :
    setBer(u, p) S * setBer(u, p) T ≤ setBer(u, p) (S ∩ T) := by
  have hmono : Monotone fun P : ι → Prop ↦ {i | P i} := fun _ _ h i hi ↦ h i hi
  have hm : Measurable fun P : ι → Prop ↦ {i | P i} := MeasurableEquiv.setOfPred.measurable
  rw [setBernoulli_eq_map, Measure.map_apply hm hS, Measure.map_apply hm hT,
    Measure.map_apply hm (hS.inter hT), Set.preimage_inter]
  exact TauCeti.infinitePi_mul_le_of_isUpperSet _ (hm hS) (hm hT) (hSu.preimage hmono)
    (hTu.preimage hmono)

/-- **Harris's inequality for Bernoulli random sets**, for the real values of the measure. -/
theorem setBernoulli_real_mul_le_of_isUpperSet (p : I) (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hSu : IsUpperSet S) (hTu : IsUpperSet T) :
    setBer(u, p).real S * setBer(u, p).real T ≤ setBer(u, p).real (S ∩ T) := by
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (by finiteness) (setBernoulli_mul_le_of_isUpperSet p hS hT hSu hTu)

end ProbabilityTheory
