/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Papangelou
public import TauCeti.Probability.PointProcess.Finite.PoissonConfigLaw

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Densities of finite point processes and the Georgii–Nguyen–Zessin formula

A random finite configuration `X : Ω → Finset S` has density `f` against the Poisson reference
law `poissonConfigLaw μ W` when its law is `f · poissonConfigLaw μ W`. For a hereditary density
the Papangelou intensity `λ* = papangelou f` describes the law through the
**Georgii–Nguyen–Zessin formula**
`E ∑_{ξ ∈ X} g(ξ, X ∖ {ξ}) = ∫_W E[g(ξ, X) λ*(X, ξ)] dμ(ξ)`.
Its special case `f = 1` is the Mecke equation of the Poisson reference law, proved first by
splitting one coordinate off a tuple of independent points.

## Main definitions

* `TauCeti.HasConfigDensity P X μ W f`: `X` is measurable and its law under `P` is
  `f · poissonConfigLaw μ W`.

## Main statements

* `TauCeti.measurable_sum_erase`: for a jointly measurable `g`, the sum
  `x ↦ ∑ ξ ∈ x, g ξ (x.erase ξ)` is measurable on configurations.
* `TauCeti.lintegral_sum_erase_poissonConfigLaw`: the Mecke equation of the Poisson reference
  law on a window without atoms.
* `TauCeti.gnz_of_hasConfigDensity`: the Georgii–Nguyen–Zessin formula.

## References

* J. Møller and R. P. Waagepetersen, *Modern statistics for spatial point processes*,
  Scandinavian Journal of Statistics 34 (2007), (31), p. 657.
* D. Dereudre, *Introduction to the theory of Gibbs point processes*, in Stochastic Geometry,
  Lecture Notes in Mathematics 2237, Springer, 2019, Proposition 5.4, p. 192.

The proofs are adapted from B. Braams, `lean-MSSS`
(https://github.com/bjbraams/lean-MSSS).
-/

public section

noncomputable section

open MeasureTheory Function Finset
open scoped ENNReal NNReal TauCeti.FiniteConfiguration
open TauCeti.Probability

namespace TauCeti

variable {S : Type*}

section Tuples

variable [DecidableEq S]

/-- Prepending a point to a tuple inserts it into the configuration. -/
theorem toConfig_cons {n : ℕ} (ξ : S) (x : Fin n → S) :
    toConfig (Fin.cons ξ x : Fin (n + 1) → S) = insert ξ (toConfig x) := by
  ext a
  simp [Fin.exists_fin_succ, eq_comm]

/-- Removing the value of one entry from the configuration of a tuple with distinct entries
drops that entry. -/
theorem toConfig_erase_of_injective {n : ℕ} {x : Fin (n + 1) → S} (hx : Injective x)
    (i : Fin (n + 1)) :
    (toConfig x).erase (x i) = toConfig fun j ↦ x (i.succAbove j) := by
  ext a
  simp only [mem_erase, mem_toConfig]
  constructor
  · rintro ⟨ha, j, rfl⟩
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq fun he : j = i ↦ ha (congrArg x he)
    exact ⟨k, congrArg x hk⟩
  · rintro ⟨j, rfl⟩
    exact ⟨fun he ↦ i.succAbove_ne j (hx he), i.succAbove j, rfl⟩

end Tuples

section Measurability

variable [MeasurableSpace S] [DecidableEq S]

/-- Inserting a point into the configuration of a tuple is measurable in the point and the
tuple. -/
theorem measurable_insert_toConfig {β : Type*} [MeasurableSpace β] {F : Finset S → β}
    (hF : Measurable F) (n : ℕ) :
    Measurable fun z : S × (Fin n → S) ↦ F (insert z.1 (toConfig z.2)) := by
  have hm := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ S) 0).symm.measurable
  have h (z : S × (Fin n → S)) : F (insert z.1 (toConfig z.2)) =
      F (toConfig ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ S) 0).symm z)) := by
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.insertNth_zero',
      toConfig_cons]
  simp_rw [h]
  exact (hF.comp (measurable_toConfig _)).comp hm

/-- A function of a point and the configuration of the entries of a tuple with indices in a
fixed set `s` is measurable in the tuple. -/
private theorem measurable_apply_image {g : S → Finset S → ℝ≥0∞}
    (hg : ∀ k, Measurable fun z : S × (Fin k → S) ↦ g z.1 (toConfig z.2)) {n : ℕ} (i : Fin n)
    (s : Finset (Fin n)) :
    Measurable fun x : Fin n → S ↦ g (x i) (s.image x) := by
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  have hconfig (x : Fin n → S) : toConfig (fun j : Fin s.card ↦ x (e j)) = s.image x := by
    ext a
    simp only [mem_toConfig, mem_image]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨e j, (e j).property, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨e.symm ⟨j, hj⟩, by simp⟩
  have hmap : Measurable fun x : Fin n → S ↦ (x i, fun j : Fin s.card ↦ x (e j)) := by fun_prop
  simp_rw [← hconfig]
  exact (hg s.card).comp hmap

/-- A function of an entry of a tuple and of the configuration with that entry removed is
measurable in the tuple. -/
private theorem measurable_apply_erase [MeasurableEq S] {g : S → Finset S → ℝ≥0∞}
    (hg : ∀ k, Measurable fun z : S × (Fin k → S) ↦ g z.1 (toConfig z.2)) {n : ℕ}
    (i : Fin n) :
    Measurable fun x : Fin n → S ↦ g (x i) ((toConfig x).erase (x i)) := by
  -- the indices of the entries different from the `i`-th one
  let mask (x : Fin n → S) : Finset (Fin n) := univ.filter fun j ↦ x j ≠ x i
  have hm (s : Finset (Fin n)) : MeasurableSet {x : Fin n → S | mask x = s} := by
    have hset : {x : Fin n → S | mask x = s} = ⋂ j : Fin n, {x | x j ≠ x i ↔ j ∈ s} := by
      ext x
      simp [mask, Finset.ext_iff]
    rw [hset]
    refine MeasurableSet.iInter fun j ↦ ?_
    have heq := measurableSet_eq_fun (measurable_pi_apply j : Measurable fun x : Fin n → S ↦ x j)
      (measurable_pi_apply i)
    by_cases hj : j ∈ s
    · simp only [hj, iff_true]
      exact heq.compl
    · simpa only [hj, iff_false, not_not] using heq
  have he (x : Fin n → S) : (mask x).image x = (toConfig x).erase (x i) := by
    ext a
    simp only [mask, mem_image, mem_filter, mem_univ, true_and, mem_erase, mem_toConfig]
    constructor
    · rintro ⟨j, hji, rfl⟩
      exact ⟨hji, j, rfl⟩
    · rintro ⟨hai, j, rfl⟩
      exact ⟨j, hai, rfl⟩
  have hsum : Measurable fun x : Fin n → S ↦ ∑ s : Finset (Fin n),
      if mask x = s then g (x i) (s.image x) else 0 :=
    Finset.measurable_sum _ fun s _ ↦
      Measurable.ite (hm s) (measurable_apply_image hg i s) measurable_const
  convert hsum using 1
  funext x
  rw [Finset.sum_eq_single (mask x) (fun s _ hs ↦ by simp [Ne.symm hs]) (by simp), he]
  simp

/-- The sum `x ↦ ∑ ξ ∈ x, g ξ (x.erase ξ)` over the points of a configuration is measurable as
soon as `g` is measurable on every tuple space, in the form
`(ξ, x) ↦ g ξ (toConfig x)`. -/
theorem measurable_sum_erase_of_measurable_comp_toConfig [MeasurableEq S]
    {g : S → Finset S → ℝ≥0∞}
    (hg : ∀ n, Measurable fun z : S × (Fin n → S) ↦ g z.1 (toConfig z.2)) :
    Measurable fun x : Finset S ↦ ∑ ξ ∈ x, g ξ (x.erase ξ) := by
  refine (measurable_iff_measurable_comp_toConfig _).2 fun n ↦ ?_
  -- the indices of the first occurrences of the values of the tuple
  let first (x : Fin n → S) (i : Fin n) : Prop := ∀ j : Fin n, j < i → x j ≠ x i
  have hm (i : Fin n) : MeasurableSet {x | first x i} := by
    have hset : {x | first x i} = ⋂ j : Fin n, {x : Fin n → S | j < i → x j ≠ x i} := by
      ext
      simp [first]
    rw [hset]
    refine MeasurableSet.iInter fun j ↦ ?_
    by_cases hj : j < i
    · simp only [hj, true_implies]
      exact (measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)).compl
    · simp [hj]
  have hsum : Measurable fun x : Fin n → S ↦ ∑ i : Fin n,
      if first x i then g (x i) ((toConfig x).erase (x i)) else 0 :=
    Finset.measurable_sum _ fun i _ ↦
      Measurable.ite (hm i) (measurable_apply_erase hg i) measurable_const
  convert hsum using 1
  funext x
  rw [← Finset.sum_filter]
  have hs : (univ.filter (first x)).image x = toConfig x := by
    refine Finset.Subset.antisymm (fun a ha ↦ ?_) fun a ha ↦ ?_
    · obtain ⟨i, -, rfl⟩ := mem_image.1 ha
      exact (mem_toConfig x _).2 ⟨i, rfl⟩
    · obtain ⟨i, rfl⟩ := (mem_toConfig x a).1 ha
      let t := univ.filter fun j ↦ x j = x i
      have ht : t.Nonempty := ⟨i, by simp [t]⟩
      have hk := (mem_filter.1 (t.min'_mem ht)).2
      refine mem_image.2 ⟨t.min' ht, mem_filter.2 ⟨mem_univ _, fun j hj heq ↦ ?_⟩, hk⟩
      exact not_lt_of_ge (t.min'_le j (mem_filter.2 ⟨mem_univ _, heq.trans hk⟩)) hj
  nth_rw 1 [← hs]
  refine Finset.sum_image fun i hi j hj he ↦ ?_
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ((mem_filter.1 hj).2 i hij he).elim
  · exact hij
  · exact ((mem_filter.1 hi).2 j hij he.symm).elim

/-- For a jointly measurable `g`, the sum `x ↦ ∑ ξ ∈ x, g ξ (x.erase ξ)` over the points of a
configuration and the remaining configurations is measurable. -/
theorem measurable_sum_erase [MeasurableEq S] {g : S → Finset S → ℝ≥0∞}
    (hg : Measurable (uncurry g)) :
    Measurable fun x : Finset S ↦ ∑ ξ ∈ x, g ξ (x.erase ξ) :=
  measurable_sum_erase_of_measurable_comp_toConfig fun n ↦
    hg.comp (measurable_fst.prodMk ((measurable_toConfig n).comp measurable_snd))

end Measurability

section Mecke

variable [MeasurableSpace S] [DecidableEq S] [MeasurableEq S]

/-- Over `n + 1` independent points without atoms, the sum of `g` over the points and the
remaining configurations has `n + 1` equal contributions, one for each coordinate. -/
private theorem lintegral_pi_sum_erase {ν : Measure S} [SigmaFinite ν] [NullSingletonClass ν]
    {g : S → Finset S → ℝ≥0∞}
    (hg : ∀ n, Measurable fun z : S × (Fin n → S) ↦ g z.1 (toConfig z.2)) (n : ℕ) :
    ∫⁻ x, ∑ ξ ∈ toConfig x, g ξ ((toConfig x).erase ξ) ∂Measure.pi (fun _ : Fin (n + 1) ↦ ν) =
      (n + 1 : ℝ≥0∞) * ∫⁻ a, ∫⁻ x, g a (toConfig x) ∂Measure.pi (fun _ : Fin n ↦ ν) ∂ν := by
  have ha (i : Fin (n + 1)) : Measurable
      (fun x : Fin (n + 1) → S ↦ g (x i) (toConfig fun j ↦ x (i.succAbove j))) :=
    (hg n).comp (MeasurableEquiv.piFinSuccAbove (fun _ ↦ S) i).measurable
  have hcoord (i : Fin (n + 1)) :
      ∫⁻ x, g (x i) (toConfig fun j ↦ x (i.succAbove j)) ∂Measure.pi (fun _ ↦ ν) =
        ∫⁻ a, ∫⁻ x, g a (toConfig x) ∂Measure.pi (fun _ : Fin n ↦ ν) ∂ν :=
    ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) i).lintegral_comp
      (hg n)).trans (lintegral_prod _ (hg n).aemeasurable)
  calc _ = ∫⁻ x : Fin (n + 1) → S, ∑ i, g (x i) (toConfig fun j ↦ x (i.succAbove j))
        ∂Measure.pi (fun _ ↦ ν) := by
        refine lintegral_congr_ae ?_
        filter_upwards [Probability.ae_injective_pi fun _ : Fin (n + 1) ↦ ν] with x hx
        nth_rw 1 [toConfig_def]
        rw [Finset.sum_image fun _ _ _ _ he ↦ hx he]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [toConfig_erase_of_injective hx i]
    _ = _ := by
        rw [lintegral_finsetSum _ fun i _ ↦ ha i]
        simp_rw [hcoord]
        rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]

/-- **The Mecke equation** of the Poisson reference law on a window without atoms:
`E ∑_{ξ ∈ X} g(ξ, X ∖ {ξ}) = ∫_W E g(ξ, X) dμ(ξ)`, for `g` measurable on every tuple space.
For `μ W = ∞` both sides are `0`. -/
theorem lintegral_sum_erase_poissonConfigLaw (μ : Measure S) {W : Set S}
    [NullSingletonClass (μ.restrict W)] {g : S → Finset S → ℝ≥0∞}
    (hg : ∀ n, Measurable fun z : S × (Fin n → S) ↦ g z.1 (toConfig z.2)) :
    ∫⁻ x, ∑ ξ ∈ x, g ξ (x.erase ξ) ∂poissonConfigLaw μ W =
      ∫⁻ ξ in W, ∫⁻ x, g ξ x ∂poissonConfigLaw μ W ∂μ := by
  rcases eq_or_ne (μ W) ∞ with hW | hW
  · simp [poissonConfigLaw_eq_zero_of_measure_eq_top μ hW]
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
  -- the Poisson weight of `n + 1` points times `n + 1` is the Poisson weight of `n` points
  have hweight (c : ℝ≥0∞) (n : ℕ) :
      c / ((n + 1).factorial : ℝ≥0∞) * (n + 1 : ℝ≥0∞) = c / n.factorial := by
    rw [Nat.factorial_succ, Nat.cast_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (by simp) (by simp), Nat.cast_add, Nat.cast_one, mul_comm, ← mul_assoc,
      ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul, mul_comm]
  have hgξ (ξ : S) : Measurable (g ξ) := (measurable_iff_measurable_comp_toConfig _).2 fun n ↦
    (hg n).comp (measurable_const.prodMk measurable_id)
  have hterm (n : ℕ) : Measurable fun a ↦ (ENNReal.expNeg (μ W) : ℝ≥0∞) / n.factorial *
      ∫⁻ x, g a (toConfig x) ∂Measure.pi (fun _ : Fin n ↦ μ.restrict W) :=
    measurable_const.mul (hg n).lintegral_prod_right'
  rw [lintegral_poissonConfigLaw μ W (measurable_sum_erase_of_measurable_comp_toConfig hg)]
  simp_rw [lintegral_poissonConfigLaw μ W (hgξ _)]
  rw [lintegral_tsum fun n ↦ (hterm n).aemeasurable, tsum_eq_zero_add' CompleteLattice.summable]
  simp only [toConfig_eq_empty, sum_empty, lintegral_zero, mul_zero, zero_add]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_pi_sum_erase hg, ← mul_assoc, hweight,
    lintegral_const_mul _ (hg n).lintegral_prod_right']

end Mecke

section Density

variable [MeasurableSpace S] {Ω : Type*} [MeasurableSpace Ω]

/-- A random configuration `X` **has density** `f` against the Poisson reference law
`poissonConfigLaw μ W`: `X` is measurable and its law under `P` is `f · poissonConfigLaw μ W`. -/
def HasConfigDensity (P : Measure Ω) (X : Ω → Finset S) (μ : Measure S) (W : Set S)
    (f : Finset S → ℝ≥0) : Prop :=
  Measurable X ∧ P.map X = (poissonConfigLaw μ W).withDensity fun x => (f x : ℝ≥0∞)

/-- Unfolding lemma for `HasConfigDensity`. -/
theorem hasConfigDensity_iff {P : Measure Ω} {X : Ω → Finset S} {μ : Measure S} {W : Set S}
    {f : Finset S → ℝ≥0} :
    HasConfigDensity P X μ W f ↔
      Measurable X ∧ P.map X = (poissonConfigLaw μ W).withDensity fun x => (f x : ℝ≥0∞) :=
  Iff.rfl

/-- The expectation of a function of a random configuration with density `f` is the Poisson
expectation of the function weighted by `f`. -/
theorem HasConfigDensity.lintegral_comp {P : Measure Ω} {X : Ω → Finset S} {μ : Measure S}
    {W : Set S} {f : Finset S → ℝ≥0} (hX : HasConfigDensity P X μ W f) (hf : Measurable f)
    {F : Finset S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (X ω) ∂P = ∫⁻ x, f x * F x ∂poissonConfigLaw μ W := by
  rw [← lintegral_map hF hX.1, hX.2,
    lintegral_withDensity_eq_lintegral_mul _ hf.coe_nnreal_ennreal hF]
  simp only [Pi.mul_apply]

variable [DecidableEq S] [MeasurableEq S]

/-- **The Georgii–Nguyen–Zessin formula.** If the random configuration `X` has a measurable
hereditary density `f` against the Poisson reference law on a window `W` without atoms,
then for every measurable `g ≥ 0`,
`E ∑_{ξ ∈ X} g(ξ, X ∖ {ξ}) = ∫_W E[g(ξ, X) λ*(X, ξ)] dμ(ξ)`, with `λ* = papangelou f`. -/
theorem gnz_of_hasConfigDensity {P : Measure Ω} {X : Ω → Finset S} {μ : Measure S} {W : Set S}
    [NullSingletonClass (μ.restrict W)] {f : Finset S → ℝ≥0}
    (hf : Measurable f) (hX : HasConfigDensity P X μ W f) (hher : IsHereditary f)
    {g : S → Finset S → ℝ≥0∞} (hg : Measurable (uncurry g)) :
    ∫⁻ ω, ∑ ξ ∈ X ω, g ξ ((X ω).erase ξ) ∂P =
      ∫⁻ ξ in W, ∫⁻ ω, g ξ (X ω) * papangelou f (X ω) ξ ∂P ∂μ := by
  have hgn (n : ℕ) : Measurable fun z : S × (Fin n → S) ↦ g z.1 (toConfig z.2) :=
    hg.comp (measurable_fst.prodMk ((measurable_toConfig n).comp measurable_snd))
  -- the test function weighted by the density of the configuration with the point added
  set g' : S → Finset S → ℝ≥0∞ := fun ξ y ↦ (f (insert ξ y) : ℝ≥0∞) * g ξ y with hg'
  have hg'n (n : ℕ) : Measurable fun z : S × (Fin n → S) ↦ g' z.1 (toConfig z.2) :=
    (measurable_insert_toConfig hf.coe_nnreal_ennreal n).mul (hgn n)
  have he (x : Finset S) :
      (f x : ℝ≥0∞) * ∑ ξ ∈ x, g ξ (x.erase ξ) = ∑ ξ ∈ x, g' ξ (x.erase ξ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ξ hξ ↦ by simp only [hg', Finset.insert_erase hξ]
  rw [hX.lintegral_comp hf (measurable_sum_erase hg)]
  simp_rw [he]
  rw [lintegral_sum_erase_poissonConfigLaw μ hg'n]
  refine lintegral_congr fun ξ ↦ ?_
  have hp : Measurable fun x : Finset S ↦ papangelou f x ξ := by
    simp_rw [papangelou_def]
    exact (measurable_iff_measurable_comp_toConfig _).2 fun n ↦
      ((measurable_insert_toConfig hf n).comp (measurable_const.prodMk measurable_id)).div
        (hf.comp (measurable_toConfig n))
  have hgξ : Measurable (g ξ) := hg.comp (measurable_const.prodMk measurable_id)
  rw [hX.lintegral_comp hf (F := fun x ↦ g ξ x * papangelou f x ξ)
    (hgξ.mul hp.coe_nnreal_ennreal)]
  refine lintegral_congr fun x ↦ ?_
  simp only [hg', ← hher.papangelou_mul x ξ, ENNReal.coe_mul]
  ring

end Density

end TauCeti
