/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Probability.LatticeFieldTheory.FreeField
public import TauCeti.Probability.LatticeFieldTheory.RescaledField
public import TauCeti.Probability.RandomField.TestFunction

import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.Probability.LatticeFieldTheory.Correlation

/-!
# Reachable random fields

A random field on `ℝ^d` is reachable from a class `C` of single-site measures if it is a scaling
limit of nearest-neighbour ferromagnetic lattice fields with single-site measures in `C`. The limit
is taken along a *reachability scheme*: single-site measures `ρ_n ∈ C`, coupling strengths
`J_n ≥ 0`, real scales `L_n ≥ 1` with `L_n → ∞`, and boxes `V_{R_{n,k}}`, `R_{n,k} ≥ L_n`, with
`R_{n,k} → ∞` as `k → ∞`. At the stage `(n, k)` the scheme has the free-boundary Gibbs measure on
the box and, for every test function `f`, the rescaled lattice field `T_f` at the scale `L_n`,
normalised by the block second moment. The joint law of finitely many `T_f` is required to converge
weakly first as `k → ∞` (infinite volume) and then as `n → ∞` (continuum limit).

## Main declarations

* `TauCeti.LatticeFieldTheory.ReachabilityScheme d C`: the reachability schemes for a class `C` of
  measures on `ℝ`, with stability recorded as the Gibbs measures being probability measures, and
  square integrable spins. For admissible single-site measures, and for Gaussian ones with
  `b_n ≤ -(d J_n)`, these two conditions hold automatically: `ReachabilityScheme.ofIsAdmissible` and
  `ReachabilityScheme.ofGaussian`.
* `ReachabilityScheme.fieldLaw`: the joint law of finitely many rescaled fields at a stage.
* `ReachabilityScheme.HasLimitLaw S f ν`: the double limit of the laws along the finite family `f`
  is `ν`. The limit is unique (`HasLimitLaw.unique`), and is compatible with continuous maps
  (`HasLimitLaw.map`), closed conditions (`HasLimitLaw.ae_mem_of_isClosed`) and lower bounds of
  integrals (`HasLimitLaw.lintegral_le_liminf_liminf`).
* `ReachabilityScheme.Converges`: every finite family of test functions has a double limit.
* `ReachabilityScheme.HasLimitField S T P`: `T` is a linear random field over `P` whose
  finite-dimensional laws are the double limits of `S`.
* `TauCeti.LatticeFieldTheory.IsReachableField C T P`: `T` is the limit field of a reachability
  scheme for `C`. This is monotone in `C` (`IsReachableField.mono`).

The existence of the limit field of a convergent scheme, and its symmetries, are in
`TauCeti.Probability.LatticeFieldTheory.Reachability.Structure`.

## Implementation notes

The scales are real, as is the lattice spacing `1 / L`. The class `C` is a set of measures on `ℝ`. A
class of `ProbabilityMeasure ℝ`, such as the Griffiths–Simon class, enters through its image under
the coercion to measures.

## References

* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), Definition 1.1 and footnote 2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction CompactlySupported ENNReal

namespace TauCeti.LatticeFieldTheory

/-- A **reachability scheme** for a class `C` of single-site measures: single-site measures
`ρ n ∈ C`, strengths `J n ≥ 0` of the nearest-neighbour coupling, real scales `L n ≥ 1` with
`L n → ∞`, and radii `R n k ≥ L n` of boxes with `R n k → ∞` as `k → ∞`, such that every Gibbs
measure on these boxes is a probability measure, that is, the triple is stable, with square
integrable spins. -/
structure ReachabilityScheme (d : ℕ) (C : Set (Measure ℝ)) where
  /-- The single-site measures. -/
  ρ : ℕ → Measure ℝ
  /-- The strengths of the nearest-neighbour coupling. -/
  J : ℕ → ℝ
  /-- The scales. -/
  L : ℕ → ℝ
  /-- The radii of the boxes. -/
  R : ℕ → ℕ → ℕ
  /-- The single-site measures belong to the class. -/
  mem (n : ℕ) : ρ n ∈ C
  /-- The single-site measures are probability measures. -/
  isProbabilityMeasure_ρ (n : ℕ) : IsProbabilityMeasure (ρ n)
  /-- The couplings are ferromagnetic. -/
  J_nonneg (n : ℕ) : 0 ≤ J n
  /-- The scales are at least one. -/
  one_le_L (n : ℕ) : 1 ≤ L n
  /-- The scales tend to infinity. -/
  tendsto_L : Tendsto L atTop atTop
  /-- Every box contains the block of its scale. -/
  L_le_R (n k : ℕ) : L n ≤ R n k
  /-- At each scale the boxes exhaust the lattice. -/
  tendsto_R (n : ℕ) : Tendsto (R n) atTop atTop
  /-- Every Gibbs measure of the scheme is a probability measure. -/
  isProbabilityMeasure_boxGibbs (n k : ℕ) :
    IsProbabilityMeasure (boxGibbs d (J n • nearestNeighborCoupling d) (ρ n) (R n k))
  /-- The spins are square integrable under every Gibbs measure of the scheme. -/
  integrable_sq (n k : ℕ) (x : Fin d → ℤ) : Integrable (fun ω : (Fin d → ℤ) → ℝ ↦ ω x ^ 2)
    (boxGibbs d (J n • nearestNeighborCoupling d) (ρ n) (R n k))

namespace ReachabilityScheme

variable {d : ℕ} {C C' : Set (Measure ℝ)}

/-! ### Constructions of schemes -/

/-- A reachability scheme for a class is one for every larger class. -/
@[expose, simps ρ J L R]
def mono (S : ReachabilityScheme d C) (h : C ⊆ C') : ReachabilityScheme d C' :=
  { S with mem := fun n ↦ h (S.mem n) }

/-- For admissible single-site measures, stability and the square integrability of the spins are
automatic. -/
@[expose, simps ρ J L R]
def ofIsAdmissible (ρ : ℕ → Measure ℝ) (J L : ℕ → ℝ) (R : ℕ → ℕ → ℕ) (hC : ∀ n, ρ n ∈ C)
    (hρ : ∀ n, IsProbabilityMeasure (ρ n)) (hadm : ∀ n, IsAdmissible (ρ n)) (hJ : ∀ n, 0 ≤ J n)
    (hL : ∀ n, 1 ≤ L n) (hL' : Tendsto L atTop atTop) (hR : ∀ n k, L n ≤ R n k)
    (hR' : ∀ n, Tendsto (R n) atTop atTop) : ReachabilityScheme d C where
  ρ := ρ
  J := J
  L := L
  R := R
  mem := hC
  isProbabilityMeasure_ρ := hρ
  J_nonneg := hJ
  one_le_L := hL
  tendsto_L := hL'
  L_le_R := hR
  tendsto_R := hR'
  isProbabilityMeasure_boxGibbs n _ := (hadm n).isProbabilityMeasure_finiteVolumeGibbs _ _
  integrable_sq n _ x := (memLp_apply_finiteVolumeGibbs
    (fun y ↦ (hadm n).memLp_eval_gibbsMeasure _ y ENNReal.ofNat_ne_top) x).integrable_sq

/-- For the Gaussian single-site measures `γ_b` with `b n < 0` and `b n ≤ -(d J n)`, stability and
the square integrability of the spins are automatic. -/
@[expose, simps ρ J L R]
def ofGaussian [NeZero d] (b J L : ℕ → ℝ) (R : ℕ → ℕ → ℕ) (hC : ∀ n, phi4Measure 0 (b n) ∈ C)
    (hb : ∀ n, b n < 0) (hJ : ∀ n, 0 ≤ J n) (hbJ : ∀ n, b n ≤ -(d * J n))
    (hL : ∀ n, 1 ≤ L n) (hL' : Tendsto L atTop atTop) (hR : ∀ n k, L n ≤ R n k)
    (hR' : ∀ n, Tendsto (R n) atTop atTop) : ReachabilityScheme d C where
  ρ n := phi4Measure 0 (b n)
  J := J
  L := L
  R := R
  mem := hC
  isProbabilityMeasure_ρ n := isProbabilityMeasure_phi4Measure_iff.mpr (.inr ⟨rfl, hb n⟩)
  J_nonneg := hJ
  one_le_L := hL
  tendsto_L := hL'
  L_le_R := hR
  tendsto_R := hR'
  isProbabilityMeasure_boxGibbs n _ :=
    have := isProbabilityMeasure_phi4Measure_iff.mpr (.inr ⟨rfl, hb n⟩)
    isProbabilityMeasure_finiteVolumeGibbs
      (partitionFunction_smul_nearestNeighborCoupling_ne_top (hJ n) (hb n) (hbJ n) _)
  integrable_sq n _ x := (memLp_apply_finiteVolumeGibbs
    (fun y ↦ memLp_eval_gibbsMeasure_phi4Measure_zero_left (hb n)
      (partitionFunction_smul_nearestNeighborCoupling_ne_top (hJ n) (hb n) (hbJ n) _) y
        ENNReal.ofNat_ne_top) x).integrable_sq

/-! ### The Gibbs measures and the rescaled fields -/

variable (S : ReachabilityScheme d C) (n k : ℕ)

/-- The Gibbs measure at the stage `(n, k)` of a reachability scheme. -/
abbrev gibbs : Measure ((Fin d → ℤ) → ℝ) :=
  boxGibbs d (S.J n • nearestNeighborCoupling d) (S.ρ n) (S.R n k)

instance instIsProbabilityMeasureGibbs : IsProbabilityMeasure (S.gibbs n k) :=
  S.isProbabilityMeasure_boxGibbs n k

/-- The rescaled lattice field `T_f` at the stage `(n, k)` of a reachability scheme, at the scale
`S.L n` and normalised by the block second moment. -/
abbrev field (f : EuclideanSpace ℝ (Fin d) → ℝ) (ω : (Fin d → ℤ) → ℝ) : ℝ :=
  rescaledField (S.L n) (S.R n k)
    (blockSecondMoment d (S.J n • nearestNeighborCoupling d) (S.ρ n) (S.L n) (S.R n k)) f ω

/-- The spins are square integrable under the Gibbs measures of a scheme. -/
theorem memLp_two_eval (x : Fin d → ℤ) : MemLp (fun ω ↦ ω x) 2 (S.gibbs n k) :=
  (memLp_two_iff_integrable_sq (measurable_pi_apply x).aestronglyMeasurable).mpr
    (S.integrable_sq n k x)

/-- The rescaled fields of a scheme are square integrable. -/
theorem memLp_two_field (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    MemLp (S.field n k f) 2 (S.gibbs n k) := by
  rw [show S.field n k f = _ from funext (rescaledField_def _ _ _ f)]
  exact (memLp_finsetSum _ fun x _ ↦ (S.memLp_two_eval n k x).const_mul _).const_mul _

/-- **Normalisation.** Unless the single-site measure is `δ₀`, the rescaled field of the indicator
function of `[-1, 1]^d` has second moment `1` at every stage of a scheme. -/
theorem integral_field_indicator_sq (h : S.ρ n ≠ Measure.dirac 0) :
    ∫ ω, S.field n k ({y | ∀ i, |y i| ≤ 1}.indicator 1) ω ^ 2 ∂S.gibbs n k = 1 := by
  have := S.isProbabilityMeasure_ρ n
  refine integral_rescaledField_indicator_sq _ (zero_lt_one.trans_le (S.one_le_L n)) ?_
  refine (blockSecondMoment_eq_zero_iff _ (fun hZ ↦ ?_) fun x _ ↦ S.memLp_two_eval n k x).not.mpr h
  refine IsProbabilityMeasure.ne_zero (S.gibbs n k) ((finiteVolumeGibbs_def _ _ _).trans ?_)
  rw [gibbsMeasure_of_partitionFunction_eq_top hZ, Measure.map_zero]

/-! ### Laws of finite families of rescaled fields -/

variable {ι κ : Type*} (f : ι → C_c(EuclideanSpace ℝ (Fin d), ℝ))

/-- A family of rescaled fields at a stage of a scheme is a random vector. -/
theorem measurable_field_pi : Measurable fun ω i ↦ S.field n k (f i) ω :=
  measurable_pi_iff.mpr fun _ ↦ measurable_rescaledField _ _ _ _

/-- The joint law of the rescaled fields `(T_{f i})_i` at the stage `(n, k)` of a reachability
scheme. -/
def fieldLaw : ProbabilityMeasure (ι → ℝ) :=
  (S.gibbs n k).toProbabilityMeasure.map fun ω i ↦ S.field n k (f i) ω

/-- The law of the rescaled fields as an image of the Gibbs measure. -/
theorem toMeasure_fieldLaw :
    (S.fieldLaw n k f : Measure (ι → ℝ)) =
      (S.gibbs n k).map fun ω i ↦ S.field n k (f i) ω := by
  rw [fieldLaw, ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]

/-- The laws of the rescaled fields do not depend on the class to which the single-site measures of
the scheme are said to belong. -/
@[simp]
theorem fieldLaw_mono (h : C ⊆ C') : (S.mono h).fieldLaw n k f = S.fieldLaw n k f :=
  (rfl)

/-- The image under a measurable map of the joint law of the fields. -/
theorem toMeasure_map_fieldLaw {E : Type*} [MeasurableSpace E] {φ : (ι → ℝ) → E}
    (hφ : Measurable φ) :
    ((S.fieldLaw n k f).map φ : Measure E) =
      (S.gibbs n k).map fun ω ↦ φ fun i ↦ S.field n k (f i) ω := by
  rw [ProbabilityMeasure.toMeasure_map, toMeasure_fieldLaw,
    Measure.map_map hφ (S.measurable_field_pi n k f)]
  rfl

/-- The joint law of a subfamily, or a reindexed family, of fields. -/
theorem fieldLaw_comp (e : κ → ι) :
    S.fieldLaw n k (f ∘ e) = (S.fieldLaw n k f).map (· ∘ e) := by
  refine ProbabilityMeasure.toMeasure_injective ?_
  rw [toMeasure_map_fieldLaw _ _ _ _ (by fun_prop), toMeasure_fieldLaw]
  rfl

/-- An almost sure property of the joint law of the fields. -/
theorem ae_fieldLaw_iff {p : (ι → ℝ) → Prop} (hp : MeasurableSet {v | p v}) :
    (∀ᵐ v ∂(S.fieldLaw n k f : Measure (ι → ℝ)), p v) ↔
      ∀ᵐ ω ∂S.gibbs n k, p fun i ↦ S.field n k (f i) ω := by
  rw [toMeasure_fieldLaw, ae_map_iff (S.measurable_field_pi n k f).aemeasurable hp]

/-! ### Double limits -/

section HasLimitLaw

variable [Finite ι] [Finite κ] {f} {ν ν' : ProbabilityMeasure (ι → ℝ)}

variable (f ν) in
/-- The probability measure `ν` is the double limit of a reachability scheme along the finite family
`f` of test functions: for each `n` the joint laws of the rescaled fields `(T_{f i})_i` at the
stages `(n, k)` converge weakly as `k → ∞`, and their limits converge weakly to `ν` as `n → ∞`. -/
def HasLimitLaw : Prop :=
  ∃ νs : ℕ → ProbabilityMeasure (ι → ℝ),
    (∀ n, Tendsto (fun k ↦ S.fieldLaw n k f) atTop (𝓝 (νs n))) ∧ Tendsto νs atTop (𝓝 ν)

variable {S}

/-- The definition of a double limit, as an `Iff` for establishing and using it. -/
theorem hasLimitLaw_iff :
    S.HasLimitLaw f ν ↔ ∃ νs : ℕ → ProbabilityMeasure (ι → ℝ),
      (∀ n, Tendsto (fun k ↦ S.fieldLaw n k f) atTop (𝓝 (νs n))) ∧ Tendsto νs atTop (𝓝 ν) :=
  Iff.rfl

/-- Double limits in terms of the integrals of bounded continuous functions. -/
theorem hasLimitLaw_iff_forall_integral_tendsto :
    S.HasLimitLaw f ν ↔ ∃ νs : ℕ → ProbabilityMeasure (ι → ℝ),
      (∀ (n : ℕ) (g : (ι → ℝ) →ᵇ ℝ), Tendsto (fun k ↦ ∫ ω, g fun i ↦ S.field n k (f i) ω
        ∂S.gibbs n k) atTop (𝓝 (∫ v, g v ∂(νs n : Measure (ι → ℝ))))) ∧
      ∀ g : (ι → ℝ) →ᵇ ℝ, Tendsto (fun n ↦ ∫ v, g v ∂(νs n : Measure (ι → ℝ))) atTop
        (𝓝 (∫ v, g v ∂(ν : Measure (ι → ℝ)))) := by
  have h (n k : ℕ) (g : (ι → ℝ) →ᵇ ℝ) : ∫ v, g v ∂(S.fieldLaw n k f : Measure (ι → ℝ)) =
      ∫ ω, g fun i ↦ S.field n k (f i) ω ∂S.gibbs n k := by
    rw [toMeasure_fieldLaw, integral_map (S.measurable_field_pi n k f).aemeasurable
      g.continuous.aestronglyMeasurable]
  simp_rw [HasLimitLaw, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto, h]

@[simp]
theorem hasLimitLaw_mono_iff (h : C ⊆ C') : (S.mono h).HasLimitLaw f ν ↔ S.HasLimitLaw f ν := by
  simp [HasLimitLaw]

namespace HasLimitLaw

/-- The double limit of a scheme along a finite family of test functions is unique. -/
theorem unique (h : S.HasLimitLaw f ν) (h' : S.HasLimitLaw f ν') : ν = ν' := by
  obtain ⟨νs, h1, h2⟩ := h
  obtain ⟨νs', h1', h2'⟩ := h'
  obtain rfl : νs = νs' := funext fun n ↦ tendsto_nhds_unique (h1 n) (h1' n)
  exact tendsto_nhds_unique h2 h2'

/-- Two families of test functions whose fields have the same joint law at every stage have the same
double limit. -/
theorem congr (h : S.HasLimitLaw f ν) {f' : ι → C_c(EuclideanSpace ℝ (Fin d), ℝ)}
    (hf : ∀ n k, S.fieldLaw n k f' = S.fieldLaw n k f) : S.HasLimitLaw f' ν := by
  simpa only [hasLimitLaw_iff, hf] using h

/-- If at every stage the joint law of the fields of `f'` is the image of the joint law of the
fields of `f` under a fixed continuous map, then so is the double limit. -/
theorem map (h : S.HasLimitLaw f ν) {φ : (ι → ℝ) → κ → ℝ} (hφ : Continuous φ)
    {f' : κ → C_c(EuclideanSpace ℝ (Fin d), ℝ)}
    (hf : ∀ n k, S.fieldLaw n k f' = (S.fieldLaw n k f).map φ) : S.HasLimitLaw f' (ν.map φ) := by
  obtain ⟨νs, h1, h2⟩ := h
  refine ⟨fun n ↦ (νs n).map φ, fun n ↦ ?_, ?_⟩
  · simpa only [hf] using
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (h1 n) hφ
  · exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h2 hφ

/-- The double limit along a subfamily, or a reindexed family, is the corresponding marginal. -/
theorem comp (h : S.HasLimitLaw f ν) (e : κ → ι) : S.HasLimitLaw (f ∘ e) (ν.map (· ∘ e)) :=
  h.map (by fun_prop) fun n k ↦ S.fieldLaw_comp n k f e

/-- A closed condition that holds almost surely at every stage of a scheme holds almost surely in
the double limit. -/
theorem ae_mem_of_isClosed (h : S.HasLimitLaw f ν) {K : Set (ι → ℝ)} (hK : IsClosed K)
    (hS : ∀ n k, ∀ᵐ ω ∂S.gibbs n k, (fun i ↦ S.field n k (f i) ω) ∈ K) :
    ∀ᵐ v ∂(ν : Measure (ι → ℝ)), v ∈ K := by
  obtain ⟨νs, h1, h2⟩ := h
  refine mem_ae_iff.mpr (ProbabilityMeasure.measure_compl_eq_zero_of_tendsto hK
    (.of_forall fun n ↦ ProbabilityMeasure.measure_compl_eq_zero_of_tendsto hK
      (.of_forall fun k ↦ mem_ae_iff.mp ?_) (h1 n)) h2)
  exact (S.ae_fieldLaw_iff n k f hK.measurableSet).mpr (hS n k)

/-- **Lower semicontinuity.** The integral of a nonnegative continuous function under the double
limit is at most the double lower limit of its integrals at the stages of the scheme. -/
theorem lintegral_le_liminf_liminf (h : S.HasLimitLaw f ν) {g : (ι → ℝ) → ℝ} (hg : Continuous g)
    (hg0 : 0 ≤ g) :
    ∫⁻ v, ENNReal.ofReal (g v) ∂(ν : Measure (ι → ℝ)) ≤ liminf (fun n ↦ liminf (fun k ↦
      ∫⁻ ω, ENNReal.ofReal (g fun i ↦ S.field n k (f i) ω) ∂S.gibbs n k) atTop) atTop := by
  obtain ⟨νs, h1, h2⟩ := h
  refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hg hg0
    fun G hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto h2 hG).trans
      (liminf_le_liminf (.of_forall fun n ↦ ?_))
  refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hg hg0
    fun G hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto (h1 n) hG).trans_eq ?_
  congr 1 with k
  rw [toMeasure_fieldLaw, lintegral_map (by fun_prop) (S.measurable_field_pi n k f)]

end HasLimitLaw

end HasLimitLaw

/-- A reachability scheme **converges** if every finite family of test functions has a double
limit. -/
def Converges : Prop :=
  ∀ F : Finset C_c(EuclideanSpace ℝ (Fin d), ℝ), ∃ ν : ProbabilityMeasure (F → ℝ),
    S.HasLimitLaw (fun f : F ↦ f.val) ν

variable {S}

/-- The convergence of a scheme, as an `Iff` for establishing and using it. -/
theorem converges_iff :
    S.Converges ↔ ∀ F : Finset C_c(EuclideanSpace ℝ (Fin d), ℝ),
      ∃ ν : ProbabilityMeasure (F → ℝ), S.HasLimitLaw (fun f : F ↦ f.val) ν :=
  Iff.rfl

@[simp]
theorem converges_mono_iff (h : C ⊆ C') : (S.mono h).Converges ↔ S.Converges := by
  simp [converges_iff]

/-- A convergent scheme has a double limit along every finite family of test functions, possibly
with repetitions. -/
theorem Converges.exists_hasLimitLaw (hS : S.Converges) [Finite ι]
    (f : ι → C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    ∃ ν : ProbabilityMeasure (ι → ℝ), S.HasLimitLaw f ν := by
  obtain ⟨ν, hν⟩ := hS (Set.finite_range f).toFinset
  exact ⟨_, hν.comp fun i ↦ ⟨f i, by simp⟩⟩

/-! ### Limit fields -/

variable {Ω : Type*} [MeasurableSpace Ω] {T : C_c(EuclideanSpace ℝ (Fin d), ℝ) → Ω → ℝ}
  {P : Measure Ω}

variable (S T P) in
/-- `T` is a **limit field** of a reachability scheme: a linear random field whose
finite-dimensional laws are the double limits of the scheme. -/
structure HasLimitField : Prop where
  /-- The limit field is a linear random field. -/
  isLinearRandomField : IsLinearRandomField T P
  /-- The finite-dimensional laws of the limit field are the double limits of the scheme. -/
  exists_hasLimitLaw_finset (F : Finset C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    ∃ ν : ProbabilityMeasure (F → ℝ), S.HasLimitLaw (fun f : F ↦ f.val) ν ∧
      P.map (fun ω (f : F) ↦ T f ω) = ν

@[simp]
theorem hasLimitField_mono_iff (h : C ⊆ C') :
    (S.mono h).HasLimitField T P ↔ S.HasLimitField T P :=
  ⟨fun H ↦ ⟨H.isLinearRandomField, by simpa using H.exists_hasLimitLaw_finset⟩,
    fun H ↦ ⟨H.isLinearRandomField, by simpa using H.exists_hasLimitLaw_finset⟩⟩

namespace HasLimitField

/-- A scheme with a limit field converges. -/
theorem converges (h : S.HasLimitField T P) : S.Converges := fun F ↦
  (h.exists_hasLimitLaw_finset F).imp fun _ hν ↦ hν.1

/-- A limit field lives on a probability space. -/
theorem isProbabilityMeasure (h : S.HasLimitField T P) : IsProbabilityMeasure P := by
  obtain ⟨ν, -, hν⟩ := h.exists_hasLimitLaw_finset ∅
  have hP : IsProbabilityMeasure
      (P.map fun ω (f : (∅ : Finset C_c(EuclideanSpace ℝ (Fin d), ℝ))) ↦ T f ω) := by
    rw [hν]
    infer_instance
  have hT := h.isLinearRandomField.measurable
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mp hP

/-- The joint law of finitely many values of a limit field, for a family of test functions possibly
with repetitions, is the double limit of the scheme. -/
theorem hasLimitLaw [Finite ι] [IsProbabilityMeasure P] (h : S.HasLimitField T P)
    (f : ι → C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    S.HasLimitLaw f (P.toProbabilityMeasure.map fun ω i ↦ T (f i) ω) := by
  obtain ⟨ν, hν, hP⟩ := h.exists_hasLimitLaw_finset (Set.finite_range f).toFinset
  let e (i : ι) : (Set.finite_range f).toFinset := ⟨f i, by simp⟩
  have hT := h.isLinearRandomField.measurable
  have hlaw : P.toProbabilityMeasure.map (fun ω i ↦ T (f i) ω) = ν.map (· ∘ e) := by
    refine ProbabilityMeasure.toMeasure_injective ?_
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, ← hP,
      Measure.map_map (by fun_prop) (by fun_prop), Measure.coe_toProbabilityMeasure]
    rfl
  rw [hlaw]
  exact hν.comp e

/-- The joint law of finitely many values of a limit field is any double limit of the scheme. -/
theorem map_eq [Finite ι] (h : S.HasLimitField T P)
    {f : ι → C_c(EuclideanSpace ℝ (Fin d), ℝ)} {ν : ProbabilityMeasure (ι → ℝ)}
    (hν : S.HasLimitLaw f ν) : P.map (fun ω i ↦ T (f i) ω) = ν := by
  have := h.isProbabilityMeasure
  rw [← (h.hasLimitLaw f).unique hν, ProbabilityMeasure.toMeasure_map,
    Measure.coe_toProbabilityMeasure]

/-- A family of random variables with the same law as a limit field is a limit field of the same
scheme. -/
theorem of_identDistrib {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {T' : C_c(EuclideanSpace ℝ (Fin d), ℝ) → Ω' → ℝ} (h : S.HasLimitField T P)
    (hTT' : IdentDistrib (fun ω f ↦ T f ω) (fun ω f ↦ T' f ω) P P')
    (hT' : ∀ f, Measurable (T' f)) : S.HasLimitField T' P' where
  isLinearRandomField := h.isLinearRandomField.of_identDistrib hTT' hT'
  exists_hasLimitLaw_finset F := by
    obtain ⟨ν, hν, hP⟩ := h.exists_hasLimitLaw_finset F
    exact ⟨ν, hν, hP ▸ (hTT'.comp (Finset.measurable_restrict F)).map_eq.symm⟩

end HasLimitField

end ReachabilityScheme

/-! ### Reachable fields -/

variable {d : ℕ} {C C' : Set (Measure ℝ)} {Ω : Type*} [MeasurableSpace Ω]
  {T : C_c(EuclideanSpace ℝ (Fin d), ℝ) → Ω → ℝ} {P : Measure Ω}

variable (C T P) in
/-- A random field `T` on `ℝ^d` is **reachable** from a class `C` of single-site measures if it is a
limit field of a reachability scheme for `C`: its finite-dimensional laws are the double limits,
volume first and scale second, of the laws of rescaled nearest-neighbour ferromagnetic lattice
fields with single-site measures in `C`. -/
def IsReachableField : Prop :=
  ∃ S : ReachabilityScheme d C, S.HasLimitField T P

/-- Reachability, as an `Iff` for establishing and using it. -/
theorem isReachableField_iff :
    IsReachableField C T P ↔ ∃ S : ReachabilityScheme d C, S.HasLimitField T P :=
  Iff.rfl

/-- A limit field of a reachability scheme for `C` is reachable from `C`. -/
theorem ReachabilityScheme.HasLimitField.isReachableField {S : ReachabilityScheme d C}
    (h : S.HasLimitField T P) : IsReachableField C T P :=
  ⟨S, h⟩

namespace IsReachableField

/-- **Monotonicity.** A field reachable from a class is reachable from every larger class. -/
theorem mono (h : IsReachableField C T P) (hC : C ⊆ C') : IsReachableField C' T P :=
  let ⟨S, hS⟩ := h
  ⟨S.mono hC, (S.hasLimitField_mono_iff hC).mpr hS⟩

/-- A reachable field is a linear random field. -/
theorem isLinearRandomField (h : IsReachableField C T P) : IsLinearRandomField T P :=
  let ⟨_, hS⟩ := h
  hS.isLinearRandomField

/-- A reachable field lives on a probability space. -/
theorem isProbabilityMeasure (h : IsReachableField C T P) : IsProbabilityMeasure P :=
  let ⟨_, hS⟩ := h
  hS.isProbabilityMeasure

/-- Reachability is a property of the law of a field. -/
theorem of_identDistrib {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {T' : C_c(EuclideanSpace ℝ (Fin d), ℝ) → Ω' → ℝ} (h : IsReachableField C T P)
    (hTT' : IdentDistrib (fun ω f ↦ T f ω) (fun ω f ↦ T' f ω) P P')
    (hT' : ∀ f, Measurable (T' f)) : IsReachableField C T' P' :=
  let ⟨S, hS⟩ := h
  ⟨S, hS.of_identDistrib hTT' hT'⟩

end IsReachableField

end TauCeti.LatticeFieldTheory
