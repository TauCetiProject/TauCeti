/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Normed.Operator.RingOpNorm
public import TauCeti.NumberTheory.Padics.Measure.FiniteProjection
public import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.Data.ZMod.Count
import TauCeti.NumberTheory.Padics.Measure.Residue
import TauCeti.NumberTheory.Padics.PadicInt.Truncation

/-!
# Measures on `ℤ_p` from their masses on residue classes

A measure `μ` on `ℤ_p` with values in a commutative topological ring `R` gives every residue class
`a + pⁿℤ_p` a mass `μ(a + pⁿℤ_p)`, its value on the indicator function of the class. This file
proves that these masses determine the measure, and that over a complete ultrametric normed ring
they can be prescribed freely subject to two conditions. Write `m n a` for a proposed mass of the
class of `a : ℤ/pⁿ`.

* *Riemann sums.* For every continuous `f`,
  `μ f = limₙ ∑_{a < pⁿ} f(a) μ(a + pⁿℤ_p)`
  (`AbstractMeasure.tendsto_sum_mul_apply_fiberIndicator`): the step functions
  `f ∘ PadicInt.truncContinuousMap n`, equal to `f(a)` on `a + pⁿℤ_p`, converge to `f`. Hence a
  measure is determined by its masses (`AbstractMeasure.ext_fiberIndicator`), and over an
  ultrametric normed ring masses bounded by `C` bound the measure by `C` on the sup norm
  (`AbstractMeasure.norm_apply_le_of_forall_norm_apply_fiberIndicator_le`).
* *Construction.* Over a complete ultrametric `R`, a family `m` that is additive,
  `m n a = ∑_{b ↦ a} m (n + 1) b` over the classes `b` modulo `pⁿ⁺¹` above `a`, and bounded,
  `‖m n a‖ ≤ C`, is the family of masses of a unique measure
  `AbstractMeasure.ofResidueMasses m hm hbdd`, given by the same Riemann sums. Additivity and the
  ultrametric inequality make consecutive Riemann sums differ by at most `C` times the distance
  between consecutive step approximations of `f`, which tends to zero.
* *Converse.* The masses of every measure are additive, and over a ring with a multiplicative
  pseudo-uniformiser (for instance a nontrivially normed field) they are bounded, because every
  measure is then a bounded functional. So over such a complete ultrametric ring the mass families
  of measures are exactly the additive bounded families
  (`AbstractMeasure.exists_forall_apply_fiberIndicator_eq_iff`).

The residue class of `a : ℤ/pⁿ` is the fibre of the truncation `PadicInt.toZModPow n` over `a`,
and its indicator is `ContinuousMap.fiberIndicator`; the representative of `a` in the Riemann sums
is `a.val ∈ {0, …, pⁿ - 1}`.

## Main definitions

* `AbstractMeasure.ofResidueMasses m hm hbdd`: the measure with prescribed additive bounded masses.

## Main results

* `AbstractMeasure.tendsto_sum_mul_apply_fiberIndicator`: the Riemann sums of a measure converge
  to its integral.
* `AbstractMeasure.ext_fiberIndicator`: a measure is determined by its masses on residue classes.
* `AbstractMeasure.sum_apply_fiberIndicator_succ`: the masses of a measure are additive.
* `AbstractMeasure.exists_norm_apply_fiberIndicator_le`: over Tate scalars they are bounded.
* `AbstractMeasure.norm_apply_le_of_forall_norm_apply_fiberIndicator_le`: over ultrametric scalars,
  bounded masses bound the measure.
* `AbstractMeasure.ofResidueMasses_apply_fiberIndicator`: `ofResidueMasses m hm hbdd` has the
  masses `m`, and `AbstractMeasure.eq_ofResidueMasses` it is the only such measure.
* `AbstractMeasure.tendsto_sum_mul_ofResidueMasses`: its integrals are the limits of the Riemann
  sums of `m`.
* `AbstractMeasure.exists_forall_apply_fiberIndicator_eq_iff`: over complete ultrametric Tate
  scalars, a family is the family of masses of a measure exactly when it is additive and bounded.
* `ZMod.sum_inv_pow_succ_filter_cast_eq` and
  `AbstractMeasure.not_exists_forall_apply_fiberIndicator_eq_inv_pow`: the masses `p⁻ⁿ` of the
  normalised Haar functional are additive, but they are not the masses of a measure.

## References

* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §II.3.2.
-/

public noncomputable section

open Filter Topology ContinuousMap PadicInt Finset

namespace AbstractMeasure

variable {p : ℕ} [hp : Fact p.Prime]

section TopologicalRing

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- **The masses of a measure are additive**: the mass of `a + pⁿℤ_p` is the sum of the masses of
the classes modulo `pⁿ⁺¹` above it. -/
theorem sum_apply_fiberIndicator_succ (μ : D(ℤ_[p], R)) (n : ℕ) (a : ZMod (p ^ n)) :
    ∑ b : ZMod (p ^ (n + 1)) with (ZMod.cast b : ZMod (p ^ n)) = a,
        μ (fiberIndicator ⟨toZModPow (n + 1), continuous_toZModPow (n + 1)⟩ b) =
      μ (fiberIndicator ⟨toZModPow n, continuous_toZModPow n⟩ a) := by
  have h := congrArg (fun ν : D(ℤ_[p], R) ↦ toCLMEquiv ν 1)
    (restrictResidue_refinement n.le_succ a μ)
  simp only [map_sum, _root_.sum_apply, coe_toCLMEquiv, restrictResidue_apply,
    mul_one] at h
  -- `ZMod.castHom_apply` is `rfl`; rewriting with it changes the `AddGroupWithOne` instance.
  exact h.symm

/-- A measure integrates the step function `f ∘ truncContinuousMap n` to the Riemann sum of `f`. -/
private theorem apply_comp_truncContinuousMap (μ : D(ℤ_[p], R)) (n : ℕ) (f : C(ℤ_[p], R)) :
    μ (f.comp (truncContinuousMap n)) = ∑ a : ZMod (p ^ n), f a.val *
      μ (fiberIndicator ⟨toZModPow n, continuous_toZModPow n⟩ a) := by
  have h : f.comp (truncContinuousMap n) =
      (equivFnOfDiscrete.symm fun a : ZMod (p ^ n) ↦ f a.val).comp
        ⟨toZModPow n, continuous_toZModPow n⟩ := by
    ext x
    simp only [comp_apply, truncContinuousMap_apply, equivFnOfDiscrete_symm_apply, coe_mk]
  rw [h, apply_comp_eq_sum_finiteProjection]
  simp only [finiteProjection_apply]

/-- **Riemann sums.** A measure on `ℤ_p` integrates a continuous function `f` to the limit of the
Riemann sums `∑_{a < pⁿ} f(a) μ(a + pⁿℤ_p)`. -/
theorem tendsto_sum_mul_apply_fiberIndicator (μ : D(ℤ_[p], R)) (f : C(ℤ_[p], R)) :
    Tendsto (fun n ↦ ∑ a : ZMod (p ^ n), f a.val *
        μ (fiberIndicator ⟨toZModPow n, continuous_toZModPow n⟩ a)) atTop (𝓝 (μ f)) := by
  simpa only [Function.comp_def, apply_comp_truncContinuousMap] using
    ((map_continuous μ).tendsto f).comp (tendsto_comp_truncContinuousMap f)

/-- **A measure on `ℤ_p` is determined by its masses on residue classes.** -/
theorem ext_fiberIndicator [T2Space R] {μ ν : D(ℤ_[p], R)}
    (h : ∀ n a, μ (fiberIndicator ⟨toZModPow n, continuous_toZModPow n⟩ a) =
      ν (fiberIndicator ⟨toZModPow n, continuous_toZModPow n⟩ a)) : μ = ν :=
  ext fun f ↦ tendsto_nhds_unique (tendsto_sum_mul_apply_fiberIndicator μ f)
    (by simpa only [h] using tendsto_sum_mul_apply_fiberIndicator ν f)

end TopologicalRing

section NormedRing

variable {R : Type*} [NormedCommRing R]

/-- **The masses of a measure are bounded** when the scalars admit a multiplicative
pseudo-uniformiser, for instance over a nontrivially normed field: the measure is then a bounded
functional, and indicator functions have norm at most `1`. -/
theorem exists_norm_apply_fiberIndicator_le [TauCeti.NormedRing.IsTate R] (μ : D(ℤ_[p], R)) :
    ∃ C, ∀ n a, ‖μ (fiberIndicator ⟨toZModPow n, continuous_toZModPow n⟩ a)‖ ≤ C := by
  obtain ⟨C, hC, hμ⟩ := TauCeti.NormedRing.IsTate.bound_of_continuous (toCLMEquiv μ)
    (toCLMEquiv μ).continuous
  refine ⟨C, fun n a ↦ ?_⟩
  rw [← coe_toCLMEquiv]
  refine (hμ _).trans (mul_le_of_le_one_right hC.le ?_)
  refine (ContinuousMap.norm_le _ zero_le_one).2 fun x ↦ ?_
  rw [fiberIndicator_apply]
  split_ifs <;> simp

section Ultrametric

variable [IsUltrametricDist R] {m : (n : ℕ) → ZMod (p ^ n) → R}

/-- Riemann sums are bounded by `C ‖f‖` when the masses are bounded by `C`. -/
private theorem norm_sum_mul_le {C : ℝ} (hC : ∀ n a, ‖m n a‖ ≤ C) (n : ℕ) (f : C(ℤ_[p], R)) :
    ‖∑ a : ZMod (p ^ n), f a.val * m n a‖ ≤ C * ‖f‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun a _ ↦ ?_
  rw [mul_comm C]
  exact (norm_mul_le _ _).trans (mul_le_mul (f.norm_coe_le_norm _) (hC n a) (norm_nonneg _)
    (norm_nonneg f))

/-- **Measures with bounded masses are bounded.** Over ultrametric scalars, a measure whose masses
on residue classes are bounded by `C` is bounded by `C` on the sup norm. -/
theorem norm_apply_le_of_forall_norm_apply_fiberIndicator_le (μ : D(ℤ_[p], R)) {C : ℝ}
    (hC : ∀ n a, ‖μ (fiberIndicator ⟨toZModPow n, continuous_toZModPow n⟩ a)‖ ≤ C)
    (f : C(ℤ_[p], R)) : ‖μ f‖ ≤ C * ‖f‖ :=
  le_of_tendsto' (tendsto_sum_mul_apply_fiberIndicator μ f).norm fun n ↦ norm_sum_mul_le hC n f

/-! ### Measures with prescribed masses -/

section Construction

omit [IsUltrametricDist R] in
/-- By additivity, consecutive Riemann sums differ by the sum of the oscillations of `f` over the
classes modulo `pⁿ⁺¹`, weighted by their masses. -/
private theorem sum_mul_succ_sub
    (hm : ∀ n a, ∑ b : ZMod (p ^ (n + 1)) with (ZMod.cast b : ZMod (p ^ n)) = a, m (n + 1) b =
      m n a) (n : ℕ) (f : C(ℤ_[p], R)) :
    ∑ b : ZMod (p ^ (n + 1)), f b.val * m (n + 1) b - ∑ a : ZMod (p ^ n), f a.val * m n a =
      ∑ b : ZMod (p ^ (n + 1)), (f b.val - f (ZMod.cast b : ZMod (p ^ n)).val) * m (n + 1) b := by
  have h : ∑ a : ZMod (p ^ n), f a.val * m n a =
      ∑ b : ZMod (p ^ (n + 1)), f (ZMod.cast b : ZMod (p ^ n)).val * m (n + 1) b := by
    rw [← Finset.sum_fiberwise Finset.univ (fun b : ZMod (p ^ (n + 1)) ↦
      (ZMod.cast b : ZMod (p ^ n)))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [(Finset.mem_filter.1 hb).2]
  rw [h, ← Finset.sum_sub_distrib]
  simp only [sub_mul]

/-- The Riemann sums of a continuous function against additive bounded masses form a Cauchy
sequence: consecutive sums differ by at most `C` times the distance between consecutive step
approximations of `f`, which tends to zero. -/
private theorem cauchySeq_sum_mul
    (hm : ∀ n a, ∑ b : ZMod (p ^ (n + 1)) with (ZMod.cast b : ZMod (p ^ n)) = a, m (n + 1) b =
      m n a) {C : ℝ} (hC : ∀ n a, ‖m n a‖ ≤ C) (f : C(ℤ_[p], R)) :
    CauchySeq fun n ↦ ∑ a : ZMod (p ^ n), f a.val * m n a := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  have hf := tendsto_comp_truncContinuousMap f
  have hd : Tendsto (fun n ↦ ‖f.comp (truncContinuousMap (n + 1)) -
      f.comp (truncContinuousMap n)‖ * C) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, norm_zero, zero_mul] using
      ((hf.comp (tendsto_add_atTop_nat 1)).sub hf).norm.mul_const C
  refine NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero
    (squeeze_zero_norm (fun n ↦ ?_) hd)
  rw [sum_mul_succ_sub hm]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (norm_nonneg _) hC0) fun b _ ↦ ?_
  have h1 : toZModPow (n + 1) (b.val : ℤ_[p]) = b := by
    rw [map_natCast, ZMod.natCast_zmod_val]
  have h2 : toZModPow n (b.val : ℤ_[p]) = ZMod.cast b := by
    rw [map_natCast, ZMod.cast_eq_val]
  have hb := (f.comp (truncContinuousMap (n + 1)) - f.comp (truncContinuousMap n)).norm_coe_le_norm
    (b.val : ℤ_[p])
  rw [sub_apply, comp_apply, comp_apply, truncContinuousMap_apply, truncContinuousMap_apply, h1,
    h2] at hb
  exact (norm_mul_le _ _).trans (mul_le_mul hb (hC _ b) (norm_nonneg _) (norm_nonneg _))

variable [CompleteSpace R]

/-- The Riemann sums of a continuous function against additive bounded masses converge. -/
private theorem tendsto_sum_mul_limUnder
    (hm : ∀ n a, ∑ b : ZMod (p ^ (n + 1)) with (ZMod.cast b : ZMod (p ^ n)) = a, m (n + 1) b =
      m n a) (hbdd : ∃ C, ∀ n a, ‖m n a‖ ≤ C) (f : C(ℤ_[p], R)) :
    Tendsto (fun n ↦ ∑ a : ZMod (p ^ n), f a.val * m n a) atTop
      (𝓝 (limUnder atTop fun n ↦ ∑ a : ZMod (p ^ n), f a.val * m n a)) :=
  (cauchySeq_sum_mul hm hbdd.choose_spec f).tendsto_limUnder

/-- The limit of the Riemann sums against additive bounded masses, as the pointwise limit of the
linear functionals `f ↦ ∑_{a < pⁿ} m n a f(a)`. -/
private def limRiemannSum
    (hm : ∀ n a, ∑ b : ZMod (p ^ (n + 1)) with (ZMod.cast b : ZMod (p ^ n)) = a, m (n + 1) b =
      m n a) (hbdd : ∃ C, ∀ n a, ‖m n a‖ ≤ C) : C(ℤ_[p], R) →ₗ[R] R :=
  linearMapOfTendsto (fun f ↦ limUnder atTop fun n ↦ ∑ a : ZMod (p ^ n), f a.val * m n a)
    (fun n ↦ ∑ a : ZMod (p ^ n), m n a • (ContinuousMap.evalCLM R (a.val : ℤ_[p])).toLinearMap)
    (tendsto_pi_nhds.2 fun f ↦ by
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply,
        ContinuousLinearMap.coe_coe, evalCLM_apply, smul_eq_mul, mul_comm] using
        tendsto_sum_mul_limUnder hm hbdd f)

variable (m) in
/-- **The measure with prescribed masses on residue classes.** A family `m n a` of masses of the
residue classes `a + pⁿℤ_p` that is additive, `m n a = ∑_{b ↦ a} m (n + 1) b`, and bounded, is the
family of masses of a unique measure on `ℤ_p`
(`AbstractMeasure.ofResidueMasses_apply_fiberIndicator`, `AbstractMeasure.eq_ofResidueMasses`).
It integrates `f` to the limit of the Riemann sums `∑_{a < pⁿ} f(a) m n a`
(`AbstractMeasure.tendsto_sum_mul_ofResidueMasses`). -/
def ofResidueMasses
    (hm : ∀ n a, ∑ b : ZMod (p ^ (n + 1)) with (ZMod.cast b : ZMod (p ^ n)) = a, m (n + 1) b =
      m n a) (hbdd : ∃ C, ∀ n a, ‖m n a‖ ≤ C) : D(ℤ_[p], R) :=
  toCLMEquiv.symm <| (limRiemannSum hm hbdd).mkContinuousOfExistsBound <|
    hbdd.imp fun _ hC f ↦ by
      rw [limRiemannSum, linearMapOfTendsto_apply]
      exact le_of_tendsto' (tendsto_sum_mul_limUnder hm hbdd f).norm fun n ↦
        norm_sum_mul_le hC n f

variable (hm : ∀ n a, ∑ b : ZMod (p ^ (n + 1)) with (ZMod.cast b : ZMod (p ^ n)) = a,
    m (n + 1) b = m n a) (hbdd : ∃ C, ∀ n a, ‖m n a‖ ≤ C)

/-- **Riemann sums of prescribed masses.** The measure with additive bounded masses `m`
integrates `f` to the limit of the Riemann sums `∑_{a < pⁿ} f(a) m n a`. -/
theorem tendsto_sum_mul_ofResidueMasses (f : C(ℤ_[p], R)) :
    Tendsto (fun n ↦ ∑ a : ZMod (p ^ n), f a.val * m n a) atTop
      (𝓝 (ofResidueMasses m hm hbdd f)) := by
  rw [ofResidueMasses, coe_symm_toCLMEquiv, LinearMap.mkContinuousOfExistsBound_apply,
    limRiemannSum, linearMapOfTendsto_apply]
  exact tendsto_sum_mul_limUnder hm hbdd f

/-- **The measure with prescribed masses has these masses**: it gives the residue class
`a + pⁿℤ_p` the mass `m n a`. -/
@[simp]
theorem ofResidueMasses_apply_fiberIndicator (n : ℕ) (a : ZMod (p ^ n)) :
    ofResidueMasses m hm hbdd (fiberIndicator ⟨toZModPow n, continuous_toZModPow n⟩ a) =
      m n a := by
  set g : C(ℤ_[p], R) := fiberIndicator ⟨toZModPow n, continuous_toZModPow n⟩ a
  -- Beyond level `n`, the Riemann sums of the indicator `g` are constant, equal to `m n a`.
  have hg (x : ℤ_[p]) : g x = if toZModPow n x = a then 1 else 0 := fiberIndicator_apply ..
  have hconst (N : ℕ) (hN : n ≤ N) : ∑ b : ZMod (p ^ N), g b.val * m N b = m n a := by
    induction N, hN using Nat.le_induction with
    | base =>
      simp only [hg, map_natCast, ZMod.natCast_zmod_val, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    | succ N hN ih =>
      rw [← ih, ← sub_eq_zero, sum_mul_succ_sub hm]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hb : toZModPow n (b.val : ℤ_[p]) =
          toZModPow n ((ZMod.cast b : ZMod (p ^ N)).val : ℤ_[p]) :=
        (dist_le_pow_iff_toZModPow_eq n).1 <| (dist_val_cast_val_le N b).trans <|
          zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le)
            (neg_le_neg (by exact_mod_cast hN))
      rw [hg, hg, hb, sub_self, zero_mul]
  exact tendsto_nhds_unique (tendsto_sum_mul_ofResidueMasses hm hbdd g)
    (tendsto_atTop_of_eventually_const fun N hN ↦ hconst N hN)

/-- The measure with additive masses bounded by `C` is bounded by `C` on the sup norm. -/
theorem norm_ofResidueMasses_apply_le {C : ℝ} (hC : ∀ n a, ‖m n a‖ ≤ C) (f : C(ℤ_[p], R)) :
    ‖ofResidueMasses m hm hbdd f‖ ≤ C * ‖f‖ :=
  norm_apply_le_of_forall_norm_apply_fiberIndicator_le _ (fun n a ↦ by
    rw [ofResidueMasses_apply_fiberIndicator]
    exact hC n a) f

/-- **Uniqueness of the measure with prescribed masses.** A measure giving each residue class
`a + pⁿℤ_p` the mass `m n a` is `AbstractMeasure.ofResidueMasses m hm hbdd`. -/
theorem eq_ofResidueMasses {μ : D(ℤ_[p], R)}
    (h : ∀ n a, μ (fiberIndicator ⟨toZModPow n, continuous_toZModPow n⟩ a) = m n a) :
    μ = ofResidueMasses m hm hbdd :=
  ext_fiberIndicator fun n a ↦ by rw [h, ofResidueMasses_apply_fiberIndicator]

include hm hbdd in
/-- An additive bounded family of masses on the residue classes of `ℤ_p` is the family of masses
of exactly one measure. -/
theorem existsUnique_forall_apply_fiberIndicator_eq :
    ∃! μ : D(ℤ_[p], R), ∀ n a, μ (fiberIndicator ⟨toZModPow n, continuous_toZModPow n⟩ a) =
      m n a :=
  ⟨ofResidueMasses m hm hbdd, ofResidueMasses_apply_fiberIndicator hm hbdd,
    fun _ ↦ eq_ofResidueMasses hm hbdd⟩

omit hm hbdd

/-- **Measures on `ℤ_p` are the additive bounded families of masses.** Over a complete ultrametric
ring with a multiplicative pseudo-uniformiser, for instance a complete nontrivially normed
ultrametric field, a family `m n a` is the family of masses `μ(a + pⁿℤ_p)` of a measure exactly
when it is additive and bounded. -/
theorem exists_forall_apply_fiberIndicator_eq_iff [TauCeti.NormedRing.IsTate R] :
    (∃ μ : D(ℤ_[p], R), ∀ n a, μ (fiberIndicator ⟨toZModPow n, continuous_toZModPow n⟩ a) =
        m n a) ↔
      (∀ n a, ∑ b : ZMod (p ^ (n + 1)) with (ZMod.cast b : ZMod (p ^ n)) = a, m (n + 1) b =
        m n a) ∧ ∃ C, ∀ n a, ‖m n a‖ ≤ C := by
  refine ⟨?_, fun ⟨hm, hbdd⟩ ↦ (existsUnique_forall_apply_fiberIndicator_eq hm hbdd).exists⟩
  rintro ⟨μ, hμ⟩
  simp only [← hμ]
  exact ⟨sum_apply_fiberIndicator_succ μ, exists_norm_apply_fiberIndicator_le μ⟩

end Construction

end Ultrametric

end NormedRing

/-! ### Boundedness is necessary -/

open Finset in
/-- **Additivity of the masses `p⁻ⁿ`.** Each residue `a` modulo `p ^ n` has `p` lifts modulo
`p ^ (n + 1)`, so the masses `p⁻⁽ⁿ⁺¹⁾` of the lifts add up to `p⁻ⁿ`. -/
theorem _root_.ZMod.sum_inv_pow_succ_filter_cast_eq {K : Type*} [DivisionRing K] {p n : ℕ}
    [NeZero p] [NeZero (p : K)] (a : ZMod (p ^ n)) :
    ∑ _b : ZMod (p ^ (n + 1)) with (ZMod.cast _b : ZMod (p ^ n)) = a, ((p : K) ^ (n + 1))⁻¹ =
      ((p : K) ^ n)⁻¹ := by
  have hcard : #{b : ZMod (p ^ (n + 1)) | (ZMod.cast b : ZMod (p ^ n)) = a} = p := by
    have h := ZMod.card_filter_castHom_eq (pow_dvd_pow p (Nat.le_add_right n 1)) a
    rw [Nat.pow_div (Nat.le_add_right n 1) (NeZero.pos p), Nat.add_sub_cancel_left, pow_one] at h
    -- `ZMod.castHom_apply` is `rfl`; rewriting with it changes the `AddGroupWithOne` instance.
    exact h
  rw [sum_const, hcard, nsmul_eq_mul, pow_succ]
  simp only [mul_inv_rev, mul_inv_cancel_left₀ (NeZero.ne (p : K))]

/-- **Additivity alone does not give a measure.** No `ℚ_p`-valued measure on `ℤ_p` gives the
residue classes modulo `pⁿ` the additive masses `p⁻ⁿ` (`ZMod.sum_inv_pow_succ_filter_cast_eq`) of
the normalised Haar functional: their norms `pⁿ` are unbounded. -/
theorem not_exists_forall_apply_fiberIndicator_eq_inv_pow :
    ¬∃ μ : D(ℤ_[p], ℚ_[p]), ∀ n a,
      μ (fiberIndicator ⟨toZModPow n, continuous_toZModPow n⟩ a) = ((p : ℚ_[p]) ^ n)⁻¹ := by
  rintro ⟨μ, hμ⟩
  obtain ⟨C, hC⟩ := exists_norm_apply_fiberIndicator_le μ
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p)
  have h := hC n 0
  rw [hμ, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv] at h
  exact hn.not_ge h

end AbstractMeasure
