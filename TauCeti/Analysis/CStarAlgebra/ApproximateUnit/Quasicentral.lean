/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import TauCeti.Analysis.CStarAlgebra.Hereditary.Ideal
public import TauCeti.Analysis.CStarAlgebra.Ideal
public import TauCeti.Analysis.Normed.Ring.ApproximateUnit.Quasicentral
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Equicontinuity
import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.Basic
import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.StrictlyPositive
import TauCeti.Analysis.CStarAlgebra.GNS.Unitization.Basic
import TauCeti.Analysis.CStarAlgebra.PositiveLinearFunctional.Decomposition
import TauCeti.Analysis.CStarAlgebra.Representation.Ideal
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Quasicentral approximate units for closed two-sided ideals

Let `A` be a (possibly nonunital) complex C⋆-algebra and `I : TwoSidedIdeal A` a closed two-sided
ideal. A positive contractive approximate unit of `I` is *quasicentral* in `A` if
`e * a - a * e → 0` in norm for every `a : A`. Arveson's theorem asserts that every closed
two-sided ideal admits a quasicentral approximate unit, and when `A` is separable it admits a
monotone increasing sequence of positive strict contractions forming a quasicentral approximate
unit.

Building on the general seminormed-ring predicate `TwoSidedIdeal.IsQuasicentralApproximateUnit`
from `TauCeti.Analysis.Normed.Ring.ApproximateUnit.Quasicentral`, this module develops the
C⋆-algebra specializations and Arveson's Hahn–Banach / Mazur construction of the canonical
increasing quasicentral approximate unit filter `TwoSidedIdeal.quasicentralApproximateUnit`:

1. Along any eventually norm-bounded left approximate unit `l` of `I` (and in particular along any
   increasing approximate unit of `I`), the commutators `e * a - a * e` converge weakly to `0` in
   `A` (`TwoSidedIdeal.tendsto_toWeakSpace_commutator` and
   `TwoSidedIdeal.tendsto_toWeakSpace_commutator_of_isIncreasingApproximateUnit`).
2. Applying Mazur's lemma (`TauCeti.mem_closure_convexHull_range_of_tendsto_weak`) in the finite
   product `F → A` produces positive strict contractions in `I` above any given positive strict
   contraction `e₀ ∈ I` whose commutators with all elements of `F` have norm `< ε`
   (`TwoSidedIdeal.exists_ge_norm_lt_one_commutator_lt`).
3. These sections form a filter basis for `TwoSidedIdeal.quasicentralApproximateUnit I : Filter A`,
   whose pullback to `I.toNonUnitalStarSubalgebra` refines the canonical approximate unit of `I`,
   yielding `TwoSidedIdeal.isQuasicentralApproximateUnit_quasicentralApproximateUnit`,
   `TwoSidedIdeal.exists_isQuasicentralApproximateUnit`, `TwoSidedIdeal.quasicentralSet_nonempty`,
   and, in the separable case, `TwoSidedIdeal.exists_seq_isQuasicentralApproximateUnit`.
4. For a σ-unital ideal and a separable set `D ⊆ A`, with neither `A` nor `I` separable, the same
   recursion gives a monotone sequential approximate unit of `I` asymptotically commuting with `D`
   (`TwoSidedIdeal.exists_seq_monotone_tendsto_mul_tendsto_commutator_of_isSeparable`), the form
   used in Kasparov's technical theorem.

## Main declarations

* `TwoSidedIdeal.isQuasicentralApproximateUnit_top_iff`,
  `TwoSidedIdeal.IsQuasicentralApproximateUnit.isIncreasingApproximateUnit_comap_subtypeVal`,
  `TwoSidedIdeal.isQuasicentralApproximateUnit_map_subtypeVal_iff'`, and
  `Filter.IsIncreasingApproximateUnit.isQuasicentralApproximateUnit_map_subtypeVal`: C⋆-ideal
  characterizations and subtype pullback/pushforward equivalences, automatic in commutative
  C⋆-algebras.
* `TwoSidedIdeal.IsQuasicentralApproximateUnit.map`: pushforward along dense-range `⋆`-algebra
  homomorphisms between star-ordered C⋆-algebras.
* `TwoSidedIdeal.tendsto_toWeakSpace_commutator` and
  `TwoSidedIdeal.tendsto_toWeakSpace_commutator_of_isIncreasingApproximateUnit`: weak convergence of
  commutators along any eventually norm-bounded left approximate unit of a closed two-sided ideal.
* `TwoSidedIdeal.exists_ge_norm_lt_one_commutator_lt`: finite-set commutator approximation by a
  positive strict contraction above a given positive strict contraction in a closed two-sided ideal.
* `TwoSidedIdeal.quasicentralApproximateUnit`: the canonical quasicentral approximate unit filter
  of a closed two-sided ideal, with basis `TwoSidedIdeal.hasBasis_quasicentralApproximateUnit`,
  membership characterization `TwoSidedIdeal.mem_quasicentralApproximateUnit_iff`, and universal
  property `TwoSidedIdeal.le_quasicentralApproximateUnit_iff`.
* `TwoSidedIdeal.isQuasicentralApproximateUnit_quasicentralApproximateUnit`,
  `TwoSidedIdeal.exists_isQuasicentralApproximateUnit`, and
  `TwoSidedIdeal.quasicentralSet_nonempty`: Arveson's existence theorems.
* `TwoSidedIdeal.exists_seq_isQuasicentralApproximateUnit`: monotone sequential quasicentral
  approximate units in separable C⋆-algebras.
* `TwoSidedIdeal.exists_seq_monotone_tendsto_mul_tendsto_commutator_of_isSeparable`: monotone
  sequential approximate units of σ-unital ideals, quasicentral for a separable set.

## References

* Charles A. Akemann and Gert K. Pedersen, *Ideal perturbations of elements in C*-algebras*,
  Math. Scand. 41 (1977), 117–139.
* William Arveson, *Notes on extensions of C*-algebras*, Duke Math. J. 44 (1977), 329–355,
  Theorem 1.
* Bruce Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  Section II.4.3, Proposition II.4.3.2.
-/

public section

noncomputable section

open Filter Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace BigOperators

namespace TwoSidedIdeal

section CStarAlgebra

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]

/-- A quasicentral approximate unit for `⊤` is precisely an increasing approximate unit of `A`. -/
@[simp]
theorem isQuasicentralApproximateUnit_top_iff {l : Filter A} :
    (⊤ : TwoSidedIdeal A).IsQuasicentralApproximateUnit l ↔ l.IsIncreasingApproximateUnit :=
  ⟨fun hl => { neBot := hl.neBot
               tendsto_mul_left := fun _ => hl.tendsto_mul_left (TwoSidedIdeal.mem_top A)
               tendsto_mul_right := fun _ => hl.tendsto_mul_right (TwoSidedIdeal.mem_top A)
               eventually_nonneg := hl.eventually_nonneg
               eventually_norm := hl.eventually_norm },
   fun hl => { neBot := hl.neBot
               eventually_mem := Eventually.of_forall fun _ => TwoSidedIdeal.mem_top A
               eventually_nonneg := hl.eventually_nonneg
               eventually_norm := hl.eventually_norm
               tendsto_mul_right := fun _ => hl.tendsto_mul_right _
               tendsto_mul_left := fun _ => hl.tendsto_mul_left _
               tendsto_commutator := fun a => by
                 simpa only [sub_self] using (hl.tendsto_mul_right a).sub (hl.tendsto_mul_left a) }⟩

/-- Pulling a quasicentral approximate unit of a closed two-sided ideal `I` back along
`Subtype.val : I → A` produces an increasing approximate unit of the C⋆-algebra `I`. -/
theorem IsQuasicentralApproximateUnit.isIncreasingApproximateUnit_comap_subtypeVal
    {I : TwoSidedIdeal A} [IsClosed (I : Set A)] {l : Filter A}
    (hl : I.IsQuasicentralApproximateUnit l) :
    (l.comap (Subtype.val : I → A)).IsIncreasingApproximateUnit where
  toIsApproximateUnit := hl.isApproximateUnit_comap_subtypeVal
  eventually_nonneg := hl.eventually_nonneg_comap_subtypeVal
  eventually_norm := hl.eventually_norm_comap_subtypeVal

/-- Pushing a filter `l : Filter I` on a closed two-sided ideal `I` forward along `Subtype.val`
yields a quasicentral approximate unit of `I` if and only if `l` is an increasing approximate unit
of `I` along which ambient commutators tend to `0`. -/
theorem isQuasicentralApproximateUnit_map_subtypeVal_iff'
    {I : TwoSidedIdeal A} [IsClosed (I : Set A)] {l : Filter I} :
    I.IsQuasicentralApproximateUnit (l.map (Subtype.val : I → A)) ↔
      l.IsIncreasingApproximateUnit ∧
        ∀ a : A, Tendsto (fun e : I => (e : A) * a - a * (e : A)) l (𝓝 0) := by
  rw [isQuasicentralApproximateUnit_map_subtypeVal_iff]
  exact ⟨fun ⟨hl, hn, hno, hc⟩ => ⟨⟨hl, hn, hno⟩, hc⟩,
    fun ⟨hl, hc⟩ => ⟨hl.toIsApproximateUnit, hl.eventually_nonneg, hl.eventually_norm, hc⟩⟩

/-- In a commutative C⋆-algebra, every increasing approximate unit of a closed two-sided ideal
pushed forward along `Subtype.val` to the ambient algebra is automatically quasicentral. -/
theorem _root_.Filter.IsIncreasingApproximateUnit.isQuasicentralApproximateUnit_map_subtypeVal
    {A : Type*} [NonUnitalCommCStarAlgebra A] [PartialOrder A] {I : TwoSidedIdeal A}
    [IsClosed (I : Set A)] {l : Filter I} (hl : l.IsIncreasingApproximateUnit) :
    I.IsQuasicentralApproximateUnit (l.map (Subtype.val : I → A)) :=
  hl.toIsApproximateUnit.isQuasicentralApproximateUnit_map_subtypeVal
    hl.eventually_nonneg hl.eventually_norm

end CStarAlgebra

section Map

variable {A B F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]

/-- The image of a quasicentral approximate unit of `I` under a dense-range `⋆`-algebra
homomorphism `f` between star-ordered C⋆-algebras is a quasicentral approximate unit of
`I.map f`. -/
theorem IsQuasicentralApproximateUnit.map {I : TwoSidedIdeal A} {l : Filter A}
    (hl : I.IsQuasicentralApproximateUnit l) (f : F) (hf : DenseRange f) :
    (I.map f).IsQuasicentralApproximateUnit (l.map f) :=
  hl.map_of_continuous f (map_continuous f) (fun _ => map_nonneg f)
    (fun e he => (NonUnitalStarAlgHom.norm_apply_le f e).trans he) hf

end Map

section WeakConvergence

variable {A : Type*} [NonUnitalCStarAlgebra A] (I : TwoSidedIdeal A) [hI : IsClosed (I : Set A)]

/-- Along any eventually norm-bounded left approximate unit of a closed two-sided ideal `I`, the
commutators `e * a - a * e` converge weakly to `0` in `A` for every `a : A`. -/
theorem tendsto_toWeakSpace_commutator {l : Filter I.toNonUnitalStarSubalgebra} [l.NeBot] {C : ℝ}
    (hC : ∀ᶠ e in l, ‖e‖ ≤ C)
    (hl : ∀ x : I.toNonUnitalStarSubalgebra, Tendsto (· * x) l (𝓝 x)) (a : A) :
    Tendsto (fun e : I.toNonUnitalStarSubalgebra =>
        toWeakSpace ℂ A ((e : A) * a - a * (e : A)))
      l (𝓝 (toWeakSpace ℂ A 0)) := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  let S := I.toNonUnitalStarSubalgebra
  rw [TauCeti.CStarAlgebra.tendsto_toWeakSpace_iff_forall_positiveContinuousLinearMap]
  intro ω
  rw [map_zero]
  let π := ω.gnsNonUnitalStarAlgHom
  let ξ := ω.gnsNonUnitalVector
  let πS : S →⋆ₙₐ[ℂ] (ω.GNS →L[ℂ] ω.GNS) :=
    π.comp (NonUnitalStarSubalgebraClass.subtype S)
  let P : ω.GNS →L[ℂ] ω.GNS := πS.nonUnitalMultiplierExtension 1
  let T : ω.GNS →L[ℂ] ω.GNS := π a
  have hPT : P * T = T * P :=
    (π.commute_nonUnitalMultiplierExtension_one I.mul_mem_toNonUnitalStarSubalgebra a).eq
  -- In the GNS representation `π`, `πS e → P` strongly along `l`.
  have hstrong : ∀ v : ω.GNS, Tendsto (fun e : S => πS e v) l (𝓝 (P v)) := fun v => by
    simpa only [DoubleCentralizer.one_fst, one_apply_eq_self] using
      πS.tendsto_nonUnitalMultiplierExtension_apply hC hl 1 v
  -- Evaluate `ω (e * a - a * e)` as a difference of inner products and pass to the limit.
  have hvec : ∀ b : A, ⟪ξ, π b ξ⟫_ℂ = ω b := fun b => by
    simp [π, ξ]
  have hterm : ∀ e : S, ω ((e : A) * a - a * (e : A)) =
      ⟪ξ, πS e (T ξ)⟫_ℂ - ⟪ξ, T (πS e ξ)⟫_ℂ := fun e => by
    simp only [πS, T, NonUnitalStarAlgHom.comp_apply, NonUnitalStarSubalgebraClass.coe_subtype]
    rw [map_sub, ← hvec ((e : A) * a), ← hvec (a * (e : A)), map_mul, map_mul,
      mul_apply_eq_comp, mul_apply_eq_comp]
  have hinner₁ : Tendsto (fun e : S => ⟪ξ, πS e (T ξ)⟫_ℂ) l (𝓝 ⟪ξ, P (T ξ)⟫_ℂ) :=
    ((continuous_const.inner continuous_id).tendsto _).comp (hstrong (T ξ))
  have hinner₂ : Tendsto (fun e : S => ⟪ξ, T (πS e ξ)⟫_ℂ) l (𝓝 ⟪ξ, T (P ξ)⟫_ℂ) :=
    ((continuous_const.inner continuous_id).tendsto _).comp
      ((T.continuous.tendsto _).comp (hstrong ξ))
  have hdiff := hinner₁.sub hinner₂
  have hzero : ⟪ξ, P (T ξ)⟫_ℂ - ⟪ξ, T (P ξ)⟫_ℂ = 0 := by
    have hEq : P (T ξ) = T (P ξ) := by
      simpa only [mul_apply_eq_comp] using congrArg (fun op : ω.GNS →L[ℂ] ω.GNS => op ξ) hPT
    rw [hEq, sub_self]
  rw [hzero] at hdiff
  exact hdiff.congr fun e => (hterm e).symm

/-- Along any increasing approximate unit of a closed two-sided ideal `I`, the commutators
`e * a - a * e` converge weakly to `0` in `A` for every `a : A`. -/
theorem tendsto_toWeakSpace_commutator_of_isIncreasingApproximateUnit [PartialOrder A]
    {l : Filter I.toNonUnitalStarSubalgebra} (hl : l.IsIncreasingApproximateUnit) (a : A) :
    Tendsto (fun e : I.toNonUnitalStarSubalgebra =>
        toWeakSpace ℂ A ((e : A) * a - a * (e : A)))
      l (𝓝 (toWeakSpace ℂ A 0)) :=
  have := hl.neBot
  I.tendsto_toWeakSpace_commutator hl.eventually_norm hl.tendsto_mul_right a

end WeakConvergence

section Quasicentral

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (I : TwoSidedIdeal A) [hI : IsClosed (I : Set A)]

/-- Given a positive strict contraction `e₀` in a closed two-sided ideal `I`, a finite set `F` of
elements of `A`, and `ε > 0`, there exists a positive contraction `e ∈ I` above `e₀` whose
commutator with every element of `F` has norm strictly less than `ε`. -/
private theorem exists_ge_norm_le_one_commutator_lt {e₀ : A} (he₀I : e₀ ∈ I) (he₀₀ : 0 ≤ e₀)
    (he₀₁ : ‖e₀‖ < 1) (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ e ∈ I, e₀ ≤ e ∧ ‖e‖ ≤ 1 ∧ ∀ a ∈ F, ‖e * a - a * e‖ < ε := by
  classical
  -- 1. Weak convergence of commutators along the approximate-unit tail `U = {e ≥ e₀ | ‖e‖ ≤ 1}`.
  let S := I.toNonUnitalStarSubalgebra
  let s₀ : S := ⟨e₀, I.mem_toNonUnitalStarSubalgebra.mpr he₀I⟩
  let U : Set S := {e : S | s₀ ≤ e ∧ ‖e‖ ≤ 1}
  have hU_mem : U ∈ CStarAlgebra.approximateUnit S := by
    have hU_eq : U = {x : S | s₀ ≤ x} ∩ Metric.closedBall 0 1 := by
      ext x
      simp [U, Metric.mem_closedBall]
    rw [hU_eq]
    exact (CStarAlgebra.hasBasis_approximateUnit S).mem_of_mem ⟨he₀₀, he₀₁⟩
  let lU : Filter U := (CStarAlgebra.approximateUnit S).comap ((↑) : U → S)
  have hlU_neBot : lU.NeBot :=
    Filter.comap_coe_neBot_of_le_principal (le_principal_iff.mpr hU_mem)
  let φ : U → (F → A) := fun e a => ((e.val : A) * a.val - a.val * (e.val : A))
  have hweak : Tendsto (fun e : U => toWeakSpace ℂ (F → A) (φ e)) lU
      (𝓝 (toWeakSpace ℂ (F → A) 0)) :=
    TauCeti.tendsto_toWeakSpace_pi_iff.mpr fun a =>
      (I.tendsto_toWeakSpace_commutator_of_isIncreasingApproximateUnit
        (CStarAlgebra.increasingApproximateUnit S) a.val).comp tendsto_comap
  -- 2. Apply Mazur's lemma to find a convex combination with small commutator norms on `F`.
  have h0_mem : (0 : F → A) ∈ closure (convexHull ℝ (Set.range φ)) :=
    TauCeti.mem_closure_convexHull_range_of_tendsto_weak hweak
  obtain ⟨y, hy_ball, hy_hull⟩ :=
    mem_closure_iff_nhds.mp h0_mem (Metric.ball 0 ε) (Metric.ball_mem_nhds 0 hε)
  rw [convexHull_range_eq_exists_affineCombination] at hy_hull
  obtain ⟨s, w, hw, hsum, rfl⟩ := hy_hull
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at hy_ball
  -- 3. Verify that the convex combination lies in `I`, dominates `e₀`, and is a contraction.
  let e : S := ∑ i ∈ s, w i • i.val
  have he_ge : s₀ ≤ e := by
    have h1 : s₀ = ∑ i ∈ s, w i • s₀ := by rw [← Finset.sum_smul, hsum, one_smul]
    rw [h1]
    exact Finset.sum_le_sum fun i hi => smul_le_smul_of_nonneg_left i.property.1 (hw i hi)
  have he_coe : (e : A) = ∑ i ∈ s, w i • (i.val : A) := by simp [e]
  have he_norm : ‖(e : A)‖ ≤ 1 := by
    calc ‖(e : A)‖ = ‖∑ i ∈ s, w i • (i.val : A)‖ := by rw [he_coe]
      _ ≤ ∑ i ∈ s, ‖w i • (i.val : A)‖ := norm_sum_le s _
      _ = ∑ i ∈ s, w i * ‖(i.val : A)‖ := Finset.sum_congr rfl fun i hi => by
          rw [norm_smul, Real.norm_of_nonneg (hw i hi)]
      _ ≤ ∑ i ∈ s, w i * 1 := Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left i.property.2 (hw i hi)
      _ = 1 := by simp [hsum]
  refine ⟨(e : A), I.mem_toNonUnitalStarSubalgebra.mp e.property, he_ge, he_norm, fun a ha => ?_⟩
  have hcomm : (e : A) * a - a * (e : A) = (∑ i ∈ s, w i • φ i) ⟨a, ha⟩ := by
    simp only [he_coe, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.sum_apply, Pi.smul_apply, φ, smul_mul_assoc, mul_smul_comm, smul_sub]
  rw [hcomm]
  have hy_lt : ‖∑ i ∈ s, w i • φ i‖ < ε := by simpa [Metric.mem_ball] using hy_ball
  exact (norm_le_pi_norm (∑ i ∈ s, w i • φ i) ⟨a, ha⟩).trans_lt hy_lt

/-- Given a positive strict contraction `e₀` in a closed two-sided ideal `I`, a finite set `F` of
elements of `A`, and `ε > 0`, there exists a positive strict contraction `e ∈ I` above `e₀` whose
commutator with every element of `F` has norm strictly less than `ε`. -/
theorem exists_ge_norm_lt_one_commutator_lt {e₀ : A} (he₀I : e₀ ∈ I) (he₀₀ : 0 ≤ e₀)
    (he₀₁ : ‖e₀‖ < 1) (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ e ∈ I, e₀ ≤ e ∧ ‖e‖ < 1 ∧ ∀ a ∈ F, ‖e * a - a * e‖ < ε := by
  let t : ℝ := (1 + ‖e₀‖) / 2
  have ht_pos : 0 < t := by
    have := norm_nonneg e₀
    positivity
  have ht_lt : t < 1 := by
    dsimp [t]
    linarith
  have he₀'_mem : t⁻¹ • e₀ ∈ I := by
    rw [← Complex.coe_smul]
    exact I.smul_mem_of_isClosed _ he₀I
  have he₀'_nonneg : 0 ≤ t⁻¹ • e₀ := smul_nonneg (inv_nonneg.mpr ht_pos.le) he₀₀
  have he₀'_norm : ‖t⁻¹ • e₀‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), inv_mul_lt_iff₀ ht_pos, mul_one]
    dsimp [t]
    linarith
  obtain ⟨e, heI, he_ge, he_norm, he_comm⟩ :=
    I.exists_ge_norm_le_one_commutator_lt he₀'_mem he₀'_nonneg he₀'_norm F hε
  refine ⟨t • e, ?_, ?_, ?_, fun a ha => ?_⟩
  · rw [← Complex.coe_smul]
    exact I.smul_mem_of_isClosed _ heI
  · simpa [smul_smul, mul_inv_cancel₀ ht_pos.ne'] using
      smul_le_smul_of_nonneg_left he_ge ht_pos.le
  · rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact (mul_le_of_le_one_right ht_pos.le he_norm).trans_lt ht_lt
  · have hEq : (t • e) * a - a * (t • e) = t • (e * a - a * e) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_sub]
    rw [hEq, norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht_lt.le).trans_lt (he_comm a ha)

/-- Filter basis generating the canonical quasicentral approximate unit of a closed two-sided
ideal `I`. -/
private lemma isBasis_quasicentralApproximateUnit :
    IsBasis (fun p : {e₀ : A // e₀ ∈ I ∧ 0 ≤ e₀ ∧ ‖e₀‖ < 1} × Finset A × ℝ => 0 < p.snd.snd)
      (fun p => {e : A | e ∈ I ∧ (p.fst : A) ≤ e ∧ ‖e‖ ≤ 1 ∧
        ∀ a ∈ p.snd.fst, ‖e * a - a * e‖ < p.snd.snd}) where
  nonempty := ⟨(⟨0, I.zero_mem, le_rfl, by simp⟩, ∅, 1), zero_lt_one⟩
  inter {p q} hp hq := by
    classical
    let S := I.toNonUnitalStarSubalgebra
    let x : S := ⟨p.fst.val, I.mem_toNonUnitalStarSubalgebra.mpr p.fst.property.1⟩
    let y : S := ⟨q.fst.val, I.mem_toNonUnitalStarSubalgebra.mpr q.fst.property.1⟩
    have hx : x ∈ {z : S | 0 ≤ z} ∩ Metric.ball 0 1 :=
      ⟨p.fst.property.2.1, by simpa [x] using p.fst.property.2.2⟩
    have hy : y ∈ {z : S | 0 ≤ z} ∩ Metric.ball 0 1 :=
      ⟨q.fst.property.2.1, by simpa [y] using q.fst.property.2.2⟩
    obtain ⟨z, ⟨hz₀, hz₁⟩, hxz, hyz⟩ := CStarAlgebra.directedOn_nonneg_ball x hx y hy
    have hxz' : (p.fst : A) ≤ (z : A) := hxz
    have hyz' : (q.fst : A) ≤ (z : A) := hyz
    refine ⟨(⟨z.val, I.mem_toNonUnitalStarSubalgebra.mp z.property, hz₀, by simpa using hz₁⟩,
      p.snd.fst ∪ q.snd.fst, min p.snd.snd q.snd.snd), lt_min hp hq, fun e he => ?_⟩
    exact ⟨⟨he.1, hxz'.trans he.2.1, he.2.2.1, fun a ha =>
        (he.2.2.2 a (Finset.mem_union_left _ ha)).trans_le (min_le_left _ _)⟩,
      ⟨he.1, hyz'.trans he.2.1, he.2.2.1, fun a ha =>
        (he.2.2.2 a (Finset.mem_union_right _ ha)).trans_le (min_le_right _ _)⟩⟩

/-- The canonical quasicentral approximate unit filter of a closed two-sided ideal `I` in `A`,
generated by sections `{e ∈ I | e₀ ≤ e ∧ ‖e‖ ≤ 1 ∧ ∀ a ∈ F, ‖e * a - a * e‖ < ε}` where `e₀ ∈ I`
is a positive strict contraction, `F` is a finite subset of `A`, and `ε > 0`. -/
def quasicentralApproximateUnit : Filter A :=
  I.isBasis_quasicentralApproximateUnit.filter

/-- Basis characterization of `I.quasicentralApproximateUnit`. -/
theorem hasBasis_quasicentralApproximateUnit :
    I.quasicentralApproximateUnit.HasBasis
      (fun p : {e₀ : A // e₀ ∈ I ∧ 0 ≤ e₀ ∧ ‖e₀‖ < 1} × Finset A × ℝ => 0 < p.snd.snd)
      (fun p => {e : A | e ∈ I ∧ (p.fst : A) ≤ e ∧ ‖e‖ ≤ 1 ∧
        ∀ a ∈ p.snd.fst, ‖e * a - a * e‖ < p.snd.snd}) :=
  I.isBasis_quasicentralApproximateUnit.hasBasis

/-- Membership in `I.quasicentralApproximateUnit` expressed with separate witnesses: a positive
strict contraction `e₀ ∈ I`, a finite subset `F` of `A`, and a tolerance `ε > 0` whose
corresponding section lies in `s`. -/
theorem mem_quasicentralApproximateUnit_iff {s : Set A} :
    s ∈ I.quasicentralApproximateUnit ↔
      ∃ e₀ ∈ I, 0 ≤ e₀ ∧ ‖e₀‖ < 1 ∧ ∃ F : Finset A, ∃ ε > 0,
        {e : A | e ∈ I ∧ e₀ ≤ e ∧ ‖e‖ ≤ 1 ∧ ∀ a ∈ F, ‖e * a - a * e‖ < ε} ⊆ s := by
  rw [I.hasBasis_quasicentralApproximateUnit.mem_iff]
  constructor
  · rintro ⟨⟨⟨e₀, he₀I, he₀₀, he₀₁⟩, F, ε⟩, hε, hs⟩
    exact ⟨e₀, he₀I, he₀₀, he₀₁, F, ε, hε, hs⟩
  · rintro ⟨e₀, he₀I, he₀₀, he₀₁, F, ε, hε, hs⟩
    exact ⟨(⟨e₀, he₀I, he₀₀, he₀₁⟩, F, ε), hε, hs⟩

instance neBot_quasicentralApproximateUnit : I.quasicentralApproximateUnit.NeBot :=
  I.hasBasis_quasicentralApproximateUnit.neBot_iff.mpr fun {p} hp => by
    obtain ⟨e, heI, he_ge, he_norm, he_comm⟩ :=
      I.exists_ge_norm_lt_one_commutator_lt p.fst.property.1 p.fst.property.2.1
        p.fst.property.2.2 p.snd.fst hp
    exact ⟨e, heI, he_ge, he_norm.le, he_comm⟩

/-- Elements of `I.quasicentralApproximateUnit` eventually lie in `I` and are positive
contractions. -/
private theorem eventually_mem_quasicentralApproximateUnit :
    ∀ᶠ e in I.quasicentralApproximateUnit, e ∈ I ∧ 0 ≤ e ∧ ‖e‖ ≤ 1 := by
  refine Filter.mem_of_superset
    (I.hasBasis_quasicentralApproximateUnit.mem_of_mem (i := (⟨0, I.zero_mem, le_rfl, by simp⟩,
      ∅, 1)) zero_lt_one) ?_
  intro e he
  exact ⟨he.1, he.2.1, he.2.2.1⟩

/-- The pullback of `I.quasicentralApproximateUnit` to `I.toNonUnitalStarSubalgebra` refines
`CStarAlgebra.approximateUnit I.toNonUnitalStarSubalgebra`. -/
theorem comap_quasicentralApproximateUnit_le :
    I.quasicentralApproximateUnit.comap ((↑) : I.toNonUnitalStarSubalgebra → A) ≤
      CStarAlgebra.approximateUnit I.toNonUnitalStarSubalgebra := by
  let S := I.toNonUnitalStarSubalgebra
  refine (CStarAlgebra.hasBasis_approximateUnit S).ge_iff.mpr fun s₀ hs₀ => ?_
  rw [Filter.mem_comap]
  refine ⟨{e : A | e ∈ I ∧ (s₀ : A) ≤ e ∧ ‖e‖ ≤ 1 ∧ ∀ a ∈ (∅ : Finset A), ‖e * a - a * e‖ < 1},
    I.hasBasis_quasicentralApproximateUnit.mem_of_mem
      (i := (⟨s₀.val, I.mem_toNonUnitalStarSubalgebra.mp s₀.property, hs₀.1, hs₀.2⟩, ∅, 1))
      zero_lt_one, ?_⟩
  intro x hx
  exact ⟨hx.2.1, by simpa [Metric.mem_closedBall] using hx.2.2.1⟩

/-- The pullback of `I.quasicentralApproximateUnit` to `I.toNonUnitalStarSubalgebra` is an
increasing approximate unit of `I.toNonUnitalStarSubalgebra`. -/
private theorem isIncreasingApproximateUnit_comap_quasicentralApproximateUnit :
    (I.quasicentralApproximateUnit.comap
      ((↑) : I.toNonUnitalStarSubalgebra → A)).IsIncreasingApproximateUnit := by
  have hmem : (I.toNonUnitalStarSubalgebra : Set A) ∈ I.quasicentralApproximateUnit :=
    I.eventually_mem_quasicentralApproximateUnit.mono fun _ he =>
      I.mem_toNonUnitalStarSubalgebra.mpr he.1
  have : (I.quasicentralApproximateUnit.comap ((↑) : I.toNonUnitalStarSubalgebra → A)).NeBot :=
    Filter.comap_coe_neBot_of_le_principal (le_principal_iff.mpr hmem)
  exact (CStarAlgebra.increasingApproximateUnit I.toNonUnitalStarSubalgebra).mono
    I.comap_quasicentralApproximateUnit_le

/-- Pushing forward the pullback of `I.quasicentralApproximateUnit` to
`I.toNonUnitalStarSubalgebra` recovers `I.quasicentralApproximateUnit`. -/
@[simp]
theorem map_comap_quasicentralApproximateUnit :
    (I.quasicentralApproximateUnit.comap ((↑) : I.toNonUnitalStarSubalgebra → A)).map
      ((↑) : I.toNonUnitalStarSubalgebra → A) = I.quasicentralApproximateUnit := by
  have hmem : (I.toNonUnitalStarSubalgebra : Set A) ∈ I.quasicentralApproximateUnit :=
    I.eventually_mem_quasicentralApproximateUnit.mono fun _ he =>
      I.mem_toNonUnitalStarSubalgebra.mpr he.1
  rw [Filter.map_comap, Subtype.range_coe, inf_eq_left.mpr (le_principal_iff.mpr hmem)]

/-- `I.quasicentralApproximateUnit` is a left approximate unit for `I`. -/
private theorem tendsto_mul_right_quasicentralApproximateUnit {a : A} (ha : a ∈ I) :
    Tendsto (fun e => e * a) I.quasicentralApproximateUnit (𝓝 a) := by
  have hS := I.isIncreasingApproximateUnit_comap_quasicentralApproximateUnit.tendsto_mul_right
    ⟨a, I.mem_toNonUnitalStarSubalgebra.mpr ha⟩
  rw [← I.map_comap_quasicentralApproximateUnit, Filter.tendsto_map'_iff]
  exact ((continuous_subtypeVal.tendsto _).comp hS).congr fun x => by
    simp only [Function.comp_apply, MulMemClass.coe_mul]

/-- `I.quasicentralApproximateUnit` is a right approximate unit for `I`. -/
private theorem tendsto_mul_left_quasicentralApproximateUnit {a : A} (ha : a ∈ I) :
    Tendsto (fun e => a * e) I.quasicentralApproximateUnit (𝓝 a) := by
  have hS := I.isIncreasingApproximateUnit_comap_quasicentralApproximateUnit.tendsto_mul_left
    ⟨a, I.mem_toNonUnitalStarSubalgebra.mpr ha⟩
  rw [← I.map_comap_quasicentralApproximateUnit, Filter.tendsto_map'_iff]
  exact ((continuous_subtypeVal.tendsto _).comp hS).congr fun x => by
    simp only [Function.comp_apply, MulMemClass.coe_mul]

/-- `I.quasicentralApproximateUnit` is quasicentral in `A`: `e * a - a * e → 0` for every
`a : A`. -/
private theorem tendsto_commutator_quasicentralApproximateUnit (a : A) :
    Tendsto (fun e => e * a - a * e) I.quasicentralApproximateUnit (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  refine Filter.mem_of_superset
    (I.hasBasis_quasicentralApproximateUnit.mem_of_mem
      (i := (⟨0, I.zero_mem, le_rfl, by simp⟩, {a}, ε)) hε) ?_
  intro e he
  simpa [dist_zero_right] using he.2.2.2 a (Finset.mem_singleton_self a)

/-- A filter `l` on `A` refines `I.quasicentralApproximateUnit` if and only if it refines the image
of `CStarAlgebra.approximateUnit I.toNonUnitalStarSubalgebra` under coercion and every ambient
commutator `e * a - a * e` tends to `0` along `l`. -/
theorem le_quasicentralApproximateUnit_iff {l : Filter A} :
    l ≤ I.quasicentralApproximateUnit ↔
      l ≤ (CStarAlgebra.approximateUnit I.toNonUnitalStarSubalgebra).map
          ((↑) : I.toNonUnitalStarSubalgebra → A) ∧
        ∀ a : A, Tendsto (fun e => e * a - a * e) l (𝓝 0) := by
  refine ⟨fun hle => ⟨hle.trans ?_,
      fun a => (I.tendsto_commutator_quasicentralApproximateUnit a).mono_left hle⟩, ?_⟩
  · exact I.map_comap_quasicentralApproximateUnit ▸
      Filter.map_mono I.comap_quasicentralApproximateUnit_le
  · rintro ⟨hle, hcomm⟩
    refine I.hasBasis_quasicentralApproximateUnit.ge_iff.mpr
      fun ⟨⟨e₀, he₀I, he₀₀, he₀₁⟩, F, ε⟩ hε => ?_
    let S := I.toNonUnitalStarSubalgebra
    let s₀ : S := ⟨e₀, I.mem_toNonUnitalStarSubalgebra.mpr he₀I⟩
    have hs₀_mem : ((↑) '' ({x : S | s₀ ≤ x} ∩ Metric.closedBall 0 1) : Set A) ∈ l :=
      hle (Filter.image_mem_map ((CStarAlgebra.hasBasis_approximateUnit S).mem_of_mem ⟨he₀₀, he₀₁⟩))
    have hcomm_mem : ∀ᶠ e in l, ∀ a ∈ F, ‖e * a - a * e‖ < ε := by
      rw [Filter.eventually_all_finset]
      intro a _
      simpa [dist_zero_right] using Metric.tendsto_nhds.mp (hcomm a) ε hε
    filter_upwards [hs₀_mem, hcomm_mem] with e he₁ he₂
    rcases he₁ with ⟨x, hx, rfl⟩
    exact ⟨I.mem_toNonUnitalStarSubalgebra.mp x.property, hx.1,
      by simpa [Metric.mem_closedBall] using hx.2, he₂⟩

/-- **Arveson's theorem.** For every closed two-sided ideal `I` of a star-ordered C⋆-algebra `A`,
`I.quasicentralApproximateUnit` is a quasicentral approximate unit of `I` in `A`. -/
theorem isQuasicentralApproximateUnit_quasicentralApproximateUnit :
    I.IsQuasicentralApproximateUnit I.quasicentralApproximateUnit where
  neBot := I.neBot_quasicentralApproximateUnit
  eventually_mem := I.eventually_mem_quasicentralApproximateUnit.mono fun _ h => h.1
  eventually_nonneg := I.eventually_mem_quasicentralApproximateUnit.mono fun _ h => h.2.1
  eventually_norm := I.eventually_mem_quasicentralApproximateUnit.mono fun _ h => h.2.2
  tendsto_mul_right hx := I.tendsto_mul_right_quasicentralApproximateUnit hx
  tendsto_mul_left hx := I.tendsto_mul_left_quasicentralApproximateUnit hx
  tendsto_commutator := I.tendsto_commutator_quasicentralApproximateUnit

/-- **Arveson's theorem** (bundled predicate form): every closed two-sided ideal `I` of a
star-ordered C⋆-algebra `A` admits a positive contractive approximate unit that is quasicentral in
`A`. -/
theorem exists_isQuasicentralApproximateUnit :
    ∃ l : Filter A, I.IsQuasicentralApproximateUnit l :=
  ⟨I.quasicentralApproximateUnit, I.isQuasicentralApproximateUnit_quasicentralApproximateUnit⟩

/-- **Finite-set Arveson–Akemann–Pedersen theorem.** Every finite-set quasicentral approximation
neighborhood `I.quasicentralSet G F ε` (`ε > 0`) of a closed two-sided ideal `I` in a star-ordered
C⋆-algebra is nonempty; see `TwoSidedIdeal.mem_quasicentralSet_iff` for the expanded clauses. -/
theorem quasicentralSet_nonempty (G : Finset I) (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
    (I.quasicentralSet G F ε).Nonempty :=
  (exists_isQuasicentralApproximateUnit_iff_forall_finset I).mp
    I.exists_isQuasicentralApproximateUnit G F ε hε

/-- Inductive step for building a monotone sequential quasicentral approximate unit. -/
private theorem exists_seq_step (dA : ℕ → A) (dI : ℕ → I.toNonUnitalStarSubalgebra)
    (n : ℕ) (x : I.toNonUnitalStarSubalgebra) (hx₀ : 0 ≤ x) (hx₁ : ‖x‖ < 1) :
    ∃ y : I.toNonUnitalStarSubalgebra, x ≤ y ∧ 0 ≤ y ∧ ‖y‖ < 1 ∧
      (∀ k ≤ n, ‖y * dI k - dI k‖ < ((n + 1 : ℕ) : ℝ)⁻¹) ∧
      (∀ k ≤ n, ‖(y : A) * dA k - dA k * (y : A)‖ < ((n + 1 : ℕ) : ℝ)⁻¹) := by
  classical
  let S := I.toNonUnitalStarSubalgebra
  have hε : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
  have hev : ∀ᶠ z in CStarAlgebra.approximateUnit S,
      x ≤ z ∧ ∀ k ≤ n, ‖z * dI k - dI k‖ < ((n + 1 : ℕ) : ℝ)⁻¹ := by
    have hge : ∀ᶠ z in CStarAlgebra.approximateUnit S, x ≤ z :=
      Filter.mem_of_superset
        ((CStarAlgebra.hasBasis_approximateUnit S).mem_of_mem ⟨hx₀, hx₁⟩) fun _ hz => hz.1
    have hfin : ∀ᶠ z in CStarAlgebra.approximateUnit S,
        ∀ k ∈ Finset.range (n + 1), ‖z * dI k - dI k‖ < ((n + 1 : ℕ) : ℝ)⁻¹ := by
      rw [Filter.eventually_all_finset]
      intro k _
      have hlim := (CStarAlgebra.increasingApproximateUnit S).tendsto_mul_right (dI k)
      simpa [dist_eq_norm] using Metric.tendsto_nhds.mp hlim _ hε
    filter_upwards [hge, hfin] with z hz₁ hz₂
    exact ⟨hz₁, fun k hk => hz₂ k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))⟩
  obtain ⟨v, ⟨hv₀, hv₁⟩, hv⟩ := (CStarAlgebra.hasBasis_approximateUnit S).eventually_iff.mp hev
  have hxv : x ≤ v := (hv ⟨le_rfl, by simpa [Metric.mem_closedBall] using hv₁.le⟩).1
  obtain ⟨e, heI, hve, he_norm, he_comm⟩ :=
    I.exists_ge_norm_lt_one_commutator_lt (I.mem_toNonUnitalStarSubalgebra.mp v.property) hv₀
      hv₁ ((Finset.range (n + 1)).image dA) hε
  let y : S := ⟨e, I.mem_toNonUnitalStarSubalgebra.mpr heI⟩
  have hy_in_v : y ∈ {z : S | v ≤ z} ∩ Metric.closedBall 0 1 :=
    ⟨hve, by simpa [Metric.mem_closedBall] using he_norm.le⟩
  refine ⟨y, hxv.trans hve, hx₀.trans (hxv.trans hve), he_norm, (hv hy_in_v).2, fun k hk => ?_⟩
  exact he_comm (dA k) (Finset.mem_image_of_mem dA (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

/-- In a separable star-ordered C⋆-algebra, every closed two-sided ideal admits a monotone
increasing sequence of positive strict contractions forming a quasicentral approximate unit. -/
theorem exists_seq_isQuasicentralApproximateUnit [TopologicalSpace.SeparableSpace A] :
    ∃ u : ℕ → A, Monotone u ∧ (∀ n, u n ∈ I ∧ 0 ≤ u n ∧ ‖u n‖ < 1) ∧
      I.IsQuasicentralApproximateUnit (atTop.map u) := by
  -- Construct the monotone sequence recursively from dense sequences in `A` and `I`.
  let S := I.toNonUnitalStarSubalgebra
  have : SecondCountableTopology A := UniformSpace.secondCountable_of_separable A
  have : TopologicalSpace.SeparableSpace S := inferInstance
  obtain ⟨dA, hdA⟩ := TopologicalSpace.exists_dense_seq A
  obtain ⟨dI, hdI⟩ := TopologicalSpace.exists_dense_seq S
  choose f hf_ge hf_nonneg hf_norm hf_approx hf_comm using I.exists_seq_step dA dI
  let seq : ℕ → {x : S // 0 ≤ x ∧ ‖x‖ < 1} :=
    Nat.rec ⟨0, le_rfl, by simp⟩ fun n prev =>
      ⟨f n prev.val prev.property.1 prev.property.2,
        hf_nonneg n prev.val prev.property.1 prev.property.2,
        hf_norm n prev.val prev.property.1 prev.property.2⟩
  -- Equation lemma for the `Nat.rec` step so monotonicity and approximation proofs
  -- rewrite explicitly.
  have seq_succ (n : ℕ) :
      seq (n + 1) =
        ⟨f n (seq n).val (seq n).property.1 (seq n).property.2,
          hf_nonneg n (seq n).val (seq n).property.1 (seq n).property.2,
          hf_norm n (seq n).val (seq n).property.1 (seq n).property.2⟩ := rfl
  let u : ℕ → A := fun n => (seq (n + 1)).val.val
  have hu_mono : Monotone u :=
    monotone_nat_of_le_succ fun n => by
      dsimp only [u]
      rw [seq_succ (n + 1)]
      exact hf_ge (n + 1) (seq (n + 1)).val (seq (n + 1)).property.1 (seq (n + 1)).property.2
  have hu_prop : ∀ n, u n ∈ I ∧ 0 ≤ u n ∧ ‖u n‖ < 1 := fun n =>
    ⟨I.mem_toNonUnitalStarSubalgebra.mp (seq (n + 1)).val.property,
      (seq (n + 1)).property.1, (seq (n + 1)).property.2⟩
  refine ⟨u, hu_mono, hu_prop, ?_⟩
  refine IsQuasicentralApproximateUnit.of_norm_mul_sub_le_of_dense
    (Eventually.of_forall fun n => (hu_prop n).1)
    (Eventually.of_forall fun n => (hu_prop n).2.1)
    (Eventually.of_forall fun n => (hu_prop n).2.2.le)
    (by simpa only [S, I.coe_toNonUnitalStarSubalgebra, ← Set.range_comp] using
      Subtype.dense_iff.mp hdI)
    hdA (by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) ?_ ?_
  · rintro _ ⟨k, rfl⟩
    exact (eventually_ge_atTop k).mono fun n hn => by
      dsimp only [Function.comp_apply, u]
      rw [seq_succ n]
      simpa only [← MulMemClass.coe_mul, ← AddSubgroupClass.coe_sub,
        AddSubgroupClass.coe_norm, Nat.cast_add, Nat.cast_one] using
        (hf_approx n (seq n).val (seq n).property.1 (seq n).property.2 k hn).le
  · rintro _ ⟨k, rfl⟩
    exact (eventually_ge_atTop k).mono fun n hn => by
      dsimp only [u]
      rw [seq_succ n]
      simpa only [Nat.cast_add, Nat.cast_one] using
        (hf_comm n (seq n).val (seq n).property.1 (seq n).property.2 k hn).le

omit [PartialOrder A] [StarOrderedRing A] in
/-- Multiplication on the left by an element of norm at most one, minus the identity, is
`2`-Lipschitz; used to pass approximate-unit limits to closures. -/
private theorem lipschitzWith_mul_sub_self {u : A} (hu : ‖u‖ ≤ 1) :
    LipschitzWith 2 fun x : A => u * x - x := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, show u * x - x - (u * y - y) = u * (x - y) - (x - y) by
    noncomm_ring]
  calc ‖u * (x - y) - (x - y)‖ ≤ ‖u‖ * ‖x - y‖ + ‖x - y‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_mul_le _ _) _)
    _ ≤ 1 * ‖x - y‖ + ‖x - y‖ := by gcongr
    _ = (2 : NNReal) * ‖x - y‖ := by push_cast; ring

omit [PartialOrder A] [StarOrderedRing A] in
/-- The commutator with an element of norm at most one is `2`-Lipschitz. -/
private theorem lipschitzWith_commutator {u : A} (hu : ‖u‖ ≤ 1) :
    LipschitzWith 2 fun a : A => u * a - a * u := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [dist_eq_norm, dist_eq_norm, show u * a - a * u - (u * b - b * u) =
    u * (a - b) - (a - b) * u by noncomm_ring]
  calc ‖u * (a - b) - (a - b) * u‖ ≤ ‖u‖ * ‖a - b‖ + ‖a - b‖ * ‖u‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ 1 * ‖a - b‖ + ‖a - b‖ * 1 := by gcongr
    _ = (2 : NNReal) * ‖a - b‖ := by push_cast; ring

/-- The recursion behind
`TwoSidedIdeal.exists_seq_monotone_tendsto_mul_tendsto_commutator_of_isSeparable`: a monotone
sequence of positive strict contractions in `I` with `‖u n * h - h‖ ≤ 1 / (n + 1)` for a fixed
`h ∈ I` and `‖[u n, dA k]‖ ≤ 1 / (n + 1)` for `k ≤ n`. -/
private theorem exists_seq_monotone_estimates (dA : ℕ → A) (h : I.toNonUnitalStarSubalgebra) :
    ∃ u : ℕ → A, Monotone u ∧ (∀ n, u n ∈ I ∧ 0 ≤ u n ∧ ‖u n‖ < 1) ∧
      (∀ n, ‖u n * h - h‖ ≤ ((n + 1 : ℕ) : ℝ)⁻¹) ∧
      ∀ k n, k ≤ n → ‖u n * dA k - dA k * u n‖ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by
  let S := I.toNonUnitalStarSubalgebra
  choose f hf_ge hf_nonneg hf_norm hf_approx hf_comm using
    I.exists_seq_step dA (fun _ => h)
  let seq : ℕ → {x : S // 0 ≤ x ∧ ‖x‖ < 1} :=
    Nat.rec ⟨0, le_rfl, by simp⟩ fun n prev =>
      ⟨f n prev.val prev.property.1 prev.property.2,
        hf_nonneg n prev.val prev.property.1 prev.property.2,
        hf_norm n prev.val prev.property.1 prev.property.2⟩
  have seq_succ (n : ℕ) :
      seq (n + 1) =
        ⟨f n (seq n).val (seq n).property.1 (seq n).property.2,
          hf_nonneg n (seq n).val (seq n).property.1 (seq n).property.2,
          hf_norm n (seq n).val (seq n).property.1 (seq n).property.2⟩ := rfl
  refine ⟨fun n => (seq (n + 1)).val.val, monotone_nat_of_le_succ fun n => ?_, fun n =>
    ⟨I.mem_toNonUnitalStarSubalgebra.mp (seq (n + 1)).val.property,
      (seq (n + 1)).property.1, (seq (n + 1)).property.2⟩, fun n => ?_, fun k n hkn => ?_⟩
  · rw [seq_succ (n + 1)]
    exact hf_ge (n + 1) (seq (n + 1)).val (seq (n + 1)).property.1 (seq (n + 1)).property.2
  · dsimp only
    rw [seq_succ n]
    simpa only [← MulMemClass.coe_mul, ← AddSubgroupClass.coe_sub,
      AddSubgroupClass.coe_norm] using
      (hf_approx n (seq n).val (seq n).property.1 (seq n).property.2 0 (Nat.zero_le n)).le
  · dsimp only
    rw [seq_succ n]
    exact (hf_comm n (seq n).val (seq n).property.1 (seq n).property.2 k hkn).le

omit [PartialOrder A] [StarOrderedRing A] in
/-- If a sequence of contractions `u n` satisfies `u n * h → h` for a strictly positive element
`h` of `I`, then `u n * x → x` for every `x ∈ I`. -/
private theorem tendsto_mul_of_isStrictlyPositive [PartialOrder A] {u : ℕ → A}
    (hu : ∀ n, ‖u n‖ ≤ 1) {h : I.toNonUnitalStarSubalgebra}
    (hh : TauCeti.CStarAlgebra.IsStrictlyPositive h)
    (hlim : Tendsto (fun n => u n * (h : A) - h) atTop (𝓝 0)) {x : A} (hx : x ∈ I) :
    Tendsto (fun n => u n * x) atTop (𝓝 x) := by
  let S := I.toNonUnitalStarSubalgebra
  have hclosed : IsClosed {x : A | Tendsto (fun n => u n * x - x) atTop (𝓝 0)} :=
    ((LipschitzWith.uniformEquicontinuous _ 2 fun n =>
      lipschitzWith_mul_sub_self (hu n)).equicontinuous).isClosed_setOfPred_tendsto
      (f := fun _ => (0 : A)) continuous_const
  have hxS : (⟨x, by simpa [S] using hx⟩ : S) ∈ closure (Set.range fun a : S => h * a) :=
    hh.dense_range_mul_left _
  have hx' := closure_minimal (s := Set.range fun a : S => ((h * a : S) : A)) (t := _)
    (by
      rintro _ ⟨a, rfl⟩
      have : Tendsto (fun n => (u n * (h : A) - h) * (a : A)) atTop (𝓝 (0 * (a : A))) :=
        hlim.mul_const _
      simpa only [Set.mem_ofPred_eq, zero_mul, sub_mul, mul_assoc,
        NonUnitalStarSubalgebra.coe_mul] using this) hclosed
    (map_mem_closure continuous_subtypeVal hxS (by rintro _ ⟨a, rfl⟩; exact ⟨a, rfl⟩))
  simpa using hx'.add_const x

/-- **Quasicentral approximate units with estimates on a separable set.** Let `I` be a closed
two-sided ideal of a C⋆-algebra `A` that is σ-unital, i.e. has a strictly positive element, and
let `D ⊆ A` be separable. Then `I` has a monotone increasing sequential approximate unit of
positive strict contractions `u n` that asymptotically commutes with every element of `D`.

Neither `A` nor `I` need be separable: this is the form in which quasicentral approximate units
enter Kasparov's technical theorem, with `A` the multiplier algebra of a σ-unital algebra and
`D` a separable subspace. For separable `A` and `D = Set.univ` it recovers the conclusion of
`TwoSidedIdeal.exists_seq_isQuasicentralApproximateUnit`. -/
theorem exists_seq_monotone_tendsto_mul_tendsto_commutator_of_isSeparable
    (hI : ∃ h : I.toNonUnitalStarSubalgebra, TauCeti.CStarAlgebra.IsStrictlyPositive h)
    {D : Set A} (hD : TopologicalSpace.IsSeparable D) :
    ∃ u : ℕ → A, Monotone u ∧ (∀ n, u n ∈ I ∧ 0 ≤ u n ∧ ‖u n‖ < 1) ∧
      (∀ x ∈ I, Tendsto (fun n => u n * x) atTop (𝓝 x)) ∧
      (∀ x ∈ I, Tendsto (fun n => x * u n) atTop (𝓝 x)) ∧
      ∀ d ∈ D, Tendsto (fun n => u n * d - d * u n) atTop (𝓝 0) := by
  obtain ⟨h, hh⟩ := hI
  obtain ⟨c, hc, hDc⟩ := hD
  obtain ⟨dA, hdA⟩ := (hc.insert (0 : A)).exists_eq_range (Set.insert_nonempty _ _)
  obtain ⟨u, hu_mono, hu_prop, hu_h, hu_comm⟩ := I.exists_seq_monotone_estimates dA h
  have hr : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div, Nat.cast_add, Nat.cast_one] using
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hmul : ∀ x ∈ I, Tendsto (fun n => u n * x) atTop (𝓝 x) := fun x hx =>
    I.tendsto_mul_of_isStrictlyPositive (fun n => (hu_prop n).2.2.le) hh
      (squeeze_zero_norm hu_h hr) hx
  refine ⟨u, hu_mono, hu_prop, hmul, fun x hx => ?_, fun d hd => ?_⟩
  · have hsa : ∀ n, star (u n) = u n := fun n => (hu_prop n).2.1.isSelfAdjoint.star_eq
    simpa only [star_mul, star_star, hsa] using
      (hmul (star x) (I.star_mem_of_isClosed hx)).star
  · have hclosed : IsClosed {a : A | Tendsto (fun n => u n * a - a * u n) atTop (𝓝 0)} :=
      ((LipschitzWith.uniformEquicontinuous _ 2 fun n =>
        lipschitzWith_commutator (hu_prop n).2.2.le).equicontinuous).isClosed_setOfPred_tendsto
        (f := fun _ => (0 : A)) continuous_const
    refine closure_minimal ?_ hclosed (hDc hd)
    intro a ha
    obtain ⟨k, rfl⟩ : a ∈ Set.range dA := hdA ▸ Set.mem_insert_of_mem _ ha
    exact squeeze_zero_norm' ((eventually_ge_atTop k).mono fun n hn => hu_comm k n hn) hr
end Quasicentral

end TwoSidedIdeal

end
