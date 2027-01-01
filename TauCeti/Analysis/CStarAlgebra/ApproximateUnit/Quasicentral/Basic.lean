/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import TauCeti.Analysis.CStarAlgebra.Hereditary.Ideal
public import TauCeti.Analysis.CStarAlgebra.Ideal.Basic
public import TauCeti.Analysis.Normed.Ring.ApproximateUnit.Quasicentral
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.Basic
import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.StrictlyPositive
import TauCeti.Analysis.CStarAlgebra.GNS.Unitization.Basic
import TauCeti.Analysis.CStarAlgebra.PositiveLinearFunctional.Decomposition
import TauCeti.Analysis.CStarAlgebra.Representation.Factorization
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Ring.Lipschitz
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

1. Along any left approximate unit `l` of `I` (and in particular along any
   increasing approximate unit of `I`), the commutators `e * a - a * e` converge weakly to `0` in
   `A` (`TwoSidedIdeal.tendsto_toWeakSpace_commutator` and
   `TwoSidedIdeal.tendsto_toWeakSpace_commutator_of_isIncreasingApproximateUnit`). This rests on
   `NonUnitalStarSubalgebra.tendsto_toWeakSpace_commutator`, for a closed ⋆-subalgebra and an
   element which twistedly derives it.
2. Applying Mazur's lemma (`TauCeti.mem_closure_convexHull_range_of_tendsto_weak`) in the finite
   product `F → A` produces positive strict contractions in `I` above any given positive strict
   contraction `e₀ ∈ I` whose commutators with all elements of `F` have norm `< ε`
   (`TwoSidedIdeal.exists_ge_norm_lt_one_commutator_lt`).
3. These sections form a filter basis for `TwoSidedIdeal.quasicentralApproximateUnit I : Filter A`,
   whose pullback to `I.toNonUnitalStarSubalgebra` refines the canonical approximate unit of `I`,
   yielding `TwoSidedIdeal.isQuasicentralApproximateUnit_quasicentralApproximateUnit`,
   `TwoSidedIdeal.exists_isQuasicentralApproximateUnit` and
   `TwoSidedIdeal.quasicentralSet_nonempty`.
4. At each step one can prescribe a finite subset of the ideal, a finite subset of `A` and two
   positive tolerances independently. Starting at zero, choose a positive strict contraction in
   the ideal above its predecessor that approximates a left identity on the first set and almost
   commutes with the second
   (`TwoSidedIdeal.exists_seq_monotone_norm_mul_sub_lt_norm_commutator_lt`).
   For a σ-unital ideal and a separable set `D ⊆ A`, take the first set to consist of a strictly
   positive element of the ideal and the second to exhaust a countable set whose closure
   contains `D`. With both tolerances tending to zero, this gives a monotone sequential
   approximate unit of the ideal asymptotically commuting with `D`
   (`TwoSidedIdeal.exists_seq_monotone_tendsto_mul_tendsto_commutator_of_isSeparable`).
   Taking `D = Set.univ` in a separable `A` gives
   `TwoSidedIdeal.exists_seq_isQuasicentralApproximateUnit`.

## Main declarations

* `TwoSidedIdeal.isQuasicentralApproximateUnit_top_iff`,
  `TwoSidedIdeal.IsQuasicentralApproximateUnit.isIncreasingApproximateUnit_comap_subtypeVal`,
  `TwoSidedIdeal.isQuasicentralApproximateUnit_map_subtypeVal_iff'`, and
  `Filter.IsIncreasingApproximateUnit.isQuasicentralApproximateUnit_map_subtypeVal`: C⋆-ideal
  characterizations and subtype pullback/pushforward equivalences, automatic in commutative
  C⋆-algebras.
* `TwoSidedIdeal.IsQuasicentralApproximateUnit.map`: pushforward along dense-range `⋆`-algebra
  homomorphisms between star-ordered C⋆-algebras.
* `NonUnitalStarSubalgebra.tendsto_toWeakSpace_commutator`: weak convergence of commutators along a
  left approximate unit of a closed ⋆-subalgebra, with an element which twistedly derives it.
* `TwoSidedIdeal.tendsto_toWeakSpace_commutator` and
  `TwoSidedIdeal.tendsto_toWeakSpace_commutator_of_isIncreasingApproximateUnit`: weak convergence of
  commutators along any left approximate unit of a closed two-sided ideal.
* `TwoSidedIdeal.exists_ge_norm_lt_one_commutator_lt`: finite-set commutator approximation by a
  positive strict contraction above a given positive strict contraction in a closed two-sided ideal.
* `TwoSidedIdeal.quasicentralApproximateUnit`: the canonical quasicentral approximate unit filter
  of a closed two-sided ideal, with basis `TwoSidedIdeal.hasBasis_quasicentralApproximateUnit`,
  membership characterization `TwoSidedIdeal.mem_quasicentralApproximateUnit_iff`, and universal
  property `TwoSidedIdeal.le_quasicentralApproximateUnit_iff`.
* `TwoSidedIdeal.isQuasicentralApproximateUnit_quasicentralApproximateUnit`,
  `TwoSidedIdeal.exists_isQuasicentralApproximateUnit`, and
  `TwoSidedIdeal.quasicentralSet_nonempty`: Arveson's existence theorems.
* `TwoSidedIdeal.exists_seq_monotone_norm_mul_sub_lt_norm_commutator_lt`: a monotone sequence
  in a closed ideal starting at zero, with approximation bounds on finite subsets of the ideal and
  commutator bounds on arbitrary finite subsets of `A` at each step. This requires neither
  σ-unitality nor separability.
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

end TwoSidedIdeal

namespace NonUnitalStarSubalgebra

variable {A ι : Type*} [NonUnitalCStarAlgebra A] (B : NonUnitalStarSubalgebra ℂ A)
  [IsClosed (B : Set A)]

/-- Let `e` be a left approximate unit of a closed ⋆-subalgebra `B` along a filter `l`, and let `d`
be an element of the ambient algebra which twistedly derives `B`: there is a map `σ : B → B`
with dense range and `d * b - σ b * d ∈ B` for every `b : B`. Then the commutators
`d * e i - e i * d` converge weakly to `0`. -/
theorem tendsto_toWeakSpace_commutator {l : Filter ι} {e : ι → B}
    (he : ∀ x : B, Tendsto (fun i => e i * x) l (𝓝 x)) {d : A} {σ : B → B}
    (hσ : DenseRange σ) (hd : ∀ b : B, d * b - σ b * d ∈ B) :
    Tendsto (fun i => toWeakSpace ℂ A (d * e i - e i * d)) l (𝓝 (toWeakSpace ℂ A 0)) := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  rw [TauCeti.CStarAlgebra.tendsto_toWeakSpace_iff_forall_positiveContinuousLinearMap]
  intro ω
  rw [map_zero]
  let π := ω.gnsNonUnitalStarAlgHom
  let ξ := ω.gnsNonUnitalVector
  let πB : B →⋆ₙₐ[ℂ] (ω.GNS →L[ℂ] ω.GNS) := π.comp (NonUnitalStarSubalgebraClass.subtype B)
  let K := πB.essentialSubspace
  let T : ω.GNS →L[ℂ] ω.GNS := π d
  have hcomm : ∀ v, K.starProjection (T v) = T (K.starProjection v) :=
    fun v => DFunLike.congr_fun
      (commute_starProjection_essentialSubspace_of_denseRange B π hσ hd).eq v
  have hstrong : ∀ v : ω.GNS, Tendsto (fun i => πB (e i) v) l (𝓝 (K.starProjection v)) :=
    πB.tendsto_apply_starProjection_essentialSubspace he
  have hvec : ∀ b : A, ⟪ξ, π b ξ⟫_ℂ = ω b := fun b => by
    simp [π, ξ]
  have hterm : ∀ i, ⟪ξ, T (πB (e i) ξ)⟫_ℂ - ⟪ξ, πB (e i) (T ξ)⟫_ℂ =
      ω (d * e i - e i * d) := fun i => by
    simp only [πB, T, NonUnitalStarAlgHom.comp_apply, NonUnitalStarSubalgebraClass.coe_subtype]
    rw [map_sub, ← hvec (d * e i), ← hvec (e i * d)]
    simp only [map_mul, mul_apply_eq_comp]
  have hinner₁ : Tendsto (fun i => ⟪ξ, T (πB (e i) ξ)⟫_ℂ) l (𝓝 ⟪ξ, T (K.starProjection ξ)⟫_ℂ) :=
    ((continuous_const.inner continuous_id).tendsto _).comp
      ((T.continuous.tendsto _).comp (hstrong ξ))
  have hinner₂ : Tendsto (fun i => ⟪ξ, πB (e i) (T ξ)⟫_ℂ) l (𝓝 ⟪ξ, K.starProjection (T ξ)⟫_ℂ) :=
    ((continuous_const.inner continuous_id).tendsto _).comp (hstrong (T ξ))
  have hdiff := hinner₁.sub hinner₂
  rw [hcomm, sub_self] at hdiff
  exact hdiff.congr hterm

end NonUnitalStarSubalgebra

namespace TwoSidedIdeal

section WeakConvergence

variable {A : Type*} [NonUnitalCStarAlgebra A] (I : TwoSidedIdeal A) [hI : IsClosed (I : Set A)]

/-- Along any left approximate unit of a closed two-sided ideal `I`, the
commutators `e * a - a * e` converge weakly to `0` in `A` for every `a : A`. -/
theorem tendsto_toWeakSpace_commutator {l : Filter I.toNonUnitalStarSubalgebra}
    (hl : ∀ x : I.toNonUnitalStarSubalgebra, Tendsto (· * x) l (𝓝 x)) (a : A) :
    Tendsto (fun e : I.toNonUnitalStarSubalgebra =>
        toWeakSpace ℂ A ((e : A) * a - a * (e : A)))
      l (𝓝 (toWeakSpace ℂ A 0)) := by
  have h := I.toNonUnitalStarSubalgebra.tendsto_toWeakSpace_commutator (e := id) hl (d := a)
    (σ := id) Function.surjective_id.denseRange
    (fun b => I.mem_toNonUnitalStarSubalgebra.mpr <| I.sub_mem
      (I.mul_mem_left _ _ (I.mem_toNonUnitalStarSubalgebra.mp b.property))
      (I.mul_mem_right _ _ (I.mem_toNonUnitalStarSubalgebra.mp b.property)))
  simpa [← map_neg] using h.neg

/-- Along any increasing approximate unit of a closed two-sided ideal `I`, the commutators
`e * a - a * e` converge weakly to `0` in `A` for every `a : A`. -/
theorem tendsto_toWeakSpace_commutator_of_isIncreasingApproximateUnit [PartialOrder A]
    {l : Filter I.toNonUnitalStarSubalgebra} (hl : l.IsIncreasingApproximateUnit) (a : A) :
    Tendsto (fun e : I.toNonUnitalStarSubalgebra =>
        toWeakSpace ℂ A ((e : A) * a - a * (e : A)))
      l (𝓝 (toWeakSpace ℂ A 0)) :=
  I.tendsto_toWeakSpace_commutator hl.tendsto_mul_right a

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

/-- For finite subsets `H n` of the closed ideal `I` and arbitrary finite subsets `X n` of `A`,
there is an increasing sequence with `v 0 = 0` of positive strict contractions `v n ∈ I`. At
step `n + 1`, `v (n + 1)` approximates a left identity on `H n` within `ε n` and commutes with
`X n` within `η n`. This requires neither σ-unitality nor separability. -/
theorem exists_seq_monotone_norm_mul_sub_lt_norm_commutator_lt
    (H X : ℕ → Finset A) (hH : ∀ n, ∀ b ∈ H n, b ∈ I)
    {ε η : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hη : ∀ n, 0 < η n) :
    ∃ v : ℕ → A, v 0 = 0 ∧ (∀ n, v n ∈ I ∧ 0 ≤ v n ∧ ‖v n‖ < 1) ∧ Monotone v ∧
      (∀ n, ∀ b ∈ H n, ‖v (n + 1) * b - b‖ < ε n) ∧
      ∀ n, ∀ x ∈ X n, ‖v (n + 1) * x - x * v (n + 1)‖ < η n := by
  let V := {w : A // w ∈ I ∧ 0 ≤ w ∧ ‖w‖ < 1}
  have hl := I.isQuasicentralApproximateUnit_quasicentralApproximateUnit
  have hstep : ∀ (n : ℕ) (p : V), ∃ w : V, p.val ≤ w.val ∧
      (∀ b ∈ H n, ‖w.val * b - b‖ < ε n) ∧ ∀ x ∈ X n, ‖w.val * x - x * w.val‖ < η n := by
    intro n p
    have hge : ∀ᶠ e in I.quasicentralApproximateUnit, p.val ≤ e :=
      mem_of_superset (I.hasBasis_quasicentralApproximateUnit.mem_of_mem
        (i := (p, ∅, 1)) zero_lt_one) fun e he => he.2.1
    have happ : ∀ᶠ e in I.quasicentralApproximateUnit, ∀ b ∈ H n, ‖e * b - b‖ < ε n := by
      rw [eventually_all_finset]
      intro b hb
      simpa [dist_eq_norm] using
        Metric.tendsto_nhds.mp (hl.tendsto_mul_right (hH n b hb)) _ (hε n)
    have hcomm : ∀ᶠ e in I.quasicentralApproximateUnit,
        ∀ x ∈ X n, ‖e * x - x * e‖ < η n := by
      rw [eventually_all_finset]
      intro x _
      simpa using Metric.tendsto_nhds.mp (hl.tendsto_commutator x) _ (hη n)
    obtain ⟨e₀, he₀I, he₀0, he₀1, F, δ, hδ, hsub⟩ :=
      I.mem_quasicentralApproximateUnit_iff.mp (hge.and (happ.and hcomm))
    obtain ⟨e, heI, hle, he1, heF⟩ :=
      I.exists_ge_norm_lt_one_commutator_lt he₀I he₀0 he₀1 F hδ
    exact ⟨⟨e, heI, he₀0.trans hle, he1⟩, hsub ⟨heI, hle, he1.le, heF⟩⟩
  choose next hmono happ hcomm using hstep
  let seq : ℕ → V := Nat.rec ⟨0, I.zero_mem, le_rfl, by simp⟩ next
  exact ⟨fun n => (seq n).val, rfl, fun n => (seq n).property,
    monotone_nat_of_le_succ fun n => hmono n (seq n), fun n => happ n (seq n),
    fun n => hcomm n (seq n)⟩

/-- The recursion behind
`TwoSidedIdeal.exists_seq_monotone_tendsto_mul_tendsto_commutator_of_isSeparable`: a monotone
sequence of positive strict contractions in `I` with `‖u n * h - h‖ ≤ 1 / (n + 1)` and
`‖[u n, dA k]‖ ≤ 1 / (n + 1)` for `k ≤ n`. -/
private theorem exists_seq_monotone_estimates (dA : ℕ → A) (h : I.toNonUnitalStarSubalgebra) :
    ∃ u : ℕ → A, Monotone u ∧ (∀ n, u n ∈ I ∧ 0 ≤ u n ∧ ‖u n‖ < 1) ∧
      (∀ n, ‖u n * h - h‖ ≤ ((n + 1 : ℕ) : ℝ)⁻¹) ∧
      ∀ k n, k ≤ n → ‖u n * dA k - dA k * u n‖ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by
  classical
  obtain ⟨v, -, hv, hm, ha, hc⟩ := I.exists_seq_monotone_norm_mul_sub_lt_norm_commutator_lt
    (fun _ => {(h : A)})
    (fun n => (Finset.range (n + 1)).image dA)
    (fun _ b hb => Finset.mem_singleton.mp hb ▸ I.mem_toNonUnitalStarSubalgebra.mp h.property)
    (ε := fun n => ((n + 1 : ℕ) : ℝ)⁻¹) (η := fun n => ((n + 1 : ℕ) : ℝ)⁻¹)
    (fun _ => by positivity) (fun _ => by positivity)
  exact ⟨fun n => v (n + 1), fun _ _ h => hm (Nat.succ_le_succ h), fun n => hv _,
    fun n => (ha n _ (Finset.mem_singleton_self _)).le, fun k n hkn =>
      (hc n _ (Finset.mem_image_of_mem dA (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)))).le⟩

/-- **Quasicentral approximate units with estimates on a separable set.** Let `I` be a closed
σ-unital two-sided ideal of a C⋆-algebra `A`, so that `I` has a strictly positive element, and
let `D ⊆ A` be separable. Then `I` has a monotone increasing sequential approximate unit of
positive strict contractions `u n` that asymptotically commutes with every element of `D`.

Neither `A` nor `I` need be separable. For separable `A` and `D = Set.univ` this gives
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
  have hnorm : ∀ᶠ e in atTop.map u, ‖e‖₊ ≤ 1 :=
    eventually_map.mpr (.of_forall fun n => (hu_prop n).2.2.le)
  have hmul : ∀ x ∈ I, Tendsto (fun n => u n * x) atTop (𝓝 x) := fun x hx => by
    let S := I.toNonUnitalStarSubalgebra
    have hxS : (⟨x, by simpa [S] using hx⟩ : S) ∈ closure (Set.range fun a : S => h * a) :=
      hh.dense_range_mul_left _
    refine tendsto_map'_iff.mp <| TauCeti.tendsto_mul_right_of_mem_closure_range_mul_left hnorm
      (tendsto_map'_iff.mpr <| tendsto_sub_nhds_zero_iff.mp <|
        squeeze_zero_norm (fun n => hu_h n) hr)
      (map_mem_closure continuous_subtypeVal hxS
        (by rintro _ ⟨a, rfl⟩; exact ⟨a, (MulMemClass.coe_mul _ h a).symm⟩))
  refine ⟨u, hu_mono, hu_prop, hmul, fun x hx => ?_, fun d hd => ?_⟩
  · have hsa : ∀ n, star (u n) = u n := fun n => (hu_prop n).2.1.isSelfAdjoint.star_eq
    simpa only [star_mul, star_star, hsa] using
      (hmul (star x) (I.star_mem_of_isClosed hx)).star
  · refine tendsto_map'_iff.mp <| TauCeti.tendsto_commutator_of_mem_closure hnorm
      (fun a ha => ?_) (hDc hd)
    obtain ⟨k, rfl⟩ : a ∈ Set.range dA := hdA ▸ Set.mem_insert_of_mem _ ha
    exact tendsto_map'_iff.mpr <|
      squeeze_zero_norm' ((eventually_ge_atTop k).mono fun n hn => hu_comm k n hn) hr

/-- In a separable star-ordered C⋆-algebra, every closed two-sided ideal admits a monotone
increasing sequence of positive strict contractions forming a quasicentral approximate unit. -/
theorem exists_seq_isQuasicentralApproximateUnit [TopologicalSpace.SeparableSpace A] :
    ∃ u : ℕ → A, Monotone u ∧ (∀ n, u n ∈ I ∧ 0 ≤ u n ∧ ‖u n‖ < 1) ∧
      I.IsQuasicentralApproximateUnit (atTop.map u) := by
  have : SecondCountableTopology A := UniformSpace.secondCountable_of_separable A
  obtain ⟨u, hu_mono, hu_prop, hmul, hmul', hcomm⟩ :=
    I.exists_seq_monotone_tendsto_mul_tendsto_commutator_of_isSeparable
      TauCeti.CStarAlgebra.exists_isStrictlyPositive_of_separableSpace
      (TopologicalSpace.isSeparable_univ_iff.mpr ‹_›)
  exact ⟨u, hu_mono, hu_prop, I.isQuasicentralApproximateUnit_iff.mpr ⟨map_neBot,
    eventually_map.mpr (.of_forall fun n => ⟨(hu_prop n).1, (hu_prop n).2.1, (hu_prop n).2.2.le⟩),
    fun x hx => tendsto_map'_iff.mpr (hmul x hx), fun x hx => tendsto_map'_iff.mpr (hmul' x hx),
    fun a => tendsto_map'_iff.mpr (hcomm a (Set.mem_univ a))⟩⟩

end Quasicentral

end TwoSidedIdeal
