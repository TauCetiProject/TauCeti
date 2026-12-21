/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Euclidean
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
-- Proof-only: `norm_iteratedFDerivWithin_mul_le` and `norm_iteratedFDerivWithin_comp_le`.
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.ZPow
-- Proof-only: Euclidean norm and `Set.ncard` bounds.
import Mathlib.Data.Set.Card

/-!
# Whitney decomposition of open subsets of Euclidean space

Every proper open subset `O ⊊ EuclideanSpace ℝ ι` (for a nonempty finite index type `ι` of
cardinality `n`) admits a **Whitney decomposition** into pairwise disjoint dyadic cubes
`Q(k, m)` whose side lengths `2 ^ k` are comparable to their Euclidean distance to `Oᶜ`:

* `2 * √n * 2 ^ k ≤ dist x y` for all `x ∈ Q(k, m)` and `y ∈ Oᶜ`
  (`TauCeti.IsWhitneyCube.two_mul_sqrt_le_dist`),
* `Metric.infDist x Oᶜ ≤ 6 * √n * 2 ^ k` for all `x ∈ Q(k, m)`
  (`TauCeti.IsWhitneyCube.infDist_le_six_mul_sqrt`).

The cubes `Q(k, m)` are the maximal dyadic cubes satisfying the lower distance bound
(`TauCeti.IsWhitneyCube`). They are pairwise disjoint (`TauCeti.pairwiseDisjoint_isWhitneyCube`),
partition `O` (`TauCeti.biUnion_isWhitneyCube_eq`), and their concentric `(9 / 8)`-expansions
`expandedDyadicCube (9 / 8) k m` still lie in `O` (`TauCeti.IsWhitneyCube.expanded_subset`)
with comparable scales whenever two expansions intersect
(`TauCeti.IsWhitneyCube.abs_sub_le_two_of_expanded_inter`) and bounded overlap: at most
`5 * 3 ^ n` expanded cubes contain any given point (`TauCeti.ncard_isWhitneyCube_expanded_mem_le`),
and at most `5 * 6 ^ n` expanded cubes meet any given expanded Whitney cube
(`TauCeti.IsWhitneyCube.ncard_expanded_inter_le`).

From these cubes we construct a smooth **Whitney partition of unity**
`TauCeti.whitneyPartitionOfUnity` subordinated to `{expandedDyadicCube (9 / 8) k m}`
(`TauCeti.contDiff_whitneyPartitionOfUnity`, `TauCeti.hasSum_whitneyPartitionOfUnity`), with
derivative bounds `‖D^d φ_q x‖ ≤ C(ι, d) * (2 ^ k)⁻¹ ^ d` independent of `O` and `q`
(`TauCeti.exists_norm_iteratedFDeriv_whitneyPartitionOfUnity_le`).

## Main declarations

* `TauCeti.euclideanDyadicCube`, `TauCeti.dyadicCubeCentre`, `TauCeti.expandedDyadicCube`:
  Euclidean dyadic cubes, their centres, and their concentric open expansions.
* `TauCeti.IsWhitneyCandidate`, `TauCeti.IsWhitneyCube`: the Whitney distance condition and
  maximality.
* `TauCeti.IsWhitneyCube.expanded_subset`, `TauCeti.pairwiseDisjoint_isWhitneyCube`,
  `TauCeti.biUnion_isWhitneyCube_eq`: covering and disjointness.
* `TauCeti.IsWhitneyCube.two_mul_sqrt_le_dist`, `TauCeti.IsWhitneyCube.infDist_le_six_mul_sqrt`:
  two-sided distance bounds.
* `TauCeti.IsWhitneyCube.abs_sub_le_two_of_expanded_inter`,
  `TauCeti.ncard_isWhitneyCube_expanded_mem_le`,
  `TauCeti.IsWhitneyCube.ncard_expanded_inter_le`: comparable scales and bounded overlap.
* `TauCeti.whitneyRawBump`, `TauCeti.whitneyBumpSum`, `TauCeti.whitneyPartitionOfUnity`:
  the smooth Whitney partition of unity and its `hasSum`, support, and `iteratedFDeriv` bounds.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  University Press, 1970, Chapter VI, §1, Theorem 1.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter III, §2.
-/

public noncomputable section

open Metric Set

namespace TauCeti

variable {ι : Type*}

/-- The dyadic cube `Q(k, m)` viewed as a subset of `EuclideanSpace ℝ ι`. -/
def euclideanDyadicCube (k : ℤ) (m : ι → ℤ) : Set (EuclideanSpace ℝ ι) :=
  WithLp.ofLp ⁻¹' dyadicCube k m

/-- Membership in `euclideanDyadicCube k m` is membership of the underlying tuple in
`dyadicCube k m`. -/
@[simp]
theorem mem_euclideanDyadicCube {k : ℤ} {m : ι → ℤ} {x : EuclideanSpace ℝ ι} :
    x ∈ euclideanDyadicCube k m ↔ WithLp.ofLp x ∈ dyadicCube k m := Iff.rfl

/-- The centre of the dyadic cube `Q(k, m)` in `EuclideanSpace ℝ ι`. -/
def dyadicCubeCentre (k : ℤ) (m : ι → ℤ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => ((m i : ℝ) + 2⁻¹) * 2 ^ k

/-- Coordinate formula for the centre of a dyadic cube. -/
@[simp]
theorem dyadicCubeCentre_apply (k : ℤ) (m : ι → ℤ) (i : ι) :
    dyadicCubeCentre k m i = ((m i : ℝ) + 2⁻¹) * 2 ^ k := (rfl)

/-- The centre of `Q(k, m)` belongs to `euclideanDyadicCube k m`. -/
theorem dyadicCubeCentre_mem_euclideanDyadicCube (k : ℤ) (m : ι → ℤ) :
    dyadicCubeCentre k m ∈ euclideanDyadicCube k m :=
  centre_mem_dyadicCube k m

/-- The concentric open expansion `c Q(k, m)` of side length `c * 2 ^ k` around the centre of
`Q(k, m)`. -/
def expandedDyadicCube (c : ℝ) (k : ℤ) (m : ι → ℤ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, |x i - dyadicCubeCentre k m i| < (c / 2) * 2 ^ k}

/-- Membership in an expanded dyadic cube is a coordinatewise distance bound from the centre. -/
@[simp]
theorem mem_expandedDyadicCube {c : ℝ} {k : ℤ} {m : ι → ℤ} {x : EuclideanSpace ℝ ι} :
    x ∈ expandedDyadicCube c k m ↔
      ∀ i, |x i - dyadicCubeCentre k m i| < (c / 2) * 2 ^ k := Iff.rfl

/-- An expanded dyadic cube is open in finite dimension. -/
theorem isOpen_expandedDyadicCube [Finite ι] (c : ℝ) (k : ℤ) (m : ι → ℤ) :
    IsOpen (expandedDyadicCube c k m) := by
  have heq : expandedDyadicCube c k m =
      ⋂ i : ι, {x : EuclideanSpace ℝ ι | |x i - dyadicCubeCentre k m i| < (c / 2) * 2 ^ k} := by
    ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_lt
    (continuous_abs.comp ((EuclideanSpace.proj i).continuous.sub continuous_const)) continuous_const

/-- For `c > 1`, `euclideanDyadicCube k m ⊆ expandedDyadicCube c k m`. -/
theorem euclideanDyadicCube_subset_expandedDyadicCube {c : ℝ} (hc : 1 < c) (k : ℤ) (m : ι → ℤ) :
    euclideanDyadicCube k m ⊆ expandedDyadicCube c k m := by
  intro x hx i
  rw [mem_euclideanDyadicCube, dyadicCube_eq_pi] at hx
  have ⟨hlo, hhi⟩ := hx i (mem_univ i)
  have _ : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  rw [dyadicCubeCentre_apply, abs_lt]
  constructor <;> nlinarith

section WhitneyBasic

variable [Fintype ι]

/-- A dyadic cube `Q(k, m)` is a **Whitney candidate** for `O` if every point of `Q(k, m)` is
at Euclidean distance at least `2 * √n * 2 ^ k` from `Oᶜ`. -/
def IsWhitneyCandidate (O : Set (EuclideanSpace ℝ ι)) (k : ℤ) (m : ι → ℤ) : Prop :=
  ∀ x ∈ euclideanDyadicCube k m, ∀ y ∈ Oᶜ,
    2 * √(Fintype.card ι) * 2 ^ k ≤ dist x y

/-- Definition of `IsWhitneyCandidate`. -/
theorem isWhitneyCandidate_def (O : Set (EuclideanSpace ℝ ι)) (k : ℤ) (m : ι → ℤ) :
    IsWhitneyCandidate O k m ↔
      ∀ x ∈ euclideanDyadicCube k m, ∀ y ∈ Oᶜ,
        2 * √(Fintype.card ι) * 2 ^ k ≤ dist x y := Iff.rfl

/-- A dyadic cube `Q(k, m)` is a **Whitney cube** for `O` if it is a Whitney candidate whose
dyadic parent `Q(k + 1, m / 2)` is not a Whitney candidate. -/
def IsWhitneyCube (O : Set (EuclideanSpace ℝ ι)) (k : ℤ) (m : ι → ℤ) : Prop :=
  IsWhitneyCandidate O k m ∧ ¬ IsWhitneyCandidate O (k + 1) (fun i => m i / 2)

/-- Definition of `IsWhitneyCube`. -/
theorem isWhitneyCube_def (O : Set (EuclideanSpace ℝ ι)) (k : ℤ) (m : ι → ℤ) :
    IsWhitneyCube O k m ↔
      IsWhitneyCandidate O k m ∧ ¬ IsWhitneyCandidate O (k + 1) (fun i => m i / 2) := Iff.rfl

/-- Every dyadic subcube of a Whitney candidate is again a Whitney candidate. -/
theorem IsWhitneyCandidate.of_subset {O : Set (EuclideanSpace ℝ ι)} {j k : ℤ} {m m' : ι → ℤ}
    (h : IsWhitneyCandidate O k m') (hjk : j ≤ k)
    (hsub : dyadicCube j m ⊆ dyadicCube k m') : IsWhitneyCandidate O j m := by
  intro x hx y hy
  have hpow : (2 : ℝ) ^ j ≤ 2 ^ k := zpow_le_zpow_right₀ one_le_two hjk
  have hle : 2 * √(Fintype.card ι) * 2 ^ j ≤ 2 * √(Fintype.card ι) * 2 ^ k :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  exact hle.trans (h x (hsub hx) y hy)

/-- Lower distance bound for a Whitney cube: `2 * √n * 2 ^ k ≤ dist x y` for `x ∈ Q(k, m)` and
`y ∈ Oᶜ`. -/
theorem IsWhitneyCube.two_mul_sqrt_le_dist {O : Set (EuclideanSpace ℝ ι)} {k : ℤ} {m : ι → ℤ}
    (hq : IsWhitneyCube O k m) {x : EuclideanSpace ℝ ι} (hx : x ∈ euclideanDyadicCube k m)
    {y : EuclideanSpace ℝ ι} (hy : y ∈ Oᶜ) :
    2 * √(Fintype.card ι) * 2 ^ k ≤ dist x y :=
  hq.1 x hx y hy

/-- **Disjointness of Whitney cubes.** Distinct Whitney cubes for `O` are disjoint. -/
theorem pairwiseDisjoint_isWhitneyCube (O : Set (EuclideanSpace ℝ ι)) :
    {p : ℤ × (ι → ℤ) | IsWhitneyCube O p.1 p.2}.PairwiseDisjoint
      (fun p => euclideanDyadicCube p.1 p.2) := by
  have key : ∀ p q : ℤ × (ι → ℤ), IsWhitneyCube O p.1 p.2 → IsWhitneyCube O q.1 q.2 →
      p.1 ≤ q.1 → p ≠ q → Disjoint (euclideanDyadicCube p.1 p.2) (euclideanDyadicCube q.1 q.2) := by
    intro p q hp hq hle hne
    rcases dyadicCube_subset_or_disjoint hle p.2 q.2 with hsub | hdisj
    · exfalso
      rcases lt_or_eq_of_le hle with hlt | heq
      · -- Since `p.1 + 1 ≤ q.1`, the parent of `p` is contained in `q`, so it is a candidate.
        obtain ⟨x, hx⟩ := dyadicCube_nonempty p.1 p.2
        have hpar_sub : dyadicCube (p.1 + 1) (fun i => p.2 i / 2) ⊆ dyadicCube q.1 q.2 := by
          have hxm : dyadicIndex p.1 x = p.2 := mem_dyadicCube.1 hx
          have hxp : x ∈ dyadicCube (p.1 + 1) (fun i => p.2 i / 2) := by
            rw [mem_dyadicCube, dyadicIndex_add_one, hxm]
          have hxq : x ∈ dyadicCube q.1 q.2 := hsub hx
          simpa [mem_dyadicCube.1 hxq] using dyadicCube_subset_dyadicCube hlt hxp
        exact hp.2 (hq.1.of_subset hlt hpar_sub)
      · rw [heq] at hsub
        have hm : p.2 = q.2 := by
          by_contra hm
          exact (dyadicCube_nonempty q.1 p.2).ne_empty
            ((disjoint_dyadicCube.2 hm).eq_bot_of_le hsub)
        exact hne (Prod.ext heq hm)
    · exact hdisj.preimage WithLp.ofLp
  intro p hp q hq hne
  rcases le_total p.1 q.1 with hle | hle
  · exact key p q hp hq hle hne
  · exact (key q p hq hp hle hne.symm).symm

/-- At any fixed level `k`, the set of cubes `Q(k, m)` whose `(9 / 8)`-expansion contains `x`
is finite and has cardinality at most `3 ^ n`. -/
private theorem expanded_mem_at_level_subset [DecidableEq ι] (k : ℤ) (x : EuclideanSpace ℝ ι) :
    {m : ι → ℤ | x ∈ expandedDyadicCube (9 / 8) k m} ⊆
      (Fintype.piFinset fun i => Finset.Icc (⌊x i / 2 ^ k⌋ - 1) (⌊x i / 2 ^ k⌋ + 1) :
        Set (ι → ℤ)) := by
  intro m hm
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hi := hm i
  rw [dyadicCubeCentre_apply, abs_lt] at hi
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  have hmul : (x i / 2 ^ k) * 2 ^ k = x i := div_mul_cancel₀ (x i) h2.ne'
  have hlo : x i / 2 ^ k - 17 / 16 < (m i : ℝ) := by nlinarith
  have hhi : (m i : ℝ) < x i / 2 ^ k + 1 / 16 := by nlinarith
  have hfl := Int.floor_le (x i / 2 ^ k)
  have hlt := Int.lt_floor_add_one (x i / 2 ^ k)
  have h1 : ((⌊x i / 2 ^ k⌋ - 2 : ℤ) : ℝ) < (m i : ℝ) := by push_cast; linarith
  have h2' : (m i : ℝ) < ((⌊x i / 2 ^ k⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
  have h1' : ⌊x i / 2 ^ k⌋ - 2 < m i := Int.cast_lt.1 h1
  have h2'' : m i < ⌊x i / 2 ^ k⌋ + 2 := Int.cast_lt.1 h2'
  omega

/-- At any fixed level `k`, at most `3 ^ n` expanded cubes `(9 / 8) Q(k, m)` contain a given
point `x`. -/
theorem ncard_expanded_mem_at_level_le (k : ℤ) (x : EuclideanSpace ℝ ι) :
    {m : ι → ℤ | x ∈ expandedDyadicCube (9 / 8) k m}.ncard ≤ 3 ^ Fintype.card ι := by
  classical
  let F : Finset (ι → ℤ) :=
    Fintype.piFinset fun i => Finset.Icc (⌊x i / 2 ^ k⌋ - 1) (⌊x i / 2 ^ k⌋ + 1)
  calc {m : ι → ℤ | x ∈ expandedDyadicCube (9 / 8) k m}.ncard
      ≤ (F : Set (ι → ℤ)).ncard :=
        Set.ncard_le_ncard (expanded_mem_at_level_subset k x) F.finite_toSet
    _ = F.card := Set.ncard_coe_finset F
    _ = ∏ i : ι, (Finset.Icc (⌊x i / 2 ^ k⌋ - 1) (⌊x i / 2 ^ k⌋ + 1)).card :=
        Fintype.card_piFinset _
    _ = 3 ^ Fintype.card ι := by
        have h3 : ∀ a : ℤ, a + 1 + 1 - (a - 1) = 3 := fun _ => by omega
        simp [Int.card_Icc, h3]

end WhitneyBasic

section WhitneyNonempty

variable [Fintype ι] [Nonempty ι]

/-- Euclidean distance from any point of `expandedDyadicCube c k m` to the centre is bounded by
`(c / 2) * √(Fintype.card ι) * 2 ^ k` for `c > 0`. -/
theorem dist_dyadicCubeCentre_lt_of_mem_expanded {c : ℝ} (hc : 0 < c) {k : ℤ} {m : ι → ℤ}
    {x : EuclideanSpace ℝ ι} (hx : x ∈ expandedDyadicCube c k m) :
    dist x (dyadicCubeCentre k m) < (c / 2) * √(Fintype.card ι) * 2 ^ k := by
  have _ : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ i : ι, dist (x i) (dyadicCubeCentre k m i) ^ 2 <
      Fintype.card ι * ((c / 2) * 2 ^ k) ^ 2 := by
    calc ∑ i : ι, dist (x i) (dyadicCubeCentre k m i) ^ 2
        < ∑ _i : ι, ((c / 2) * 2 ^ k) ^ 2 := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
          rw [Real.dist_eq]
          exact sq_lt_sq' (by linarith [hx i, abs_nonneg (x i - dyadicCubeCentre k m i)]) (hx i)
      _ = Fintype.card ι * ((c / 2) * 2 ^ k) ^ 2 := by simp
  calc √(∑ i : ι, dist (x i) (dyadicCubeCentre k m i) ^ 2)
      < √(Fintype.card ι * ((c / 2) * 2 ^ k) ^ 2) :=
        Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsum
    _ = √(Fintype.card ι) * ((c / 2) * 2 ^ k) := by
        rw [Real.sqrt_mul hn.le, Real.sqrt_sq (by positivity)]
    _ = (c / 2) * √(Fintype.card ι) * 2 ^ k := by ring

/-- Distance from any point of `expandedDyadicCube (9 / 8) k m` to `Oᶜ` is at least
`(23 / 16) * √n * 2 ^ k`. -/
theorem IsWhitneyCube.dist_ge_of_mem_expanded {O : Set (EuclideanSpace ℝ ι)} {k : ℤ} {m : ι → ℤ}
    (hq : IsWhitneyCube O k m) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ expandedDyadicCube (9 / 8) k m) {y : EuclideanSpace ℝ ι} (hy : y ∈ Oᶜ) :
    (23 / 16 : ℝ) * √(Fintype.card ι) * 2 ^ k ≤ dist x y := by
  have hc := hq.two_mul_sqrt_le_dist (dyadicCubeCentre_mem_euclideanDyadicCube k m) hy
  have hxc := dist_dyadicCubeCentre_lt_of_mem_expanded (by norm_num) hx
  have htri := dist_triangle (dyadicCubeCentre k m) x y
  rw [dist_comm (dyadicCubeCentre k m) x] at htri
  linarith

/-- The concentric `(9 / 8)`-expansion of every Whitney cube for `O` is contained in `O`. -/
theorem IsWhitneyCube.expanded_subset {O : Set (EuclideanSpace ℝ ι)} {k : ℤ} {m : ι → ℤ}
    (hq : IsWhitneyCube O k m) : expandedDyadicCube (9 / 8) k m ⊆ O := by
  intro x hx
  by_contra hxO
  have hge := hq.dist_ge_of_mem_expanded hx hxO
  rw [dist_self] at hge
  have hpos : (0 : ℝ) < (23 / 16 : ℝ) * √(Fintype.card ι) * 2 ^ k := by
    have : (0 : ℝ) < √(Fintype.card ι) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
    have : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
    positivity
  linarith

/-- Every Whitney cube for `O` is contained in `O`. -/
theorem IsWhitneyCube.subset {O : Set (EuclideanSpace ℝ ι)} {k : ℤ} {m : ι → ℤ}
    (hq : IsWhitneyCube O k m) : euclideanDyadicCube k m ⊆ O :=
  (euclideanDyadicCube_subset_expandedDyadicCube (by norm_num) k m).trans hq.expanded_subset

/-- Upper distance bound for a Whitney cube: every `x ∈ Q(k, m)` satisfies
`∃ y ∈ Oᶜ, dist x y < 6 * √n * 2 ^ k`. -/
theorem IsWhitneyCube.exists_dist_lt_six_mul_sqrt {O : Set (EuclideanSpace ℝ ι)} {k : ℤ}
    {m : ι → ℤ} (hq : IsWhitneyCube O k m) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ euclideanDyadicCube k m) :
    ∃ y ∈ Oᶜ, dist x y < 6 * √(Fintype.card ι) * 2 ^ k := by
  -- The parent cube `Q(k + 1, m / 2)` fails `IsWhitneyCandidate`.
  have hnot := hq.2
  simp only [isWhitneyCandidate_def, not_forall, not_le] at hnot
  obtain ⟨x', hx', y, hy, hdist⟩ := hnot
  have hparent : x ∈ euclideanDyadicCube (k + 1) (fun i => m i / 2) := by
    rw [mem_euclideanDyadicCube, mem_dyadicCube, dyadicIndex_add_one, mem_dyadicCube.1 hx]
  have hxx' : dist x x' < 2 ^ (k + 1) * √(Fintype.card ι) :=
    dist_toLp_lt_of_mem_dyadicCube hparent hx'
  refine ⟨y, hy, (dist_triangle x x' y).trans_lt ?_⟩
  rw [zpow_add_one₀ two_ne_zero] at hxx' hdist
  linarith

/-- For every `x` in a Whitney cube `Q(k, m)` of `O`, the distance to `Oᶜ` is at most
`6 * √n * 2 ^ k`. -/
theorem IsWhitneyCube.infDist_le_six_mul_sqrt {O : Set (EuclideanSpace ℝ ι)} {k : ℤ} {m : ι → ℤ}
    (hq : IsWhitneyCube O k m) {x : EuclideanSpace ℝ ι} (hx : x ∈ euclideanDyadicCube k m) :
    Metric.infDist x Oᶜ ≤ 6 * √(Fintype.card ι) * 2 ^ k := by
  obtain ⟨y, hy, hlt⟩ := hq.exists_dist_lt_six_mul_sqrt hx
  exact (Metric.infDist_le_dist_of_mem hy).trans hlt.le

/-- **Covering by Whitney cubes.** Every proper open subset `O` of `EuclideanSpace ℝ ι` is the
union of its Whitney cubes. -/
theorem biUnion_isWhitneyCube_eq {O : Set (EuclideanSpace ℝ ι)} (hO : IsOpen O)
    (hOc : Oᶜ.Nonempty) :
    (⋃ (p : ℤ × (ι → ℤ)) (_ : IsWhitneyCube O p.1 p.2), euclideanDyadicCube p.1 p.2) = O := by
  ext x
  simp only [mem_iUnion, exists_prop]
  refine ⟨fun ⟨p, hp, hx⟩ => hp.subset hx, fun hxO => ?_⟩
  -- Pick `r > 0` with `ball x r ⊆ O` and a point `y₀ ∈ Oᶜ`.
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO x hxO
  obtain ⟨y₀, hy₀⟩ := hOc
  have hsqrt : (0 : ℝ) < √(Fintype.card ι) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  -- For sufficiently small `j`, `Q(j, dyadicIndex j x)` is a Whitney candidate.
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℤ, 3 * √(Fintype.card ι) * 2 ^ j₀ ≤ r := by
    obtain ⟨N, hN⟩ := exists_nat_gt (3 * √(Fintype.card ι) / r)
    refine ⟨-(N : ℤ), ?_⟩
    have hpow : (N : ℝ) < 2 ^ N := mod_cast Nat.lt_two_pow_self
    have h2N : (2 : ℝ) ^ (-(N : ℤ)) = ((2 : ℝ) ^ N)⁻¹ := by rw [zpow_neg, zpow_natCast]
    rw [h2N, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith [hr, (div_lt_iff₀ hr).1 hN]
  have hcand_j₀ : IsWhitneyCandidate O j₀ (dyadicIndex j₀ (WithLp.ofLp x)) := by
    intro z hz y hy
    have hxz : dist x z < 2 ^ j₀ * √(Fintype.card ι) :=
      dist_toLp_lt_of_mem_dyadicCube (mem_dyadicCube_dyadicIndex j₀ (WithLp.ofLp x)) hz
    have hxy : r ≤ dist x y := by
      by_contra hlt
      exact hy (hball (by simpa [Metric.mem_ball, dist_comm] using not_le.1 hlt))
    linarith [dist_triangle x z y]
  -- Every candidate cube containing `x` has level bounded above by `dist x y₀`.
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℤ, dist x y₀ < 2 * √(Fintype.card ι) * 2 ^ k₁ := by
    obtain ⟨N, hN⟩ := exists_nat_gt (dist x y₀ / (2 * √(Fintype.card ι)))
    refine ⟨(N : ℤ), ?_⟩
    have hpow : (N : ℝ) < 2 ^ N := mod_cast Nat.lt_two_pow_self
    rw [zpow_natCast]
    nlinarith [(div_lt_iff₀ (by positivity)).1 hN]
  have hbdd : ∀ k : ℤ, IsWhitneyCandidate O k (dyadicIndex k (WithLp.ofLp x)) → k ≤ k₁ := by
    intro k hk
    by_contra hgt
    have hle := hk x (mem_dyadicCube_dyadicIndex k (WithLp.ofLp x)) y₀ hy₀
    have hpow : (2 : ℝ) ^ k₁ ≤ 2 ^ k := zpow_le_zpow_right₀ one_le_two (le_of_not_ge hgt)
    have : 2 * √(Fintype.card ι) * 2 ^ k₁ ≤ 2 * √(Fintype.card ι) * 2 ^ k :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    linarith
  -- Take the greatest level `k` for which `Q(k, dyadicIndex k x)` is a candidate.
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd ⟨k₁, fun k hk => hbdd k hk⟩ ⟨j₀, hcand_j₀⟩
  refine ⟨(k, dyadicIndex k (WithLp.ofLp x)), ⟨hk, ?_⟩,
    mem_dyadicCube_dyadicIndex k (WithLp.ofLp x)⟩
  intro hpar
  rw [← dyadicIndex_add_one] at hpar
  linarith [hmax (k + 1) hpar]

/-- **Comparable scales.** If the `(9 / 8)`-expansions of two Whitney cubes `Q(k₁, m₁)` and
`Q(k₂, m₂)` intersect, then `|k₁ - k₂| ≤ 2`. -/
theorem IsWhitneyCube.abs_sub_le_two_of_expanded_inter {O : Set (EuclideanSpace ℝ ι)}
    {k₁ k₂ : ℤ} {m₁ m₂ : ι → ℤ} (h₁ : IsWhitneyCube O k₁ m₁) (h₂ : IsWhitneyCube O k₂ m₂)
    (hinter : (expandedDyadicCube (9 / 8) k₁ m₁ ∩ expandedDyadicCube (9 / 8) k₂ m₂).Nonempty) :
    |k₁ - k₂| ≤ 2 := by
  have one_side : ∀ {j₁ j₂ : ℤ} {n₁ n₂ : ι → ℤ},
      IsWhitneyCube O j₁ n₁ → IsWhitneyCube O j₂ n₂ →
      (expandedDyadicCube (9 / 8) j₁ n₁ ∩ expandedDyadicCube (9 / 8) j₂ n₂).Nonempty →
      j₁ - j₂ ≤ 2 := by
    intro j₁ j₂ n₁ n₂ hj₁ hj₂ ⟨x, hx₁, hx₂⟩
    obtain ⟨y, hy, hcy⟩ := hj₂.exists_dist_lt_six_mul_sqrt
      (dyadicCubeCentre_mem_euclideanDyadicCube j₂ n₂)
    have hge := hj₁.dist_ge_of_mem_expanded hx₁ hy
    have hxc := dist_dyadicCubeCentre_lt_of_mem_expanded (by norm_num) hx₂
    have hxy : dist x y < (105 / 16 : ℝ) * √(Fintype.card ι) * 2 ^ j₂ := by
      linarith [dist_triangle x (dyadicCubeCentre j₂ n₂) y]
    have hsqrt : (0 : ℝ) < √(Fintype.card ι) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
    have hpow : (23 : ℝ) * 2 ^ j₁ < 105 * 2 ^ j₂ := by nlinarith
    by_contra hgt
    have h3 : (3 : ℤ) ≤ j₁ - j₂ := by omega
    have h2 : (8 : ℝ) ≤ (2 : ℝ) ^ (j₁ - j₂) := by
      calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) := by norm_num
        _ ≤ (2 : ℝ) ^ (j₁ - j₂) := zpow_le_zpow_right₀ one_le_two h3
    have hmul : (8 : ℝ) * 2 ^ j₂ ≤ 2 ^ j₁ := by
      have := mul_le_mul_of_nonneg_right h2 (zpow_pos (two_pos : (0 : ℝ) < 2) j₂).le
      rwa [← zpow_add₀ two_ne_zero, sub_add_cancel] at this
    linarith [zpow_pos (two_pos : (0 : ℝ) < 2) j₂]
  rw [abs_le]
  exact ⟨by linarith [one_side h₂ h₁ (by rwa [inter_comm])], one_side h₁ h₂ hinter⟩

/-- Finite box containing all Whitney cubes whose `(9 / 8)`-expansion contains `x`, given one
witness `(k₀, m₀)`. -/
private theorem isWhitneyCube_expanded_mem_subset [DecidableEq ι]
    {O : Set (EuclideanSpace ℝ ι)} {x : EuclideanSpace ℝ ι} {k₀ : ℤ} {m₀ : ι → ℤ}
    (hk₀ : IsWhitneyCube O k₀ m₀) (hx₀ : x ∈ expandedDyadicCube (9 / 8) k₀ m₀) :
    {p : ℤ × (ι → ℤ) | IsWhitneyCube O p.1 p.2 ∧ x ∈ expandedDyadicCube (9 / 8) p.1 p.2} ⊆
      (((Finset.Icc (k₀ - 2) (k₀ + 2)).biUnion fun k =>
        (Fintype.piFinset fun i =>
          Finset.Icc (⌊x i / 2 ^ k⌋ - 1) (⌊x i / 2 ^ k⌋ + 1)).image (Prod.mk k)) :
        Set (ℤ × (ι → ℤ))) := by
  rintro ⟨k, m⟩ ⟨hk, hxm⟩
  have hdiff := hk.abs_sub_le_two_of_expanded_inter hk₀ ⟨x, hxm, hx₀⟩
  rw [abs_le] at hdiff
  simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
  refine ⟨k, ⟨by omega, by omega⟩, m, ?_, rfl⟩
  exact Finset.mem_coe.1 (expanded_mem_at_level_subset k x hxm)

/-- **Bounded overlap at a point.** For any `x`, the set of Whitney cubes whose `(9 / 8)`-expansion
contains `x` is finite. -/
theorem finite_isWhitneyCube_expanded_mem (O : Set (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι) :
    {p : ℤ × (ι → ℤ) |
      IsWhitneyCube O p.1 p.2 ∧ x ∈ expandedDyadicCube (9 / 8) p.1 p.2}.Finite := by
  classical
  by_cases hne : {p : ℤ × (ι → ℤ) |
      IsWhitneyCube O p.1 p.2 ∧ x ∈ expandedDyadicCube (9 / 8) p.1 p.2}.Nonempty
  · obtain ⟨⟨k₀, m₀⟩, hk₀, hx₀⟩ := hne
    exact (Finset.finite_toSet _).subset (isWhitneyCube_expanded_mem_subset hk₀ hx₀)
  · rw [not_nonempty_iff_eq_empty.1 hne]
    exact finite_empty

/-- **Pointwise overlap bound.** At most `5 * 3 ^ n` expanded Whitney cubes `(9 / 8) Q`
contain any given point `x`. -/
theorem ncard_isWhitneyCube_expanded_mem_le (O : Set (EuclideanSpace ℝ ι))
    (x : EuclideanSpace ℝ ι) :
    {p : ℤ × (ι → ℤ) | IsWhitneyCube O p.1 p.2 ∧ x ∈ expandedDyadicCube (9 / 8) p.1 p.2}.ncard ≤
      5 * 3 ^ Fintype.card ι := by
  classical
  by_cases hne : {p : ℤ × (ι → ℤ) |
      IsWhitneyCube O p.1 p.2 ∧ x ∈ expandedDyadicCube (9 / 8) p.1 p.2}.Nonempty
  · obtain ⟨⟨k₀, m₀⟩, hk₀, hx₀⟩ := hne
    let B : Finset (ℤ × (ι → ℤ)) := (Finset.Icc (k₀ - 2) (k₀ + 2)).biUnion fun k =>
      (Fintype.piFinset fun i =>
        Finset.Icc (⌊x i / 2 ^ k⌋ - 1) (⌊x i / 2 ^ k⌋ + 1)).image (Prod.mk k)
    calc _ ≤ (B : Set _).ncard :=
          Set.ncard_le_ncard (isWhitneyCube_expanded_mem_subset hk₀ hx₀) B.finite_toSet
      _ = B.card := Set.ncard_coe_finset B
      _ ≤ ∑ k ∈ Finset.Icc (k₀ - 2) (k₀ + 2),
            ((Fintype.piFinset fun i : ι =>
              Finset.Icc (⌊x i / 2 ^ k⌋ - 1) (⌊x i / 2 ^ k⌋ + 1)).image (Prod.mk k)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.Icc (k₀ - 2) (k₀ + 2),
            (Fintype.piFinset fun i : ι =>
              Finset.Icc (⌊x i / 2 ^ k⌋ - 1) (⌊x i / 2 ^ k⌋ + 1)).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = 5 * 3 ^ Fintype.card ι := by
          simp [Fintype.card_piFinset, Int.card_Icc,
            (by intro a; omega : ∀ a : ℤ, a + 1 + 1 - (a - 1) = 3),
            (by omega : k₀ + 2 + 1 - (k₀ - 2) = 5)]
  · rw [not_nonempty_iff_eq_empty.1 hne, Set.ncard_empty]
    exact Nat.zero_le _

/-- Finite box containing all Whitney cubes whose `(9 / 8)`-expansion meets
`expandedDyadicCube (9 / 8) k₀ m₀`. -/
private theorem isWhitneyCube_expanded_inter_subset [DecidableEq ι]
    {O : Set (EuclideanSpace ℝ ι)} {k₀ : ℤ} {m₀ : ι → ℤ} (hq₀ : IsWhitneyCube O k₀ m₀) :
    {p : ℤ × (ι → ℤ) | IsWhitneyCube O p.1 p.2 ∧
      (expandedDyadicCube (9 / 8) p.1 p.2 ∩ expandedDyadicCube (9 / 8) k₀ m₀).Nonempty} ⊆
      (((Finset.Icc (k₀ - 2) (k₀ + 2)).biUnion fun k =>
        (Fintype.piFinset fun i =>
          Finset.Icc (⌊((m₀ i : ℝ) + 2⁻¹) * 2 ^ (k₀ - k) - 2⁻¹⌋ - 2)
            (⌊((m₀ i : ℝ) + 2⁻¹) * 2 ^ (k₀ - k) - 2⁻¹⌋ + 3)).image (Prod.mk k)) :
        Set (ℤ × (ι → ℤ))) := by
  rintro ⟨k, m⟩ ⟨hq, ⟨x, hxm, hxm₀⟩⟩
  have hdiff := hq.abs_sub_le_two_of_expanded_inter hq₀ ⟨x, hxm, hxm₀⟩
  rw [abs_le] at hdiff
  simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
    Fintype.mem_piFinset]
  refine ⟨k, ⟨by omega, by omega⟩, m, fun i => ?_, rfl⟩
  set u : ℝ := ((m₀ i : ℝ) + 2⁻¹) * 2 ^ (k₀ - k) - 2⁻¹
  have h1 := hxm i; have h2 := hxm₀ i
  rw [dyadicCubeCentre_apply, abs_lt] at h1 h2
  have h2k : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  have hpow : (2 : ℝ) ^ (k₀ - k) ≤ 4 := by
    calc (2 : ℝ) ^ (k₀ - k) ≤ (2 : ℝ) ^ (2 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
      _ = 4 := by norm_num
  have h2k₀ : (2 : ℝ) ^ k₀ = 2 ^ (k₀ - k) * 2 ^ k := by
    rw [← zpow_add₀ two_ne_zero, sub_add_cancel]
  have hdiff_c : |((m i : ℝ) - u) * 2 ^ k| < 3 * 2 ^ k := by
    have heq : ((m i : ℝ) - u) * 2 ^ k =
        ((m i : ℝ) + 2⁻¹) * 2 ^ k - ((m₀ i : ℝ) + 2⁻¹) * 2 ^ k₀ := by
      simp only [u, h2k₀]; ring
    rw [heq, abs_lt]
    constructor <;> nlinarith
  rw [abs_mul, abs_of_pos h2k] at hdiff_c
  have habs : |(m i : ℝ) - u| < 3 := by nlinarith
  rw [abs_lt] at habs
  have hfl := Int.floor_le u
  have hlt := Int.lt_floor_add_one u
  have hlo : ⌊u⌋ - 3 < m i := (Int.cast_lt (R := ℝ)).1 (by push_cast; linarith)
  have hhi : m i < ⌊u⌋ + 4 := (Int.cast_lt (R := ℝ)).1 (by push_cast; linarith)
  omega

/-- **Neighbourhood overlap finiteness.** For any Whitney cube `Q(k₀, m₀)`, the set of Whitney
cubes whose `(9 / 8)`-expansion meets `expandedDyadicCube (9 / 8) k₀ m₀` is finite. -/
theorem IsWhitneyCube.finite_expanded_inter {O : Set (EuclideanSpace ℝ ι)} {k₀ : ℤ} {m₀ : ι → ℤ}
    (hq₀ : IsWhitneyCube O k₀ m₀) :
    {p : ℤ × (ι → ℤ) | IsWhitneyCube O p.1 p.2 ∧
      (expandedDyadicCube (9 / 8) p.1 p.2 ∩ expandedDyadicCube (9 / 8) k₀ m₀).Nonempty}.Finite := by
  classical
  exact (Finset.finite_toSet _).subset (isWhitneyCube_expanded_inter_subset hq₀)

/-- **Neighbourhood overlap cardinality.** At most `5 * 6 ^ n` expanded Whitney cubes meet any
given expanded Whitney cube `(9 / 8) Q(k₀, m₀)`. -/
theorem IsWhitneyCube.ncard_expanded_inter_le {O : Set (EuclideanSpace ℝ ι)} {k₀ : ℤ} {m₀ : ι → ℤ}
    (hq₀ : IsWhitneyCube O k₀ m₀) :
    {p : ℤ × (ι → ℤ) | IsWhitneyCube O p.1 p.2 ∧
      (expandedDyadicCube (9 / 8) p.1 p.2 ∩ expandedDyadicCube (9 / 8) k₀ m₀).Nonempty}.ncard ≤
      5 * 6 ^ Fintype.card ι := by
  classical
  let u (k : ℤ) (i : ι) : ℝ := ((m₀ i : ℝ) + 2⁻¹) * 2 ^ (k₀ - k) - 2⁻¹
  let B : Finset (ℤ × (ι → ℤ)) := (Finset.Icc (k₀ - 2) (k₀ + 2)).biUnion fun k =>
    (Fintype.piFinset fun i => Finset.Icc (⌊u k i⌋ - 2) (⌊u k i⌋ + 3)).image (Prod.mk k)
  calc _ ≤ (B : Set _).ncard :=
        Set.ncard_le_ncard (isWhitneyCube_expanded_inter_subset hq₀) B.finite_toSet
    _ = B.card := Set.ncard_coe_finset B
    _ ≤ ∑ k ∈ Finset.Icc (k₀ - 2) (k₀ + 2),
          ((Fintype.piFinset fun i : ι =>
            Finset.Icc (⌊u k i⌋ - 2) (⌊u k i⌋ + 3)).image (Prod.mk k)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.Icc (k₀ - 2) (k₀ + 2),
          (Fintype.piFinset fun i : ι =>
            Finset.Icc (⌊u k i⌋ - 2) (⌊u k i⌋ + 3)).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = 5 * 6 ^ Fintype.card ι := by
        simp [Fintype.card_piFinset, Int.card_Icc,
          (by intro a; omega : ∀ a : ℤ, a + 3 + 1 - (a - 2) = 6),
          (by omega : k₀ + 2 + 1 - (k₀ - 2) = 5)]

section PartitionOfUnity

/-- The standard one-dimensional smooth bump equal to `1` on `[-1/2, 1/2]` and supported in
`[-17/32, 17/32] ⊆ (-9/16, 9/16)`. -/
private def whitneyBump1D : ContDiffBump (0 : ℝ) :=
  ⟨2⁻¹, 17 / 32, by norm_num, by norm_num⟩

/-- The unit-cube smooth bump `z ↦ ∏ i, b (z i)` on `EuclideanSpace ℝ ι`, equal to `1` on
`[-1/2, 1/2]ⁿ` and supported in `[-17/32, 17/32]ⁿ ⊆ (-9/16, 9/16)ⁿ`. -/
private def whitneyUnitBump (z : EuclideanSpace ℝ ι) : ℝ :=
  ∏ i : ι, whitneyBump1D (z i)

omit [Nonempty ι] in
private theorem contDiff_whitneyUnitBump :
    ContDiff ℝ (⊤ : ℕ∞) (whitneyUnitBump (ι := ι)) :=
  contDiff_prod fun i _ => whitneyBump1D.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

omit [Nonempty ι] in
private theorem whitneyUnitBump_nonneg (z : EuclideanSpace ℝ ι) : 0 ≤ whitneyUnitBump z :=
  Finset.prod_nonneg fun _ _ => whitneyBump1D.nonneg

omit [Nonempty ι] in
private theorem whitneyUnitBump_eq_one {z : EuclideanSpace ℝ ι} (hz : ∀ i, |z i| ≤ 2⁻¹) :
    whitneyUnitBump z = 1 :=
  Finset.prod_eq_one fun i _ =>
    whitneyBump1D.one_of_mem_closedBall (by simpa [whitneyBump1D, Real.dist_eq] using hz i)

omit [Nonempty ι] in
private theorem whitneyUnitBump_eq_zero_of_exists_gt {z : EuclideanSpace ℝ ι}
    {i : ι} (hi : 17 / 32 ≤ |z i|) : whitneyUnitBump z = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  exact Function.notMem_support.1 fun h => by
    rw [whitneyBump1D.support_eq] at h
    simp only [whitneyBump1D, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at h
    linarith

omit [Nonempty ι] in
private theorem tsupport_whitneyUnitBump_subset :
    tsupport (whitneyUnitBump (ι := ι)) ⊆ {z | ∀ i, |z i| ≤ 17 / 32} := by
  have hcl : IsClosed {z : EuclideanSpace ℝ ι | ∀ i, |z i| ≤ 17 / 32} := by
    have heq : {z : EuclideanSpace ℝ ι | ∀ i, |z i| ≤ 17 / 32} =
        ⋂ i : ι, {z : EuclideanSpace ℝ ι | |z i| ≤ 17 / 32} := by ext z; simp
    rw [heq]
    exact isClosed_iInter fun i =>
      isClosed_le (continuous_abs.comp (EuclideanSpace.proj i).continuous) continuous_const
  refine closure_minimal (fun z hz i => ?_) hcl
  by_contra hgt
  exact hz (whitneyUnitBump_eq_zero_of_exists_gt (le_of_not_ge hgt))

omit [Nonempty ι] in
private theorem exists_norm_iteratedFDeriv_whitneyUnitBump_le (d : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : EuclideanSpace ℝ ι, ‖iteratedFDeriv ℝ d whitneyUnitBump z‖ ≤ M := by
  have hcomp : IsCompact (tsupport (whitneyUnitBump (ι := ι))) := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) ?_
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ ι))
      (r := (17 / 32 : ℝ) * √(Fintype.card ι))).subset fun z hz => ?_
    have hzi := tsupport_whitneyUnitBump_subset hz
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    calc √(∑ i : ι, ‖z i‖ ^ 2)
        ≤ √(∑ _i : ι, (17 / 32 : ℝ) ^ 2) := Real.sqrt_le_sqrt <| Finset.sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hzi i) 2
      _ = √((Fintype.card ι : ℝ) * (17 / 32 : ℝ) ^ 2) := by simp
      _ = (17 / 32 : ℝ) * √(Fintype.card ι) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by norm_num)]; ring
  have hcont : Continuous (fun z : EuclideanSpace ℝ ι => ‖iteratedFDeriv ℝ d whitneyUnitBump z‖) :=
    (contDiff_whitneyUnitBump.continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun z => ?_⟩
  by_cases hz : z ∈ tsupport (whitneyUnitBump (ι := ι))
  · have := hM z hz
    rw [Real.norm_of_nonneg (norm_nonneg _)] at this
    exact this.trans (le_max_left _ _)
  · have hev : whitneyUnitBump =ᶠ[nhds z] (0 : EuclideanSpace ℝ ι → ℝ) :=
      Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hz) fun y hy =>
        image_eq_zero_of_notMem_tsupport hy
    rw [(hev.iteratedFDeriv ℝ d).self_of_nhds]
    have hz0 : iteratedFDeriv ℝ d (0 : EuclideanSpace ℝ ι → ℝ) z = 0 := by cases d <;> simp
    rw [hz0, norm_zero]
    exact le_max_right _ _

/-- The unnormalized smooth bump adapted to the dyadic cube `Q(k, m)`, equal to `1` on `Q(k, m)`
and supported inside `expandedDyadicCube (9 / 8) k m`. -/
private def whitneyRawBump (k : ℤ) (m : ι → ℤ) (x : EuclideanSpace ℝ ι) : ℝ :=
  whitneyUnitBump (((2 : ℝ) ^ k)⁻¹ • (x - dyadicCubeCentre k m))

omit [Nonempty ι] in
/-- `whitneyRawBump k m` is smooth. -/
private theorem contDiff_whitneyRawBump (k : ℤ) (m : ι → ℤ) :
    ContDiff ℝ (⊤ : ℕ∞) (whitneyRawBump k m) :=
  contDiff_whitneyUnitBump.comp ((contDiff_id.sub contDiff_const).const_smul _)

omit [Nonempty ι] in
/-- `whitneyRawBump k m` is nonnegative. -/
private theorem whitneyRawBump_nonneg (k : ℤ) (m : ι → ℤ) (x : EuclideanSpace ℝ ι) :
    0 ≤ whitneyRawBump k m x :=
  whitneyUnitBump_nonneg _

omit [Nonempty ι] in
/-- `whitneyRawBump k m` equals `1` on `euclideanDyadicCube k m`. -/
private theorem whitneyRawBump_eq_one_of_mem {k : ℤ} {m : ι → ℤ} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ euclideanDyadicCube k m) : whitneyRawBump k m x = 1 := by
  refine whitneyUnitBump_eq_one fun i => ?_
  rw [mem_euclideanDyadicCube, dyadicCube_eq_pi] at hx
  have ⟨hlo, hhi⟩ := hx i (mem_univ i)
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, dyadicCubeCentre_apply, abs_mul,
    abs_of_pos (inv_pos.2 h2)]
  rw [inv_mul_le_iff₀ h2, abs_le]
  constructor <;> linarith

omit [Nonempty ι] in
/-- The topological support of `whitneyRawBump k m` is contained in
`expandedDyadicCube (9 / 8) k m`. -/
private theorem tsupport_whitneyRawBump_subset (k : ℤ) (m : ι → ℤ) :
    tsupport (whitneyRawBump k m) ⊆ expandedDyadicCube (9 / 8) k m := by
  have hcl : IsClosed {x : EuclideanSpace ℝ ι | ∀ i, |x i - dyadicCubeCentre k m i| ≤
      (17 / 32 : ℝ) * 2 ^ k} := by
    have heq : {x : EuclideanSpace ℝ ι | ∀ i, |x i - dyadicCubeCentre k m i| ≤
        (17 / 32 : ℝ) * 2 ^ k} =
        ⋂ i : ι, {x : EuclideanSpace ℝ ι | |x i - dyadicCubeCentre k m i| ≤
          (17 / 32 : ℝ) * 2 ^ k} := by ext x; simp
    rw [heq]
    exact isClosed_iInter fun i =>
      isClosed_le (continuous_abs.comp ((EuclideanSpace.proj i).continuous.sub continuous_const))
        continuous_const
  have hsub : tsupport (whitneyRawBump k m) ⊆
      {x : EuclideanSpace ℝ ι | ∀ i, |x i - dyadicCubeCentre k m i| ≤ (17 / 32 : ℝ) * 2 ^ k} := by
    refine closure_minimal (fun x hx i => ?_) hcl
    by_contra hgt
    have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
    refine hx (whitneyUnitBump_eq_zero_of_exists_gt (i := i) ?_)
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 h2)]
    rw [le_inv_mul_iff₀ h2]
    linarith
  intro x hx i
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  have := hsub hx i
  linarith

omit [Nonempty ι] in
/-- Derivative scaling for `whitneyRawBump k m`. -/
private theorem norm_iteratedFDeriv_whitneyRawBump (d : ℕ) (k : ℤ) (m : ι → ℤ)
    (x : EuclideanSpace ℝ ι) :
    ‖iteratedFDeriv ℝ d (whitneyRawBump k m) x‖ =
      ((2 : ℝ) ^ k)⁻¹ ^ d *
        ‖iteratedFDeriv ℝ d whitneyUnitBump (((2 : ℝ) ^ k)⁻¹ • (x - dyadicCubeCentre k m))‖ := by
  have h2 : (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ := inv_pos.2 (zpow_pos two_pos k)
  have hsub : iteratedFDeriv ℝ d (whitneyRawBump k m) x =
      iteratedFDeriv ℝ d (fun z => whitneyUnitBump (((2 : ℝ) ^ k)⁻¹ • z))
        (x - dyadicCubeCentre k m) :=
    iteratedFDeriv_comp_sub (f := fun z => whitneyUnitBump (((2 : ℝ) ^ k)⁻¹ • z))
      d (dyadicCubeCentre k m) x
  rw [hsub,
    iteratedFDeriv_comp_const_smul (a := ((2 : ℝ) ^ k)⁻¹)
      (contDiff_whitneyUnitBump.of_le (by simp))]
  simp only [norm_smul, Real.norm_of_nonneg (pow_nonneg h2.le d)]

/-- The sum of all unnormalized Whitney bumps for `O`. -/
def whitneyBumpSum (O : Set (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑' q : {p : ℤ × (ι → ℤ) // IsWhitneyCube O p.1 p.2}, whitneyRawBump q.val.1 q.val.2 x

/-- The **Whitney smooth partition of unity** for `O`, normalized by `whitneyBumpSum O`. -/
def whitneyPartitionOfUnity (O : Set (EuclideanSpace ℝ ι))
    (q : {p : ℤ × (ι → ℤ) // IsWhitneyCube O p.1 p.2}) (x : EuclideanSpace ℝ ι) : ℝ :=
  whitneyRawBump q.val.1 q.val.2 x / whitneyBumpSum O x

/-- On the expanded cube `expandedDyadicCube (9 / 8) k₀ m₀`, `whitneyBumpSum O` equals a finite
sum over the Whitney cubes whose `(9 / 8)`-expansions meet `expandedDyadicCube (9 / 8) k₀ m₀`. -/
private theorem whitneyBumpSum_eq_sum_inter {O : Set (EuclideanSpace ℝ ι)} {k₀ : ℤ} {m₀ : ι → ℤ}
    (hq₀ : IsWhitneyCube O k₀ m₀) :
    ∃ s : Finset {p : ℤ × (ι → ℤ) // IsWhitneyCube O p.1 p.2},
      ⟨(k₀, m₀), hq₀⟩ ∈ s ∧
      s.card ≤ 5 * 6 ^ Fintype.card ι ∧
      (∀ q ∈ s, |q.val.1 - k₀| ≤ 2) ∧
      (∀ x ∈ expandedDyadicCube (9 / 8) k₀ m₀,
        ∀ q ∉ s, whitneyRawBump q.val.1 q.val.2 x = 0) ∧
      ∀ x ∈ expandedDyadicCube (9 / 8) k₀ m₀,
        whitneyBumpSum O x = ∑ q ∈ s, whitneyRawBump q.val.1 q.val.2 x := by
  classical
  have hfin : {q : {p : ℤ × (ι → ℤ) // IsWhitneyCube O p.1 p.2} |
      (expandedDyadicCube (9 / 8) q.val.1 q.val.2 ∩
        expandedDyadicCube (9 / 8) k₀ m₀).Nonempty}.Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    refine hq₀.finite_expanded_inter.subset ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q.property, hq⟩
  have hzero : ∀ x ∈ expandedDyadicCube (9 / 8) k₀ m₀,
      ∀ q ∉ hfin.toFinset, whitneyRawBump q.val.1 q.val.2 x = 0 := by
    intro x hx q hq
    rw [Set.Finite.mem_toFinset] at hq
    by_contra hne
    exact hq ⟨x, tsupport_whitneyRawBump_subset q.val.1 q.val.2 (subset_tsupport _ hne), hx⟩
  refine ⟨hfin.toFinset, ?_, ?_, ?_, hzero, fun x hx => tsum_eq_sum (hzero x hx)⟩
  · rw [Set.Finite.mem_toFinset]
    exact ⟨dyadicCubeCentre k₀ m₀,
      euclideanDyadicCube_subset_expandedDyadicCube (by norm_num) k₀ m₀
        (dyadicCubeCentre_mem_euclideanDyadicCube k₀ m₀),
      euclideanDyadicCube_subset_expandedDyadicCube (by norm_num) k₀ m₀
        (dyadicCubeCentre_mem_euclideanDyadicCube k₀ m₀)⟩
  · let S : Set {p : ℤ × (ι → ℤ) // IsWhitneyCube O p.1 p.2} := hfin.toFinset
    have hcard : S.ncard ≤ 5 * 6 ^ Fintype.card ι := by
      rw [← Set.ncard_image_of_injective S Subtype.val_injective]
      refine (Set.ncard_le_ncard ?_ hq₀.finite_expanded_inter).trans hq₀.ncard_expanded_inter_le
      rintro _ ⟨q, hq, rfl⟩
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hq
      exact ⟨q.property, hq⟩
    rwa [Set.ncard_coe_finset] at hcard
  · intro q hq
    rw [Set.Finite.mem_toFinset] at hq
    exact q.property.abs_sub_le_two_of_expanded_inter hq₀ hq

/-- For any `x ∈ O` in a proper open set `O`, `1 ≤ whitneyBumpSum O x`. -/
theorem one_le_whitneyBumpSum {O : Set (EuclideanSpace ℝ ι)} (hO : IsOpen O) (hOc : Oᶜ.Nonempty)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ O) : 1 ≤ whitneyBumpSum O x := by
  have hcov := biUnion_isWhitneyCube_eq hO hOc
  rw [← hcov, mem_iUnion] at hx
  obtain ⟨⟨k₀, m₀⟩, hx⟩ := hx
  rw [mem_iUnion] at hx
  obtain ⟨hq₀, hxm₀⟩ := hx
  obtain ⟨s, hmem, _, _, _, hsum⟩ := whitneyBumpSum_eq_sum_inter hq₀
  have hxexp := euclideanDyadicCube_subset_expandedDyadicCube (c := 9 / 8) (by norm_num) k₀ m₀ hxm₀
  rw [hsum x hxexp]
  calc (1 : ℝ) = whitneyRawBump k₀ m₀ x := (whitneyRawBump_eq_one_of_mem hxm₀).symm
    _ ≤ ∑ q ∈ s, whitneyRawBump q.val.1 q.val.2 x :=
        Finset.single_le_sum (fun q _ => whitneyRawBump_nonneg q.val.1 q.val.2 x) hmem

omit [Nonempty ι] in
/-- Each function in the Whitney partition of unity is nonnegative. -/
theorem whitneyPartitionOfUnity_nonneg (O : Set (EuclideanSpace ℝ ι))
    (q : {p : ℤ × (ι → ℤ) // IsWhitneyCube O p.1 p.2}) (x : EuclideanSpace ℝ ι) :
    0 ≤ whitneyPartitionOfUnity O q x :=
  div_nonneg (whitneyRawBump_nonneg q.val.1 q.val.2 x)
    (tsum_nonneg fun r => whitneyRawBump_nonneg r.val.1 r.val.2 x)

omit [Nonempty ι] in
/-- The topological support of `whitneyPartitionOfUnity O q` is contained in
`expandedDyadicCube (9 / 8) q.val.1 q.val.2`. -/
theorem tsupport_whitneyPartitionOfUnity_subset (O : Set (EuclideanSpace ℝ ι))
    (q : {p : ℤ × (ι → ℤ) // IsWhitneyCube O p.1 p.2}) :
    tsupport (whitneyPartitionOfUnity O q) ⊆ expandedDyadicCube (9 / 8) q.val.1 q.val.2 := by
  refine (closure_mono fun x hx => ?_).trans (tsupport_whitneyRawBump_subset q.val.1 q.val.2)
  intro hzero
  exact hx (by simp [whitneyPartitionOfUnity, hzero])

/-- Outside `O`, every function in the Whitney partition of unity vanishes. -/
theorem whitneyPartitionOfUnity_eq_zero_of_notMem {O : Set (EuclideanSpace ℝ ι)}
    (q : {p : ℤ × (ι → ℤ) // IsWhitneyCube O p.1 p.2}) {x : EuclideanSpace ℝ ι} (hx : x ∉ O) :
    whitneyPartitionOfUnity O q x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem =>
    hx (q.property.expanded_subset (tsupport_whitneyPartitionOfUnity_subset O q hmem))

/-- **Partition of unity property.** For every `x ∈ O`, the Whitney partition of unity sums to
`1` at `x`. -/
theorem hasSum_whitneyPartitionOfUnity {O : Set (EuclideanSpace ℝ ι)} (hO : IsOpen O)
    (hOc : Oᶜ.Nonempty) {x : EuclideanSpace ℝ ι} (hx : x ∈ O) :
    HasSum (fun q : {p : ℤ × (ι → ℤ) // IsWhitneyCube O p.1 p.2} =>
      whitneyPartitionOfUnity O q x) 1 := by
  have hcov := biUnion_isWhitneyCube_eq hO hOc
  rw [← hcov, mem_iUnion] at hx
  obtain ⟨⟨k₀, m₀⟩, hx⟩ := hx
  rw [mem_iUnion] at hx
  obtain ⟨hq₀, hxm₀⟩ := hx
  obtain ⟨s, _, _, _, hzero, hsum⟩ := whitneyBumpSum_eq_sum_inter hq₀
  have hxexp := euclideanDyadicCube_subset_expandedDyadicCube (c := 9 / 8) (by norm_num) k₀ m₀ hxm₀
  have hSpos : (0 : ℝ) < whitneyBumpSum O x :=
    lt_of_lt_of_le zero_lt_one (one_le_whitneyBumpSum hO hOc (hq₀.subset hxm₀))
  have hsum1 : ∑ q ∈ s, whitneyPartitionOfUnity O q x = 1 := by
    simp only [whitneyPartitionOfUnity, ← Finset.sum_div, ← hsum x hxexp, div_self hSpos.ne']
  rw [← hsum1]
  exact hasSum_sum_of_ne_finset_zero fun q hq => by
    simp [whitneyPartitionOfUnity, hzero x hxexp q hq]

/-- `whitneyBumpSum O` is smooth on the expanded cube `expandedDyadicCube (9 / 8) k₀ m₀`. -/
private theorem contDiffOn_whitneyBumpSum {O : Set (EuclideanSpace ℝ ι)} {k₀ : ℤ} {m₀ : ι → ℤ}
    (hq₀ : IsWhitneyCube O k₀ m₀) :
    ContDiffOn ℝ (⊤ : ℕ∞) (whitneyBumpSum O) (expandedDyadicCube (9 / 8) k₀ m₀) := by
  obtain ⟨s, _, _, _, _, hsum⟩ := whitneyBumpSum_eq_sum_inter hq₀
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun y => ∑ q ∈ s, whitneyRawBump q.val.1 q.val.2 y) :=
    ContDiff.sum fun q _ => contDiff_whitneyRawBump q.val.1 q.val.2
  exact hcd.contDiffOn.congr fun x hx => hsum x hx

/-- Every function in the Whitney partition of unity is smooth on all of `EuclideanSpace ℝ ι`. -/
theorem contDiff_whitneyPartitionOfUnity {O : Set (EuclideanSpace ℝ ι)} (hO : IsOpen O)
    (hOc : Oᶜ.Nonempty) (q : {p : ℤ × (ι → ℤ) // IsWhitneyCube O p.1 p.2}) :
    ContDiff ℝ (⊤ : ℕ∞) (whitneyPartitionOfUnity O q) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ expandedDyadicCube (9 / 8) q.val.1 q.val.2
  · have hopen := isOpen_expandedDyadicCube (9 / 8) q.val.1 q.val.2
    have hS : ContDiffAt ℝ (⊤ : ℕ∞) (whitneyBumpSum O) x :=
      (contDiffOn_whitneyBumpSum q.property).contDiffAt (hopen.mem_nhds hx)
    have hne : whitneyBumpSum O x ≠ 0 :=
      (lt_of_lt_of_le zero_lt_one
        (one_le_whitneyBumpSum hO hOc (q.property.expanded_subset hx))).ne'
    exact (contDiff_whitneyRawBump q.val.1 q.val.2).contDiffAt.div hS hne
  · have hnot : x ∉ tsupport (whitneyPartitionOfUnity O q) :=
      fun h => hx (tsupport_whitneyPartitionOfUnity_subset O q h)
    have hev : whitneyPartitionOfUnity O q =ᶠ[nhds x] (0 : EuclideanSpace ℝ ι → ℝ) :=
      Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot) fun y hy =>
        image_eq_zero_of_notMem_tsupport hy
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Explicit formula for the `d`-th derivative of `t ↦ t⁻¹` on `(0, ∞)`. -/
private theorem iteratedDerivWithin_inv_Ioi (d : ℕ) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    iteratedDerivWithin d (fun s : ℝ => s⁻¹) (Ioi 0) t =
      (-1 : ℝ) ^ d * (d.factorial : ℝ) * t ^ (-(d + 1 : ℤ)) := by
  induction d generalizing t with
  | zero => simp
  | succ d ih =>
    rw [iteratedDerivWithin_succ]
    have heq : EqOn (iteratedDerivWithin d (fun s : ℝ => s⁻¹) (Ioi 0))
        (fun s : ℝ => (-1 : ℝ) ^ d * (d.factorial : ℝ) * s ^ (-(d + 1 : ℤ))) (Ioi 0) :=
      fun s hs => ih hs
    rw [derivWithin_congr heq (ih ht), derivWithin_of_isOpen isOpen_Ioi ht]
    have hderiv := (hasDerivAt_zpow (-(d + 1 : ℤ)) t (Or.inl ht.ne')).const_mul
      ((-1 : ℝ) ^ d * (d.factorial : ℝ))
    rw [hderiv.deriv]
    have hpow : (-(d + 1 : ℤ) - 1) = -((d + 1 : ℕ) + 1 : ℤ) := by omega
    rw [hpow, Nat.factorial_succ, pow_succ]
    push_cast
    ring

/-- For `t ≥ 1`, `‖iteratedFDerivWithin ℝ d (·⁻¹) (Ioi 0) t‖ ≤ d!`. -/
private theorem norm_iteratedFDerivWithin_inv_Ioi_le (d : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    ‖iteratedFDerivWithin ℝ d (fun s : ℝ => s⁻¹) (Ioi (0 : ℝ)) t‖ ≤ (d.factorial : ℝ) := by
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_inv_Ioi d (lt_of_lt_of_le zero_lt_one ht),
    Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos (zpow_pos (lt_of_lt_of_le zero_lt_one ht) _)]
  have hzle : t ^ (-(d + 1 : ℤ)) ≤ 1 :=
    (zpow_le_zpow_right₀ ht (by omega : -(d + 1 : ℤ) ≤ 0)).trans_eq (zpow_zero t)
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) hzle

omit [Nonempty ι] in
/-- Iterated Fréchet derivative of a finite sum of `whitneyRawBump`s. -/
private theorem iteratedFDeriv_sum_whitneyRawBump {O : Set (EuclideanSpace ℝ ι)}
    (t : Finset {p : ℤ × (ι → ℤ) // IsWhitneyCube O p.1 p.2}) (j : ℕ) (x : EuclideanSpace ℝ ι) :
    iteratedFDeriv ℝ j (fun y => ∑ r ∈ t, whitneyRawBump r.val.1 r.val.2 y) x =
      ∑ r ∈ t, iteratedFDeriv ℝ j (whitneyRawBump r.val.1 r.val.2) x := by
  classical
  induction t using Finset.induction with
  | empty => cases j <;> simp
  | @insert a t ha ih =>
    have hfn : (fun y => ∑ r ∈ insert a t, whitneyRawBump r.val.1 r.val.2 y) =
        whitneyRawBump a.val.1 a.val.2 + fun y => ∑ r ∈ t, whitneyRawBump r.val.1 r.val.2 y := by
      ext y; exact Finset.sum_insert ha
    have hcd_t : ContDiff ℝ (⊤ : ℕ∞) (fun y => ∑ r ∈ t, whitneyRawBump r.val.1 r.val.2 y) :=
      ContDiff.sum fun r _ => contDiff_whitneyRawBump r.val.1 r.val.2
    rw [hfn, iteratedFDeriv_add_apply
      ((contDiff_whitneyRawBump a.val.1 a.val.2).of_le (by simp)).contDiffAt
      (hcd_t.of_le (by simp)).contDiffAt, ih, Finset.sum_insert ha]

/-- Derivative bound for `whitneyBumpSum O` on `expandedDyadicCube (9 / 8) k m`. -/
private theorem norm_iteratedFDerivWithin_whitneyBumpSum_le
    {M : ℕ → ℝ} (hM0 : ∀ d, 0 ≤ M d)
    (hM : ∀ d z, ‖iteratedFDeriv ℝ d (whitneyUnitBump (ι := ι)) z‖ ≤ M d)
    {O : Set (EuclideanSpace ℝ ι)} {k : ℤ} {m : ι → ℤ} (hq : IsWhitneyCube O k m)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ expandedDyadicCube (9 / 8) k m) (j : ℕ) :
    ‖iteratedFDerivWithin ℝ j (whitneyBumpSum O) (expandedDyadicCube (9 / 8) k m) x‖ ≤
      (5 * 6 ^ Fintype.card ι : ℝ) * 4 ^ j * M j * ((2 : ℝ) ^ k)⁻¹ ^ j := by
  set U := expandedDyadicCube (9 / 8) k m
  have hUopen : IsOpen U := isOpen_expandedDyadicCube (9 / 8) k m
  obtain ⟨s, _, hscard, hsk, _, hsum⟩ := whitneyBumpSum_eq_sum_inter hq
  have hev : whitneyBumpSum O =ᶠ[nhds x] fun y =>
      ∑ r ∈ s, whitneyRawBump r.val.1 r.val.2 y :=
    Filter.eventually_of_mem (hUopen.mem_nhds hx) fun y hy => hsum y hy
  rw [iteratedFDerivWithin_of_isOpen j hUopen hx, (hev.iteratedFDeriv ℝ j).self_of_nhds,
    iteratedFDeriv_sum_whitneyRawBump s j x]
  -- Each overlapping cube has `k' ≥ k - 2`, so `(2 ^ k')⁻¹ ≤ 4 * (2 ^ k)⁻¹`.
  have hterm : ∀ r ∈ s,
      ‖iteratedFDeriv ℝ j (whitneyRawBump r.val.1 r.val.2) x‖ ≤
        4 ^ j * M j * ((2 : ℝ) ^ k)⁻¹ ^ j := by
    intro r hr
    rw [norm_iteratedFDeriv_whitneyRawBump]
    have hdiff := (abs_le.1 (hsk r hr)).1
    have hpow_le : ((2 : ℝ) ^ r.val.1)⁻¹ ≤ 4 * ((2 : ℝ) ^ k)⁻¹ := by
      have hk_le : (2 : ℝ) ^ k ≤ 4 * (2 : ℝ) ^ r.val.1 := by
        have h1 : (2 : ℝ) ^ (k - r.val.1) ≤ 4 :=
          (zpow_le_zpow_right₀ one_le_two (by omega : k - r.val.1 ≤ 2)).trans_eq (by norm_num)
        have h2 := mul_le_mul_of_nonneg_right h1 (zpow_pos (two_pos : (0 : ℝ) < 2) r.val.1).le
        rwa [← zpow_add₀ two_ne_zero, sub_add_cancel] at h2
      rw [inv_le_iff_one_le_mul₀ (zpow_pos two_pos r.val.1), mul_assoc,
        inv_mul_eq_div, ← mul_div_assoc, one_le_div (zpow_pos two_pos k)]
      linarith
    have hpowj : ((2 : ℝ) ^ r.val.1)⁻¹ ^ j ≤ 4 ^ j * ((2 : ℝ) ^ k)⁻¹ ^ j := by
      simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hpow_le j
    calc ((2 : ℝ) ^ r.val.1)⁻¹ ^ j * ‖iteratedFDeriv ℝ j whitneyUnitBump _‖
        ≤ (4 ^ j * ((2 : ℝ) ^ k)⁻¹ ^ j) * M j :=
          mul_le_mul hpowj (hM j _) (norm_nonneg _) (by positivity)
      _ = 4 ^ j * M j * ((2 : ℝ) ^ k)⁻¹ ^ j := by ring
  have hcard_r : (s.card : ℝ) ≤ 5 * 6 ^ Fintype.card ι := by exact_mod_cast hscard
  have hnonneg : 0 ≤ (4 : ℝ) ^ j * M j * ((2 : ℝ) ^ k)⁻¹ ^ j := by have := hM0 j; positivity
  calc ‖∑ r ∈ s, iteratedFDeriv ℝ j (whitneyRawBump r.val.1 r.val.2) x‖
      ≤ ∑ r ∈ s, ‖iteratedFDeriv ℝ j (whitneyRawBump r.val.1 r.val.2) x‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ s, (4 ^ j * M j * ((2 : ℝ) ^ k)⁻¹ ^ j) := Finset.sum_le_sum hterm
    _ = (s.card : ℝ) * (4 ^ j * M j * ((2 : ℝ) ^ k)⁻¹ ^ j) := by simp
    _ ≤ (5 * 6 ^ Fintype.card ι : ℝ) * (4 ^ j * M j * ((2 : ℝ) ^ k)⁻¹ ^ j) :=
        mul_le_mul_of_nonneg_right hcard_r hnonneg
    _ = (5 * 6 ^ Fintype.card ι : ℝ) * 4 ^ j * M j * ((2 : ℝ) ^ k)⁻¹ ^ j := by ring

/-- Derivative bound for `(whitneyBumpSum O)⁻¹` on `expandedDyadicCube (9 / 8) k m` via
Faà di Bruno (`norm_iteratedFDerivWithin_comp_le`). -/
private theorem norm_iteratedFDerivWithin_inv_whitneyBumpSum_le
    {M : ℕ → ℝ} (hM0 : ∀ d, 0 ≤ M d)
    (hM : ∀ d z, ‖iteratedFDeriv ℝ d (whitneyUnitBump (ι := ι)) z‖ ≤ M d)
    {O : Set (EuclideanSpace ℝ ι)} (hO : IsOpen O) (hOc : Oᶜ.Nonempty)
    {k : ℤ} {m : ι → ℤ} (hq : IsWhitneyCube O k m)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ expandedDyadicCube (9 / 8) k m) {j d : ℕ} (hjd : j ≤ d) :
    ‖iteratedFDerivWithin ℝ j (fun y => (whitneyBumpSum O y)⁻¹)
        (expandedDyadicCube (9 / 8) k m) x‖ ≤
      (j.factorial : ℝ) * (d.factorial : ℝ) *
        (max 1 (∑ r ∈ Finset.range (d + 1), (5 * 6 ^ Fintype.card ι : ℝ) * 4 ^ r * M r) *
          ((2 : ℝ) ^ k)⁻¹) ^ j := by
  set U := expandedDyadicCube (9 / 8) k m
  set K : ℝ := max 1 (∑ r ∈ Finset.range (d + 1), (5 * 6 ^ Fintype.card ι : ℝ) * 4 ^ r * M r)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hmaps : MapsTo (whitneyBumpSum O) U (Ioi (0 : ℝ)) := fun y hy =>
    lt_of_lt_of_le zero_lt_one (one_le_whitneyBumpSum hO hOc (hq.expanded_subset hy))
  have hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => s⁻¹) (Ioi (0 : ℝ)) :=
    contDiffOn_id.inv fun s hs => ne_of_gt hs
  refine norm_iteratedFDerivWithin_comp_le hinv_cd (contDiffOn_whitneyBumpSum hq)
    (by simp) isOpen_Ioi.uniqueDiffOn (isOpen_expandedDyadicCube (9 / 8) k m).uniqueDiffOn
    hmaps hx ?_ ?_
  · intro i hij
    refine (norm_iteratedFDerivWithin_inv_Ioi_le i
      (one_le_whitneyBumpSum hO hOc (hq.expanded_subset hx))).trans ?_
    exact_mod_cast Nat.factorial_le (hij.trans hjd)
  · intro i hi1 hij
    have h1 := norm_iteratedFDerivWithin_whitneyBumpSum_le hM0 hM hq hx i
    have h2 : (5 * 6 ^ Fintype.card ι : ℝ) * 4 ^ i * M i ≤ K :=
      (Finset.single_le_sum (f := fun r => (5 * 6 ^ Fintype.card ι : ℝ) * 4 ^ r * M r)
        (fun r _ => by have := hM0 r; positivity)
        (Finset.mem_range.2 (by omega))).trans (le_max_right _ _)
    have hKi : K ≤ K ^ i := by simpa using pow_le_pow_right₀ hK1 hi1
    rw [mul_pow]
    exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans hKi) (by positivity))

/-- **Derivative bounds for the Whitney partition of unity.** For every derivative order `d : ℕ`,
there exists a constant `C ≥ 0` depending only on `ι` and `d` (independent of the open set
`O` and the cube `q`) such that `‖D^d (φ_q) x‖ ≤ C * (2 ^ k)⁻¹ ^ d` for all `x`. -/
theorem exists_norm_iteratedFDeriv_whitneyPartitionOfUnity_le (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (O : Set (EuclideanSpace ℝ ι)), IsOpen O → Oᶜ.Nonempty →
        ∀ (q : {p : ℤ × (ι → ℤ) // IsWhitneyCube O p.1 p.2}) (x : EuclideanSpace ℝ ι),
          ‖iteratedFDeriv ℝ d (whitneyPartitionOfUnity O q) x‖ ≤ C * ((2 : ℝ) ^ q.val.1)⁻¹ ^ d := by
  choose M hM0 hM using exists_norm_iteratedFDeriv_whitneyUnitBump_le (ι := ι)
  set K : ℝ := max 1 (∑ r ∈ Finset.range (d + 1), (5 * 6 ^ Fintype.card ι : ℝ) * 4 ^ r * M r)
  have hK0 : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  have hC0 : 0 ≤ ∑ i ∈ Finset.range (d + 1),
      (d.choose i : ℝ) * M i * (((d - i).factorial : ℝ) * (d.factorial : ℝ) * K ^ (d - i)) :=
    Finset.sum_nonneg fun i _ => by have := hM0 i; positivity
  refine ⟨_, hC0, fun O hO hOc q x => ?_⟩
  set U := expandedDyadicCube (9 / 8) q.val.1 q.val.2
  by_cases hx : x ∈ U
  · -- Inside `U`, apply the Leibniz rule to `whitneyRawBump * (whitneyBumpSum O)⁻¹`.
    have hUopen : IsOpen U := isOpen_expandedDyadicCube (9 / 8) q.val.1 q.val.2
    have hdiv_eq : whitneyPartitionOfUnity O q =
        fun y => whitneyRawBump q.val.1 q.val.2 y * (whitneyBumpSum O y)⁻¹ := by
      ext y; exact div_eq_mul_inv _ _
    rw [hdiv_eq, ← iteratedFDerivWithin_of_isOpen d hUopen hx]
    refine (norm_iteratedFDerivWithin_mul_le (n := d)
      (contDiff_whitneyRawBump q.val.1 q.val.2).contDiffOn
      ((contDiffOn_id.inv (s := Ioi (0 : ℝ)) fun _ hs => ne_of_gt hs).comp
        (contDiffOn_whitneyBumpSum q.property) fun _ hy => lt_of_lt_of_le zero_lt_one
          (one_le_whitneyBumpSum hO hOc (q.property.expanded_subset hy)))
      hUopen.uniqueDiffOn hx (by simp)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hid : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hraw_i : ‖iteratedFDerivWithin ℝ i (whitneyRawBump q.val.1 q.val.2) U x‖ ≤
        M i * ((2 : ℝ) ^ q.val.1)⁻¹ ^ i := by
      rw [iteratedFDerivWithin_of_isOpen i hUopen hx, norm_iteratedFDeriv_whitneyRawBump, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM i _) (by positivity)
    have hinv_i := norm_iteratedFDerivWithin_inv_whitneyBumpSum_le hM0 hM hO hOc q.property hx
      (Nat.sub_le d i)
    rw [mul_pow] at hinv_i
    calc (d.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (whitneyRawBump q.val.1 q.val.2) U x‖ *
          ‖iteratedFDerivWithin ℝ (d - i) (fun y => (whitneyBumpSum O y)⁻¹) U x‖
        ≤ (d.choose i : ℝ) * (M i * ((2 : ℝ) ^ q.val.1)⁻¹ ^ i) *
          (((d - i).factorial : ℝ) * (d.factorial : ℝ) *
            (K ^ (d - i) * ((2 : ℝ) ^ q.val.1)⁻¹ ^ (d - i))) := by have := hM0 i; gcongr
      _ = (d.choose i : ℝ) * M i * (((d - i).factorial : ℝ) * (d.factorial : ℝ) * K ^ (d - i)) *
            (((2 : ℝ) ^ q.val.1)⁻¹ ^ i * ((2 : ℝ) ^ q.val.1)⁻¹ ^ (d - i)) := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hid]
  · -- Outside `U`, `whitneyPartitionOfUnity O q` vanishes on a neighborhood of `x`.
    have hev : whitneyPartitionOfUnity O q =ᶠ[nhds x] (0 : EuclideanSpace ℝ ι → ℝ) :=
      Filter.eventually_of_mem
        ((isClosed_tsupport _).isOpen_compl.mem_nhds fun h =>
          hx (tsupport_whitneyPartitionOfUnity_subset O q h))
        fun _ hy => image_eq_zero_of_notMem_tsupport hy
    have hzero : iteratedFDeriv ℝ d (0 : EuclideanSpace ℝ ι → ℝ) x = 0 := by cases d <;> simp
    rw [(hev.iteratedFDeriv ℝ d).self_of_nhds, hzero, norm_zero]
    positivity

end PartitionOfUnity

end WhitneyNonempty

end TauCeti
