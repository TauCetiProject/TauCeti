/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Perfect
import TauCeti.Algebra.Order.BigOperators.Sum.Range.Shift
import TauCeti.Geometry.Lie.Subgroup.Torus
import TauCeti.Geometry.Manifold.GroupAction.FixedPointsBettiNumber
import TauCeti.Geometry.Manifold.Morse.Bott.CriticalSet

/-!
# Moment map components are perfect over the rational numbers

Let a compact Lie group `G` act smoothly by symplectomorphisms on a compact manifold `M` with a
nondegenerate two-form `σ` and moment map `μ`. The component `μ^ξ = ⟨μ, ξ⟩` is a Morse–Bott
function (`TauCeti.SmoothTwoForm.IsMomentMap.isMorseBott`), whose critical set is the fixed locus
`M^{T_ξ}` of the torus `T_ξ`, the closure of `{exp (t ξ) | t ∈ ℝ}`
(`TauCeti.SmoothTwoForm.IsMomentMap.criticalPoints_eq_fixedPoints`). This file proves the theorem of
Frankel, Atiyah–Bott and Kirwan that `μ^ξ` is **perfect** over every field `K` of characteristic
zero, such as `ℚ`: for the critical submanifolds `S a` of `μ^ξ`, of index `λ_a`,

`bₙ(M; K) = ∑ₐ b_{n - λ_a}(S a; K)`

in every degree `n` (`TauCeti.SmoothTwoForm.IsMomentMap.bettiNumber_eq_sum_of_charZero`). Nothing is
assumed on the topology of the critical submanifolds. When their odd Betti numbers vanish, the
formula follows from the parity of the indices alone, over every field
(`TauCeti.SmoothTwoForm.IsMomentMap.bettiNumber_eq_sum`); that argument does not apply to a
critical submanifold with odd cohomology, such as a surface of positive genus.

The proof plays two inequalities against each other.

* The negative normal bundles of the critical submanifolds are oriented by an invariant almost
  complex structure, so the Morse–Bott inequalities hold
  (`TauCeti.IsMorseBottFamily.bettiNumber_le_sum_of_orientation`), and they show that the total
  Betti number of `M` is at most that of the critical set.
* Borel's inequality for the action of the torus `T_ξ` shows that the total Betti number of its
  fixed locus is at most that of `M` (`TauCeti.sum_bettiNumber_fixedPoints_le`).

So the totals agree, and every Morse–Bott inequality is an equality
(`TauCeti.IsMorseBottFamily.bettiNumber_eq_sum_of_orientation_of_sum_le`). The equality of the
totals,

`∑ⱼ bⱼ(M; K) = ∑ⱼ bⱼ(M^T; K)`,

is recorded for `T = T_ξ` and for a torus `T = G` acting on `M`. Over fields of characteristic zero
it extends to fixed points that are not isolated the count
`TauCeti.SmoothTwoForm.IsMomentMap.sum_bettiNumber_eq_ncard_fixedPoints` of isolated fixed points,
which holds over every division ring.

Closedness of `σ` and equivariance of `μ` are not used.

## Main results

* `TauCeti.SmoothTwoForm.IsMomentMap.bettiNumber_eq_sum_of_charZero`: `μ^ξ` is perfect over every
  field of characteristic zero.
* `TauCeti.SmoothTwoForm.IsMomentMap.sum_bettiNumber_eq_sum_bettiNumber_fixedPoints`: for a torus
  action with a moment map, the total Betti numbers of `M` and of the fixed locus agree. The same
  for the torus `T_ξ` of a compact Lie group is
  `sum_bettiNumber_eq_sum_bettiNumber_fixedPoints_closedOneParameterSubgroup`, in the namespace
  `TauCeti.SmoothTwoForm.IsMomentMap`.

## References

* T. Frankel, *Fixed points and torsion on Kähler manifolds*, Annals of Mathematics 70 (1959), 1–8.
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28.
* F. C. Kirwan, *Cohomology of quotients in symplectic and algebraic geometry*, Mathematical Notes
  31, Princeton University Press, 1984, § 5.
-/

public section

universe u

open Bundle Manifold Module Set
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

section Family

variable {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {ξ : GroupLieAlgebra I G}
  {ι : Type*} [Fintype ι] {F HF : ι → Type*} [∀ a, NormedAddCommGroup (F a)]
  [∀ a, NormedSpace ℝ (F a)] [∀ a, TopologicalSpace (HF a)]
  {J : ∀ a, ModelWithCorners ℝ (F a) (HF a)} {S : ι → Type u}
  [∀ a, TopologicalSpace (S a)] [∀ a, ChartedSpace (HF a) (S a)]
  {i : ∀ a, SmoothEmbedding (J a) I' ∞ (S a) M}
  (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)

include h hσ

/-- The critical set of `μ^ξ` is the fixed locus of the torus `T_ξ`. By Borel's inequality its
homology is finite-dimensional, with total Betti number at most that of `M`. -/
private theorem finite_and_sum_bettiNumber_criticalPoints_le (ξ : GroupLieAlgebra I G) (K : Type u)
    [Field K] [CharZero K] :
    (∀ j, Module.Finite K (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} K) j).obj
      (ModuleCat.of K K)).obj (TopCat.of (criticalPoints I' fun y ↦ μ y ξ)))) ∧
    ∀ N, ∑ j ∈ Finset.range N, bettiNumber K (criticalPoints I' fun y ↦ μ y ξ) j ≤
      ∑ j ∈ Finset.range (finrank ℝ E' + 1), bettiNumber K M j := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := I.t2Space_of_lieGroup ∞ (G := G)
  rw [h.criticalPoints_eq_fixedPoints hσ ξ]
  -- The torus `T_ξ` is a Lie subgroup of `G`, so it acts smoothly on `M`.
  refine (Lie.isTorus_closedOneParameterSubgroup ξ).elim (I := I) fun d ↦ ?_
  intros
  have := d.contMDiffSMul (I'' := I') (M := M)
  let J := 𝓘(ℝ,
    (Lie.lieSubalgebraOfSubgroup (I := I) (Lie.closedOneParameterSubgroup ξ)).toSubmodule)
  exact ⟨finite_singularHomology_fixedPoints J _ I' M K,
    fun N ↦ sum_bettiNumber_fixedPoints_le J _ I' M K (Finset.range N)⟩

/-- The total Betti number of the pieces of a Morse–Bott family of `μ^ξ` is that of the critical
set, so it is at most that of `M`. -/
private theorem sum_sum_bettiNumber_le (hi : IsMorseBottFamily i fun y ↦ μ y ξ) (K : Type u)
    [Field K] [CharZero K] (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ a, bettiNumber K (S a) j ≤
      ∑ j ∈ Finset.range (finrank ℝ E' + 1), bettiNumber K M j := by
  obtain ⟨_, hle⟩ := h.finite_and_sum_bettiNumber_criticalPoints_le hσ ξ K
  simpa only [hi.bettiNumber_criticalPoints_eq_sum K] using hle N

variable [∀ a, (J a).Boundaryless] [∀ a, IsManifold (J a) ∞ (S a)]
  (hσG : ∀ (a : G) (x : M) (u v : TangentSpace I' x),
    σ.eval₂ (a • x) (mfderiv I' I' (a • ·) x u) (mfderiv I' I' (a • ·) x v) = σ.eval₂ x u v)

include hσG

/-- **Moment map components are perfect over fields of characteristic zero.** For a compact Lie
group acting smoothly by symplectomorphisms of a compact manifold, with moment map `μ`, let
`i a : S a → M` be a Morse–Bott family of a component `μ^ξ`, the piece `S a` having index `λ_a`, and
let `K` be a field of characteristic zero, such as `ℚ`. Then `bₙ(M; K) = ∑ b_{n - λ_a}(S a; K)`,
the sum running over the pieces of index at most `n`. The pieces may have cohomology in odd
degrees. -/
theorem bettiNumber_eq_sum_of_charZero (hi : IsMorseBottFamily i fun y ↦ μ y ξ) (K : Type u)
    [Field K] [CharZero K] (n : ℕ) :
    bettiNumber K M n = ∑ a with hi.index a ≤ n, bettiNumber K (S a) (n - hi.index a) := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := I.t2Space_of_lieGroup ∞ (G := G)
  have := hi.finiteDimensional_pieceModel
  -- The negative normal bundles of the pieces are complex, hence oriented.
  have hr (a : ι) (s : S a) := hi.manifoldMorseIndex_eq_index (by simp) a s
  choose g o using fun a ↦ h.exists_nonempty_negativeNormalBundleOrientation hσ hσG (by simp)
    (hi.isNondegenerateCriticalSubmanifold a) finrank_euclideanSpace_fin (hr a)
  exact hi.bettiNumber_eq_sum_of_orientation_of_sum_le (by simp) K
    (fun _ ↦ finrank_euclideanSpace_fin) g hr (fun a ↦ (o a).some)
    (h.sum_sum_bettiNumber_le hσ hi K) n

end Family

section Total

variable {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
  (hσG : ∀ (a : G) (x : M) (u v : TangentSpace I' x),
    σ.eval₂ (a • x) (mfderiv I' I' (a • ·) x u) (mfderiv I' I' (a • ·) x v) = σ.eval₂ x u v)
  (K : Type u) [Field K] [CharZero K]

include h hσ hσG

/-- **The total Betti numbers of a Hamiltonian manifold and of a fixed locus agree.** For a compact
Lie group acting smoothly by symplectomorphisms of a compact manifold `M` of dimension `d`, with a
moment map, let `T_ξ` be the closure of `{exp (t ξ) | t ∈ ℝ}`. Then over every field `K` of
characteristic zero `∑_{j ≤ d} bⱼ(M; K) = ∑_{j ≤ d} bⱼ(M^{T_ξ}; K)`. -/
theorem sum_bettiNumber_eq_sum_bettiNumber_fixedPoints_closedOneParameterSubgroup
    [T2Space G] [IsTopologicalGroup G] (ξ : GroupLieAlgebra I G) :
    ∑ j ∈ Finset.range (finrank ℝ E' + 1), bettiNumber K M j =
      ∑ j ∈ Finset.range (finrank ℝ E' + 1),
        bettiNumber K (MulAction.fixedPoints (Lie.closedOneParameterSubgroup ξ) M) j := by
  have : SecondCountableTopology H' := I'.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H' M
  obtain ⟨_, hle⟩ := h.finite_and_sum_bettiNumber_criticalPoints_le hσ ξ K
  rw [← h.criticalPoints_eq_fixedPoints hσ ξ]
  refine le_antisymm ?_ (hle _)
  obtain ⟨ι, L, S, _, i, _, -, hi⟩ := (h.isMorseBott hσ ξ).exists_isMorseBottFamily
  have := hi.finite
  have := Fintype.ofFinite ι
  -- By perfection, both totals are sums of Betti numbers of the pieces, those of `M` in degrees
  -- shifted by the indices.
  simp_rw [h.bettiNumber_eq_sum_of_charZero hσ hσG hi K, hi.bettiNumber_criticalPoints_eq_sum K]
  exact Finset.sum_range_sum_filter_tsub_le _ hi.index (fun a ↦ bettiNumber K (S a)) _

/-- **The total Betti number of a Hamiltonian torus manifold is that of its fixed locus.** For a
torus `G`, that is a compact connected abelian Lie group, acting smoothly by symplectomorphisms of a
compact manifold `M` of dimension `d`, with a moment map, and for every field `K` of characteristic
zero, `∑_{j ≤ d} bⱼ(M; K) = ∑_{j ≤ d} bⱼ(M^G; K)`. When the fixed points are isolated, the right
side is their number (`TauCeti.SmoothTwoForm.IsMomentMap.sum_bettiNumber_eq_ncard_fixedPoints`). -/
theorem sum_bettiNumber_eq_sum_bettiNumber_fixedPoints [IsMulCommutative G]
    [PreconnectedSpace G] :
    ∑ j ∈ Finset.range (finrank ℝ E' + 1), bettiNumber K M j =
      ∑ j ∈ Finset.range (finrank ℝ E' + 1), bettiNumber K (MulAction.fixedPoints G M) j := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := I.t2Space_of_lieGroup ∞ (G := G)
  obtain ⟨ξ, hξ⟩ := (Lie.dense_setOf_closedOneParameterSubgroup_eq_top I G).nonempty
  rw [h.sum_bettiNumber_eq_sum_bettiNumber_fixedPoints_closedOneParameterSubgroup hσ hσG K ξ,
    ← h.criticalPoints_eq_fixedPoints hσ, h.criticalPoints_eq_fixedPoints_of_eq_top hσ hξ]

end Total

end TauCeti.SmoothTwoForm.IsMomentMap
