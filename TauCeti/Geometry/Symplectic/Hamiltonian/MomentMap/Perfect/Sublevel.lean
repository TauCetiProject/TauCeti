/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Perfect.Rational
import TauCeti.Geometry.Manifold.Morse.Bott.Perfect

/-!
# The sublevels of a moment map component over the rational numbers

Let a compact Lie group `G` act smoothly by symplectomorphisms on a compact boundaryless manifold
`M` with a nondegenerate two-form `σ` and a moment map `μ`, and let `K` be a field of
characteristic zero, such as `ℚ`. The component `μ^ξ` is perfect over `K`
(`TauCeti.SmoothTwoForm.IsMomentMap.bettiNumber_eq_sum_of_charZero`). This file draws the
consequences for the sublevels `M^a = {μ^ξ ≤ a}` at a regular value `a`: restriction
`Hⁿ(M; K) → Hⁿ(M^a; K)` is surjective, and the Betti numbers of `M^a` are the contributions of the
critical submanifolds that it contains.

## Main results

All are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `surjective_singularCohomologyMap_sublevel_of_charZero`: restriction to a sublevel is surjective.
* `bettiNumber_sublevel_eq_sum_of_charZero`: the Betti numbers of a sublevel.

## References

* F. C. Kirwan, *Cohomology of quotients in symplectic and algebraic geometry*, Mathematical Notes
  31, Princeton University Press, 1984, §5.
-/

public section

universe u

open Manifold Module Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
  (hσG : ∀ (a : G) (x : M) (u v : TangentSpace I' x),
    σ.eval₂ (a • x) (mfderiv I' I' (a • ·) x u) (mfderiv I' I' (a • ·) x v) = σ.eval₂ x u v)
  (K : Type u) [Field K] [CharZero K] {ξ : GroupLieAlgebra I G}
  {a : ℝ} (ha : IsRegularValue I' 𝓘(ℝ) (fun y ↦ μ y ξ) a) (n : ℕ)

include h hσ hσG ha

section Family

variable {α : Type*} [Fintype α] {F HF : α → Type*} [∀ j, NormedAddCommGroup (F j)]
  [∀ j, NormedSpace ℝ (F j)] [∀ j, TopologicalSpace (HF j)]
  {J : ∀ j, ModelWithCorners ℝ (F j) (HF j)} {S : α → Type u}
  [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (HF j) (S j)]
  {i : ∀ j, SmoothEmbedding (J j) I' ∞ (S j) M}
  [∀ j, (J j).Boundaryless] [∀ j, IsManifold (J j) ∞ (S j)]

open scoped Classical in
/-- Over a field of characteristic zero the component `μ^ξ` is perfect, so at a regular value `a`
restriction to `{μ^ξ ≤ a}` is surjective on cohomology, and the Betti numbers of `{μ^ξ ≤ a}` are the
contributions of the pieces that it contains. -/
private theorem surjective_and_bettiNumber_sublevel (hi : IsMorseBottFamily i fun y ↦ μ y ξ) :
    Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
        (M := ModuleCat.of K K)
        (TopCat.ofHom (ContinuousMap.subtypeVal {x | μ x ξ ≤ a})) n) ∧
      bettiNumber K {x | μ x ξ ≤ a} n =
        ∑ j with (∀ x, μ (i j x) ξ ≤ a) ∧ hi.index j ≤ n,
          bettiNumber K (S j) (n - hi.index j) := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := I.t2Space_of_lieGroup ∞ (G := G)
  have := I'.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H' M
  have := hi.finiteDimensional_pieceModel
  -- The negative normal bundles of the pieces are complex, hence oriented.
  have hr (j : α) (s : S j) := hi.manifoldMorseIndex_eq_index (by simp) j s
  choose g o using fun j ↦ h.exists_nonempty_negativeNormalBundleOrientation hσ hσG (by simp)
    (hi.isNondegenerateCriticalSubmanifold j) finrank_euclideanSpace_fin (hr j)
  have hK := hi.exists_isThomClass_of_orientation (by simp) K
    (fun _ ↦ finrank_euclideanSpace_fin) g hr fun j ↦ (o j).some
  have hperf := (h.bettiNumber_eq_sum_of_charZero hσ hσG hi K n).ge
  exact ⟨hi.surjective_singularCohomologyMap_sublevel_of_isThomClass _ K _ hK ha hperf,
    hi.bettiNumber_sublevel_eq_sum_of_isThomClass _ K _ hK ha hperf⟩

open scoped Classical in
/-- **The Betti numbers of the sublevels of a moment map component.** Let a compact Lie group act
smoothly by symplectomorphisms of a compact manifold, with moment map `μ`, let `i j : S j → M` be a
Morse–Bott family of a component `μ^ξ`, the piece `S j` having index `λ_j`, and let `a` be a regular
value of `μ^ξ`. Over every field `K` of characteristic zero,
`bₙ({μ^ξ ≤ a}; K) = ∑ b_{n - λ_j}(S j; K)`, the sum running over the pieces in `{μ^ξ ≤ a}` of index
at most `n`. -/
theorem bettiNumber_sublevel_eq_sum_of_charZero (hi : IsMorseBottFamily i fun y ↦ μ y ξ) :
    bettiNumber K {x | μ x ξ ≤ a} n =
      ∑ j with (∀ x, μ (i j x) ξ ≤ a) ∧ hi.index j ≤ n, bettiNumber K (S j) (n - hi.index j) :=
  (h.surjective_and_bettiNumber_sublevel hσ hσG K ha n hi).2

end Family

/-- **Restriction to a sublevel of a moment map component is surjective.** Let a compact Lie group
act smoothly by symplectomorphisms of a compact manifold `M`, with moment map `μ`, and let `a` be a
regular value of a component `μ^ξ`. Over every field `K` of characteristic zero,
`Hⁿ(M; K) → Hⁿ({μ^ξ ≤ a}; K)` is surjective. -/
theorem surjective_singularCohomologyMap_sublevel_of_charZero :
    Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) (TopCat.ofHom (ContinuousMap.subtypeVal {x | μ x ξ ≤ a})) n) := by
  obtain ⟨α, L, S, _, i, _, -, hi⟩ := (h.isMorseBott hσ ξ).exists_isMorseBottFamily
  have := hi.finite
  have := Fintype.ofFinite α
  exact (h.surjective_and_bettiNumber_sublevel hσ hσG K ha n hi).1

end TauCeti.SmoothTwoForm.IsMomentMap
