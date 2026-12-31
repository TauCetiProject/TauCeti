/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EquivariantCohomology.Restriction
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.EquivariantFormality
public import TauCeti.GroupTheory.GroupAction.SubMulAction.Sublevel
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.Geometry.Manifold.Morse.BettiNumber
import TauCeti.Geometry.Manifold.Morse.Bott.Perfect
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.EquivariantFormality.Rational
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Perfect.Rational

/-!
# Rational equivariant perfection of moment map components

Let a compact Lie group `G` act smoothly by symplectomorphisms on a compact boundaryless manifold
`M` with a nondegenerate two-form `σ` and a moment map `μ`, and let the torus `T = (S¹)^ι` act on
`M` through a continuous homomorphism to `G`. Fix a component `f = μ^ξ` that is invariant under `T`,
and write `M^c = {f ≤ c}`. When `G` is a torus and `μ` is equivariant, every component qualifies
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.apply_smul_eq`). Let `K` be a field of characteristic
zero, such as `ℚ`, and write `H_T^*(X)` for the cohomology of the Borel construction `ET ×_T X` with
coefficients in `K`.

This file proves that `f` is **equivariantly perfect** over `K`: for a regular value `a` of `f` and
every `b ≥ a`, the equivariant Morse exact sequences

`0 → H_T^m(M^b, M^a) → H_T^m(M^b) → H_T^m(M^a) → 0`

are exact (`shortExact_singularCohomology_borelPair_sublevel`). In terms of dimensions, let the
family `i j : S j → M` exhibit `f` as a Morse–Bott function, the piece `S j` having index `λ_j`.
Then

`dim H_T^m(M) = ∑ⱼ dim H^{m - λ_j}(BT × S j)`,

and the same holds for `M^a`, with the pieces in `M^a`, and for `(M^b, M^a)` with `b` regular, with
the pieces on which `a < f ≤ b`. The fixed locus is arbitrary, and the pieces may have odd
cohomology.

The formula is stated with `BT × S j`, which is the Borel construction of `S j` for the trivial
action. If `{exp (t ξ) | t ∈ ℝ}` is dense in `G`, then the critical points of `f` are the fixed
points of `G`, and `T` acts trivially on the pieces. In general `T` may act nontrivially on them.

## The proof

Moment map components are perfect over `K` in ordinary cohomology, so `H^*(M) → H^*(M^a)` is
surjective (`TauCeti.Geometry.Manifold.Morse.Bott.Perfect`). Also `M` is equivariantly formal, so
`H_T^*(M) → H^*(M)` is surjective. Therefore every class of `M^a` extends to `ET ×_T M`, which makes
`H_T^*(M) → H_T^*(M^a)` surjective by the Leray–Hirsch theorem
(`TauCeti.AlgebraicTopology.EquivariantCohomology.Restriction`). This map factors through
`H_T^*(M^b)`, so the long exact sequence of the pair breaks up. No equivariant Thom class or Euler
class is used. Closedness of `σ` is not used either.

## Main results

All are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `surjective_singularCohomologyMap_sublevel_of_charZero`,
  `bettiNumber_sublevel_eq_sum_of_charZero`: the ordinary cohomology of the sublevels.
* `surjective_singularCohomologyMap_fiberInclusion_of_charZero`: `H_T^*(M) → H^*(M)` is surjective.
* `surjective_singularCohomologyMap_borelInclusion_sublevel`: `H_T^*(M) → H_T^*(M^a)` is surjective.
* `shortExact_singularCohomology_borelPair_sublevel`: the equivariant Morse exact sequences.
* `bettiNumber_borelConstruction_eq_sum_of_charZero`,
  `bettiNumber_borelConstruction_sublevel_eq_sum_of_charZero`,
  `finrank_singularCohomology_borelPair_sublevel_eq_sum_of_charZero`: equivariant perfection of `M`,
  of the sublevels and of the bands.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28.
* F. C. Kirwan, *Cohomology of quotients in symplectic and algebraic geometry*, Mathematical Notes
  31, Princeton University Press, 1984, §5.
-/

public section

noncomputable section

universe u

open AlgebraicTopology Bundle CategoryTheory Manifold Metric Module Set
open TauCeti.AssociatedBundle TauCeti.ComplexProjectiveSpace
open scoped ContDiff Manifold

namespace TauCeti

/-- Convolution with `u` commutes with shifts: if `w q` is the sum of the `v j (q - r j)` over the
`j ∈ s` with `r j ≤ q`, then `∑_{p + q = m} u p * w q` is the sum of the convolutions
`∑_{p + q = m - r j} u p * v j q` over the `j ∈ s` with `r j ≤ m`. -/
private theorem sum_antidiagonal_mul_sum_filter {α : Type*} (s : Finset α) (r : α → ℕ)
    (u : ℕ → ℕ) (v : α → ℕ → ℕ) (m : ℕ) :
    ∑ x ∈ Finset.antidiagonal m, u x.1 * ∑ j ∈ s with r j ≤ x.2, v j (x.2 - r j) =
      ∑ j ∈ s with r j ≤ m, ∑ x ∈ Finset.antidiagonal (m - r j), u x.1 * v j x.2 := by
  simp only [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hj
    simp only [mul_ite, mul_zero, ← Finset.sum_filter, Nat.add_sub_cancel]
    refine Finset.sum_nbij' (fun x ↦ (x.1, x.2 - r j)) (fun x ↦ (x.1, x.2 + r j)) (fun x hx ↦ ?_)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x _ ↦ ?_) fun _ _ ↦ rfl
    · rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx
      exact Finset.mem_antidiagonal.2 (by dsimp only; omega)
    · rw [Finset.mem_antidiagonal] at hx
      exact Finset.mem_filter.2 ⟨Finset.mem_antidiagonal.2 (by dsimp only; omega),
        Nat.le_add_left _ _⟩
    · exact Prod.ext rfl (Nat.sub_add_cancel (Finset.mem_filter.1 hx).2)
    · exact Prod.ext rfl (Nat.add_sub_cancel _ _)
  · refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [ite_eq_right (by have := Finset.mem_antidiagonal.1 hx; omega), mul_zero]

namespace SmoothTwoForm.IsMomentMap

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

include h hσ hσG

/-! ### Sublevels in ordinary cohomology -/

section Sublevel

variable {a : ℝ} (ha : IsRegularValue I' 𝓘(ℝ) (fun y ↦ μ y ξ) a) (n : ℕ)

include ha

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

end Sublevel

/-! ### Equivariant cohomology -/

section Equivariant

variable {ι : Type u} [Finite ι] [MulAction (ι → sphere (0 : ℂ) 1) M]
  [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]
  (φ : (ι → sphere (0 : ℂ) 1) →* G) (hφ : Continuous φ)
  (hφM : ∀ (t : ι → sphere (0 : ℂ) 1) (x : M), t • x = φ t • x)

include hφ hφM

/-- **Every class of a Hamiltonian torus manifold extends to its Borel construction.** Let a compact
Lie group `G` act smoothly by symplectomorphisms of a compact manifold `M`, with a moment map, and
let the torus `T = (S¹)^ι` act on `M` through a continuous homomorphism to `G`. Over every field `K`
of characteristic zero, restriction `H_T^m(M; K) → Hᵐ(M; K)` to every fibre of `ET ×_T M` is
surjective. -/
theorem surjective_singularCohomologyMap_fiberInclusion_of_charZero
    (p : TotalSpace (ι → sphere (0 : ℂ) 1) (MilnorBundleFiber (ι → sphere (0 : ℂ) 1))) (m : ℕ) :
    Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) (TopCat.ofHom (fiberInclusion (ι → sphere (0 : ℂ) 1) M p)) m) := by
  obtain ⟨x⟩ : Nonempty (ι → sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) :=
    ⟨fun _ ↦ ⟨EuclideanSpace.single 0 1, by simp⟩⟩
  exact (surjective_singularCohomologyMap_fiberInclusion_iff (by omega) p x).2
    (h.surjective_singularCohomologyMap_torusBorelFiberInclusion_of_charZero hσ hσG K φ hφ hφM x m)

variable (hμ : ∀ (t : ι → sphere (0 : ℂ) 1) (x : M), μ (t • x) ξ = μ x ξ)
  {a b : ℝ} (ha : IsRegularValue I' 𝓘(ℝ) (fun y ↦ μ y ξ) a) (m : ℕ)

/-- The sublevel `M^c = {μ^ξ ≤ c}` as an invariant subset of `M`. -/
local notation "Sub[" c "]" =>
  SubMulAction.sublevel (G := ι → sphere (0 : ℂ) 1) (fun y : M ↦ μ y ξ) hμ c

section Restriction

include ha

/-- The classes of a sublevel extend to classes of the Borel construction of `M`. -/
private theorem surjective_singularCohomologyMap_fiberInclusion_comp_sublevel
    (p : TotalSpace (ι → sphere (0 : ℂ) 1) (MilnorBundleFiber (ι → sphere (0 : ℂ) 1))) :
    Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) (TopCat.ofHom ((fiberInclusion (ι → sphere (0 : ℂ) 1) M p).comp
        ⟨Sub[a].subtype, continuous_subtypeVal⟩)) m) := by
  rw [TopCat.ofHom_comp, TopCat.singularCohomologyMap_comp]
  -- The space of the invariant subset is the sublevel `{x | μ x ξ ≤ a}`, by definition.
  exact (h.surjective_singularCohomologyMap_sublevel_of_charZero hσ hσG K ha m).comp
    (h.surjective_singularCohomologyMap_fiberInclusion_of_charZero hσ hσG K φ hφ hφM p m)

omit [Finite ι] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M] hφ hφM in
/-- The homology of a sublevel at a regular value is finite-dimensional. -/
private theorem finite_singularHomology_sublevel :
    Module.Finite K (((singularHomologyFunctor (ModuleCat.{u} K) m).obj (ModuleCat.of K K)).obj
      (TopCat.of Sub[a])) := by
  have := I'.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H' M
  have := FiniteCWType.of_isManifold M I'
  have := (TopCat.finite_singularCohomology_iff (k := K) (TopCat.of M) m).2
    (finite_singularHomology_of_finiteCWType M (ModuleCat.of K K) m)
  exact (TopCat.finite_singularCohomology_iff (k := K) _ m).1 (Module.Finite.of_surjective _
    (h.surjective_singularCohomologyMap_sublevel_of_charZero hσ hσG K ha m))

/-- **Restriction to a sublevel is surjective in equivariant cohomology.** Let a compact Lie group
`G` act smoothly by symplectomorphisms of a compact manifold `M`, with moment map `μ`, and let the
torus `T = (S¹)^ι` act on `M` through a continuous homomorphism to `G`, preserving a component
`μ^ξ`. For every regular value `a` of `μ^ξ` and every field `K` of characteristic zero,
`H_T^m(M; K) → H_T^m({μ^ξ ≤ a}; K)` is surjective. -/
theorem surjective_singularCohomologyMap_borelInclusion_sublevel :
    Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) (borelInclusion Sub[a]) m) := by
  obtain ⟨p⟩ : Nonempty (TotalSpace (ι → sphere (0 : ℂ) 1)
    (MilnorBundleFiber (ι → sphere (0 : ℂ) 1))) := inferInstance
  exact EquivariantCohomology.surjective_singularCohomologyMap_totalSpaceMap
    (fun d _ ↦ h.finite_singularHomology_sublevel hσ hσG K hμ ha d) p _ continuous_subtypeVal
    fun d _ ↦ h.surjective_singularCohomologyMap_fiberInclusion_comp_sublevel hσ hσG K φ hφ hφM hμ
      ha d p

/-- **The equivariant Morse exact sequences of a moment map component.** Let a compact Lie group `G`
act smoothly by symplectomorphisms of a compact manifold `M`, with moment map `μ`, and let the torus
`T = (S¹)^ι` act on `M` through a continuous homomorphism to `G`, preserving a component `μ^ξ`.
Write `M^c = {μ^ξ ≤ c}`. For every regular value `a` of `μ^ξ`, every `b ≥ a` and every field `K` of
characteristic zero, the sequence
`0 → H_T^m(M^b, M^a; K) → H_T^m(M^b; K) → H_T^m(M^a; K) → 0` is exact. -/
theorem shortExact_singularCohomology_borelPair_sublevel (hab : a ≤ b) :
    (ShortComplex.mk
      ((borelPair (SubMulAction.sublevel_mono (fun y ↦ μ y ξ) hμ hab)).singularCohomologyπ
        (ModuleCat.of K K) K (ModuleCat.of K K) m)
      (TopCat.singularCohomologyMap
        (borelPair (SubMulAction.sublevel_mono (fun y ↦ μ y ξ) hμ hab)).map m)
      (TopPair.singularCohomologyπ_comp_singularCohomologyMap _ _ K _ m)).ShortExact :=
  shortExact_singularCohomology_borelPair _ fun d _ ↦
    h.surjective_singularCohomologyMap_borelInclusion_sublevel hσ hσG K φ hφ hφM hμ ha d

end Restriction

/-! ### Equivariant perfection -/

section Family

variable {α : Type*} [Fintype α] {F HF : α → Type*} [∀ j, NormedAddCommGroup (F j)]
  [∀ j, NormedSpace ℝ (F j)] [∀ j, TopologicalSpace (HF j)]
  {J : ∀ j, ModelWithCorners ℝ (F j) (HF j)} {S : α → Type u}
  [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (HF j) (S j)]
  {i : ∀ j, SmoothEmbedding (J j) I' ∞ (S j) M}
  [∀ j, (J j).Boundaryless] [∀ j, IsManifold (J j) ∞ (S j)]
  (hi : IsMorseBottFamily i fun y ↦ μ y ξ)

include hi in
omit [Fintype α] [FiniteDimensional ℝ E] [LieGroup I ∞ G] [CompactSpace G] [I'.Boundaryless]
  [CharZero K] [MulAction G M] [ContMDiffSMul I I' ∞ G M] h hσ hσG hφ hφM
  [MulAction (ι → sphere (0 : ℂ) 1) M] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M] in
/-- The pieces of a Morse–Bott family on a compact manifold have finite-dimensional homology. -/
private theorem finite_singularHomology_piece (j : α) :
    Module.Finite K (((singularHomologyFunctor (ModuleCat.{u} K) m).obj (ModuleCat.of K K)).obj
      (TopCat.of (S j))) := by
  have := I'.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H' M
  have := hi.finiteDimensional_pieceModel j
  have : CompactSpace (S j) := hi.compactSpace_of_range_subset isCompact_univ (subset_univ _)
  have := (i j).isEmbedding.t2Space
  have := (i j).isEmbedding.isInducing.secondCountableTopology
  have := FiniteCWType.of_isManifold (S j) (J j)
  exact finite_singularHomology_of_finiteCWType (S j) (ModuleCat.of K K) m

include hi in
omit [Fintype α] [FiniteDimensional ℝ E] [LieGroup I ∞ G] [CompactSpace G] [I'.Boundaryless]
  [CharZero K] [MulAction G M] [ContMDiffSMul I I' ∞ G M] h hσ hσG hφ hφM
  [MulAction (ι → sphere (0 : ℂ) 1) M] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M] in
/-- If the Betti numbers of an equivariantly formal torus space `A` are the shifted sums of those of
some pieces of a Morse–Bott family, then so are the Betti numbers of its Borel construction, with
`BT × S j` in place of `S j`. -/
private theorem bettiNumber_borelConstruction_eq_sum_of_bettiNumber_eq_sum
    {A : Type u} [TopologicalSpace A] [MulAction (ι → sphere (0 : ℂ) 1) A]
    [ContinuousSMul (ι → sphere (0 : ℂ) 1) A]
    (hA : ∀ d ≤ m, Module.Finite K
      (((singularHomologyFunctor (ModuleCat.{u} K) d).obj (ModuleCat.of K K)).obj (TopCat.of A)))
    (p : TotalSpace (ι → sphere (0 : ℂ) 1) (MilnorBundleFiber (ι → sphere (0 : ℂ) 1)))
    (hp : ∀ d ≤ m, Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of K K)
      (k := K) (M := ModuleCat.of K K)
      (TopCat.ofHom (fiberInclusion (ι → sphere (0 : ℂ) 1) A p)) d))
    (s : Finset α) (hs : ∀ q, bettiNumber K A q =
      ∑ j ∈ s with hi.index j ≤ q, bettiNumber K (S j) (q - hi.index j)) :
    bettiNumber K (BorelConstruction (ι → sphere (0 : ℂ) 1) A) m =
      ∑ j ∈ s with hi.index j ≤ m, bettiNumber K
        (MilnorClassifyingSpace (ι → sphere (0 : ℂ) 1) × S j) (m - hi.index j) := by
  rw [EquivariantCohomology.bettiNumber_borelConstruction_eq_sum hA p hp]
  simp only [hs]
  rw [sum_antidiagonal_mul_sum_filter s hi.index _ fun j ↦ bettiNumber K (S j)]
  exact Finset.sum_congr rfl fun j _ ↦
    (EquivariantCohomology.bettiNumber_milnorClassifyingSpace_prod fun d _ ↦
      finite_singularHomology_piece K d hi j).symm

/-- **Moment map components are equivariantly perfect over fields of characteristic zero.** Let a
compact Lie group `G` act smoothly by symplectomorphisms of a compact manifold `M`, with moment map
`μ`, and let the torus `T = (S¹)^ι` act on `M` through a continuous homomorphism to `G`. Let
`i j : S j → M` be a Morse–Bott family of a component `μ^ξ`, the piece `S j` having index `λ_j`.
Over every field `K` of characteristic zero,
`dim H_T^m(M; K) = ∑ dim H^{m - λ_j}(BT × S j; K)`,
the sum running over the pieces of index at most `m`. -/
theorem bettiNumber_borelConstruction_eq_sum_of_charZero :
    bettiNumber K (BorelConstruction (ι → sphere (0 : ℂ) 1) M) m =
      ∑ j with hi.index j ≤ m, bettiNumber K
        (MilnorClassifyingSpace (ι → sphere (0 : ℂ) 1) × S j) (m - hi.index j) := by
  have := I'.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H' M
  have := FiniteCWType.of_isManifold M I'
  obtain ⟨p⟩ : Nonempty (TotalSpace (ι → sphere (0 : ℂ) 1)
    (MilnorBundleFiber (ι → sphere (0 : ℂ) 1))) := inferInstance
  exact bettiNumber_borelConstruction_eq_sum_of_bettiNumber_eq_sum K m hi
    (fun d _ ↦ finite_singularHomology_of_finiteCWType M (ModuleCat.of K K) d) p
    (fun d _ ↦ h.surjective_singularCohomologyMap_fiberInclusion_of_charZero hσ hσG K φ hφ hφM p d)
    Finset.univ fun q ↦ h.bettiNumber_eq_sum_of_charZero hσ hσG hi K q

include ha

open scoped Classical in
/-- **Equivariant perfection of the sublevels of a moment map component.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsMomentMap.bettiNumber_borelConstruction_eq_sum_of_charZero`, suppose that
`T` preserves `μ^ξ` and let `a` be a regular value of `μ^ξ`. Then
`dim H_T^m({μ^ξ ≤ a}; K) = ∑ dim H^{m - λ_j}(BT × S j; K)`,
the sum running over the pieces in `{μ^ξ ≤ a}` of index at most `m`. -/
theorem bettiNumber_borelConstruction_sublevel_eq_sum_of_charZero :
    bettiNumber K (BorelConstruction (ι → sphere (0 : ℂ) 1) Sub[a]) m =
      ∑ j with (∀ x, μ (i j x) ξ ≤ a) ∧ hi.index j ≤ m, bettiNumber K
        (MilnorClassifyingSpace (ι → sphere (0 : ℂ) 1) × S j) (m - hi.index j) := by
  obtain ⟨p⟩ : Nonempty (TotalSpace (ι → sphere (0 : ℂ) 1)
    (MilnorBundleFiber (ι → sphere (0 : ℂ) 1))) := inferInstance
  rw [← Finset.filter_filter]
  refine bettiNumber_borelConstruction_eq_sum_of_bettiNumber_eq_sum K m hi
    (fun d _ ↦ h.finite_singularHomology_sublevel hσ hσG K hμ ha d) p
    (fun d _ ↦ EquivariantCohomology.surjective_singularCohomologyMap_fiberInclusion_of_comp p _ _
      (h.surjective_singularCohomologyMap_fiberInclusion_comp_sublevel hσ hσG K φ hφ hφM hμ ha d p))
    _ fun q ↦ ?_
  rw [Finset.filter_filter]
  -- The space of the invariant subset is the sublevel `{x | μ x ξ ≤ a}`, by definition.
  exact h.bettiNumber_sublevel_eq_sum_of_charZero hσ hσG K ha q hi

open scoped Classical in
/-- **Equivariant perfection of the bands of a moment map component.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsMomentMap.bettiNumber_borelConstruction_sublevel_eq_sum_of_charZero`, let
`a ≤ b` be regular values of `μ^ξ`. Then
`dim H_T^m({μ^ξ ≤ b}, {μ^ξ ≤ a}; K) = ∑ dim H^{m - λ_j}(BT × S j; K)`,
the sum running over the pieces of index at most `m` on which `a < μ^ξ ≤ b`. -/
theorem finrank_singularCohomology_borelPair_sublevel_eq_sum_of_charZero
    (hb : IsRegularValue I' 𝓘(ℝ) (fun y ↦ μ y ξ) b) (hab : a ≤ b) :
    finrank K ((borelPair (SubMulAction.sublevel_mono (fun y ↦ μ y ξ) hμ hab)).singularCohomology
        (ModuleCat.of K K) K (ModuleCat.of K K) m) =
      ∑ j with (∀ x, μ (i j x) ξ ∈ Ioc a b) ∧ hi.index j ≤ m, bettiNumber K
        (MilnorClassifyingSpace (ι → sphere (0 : ℂ) 1) × S j) (m - hi.index j) := by
  have hex := h.shortExact_singularCohomology_borelPair_sublevel hσ hσG K φ hφ hφM hμ ha m hab
  have hfin := (TopCat.finite_singularCohomology_iff (k := K)
    (TopCat.of (BorelConstruction (ι → sphere (0 : ℂ) 1) Sub[b])) m).2
    (EquivariantCohomology.finite_singularHomology_borelConstruction fun d _ ↦
      h.finite_singularHomology_sublevel hσ hσG K hμ hb d)
  have hadd := @ShortComplex.ShortExact.moduleCat_finrank_eq_add K _ _ _ _ hex hfin
  have hBb := (finrank_singularCohomology_eq_bettiNumber _ m).trans
    (h.bettiNumber_borelConstruction_sublevel_eq_sum_of_charZero hσ hσG K φ hφ hφM hμ hb m hi)
  have hBa := (finrank_singularCohomology_eq_bettiNumber _ m).trans
    (h.bettiNumber_borelConstruction_sublevel_eq_sum_of_charZero hσ hσG K φ hφ hφM hμ ha m hi)
  -- The component is constant on each piece, so a piece in `M^b` lies in the band or in `M^a`.
  have hsplit : ({j | (∀ x, μ (i j x) ξ ≤ b) ∧ hi.index j ≤ m} : Finset α) =
      ({j | (∀ x, μ (i j x) ξ ∈ Ioc a b) ∧ hi.index j ≤ m} : Finset α) ∪
        ({j | (∀ x, μ (i j x) ξ ≤ a) ∧ hi.index j ≤ m} : Finset α) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ← or_and_right]
    refine and_congr_left fun _ ↦ ⟨fun hj ↦ ?_, Or.rec (fun hj x ↦ (hj x).2) fun hj x ↦
      (hj x).trans hab⟩
    by_contra! hne
    obtain ⟨⟨x, hx⟩, y, hy⟩ := hne
    refine hx ⟨?_, hj x⟩
    rwa [hi.subsingleton_image_range (by simp) j
      (mem_image_of_mem (fun y ↦ μ y ξ) (mem_range_self x)) (mem_image_of_mem _ (mem_range_self y))]
  rw [hsplit, Finset.sum_union (Finset.disjoint_filter.2 fun j _ hj hj' ↦
    have ⟨x⟩ := hi.nonempty j
    (hj.1 x).1.not_ge (hj'.1 x))] at hBb
  -- The middle and right terms of the exact sequence are the cohomology of the Borel constructions.
  exact Nat.add_right_cancel ((hadd.symm.trans hBb).trans (congrArg _ hBa.symm))

end Family

end Equivariant

end SmoothTwoForm.IsMomentMap

end TauCeti
