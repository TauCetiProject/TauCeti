/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.TwistedInequalities.Untwisted
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.Singular.Empty
import TauCeti.Geometry.Manifold.Morse.CWModel

/-!
# Sublevels of perfect Morse–Bott functions

Let the family `i j : S j → M` exhibit `f` as a Morse–Bott function on a compact boundaryless
manifold `M`, the piece `S j` having index `r j`, and let `K` be a field over which the negative
normal bundles of the pieces have Thom classes. The weak Morse–Bott inequalities say that
`bₙ(M; K) ≤ ∑ⱼ b_{n - r j}(S j; K)`, and `f` is *perfect* over `K` in degree `n` when this is an
equality.

Let `c` be a regular value of a function that is perfect in degree `n`. This file proves that `c`
cuts the homology of `M` into the contributions of the two sides: `Hₙ({f ≤ c}; K) → Hₙ(M; K)` is
injective, so that `Hⁿ(M; K) → Hⁿ({f ≤ c}; K)` is surjective, and the Betti number of `{f ≤ c}` is
the sum over the pieces that it contains. No ordering of the critical levels is chosen, and several
pieces may share a level.

## The proof

The exact sequence `Hₙ({f ≤ c}) → Hₙ(M) → Hₙ(M, {f ≤ c})` gives
`dim Hₙ(M) ≤ dim Hₙ({f ≤ c}) + dim Hₙ(M, {f ≤ c})`. The weak inequalities for the parts of `M` below
and above `c` bound the two terms on the right by the contributions of the pieces on either side.
Each piece lies on one level, hence on one side, so these bounds add up to `dim Hₙ(M)` when `f` is
perfect. All the inequalities are then equalities, and the first map is injective.

## Main results

All are in the namespace `TauCeti.IsMorseBottFamily`.

* `finite_singularHomology_piece`: the pieces of a Morse–Bott family on a compact manifold have
  finite-dimensional homology.
* `injective_singularHomologyMap_sublevel_of_isThomClass`: the homology of a sublevel injects.
* `surjective_singularCohomologyMap_sublevel_of_isThomClass`: restriction to a sublevel is
  surjective on cohomology.
* `bettiNumber_sublevel_eq_sum_of_isThomClass`: the Betti numbers of a sublevel.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philosophical
  Transactions of the Royal Society of London A 308 (1983), 523–615, §1.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Function Limits Module Set Topology
open scoped ContDiff Manifold

universe u

namespace TauCeti

namespace IsMorseBottFamily

section Finite

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [T2Space M] [CompactSpace M] {ι : Type*} {E' H' : ι → Type*} {S : ι → Type u}
  [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)] [∀ j, TopologicalSpace (H' j)]
  {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)} [∀ j, (J j).Boundaryless]
  [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (H' j) (S j)] [∀ j, IsManifold (J j) ∞ (S j)]
  {n : ℕ∞ω} {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I n (S j) M}

/-- **The pieces of a Morse–Bott family on a compact manifold have finite-dimensional homology**
over every field `K`: each piece is a compact boundaryless manifold, so it has finite CW type. -/
theorem finite_singularHomology_piece (h : IsMorseBottFamily i f) (K : Type u) [Field K] (j : ι)
    (m : ℕ) :
    Module.Finite K (((singularHomologyFunctor (ModuleCat.{u} K) m).obj (ModuleCat.of K K)).obj
      (TopCat.of (S j))) := by
  have : CompactSpace (S j) := h.compactSpace_of_range_subset isCompact_univ (subset_univ _)
  have := (i j).isEmbedding.t2Space
  have := FiniteCWType.of_isManifold (S j) (J j)
  exact finite_singularHomology_of_finiteCWType (S j) (ModuleCat.of K K) m

end Finite

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M]
  {ι : Type*} [Fintype ι] {E' H' P : ι → Type*} {S : ι → Type u}
  [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)] [∀ j, FiniteDimensional ℝ (E' j)]
  [∀ j, TopologicalSpace (H' j)] {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)}
  [∀ j, (J j).Boundaryless] [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (H' j) (S j)]
  [∀ j, IsManifold (J j) ∞ (S j)] [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)]
  [∀ j, FiniteDimensional ℝ (P j)] {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M}
  (hn : (∞ : ℕ∞ω) ≠ 0) (h : IsMorseBottFamily i f) (K : Type u) [Field K] {r : ι → ℕ}
  (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (E' j))
  (hK : ∀ j, letI := (i j).normalSpaceFiberBundle hn (hdim j)
    letI := (i j).normalSpaceVectorBundle hn (hdim j)
    ∃ (g : ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
      (hV : HasLocalSubbundleFrames (P j) (Fin (r j))
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn g.toRiemannianMetric)),
      letI := subbundleTopology (P j) (F' := Fin (r j) → ℝ)
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn g.toRiemannianMetric)
      letI := hV.fiberBundle
      ∃ u, IsThomClass (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) (Fin (r j) → ℝ)
        (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          g.toRiemannianMetric s) u)
  {c : ℝ} (hc : IsRegularValue I 𝓘(ℝ) f c)

include hK hc

open scoped Classical in
/-- The part of a Morse–Bott function below a regular value `c`: the homology of `{f ≤ c}` is
finite-dimensional, and its dimension is at most the contribution of the pieces below `c`. -/
private theorem finite_and_bettiNumber_sublevel_le (n : ℕ) :
    Module.Finite K (((singularHomologyFunctor (ModuleCat.{u} K) n).obj
        (ModuleCat.of K K)).obj (TopCat.of {x | f x ≤ c})) ∧
      bettiNumber K {x | f x ≤ c} n ≤
        ∑ j with (∀ x, f (i j x) ≤ c) ∧ r j ≤ n, bettiNumber K (S j) (n - r j) := by
  -- A regular value `a ≤ c` below all values of `f`.
  obtain ⟨a₀, ha₀⟩ := (isCompact_range h.contMDiff.continuous).bddBelow
  have ha (x : M) : min a₀ c - 1 < f x := by
    linarith [ha₀ (mem_range_self x), min_le_left a₀ c]
  have hac : min a₀ c - 1 ≤ c := by linarith [min_le_right a₀ c]
  generalize min a₀ c - 1 = a at ha hac
  have hra : IsRegularValue I 𝓘(ℝ) f a :=
    isRegularValue_iff.2 fun x hx ↦ absurd hx (ha x).ne'
  have hcpt : IsCompact (f ⁻¹' Icc a c) :=
    (isClosed_Icc.preimage h.contMDiff.continuous).isCompact
  have hle := h.finrank_singularHomology_sublevelPair_le_finsum_of_isThomClass hn K hac hcpt
    hra hc hdim hK n
  have := h.finite_singularHomology_sublevelPair K hac hcpt hra hc n
  -- The band `[a, c]` is the sublevel, since `{f ≤ a}` is empty.
  have : IsEmpty (sublevelPair f hac).snd :=
    ⟨fun x : {x : M | f x ≤ a} ↦ (ha x).not_ge x.property⟩
  let e := ((sublevelPair f hac).singularHomologyIsoOfIsEmpty (ModuleCat.of K K) n).toLinearEquiv
  have hs : {j | (∀ x, f (i j x) ∈ Ioc a c) ∧ r j ≤ n} =
      ↑({j | (∀ x, f (i j x) ≤ c) ∧ r j ≤ n} : Finset ι) := by
    ext j
    simp [ha]
  rw [← e.finrank_eq, hs, finsum_mem_coe_finset] at hle
  exact ⟨Module.Finite.equiv e.symm, (bettiNumber_def _ _ _).trans_le hle⟩

open scoped Classical in
/-- The part of a Morse–Bott function above a regular value `c`: if `f < b` everywhere, then the
homology of `({f ≤ b}, {f ≤ c})` is finite-dimensional, and its dimension is at most the
contribution of the pieces that do not lie below `c`. -/
private theorem finite_and_finrank_sublevelPair_le {b : ℝ} (hb : ∀ x, f x < b) (hcb : c ≤ b)
    (n : ℕ) :
    Module.Finite K ((sublevelPair f hcb).singularHomology (ModuleCat.of K K) n : ModuleCat K) ∧
      finrank K ((sublevelPair f hcb).singularHomology (ModuleCat.of K K) n : ModuleCat K) ≤
        ∑ j with ¬ (∀ x, f (i j x) ≤ c) ∧ r j ≤ n, bettiNumber K (S j) (n - r j) := by
  have hrb : IsRegularValue I 𝓘(ℝ) f b :=
    isRegularValue_iff.2 fun x hx ↦ absurd hx (hb x).ne
  have hcpt : IsCompact (f ⁻¹' Icc c b) :=
    (isClosed_Icc.preimage h.contMDiff.continuous).isCompact
  have hle := h.finrank_singularHomology_sublevelPair_le_finsum_of_isThomClass hn K hcb hcpt
    hc hrb hdim hK n
  -- Every piece lies on one level, so on one side of `c`.
  have hpiece (j : ι) : (∀ x, f (i j x) ∈ Ioc c b) ↔ ¬ ∀ x, f (i j x) ≤ c := by
    refine ⟨fun hj hj' ↦ ?_, fun hj x ↦ ⟨(h.forall_le_or_forall_lt hn j c).resolve_left hj x,
      (hb _).le⟩⟩
    obtain ⟨x⟩ := h.nonempty j
    exact (hj x).1.not_ge (hj' x)
  have hs : {j | (∀ x, f (i j x) ∈ Ioc c b) ∧ r j ≤ n} =
      ↑({j | ¬ (∀ x, f (i j x) ≤ c) ∧ r j ≤ n} : Finset ι) := by
    ext j
    simp only [mem_ofPred_eq, hpiece, Finset.coe_filter, Finset.mem_univ, true_and]
  rw [hs, finsum_mem_coe_finset] at hle
  exact ⟨h.finite_singularHomology_sublevelPair K hcb hcpt hc hrb n, hle⟩

variable {n : ℕ} (hperf : ∑ j with r j ≤ n, bettiNumber K (S j) (n - r j) ≤ bettiNumber K M n)

include hperf

open scoped Classical in
/-- The two halves of a perfect Morse–Bott function cut at a regular value `c`: the sublevel
`{f ≤ c}` injects on homology into `M`, and its Betti number is the contribution of the pieces
below `c`. -/
private theorem injective_and_bettiNumber_sublevel_eq :
    Injective (((singularHomologyFunctor (ModuleCat.{u} K) n).obj (ModuleCat.of K K)).map
        (TopCat.ofHom (ContinuousMap.subtypeVal {x | f x ≤ c}))) ∧
      bettiNumber K {x | f x ≤ c} n =
        ∑ j with (∀ x, f (i j x) ≤ c) ∧ r j ≤ n, bettiNumber K (S j) (n - r j) := by
  -- A number `b ≥ c` above all values of `f`.
  obtain ⟨b₀, hb₀⟩ := (isCompact_range h.contMDiff.continuous).bddAbove
  have hb (x : M) : f x < max b₀ c + 1 := by
    linarith [hb₀ (mem_range_self x), le_max_left b₀ c]
  have hcb : c ≤ max b₀ c + 1 := by linarith [le_max_right b₀ c]
  generalize max b₀ c + 1 = b at hb hcb
  obtain ⟨hfin₁, h₁⟩ := h.finite_and_bettiNumber_sublevel_le hn K hdim hK hc n
  obtain ⟨hfin₂, h₂⟩ := h.finite_and_finrank_sublevelPair_le hn K hdim hK hc hb hcb n
  -- The homeomorphism of `{f ≤ b}` with `M`.
  let φ := (((singularHomologyFunctor (ModuleCat.{u} K) n).obj (ModuleCat.of K K)).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of ↥{x | f x ≤ b}) (Y := TopCat.of M)
      (sublevelHomeomorphUniv fun x ↦ (hb x).le))).toLinearEquiv
  have hsum := Finset.sum_filter_add_sum_filter_not ({j | r j ≤ n} : Finset ι)
    (fun j ↦ ∀ x, f (i j x) ≤ c) fun j ↦ bettiNumber K (S j) (n - r j)
  simp only [Finset.filter_filter, and_comm (a := r _ ≤ n)] at hsum
  rw [← hsum, bettiNumber_def] at hperf
  rw [bettiNumber_def] at h₁
  -- The exact sequence of `({f ≤ b}, {f ≤ c})`, its homology read as that of the sublevels.
  obtain ⟨hinj, heq⟩ := ShortComplex.Exact.moduleCat_injective_and_finrank_eq
    ((sublevelPair f hcb).singularHomology_exact_space (ModuleCat.of K K) n) hfin₁ hfin₂ h₁ h₂
    (hperf.trans_eq φ.finrank_eq.symm)
  refine ⟨?_, (bettiNumber_def _ _ _).trans heq⟩
  have hcomp : (sublevelPair f hcb).map ≫ (TopCat.isoOfHomeo (X := TopCat.of ↥{x | f x ≤ b})
      (Y := TopCat.of M) (sublevelHomeomorphUniv fun x ↦ (hb x).le)).hom =
        TopCat.ofHom (ContinuousMap.subtypeVal {x | f x ≤ c}) :=
    TopCat.ext fun _ ↦ congrFun (coe_sublevelHomeomorphUniv fun x ↦ (hb x).le) _
  rw [← hcomp, Functor.map_comp]
  exact φ.injective.comp hinj

/-- **The homology of a sublevel of a perfect Morse–Bott function injects.** Let the family
`i j : S j → M` exhibit `f` as a Morse–Bott function on a compact boundaryless manifold, and let `K`
be a field over which the negative normal bundle of every piece `S j`, of rank `r j`, has a Thom
class. Let `c` be a regular value of `f`. If the weak Morse–Bott inequality
`bₙ(M; K) ≤ ∑ b_{n - r j}(S j; K)` is an equality in degree `n`, then
`Hₙ({f ≤ c}; K) → Hₙ(M; K)` is injective. -/
theorem injective_singularHomologyMap_sublevel_of_isThomClass :
    Injective (((singularHomologyFunctor (ModuleCat.{u} K) n).obj (ModuleCat.of K K)).map
      (TopCat.ofHom (ContinuousMap.subtypeVal {x | f x ≤ c}))) :=
  (h.injective_and_bettiNumber_sublevel_eq hn K hdim hK hc hperf).1

/-- **Restriction to a sublevel of a perfect Morse–Bott function is surjective on cohomology.**
Under the hypotheses of
`TauCeti.IsMorseBottFamily.injective_singularHomologyMap_sublevel_of_isThomClass`,
`Hⁿ(M; K) → Hⁿ({f ≤ c}; K)` is surjective. -/
theorem surjective_singularCohomologyMap_sublevel_of_isThomClass :
    Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) (TopCat.ofHom (ContinuousMap.subtypeVal {x | f x ≤ c})) n) :=
  (TopCat.surjective_singularCohomologyMap_iff _ n).2
    (h.injective_singularHomologyMap_sublevel_of_isThomClass hn K hdim hK hc hperf)

open scoped Classical in
/-- **The Betti numbers of a sublevel of a perfect Morse–Bott function.** Under the hypotheses of
`TauCeti.IsMorseBottFamily.injective_singularHomologyMap_sublevel_of_isThomClass`,
`bₙ({f ≤ c}; K) = ∑ b_{n - r j}(S j; K)`, the sum running over the pieces in `{f ≤ c}` with
`r j ≤ n`. -/
theorem bettiNumber_sublevel_eq_sum_of_isThomClass :
    bettiNumber K {x | f x ≤ c} n =
      ∑ j with (∀ x, f (i j x) ≤ c) ∧ r j ≤ n, bettiNumber K (S j) (n - r j) :=
  (h.injective_and_bettiNumber_sublevel_eq hn K hdim hK hc hperf).2

end IsMorseBottFamily

end TauCeti
