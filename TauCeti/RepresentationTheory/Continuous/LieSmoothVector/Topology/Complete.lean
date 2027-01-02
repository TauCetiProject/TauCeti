/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.BasisChange
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Geometry.Lie.InvariantVectorField.Frame
import TauCeti.Geometry.Manifold.VectorField.Frame.Complete
import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Closed
import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Orbit

/-!
# The smooth vectors are complete

Let `π` be a representation of a real Lie group `G` by continuous operators on a Banach space `V`.
It need not be strongly continuous. For a basis `b` of the Lie algebra, the smooth
vectors with the topology of the word seminorms `P_k(v) = ∑_{|w| ≤ k} ‖dπ(b_w) v‖`
(`ContRepresentation.LieSmoothSpace I π b`) form a complete space
(`ContRepresentation.LieSmoothSpace.completeSpace_basis`). When `[NormedAlgebra ℝ 𝕜]` and
`[IsScalarTower ℝ 𝕜 V]`, the same holds for any finite family `X` of left-invariant derivations
spanning the Lie algebra (`ContRepresentation.LieSmoothSpace.completeSpace`). That space is
already Hausdorff and metrizable (`ContRepresentation.LieSmoothSpace.instMetrizableSpace`), and
locally convex over `ℝ` when `[NormedSpace ℝ 𝕜] [IsScalarTower ℝ 𝕜 V]`
(`ContRepresentation.LieSmoothSpace.instLocallyConvexSpace`); with those hypotheses it is a
Fréchet space.

Let `(uₙ)` be Cauchy for every `P_k`. Then for every word `w` the vectors `dπ(X_w) uₙ` converge
in `V`, say to `z_w`, and we put `v = z_[]`.

* *The limit `v` is smooth.* The orbit maps `φₙ = (g ↦ π g uₙ)` are smooth, and their iterated
  derivatives along the left-invariant vector fields of `X` are the orbit maps of the
  `dπ(X_w) uₙ`. On the smooth vectors the action is bounded on compact sets
  (`ContRepresentation.exists_norm_apply_le_of_mem_closure_isLieSmoothVector`), so
  these are uniformly Cauchy on compact sets. Hence the `φₙ` converge to a smooth map
  (`IsLocalFrameOn.exists_contMDiff_tendstoUniformlyOn_frameDerivWord`), which is
  the orbit map of `v`.
* *The derived actions pass to the limit.* If smooth vectors `vₙ → v` and `dπ(Y) vₙ → z` in `V`,
  then `lieDerivative π Y v = z`: along the one-parameter subgroup `t ↦ exp(tY)` the derivatives
  `π(exp tY) dπ(Y) vₙ` converge locally uniformly to `π(exp tY) z`, so the limit
  `t ↦ π(exp tY) v` has derivative `z` at `0`. By induction on words, `dπ(X_w) v = z_w`, hence
  `uₙ → v` for every `P_k` (`ContRepresentation.lieDerivative_eq_of_tendsto`).

## Main results

* `ContRepresentation.LieSmoothSpace.completeSpace_basis`: for a representation by continuous
  operators on a Banach space and a basis `b` of the Lie algebra, `LieSmoothSpace I π b` is
  complete.
* `ContRepresentation.LieSmoothSpace.completeSpace`: the same for any finite family `X` spanning
  the Lie algebra, when `[NormedAlgebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 V]`.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  Israel J. Math. 199 (2014), §§2.1–2.4.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace ContRepresentation

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]
  {π : ContRepresentation 𝕜 G V}
  {ι : Type*}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

/-! ### Completeness -/

namespace LieSmoothSpace

/-- Let `uₙ` be smooth vectors such that `dπ(b_w) uₙ` is Cauchy in `V` for every word `w` in a
basis `b` of the Lie algebra. If `uₙ → v` in `V`, then `v` is a smooth vector. -/
private theorem isLieSmoothVector_of_cauchySeq [Finite ι] [CompleteSpace V]
    (b : Module.Basis ι ℝ (LeftInvariantDerivation I G)) {u : ℕ → lieSmoothVectors I π}
    (hu : ∀ w : List ι, CauchySeq fun n ↦ (wordAction I π b w (u n) : V)) {v : V}
    (hv : Tendsto (fun n ↦ (u n : V)) atTop (𝓝 v)) : IsLieSmoothVector I π v := by
  let b' := b.map (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint)
  have hword (w : List ι) (n : ℕ) :
      frameDerivWord I (fun j ↦ mulInvariantVectorField (b' j)) w (fun g ↦ π g (u n : V)) =
        fun g ↦ π g (wordAction I π b w (u n) : V) := by
    simpa only [b', Module.Basis.map_apply] using frameDerivWord_orbit b w (u n)
  obtain ⟨h, hh, hlim⟩ := (isLocalFrameOn_mulInvariantVectorField b')
    |>.exists_contMDiff_tendstoUniformlyOn_frameDerivWord (l := atTop)
      (f := fun n g ↦ π g (u n : V))
      (fun n ↦ (isLieSmoothVector_iff I π).1 ((mem_lieSmoothVectors I π).1 (u n).property))
      fun w K hK ↦ by
        simp only [hword]
        have hsub := cauchySeq_iff_tendsto.1 (hu w)
        rw [uniformity_eq_comap_nhds_zero, tendsto_comap_iff, ← prod_atTop_atTop_eq] at hsub
        rw [SeminormedAddGroup.uniformCauchySeqOn_iff_tendstoUniformlyOn_zero]
        simpa only [map_sub, Submodule.coe_sub, neg_add_eq_sub] using
          tendstoUniformlyOn_apply_zero_of_mem_closure_isLieSmoothVector (I := I) (π := π)
            (u := fun p : ℕ × ℕ ↦ ((wordAction I π b w (u p.2) - wordAction I π b w (u p.1) :
              lieSmoothVectors I π) : V))
            (.of_forall fun p ↦ subset_closure ((mem_lieSmoothVectors I π).1 (Subtype.property _)))
            (by simpa [Function.comp_def] using hsub) hK
  have heq : (fun g ↦ π g v) = h := funext fun g ↦
    tendsto_nhds_unique (((π g).continuous.tendsto v).comp hv) <| by
      simpa [Function.comp_def] using (hlim [] {g} isCompact_singleton).tendsto_at (mem_singleton g)
  rw [isLieSmoothVector_iff, heq]
  exact hh

/-- **The smooth vectors are complete, for a basis.** For a representation of a
real Lie group by continuous operators on a Banach space and a basis `b` of the Lie algebra, the
smooth vectors with the topology of the word seminorms of `b` are complete. -/
theorem completeSpace_basis [CompleteSpace V] [Fintype ι]
    (b : Module.Basis ι ℝ (LeftInvariantDerivation I G)) :
    CompleteSpace (LieSmoothSpace I π b) := by
  rw [(withSeminorms I π b).completeSpace_iff]
  intro u hu
  have hcau (w : List ι) : CauchySeq fun n ↦ (wordAction I π b w (u n).toSmooth : V) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu w.length ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmn := hN m hm n hn
    rw [seminormFamily_apply] at hmn
    rw [dist_eq_norm, ← Submodule.coe_sub, ← map_sub, ← toSmooth_sub]
    exact (norm_wordAction_le_wordSeminorm b le_rfl _).trans_lt hmn
  choose z hz using fun w ↦ cauchySeq_tendsto_of_complete (hcau w)
  have hv : Tendsto (fun n ↦ ((u n).toSmooth : V)) atTop (𝓝 (z [])) := by
    simpa only [wordAction_nil, one_apply_eq_self] using hz []
  have hvs := isLieSmoothVector_of_cauchySeq b hcau hv
  have hw (w : List ι) :
      (wordAction I π b w ⟨z [], (mem_lieSmoothVectors I π).2 hvs⟩ : V) = z w := by
    induction w with
    | nil =>
      rw [wordAction_nil, one_apply_eq_self]
    | cons j w ih =>
      rw [wordAction_cons, mul_apply_eq_comp, coe_lieSmoothVectorsDerivative_apply]
      exact lieDerivative_eq_of_tendsto (b j)
        (fun n ↦ (mem_lieSmoothVectors I π).1 (wordAction I π b w (u n).toSmooth).property)
        (ih ▸ hz w) (by
          simpa only [wordAction_cons, mul_apply_eq_comp, coe_lieSmoothVectorsDerivative_apply]
            using hz (j :: w))
  let v : lieSmoothVectors I π := ⟨z [], (mem_lieSmoothVectors I π).2 hvs⟩
  have hv : (ofSmooth v : LieSmoothSpace I π b).toSmooth = v := rfl
  refine ⟨ofSmooth v, tendsto_nhds_of_forall_tendsto_wordAction fun w ↦ ?_⟩
  rw [hv, hw]
  exact hz w

/-- **The smooth vectors are complete.** For a representation of a real Lie group by continuous
operators on a Banach space and a family `X` of left-invariant derivations spanning the Lie algebra,
the smooth vectors with the topology of the word seminorms of `X` are complete. Since
`LieSmoothSpace I π X` is metrizable and, under these hypotheses, locally convex over `ℝ`, it is a
Fréchet space. -/
theorem completeSpace [CompleteSpace V] [Fintype ι] [NormedAlgebra ℝ 𝕜]
    [IsScalarTower ℝ 𝕜 V] {X : ι → LeftInvariantDerivation I G}
    (hX : Submodule.span ℝ (range X) = ⊤) :
    CompleteSpace (LieSmoothSpace I π X) := by
  let b := Module.finBasis ℝ (LeftInvariantDerivation I G)
  have := completeSpace_basis (π := π) b
  let e := changeFamilyCLE I π (X := X) (Y := ⇑b) (by rw [hX, b.span_eq])
  exact (completeSpace_congr (e := e.toEquiv) e.isUniformEmbedding).2 this

end LieSmoothSpace

end ContRepresentation
