/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.Adjunction
import TauCeti.Geometry.Symplectic.JHolomorphic.IntersectionPositivity.Global

/-!
# The adjunction inequality for immersed curves

Let `N` be a closed connected four-manifold with an almost complex structure `J`, oriented by `J`,
and let `u : S → N` be an immersed `J`-holomorphic curve from a closed connected Riemann surface, in
the class `A = u_*[S]`, with finitely many double points. The double points may be tangencies of
any order. This file proves that

`c₁(u) + n ≤ χ(S) + A · A`,

where `n` is the number of ordered double points, the pairs `(x, y)` with `x ≠ y` and `u x = u y`
(`TauCeti.curveChernNumber_add_ncard_doublePoints_le_eulerChar_add_intersectionForm`). It follows
that `c₁(u) = χ(S) + A · A` exactly when `u` is injective, that is, an embedding
(`TauCeti.curveChernNumber_eq_eulerChar_add_intersectionForm_iff_injective`).

In the adjunction formula for immersed curves
(`TauCeti.curveChernNumber_eq_eulerChar_add_intersectionForm_sub_sum`) the defect
`χ(S) + A · A - c₁(u)` is the sum of the intersection indices of `u` with itself at its ordered
double points, and each of these is a positive integer by positivity of intersections
(`TauCeti.intersectionIndex_pos_of_isPseudoholomorphic`).

Every simple closed curve that is an immersion has finitely many double points
(`TauCeti.IsSomewhereInjective.finite_doublePoints`), and so has every immersion with transverse
double points, for which the defect is exactly `n`
(`TauCeti.curveChernNumber_eq_eulerChar_add_intersectionForm_sub_two_mul_ncard`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.6 and Appendix E.
-/

public section

noncomputable section

open AlgebraicTopology Module Set Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure TauCeti.Manifold

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [CompactSpace S] [PreconnectedSpace S] [Nonempty S]
  {E N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless]
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N] [ChartedSpace E N]
  [IsManifold I ∞ N] {J : SmoothAlmostComplexStructure I N}
  {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯} (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
  (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')]

include hJu

/-- **The adjunction inequality for immersed curves.** Let `u : S → N` be an immersed
pseudoholomorphic curve with finitely many double points, not necessarily transverse, from a
nonempty closed connected Riemann surface, in the class `A` of a closed connected almost complex
four-manifold, oriented by its almost complex structure. Then `c₁(u) + n ≤ χ(S) + A · A`, where `n`
is the number of ordered pairs of distinct points of `S` with the same image. -/
theorem curveChernNumber_add_ncard_doublePoints_le_eulerChar_add_intersectionForm
    (hE : finrank ℝ E = 4) (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I u x))
    (hD : {q : S × S | q.1 ≠ q.2 ∧ u q.1 = u q.2}.Finite) :
    let oS := complexHomologicalOrientation S
    let oN := (J.orientation hE).toHomologicalOrientation hE
    let f : C(S, N) := ⟨u, u.contMDiff.continuous⟩
    curveChernNumber G' J u + {q : S × S | q.1 ≠ q.2 ∧ u q.1 = u q.2}.ncard ≤ eulerChar S +
      oN.intersectionForm hE rfl (oS.mapFundamentalClass Complex.finrank_real_complex f)
        (oS.mapFundamentalClass Complex.finrank_real_complex f) := by
  let _ : ChartedSpace (ℂ × ℂ) (S × S) := prodChartedSpace ℂ S ℂ S
  intro oS oN f
  have hu : ContMDiff 𝓘(ℝ, ℂ) I 1 f := u.contMDiff.of_le (by simp)
  rw [curveChernNumber_eq_eulerChar_add_intersectionForm_sub_sum hJu G' hE himm hD, sub_add,
    ncard_eq_toFinset_card _ hD, Finset.cast_card]
  refine sub_le_self _ (sub_nonneg.2 (Finset.sum_le_sum fun q hq ↦ Order.one_le_iff_pos.2 ?_))
  have hq' := hD.mem_toFinset.1 hq
  refine intersectionIndex_pos_of_isPseudoholomorphic hE f hu hJu f hu hJu hq'.2 ?_
  -- Near an off-diagonal point all coincidences are double points, and these are finitely many.
  filter_upwards [nhdsNE_le_cofinite q hD.compl_mem_cofinite,
    mem_nhdsWithin_of_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds hq'.1)] with p hp hpd h
  exact hp ⟨hpd, h⟩

/-- **Equality in the adjunction inequality characterizes embeddings.** Let `u : S → N` be an
immersed pseudoholomorphic curve with finitely many double points, not necessarily transverse, from
a nonempty closed connected Riemann surface, in the class `A` of a closed connected almost complex
four-manifold, oriented by its almost complex structure. Then `c₁(u) = χ(S) + A · A` if and only if
`u` is injective. Being an immersion of a compact surface, `u` is then an embedding. -/
theorem curveChernNumber_eq_eulerChar_add_intersectionForm_iff_injective
    (hE : finrank ℝ E = 4) (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I u x))
    (hD : {q : S × S | q.1 ≠ q.2 ∧ u q.1 = u q.2}.Finite) :
    let oS := complexHomologicalOrientation S
    let oN := (J.orientation hE).toHomologicalOrientation hE
    let f : C(S, N) := ⟨u, u.contMDiff.continuous⟩
    curveChernNumber G' J u = eulerChar S +
      oN.intersectionForm hE rfl (oS.mapFundamentalClass Complex.finrank_real_complex f)
        (oS.mapFundamentalClass Complex.finrank_real_complex f) ↔ Function.Injective u := by
  let _ : ChartedSpace (ℂ × ℂ) (S × S) := prodChartedSpace ℂ S ℂ S
  intro oS oN f
  refine ⟨fun h x y hxy ↦ by_contra fun hne ↦ ?_, fun hinj ↦ ?_⟩
  · have hle := curveChernNumber_add_ncard_doublePoints_le_eulerChar_add_intersectionForm hJu G'
      hE himm hD
    have h0 : {q : S × S | q.1 ≠ q.2 ∧ u q.1 = u q.2}.ncard = 0 := by
      dsimp only at hle
      lia
    exact eq_empty_iff_forall_notMem.1 ((ncard_eq_zero hD).1 h0) (x, y) ⟨hne, hxy⟩
  · have h0 : hD.toFinset = ∅ := hD.toFinset_eq_empty.2
      (eq_empty_of_forall_notMem fun q hq ↦ hq.1 (hinj hq.2))
    simpa [h0] using
      curveChernNumber_eq_eulerChar_add_intersectionForm_sub_sum hJu G' hE himm hD

end TauCeti
