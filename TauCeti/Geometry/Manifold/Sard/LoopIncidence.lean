/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sard.Transversality.Basic

/-!
# Generic loops meet a family of surfaces in codimension one

Let `X` be a four-manifold and `u : M → D → X` a smooth family of maps from a surface `D` to `X`,
parametrized by a manifold `M` of dimension `d`. Its universal curve `(m, z) ↦ u m z` has
dimension `d + 2`, so meeting a fixed loop, of dimension one, is a condition of codimension one
on the members of the family: for a generic loop, the pairs of a member and a point at which it
meets the loop form a manifold of dimension `d - 1`, and when `d = 0` no member meets it. This is
the dimension count behind loop insertions in counts of pseudoholomorphic curves, as point
constraints are behind point insertions
(`MDifferentiable.isNullSet_setOf_exists_finset_forall_mem_range_of_finrank_eq_four`).

The loops are the slices `Γ (·, l)` of a smooth family `Γ : T × L → X`, where `T` is a manifold
of dimension one, such as a circle, and `l` runs over a manifold `L` of parameters. The family is
assumed to be transverse to the universal curve. This holds, for instance, when the family is a
submersion in the parameter wherever it meets the universal curve, that is, when the differential
of `l ↦ Γ (t, l)` is surjective there. On a normed space, every loop `γ₀` gives such a family
`Γ (t, l) = l + γ₀ t`, parametrized by its translates. For all parameters `l`
outside a null set of `L`:

* when `d = 0`, the loop `Γ (·, l)` meets no member of the family
  (`ContMDiff.isNullSet_setOf_exists_apply_eq_apply_of_finrank_eq_four`); in particular a generic
  loop avoids a countable family of curves of index zero, such as embedded square-zero tori and
  exceptional spheres;
* the loop incidence set `{(t, (m, z)) | Γ (t, l) = u m z}` is a manifold of dimension `d - 1`,
  embedded in `T × (M × D)`
  (`ContMDiff.isNullSet_setOf_not_exists_isManifold_isSmoothEmbedding_of_finrank_eq_four`).

Both follow from parametric transversality to the universal curve
(`ContMDiff.isNullSet_setOf_exists_eq_of_finrank_add_lt` and
`ContMDiff.isNullSet_setOf_not_exists_isManifold_isSmoothEmbedding`), which needs no embedding
hypothesis on the universal curve.

## Main results

* `ContMDiff.isNullSet_setOf_exists_apply_eq_apply_of_finrank_eq_four`: generic loops miss every
  member of a zero-dimensional family of surfaces in a four-manifold.
* `ContMDiff.isNullSet_setOf_not_exists_isManifold_isSmoothEmbedding_of_finrank_eq_four`: for
  generic loops, the incidence set with a `d`-dimensional family of surfaces in a four-manifold is
  an embedded manifold of dimension `d - 1`.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., American
  Mathematical Society Colloquium Publications 52, 2012, Chapter 6 (evaluation maps as
  pseudocycles and the dimension count for homology constraints).
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ F HF} [IF.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HF M] [SecondCountableTopology M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ G HG} [IG.Boundaryless]
  {D : Type*} [TopologicalSpace D] [ChartedSpace HG D] [SecondCountableTopology D]
  {ET : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET]
  {HT : Type*} [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT} [IT.Boundaryless]
  {T : Type*} [TopologicalSpace T] [ChartedSpace HT T] [SecondCountableTopology T]
  {EL : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL]
  [MeasurableSpace EL] [BorelSpace EL]
  {HL : Type*} [TopologicalSpace HL] {IL : ModelWithCorners ℝ EL HL} [IL.Boundaryless]
  {L : Type*} [TopologicalSpace L] [ChartedSpace HL L]
  {n : ℕ∞ω} [IsManifold I n X] [IsManifold IF n M] [IsManifold IG n D] [IsManifold IT n T]
  [IsManifold IL n L] {u : M → D → X} {Γ : T × L → X}

/-- **Generic loops miss a zero-dimensional family of surfaces.** Let `u` be a `C^n` family of
maps from a surface to a four-manifold `X`, parametrized by a zero-dimensional manifold `M`, and
let `Γ : T × L → X` be a `C^n` family of loops, `n ≥ 1`, with `T` of dimension one, transverse to
the universal curve `(m, z) ↦ u m z`. Then the parameters `l` for which the
loop `Γ (·, l)` meets some member `u m` form a null set of `L`. -/
theorem _root_.ContMDiff.isNullSet_setOf_exists_apply_eq_apply_of_finrank_eq_four
    (hΓ : ContMDiff (IT.prod IL) I n Γ) (hu : ContMDiff (IF.prod IG) I n (uncurry u))
    (hn : 1 ≤ n) (hE : finrank ℝ E = 4) (hG : finrank ℝ G = 2) (hT : finrank ℝ ET = 1)
    (hF : finrank ℝ F = 0)
    (htrans : ∀ p : (T × L) × (M × D), Γ p.1 = uncurry u p.2 →
      (mfderiv (IT.prod IL) I Γ p.1).range ⊔
        (((tangentSpaceCast I (uncurry u p.2) (Γ p.1)).toContinuousLinearMap).comp
          (mfderiv (IF.prod IG) I (uncurry u) p.2)).range = ⊤) :
    IsNullSet IL {l | ∃ t m z, Γ (t, l) = u m z} := by
  refine (hΓ.isNullSet_setOf_exists_eq_of_finrank_add_lt hu hn
    (by rw [finrank_prod, hE, hG, hT, hF]; norm_num) htrans).mono ?_
  rintro l ⟨t, m, z, h⟩
  exact ⟨(t, (m, z)), h⟩

/-- **Generic loops meet a family of surfaces in codimension one.** Let `u` be a `C^n` family of
maps from a surface to a four-manifold `X`, parametrized by a manifold `M` of dimension `d`, with
`d ≤ n` and `1 ≤ n`, and let `Γ : T × L → X` be a `C^n` family of loops, with `T` of dimension one,
transverse to the universal curve `(m, z) ↦ u m z`. Then for all parameters `l`
outside a null set of `L`, the loop incidence set `{(t, (m, z)) | Γ (t, l) = u m z}` is a `C^n`
manifold of dimension `d - 1`, embedded in `T × (M × D)`. -/
theorem _root_.ContMDiff.isNullSet_setOf_not_exists_isManifold_isSmoothEmbedding_of_finrank_eq_four
    (hΓ : ContMDiff (IT.prod IL) I n Γ) (hu : ContMDiff (IF.prod IG) I n (uncurry u))
    (hn : 1 ≤ n) (hk : (finrank ℝ F : ℕ∞ω) ≤ n) (hE : finrank ℝ E = 4) (hG : finrank ℝ G = 2)
    (hT : finrank ℝ ET = 1)
    (htrans : ∀ p : (T × L) × (M × D), Γ p.1 = uncurry u p.2 →
      (mfderiv (IT.prod IL) I Γ p.1).range ⊔
        (((tangentSpaceCast I (uncurry u p.2) (Γ p.1)).toContinuousLinearMap).comp
          (mfderiv (IF.prod IG) I (uncurry u) p.2)).range = ⊤) :
    IsNullSet IL {l | ¬ ∃ cs : ChartedSpace (Fin (finrank ℝ F - 1) → ℝ)
        {p : T × (M × D) // Γ (p.1, l) = uncurry u p.2},
      letI := cs
      IsManifold 𝓘(ℝ, Fin (finrank ℝ F - 1) → ℝ) n
        {p : T × (M × D) // Γ (p.1, l) = uncurry u p.2} ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (finrank ℝ F - 1) → ℝ) (IT.prod (IF.prod IG)) n
        (Subtype.val : {p : T × (M × D) // Γ (p.1, l) = uncurry u p.2} → T × (M × D))} := by
  -- The expected dimension `dim T + dim (M × D) - dim X` is `d - 1`.
  have hdim : finrank ℝ ET + finrank ℝ (F × G) - finrank ℝ E = finrank ℝ F - 1 := by
    rw [finrank_prod, hE, hG, hT]
    omega
  have hk' : ((finrank ℝ ET + finrank ℝ (F × G) - finrank ℝ E + 1 : ℕ) : ℕ∞ω) ≤ n := by
    rw [hdim]
    rcases Nat.eq_zero_or_pos (finrank ℝ F) with hF | hF
    · rwa [hF, Nat.zero_sub, zero_add, Nat.cast_one]
    · rwa [Nat.sub_add_cancel hF]
  rw [← hdim]
  exact hΓ.isNullSet_setOf_not_exists_isManifold_isSmoothEmbedding hu hk' htrans

end TauCeti
