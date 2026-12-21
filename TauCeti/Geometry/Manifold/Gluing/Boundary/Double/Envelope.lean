/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Gluing.Boundary.Double
import TauCeti.Geometry.Manifold.Boundary.Collar.Existence
import TauCeti.Geometry.Manifold.RegularValue.Scalar.RegularDomain
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Boundary
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

/-!
# Compact envelopes of compact sets

Every compact subset `K` of a Hausdorff, σ-compact smooth manifold `N` without boundary, of
dimension `n + 1`, lies in the source of a smooth partial diffeomorphism from `N` onto an open
subset of a compact Hausdorff smooth manifold without boundary
(`IsCompact.exists_partialDiffeomorph_compactSpace`). Statements about maps into a compact target,
such as the transversality homotopy theorem, thereby transfer to maps into `N` whose image has
compact closure.

## Main results

* `IsCompact.exists_partialDiffeomorph_compactSpace`: the compact envelope of a compact set.

## Implementation notes

`K` lies in the strict sublevel `{f < c}` of a smooth function `f` at a regular value `c` whose
sublevel `W = {f ≤ c}` is compact (`IsCompact.exists_isRegularValue_isCompact_setOfPred_le`). The
sublevel is a compact manifold with boundary, modelled on the half-space, with interior `{f < c}`
(`TauCeti.isManifold_scalarRegularSublevel`, `TauCeti.interior_scalarRegularSublevel`), and has a
smooth collar (`TauCeti.SmoothCollar.nonempty_smoothCollar`). The envelope is its double `D(W)`,
a compact manifold without boundary (`TauCeti.SmoothCollar.isManifold_double`). The partial
diffeomorphism is the inverse of the inclusion of the interior of `W` into `N`, followed by the
first inclusion of that interior into `D(W)`. Both are injective local diffeomorphisms, by the
inverse function theorem (`TauCeti.isLocalDiffeomorph_comp_subtypeVal_interior`): the inclusions
of `W` into `N` and into `D(W)` have invertible derivatives
(`TauCeti.isInvertible_mfderiv_subtypeVal_scalarRegularSublevel`,
`TauCeti.SmoothCollar.isInvertible_mfderiv_double_inl`). A point of `N` is added to `K` so that
the interior of `W` is nonempty, as the inverse of an injective local diffeomorphism requires; an
empty `N` has the empty double as envelope.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Proposition 2.28 (exhaustion functions), Theorem 6.10 (Sard) and Theorem 9.29
  (doubles).
-/

public section

open Set Function Module
open scoped Manifold ContDiff Topology

namespace TauCeti

universe u

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type u} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [SigmaCompactSpace N] {n : ℕ}

/-- The partial diffeomorphism between two empty manifolds. -/
private def partialDiffeomorphOfIsEmpty {E' H' P : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') [TopologicalSpace P]
    [ChartedSpace H' P] [IsEmpty N] [IsEmpty P] : PartialDiffeomorph I J N P ∞ where
  toFun := isEmptyElim
  invFun := isEmptyElim
  source := univ
  target := univ
  map_source' x := isEmptyElim x
  map_target' y := isEmptyElim y
  left_inv' x := isEmptyElim x
  right_inv' y := isEmptyElim y
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun x := isEmptyElim x
  contMDiffOn_invFun y := isEmptyElim y

/-- **Compact envelopes.** Every compact subset `K` of a Hausdorff, σ-compact smooth manifold `N`
without boundary, modelled on a space of dimension `n + 1`, lies in the source of a smooth partial
diffeomorphism from `N` to a compact Hausdorff smooth manifold `P` without boundary, modelled on
`ℝⁿ⁺¹`. -/
theorem _root_.IsCompact.exists_partialDiffeomorph_compactSpace {K : Set N}
    (hK : IsCompact K) (hn : finrank ℝ E = n + 1) :
    ∃ (P : Type u) (_ : TopologicalSpace P) (_ : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) P),
      IsManifold (𝓡 (n + 1)) ∞ P ∧ CompactSpace P ∧ T2Space P ∧
        ∃ Φ : PartialDiffeomorph I (𝓡 (n + 1)) N P ∞, K ⊆ Φ.source := by
  -- A point of `N`, if there is one, added to `K` makes the interior of the sublevel nonempty.
  obtain ⟨t, ht, htne⟩ : ∃ t : Set N, IsCompact t ∧ (Nonempty N → t.Nonempty) :=
    (isEmpty_or_nonempty N).elim (fun _ ↦ ⟨∅, isCompact_empty, fun ⟨x⟩ ↦ isEmptyElim x⟩)
      fun ⟨x⟩ ↦ ⟨{x}, isCompact_singleton, fun _ ↦ singleton_nonempty x⟩
  obtain ⟨f, c, hreg, hcpt, hKc⟩ :=
    (hK.union ht).exists_isRegularValue_isCompact_setOfPred_le (I := I)
  have hm : (1 : ℕ∞ω) ≤ ∞ := by simp
  let : ChartedSpace (EuclideanHalfSpace (n + 1)) {x | f x ≤ c} :=
    scalarRegularSublevelChartedSpace (f.contMDiff.of_le hm) hreg hn
  have : IsManifold (𝓡∂ (n + 1)) ∞ {x | f x ≤ c} :=
    isManifold_scalarRegularSublevel hreg hn hm f.contMDiff
  have : CompactSpace {x | f x ≤ c} := isCompact_iff_compactSpace.1 hcpt
  obtain ⟨col⟩ := nonempty_smoothCollar (n := n) (M := {x | f x ≤ c})
  let := col.doubleChartedSpace
  have := col.isManifold_double
  refine ⟨BoundaryDouble n {x | f x ≤ c}, inferInstance, inferInstance, this, inferInstance,
    inferInstance, ?_⟩
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨partialDiffeomorphOfIsEmpty _, subset_univ _⟩
  have hmem (y : {x | f x ≤ c}) (hy : f y < c) : y ∈ (𝓡∂ (n + 1)).interior {x | f x ≤ c} :=
    (interior_scalarRegularSublevel hreg hn hm f.contMDiff).ge hy
  -- The inclusion of the interior of the sublevel into `N`.
  let ι : (𝓡∂ (n + 1)).interior {x | f x ≤ c} → N := fun x ↦ x.val.val
  have hι : IsLocalDiffeomorph (𝓡 (n + 1)) I ∞ ι :=
    isLocalDiffeomorph_comp_subtypeVal_interior
      (contMDiff_subtypeVal_scalarRegularSublevel hreg hn hm f.contMDiff) hm fun x _ ↦
        isInvertible_mfderiv_subtypeVal_scalarRegularSublevel (f.contMDiff.of_le hm) hreg hn x
  obtain ⟨x₀, hx₀⟩ := htne hN
  have hx₀c : f x₀ < c := hKc (mem_union_right _ hx₀)
  have : Nonempty ((𝓡∂ (n + 1)).interior {x | f x ≤ c}) := ⟨⟨⟨x₀, hx₀c.le⟩, hmem _ hx₀c⟩⟩
  have hιinj : Injective ι := fun x y h ↦ Subtype.ext (Subtype.ext h)
  let Ψ := (hι.isLocalDiffeomorphOn univ).partialDiffeomorphOfInjOn isOpen_univ hιinj.injOn
  -- The first inclusion of the interior into the double.
  let κ : (𝓡∂ (n + 1)).interior {x | f x ≤ c} → BoundaryDouble n {x | f x ≤ c} :=
    fun x ↦ BoundaryDouble.inl x.val
  have hκ : IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ κ :=
    isLocalDiffeomorph_comp_subtypeVal_interior col.contMDiff_double_inl hm fun x _ ↦
      col.isInvertible_mfderiv_double_inl hm x
  have hκinj : Injective κ := fun x y h ↦ Subtype.ext (BoundaryDouble.inl_inj.1 h)
  let Λ := (hκ.isLocalDiffeomorphOn univ).partialDiffeomorphOfInjOn isOpen_univ hκinj.injOn
  refine ⟨Ψ.symm.trans Λ, fun x hx ↦ ?_⟩
  have hxc : f x < c := hKc (mem_union_left _ hx)
  rw [PartialDiffeomorph.trans_source]
  constructor
  · rw [PartialDiffeomorph.symm_toPartialEquiv, PartialEquiv.symm_source,
      IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target]
    exact ⟨⟨⟨x, hxc.le⟩, hmem _ hxc⟩, mem_univ _, rfl⟩
  · rw [mem_preimage, IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source]
    exact mem_univ _

end TauCeti
