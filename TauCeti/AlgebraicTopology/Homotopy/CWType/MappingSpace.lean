/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.CWType
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.AlgebraicTopology.Homotopy.CWType.Polyhedron
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.NormedSpace
import TauCeti.Topology.CompactOpen
import TauCeti.Topology.MappingSpace.Evaluation

/-!
# Mapping spaces out of a compact space have CW type

If `X` is compact and `Y` has the homotopy type of a CW complex, then so does the space `C(X, Y)` of
continuous maps with the compact-open topology (`ContinuousMap.cwType`, MilnoR.comp vs theorem). No
separation axiom is needed on `X` or on `Y`.

The space `Y` is dominated by an open subset `U` of a real normed space `E`
(`TauCeti.CWType.exists_isOpen_homotopic_id`), so `C(X, Y)` is dominated by `C(X, U)`, which is an
open subset of the normed space `C(X, E)` and hence dominated by a polyhedron `|K|`. Lifting
`|K| → C(X, Y)` through a weak homotopy equivalence `|P| → C(X, Y)` from another polyhedron then
shows that the latter is a homotopy equivalence.

## Main results

* `TauCeti.CWType.exists_isOpen_homotopic_id`: a space of CW type is dominated by an open subset of
  a real normed space.
* `ContinuousMap.cwType`: mapping spaces from a compact space to a space of CW type have CW type.

## References

* J. Milnor, *On spaces having the homotopy type of a CW-complex*, Trans. Amer. Math. Soc. 90
  (1959), 272–280, Theorem 3.
-/

public section

open AbstractSimplicialComplex (Realization)
open ContinuousMap

universe u v

/-- **Spaces of CW type are dominated by open subsets of normed spaces.** If `Y` has CW type, there
are an open subset `U` of a real normed space and maps `i : Y → U` and `r : U → Y` with
`r ∘ i ≃ id`. -/
theorem TauCeti.CWType.exists_isOpen_homotopic_id (Y : Type u) [TopologicalSpace Y] [CWType Y] :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (U : Set E) (_ : IsOpen U)
      (i : C(Y, U)) (r : C(U, Y)), (r.comp i).Homotopic (.id Y) := by
  obtain ⟨ι, K, ⟨e⟩⟩ := cwType_iff_exists_homotopyEquiv_realization.1 ‹CWType Y›
  obtain ⟨E, _, _, U, hU, i, r, h⟩ :=
    TauCeti.AbstractSimplicialComplex.exists_isOpen_homotopic_id K
  refine ⟨E, _, ‹_›, U, hU, i.comp e.toFun, e.invFun.comp r, ?_⟩
  exact (((ContinuousMap.Homotopic.refl e.invFun).comp h).comp (.refl e.toFun)).trans e.left_inv

/-- For `X` compact and `Y` of CW type, `C(X, Y)` is dominated by a polyhedron. -/
private theorem exists_realization_homotopic_id (X : Type u) (Y : Type v) [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [TauCeti.CWType Y] :
    ∃ (κ : Type (max u v)) (K : AbstractSimplicialComplex κ) (i : C(C(X, Y), Realization K))
      (r : C(Realization K, C(X, Y))), (r.comp i).Homotopic (.id C(X, Y)) := by
  obtain ⟨E, _, _, U, hU, i, r, ⟨H⟩⟩ := TauCeti.CWType.exists_isOpen_homotopic_id Y
  -- `C(X, Y)` is dominated by `C(X, U)`, an open subspace of the normed space `C(X, E)`.
  let I : C(C(X, Y), C(X, U)) := ⟨i.comp, i.continuous_postcomp⟩
  let R : C(C(X, U), C(X, Y)) := ⟨r.comp, r.continuous_postcomp⟩
  have hRI : (R.comp I).Homotopic (.id C(X, Y)) :=
    -- Both sides of the homotopy are definitionally postcomposition with `r ∘ i` and with `id`.
    ⟨H.postcomp X⟩
  obtain ⟨κ, K, u, v, huv⟩ := (isOpenEmbedding_postcomp (X := X) ⟨_, continuous_subtypeVal⟩
    hU.isOpenEmbedding_subtypeVal).exists_realization_homotopic_id
  have h := ((ContinuousMap.Homotopic.refl R).comp huv).comp (.refl I)
  rw [ContinuousMap.comp_id, ← ContinuousMap.comp_assoc, ContinuousMap.comp_assoc] at h
  exact ⟨κ, K, u.comp I, R.comp v, h.trans hRI⟩

/-- **Milnor's theorem on mapping spaces.** If `X` is compact and `Y` has the homotopy type of a CW
complex, then so does the space of continuous maps `X → Y` with the compact-open topology. -/
instance ContinuousMap.cwType {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [TauCeti.CWType Y] : TauCeti.CWType C(X, Y) := by
  obtain ⟨κ, K, i, r, h⟩ := exists_realization_homotopic_id X Y
  -- A lift of `r` to a polyhedron weakly equivalent to `C(X, Y)`, composed with `i`, is a homotopy
  -- inverse of the weak equivalence.
  obtain ⟨P, _, w, hw⟩ := TauCeti.exists_isWeakHomotopyEquivalence_realization_orderComplex C(X, Y)
  obtain ⟨s, hs⟩ := hw.exists_comp_homotopic r
  have h₁ : (w.comp (s.comp i)).Homotopic (.id _) := (hs.comp (.refl i)).trans h
  have h₂ : ((s.comp i).comp w).Homotopic (.id _) :=
    hw.homotopic_of_comp_homotopic (h₁.comp (.refl w))
  exact ContinuousMap.HomotopyEquiv.cwType ⟨s.comp i, w, h₁, h₂⟩
