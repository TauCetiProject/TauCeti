/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Basic

/-!
# Primitive matrices form a closed and open set

Let `O` be an open and compact subring of a Hausdorff topological ring `A` whose units are open
in `O`, as for the integers of a finite product of nonarchimedean local fields. The primitive
matrices over `A`, the images of unimodular frames over `O` (integral matrices with an integral
left inverse), form a closed and open set (`Matrix.isClopen_image_map_unimodularFrames`).

## Formalization source

`New.isClopen_setOf_isPrimitiveMatrix` in `leanprover-community/riemann-hypothesis` at
`bc0e48a9c6`, `src/New/Determinant/Exchange/MatchingPartners.lean`, Apache 2.0, which descends
from `lsernau/grh-lean`. There the openness of the units comes from a topologically nilpotent
uniformizer; here it is a hypothesis on `O`.
-/

public section

namespace Matrix

open TauCeti (unimodularFrames mem_unimodularFrames_iff)

variable {A m k : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
  [Fintype m] [Finite k] [DecidableEq k]

/-- Let `O` be an open and compact subring of `A` whose units form an open subset of `O`, as for
the integers of a finite product of nonarchimedean local fields. Then the primitive `m × k`
matrices, the images of unimodular frames over `O`, form a closed and open subset of the
matrices over `A`. -/
theorem isClopen_image_map_unimodularFrames {O : Subring A} (hOo : IsOpen (O : Set A))
    (hOc : IsCompact (O : Set A)) (hU : IsOpen {u : O | IsUnit u}) :
    IsClopen ((fun U : Matrix m k O ↦ U.map O.subtype) '' unimodularFrames O m k) := by
  have : CompactSpace O := isCompact_iff_compactSpace.mp hOc
  have := Fintype.ofFinite k
  have hemb : Topology.IsOpenEmbedding fun U : Matrix m k O ↦ U.map O.subtype :=
    (hOo.isOpenEmbedding_subtypeVal.matrix_map)
  -- The frames over `O` are the projection of the compact set of pairs `(U, L)` with `L U = 1`.
  have hclosed : IsClosed (unimodularFrames O m k) := by
    have hK : IsCompact {p : Matrix m k O × Matrix k m O | p.2 * p.1 = 1} :=
      (isClosed_eq (by fun_prop) continuous_const).isCompact
    have himage : unimodularFrames O m k = Prod.fst '' {p : Matrix m k O × Matrix k m O |
        p.2 * p.1 = 1} := by
      ext U
      simp [mem_unimodularFrames_iff]
    rw [himage]
    exact (hK.image continuous_fst).isClosed
  -- If `L U = 1`, then `L V` has unit determinant, hence `V` a left inverse, for `V` near `U`.
  have hopen : IsOpen (unimodularFrames O m k) := by
    refine isOpen_iff_mem_nhds.mpr fun U hU' ↦ ?_
    obtain ⟨L, hL⟩ := mem_unimodularFrames_iff.mp hU'
    have hdet : {V : Matrix m k O | IsUnit (L * V).det} ∈ nhds U :=
      (hU.preimage (by fun_prop)).mem_nhds (by simp [hL])
    filter_upwards [hdet] with V hV
    refine mem_unimodularFrames_iff.mpr ⟨(L * V)⁻¹ * L, ?_⟩
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hV]
  exact ⟨(hclosed.isCompact.image hemb.continuous).isClosed, hemb.isOpenMap _ hopen⟩

end Matrix
