/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Basic
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Topology.Algebra.Monoid.CompactUnits
import TauCeti.Topology.Instances.Matrix.FromRows

/-!
# Primitive matrices form a closed and open set

Let `O` be an open and compact subring of a Hausdorff topological ring `A` whose units are open
in `O`, as for the integers of a finite product of nonarchimedean local fields. The primitive
matrices over `A`, the images of unimodular frames over `O` (integral matrices with an integral
left inverse), form a closed and open set (`TauCeti.isClopen_image_map_unimodularFrames`). This
combines two facts about frames over a topological ring: they form a closed set when the ring is
compact Hausdorff (`TauCeti.isClosed_unimodularFrames`), and an open set when its units are open
(`TauCeti.isOpen_unimodularFrames`).

Over a compact ring with open units, the matrices that are the last rows of the inverse of an
invertible matrix also form a closed and open set (`Matrix.isClopen_setOf_exists_toRows₂_inv_eq`),
and so do their images over a topological ring containing it as an open subring
(`Matrix.isClopen_setOf_exists_map_toRows₂_inv_eq`).

## Formalization source

`New.isClopen_setOf_isPrimitiveMatrix` in `leanprover-community/riemann-hypothesis` at
`bc0e48a9c6`, `src/New/Determinant/Exchange/MatchingPartners.lean`, Apache 2.0, which descends
from `lsernau/grh-lean`. There the openness of the units comes from a topologically nilpotent
uniformizer; here it is a hypothesis on `O`.
-/

public section

open Matrix

namespace TauCeti

section Frames

variable {R m k : Type*} [TopologicalSpace R] [Fintype m] [DecidableEq k]

/-- Over a compact Hausdorff topological ring, the unimodular frames form a closed set: they are
the projection of the compact set of pairs `(U, L)` with `L * U = 1`. -/
theorem isClosed_unimodularFrames [Ring R] [IsTopologicalRing R] [CompactSpace R] [T2Space R] :
    IsClosed (unimodularFrames R m k) := by
  have hK : IsCompact {p : Matrix m k R × Matrix k m R | p.2 * p.1 = 1} :=
    (isClosed_eq (by fun_prop) continuous_const).isCompact
  have himage : unimodularFrames R m k = Prod.fst '' {p : Matrix m k R × Matrix k m R |
      p.2 * p.1 = 1} := by
    ext U
    simp [mem_unimodularFrames_iff]
  rw [himage]
  exact (hK.image continuous_fst).isClosed

/-- Over a topological commutative ring whose units form an open set, the unimodular frames form
an open set: if `L * U = 1`, then `L * V` has unit determinant, hence `V` a left inverse, for `V`
near `U`. -/
theorem isOpen_unimodularFrames [CommRing R] [IsTopologicalRing R] [Finite k]
    (hU : IsOpen {u : R | IsUnit u}) : IsOpen (unimodularFrames R m k) := by
  have := Fintype.ofFinite k
  refine isOpen_iff_mem_nhds.mpr fun U hU' ↦ ?_
  obtain ⟨L, hL⟩ := mem_unimodularFrames_iff.mp hU'
  have hdet : {V : Matrix m k R | IsUnit (L * V).det} ∈ nhds U :=
    (hU.preimage (by fun_prop)).mem_nhds (by simp [hL])
  filter_upwards [hdet] with V hV
  refine mem_unimodularFrames_iff.mpr ⟨(L * V)⁻¹ * L, ?_⟩
  rw [Matrix.mul_assoc, nonsing_inv_mul _ hV]

end Frames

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
  have hemb : Topology.IsOpenEmbedding fun U : Matrix m k O ↦ U.map O.subtype :=
    (hOo.isOpenEmbedding_subtypeVal.matrix_map)
  exact ⟨(isClosed_unimodularFrames.isCompact.image hemb.continuous).isClosed,
    hemb.isOpenMap _ (isOpen_unimodularFrames hU)⟩

end TauCeti

namespace Matrix

/-- Over a compact topological commutative ring whose units form an open set, the matrices that are
the last rows of the inverse of an invertible matrix form a closed and open set. -/
theorem isClopen_setOf_exists_toRows₂_inv_eq {R a b : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [CompactSpace R] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (hU : IsOpen {u : R | IsUnit u}) :
    IsClopen {X : Matrix a (b ⊕ a) R | ∃ g : GL (b ⊕ a) R, g⁻¹.val.toRows₂ = X} := by
  -- These `X` are the projection, along the compact space of matrices `Y`, of the closed and open
  -- set of pairs `(X, Y)` such that the matrix with first rows `Y` and last rows `X` is invertible.
  let S : Set (Matrix a (b ⊕ a) R × Matrix b (b ⊕ a) R) := {p | IsUnit (fromRows p.2 p.1).det}
  have hS : IsClopen S :=
    IsClopen.preimage ⟨isClosed_setOf_isUnit_of_isOpen hU, hU⟩
      (continuous_snd.matrix_fromRows continuous_fst).matrix_det
  have h : {X : Matrix a (b ⊕ a) R | ∃ g : GL (b ⊕ a) R, g⁻¹.val.toRows₂ = X} =
      Prod.fst '' S := by
    ext X
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨(g⁻¹.val.toRows₂, g⁻¹.val.toRows₁), ?_, rfl⟩
      simpa only [S, Set.mem_ofPred_eq, fromRows_toRows] using isUnits_det_units g⁻¹
    · rintro ⟨⟨X, Y⟩, hp, rfl⟩
      exact ⟨(nonsingInvUnit _ hp)⁻¹, by simp [nonsingInvUnit]⟩
  rw [h]
  exact ⟨isClosedMap_fst_of_compactSpace _ hS.isClosed, isOpenMap_fst _ hS.isOpen⟩

/-- Let `O` be an open and compact subring, with open units, of a topological commutative ring `A`.
The matrices over `A` that are the last rows of the inverse of an invertible matrix over `O` form a
closed and open set. -/
theorem isClopen_setOf_exists_map_toRows₂_inv_eq {A a b : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {O : Subring A}
    (hOo : IsOpen (O : Set A)) (hOc : IsCompact (O : Set A)) (hU : IsOpen {u : O | IsUnit u}) :
    IsClopen {x : Matrix a (b ⊕ a) A |
      ∃ g : GL (b ⊕ a) O, g⁻¹.val.toRows₂.map Subtype.val = x} := by
  have : CompactSpace O := isCompact_iff_compactSpace.mp hOc
  have h : {x : Matrix a (b ⊕ a) A | ∃ g : GL (b ⊕ a) O, g⁻¹.val.toRows₂.map Subtype.val = x} =
      (fun X : Matrix a (b ⊕ a) O ↦ X.map Subtype.val) ''
        {X | ∃ g : GL (b ⊕ a) O, g⁻¹.val.toRows₂ = X} := by
    ext x
    simp
  have hC := isClopen_setOf_exists_toRows₂_inv_eq (a := a) (b := b) hU
  rw [h]
  have hOcl : IsClosed (O : Set A) := O.toAddSubgroup.isClosed_of_isOpen hOo
  exact ⟨hOcl.isClosedEmbedding_subtypeVal.matrix_map.isClosedMap _ hC.isClosed,
    hOo.isOpenEmbedding_subtypeVal.matrix_map.isOpenMap _ hC.isOpen⟩

end Matrix
