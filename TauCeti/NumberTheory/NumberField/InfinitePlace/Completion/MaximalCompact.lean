/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MaximalCompact
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# The standard maximal compact subgroup of `GL ι` at an infinite place

Let `v` be an infinite place of a field `K`, with completion `K_v`, and let `φ_v : K_v → ℂ` be the
extension embedding `NumberField.InfinitePlace.Completion.extensionEmbedding`.
The **standard maximal compact subgroup** of `GL ι (K_v)` is
`NumberField.InfinitePlace.maximalCompact v ι`, the invertible matrices `g` such that `φ_v(g)` is a
unitary complex matrix. Reading `GL ι (K_v)` in `GL ι ℝ` or `GL ι ℂ` through the canonical
isomorphisms of `K_v` with `ℝ` or `ℂ`, it is

* the orthogonal group `O(n)` when `v` is real
  (`NumberField.InfinitePlace.mem_maximalCompact_iff_of_isReal`), because a real matrix is unitary
  in `ℂ` exactly when it is orthogonal;
* the unitary group `U(n)` when `v` is complex
  (`NumberField.InfinitePlace.mem_maximalCompact_iff_of_isComplex`).

These are the compact subgroups `O(2)` and `U(2)` that Jacquet and Langlands fix at the real and
complex places for `GL₂`. In both cases the subgroup is a maximal compact subgroup of `GL ι (K_v)`
(`NumberField.InfinitePlace.maximal_isCompact_maximalCompact`): the isomorphism of `K_v` with `ℝ`
or `ℂ` is an isometry, so it identifies `GL ι (K_v)` with `GL ι ℝ` or `GL ι ℂ` as topological
groups, where the unitary subgroup is maximal compact
(`Matrix.GeneralLinearGroup.maximal_isCompact_unitarySubgroup`).

## Main definitions

* `NumberField.InfinitePlace.maximalCompact v ι`: the subgroup of `g ∈ GL ι (K_v)` with `φ_v(g)`
  unitary.

## Main results

* `NumberField.InfinitePlace.mem_maximalCompact_iff`: membership through the unitary matrices.
* `NumberField.InfinitePlace.mem_maximalCompact_iff_of_isReal`: at a real place it is `O(n)`.
* `NumberField.InfinitePlace.mem_maximalCompact_iff_of_isComplex`: at a complex place it is
  `U(n)`.
* `NumberField.InfinitePlace.maximal_isCompact_maximalCompact`,
  `NumberField.InfinitePlace.isCompact_maximalCompact`: it is a maximal compact subgroup.

## References

* H. Jacquet and R. P. Langlands, *Automorphic forms on `GL(2)`*, Lecture Notes in Math. 114
  (1970), §2, p. 12, for the compact subgroups `O(2)` and `U(2)`.
-/

public section

noncomputable section

open Matrix Topology

namespace NumberField.InfinitePlace

open Completion

variable {K : Type*} [Field K] (v : InfinitePlace K) (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The **standard maximal compact subgroup** of `GL ι (K_v)` at an infinite place `v`: the
invertible matrices whose image under the extension embedding `K_v → ℂ` is unitary. It is the
orthogonal group `O(n)` at a real place (`mem_maximalCompact_iff_of_isReal`) and the unitary group
`U(n)` at a complex place (`mem_maximalCompact_iff_of_isComplex`). -/
def maximalCompact : Subgroup (GL ι v.Completion) :=
  (unitarySubgroup (GL ι ℂ)).comap (GeneralLinearGroup.map (extensionEmbedding v))

variable {v ι}

/-- An invertible matrix over `K_v` lies in the standard maximal compact subgroup exactly when its
image in `GL ι ℂ` is unitary. -/
@[simp]
theorem mem_maximalCompact_iff {g : GL ι v.Completion} :
    g ∈ v.maximalCompact ι ↔
      GeneralLinearGroup.map (extensionEmbedding v) g ∈ unitarySubgroup (GL ι ℂ) :=
  Iff.rfl

/-- **At a real place the standard maximal compact subgroup is the orthogonal group**: read in
`GL ι ℝ` through `K_v ≅ ℝ`, an invertible matrix lies in it exactly when it is orthogonal, the
unitary subgroup of `GL ι ℝ`. -/
theorem mem_maximalCompact_iff_of_isReal (hv : v.IsReal) {g : GL ι v.Completion} :
    g ∈ v.maximalCompact ι ↔
      GeneralLinearGroup.map (extensionEmbeddingOfIsReal hv) g ∈ unitarySubgroup (GL ι ℝ) := by
  have h : extensionEmbedding v = Complex.ofRealHom.comp (extensionEmbeddingOfIsReal hv) :=
    RingHom.ext fun x ↦ (extensionEmbeddingOfIsReal_apply hv x).symm
  rw [mem_maximalCompact_iff, h, GeneralLinearGroup.map_comp, MonoidHom.comp_apply]
  exact GeneralLinearGroup.map_mem_unitarySubgroup_iff Complex.ofReal_injective
    fun x ↦ (Complex.conj_ofReal x).symm

/-- **At a complex place the standard maximal compact subgroup is the unitary group**: read in
`GL ι ℂ` through `K_v ≅ ℂ`, an invertible matrix lies in it exactly when it is unitary. -/
theorem mem_maximalCompact_iff_of_isComplex (hv : v.IsComplex) {g : GL ι v.Completion} :
    g ∈ v.maximalCompact ι ↔
      GeneralLinearGroup.map (ringEquivComplexOfIsComplex hv : v.Completion →+* ℂ) g ∈
        unitarySubgroup (GL ι ℂ) :=
  Iff.rfl

/-- **The standard compact subgroup is a maximal compact subgroup** of `GL ι (K_v)`: the
orthogonal group at a real place and the unitary group at a complex place, transported along the
isometric isomorphism of `K_v` with `ℝ` or `ℂ`. -/
theorem maximal_isCompact_maximalCompact :
    Maximal (fun H : Subgroup (GL ι v.Completion) ↦ IsCompact (H : Set (GL ι v.Completion)))
      (v.maximalCompact ι) := by
  rcases v.isReal_or_isComplex with hv | hv
  · have h : v.maximalCompact ι = (unitarySubgroup (GL ι ℝ)).comap
        (GeneralLinearGroup.map (ringEquivRealOfIsReal hv : v.Completion →+* ℝ)) :=
      Subgroup.ext fun _ ↦ mem_maximalCompact_iff_of_isReal hv
    rw [h]
    exact GeneralLinearGroup.maximal_isCompact_comap_map_unitarySubgroup _
      (isometry_extensionEmbeddingOfIsReal hv).isEmbedding
  · exact GeneralLinearGroup.maximal_isCompact_comap_map_unitarySubgroup
      (ringEquivComplexOfIsComplex hv)
      (isometry_extensionEmbedding v).isEmbedding

/-- The standard maximal compact subgroup of `GL ι (K_v)` is compact. -/
theorem isCompact_maximalCompact : IsCompact (v.maximalCompact ι : Set (GL ι v.Completion)) :=
  maximal_isCompact_maximalCompact.1

end NumberField.InfinitePlace
