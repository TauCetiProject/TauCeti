/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.ClosedSubgroup
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Mumford.Represented
import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Points

/-!
# `K(L)` as the kernel of the represented Mumford morphism

Let `G` be a proper flat group scheme with geometrically integral fibres over a locally Noetherian
scheme `S`, and `L` a line bundle on `G` with trivial cube class. If the rigidified Picard-zero
functor of `G` is represented by a separated scheme `P`, there are two closed subgroup schemes of
`G` attached to `L`: the scheme `K(L)`, constructed without `P`
(`TauCeti.AlgebraicGeometry.LineBundleClass.pairingKernelScheme`), and the kernel of the represented
Mumford homomorphism `φ_L : G ⟶ P`. Both have the points of the kernel of the pairing of `L`, so
they are equal.

## Main results

* `CategoryTheory.Functor.RepresentableBy.pairingKernelScheme_eq_mk_kernel_ι`: `K(L)` is the kernel
  of the represented Mumford homomorphism.

## References

* D. Mumford, *Abelian Varieties*, §13.
-/

public section

open AlgebraicGeometry CategoryTheory MonObj
open TauCeti TauCeti.AlgebraicGeometry TauCeti.GroupScheme

namespace CategoryTheory.Functor.RepresentableBy

universe u

variable {S : Scheme.{u}} [IsLocallyNoetherian S] {G P : Over S} [GrpObj G] [IsProper G.hom]
  [Flat G.hom] [GeometricallyIntegral G.hom] [IsSeparated P.hom]

/-- **`K(L)` is the kernel of the Mumford map.** For a line bundle `L` with trivial cube class on a
proper flat group scheme `G` with geometrically integral fibres over a locally Noetherian base, and
a separated scheme `P` representing the rigidified Picard-zero functor of `G`, the closed subgroup
scheme `K(L)` of `G` is the scheme-theoretic kernel of the represented Mumford homomorphism
`φ_L : G ⟶ P`. -/
theorem pairingKernelScheme_eq_mk_kernel_ι
    (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
    {L : InvertibleSheaf G.left} (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    (LineBundleClass.mk L).pairingKernelScheme =
      ClosedSubgroupScheme.mk (Limits.kernel.ι (hP.mumfordPicardZeroGroupHom hc)) := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  let f := hP.mumfordPicardZeroGroupHom hc
  -- A point of `G` factors through the kernel exactly when it lies in the kernel of the pairing.
  have hf {T : Over S} (a : T ⟶ G) : a ≫ f.hom.hom = 1 ↔
      a ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) T := by
    rw [mumfordPicardZeroGroupHom_hom_hom]
    exact hP.comp_mumfordPicardZeroMorphism_eq_one_iff hc a
  refine le_antisymm ?_ ?_
  · obtain ⟨y, hy⟩ := (exists_comp_kernel_ι_hom_iff _).2
      ((hf _).2 (LineBundleClass.mk L).pairingKernelScheme_arrow_mem_pairingKernel)
    rw [ClosedSubgroupScheme.le_iff_ker_le, ClosedSubgroupScheme.ker_mk_arrow, ← hy]
    exact y.left.le_ker_comp _
  · rw [ClosedSubgroupScheme.le_iff_ker_le, ClosedSubgroupScheme.ker_mk_arrow,
      LineBundleClass.ker_pairingKernelScheme_arrow, LineBundleClass.pairingKernelIdeal_le_ker_iff,
      ← hf]
    exact kernel_ι_comp_hom f

end CategoryTheory.Functor.RepresentableBy
