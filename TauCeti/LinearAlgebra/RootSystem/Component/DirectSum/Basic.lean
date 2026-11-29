/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Component.Pairing
public import TauCeti.LinearAlgebra.RootSystem.DirectSum.Internal
import TauCeti.LinearAlgebra.RootSystem.EquivComp

/-!
# Irreducible component decomposition as an internal direct sum

A finite root system `P : RootPairing ι K M N` over a field with `2 ≠ 0` is canonically
equivalent to the internal direct sum of its irreducible component pairings
`P.componentPairing : ∀ C : P.Component, RootPairing C.supp K (P.componentSpace C) _`. This file
constructs that equivalence `RootPairing.equivInternalDirectSumComponentPairing` and records the
formulas for its maps: the identity weight map on `M`, the contravariant coweight map sending
ambient functionals in `Module.Dual K M` back to original coweights `N` via the inverse perfect
pairing `P.flip.toPerfPair.symm`, and the index bijection tagging each root with its component.

## Main definitions

* `RootPairing.equivInternalDirectSumComponentPairing`: canonical equivalence between `P` and the
  internal direct sum of `P.componentPairing`.

## Main results

* `RootPairing.equivInternalDirectSumComponentPairing_weightMap`,
  `RootPairing.equivInternalDirectSumComponentPairing_coweightMap`,
  `RootPairing.equivInternalDirectSumComponentPairing_indexEquiv`,
  `RootPairing.equivInternalDirectSumComponentPairing_indexEquiv_symm`: formulas for the maps of
  `RootPairing.equivInternalDirectSumComponentPairing`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4-6*, Ch. VI §1, no. 2, Proposition 5.
-/

public section

open TauCeti

namespace RootPairing

variable {ι K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] (P : RootPairing ι K M N)

private theorem mapDual_eq_internalDirectSumComponentPairing [NeZero (2 : K)] [Finite ι]
    [P.IsRootSystem] :
    P.mapDual ((_root_.Equiv.sigmaFiberEquiv P.componentOf).symm.trans
        (_root_.Equiv.sigmaCongrRight fun C ↦
          _root_.Equiv.subtypeEquivRight fun i ↦ (C.mem_supp_iff i).symm))
        (LinearEquiv.refl K M) =
      internalDirectSum P.iSupIndep_componentSpace
        (P.iSup_componentSpace.trans IsRootSystem.span_root_eq_top) P.componentPairing := by
  refine ext_of_coroot (by simp) ?_ ?_
  · ext ⟨C, i⟩
    simp [coe_componentPairing_root]
    rfl
  · ext ⟨C, i⟩ x
    simp
    rfl

/-- **Canonical decomposition of a finite root system into the internal direct sum of its
irreducible component pairings** (Bourbaki, Lie VI §1, no. 2). -/
noncomputable def equivInternalDirectSumComponentPairing [NeZero (2 : K)] [Finite ι]
    [P.IsRootSystem] :
    P.Equiv (internalDirectSum P.iSupIndep_componentSpace
      (P.iSup_componentSpace.trans IsRootSystem.span_root_eq_top) P.componentPairing) :=
  (P.equivMapDual ((_root_.Equiv.sigmaFiberEquiv P.componentOf).symm.trans
      (_root_.Equiv.sigmaCongrRight fun C ↦
        _root_.Equiv.subtypeEquivRight fun i ↦ (C.mem_supp_iff i).symm))
      (LinearEquiv.refl K M)).cast
    P.mapDual_eq_internalDirectSumComponentPairing

/-- The weight map of `RootPairing.equivInternalDirectSumComponentPairing` is the identity
`LinearMap.id : M →ₗ[K] M`. -/
@[simp]
theorem equivInternalDirectSumComponentPairing_weightMap [NeZero (2 : K)] [Finite ι]
    [P.IsRootSystem] :
    (P.equivInternalDirectSumComponentPairing).weightMap = LinearMap.id := by
  rw [equivInternalDirectSumComponentPairing, Equiv.cast_weightMap, equivMapDual_weightMap]
  rfl

/-- The contravariant coweight map of `RootPairing.equivInternalDirectSumComponentPairing` sends
ambient functionals `Module.Dual K M` back to `N` via the inverse perfect pairing
`P.flip.toPerfPair.symm`. -/
@[simp]
theorem equivInternalDirectSumComponentPairing_coweightMap [NeZero (2 : K)] [Finite ι]
    [P.IsRootSystem] :
    (P.equivInternalDirectSumComponentPairing).coweightMap =
      P.flip.toPerfPair.symm.toLinearMap := by
  rw [equivInternalDirectSumComponentPairing, Equiv.cast_coweightMap, equivMapDual_coweightMap]
  ext f
  simp

/-- The index bijection of `RootPairing.equivInternalDirectSumComponentPairing` tags each root
index `i` with its irreducible component as `⟨P.componentOf i, ⟨i, rfl⟩⟩`. -/
@[simp]
theorem equivInternalDirectSumComponentPairing_indexEquiv [NeZero (2 : K)] [Finite ι]
    [P.IsRootSystem] (i : ι) :
    (P.equivInternalDirectSumComponentPairing).indexEquiv i = ⟨P.componentOf i, ⟨i, rfl⟩⟩ := by
  rw [equivInternalDirectSumComponentPairing, Equiv.cast_indexEquiv, equivMapDual_indexEquiv]
  rfl

/-- The inverse index bijection of `RootPairing.equivInternalDirectSumComponentPairing` extracts the
underlying root index from a component root. -/
@[simp]
theorem equivInternalDirectSumComponentPairing_indexEquiv_symm [NeZero (2 : K)] [Finite ι]
    [P.IsRootSystem] (C : P.Component) (i : C.supp) :
    (P.equivInternalDirectSumComponentPairing).indexEquiv.symm ⟨C, i⟩ = i.val := by
  rw [equivInternalDirectSumComponentPairing, Equiv.cast_indexEquiv, equivMapDual_indexEquiv]
  rfl

end RootPairing
