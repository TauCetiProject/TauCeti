/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Component.DynkinType
public import TauCeti.LinearAlgebra.RootSystem.ModPAbelian.Coweight

/-!
# Mod-`p` abelian labellings from the irreducible components

The simple factors of a reductive group correspond to the irreducible components of its root datum,
and each component has a Dynkin type (`RootPairing.Base.componentDynkinType`). If all these types
are classical, then a mod-`p` abelian labelling (`RootPairing.Base.ModPAbelianLabelling`) is
obtained by choosing for each component a mod-`p` abelian type over its Dynkin type. There is no
choice in types `A`, `B` and `C`, and there are the two choices `D^ℝ` and `D^ℍ` in type `D`.

The nodes of the simple roots come from `RootPairing.Base.componentSupportEquiv`, which is an
arbitrary choice up to automorphisms of the Dynkin diagram. The families and the test nodes are
stable under these automorphisms, except in type `D₄`. There the choice decides which of the three
end nodes is the first one in Bourbaki's numbering, and the coweights of mod `p` abelian type depend
on it. To prescribe that end node, construct the `RootPairing.Base.ModPAbelianLabelling` directly.

## Main definitions

* `RootPairing.Base.modPAbelianLabellingOfComponents`: the labelling given by a choice of mod-`p`
  abelian types for the irreducible components.

## Main results

* `RootPairing.Base.fst_node_modPAbelianLabellingOfComponents` and
  `RootPairing.Base.val_snd_node_modPAbelianLabellingOfComponents`: the block of a simple root is
  its irreducible component, and its node is the one of the Dynkin diagram of the component.
* `RootPairing.Base.mem_cocharacterNodes_modPAbelianLabellingOfComponents` and
  `RootPairing.Base.mem_testNodes_modPAbelianLabellingOfComponents`: a simple root is a node of the
  family, or a test node, if and only if its node in the Dynkin diagram of its component is one.

## References

* M. Kisin, G. Pappas, R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Definition 4.1.2.
-/

public section

open TauCeti

namespace RootPairing.Base

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}
  [Finite ι] [P.IsReduced] [Module.Finite ℤ Y]

/-- The simple roots in a component are the nodes of the diagram of `t`, for any type `t` equal to
the Dynkin type of the component. -/
private noncomputable def componentNodeEquiv (b : P.Base) (C : P.Component) {t : DynkinType}
    (ht : b.componentDynkinType C = t) : {i : b.support // P.componentOf i = C} ≃ Fin t.rank :=
  (b.componentSupportEquiv C).trans (finCongr (congrArg DynkinType.rank ht))

private theorem cartanMatrix_componentNodeEquiv_symm (b : P.Base) (C : P.Component)
    {t : DynkinType} (ht : b.componentDynkinType C = t) (i j : Fin t.rank) :
    b.cartanMatrix ((b.componentNodeEquiv C ht).symm i).val
      ((b.componentNodeEquiv C ht).symm j).val = t.cartanMatrix i j := by
  subst ht
  rw [← cartanMatrix_componentSupportEquiv]
  simp [componentNodeEquiv]

/-- **The mod-`p` abelian labelling given by types of the irreducible components.** The family `t`
chooses for each irreducible component a mod-`p` abelian type over its Dynkin type; it exists
exactly when all the components are classical.

The nodes are given by the noncanonical bijections `RootPairing.Base.componentSupportEquiv`. For a
component of type `D₄` this makes an arbitrary choice of the end node that is the first one in
Bourbaki's numbering, and `RootPairing.Base.ModPAbelianLabelling.modPAbelianCoweights` depends on
that choice. If the end node is prescribed, construct the labelling directly instead. -/
noncomputable def modPAbelianLabellingOfComponents (b : P.Base) (t : P.Component → ModPAbelianType)
    (ht : ∀ C, b.componentDynkinType C = (t C).dynkinType) :
    b.ModPAbelianLabelling P.Component where
  type := t
  valid C := ht C ▸ b.valid_componentDynkinType C
  node := (Equiv.sigmaFiberEquiv fun i : b.support ↦ P.componentOf i).symm.trans <|
    Equiv.sigmaCongrRight fun C ↦ b.componentNodeEquiv C (ht C)
  cartanMatrix_node_symm C i j := b.cartanMatrix_componentNodeEquiv_symm C (ht C) i j
  cartanMatrix_node_symm_of_ne {C D} h i j := by
    have hi := ((b.componentNodeEquiv C (ht C)).symm i).property
    have hj := ((b.componentNodeEquiv D (ht D)).symm j).property
    exact b.cartanMatrix_apply_eq_zero_iff_pairing.mpr
      (isOrthogonal_of_componentOf_ne fun hij ↦ h (hi.symm.trans (hij.trans hj))).1

/-- The type of a component in `RootPairing.Base.modPAbelianLabellingOfComponents` is the chosen
one. -/
@[simp]
theorem type_modPAbelianLabellingOfComponents (b : P.Base) (t : P.Component → ModPAbelianType)
    (ht : ∀ C, b.componentDynkinType C = (t C).dynkinType) :
    (b.modPAbelianLabellingOfComponents t ht).type = t := (rfl)

/-- The block of a simple root is its irreducible component. -/
@[simp]
theorem fst_node_modPAbelianLabellingOfComponents (b : P.Base) (t : P.Component → ModPAbelianType)
    (ht : ∀ C, b.componentDynkinType C = (t C).dynkinType) (i : b.support) :
    ((b.modPAbelianLabellingOfComponents t ht).node i).1 = P.componentOf i := (rfl)

/-- The node of a simple root is the one given by `RootPairing.Base.componentSupportEquiv`. -/
@[simp]
theorem val_snd_node_modPAbelianLabellingOfComponents (b : P.Base)
    (t : P.Component → ModPAbelianType) (ht : ∀ C, b.componentDynkinType C = (t C).dynkinType)
    (i : b.support) :
    (((b.modPAbelianLabellingOfComponents t ht).node i).2 : ℕ) =
      b.componentSupportEquiv (P.componentOf i) ⟨i, rfl⟩ := (rfl)

/-- A simple root is a node of the family if and only if its node in the Dynkin diagram of its
irreducible component is one for the chosen type. -/
@[simp]
theorem mem_cocharacterNodes_modPAbelianLabellingOfComponents (b : P.Base)
    (t : P.Component → ModPAbelianType) (ht : ∀ C, b.componentDynkinType C = (t C).dynkinType)
    {i : b.support} :
    i ∈ (b.modPAbelianLabellingOfComponents t ht).cocharacterNodes ↔
      (b.componentSupportEquiv (P.componentOf i) ⟨i, rfl⟩).cast
        (congrArg DynkinType.rank (ht (P.componentOf i))) ∈
          (t (P.componentOf i)).cocharacterNodes :=
  (b.modPAbelianLabellingOfComponents t ht).mem_cocharacterNodes

/-- A simple root is a test node if and only if its node in the Dynkin diagram of its irreducible
component is one for the chosen type. -/
@[simp]
theorem mem_testNodes_modPAbelianLabellingOfComponents (b : P.Base)
    (t : P.Component → ModPAbelianType) (ht : ∀ C, b.componentDynkinType C = (t C).dynkinType)
    {i : b.support} :
    i ∈ (b.modPAbelianLabellingOfComponents t ht).testNodes ↔
      (b.componentSupportEquiv (P.componentOf i) ⟨i, rfl⟩).cast
        (congrArg DynkinType.rank (ht (P.componentOf i))) ∈ (t (P.componentOf i)).testNodes :=
  (b.modPAbelianLabellingOfComponents t ht).mem_testNodes

end RootPairing.Base
