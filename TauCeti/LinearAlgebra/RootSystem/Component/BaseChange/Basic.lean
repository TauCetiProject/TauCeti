/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Basic
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Restrict.Basic
public import TauCeti.LinearAlgebra.RootSystem.Component.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Irreducible components under change of scalars

Injective extension of scalars and restriction to a subfield preserve the non-orthogonality
graph of a root pairing. The induced equivalences of components and their supports retain the
original root indices. The rational specialization and its integer pairing comparison are in
`TauCeti.LinearAlgebra.RootSystem.Component.BaseChange.Rationalization`.

The graph equalities use `RootPairing.isOrthogonal_baseChange_iff` and
`RootPairing.isOrthogonal_restrictScalars'_iff`; component transport uses
`SimpleGraph.connectedComponentEquivOfReachableEq`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1, no. 2.
-/

public section

namespace RootPairing

section BaseChange

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)
  (S : Type*) [CommRing S] [Algebra R S] [FaithfulSMul R S]
  [Module.Free R N] [Module.Finite R N]

/-- Injective extension of scalars does not change the non-orthogonality graph. -/
@[simp]
theorem nonorthogonalGraph_baseChange :
    (P.baseChange S).nonorthogonalGraph = P.nonorthogonalGraph := by
  ext i j
  simp

/-- The equivalence of irreducible components under injective extension of scalars. -/
noncomputable def componentBaseChangeEquiv : P.Component ≃ (P.baseChange S).Component :=
  P.nonorthogonalGraph.connectedComponentEquivOfReachableEq (by rw [nonorthogonalGraph_baseChange])

@[simp]
theorem componentBaseChangeEquiv_componentOf (i : ι) :
    P.componentBaseChangeEquiv S (P.componentOf i) = (P.baseChange S).componentOf i :=
  SimpleGraph.connectedComponentEquivOfReachableEq_mk _ _ i

@[simp]
theorem componentBaseChangeEquiv_symm_componentOf (i : ι) :
    (P.componentBaseChangeEquiv S).symm ((P.baseChange S).componentOf i) = P.componentOf i :=
  SimpleGraph.connectedComponentEquivOfReachableEq_symm_mk _ _ i

/-- Extension of scalars does not change the set of indices in a component. -/
@[simp]
theorem supp_componentBaseChangeEquiv (C : P.Component) :
    (P.componentBaseChangeEquiv S C).supp = C.supp :=
  SimpleGraph.supp_connectedComponentEquivOfReachableEq _ _ C

/-- The component recovered from one after extension of scalars has the same set of indices. -/
@[simp]
theorem supp_componentBaseChangeEquiv_symm (D : (P.baseChange S).Component) :
    ((P.componentBaseChangeEquiv S).symm D).supp = D.supp :=
  SimpleGraph.supp_connectedComponentEquivOfReachableEq_symm _ _ D

/-- The support equivalence under extension of scalars, preserving the original root indices. -/
noncomputable def componentSupportBaseChangeEquiv (C : P.Component) :
    C.supp ≃ (P.componentBaseChangeEquiv S C).supp :=
  Set.equivOfEq (P.supp_componentBaseChangeEquiv S C).symm

@[simp]
theorem coe_componentSupportBaseChangeEquiv (C : P.Component) (i : C.supp) :
    (P.componentSupportBaseChangeEquiv S C i : ι) = i := by
  simp [componentSupportBaseChangeEquiv]

@[simp]
theorem coe_componentSupportBaseChangeEquiv_symm (C : P.Component)
    (i : (P.componentBaseChangeEquiv S C).supp) :
    ((P.componentSupportBaseChangeEquiv S C).symm i : ι) = i := by
  simp [componentSupportBaseChangeEquiv]

end BaseChange

section RestrictScalars

variable {ι L M N : Type*} [Field L] [AddCommGroup M] [Module L M]
  [AddCommGroup N] [Module L N] (P : RootPairing ι L M N)
  (K : Type*) [Field K] [Algebra K L] [Module K M] [Module K N]
  [IsScalarTower K L M] [IsScalarTower K L N] [P.IsBalanced] [P.IsValuedIn K]

/-- Restriction to the root and coroot spans over a subfield does not change the
non-orthogonality graph. -/
@[simp]
theorem nonorthogonalGraph_restrictScalars' :
    (P.restrictScalars' K).nonorthogonalGraph = P.nonorthogonalGraph := by
  ext i j
  simp

/-- The equivalence of components under restriction to the root and coroot spans over a
subfield. -/
noncomputable def componentRestrictScalars'Equiv :
    P.Component ≃ (P.restrictScalars' K).Component :=
  P.nonorthogonalGraph.connectedComponentEquivOfReachableEq
    (by rw [nonorthogonalGraph_restrictScalars'])

@[simp]
theorem componentRestrictScalars'Equiv_componentOf (i : ι) :
    P.componentRestrictScalars'Equiv K (P.componentOf i) = (P.restrictScalars' K).componentOf i :=
  SimpleGraph.connectedComponentEquivOfReachableEq_mk _ _ i

@[simp]
theorem componentRestrictScalars'Equiv_symm_componentOf (i : ι) :
    (P.componentRestrictScalars'Equiv K).symm ((P.restrictScalars' K).componentOf i) =
      P.componentOf i :=
  SimpleGraph.connectedComponentEquivOfReachableEq_symm_mk _ _ i

/-- Restriction of scalars does not change the set of indices in a component. -/
@[simp]
theorem supp_componentRestrictScalars'Equiv (C : P.Component) :
    (P.componentRestrictScalars'Equiv K C).supp = C.supp :=
  SimpleGraph.supp_connectedComponentEquivOfReachableEq _ _ C

/-- The component recovered from one after restriction of scalars has the same set of indices. -/
@[simp]
theorem supp_componentRestrictScalars'Equiv_symm (D : (P.restrictScalars' K).Component) :
    ((P.componentRestrictScalars'Equiv K).symm D).supp = D.supp :=
  SimpleGraph.supp_connectedComponentEquivOfReachableEq_symm _ _ D

/-- The support equivalence under restriction of scalars, preserving the original root indices. -/
noncomputable def componentSupportRestrictScalars'Equiv (C : P.Component) :
    C.supp ≃ (P.componentRestrictScalars'Equiv K C).supp :=
  Set.equivOfEq (P.supp_componentRestrictScalars'Equiv K C).symm

@[simp]
theorem coe_componentSupportRestrictScalars'Equiv (C : P.Component) (i : C.supp) :
    (P.componentSupportRestrictScalars'Equiv K C i : ι) = i := by
  simp [componentSupportRestrictScalars'Equiv]

@[simp]
theorem coe_componentSupportRestrictScalars'Equiv_symm (C : P.Component)
    (i : (P.componentRestrictScalars'Equiv K C).supp) :
    ((P.componentSupportRestrictScalars'Equiv K C).symm i : ι) = i := by
  simp [componentSupportRestrictScalars'Equiv]

end RestrictScalars

end RootPairing
