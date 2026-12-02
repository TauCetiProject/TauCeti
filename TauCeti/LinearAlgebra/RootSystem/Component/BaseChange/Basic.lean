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
noncomputable def baseChangeComponentEquiv : P.Component ≃ (P.baseChange S).Component :=
  P.nonorthogonalGraph.connectedComponentEquivOfReachableEq (by rw [nonorthogonalGraph_baseChange])

@[simp]
theorem baseChangeComponentEquiv_componentOf (i : ι) :
    P.baseChangeComponentEquiv S (P.componentOf i) = (P.baseChange S).componentOf i :=
  SimpleGraph.connectedComponentEquivOfReachableEq_mk _ _ i

@[simp]
theorem baseChangeComponentEquiv_symm_componentOf (i : ι) :
    (P.baseChangeComponentEquiv S).symm ((P.baseChange S).componentOf i) = P.componentOf i :=
  SimpleGraph.connectedComponentEquivOfReachableEq_symm_mk _ _ i

/-- Extension of scalars does not change the set of indices in a component. -/
@[simp]
theorem supp_baseChangeComponentEquiv (C : P.Component) :
    (P.baseChangeComponentEquiv S C).supp = C.supp :=
  SimpleGraph.supp_connectedComponentEquivOfReachableEq _ _ C

/-- The support equivalence under extension of scalars, preserving the original root indices. -/
noncomputable def baseChangeComponentSupportEquiv (C : P.Component) :
    C.supp ≃ (P.baseChangeComponentEquiv S C).supp :=
  Set.equivOfEq (P.supp_baseChangeComponentEquiv S C).symm

@[simp]
theorem coe_baseChangeComponentSupportEquiv (C : P.Component) (i : C.supp) :
    (P.baseChangeComponentSupportEquiv S C i : ι) = i :=
  congrArg Subtype.val (Set.equivOfEq_apply _ i)

@[simp]
theorem coe_baseChangeComponentSupportEquiv_symm (C : P.Component)
    (i : (P.baseChangeComponentEquiv S C).supp) :
    ((P.baseChangeComponentSupportEquiv S C).symm i : ι) = i :=
  congrArg Subtype.val (Set.equivOfEq_symm_apply _ i)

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
noncomputable def restrictScalarsComponentEquiv : P.Component ≃ (P.restrictScalars' K).Component :=
  P.nonorthogonalGraph.connectedComponentEquivOfReachableEq
    (by rw [nonorthogonalGraph_restrictScalars'])

@[simp]
theorem restrictScalarsComponentEquiv_componentOf (i : ι) :
    P.restrictScalarsComponentEquiv K (P.componentOf i) = (P.restrictScalars' K).componentOf i :=
  SimpleGraph.connectedComponentEquivOfReachableEq_mk _ _ i

@[simp]
theorem restrictScalarsComponentEquiv_symm_componentOf (i : ι) :
    (P.restrictScalarsComponentEquiv K).symm ((P.restrictScalars' K).componentOf i) =
      P.componentOf i :=
  SimpleGraph.connectedComponentEquivOfReachableEq_symm_mk _ _ i

/-- Restriction of scalars does not change the set of indices in a component. -/
@[simp]
theorem supp_restrictScalarsComponentEquiv (C : P.Component) :
    (P.restrictScalarsComponentEquiv K C).supp = C.supp :=
  SimpleGraph.supp_connectedComponentEquivOfReachableEq _ _ C

/-- The support equivalence under restriction of scalars, preserving the original root indices. -/
noncomputable def restrictScalarsComponentSupportEquiv (C : P.Component) :
    C.supp ≃ (P.restrictScalarsComponentEquiv K C).supp :=
  Set.equivOfEq (P.supp_restrictScalarsComponentEquiv K C).symm

@[simp]
theorem coe_restrictScalarsComponentSupportEquiv (C : P.Component) (i : C.supp) :
    (P.restrictScalarsComponentSupportEquiv K C i : ι) = i :=
  congrArg Subtype.val (Set.equivOfEq_apply _ i)

@[simp]
theorem coe_restrictScalarsComponentSupportEquiv_symm (C : P.Component)
    (i : (P.restrictScalarsComponentEquiv K C).supp) :
    ((P.restrictScalarsComponentSupportEquiv K C).symm i : ι) = i :=
  congrArg Subtype.val (Set.equivOfEq_symm_apply _ i)

end RestrictScalars

end RootPairing
