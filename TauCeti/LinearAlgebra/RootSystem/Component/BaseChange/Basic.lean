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

The graph comparisons use `RootPairing.baseChange_pairing` and
`RootPairing.restrictScalars_pairing`; component and support transport use
`SimpleGraph.Iso.connectedComponentEquiv` and `SimpleGraph.ConnectedComponent.isoEquivSupp`.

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

/-- The identity on root indices identifies the non-orthogonality graphs before and after
injective extension of scalars. -/
def nonorthogonalGraphBaseChangeIso :
    P.nonorthogonalGraph ≃g (P.baseChange S).nonorthogonalGraph where
  toEquiv := Equiv.refl ι
  map_rel_iff' := by simp

@[simp]
theorem nonorthogonalGraphBaseChangeIso_apply (i : ι) :
    P.nonorthogonalGraphBaseChangeIso S i = i :=
  (rfl)

@[simp]
theorem nonorthogonalGraphBaseChangeIso_symm_apply (i : ι) :
    (P.nonorthogonalGraphBaseChangeIso S).symm i = i :=
  (P.nonorthogonalGraphBaseChangeIso S).symm_apply_eq.mpr (by simp)

/-- The equivalence of irreducible components under injective extension of scalars. -/
noncomputable def baseChangeComponentEquiv : P.Component ≃ (P.baseChange S).Component :=
  (P.nonorthogonalGraphBaseChangeIso S).connectedComponentEquiv

@[simp]
theorem baseChangeComponentEquiv_componentOf (i : ι) :
    P.baseChangeComponentEquiv S (P.componentOf i) = (P.baseChange S).componentOf i := by
  simp only [baseChangeComponentEquiv, SimpleGraph.Iso.connectedComponentEquiv_apply,
    SimpleGraph.ConnectedComponent.map_mk, RelEmbedding.coe_toRelHom,
    RelIso.coe_toRelEmbedding, nonorthogonalGraphBaseChangeIso_apply]

@[simp]
theorem baseChangeComponentEquiv_symm_componentOf (i : ι) :
    (P.baseChangeComponentEquiv S).symm ((P.baseChange S).componentOf i) = P.componentOf i :=
  (P.baseChangeComponentEquiv S).symm_apply_eq.mpr (by simp)

/-- Extension of scalars does not change the set of indices in a component. -/
@[simp]
theorem supp_baseChangeComponentEquiv (C : P.Component) :
    (P.baseChangeComponentEquiv S C).supp = C.supp := by
  ext i
  simp only [SimpleGraph.ConnectedComponent.mem_supp_iff,
    ← baseChangeComponentEquiv_componentOf, Equiv.apply_eq_iff_eq]

/-- The support equivalence under extension of scalars, preserving the original root indices. -/
noncomputable def baseChangeComponentSupportEquiv (C : P.Component) :
    C.supp ≃ (P.baseChangeComponentEquiv S C).supp :=
  SimpleGraph.ConnectedComponent.isoEquivSupp (P.nonorthogonalGraphBaseChangeIso S) C

@[simp]
theorem coe_baseChangeComponentSupportEquiv (C : P.Component) (i : C.supp) :
    (P.baseChangeComponentSupportEquiv S C i : ι) = i := by
  exact (SimpleGraph.ConnectedComponent.coe_isoEquivSupp C
    (P.nonorthogonalGraphBaseChangeIso S) i).trans
      (P.nonorthogonalGraphBaseChangeIso_apply S i)

@[simp]
theorem coe_baseChangeComponentSupportEquiv_symm (C : P.Component)
    (i : (P.baseChangeComponentEquiv S C).supp) :
    ((P.baseChangeComponentSupportEquiv S C).symm i : ι) = i := by
  rw [← coe_baseChangeComponentSupportEquiv P S C
    ((P.baseChangeComponentSupportEquiv S C).symm i), Equiv.apply_symm_apply]

end BaseChange

section RestrictScalars

variable {ι L M N : Type*} [Field L] [AddCommGroup M] [Module L M]
  [AddCommGroup N] [Module L N] (P : RootPairing ι L M N)
  (K : Type*) [Field K] [Algebra K L] [Module K M] [Module K N]
  [IsScalarTower K L M] [IsScalarTower K L N] [P.IsBalanced] [P.IsValuedIn K]

/-- The identity on root indices identifies the non-orthogonality graphs before and after
restriction to the root and coroot spans over a subfield. -/
def nonorthogonalGraphRestrictScalarsIso :
    P.nonorthogonalGraph ≃g (P.restrictScalars' K).nonorthogonalGraph where
  toEquiv := Equiv.refl ι
  map_rel_iff' := by simp

@[simp]
theorem nonorthogonalGraphRestrictScalarsIso_apply (i : ι) :
    P.nonorthogonalGraphRestrictScalarsIso K i = i :=
  (rfl)

@[simp]
theorem nonorthogonalGraphRestrictScalarsIso_symm_apply (i : ι) :
    (P.nonorthogonalGraphRestrictScalarsIso K).symm i = i :=
  (P.nonorthogonalGraphRestrictScalarsIso K).symm_apply_eq.mpr (by simp)

/-- The equivalence of components under restriction to the root and coroot spans over a
subfield. -/
noncomputable def restrictScalarsComponentEquiv : P.Component ≃ (P.restrictScalars' K).Component :=
  (P.nonorthogonalGraphRestrictScalarsIso K).connectedComponentEquiv

@[simp]
theorem restrictScalarsComponentEquiv_componentOf (i : ι) :
    P.restrictScalarsComponentEquiv K (P.componentOf i) =
      (P.restrictScalars' K).componentOf i := by
  simp only [restrictScalarsComponentEquiv, SimpleGraph.Iso.connectedComponentEquiv_apply,
    SimpleGraph.ConnectedComponent.map_mk, RelEmbedding.coe_toRelHom,
    RelIso.coe_toRelEmbedding, nonorthogonalGraphRestrictScalarsIso_apply]

@[simp]
theorem restrictScalarsComponentEquiv_symm_componentOf (i : ι) :
    (P.restrictScalarsComponentEquiv K).symm ((P.restrictScalars' K).componentOf i) =
      P.componentOf i :=
  (P.restrictScalarsComponentEquiv K).symm_apply_eq.mpr (by simp)

/-- Restriction of scalars does not change the set of indices in a component. -/
@[simp]
theorem supp_restrictScalarsComponentEquiv (C : P.Component) :
    (P.restrictScalarsComponentEquiv K C).supp = C.supp := by
  ext i
  simp only [SimpleGraph.ConnectedComponent.mem_supp_iff,
    ← restrictScalarsComponentEquiv_componentOf, Equiv.apply_eq_iff_eq]

/-- The support equivalence under restriction of scalars, preserving the original root indices. -/
noncomputable def restrictScalarsComponentSupportEquiv (C : P.Component) :
    C.supp ≃ (P.restrictScalarsComponentEquiv K C).supp :=
  SimpleGraph.ConnectedComponent.isoEquivSupp (P.nonorthogonalGraphRestrictScalarsIso K) C

@[simp]
theorem coe_restrictScalarsComponentSupportEquiv (C : P.Component) (i : C.supp) :
    (P.restrictScalarsComponentSupportEquiv K C i : ι) = i := by
  exact (SimpleGraph.ConnectedComponent.coe_isoEquivSupp C
    (P.nonorthogonalGraphRestrictScalarsIso K) i).trans
      (P.nonorthogonalGraphRestrictScalarsIso_apply K i)

@[simp]
theorem coe_restrictScalarsComponentSupportEquiv_symm (C : P.Component)
    (i : (P.restrictScalarsComponentEquiv K C).supp) :
    ((P.restrictScalarsComponentSupportEquiv K C).symm i : ι) = i := by
  rw [← coe_restrictScalarsComponentSupportEquiv P K C
    ((P.restrictScalarsComponentSupportEquiv K C).symm i), Equiv.apply_symm_apply]

end RestrictScalars

end RootPairing
