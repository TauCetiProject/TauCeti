/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Component.BaseChange.Basic
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Finite
public import TauCeti.LinearAlgebra.RootSystem.Component.Pairing

/-!
# Irreducible components under rationalization

An integral root datum can be decomposed on its rational root and coroot spans. The component
and support equivalences keep the original root indices, and the integer pairings of each
rational component agree with the original integer pairings. This works even when the roots
do not span the original lattices.

The comparisons compose extension and restriction of scalars using the component transport in
`TauCeti.LinearAlgebra.RootSystem.Component.BaseChange.Basic`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1, no. 2.
-/

public section

namespace RootPairing

section Rationalization

variable {ι M N : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
  (P : RootPairing ι ℤ M N) [Finite ι] [Module.Free ℤ N] [Module.Finite ℤ N]

/-- The components of an integral root pairing are those of the root system on its rational
root and coroot spans. Central directions in the original lattices are allowed. -/
noncomputable def rationalComponentEquiv :
    P.Component ≃ ((P.baseChange ℚ).restrictScalars' ℚ).Component :=
  (P.baseChangeComponentEquiv ℚ).trans ((P.baseChange ℚ).restrictScalarsComponentEquiv ℚ)

@[simp]
theorem rationalComponentEquiv_componentOf (i : ι) :
    P.rationalComponentEquiv (P.componentOf i) =
      ((P.baseChange ℚ).restrictScalars' ℚ).componentOf i := by
  simp [rationalComponentEquiv]

@[simp]
theorem rationalComponentEquiv_symm_componentOf (i : ι) :
    P.rationalComponentEquiv.symm (((P.baseChange ℚ).restrictScalars' ℚ).componentOf i) =
      P.componentOf i :=
  P.rationalComponentEquiv.symm_apply_eq.mpr (by simp)

/-- Rationalization does not change the set of indices in a component. -/
@[simp]
theorem supp_rationalComponentEquiv (C : P.Component) :
    (P.rationalComponentEquiv C).supp = C.supp := by
  simp [rationalComponentEquiv]

/-- The equivalence from an integral component's support to the support of its rational
component, keeping each original root index. -/
noncomputable def rationalComponentSupportEquiv (C : P.Component) :
    C.supp ≃ (P.rationalComponentEquiv C).supp :=
  (P.baseChangeComponentSupportEquiv ℚ C).trans
    ((P.baseChange ℚ).restrictScalarsComponentSupportEquiv ℚ (P.baseChangeComponentEquiv ℚ C))

@[simp]
theorem coe_rationalComponentSupportEquiv (C : P.Component) (i : C.supp) :
    (P.rationalComponentSupportEquiv C i : ι) = i := by
  calc
    _ = ((P.baseChange ℚ).restrictScalarsComponentSupportEquiv ℚ
        (P.baseChangeComponentEquiv ℚ C) (P.baseChangeComponentSupportEquiv ℚ C i) : ι) :=
      congrArg Subtype.val (Equiv.trans_apply _ _ i)
    _ = (P.baseChangeComponentSupportEquiv ℚ C i : ι) :=
      coe_restrictScalarsComponentSupportEquiv _ _ _ _
    _ = i := coe_baseChangeComponentSupportEquiv _ _ _ _

@[simp]
theorem coe_rationalComponentSupportEquiv_symm (C : P.Component)
    (i : (P.rationalComponentEquiv C).supp) :
    ((P.rationalComponentSupportEquiv C).symm i : ι) = i := by
  rw [← coe_rationalComponentSupportEquiv P C ((P.rationalComponentSupportEquiv C).symm i),
    Equiv.apply_symm_apply]

/-- Under the transported support, the integer root-coroot pairings in a rational component
are the original integer pairings. No integral splitting of the component lattices is needed. -/
-- The general component and scalar-change pairing lemmas already simplify the left-hand side.
theorem componentPairing_pairingIn_rationalComponentSupportEquiv (C : P.Component) (i j : C.supp) :
    (((P.baseChange ℚ).restrictScalars' ℚ).componentPairing (P.rationalComponentEquiv C)).pairingIn
        ℤ (P.rationalComponentSupportEquiv C i) (P.rationalComponentSupportEquiv C j) =
      P.pairingIn ℤ i j := by
  simp only [componentPairing_pairingIn, restrictScalars'_pairingIn, baseChange_pairingIn,
    coe_rationalComponentSupportEquiv]

end Rationalization

end RootPairing
