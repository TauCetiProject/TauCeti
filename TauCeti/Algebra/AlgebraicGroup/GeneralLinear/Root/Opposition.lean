/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.LinearAlgebra.RootSystem.Opposition.BasedAut

/-!
# The opposition automorphism of the root datum of the general linear group

For the standard base of the diagonal root datum of `GL_{n+1}`, the opposition automorphism is
`(x_0, …, x_n) ↦ (-x_n, …, -x_0)` on characters, and it reverses the numbering of the simple roots.

## Main results

* `TauCeti.GeneralLinear.oppositionAut_smul_apply` and
  `TauCeti.GeneralLinear.oppositionAut_smul_single`: the action on characters.
* `TauCeti.GeneralLinear.opposition_diagonalSimpleRootIndex`: the action on simple roots.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Example 7.1.10.
-/

public section

open RootPairing

namespace TauCeti.GeneralLinear

universe u

variable {n : ℕ}

/-- **The opposition automorphism of `GL_{n+1}`** negates the coordinates of a character and
reverses their order. -/
theorem oppositionAut_smul_apply (x : ULift.{u} (Fin (n + 1)) →₀ ℤ) (a : ULift.{u} (Fin (n + 1))) :
    (oppositionAut (diagonalRootDatum.{u} (n + 1)) (diagonalRootBase n) • x) a =
      -x ⟨a.down.rev⟩ := by
  rw [oppositionAut_smul, neg_apply, longestElement_smul_apply]

/-- The opposition automorphism of `GL_{n+1}` sends the `a`-th standard character to the inverse of
the standard character with the opposite index. -/
theorem oppositionAut_smul_single (a : ULift.{u} (Fin (n + 1))) (c : ℤ) :
    oppositionAut (diagonalRootDatum.{u} (n + 1)) (diagonalRootBase n) •
        (Finsupp.single a c : ULift.{u} (Fin (n + 1)) →₀ ℤ) =
      -Finsupp.single ⟨a.down.rev⟩ c := by
  classical
  ext b
  have h : ULift.up b.down.rev = a ↔ b = ⟨a.down.rev⟩ := by
    rw [ULift.ext_iff, ULift.ext_iff, Fin.rev_eq_iff]
  rw [oppositionAut_smul_apply, neg_apply, Finsupp.single_apply, Finsupp.single_apply]
  exact congrArg _ (if_congr h rfl rfl)

/-- **The opposition involution of `GL_{n+1}` reverses the numbering of the simple roots.** -/
@[simp]
theorem opposition_diagonalSimpleRootIndex (i : Fin n) :
    opposition (diagonalRootDatum.{u} (n + 1)) (diagonalRootBase n) (diagonalSimpleRootIndex n i) =
      diagonalSimpleRootIndex n i.rev := by
  apply (diagonalRootDatum.{u} (n + 1)).root.injective
  ext a
  rw [← oppositionAut_indexEquiv_apply, Equiv.root_indexEquiv_eq_smul, oppositionAut_smul_apply,
    diagonalRootDatum_root_diagonalSimpleRootIndex, diagonalRootDatum_root_diagonalSimpleRootIndex,
    SplitTorus.coordinateRoot_apply, SplitTorus.coordinateRoot_apply]
  have h₁ : a.down.rev = i.castSucc ↔ a.down = i.rev.succ := by
    rw [Fin.rev_eq_iff, Fin.rev_castSucc]
  have h₂ : a.down.rev = i.succ ↔ a.down = i.rev.castSucc := by
    rw [Fin.rev_eq_iff, Fin.rev_succ]
  simp only [ULift.ext_iff, h₁, h₂, neg_sub]

end TauCeti.GeneralLinear
