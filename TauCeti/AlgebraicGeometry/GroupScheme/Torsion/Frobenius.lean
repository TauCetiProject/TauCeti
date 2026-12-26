/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Relative
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic

/-!
# Relative Frobenius on torsion subgroup schemes

Over a scheme `S` of characteristic `p`, the relative Frobenius of a commutative group scheme `A`
restricts on the `n`-torsion `A[n]`, for every integer `n`, to the relative Frobenius of the group
scheme `A[n]`. No finiteness or flatness is needed.

## Main statements

* `TauCeti.GroupScheme.torsionMap_relativeFrobeniusCommGrpHom`: the restriction of `F_A` to `A[n]`
  is `F_{A[n]}`, followed by the base-change comparison for the `n`-torsion.

## References

* The Stacks Project, chapter Varieties, section Frobenii.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

/-- **The relative Frobenius of `A` restricts on `A[n]` to the relative Frobenius of `A[n]`**, under
the identification of the Frobenius twist of `A[n]` with the `n`-torsion of the twist of `A`. -/
theorem torsionMap_relativeFrobeniusCommGrpHom (A : CommGrp (Over S)) (n : ℤ) :
    torsionMap (S.relativeFrobeniusCommGrpHom p hS A) n =
      (S.relativeFrobeniusGrpHom p hS (torsion A n)).hom.hom ≫
        (torsionBaseChangeIso A (S.frobenius p hS) n).hom.hom.hom := by
  refine torsion_hom_ext _ ?_
  rw [torsionMap_ι, Category.assoc, torsionBaseChangeIso_hom_hom_hom_torsionι,
    S.relativeFrobeniusCommGrpHom_hom p hS A]
  -- naturality of the relative Frobenius for the inclusion `A[n] ⟶ A`
  exact congrArg (fun k ↦ k.hom.hom) (S.relativeFrobeniusGrpHom_naturality p hS
    (Grp.homMk (torsionι A n) : torsion A n ⟶ A.toGrp))

end TauCeti.GroupScheme
