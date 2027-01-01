/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.AlgebraicGeometry.AbelianVariety.Sha.Classical
public import TauCeti.GroupTheory.Divisible.MaxDivisible
import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.Algebra.Module.Torsion.Subgroup
import TauCeti.AlgebraicGeometry.AbelianVariety.Selmer.Finite
import TauCeti.GroupTheory.Divisible.FiniteCotype

/-!
# The structure of the `p`-primary part of the Tate–Shafarevich group

Let `A` be an abelian variety over a number field `K` and `p` a prime. The `p`-torsion of
`Sha(A/K)` is finite, so the `p`-primary part `Sha(A/K)[p^∞]` is a group of finite cotype: it is
isomorphic to `(ℚ_p/ℤ_p) ^ r × F` with `F` finite. The first factor is the maximal divisible
subgroup, and `F` is the quotient by it. The isomorphism is not canonical, and finiteness of
`Sha(A/K)` is not assumed.

The statements are proved for both forms of the Tate–Shafarevich group: `classicalSha`, with the
local coefficients `A(K_vˢ)`, and `sha`, with the coefficients `A(Kˢ)` at every place.

## Main results

* `AbelianVariety.finite_primaryComponent_classicalSha_quotient_maxDivisible` and
  `AbelianVariety.finite_primaryComponent_sha_quotient_maxDivisible`: the quotient of the
  `p`-primary part by its maximal divisible subgroup is finite, for every `p ≠ 0`.
* `AbelianVariety.exists_primaryComponent_classicalSha_addEquiv` and
  `AbelianVariety.exists_primaryComponent_sha_addEquiv`: the decomposition of the `p`-primary part.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, I, §6.
-/

public section

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open _root_.AddCommGroup TauCeti.AddCommGroup

universe u

variable {K : Type u} [Field K] [NumberField K] (A : AbelianVariety K) (p : ℕ)

section Finite

variable [NeZero p]

/-- The `p`-torsion of the `p`-primary part of the classical Tate–Shafarevich group is finite. -/
instance finite_torsionBy_primaryComponent_classicalSha :
    Finite (AddSubgroup.torsionBy (primaryComponent A.classicalSha p) p) :=
  have := A.finite_torsionBy_classicalSha (Nat.cast_ne_zero.2 (NeZero.ne p) : (p : ℤ) ≠ 0)
  (primaryComponent A.classicalSha p).subtype.finite_torsionBy_of_injective Subtype.val_injective

/-- The `p`-torsion of the `p`-primary part of `A.sha` is finite. -/
instance finite_torsionBy_primaryComponent_sha :
    Finite (AddSubgroup.torsionBy (primaryComponent A.sha p) p) :=
  have := A.finite_torsionBy_sha (Nat.cast_ne_zero.2 (NeZero.ne p) : (p : ℤ) ≠ 0)
  (primaryComponent A.sha p).subtype.finite_torsionBy_of_injective Subtype.val_injective

/-- **The quotient of `Sha(A/K)[p^∞]` by its maximal divisible subgroup is finite**, for the
classical Tate–Shafarevich group. -/
instance finite_primaryComponent_classicalSha_quotient_maxDivisible :
    Finite (primaryComponent A.classicalSha p ⧸ maxDivisible (primaryComponent A.classicalSha p)) :=
  (primaryComponent.isAddPGroup _ p).finite_quotient_maxDivisible

/-- **The quotient of `A.sha[p^∞]` by its maximal divisible subgroup is finite.** -/
instance finite_primaryComponent_sha_quotient_maxDivisible :
    Finite (primaryComponent A.sha p ⧸ maxDivisible (primaryComponent A.sha p)) :=
  (primaryComponent.isAddPGroup _ p).finite_quotient_maxDivisible

end Finite

variable [Fact p.Prime]

/-- **The structure of `Sha(A/K)[p^∞]`**, for the classical Tate–Shafarevich group: it is isomorphic
to the product of `(ℚ_p/ℤ_p) ^ r` and its quotient by the maximal divisible subgroup, which is
finite. The second component of the isomorphism is the quotient map. -/
theorem exists_primaryComponent_classicalSha_addEquiv :
    ∃ (r : ℕ) (e : primaryComponent A.classicalSha p ≃+
        (Fin r → ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) ×
          primaryComponent A.classicalSha p ⧸ maxDivisible (primaryComponent A.classicalSha p)),
      ∀ x, (e x).2 = QuotientAddGroup.mk x :=
  let := AddSubgroup.torsionBy.zmodModule
    (A := maxDivisible (primaryComponent A.classicalSha p)) (n := p)
  ⟨_, (primaryComponent.isAddPGroup _ p).exists_addEquiv_pi_padicQuotient_prod_quotient⟩

/-- **The structure of `A.sha[p^∞]`**: it is isomorphic to the product of `(ℚ_p/ℤ_p) ^ r` and its
quotient by the maximal divisible subgroup, which is finite. The second component of the isomorphism
is the quotient map. -/
theorem exists_primaryComponent_sha_addEquiv :
    ∃ (r : ℕ) (e : primaryComponent A.sha p ≃+
        (Fin r → ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) ×
          primaryComponent A.sha p ⧸ maxDivisible (primaryComponent A.sha p)),
      ∀ x, (e x).2 = QuotientAddGroup.mk x :=
  let := AddSubgroup.torsionBy.zmodModule
    (A := maxDivisible (primaryComponent A.sha p)) (n := p)
  ⟨_, (primaryComponent.isAddPGroup _ p).exists_addEquiv_pi_padicQuotient_prod_quotient⟩

end TauCeti.AlgebraicGeometry.AbelianVariety
