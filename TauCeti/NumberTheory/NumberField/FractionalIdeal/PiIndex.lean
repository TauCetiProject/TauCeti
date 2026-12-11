/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.FractionalIdeal.Basic
import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Module.Submodule.Pi
import TauCeti.GroupTheory.Index.Pi

/-!
# Indices of products of fractional ideals

The index of `Jⁿ` in `Iⁿ` for invertible fractional ideals `J ≤ I` of a number field is the
`n`-th power of the ratio of their absolute norms. This computes a quotient of submodules of
the product of the fields, without choosing ideal bases or passing to the mixed embedding.
-/

public section

open FractionalIdeal NumberField
open scoped nonZeroDivisors

namespace TauCeti

/-- The order of `Iⁿ / Jⁿ`, for invertible fractional ideals `J ≤ I`, is the `n`-th power of
`absNorm J / absNorm I`. -/
theorem natCard_quotient_pi_submoduleOf {E : Type*} [Field E] [NumberField E]
    (ι : Type*) [Fintype ι] {I J : (FractionalIdeal (𝓞 E)⁰ E)ˣ}
    (hJI : (J : FractionalIdeal (𝓞 E)⁰ E) ≤ I) :
    (Nat.card ((Submodule.pi (ι := ι) Set.univ fun _ ↦ (I : Submodule (𝓞 E) E)) ⧸
      (Submodule.pi Set.univ fun _ ↦ (J : Submodule (𝓞 E) E)).submoduleOf
        (Submodule.pi Set.univ fun _ ↦ (I : Submodule (𝓞 E) E))) : ℚ) =
      (absNorm (J : FractionalIdeal (𝓞 E)⁰ E) / absNorm (I : FractionalIdeal (𝓞 E)⁰ E)) ^
        Fintype.card ι := by
  -- The submodule quotient is defined using the quotient by its underlying additive subgroup.
  have hcard (L M : Submodule (𝓞 E) (ι → E)) :
      Nat.card (L ⧸ M.submoduleOf L) = M.toAddSubgroup.relIndex L.toAddSubgroup :=
    Submodule.natCard_quotient_submoduleOf M L
  rw [hcard, submodule_pi_toAddSubgroup, submodule_pi_toAddSubgroup, addSubgroup_relIndex_pi_univ,
    Nat.cast_prod, Finset.prod_const, Finset.card_univ,
    relIndex_fractionalIdeal_eq_absNorm_div_absNorm hJI]

end TauCeti
