/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.FractionalIdeal
import TauCeti.Algebra.Module.Lattice
import TauCeti.GroupTheory.Index.Pi

/-!
# Indices of products of fractional ideals

The index of `Jⁿ` in `Iⁿ` for invertible fractional ideals `J ≤ I` of a number field is the
`n`-th power of the ratio of their absolute norms. This computes a quotient of submodules of
the product of the fields, without choosing ideal bases or passing to the mixed embedding.
-/

public section

open NumberField
open scoped nonZeroDivisors

namespace FractionalIdeal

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
  have hpi (A : Submodule (𝓞 E) E) :
      (Submodule.pi (ι := ι) Set.univ fun _ ↦ A).toAddSubgroup =
        AddSubgroup.pi Set.univ fun _ ↦ A.toAddSubgroup := by
    ext x
    simp [Submodule.mem_pi, AddSubgroup.mem_pi]
  let L := Submodule.pi (ι := ι) Set.univ fun _ ↦ (I : Submodule (𝓞 E) E)
  let M := Submodule.pi (ι := ι) Set.univ fun _ ↦ (J : Submodule (𝓞 E) E)
  change (Nat.card (L ⧸ M.submoduleOf L) : ℚ) = _
  have hcard : Nat.card (L ⧸ M.submoduleOf L) = M.toAddSubgroup.relIndex L.toAddSubgroup :=
    Submodule.natCard_quotient_submoduleOf M L
  rw [hcard]
  dsimp only [M, L]
  rw [hpi, hpi, AddSubgroup.relIndex_pi_univ,
    Nat.cast_prod, Finset.prod_const, Finset.card_univ,
    relIndex_fractionalIdeal_eq_absNorm_div_absNorm hJI]

end FractionalIdeal
