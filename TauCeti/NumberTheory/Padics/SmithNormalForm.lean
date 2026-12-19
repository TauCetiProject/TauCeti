/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.DiscreteValuationRing.SmithNormalForm
public import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Torsion orders of p-adic Smith quotients

The cyclic quotient factors of a normalized Smith form over `ℤ_[p]` have cardinalities
`p ^ a i` by `PadicInt.quotientSpanPowEquivZMod`.
-/

public section

namespace Module.Basis.SmithNormalForm

variable {p : ℕ} [Fact p.Prime] {M ι : Type*} [AddCommGroup M] [Module ℤ_[p] M]
  {N : Submodule ℤ_[p] M} {r : ℕ}

/-- The torsion subgroup of the quotient by a normalized Smith submodule of a free p-adic
module has order `p ^ (∑ i, a i)`. In particular it is finite, including when the subgroup
does not have full rank. -/
theorem natCard_torsion_quotient_padicInt (snf : Basis.SmithNormalForm N ι r)
    (a : Fin r → ℕ) (ha : ∀ i, snf.a i = (p : ℤ_[p]) ^ a i) :
    Nat.card (Submodule.torsion ℤ_[p] (M ⧸ N)) = p ^ ∑ i, a i := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [snf.natCard_torsion_quotient]
  simp only [ha]
  calc
    _ = ∏ i, p ^ a i := Finset.prod_congr rfl fun i _ ↦
      (Nat.card_congr (PadicInt.quotientSpanPowEquivZMod (a i)).toEquiv).trans (Nat.card_zmod _)
    _ = _ := Finset.prod_pow_eq_pow_sum Finset.univ a p

end Module.Basis.SmithNormalForm
