/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Restriction.Basic

/-!
# The head of the last-strand nilHecke restriction

Setting the last variable to zero identifies the quotient of the coinvariants on `n + 1`
strands by the last dot with the coinvariants on `n` strands. This identification intertwines
the first `n` strands, and the last strand acts through the constant coefficient of its
polynomial. The pure-tensor action formula shows that the first factor acts on the smaller
coinvariants by its coinvariant representation, while the one-strand factor acts through the
constant coefficient. These formulas hold over arbitrary commutative rings.

Over a field, this is the simple head of the restriction to `NHₙ ⊗ NH₁`. The identification is
ungraded; the shift needed for the normalized graded coinvariant modules is not computed here.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2 and Proposition 3.11, for the coinvariant module and its last-strand restriction.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open MvPolynomial PolynomialCoinvariant
open scoped TensorProduct

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Deleting the last variable intertwines the nilHecke action on the first strands. -/
theorem eraseLast_coinvariantRepresentation_blockMap_zero (a : NilHeckeAlgebra R n)
    (q : PolynomialCoinvariant R (Fin (n + 1))) :
    eraseLast R n (coinvariantRepresentation R (n + 1)
      (blockMap 0 n (n + 1) (by omega) a) q) =
        coinvariantRepresentation R n a (eraseLast R n q) := by
  obtain ⟨p, rfl⟩ := mk_rename_castSucc_surjective (R := R) (n := n) q
  rw [Fin.castSucc, coinvariantRepresentation_blockMap_zero_mk_rename_castAdd,
    ← Fin.castSucc, eraseLast_mk_rename,
    eraseLast_mk_rename, coinvariantRepresentation_mk]

/-- On deletion, the final one-strand algebra acts by its constant coefficient. -/
theorem eraseLast_coinvariantRepresentation_blockMap_last (b : NilHeckeAlgebra R 1)
    (q : PolynomialCoinvariant R (Fin (n + 1))) :
    eraseLast R n (coinvariantRepresentation R (n + 1)
      (blockMap n 1 (n + 1) (by omega) b) q) =
        (oneStrandAlgEquiv R b).constantCoeff • eraseLast R n q := by
  have hb : b ∈ Algebra.adjoin R
      (Set.range (x (R := R) (n := 1)) ∪ Set.range d) := by
    rw [adjoin_range_x_union_range_d]
    trivial
  induction hb using Algebra.adjoin_induction generalizing q with
  | mem b hb =>
    rcases hb with ⟨i, rfl⟩ | ⟨r, rfl⟩
    · have hi : (⟨n + i, by omega⟩ : Fin (n + 1)) = Fin.last n := by
        apply Fin.ext
        simp only [Fin.val_last]
        have := i.isLt
        omega
      rw [blockMap_x, hi, coinvariantRepresentation_x, LinearMap.mulLeft_apply,
        map_mul]
      simp
    · exact Fin.elim0 r
  | algebraMap c => simp [Algebra.algebraMap_eq_smul_one]
  | add b c _ _ hb hc => simp [hb, hc, add_smul]
  | mul b c _ _ hb hc => simp [hb, hc, smul_smul]

/-- **The last-strand head identification respects both factors.** Under the quotient
identification with the smaller coinvariant algebra, the first factor acts by its coinvariant
representation and the final strand by evaluation at zero. -/
theorem quotientLastAlgEquiv_concat_tmul_smul (a : NilHeckeAlgebra R n)
    (b : NilHeckeAlgebra R 1) (q : PolynomialCoinvariant R (Fin (n + 1))) :
    quotientLastAlgEquiv
        (Ideal.Quotient.mk _ ((concat n 1 (a ⊗ₜ[R] b)) • q)) =
      (oneStrandAlgEquiv R b).constantCoeff •
        coinvariantRepresentation R n a
          (quotientLastAlgEquiv (Ideal.Quotient.mk _ q)) := by
  simp only [quotientLastAlgEquiv_mk, smul_eq_coinvariantRepresentation,
    concat_tmul, map_mul, mul_apply_eq_comp, eraseLast_coinvariantRepresentation_blockMap_zero,
    eraseLast_coinvariantRepresentation_blockMap_last, map_smul]

end TauCeti.NilHeckeAlgebra
