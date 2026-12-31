/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Restriction.Basic
public import TauCeti.Algebra.TensorProduct.External.Basic

/-!
# An obstruction to splitting off the last nilHecke strand

Write `L(n)` for the coinvariant module on `n` strands. In the last-strand case of Kato's
restriction theorem (Khovanov–Lauda, *A diagrammatic approach to categorification of quantum
groups I*, Proposition 3.11), the composition factors over a field all have the same underlying
module `L(n) ⊠ L(1)`. Can their extensions be accounted for entirely on the last strand?

`TauCeti.NilHeckeAlgebra.not_nonempty_lastStrandEquivOuterTensor` rules this out over any
nonzero commutative ring for `n > 0`. The first block's dot sum detects the extension.
Every map from the restriction to `L(n) ⊠ M` kills the first positive term of the last-dot
filtration, regardless of the action on `M`.
-/

public section

namespace TauCeti.NilHeckeAlgebra

open _root_.MvPolynomial PolynomialCoinvariant
open scoped TensorProduct TauCeti.Algebra.TensorProduct.External

variable {R : Type*} [CommRing R] {n : ℕ}

/-- On restriction to `NHₙ ⊗ NH₁`, the first block's dot sum acts by minus the last dot. -/
theorem sum_x_tmul_one_smul_lastStrand (q : PolynomialCoinvariant R (Fin (n + 1))) :
    ((∑ i : Fin n, x (R := R) i) ⊗ₜ[R] (1 : NilHeckeAlgebra R 1)) • q =
      -lastDotPowMap R n 1 q := by
  have h := sum_x_smul_coinvariant q
  rw [Fin.sum_univ_castSucc, add_smul, add_eq_zero_iff_eq_neg] at h
  have hi (i : Fin n) : (⟨0 + i.val, by omega⟩ : Fin (n + 1)) = i.castSucc :=
    Fin.ext (by simp)
  rw [tensorProduct_smul_eq_concat_smul, concat_tmul, map_one, mul_one, map_sum]
  simp only [blockMap_x, hi]
  rw [h, smul_eq_coinvariantRepresentation, coinvariantRepresentation_x,
    LinearMap.mulLeft_apply, lastDotPowMap_apply, pow_one]

variable {M : Type*} [AddCommGroup M] [Module R M] [Module (NilHeckeAlgebra R 1) M]
  [IsScalarTower R (NilHeckeAlgebra R 1) M]

/-- Every intertwiner into an outer product with first factor `L(n)` kills the multiples
of the last dot. -/
theorem lastDotPowSubmodule_one_le_ker_of_outerTensor
    (f : PolynomialCoinvariant R (Fin (n + 1)) →ₗ[NilHeckeAlgebra R n ⊗[R] NilHeckeAlgebra R 1]
      PolynomialCoinvariant R (Fin n) ⊗[R] M) :
    lastDotPowSubmodule R n 1 ≤ LinearMap.ker f := by
  have hz (v : PolynomialCoinvariant R (Fin n) ⊗[R] M) :
      ((∑ i : Fin n, x (R := R) i) ⊗ₜ[R] (1 : NilHeckeAlgebra R 1)) • v = 0 := by
    induction v using TensorProduct.inductionOn with
    | tmul p m => rw [Algebra.TensorProduct.External.tmul_smul_tmul, sum_x_smul_coinvariant,
        TensorProduct.zero_tmul]
    | add a b ha hb => rw [smul_add, ha, hb, add_zero]
  rw [← range_lastDotPowMap]
  rintro _ ⟨q, rfl⟩
  have h := hz (f q)
  rw [← f.map_smul, sum_x_tmul_one_smul_lastStrand, map_neg, neg_eq_zero] at h
  exact LinearMap.mem_ker.mpr h

/-- With at least two strands over a nonzero ring, the last-strand restriction of
`L(n + 1)` is never isomorphic to `L(n) ⊠ M`, even after forgetting gradings. -/
theorem not_nonempty_lastStrandEquivOuterTensor [Nontrivial R] (hn : 0 < n) :
    ¬ Nonempty (PolynomialCoinvariant R (Fin (n + 1)) ≃ₗ[NilHeckeAlgebra R n ⊗[R]
      NilHeckeAlgebra R 1] PolynomialCoinvariant R (Fin n) ⊗[R] M) := by
  rintro ⟨e⟩
  have h := lastDotPowSubmodule_one_le_ker_of_outerTensor e.toLinearMap
  rw [LinearMap.ker_eq_bot.mpr e.injective] at h
  exact (lastDotPowSubmodule_strictAntiOn (R := R) (n := n)
    (Set.mem_Iic.mpr (by omega : 1 ≤ n + 1)) Set.self_mem_Iic (by omega)).not_ge
      (h.trans bot_le)

end TauCeti.NilHeckeAlgebra
