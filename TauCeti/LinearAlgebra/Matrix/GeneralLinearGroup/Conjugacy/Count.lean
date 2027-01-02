/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RingTheory.QCalculus.FormalProduct
import TauCeti.Algebra.Group.Conj
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.Combinatorics.Enumerative.Partition.FamilyGenFun
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugacy.Classes
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugacy.OrbitType
import TauCeti.RingTheory.Polynomial.Monic.PartitionFamily
import TauCeti.RingTheory.QCalculus.QuotientBound

/-!
# The number of conjugacy classes of `GL_n(𝔽_q)`

Let `K` be a field with `q` elements and let `c_n` be the number of conjugacy classes of `GL_n(K)`,
which is also the number of its irreducible complex characters. This file computes the generating
function

`∑_{n ≥ 0} c_n X ^ n = ∏_{j ≥ 1} (1 - X ^ j) / (1 - q X ^ j)`

and proves the bound `c_n ≤ q ^ n`. For example `c₁ = q - 1`, `c₂ = q² - 1` and `c₃ = q³ - q`. The
semisimple classes give the lower bound `q ^ n - q ^ (n - 1) ≤ c_n` for `n ≥ 1`
(`TauCeti.card_pow_sub_card_pow_le_card_conjClasses_GL`).

The classes correspond to the families of partitions indexed by the monic irreducible polynomials
other than `X`. With a partition at `X` added, these are the families which classify all square
matrices, and their generating function is `∏_{j ≥ 1} (1 - q X ^ j)⁻¹`. So this is the generating
function of the `c_n` times that of all partitions, `∏_{j ≥ 1} (1 - X ^ j)⁻¹`.

## Main results

* `TauCeti.mk_natCard_conjClasses_GL_mul_formalQPochhammerTail`,
  `TauCeti.mk_natCard_conjClasses_GL_mul_tprod`: the generating function, with the denominator
  cleared, in terms of formal products and as an identity of convergent infinite products.
* `TauCeti.natCard_conjClasses_GL_le`: the bound `c_n ≤ q ^ n`.
* `TauCeti.infinite_conjClasses_GL`: over a commutative semiring with infinitely many units, `GL_n`
  has infinitely many conjugacy classes for `n ≥ 1`.

## References

* W. Feit, N. J. Fine, *Pairs of commuting matrices over a finite field*, Duke Math. J. **27**
  (1960), 91–94, and I. G. Macdonald, *Numbers of conjugacy classes in some finite classical
  groups*, Bull. Austral. Math. Soc. **23** (1981), 23–48, for the generating function.
* J. Fulman, R. Guralnick, *Bounds on the number and sizes of conjugacy classes in finite
  Chevalley groups with applications to derangements*, Trans. Amer. Math. Soc. **364** (2012),
  Proposition 3.5, for the bounds; the upper bound is due to D. K. Maslen and D. N. Rockmore.
-/

public section

open Matrix PowerSeries TauCeti.Polynomial

namespace TauCeti

variable (K : Type*) [Field K]

/-- The number of conjugacy classes of `GL_n(K)` is the number of families of partitions indexed by
the monic irreducible polynomials other than `X`, of total size `n`. -/
private theorem natCard_conjClasses_GL (n : ℕ) :
    Nat.card (ConjClasses (GL (Fin n) K)) =
      Nat.card {μ : {f : MonicIrreducible K // f ≠ monicIrreducibleX K} → Σ m, Nat.Partition m //
        {f | (μ f).1 ≠ 0}.Finite ∧ ∑ᶠ f, (μ f).1 * f.val.val.natDegree = n} := by
  simpa only [Fintype.card_fin] using Nat.card_congr (conjClassesGLEquivPartitionFamily K (Fin n))

/-- **The generating function of the numbers of conjugacy classes of `GL_n(𝔽_q)`** is
`∏_{j ≥ 1} (1 - X ^ j) / (1 - q X ^ j)`: its product with the formal infinite product
`∏_{j ≥ 1} (1 - q X ^ j)` is `∏_{j ≥ 1} (1 - X ^ j)`. -/
theorem mk_natCard_conjClasses_GL_mul_formalQPochhammerTail [Finite K] (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ (Nat.card (ConjClasses (GL (Fin n) K)) : R)) *
      formalQPochhammerTail (Nat.card K : R) = formalQPochhammerTail 1 := by
  have h := Partition.mk_natCard_partitionFamily_ne_mul_expand (R := R)
    (fun f : MonicIrreducible K ↦ f.property.2.natDegree_pos.ne')
    (finite_monicIrreducible_natDegree_le K) (monicIrreducibleX K)
  rw [mk_natCard_monicIrreducible_partitionFamily] at h
  simp only [val_monicIrreducibleX, Polynomial.natDegree_X, expand_one_apply,
    ← natCard_conjClasses_GL] at h
  linear_combination formalQPochhammerTail (1 : R) * formalQPochhammerTail (Nat.card K : R) * h -
    mk (fun n ↦ (Nat.card (ConjClasses (GL (Fin n) K)) : R)) *
      formalQPochhammerTail (Nat.card K : R) *
        Nat.Partition.partCountGenFun_mul_formalQPochhammerTail (1 : R) +
    formalQPochhammerTail (1 : R) *
      Nat.Partition.partCountGenFun_mul_formalQPochhammerTail (Nat.card K : R)

open scoped PowerSeries.WithPiTopology in
/-- **The generating function of the numbers of conjugacy classes of `GL_n(𝔽_q)`**, as an identity
of infinite products in the coefficientwise topology, with the denominator cleared:
`(∑ₙ c_n X ^ n) ∏_{j ≥ 1} (1 - q X ^ j) = ∏_{j ≥ 1} (1 - X ^ j)`. -/
theorem mk_natCard_conjClasses_GL_mul_tprod [Finite K] (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    PowerSeries.mk (fun n ↦ (Nat.card (ConjClasses (GL (Fin n) K)) : R)) *
      ∏' j : ℕ, (1 - C (Nat.card K : R) * X ^ (j + 1)) = ∏' j : ℕ, (1 - X ^ (j + 1)) := by
  have h := (hasProd_formalQPochhammerTail (1 : R)).tprod_eq
  simp only [map_one, one_mul] at h
  rw [(hasProd_formalQPochhammerTail _).tprod_eq, h,
    mk_natCard_conjClasses_GL_mul_formalQPochhammerTail]

/-- Over a commutative semiring with infinitely many units, `GL_n` has infinitely many conjugacy
classes for `n ≥ 1`, because distinct scalar matrices are not conjugate. -/
theorem infinite_conjClasses_GL (R n : Type*) [CommSemiring R] [Infinite Rˣ] [Fintype n]
    [DecidableEq n] [Nonempty n] : Infinite (ConjClasses (GL n R)) :=
  .of_injective (fun u : Rˣ ↦ ConjClasses.mk (GeneralLinearGroup.scalar n u)) fun u v h ↦
    (isConj_scalar_iff u v).1 (ConjClasses.mk_eq_mk_iff_isConj.1 h)

/-- **`GL_n(𝔽_q)` has at most `q ^ n` conjugacy classes.** For an infinite field and `n ≥ 1`, both
sides are `0`. -/
theorem natCard_conjClasses_GL_le (n : Type*) [Fintype n] [DecidableEq n] :
    Nat.card (ConjClasses (GL n K)) ≤ Nat.card K ^ Fintype.card n := by
  cases finite_or_infinite K
  · have e : ConjClasses (GL n K) ≃ ConjClasses (GL (Fin (Fintype.card n)) K) :=
      (GeneralLinearGroup.reindex K (Fintype.equivFin n)).conjClassesEquiv
    have h := coeff_le_pow_of_mul_formalQPochhammerTail_eq
      (q := (Nat.card K : ℤ)) (mod_cast Nat.card_pos)
      (mk_natCard_conjClasses_GL_mul_formalQPochhammerTail K ℤ) (Fintype.card n)
    rw [coeff_mk] at h
    rw [Nat.card_congr e]
    exact_mod_cast h
  · cases isEmpty_or_nonempty n
    · have : Subsingleton (ConjClasses (GL n K)) := ConjClasses.mk_surjective.subsingleton
      simpa [Fintype.card_eq_zero] using Finite.card_le_one_iff_subsingleton.2 this
    · have := infinite_conjClasses_GL K n
      simp [Nat.card_eq_zero_of_infinite]

end TauCeti
