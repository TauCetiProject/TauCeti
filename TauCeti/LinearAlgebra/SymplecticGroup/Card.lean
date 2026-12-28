/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Symplectic.Generation
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis.Card
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# The order of the finite symplectic group

For a finite field `K` with `q` elements and a finite type `l` with `n` elements, the symplectic
group `Sp_{2n}(K) = Matrix.symplecticGroup l K` has order

```text
|Sp_{2n}(𝔽_q)| = q ^ (n ^ 2) ∏_{i = 1}^{n} (q ^ (2 i) - 1)    (`Matrix.card_symplecticGroup_field`).
```

A matrix `M` is symplectic, `M J Mᵀ = J`, exactly when its rows `M a` have Gram matrix `J` for the
standard alternating form `(v, w) ↦ v ⬝ᵥ J *ᵥ w` on `K ^ (l ⊕ l)`
(`Matrix.mem_symplecticGroup_iff_forall_toBilin'_J`): the `(a, b)` entry of `M J Mᵀ` is the pairing
of the rows `M a` and `M b`. So the symplectic matrices are the symplectic families of the
standard form indexed by `l`, which `LinearMap.BilinForm.IsAlt.card_symplecticFamily` counts as
`∏_{i < n} (q ^ (2 n - 2 i) - 1) q ^ (2 n - 2 i - 1)`. Reversing the order of the factors and
collecting the powers of `q`, whose exponents `1, 3, …, 2 n - 1` sum to `n ^ 2`, gives the formula.

The same formula is the order of the isometry group of any nondegenerate alternating form on a
vector space of dimension `2 n` over `K` (`LinearMap.BilinForm.IsAlt.card_isometryGroup`): the
coordinates of a symplectic basis identify that group with `Sp_{2n}(K)`
(`LinearMap.BilinForm.isometryGroupEquivGLSymplecticFin`).

## Main results

* `Matrix.card_symplecticGroup_field`: the order of the symplectic group over a finite field.
* `LinearMap.BilinForm.IsAlt.card_isometryGroup`: the order of the isometry group of a
  nondegenerate alternating form over a finite field.

## References

* E. Artin, *Geometric Algebra* (1957), Chapter III, §6.
* D. E. Taylor, *The Geometry of the Classical Groups* (1992), Chapter 8.
-/

public section

open Module

namespace Matrix

/-- The count of symplectic families of length `n` in dimension `2 n`, with the factors in
reverse order and the powers of `q` collected. -/
private theorem prod_range_sub_eq (q n : ℕ) :
    ∏ i ∈ Finset.range n, (q ^ (2 * n - 2 * i) - 1) * q ^ (2 * n - 2 * i - 1) =
      q ^ (n ^ 2) * ∏ i ∈ Finset.range n, (q ^ (2 * (i + 1)) - 1) := by
  have hsum : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
    simpa only [zero_add, pow_two] using Finset.sum_range_add_two_mul 0 n
  rw [← Finset.prod_range_reflect, ← hsum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi : i < n := Finset.mem_range.mp hi
  rw [show 2 * n - 2 * (n - 1 - i) = 2 * (i + 1) by omega,
    show 2 * (i + 1) - 1 = 2 * i + 1 by omega, mul_comm]

variable (l : Type*) [Fintype l] [DecidableEq l] (K : Type*) [Field K] [Finite K]

/-- **The order of the finite symplectic group**: for a finite field `K` with `q` elements and
`n = card l`, `|Sp_{2n}(K)| = q ^ (n ^ 2) ∏_{i = 1}^{n} (q ^ (2 i) - 1)`. -/
theorem card_symplecticGroup_field :
    Nat.card (symplecticGroup l K) =
      Nat.card K ^ (Fintype.card l ^ 2) *
        ∏ i ∈ Finset.range (Fintype.card l), (Nat.card K ^ (2 * (i + 1)) - 1) := by
  have e : symplecticGroup l K ≃
      {v : l ⊕ l → l ⊕ l → K // ∀ a b, toBilin' (J l K) (v a) (v b) = J l K a b} :=
    Equiv.subtypeEquiv of.symm fun _ => mem_symplecticGroup_iff_forall_toBilin'_J
  rw [Nat.card_congr e, (isAlt_toBilin'_J l K).card_symplecticFamily (nondegenerate_toBilin'_J l K),
    finrank_fintype_fun_eq_card, Fintype.card_sum, Nat.card_eq_fintype_card, ← two_mul,
    prod_range_sub_eq]

end Matrix

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : BilinForm K V}

/-- **The order of the symplectic group of a nondegenerate alternating form.** If `B` is a
nondegenerate alternating form on a vector space of dimension `2 n` over a finite field with `q`
elements, its isometry group has order `q ^ (n ^ 2) ∏_{i = 1}^{n} (q ^ (2 i) - 1)`. -/
theorem IsAlt.card_isometryGroup (hB : B.IsAlt) (hnd : B.Nondegenerate) {n : ℕ}
    (hn : finrank K V = 2 * n) :
    Nat.card B.isometryGroup =
      Nat.card K ^ (n ^ 2) * ∏ i ∈ Finset.range n, (Nat.card K ^ (2 * (i + 1)) - 1) := by
  obtain ⟨m, e, he⟩ := hB.exists_linearEquiv_eq_dotProduct_JFin_mulVec hnd
  obtain rfl : m = n := by
    have := e.finrank_eq
    rw [finrank_fin_fun] at this
    omega
  rw [Nat.card_congr (isometryGroupEquivGLSymplecticFin he).toEquiv,
    Nat.card_congr (TauCeti.GLSymplecticFin.mulEquivGLSymplectic m K).toEquiv,
    Nat.card_congr (TauCeti.GLSymplectic.mulEquivSymplecticGroup (Fin m) K).toEquiv,
    Matrix.card_symplecticGroup_field, Fintype.card_fin]

end LinearMap.BilinForm
