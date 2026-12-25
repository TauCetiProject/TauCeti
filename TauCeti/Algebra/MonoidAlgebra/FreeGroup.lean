/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.GroupTheory.FreeGroup.Sphere
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
import TauCeti.GroupTheory.FreeGroup.Reduce
import TauCeti.GroupTheory.FreeGroup.StartsWith

/-!
# The group algebra of a free group

`MonoidAlgebra.algHom_ext_freeGroup` reduces equality of algebra maps to agreement on the
free generators, without having to check their inverses or arbitrary group elements.

For a finite type `α` and a semiring `R`, the *sphere sum* `FreeGroup.sphereSum R m` is the sum in
`R[FreeGroup α]` of the elements of word length `m`, the indicator of the sphere of radius `m` of
the Cayley tree. The sphere sum `A₁` of radius one is the sum of the `d = 2 |α|` free generators
and their inverses, and left multiplication by it is the adjacency operator of the tree. Since
left multiplication by a letter lengthens a reduced word unless it cancels its first letter, the
sphere sums satisfy the three-term recursion

```text
A₁ * A₁ = A₂ + d,        A₁ * A_(m+2) = A_(m+3) + (d - 1) A_(m+1),
```

with `A₀ = 1`. So every `A_m` is a polynomial in `A₁` with integer coefficients, and over a ring
the generating series `S = ∑ₘ A_m zᵐ` satisfies `(1 + (d - 1) z² - z A₁) S = 1 - z²` in the power
series ring `R[FreeGroup α]⟦z⟧`. Applying the coefficient at `1` (or any other linear functional)
to these identities is how the return probabilities of the simple random walk on the free group,
and of its images in other groups, are computed.

## Main declarations

* `MonoidAlgebra.algHom_ext_freeGroup`: algebra maps out of `R[FreeGroup α]` agree once they agree
  on the free generators.
* `FreeGroup.sphereSum R m`: the sum of the elements of word length `m`.
* `FreeGroup.coeff_sphereSum`: its coefficient at `g` is `1` if `norm g = m` and `0` otherwise.
* `FreeGroup.sphereSum_one_eq_sum_of`: `A₁ = ∑ₐ (of a + (of a)⁻¹)`.
* `FreeGroup.sphereSum_one_mul_sphereSum_one` and
  `FreeGroup.sphereSum_one_mul_sphereSum_add_two`: the sphere recursion.
* `FreeGroup.coeff_sphereSum_one_mul`: left multiplication by `A₁` is the adjacency operator of
  the Cayley tree.
* `FreeGroup.card_sphere_succ`: the sphere of radius `m + 1` has `2 |α| (2 |α| - 1)ᵐ` elements.
* `FreeGroup.mul_powerSeriesMk_sphereSum_eq_one_sub_X_sq`: the generating series of the sphere
  sums.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §6.3 and the recursion (6.21) there.
-/

public section

namespace MonoidAlgebra

/-- Algebra maps out of the group algebra of a free group are determined by the images of
its free generators. -/
@[ext high]
theorem algHom_ext_freeGroup {k A α : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
    {F G : MonoidAlgebra k (FreeGroup α) →ₐ[k] A}
    (h : ∀ a, F (of k _ (FreeGroup.of a)) = G (of k _ (FreeGroup.of a))) : F = G := by
  apply (lift k A _).symm.injective
  apply FreeGroup.ext_hom
  intro a
  simpa only [lift_symm_apply, of_apply] using h a

end MonoidAlgebra

namespace FreeGroup

open Finset MonoidAlgebra

section Semiring

variable (R : Type*) [Semiring R] {α : Type*} [DecidableEq α] [Fintype α]

/-- The sphere sum `A_m ∈ R[FreeGroup α]`: the sum of the elements of the free group of word
length `m`, the indicator of the sphere of radius `m` of the Cayley tree. -/
noncomputable def sphereSum (m : ℕ) : MonoidAlgebra R (FreeGroup α) :=
  ∑ g ∈ sphere m, single g 1

variable {R}

/-- The coefficient of the sphere sum `A_m` at `g` is `1` if `g` has word length `m`, and `0`
otherwise. -/
@[simp]
theorem coeff_sphereSum (m : ℕ) (g : FreeGroup α) :
    (sphereSum R m).coeff g = if norm g = m then 1 else 0 := by
  simp [sphereSum, sum_apply, Finsupp.single_apply]

/-- The sphere sum of radius zero is `1`. -/
@[simp]
theorem sphereSum_zero : sphereSum R 0 = (1 : MonoidAlgebra R (FreeGroup α)) := by
  simp [sphereSum, one_def]

/-- The sphere sum of radius one is the sum of the `2 |α|` letters `mk [x]`. -/
theorem sphereSum_one : sphereSum R 1 = ∑ x : α × Bool, single (mk [x]) (1 : R) := by
  simp only [sphereSum, sphere_one, sum_map, Function.Embedding.coeFn_mk]

/-- The sphere sum of radius one is the sum of the free generators and their inverses. -/
theorem sphereSum_one_eq_sum_of :
    sphereSum R 1 = ∑ a : α, (single (of a) (1 : R) + single (of a)⁻¹ 1) := by
  rw [sphereSum_one, Fintype.sum_prod_type]
  simp [of, mk_eq_inv_of]

/-- Over an empty alphabet every sphere sum of positive radius vanishes. -/
theorem sphereSum_succ_of_isEmpty [IsEmpty α] (m : ℕ) : sphereSum (α := α) R (m + 1) = 0 := by
  refine Finset.sum_eq_zero fun g hg ↦ ?_
  rw [mem_sphere, Subsingleton.elim g 1, norm_one] at hg
  omega

/-- The coefficient of `A₁ * x` at `g` is the sum of the coefficients of `x` at the `2 |α|`
neighbours `mk [y] * g` of `g` in the Cayley tree: left multiplication by `A₁` is the adjacency
operator of the tree. -/
theorem coeff_sphereSum_one_mul (x : MonoidAlgebra R (FreeGroup α)) (g : FreeGroup α) :
    (sphereSum R 1 * x).coeff g = ∑ y : α × Bool, x.coeff (mk [y] * g) := by
  rw [sphereSum_one, Finset.sum_mul, coeff_sum, sum_apply]
  simp_rw [coeff_single_mul_apply, one_mul, inv_mk_singleton]
  exact Fintype.sum_equiv (.prodCongr (.refl α) Equiv.boolNot) _ _ fun _ ↦ by
    simp [Prod.map_apply', Equiv.boolNot_apply]

/-- The coefficient of `A₁ * A_m` at `g`: of the `2 |α|` letters, the one cancelling the first
letter of `g` (if `g ≠ 1`) carries `g` to word length `norm g - 1`, the others to `norm g + 1`. -/
private theorem coeff_sphereSum_one_mul_sphereSum (m : ℕ) (g : FreeGroup α) :
    (sphereSum R 1 * sphereSum R m).coeff g =
      (if g = 1 then 0 else 1) • (if norm g - 1 = m then 1 else 0 : R) +
        (2 * Fintype.card α - if g = 1 then 0 else 1) •
          (if norm g + 1 = m then 1 else 0 : R) := by
  rw [coeff_sphereSum_one_mul]
  simp_rw [coeff_sphereSum, norm_mk_singleton_mul,
    apply_ite (fun k : ℕ ↦ if k = m then (1 : R) else 0)]
  rw [Finset.sum_ite, sum_const, sum_const, card_filter_head?_toWord_eq]
  congr 2
  have h := card_filter_add_card_filter_not (s := (univ : Finset (α × Bool)))
    (fun x ↦ g.toWord.head? = some (x.1, !x.2))
  rw [card_filter_head?_toWord_eq, card_univ, Fintype.card_prod, Fintype.card_bool] at h
  omega

/-- **The sphere recursion at radius one.** `A₁ * A₁ = A₂ + 2 |α|`: the closed walks of length
two are the `2 |α|` steps out and back. -/
theorem sphereSum_one_mul_sphereSum_one :
    sphereSum R 1 * sphereSum R 1 =
      sphereSum R 2 + (2 * Fintype.card α) • (1 : MonoidAlgebra R (FreeGroup α)) := by
  ext g
  rw [coeff_sphereSum_one_mul_sphereSum, coeff_add, add_apply, coeff_sphereSum,
    coeff_smul_apply, ← sphereSum_zero (R := R), coeff_sphereSum]
  by_cases hg : g = 1
  · subst hg
    simp
  · have hn : norm g ≠ 0 := mt norm_eq_zero.1 hg
    simp only [hg, ite_false, one_smul, show norm g - 1 = 1 ↔ norm g = 2 by omega,
      show norm g + 1 = 1 ↔ norm g = 0 by omega, hn]
    simp

/-- **The sphere recursion.** For `m ≥ 0`, `A₁ * A_(m+2) = A_(m+3) + (2 |α| - 1) A_(m+1)`: left
multiplication by a letter lengthens a reduced word of length `m + 2` unless it cancels its first
letter, and each word of length `m + 1` arises by cancellation from `2 |α| - 1` words of length
`m + 2`. -/
theorem sphereSum_one_mul_sphereSum_add_two (m : ℕ) :
    sphereSum (α := α) R 1 * sphereSum R (m + 2) =
      sphereSum R (m + 3) + (2 * Fintype.card α - 1) • sphereSum R (m + 1) := by
  ext g
  rw [coeff_sphereSum_one_mul_sphereSum, coeff_add, add_apply, coeff_sphereSum,
    coeff_smul_apply, coeff_sphereSum]
  by_cases hg : g = 1
  · subst hg
    simp
  · simp only [hg, ite_false, one_smul, show norm g - 1 = m + 2 ↔ norm g = m + 3 by omega,
      show norm g + 1 = m + 2 ↔ norm g = m + 1 by omega]

/-- **The number of elements of word length `m + 1`.** The sphere of radius `m + 1` in the free
group on `k` letters has `2k (2k - 1)ᵐ` elements. -/
theorem card_sphere_succ (m : ℕ) :
    #(sphere (α := α) (m + 1)) = 2 * Fintype.card α * (2 * Fintype.card α - 1) ^ m := by
  rcases isEmpty_or_nonempty α with hα | hα
  · rw [Fintype.card_eq_zero, mul_zero, zero_mul, card_eq_zero, eq_empty_iff_forall_notMem]
    intro g hg
    rw [mem_sphere, Subsingleton.elim g 1, norm_one] at hg
    omega
  have hk : 1 ≤ 2 * Fintype.card α := by
    have := Fintype.card_pos (α := α)
    omega
  zify [hk]
  -- the augmentation `ℤ[FreeGroup α] → ℤ` sends each sphere sum to the size of its sphere, so it
  -- turns the sphere recursion into a recursion for the sizes
  set ε := MonoidAlgebra.augmentation ℤ (FreeGroup α)
  have hε (j : ℕ) : ε (sphereSum ℤ j) = #(sphere (α := α) j) := by
    simp [ε, sphereSum, map_sum]
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | m
    · simp [card_sphere_one]
    · have h := congrArg ε (sphereSum_one_mul_sphereSum_one (R := ℤ) (α := α))
      rw [_root_.map_mul, map_add, map_nsmul, _root_.map_one] at h
      simp only [hε, card_sphere_one] at h
      push_cast at h ⊢
      linear_combination -h
    · have h := congrArg ε (sphereSum_one_mul_sphereSum_add_two (R := ℤ) (α := α) m)
      rw [_root_.map_mul, map_add, map_nsmul] at h
      simp only [hε, card_sphere_one] at h
      rw [ih (m + 1) (by omega), ih m (by omega), nsmul_eq_mul] at h
      push_cast [Nat.cast_sub hk] at h ⊢
      linear_combination -h

end Semiring

section Ring

variable {R : Type*} [Ring R] {α : Type*} [DecidableEq α] [Fintype α]

/-- The sphere recursion with the branching factor computed in the coefficient ring.
For an empty alphabet the positive-radius sphere sums vanish. -/
theorem sphereSum_one_mul_sphereSum_add_two_of_ring (m : ℕ) :
    sphereSum (α := α) R 1 * sphereSum R (m + 2) =
      sphereSum R (m + 3) + (2 * Fintype.card α - 1 : R) • sphereSum R (m + 1) := by
  rw [sphereSum_one_mul_sphereSum_add_two]
  cases isEmpty_or_nonempty α
  · simp [sphereSum_succ_of_isEmpty]
  · have hd : 1 ≤ 2 * Fintype.card α := by
      have := Fintype.card_pos (α := α)
      omega
    rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_sub hd, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

open PowerSeries in
/-- **The generating series of the sphere sums.** Over a ring, `S = ∑ₘ A_m zᵐ` satisfies
`(1 + (2 |α| - 1) z² - z A₁) S = 1 - z²` in `R[FreeGroup α]⟦z⟧`. -/
theorem mul_powerSeriesMk_sphereSum_eq_one_sub_X_sq :
    (1 + (2 * Fintype.card α - 1 : (MonoidAlgebra R (FreeGroup α))⟦X⟧) * X ^ 2 -
        X * C (sphereSum R 1)) *
        PowerSeries.mk (sphereSum (α := α) R) = 1 - X ^ 2 := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [sub_mul, add_mul, one_mul, map_sub, map_add, mul_assoc, coeff_mk]
  rcases n with _ | _ | _ | m
  · simp
  · simp [coeff_succ_X_mul, coeff_X_pow_mul', coeff_X_pow, coeff_C_mul]
  · simp [coeff_succ_X_mul, coeff_X_pow_mul', coeff_X_pow, coeff_C_mul,
      sphereSum_one_mul_sphereSum_one]
  · simp [coeff_succ_X_mul, coeff_X_pow_mul', coeff_X_pow, coeff_C_mul, coeff_one,
      sphereSum_one_mul_sphereSum_add_two_of_ring, sub_smul, Nat.cast_smul_eq_nsmul,
      two_mul, add_smul, nsmul_eq_mul]

open PowerSeries in
/-- Recover the sphere series by inverting the quadratic series with constant term one. -/
theorem powerSeriesMk_sphereSum_eq_invOfUnit_mul :
    PowerSeries.mk (sphereSum (α := α) R) =
      invOfUnit (1 + (2 * Fintype.card α - 1 : (MonoidAlgebra R (FreeGroup α))⟦X⟧) * X ^ 2 -
        X * C (sphereSum R 1)) 1 * (1 - X ^ 2) := by
  rw [← mul_powerSeriesMk_sphereSum_eq_one_sub_X_sq (α := α) (R := R),
    ← mul_assoc, invOfUnit_mul _ _ (by simp), one_mul]

end Ring

end FreeGroup
