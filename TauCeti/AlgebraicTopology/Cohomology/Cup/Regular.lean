/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Regular.Defs
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Even
import Mathlib.Algebra.Ring.Regular

/-!
# Regular elements of the singular cohomology ring

Let `X` be a space, `k` a commutative ring, and `c ∈ Hᵐ(X; k)`. This file describes when `c` is a
regular element (a nonzero divisor on both sides) of the cohomology ring `H*(X; k)`.

* `c` is regular exactly when the cup product `a ↦ a ⌣ c`, `Hⁿ(X; k) → Hⁿ⁺ᵐ(X; k)`, is injective
  for every `n` (`TopCat.isRegular_of_iff`). Left and right multiplication need not be
  distinguished, since homogeneous classes commute up to sign.
* If the cohomology of `X` vanishes in odd degrees, a class of even degree is regular as soon as it
  is a nonzero divisor of the commutative ring `⨁ i, H²ⁱ(X; k)` of even classes
  (`TopCat.isRegular_evenSingularCohomologyInclusion`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2 (the cohomology ring).
-/

public section

noncomputable section

open CategoryTheory DirectSum Limits MonoidalCategory

universe w

namespace TopCat

variable {k : Type w} [CommRing k] (X : TopCat.{w})

/-- **Homogeneous classes commute up to sign** in the cohomology ring: `b a = (-1)^(p q) a b` for
`a` of degree `p` and `b` of degree `q`. -/
theorem of_mul_of_eq_neg_one_pow_smul_singularCohomology {p q : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p)
    (b : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q) :
    DirectSum.of
        (fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w))
        q b * DirectSum.of _ p a =
      ((-1 : ℤ) ^ (p * q)) • (DirectSum.of _ p a * DirectSum.of _ q b) := by
  rw [← X.of_singularCup (add_comm q p) b a, ← X.of_singularCup (rfl : p + q = p + q) a b,
    X.singularCup_gradedComm_tensorUnit k (by simp [unitors_inv_equal]) rfl a b, map_zsmul]

/-- **Multiplication by a homogeneous class on the right, in degrees**: the component of degree
`n + m` of the product of a class `x` of the cohomology ring with a class `c` of degree `m` is the
cup product with `c` of the component of degree `n` of `x`. -/
theorem mul_of_singularCohomology_apply {m : ℕ}
    (x : ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w))
    (c : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m) (n : ℕ) :
    (x * DirectSum.of (fun n ↦
        (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)) m c :
      ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w))
        (n + m) =
      X.singularCup k (λ_ _).inv (λ_ _).hom n m (n + m) rfl (x n) c := by
  induction x using DirectSum.induction_on with
  | zero => rw [zero_mul, DirectSum.zero_apply, DirectSum.zero_apply, map_zero,
      LinearMap.zero_apply]
  | add x y hx hy => rw [add_mul, DirectSum.add_apply, hx, hy, DirectSum.add_apply, map_add,
      LinearMap.add_apply]
  | of p a =>
    rw [of_mul_of_singularCohomology]
    by_cases h : p = n
    · subst h
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_of_ne _ _ _ (Ne.symm h),
        map_zero, LinearMap.zero_apply]

/-- **Multiplication by a homogeneous class on the left, in degrees**: the component of degree
`n + m` of the product of a class `c` of degree `m` with a class `x` of the cohomology ring is
`(-1)^(n m)` times the cup product with `c` on the right of the component of degree `n` of `x`. -/
theorem of_mul_singularCohomology_apply {m : ℕ}
    (c : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m)
    (x : ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w))
    (n : ℕ) :
    (DirectSum.of (fun n ↦
        (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)) m c * x :
      ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w))
        (n + m) =
      ((-1 : ℤ) ^ (n * m)) •
        X.singularCup k (λ_ _).inv (λ_ _).hom n m (n + m) rfl (x n) c := by
  induction x using DirectSum.induction_on with
  | zero => rw [mul_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero,
      LinearMap.zero_apply, smul_zero]
  | add x y hx hy => rw [mul_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply, map_add,
      LinearMap.add_apply, smul_add]
  | of p a =>
    rw [of_mul_of_eq_neg_one_pow_smul_singularCohomology, DirectSum.smul_apply,
      mul_of_singularCohomology_apply]
    by_cases h : p = n
    · subst h
      rfl
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero, LinearMap.zero_apply, smul_zero,
        smul_zero]

variable {X}

/-- **Regular classes of the cohomology ring**: a class `c` of degree `m` is a regular element of
`H*(X; k)` exactly when the cup product `a ↦ a ⌣ c` has trivial kernel on the cohomology in every
degree. -/
theorem isRegular_of_iff {m : ℕ}
    {c : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m} :
    IsRegular (DirectSum.of (fun n ↦
        (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)) m c) ↔
      ∀ (n l : ℕ) (h : n + m = l)
        (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n),
        X.singularCup k (λ_ _).inv (λ_ _).hom n m l h a c = 0 → a = 0 := by
  refine ⟨fun hc n l h a ha ↦ DirectSum.of_injective n (hc.right ?_), fun hc ↦
    ⟨isLeftRegular_of_non_zero_divisor _ fun x hx ↦ DirectSum.ext fun n ↦ hc n _ rfl _ ?_,
      isRightRegular_of_non_zero_divisor _ fun x hx ↦ DirectSum.ext fun n ↦ hc n _ rfl _ ?_⟩⟩
  · simp only [map_zero, zero_mul]
    rw [← X.of_singularCup h, ha, map_zero]
  · have h := X.of_mul_singularCohomology_apply c x n
    rw [hx, DirectSum.zero_apply] at h
    exact ((Int.isUnit_iff.2 (neg_one_pow_eq_or ℤ _)).smul_eq_zero).1 h.symm
  · rw [← mul_of_singularCohomology_apply, hx, DirectSum.zero_apply]

/-- **A class with a regular multiple is regular**: if `b ⌣ c` is a regular element of `H*(X; k)`,
then so is `c`. -/
theorem isRegular_right_of_isRegular_singularCup {p m n : ℕ} (h : p + m = n)
    {b : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p}
    {c : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m}
    (hbc : IsRegular (DirectSum.of (fun n ↦
      (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)) n
        (X.singularCup k (λ_ _).inv (λ_ _).hom p m n h b c))) :
    IsRegular (DirectSum.of (fun n ↦
      (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)) m c) := by
  rw [X.of_singularCup] at hbc
  -- `b c x = 0` as soon as `c x = 0`, and `c x` is `x c` up to signs in each degree.
  refine isRegular_of_iff.2 fun i l hl a ha ↦ DirectSum.of_injective i (hbc.left ?_)
  simp only [map_zero, mul_zero, mul_assoc]
  rw [of_mul_of_eq_neg_one_pow_smul_singularCohomology, ← X.of_singularCup hl, ha, map_zero,
    smul_zero, mul_zero]

/-- **Regular even classes.** If the cohomology of `X` vanishes in odd degrees, then a nonzero
divisor of the commutative ring `⨁ i, H²ⁱ(X; k)` of even classes is a regular element of the whole
cohomology ring. -/
theorem isRegular_evenSingularCohomologyInclusion
    (hX : ∀ n, Odd n → IsZero
      (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n))
    {c : ⨁ i, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) :
      Type w)}
    (hc : c ∈ nonZeroDivisors (⨁ i, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) (2 * i) : Type w))) :
    IsRegular (X.evenSingularCohomologyInclusion c) := by
  -- Every class of the cohomology ring is even.
  have hsurj : Function.Surjective (X.evenSingularCohomologyInclusion (k := k)) := fun x ↦ by
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, map_add _ _ _⟩
    | of n a =>
      rcases Nat.even_or_odd' n with ⟨i, rfl | rfl⟩
      · exact ⟨DirectSum.of _ i a, X.evenSingularCohomologyInclusion_of a⟩
      · have := ModuleCat.subsingleton_of_isZero (hX _ (odd_two_mul_add_one i))
        exact ⟨0, by rw [Subsingleton.elim a 0, map_zero, map_zero]⟩
  have hinj : Function.Injective (X.evenSingularCohomologyInclusion (k := k)) := fun x y hxy ↦
    DirectSum.ext fun i ↦ by
      rw [← X.evenSingularCohomologyInclusion_apply_two_mul, hxy,
        X.evenSingularCohomologyInclusion_apply_two_mul]
  refine (Commute.isRegular_iff (X.commute_evenSingularCohomologyInclusion c)).2
    (isLeftRegular_of_non_zero_divisor _ fun x hx ↦ ?_)
  obtain ⟨x, rfl⟩ := hsurj x
  rw [← map_mul, map_eq_zero_iff _ hinj] at hx
  rw [(mul_left_mem_nonZeroDivisors_eq_zero_iff hc).1 hx, map_zero]

end TopCat
