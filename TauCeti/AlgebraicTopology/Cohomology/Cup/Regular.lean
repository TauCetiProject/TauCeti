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
  for every `n` (`TopCat.isRegular_of_singularCohomology_iff`). Left and right multiplication need
  not be distinguished, since homogeneous classes commute up to sign.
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

variable {k : Type w} [CommRing k] {X : TopCat.{w}}

/-- **Regular classes of the cohomology ring**: a class `c` of degree `m` is a regular element of
`H*(X; k)` exactly when the cup product `a ↦ a ⌣ c` has trivial kernel on the cohomology in every
degree. -/
theorem isRegular_of_singularCohomology_iff {m : ℕ}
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
  refine isRegular_of_singularCohomology_iff.2 fun i l hl a ha ↦
    DirectSum.of_injective i (hbc.left ?_)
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
  refine (Commute.isRegular_iff (X.commute_evenSingularCohomologyInclusion c)).2
    (isLeftRegular_of_non_zero_divisor _ fun x hx ↦ ?_)
  obtain ⟨x, rfl⟩ := X.evenSingularCohomologyInclusion_surjective_of_isZero_odd hX x
  rw [← map_mul, map_eq_zero_iff _ X.evenSingularCohomologyInclusion_injective] at hx
  rw [(mul_left_mem_nonZeroDivisors_eq_zero_iff hc).1 hx, map_zero]

end TopCat
