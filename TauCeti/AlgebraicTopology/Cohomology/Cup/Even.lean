/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring

/-!
# Even classes are central in the cohomology ring

The even cohomology ring `⨁ i, H²ⁱ(X; k)` of a space `X` is commutative
(`TopCat.evenSingularCohomologyGCommRing`), while the whole cohomology ring `⨁ n, Hⁿ(X; k)` is only
graded commutative. This file defines the inclusion of the first ring into the second,

`TopCat.evenSingularCohomologyInclusion : ⨁ i, H²ⁱ(X; k) →ₐ[k] ⨁ n, Hⁿ(X; k)`,

and proves that its image is central: a class of even degree commutes with every class, since the
sign `(-1)^(p q)` of graded commutativity is `1` when `p` is even
(`TopCat.commute_evenSingularCohomologyInclusion`). The inclusion is natural in `X`.

So the cohomology ring of `X`, and that of every space over `X`, is an algebra over the commutative
ring `⨁ i, H²ⁱ(X; k)`, and can be localized at sets of even classes, such as Chern classes.

## Main definitions and results

* `TopCat.evenSingularCohomologyInclusion`: the inclusion of the even cohomology ring in the
  cohomology ring.
* `TopCat.evenSingularCohomologyInclusion_apply_two_mul`,
  `TopCat.evenSingularCohomologyInclusion_apply_of_odd`: the components of an even class.
* `TopCat.evenSingularCohomologyInclusion_injective`: the inclusion is injective.
* `TopCat.evenSingularCohomologyInclusion_surjective_of_isZero_odd`: the inclusion is surjective if
  the cohomology of `X` vanishes in odd degrees.
* `TopCat.commute_evenSingularCohomologyInclusion`: even classes commute with all classes.
* `TopCat.commute_of_singularCohomology_of_even`: a homogeneous class of even degree commutes with
  all classes.
* `TopCat.singularCohomologyAlgHom_evenSingularCohomologyInclusion`: the inclusion commutes with
  pullbacks along continuous maps.
* `TopCat.commute_singularCohomologyAlgHom_evenSingularCohomologyInclusion`: even classes of `Y`
  are central in the cohomology ring of every space over `Y`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, Theorem 3.11 (graded commutativity).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory DirectSum

universe w

namespace TopCat

variable {k : Type w} [CommRing k] (X : TopCat.{w})

/-- **The inclusion of the even cohomology ring** `⨁ i, H²ⁱ(X; k)` in the cohomology ring
`⨁ n, Hⁿ(X; k)`, as a homomorphism of `k`-algebras: it sends a class of the summand of index `i`
to the same class in the summand of degree `2 * i`. -/
def evenSingularCohomologyInclusion :
    (⨁ i, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) :
        Type w)) →ₐ[k]
      ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w) :=
  toAlgebra k _ (fun i ↦ lof k ℕ
      (fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w))
      (2 * i))
    (by
      rw [evenSingularCohomologyGCommRing_gOne, lof_eq_of]
      exact (one_singularCohomology X).symm)
    (fun {i j} a b ↦ by
      rw [evenSingularCohomologyGCommRing_gMul, lof_eq_of, lof_eq_of, lof_eq_of, of_singularCup])

/-- The inclusion of the even cohomology ring sends a class `a ∈ H²ⁱ(X; k)` to `a`. -/
@[simp]
theorem evenSingularCohomologyInclusion_of {i : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i)) :
    X.evenSingularCohomologyInclusion (DirectSum.of _ i a) = DirectSum.of _ (2 * i) a := by
  rw [evenSingularCohomologyInclusion, toAlgebra_apply]
  refine (toSemiring_of (A := fun i ↦
    (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) : Type w))
    _ _ _ i a).trans ?_
  exact lof_eq_of k ℕ _ (2 * i) _

/-- The component of degree `2 * i` of an even class is its component of index `i`. -/
@[simp]
theorem evenSingularCohomologyInclusion_apply_two_mul
    (x : ⨁ i, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) :
        Type w)) (i : ℕ) :
    X.evenSingularCohomologyInclusion x (2 * i) = x i := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, hx, hy]
  | of j a =>
    rw [evenSingularCohomologyInclusion_of]
    by_cases h : j = i
    · subst h
      rw [of_eq_same, of_eq_same]
    · rw [of_eq_of_ne _ _ _ (Ne.symm h), of_eq_of_ne _ _ _ (by omega)]

/-- An even class has no component of odd degree. -/
theorem evenSingularCohomologyInclusion_apply_of_odd
    (x : ⨁ i, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) :
        Type w)) {n : ℕ} (hn : Odd n) :
    X.evenSingularCohomologyInclusion x n = 0 := by
  obtain ⟨m, rfl⟩ := hn
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, hx, hy, add_zero]
  | of j a => rw [evenSingularCohomologyInclusion_of, of_eq_of_ne _ _ _ (by omega)]

/-- **The inclusion of the even cohomology ring is injective.** -/
theorem evenSingularCohomologyInclusion_injective :
    Function.Injective (X.evenSingularCohomologyInclusion (k := k)) := fun x y hxy ↦
  DirectSum.ext fun i ↦ by
    rw [← X.evenSingularCohomologyInclusion_apply_two_mul, hxy,
      X.evenSingularCohomologyInclusion_apply_two_mul]

/-- **If the cohomology of `X` vanishes in odd degrees, every class is even**: the inclusion of the
even cohomology ring in the cohomology ring is then surjective. -/
theorem evenSingularCohomologyInclusion_surjective_of_isZero_odd
    (hX : ∀ n, Odd n → IsZero
      (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n)) :
    Function.Surjective (X.evenSingularCohomologyInclusion (k := k)) := fun x ↦ by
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

/-- **Even classes are central**: they commute with every class of the cohomology ring. -/
theorem commute_evenSingularCohomologyInclusion
    (x : ⨁ i, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) :
        Type w))
    (y : ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)) :
    Commute (X.evenSingularCohomologyInclusion x) y := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => rw [map_add]; exact hx.add_left hx'
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y y' hy hy' => exact hy.add_right hy'
    | of q b =>
      rw [evenSingularCohomologyInclusion_of, commute_iff_eq, ← X.of_singularCup rfl a b,
        ← X.of_singularCup (add_comm q (2 * i)) b a,
        X.singularCup_gradedComm_tensorUnit k (μ := (λ_ _).hom) (by simp [unitors_inv_equal])
          (rfl : 2 * i + q = 2 * i + q) a b, Even.neg_one_pow ⟨i * q, by ring⟩, one_smul]

/-- **A homogeneous class of even degree is central** in the cohomology ring. -/
theorem commute_of_singularCohomology_of_even {n : ℕ} (hn : Even n)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n)
    (y : ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)) :
    Commute (DirectSum.of (fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) n : Type w)) n a) y := by
  obtain ⟨i, rfl⟩ := hn.exists_two_nsmul
  have h := X.commute_evenSingularCohomologyInclusion (DirectSum.of (fun i ↦
    (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) : Type w)) i a) y
  rwa [evenSingularCohomologyInclusion_of] at h

/-- **Naturality of the inclusion of the even cohomology ring**: it commutes with the pullback along
a continuous map. -/
theorem singularCohomologyAlgHom_evenSingularCohomologyInclusion {X Y : TopCat.{w}} (f : X ⟶ Y)
    (y : ⨁ i, (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) :
        Type w)) :
    singularCohomologyAlgHom f (Y.evenSingularCohomologyInclusion y) =
      X.evenSingularCohomologyInclusion (evenSingularCohomologyAlgHom f y) := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | of i a => simp

/-- **Even classes pulled back from a space `Y` are central** in the cohomology ring of every space
`X` over `Y`. -/
theorem commute_singularCohomologyAlgHom_evenSingularCohomologyInclusion {X Y : TopCat.{w}}
    (f : X ⟶ Y)
    (y : ⨁ i, (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) :
        Type w))
    (x : ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)) :
    Commute (singularCohomologyAlgHom f (Y.evenSingularCohomologyInclusion y)) x := by
  rw [singularCohomologyAlgHom_evenSingularCohomologyInclusion]
  exact X.commute_evenSingularCohomologyInclusion _ x

end TopCat
