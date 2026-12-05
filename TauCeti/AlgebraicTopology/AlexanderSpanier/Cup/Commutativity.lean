/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.AlexanderSpanier.Cup.Relative
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Reverse

import all TauCeti.AlgebraicTopology.AlexanderSpanier.Cup.Basic
import TauCeti.Data.Nat.Choose.Basic

/-!
# Graded commutativity of the Alexander–Spanier cup product

Let `X` be a topological space and `Λ` a commutative algebra over a commutative ring `R`. The cup
product on Alexander–Spanier cohomology (`TauCeti.AlexanderSpanier.cohomologyCup`) is **graded
commutative**:

`β ⌣ α = (-1) ^ (p q) α ⌣ β`

for classes `α ∈ Hᵖ(X; Λ)` and `β ∈ H^q(X; Λ)`
(`TauCeti.AlexanderSpanier.cohomologyCup_comm`). Together with associativity and the unit of
`TauCeti.AlgebraicTopology.AlexanderSpanier.Cup.Basic`, this makes `⊕ₚ Hᵖ(X; Λ)` a
graded-commutative graded `R`-algebra. In particular a class of odd degree anticommutes with
itself, so its square vanishes when `2` is invertible in `R`
(`TauCeti.AlexanderSpanier.cohomologyCup_self_eq_zero_of_odd`), for instance over `ℝ`.

The cup product is not graded commutative on cochains: it multiplies the value of one cochain on
the front face of a tuple with the value of the other on the back face. The order-reversing
operator `ρ` of `TauCeti.AlgebraicTopology.AlexanderSpanier.Reverse` exchanges front and back
faces, `ρ (ρ b ⌣ ρ a) = (-1) ^ (p q) a ⌣ b` (`TauCeti.AlexanderSpanier.reverse_f_cup_reverse`),
and it fixes the class of every cocycle
(`TauCeti.AlexanderSpanier.homologyπ_cyclesMap_reverse`). These two facts give graded
commutativity on cohomology. The sign `(-1) ^ (p q)` is the Koszul sign of exchanging a class of
degree `p` with one of degree `q`.

The same argument applies to a pair `(X, A)`. The order-reversing operator preserves relative
cochains and fixes relative classes
(`TauCeti.AlexanderSpanier.homologyπ_cyclesMap_relativeReverse`), so the product `β ⌣ α` of a
relative class `β ∈ H^q(X, A; Λ)` with a class `α ∈ Hᵖ(X; Λ)`
(`TauCeti.AlexanderSpanier.relativeCohomologyCupRight`) is `(-1) ^ (p q) α ⌣ β`, for the relative
cup product `α ⌣ β` of `TauCeti.AlexanderSpanier.relativeCohomologyCup`
(`TauCeti.AlexanderSpanier.relativeCohomologyCupRight_comm`).

The argument and the shape of the statements follow the Čech version,
`TauCeti.CategoryTheory.cechReverse_cechCup_cechReverse` and
`TauCeti.CategoryTheory.cechCupHomology_comm`.

## Main results

* `TauCeti.AlexanderSpanier.reverse_f_cup_reverse`: `ρ (ρ b ⌣ ρ a) = (-1) ^ (p q) a ⌣ b` on
  cochains.
* `TauCeti.AlexanderSpanier.cohomologyCup_comm`: graded commutativity of the cup product on
  Alexander–Spanier cohomology.
* `TauCeti.AlexanderSpanier.cohomologyCup_self_eq_zero_of_odd`: when `2` is invertible, the cup
  square of a class of odd degree vanishes.
* `TauCeti.AlexanderSpanier.relativeCohomologyCupRight_comm`: the two relative cup products
  `Hᵖ(X; Λ) × H^q(X, A; Λ) → Hⁿ(X, A; Λ)` and `H^q(X, A; Λ) × Hᵖ(X; Λ) → Hⁿ(X, A; Λ)` differ by
  the Koszul sign `(-1) ^ (p q)`.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw–Hill, 1966, Chapter 6, Section 6.5.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex

universe w u v

namespace TauCeti.AlexanderSpanier

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {Λ : Type v} [CommRing Λ]
  [Algebra R Λ]

/-- **The order-reversing operator reverses cup products.** For commutative coefficients,
`ρ (ρ b ⌣ ρ a) = (-1) ^ (p q) a ⌣ b` for Alexander–Spanier cochains `a` of degree `p` and `b` of
degree `q`. The cup product is not graded commutative on cochains; this identity, together with
the fact that `ρ` fixes the class of every cocycle, makes it graded commutative on cohomology. -/
theorem reverse_f_cup_reverse {p q n : ℕ} (h : p + q = n) (a : (cochainComplex R X Λ).X p)
    (b : (cochainComplex R X Λ).X q) :
    ((reverse R X Λ).f n).hom (cup R X Λ q p n (by omega) (((reverse R X Λ).f q).hom b)
        (((reverse R X Λ).f p).hom a)) =
      (-1 : ℤ) ^ (p * q) • cup R X Λ p q n h a b := by
  subst h
  obtain ⟨φ, rfl⟩ := cochainClass_surjective p a
  obtain ⟨ψ, rfl⟩ := cochainClass_surjective q b
  simp only [reverse_f_cochainClass, cup_cochainClass, ← map_zsmul]
  congr 1
  funext y
  rw [Pi.smul_apply, smul_mul_smul_comm, mul_comm (ψ _), smul_smul,
    Nat.neg_one_pow_add_add_one_choose_two_mul]
  congr 2 <;> exact apply_comp_eq_of_val _ y fun i ↦ by simp [Fin.val_rev]; omega

/-- **Graded commutativity** of the cup product in Alexander–Spanier cohomology: for commutative
coefficients, `β ⌣ α = (-1) ^ (p q) α ⌣ β` for classes `α` of degree `p` and `β` of degree `q`. -/
theorem cohomologyCup_comm {p q n : ℕ} (h : p + q = n) (h' : q + p = n)
    (α : cohomology R X Λ p) (β : cohomology R X Λ q) :
    cohomologyCup R X Λ q p n h' β α = (-1 : ℤ) ^ (p * q) • cohomologyCup R X Λ p q n h α β := by
  obtain ⟨a, rfl⟩ := (cochainComplex R X Λ).moduleCat_homologyπ_surjective p α
  obtain ⟨b, rfl⟩ := (cochainComplex R X Λ).moduleCat_homologyπ_surjective q β
  -- Replace `a` and `b` by their reversals, then `ρ a ⌣ ρ b` by its reversal, on the right.
  conv_rhs => rw [← homologyπ_cyclesMap_reverse a, ← homologyπ_cyclesMap_reverse b,
    cohomologyCup_homologyπ, ← homologyπ_cyclesMap_reverse, ← map_zsmul]
  rw [cohomologyCup_homologyπ]
  congr 1
  apply moduleCat_iCycles_injective
  rw [map_zsmul, moduleCat_iCycles_cyclesMap_apply,
    TauCeti.CochainComplex.iCycles_moduleCatCyclesMap₂,
    TauCeti.CochainComplex.iCycles_moduleCatCyclesMap₂, moduleCat_iCycles_cyclesMap_apply,
    moduleCat_iCycles_cyclesMap_apply, reverse_f_cup_reverse h', smul_smul, mul_comm q p,
    ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul]

/-- **Odd classes square to zero** when `2` is invertible: by graded commutativity a class `α` of
odd degree anticommutes with itself, `α ⌣ α = -(α ⌣ α)`, so `α ⌣ α = 0`. -/
theorem cohomologyCup_self_eq_zero_of_odd (h2 : IsUnit (2 : R)) {p n : ℕ} (hp : Odd p)
    (h : p + p = n) (α : cohomology R X Λ p) : cohomologyCup R X Λ p p n h α α = 0 := by
  have hα := cohomologyCup_comm h h α α
  rw [(hp.mul hp).neg_one_pow, neg_one_zsmul, eq_neg_iff_add_eq_zero, ← two_smul R] at hα
  exact (h2.smul_left_cancel (y := (0 : cohomology R X Λ n))).1 (by rwa [smul_zero])

/-! ### Relative cohomology -/

section Relative

variable (A : Set X)

/-- **The order-reversing operator exchanges the two relative cup products.** For commutative
coefficients, `ρ (ρ b ⌣ ρ a) = (-1) ^ (p q) a ⌣ b` for a cochain `a` of `X` of degree `p` and a
relative cochain `b` of `(X, A)` of degree `q`, where on the left `ρ b ⌣ ρ a` is the product with
the relative cochain on the left (`TauCeti.AlexanderSpanier.relativeCupRight`) and on the right
`a ⌣ b` is the product with the relative cochain on the right
(`TauCeti.AlexanderSpanier.relativeCup`). -/
theorem relativeReverse_f_relativeCupRight_relativeReverse {p q n : ℕ} (h : p + q = n)
    (a : (cochainComplex R X Λ).X p) (b : (relativeCochainComplex R Λ A).X q) :
    ((relativeReverse R Λ A).f n).hom (relativeCupRight R Λ A q p n (by omega)
        (((relativeReverse R Λ A).f q).hom b) (((reverse R X Λ).f p).hom a)) =
      (-1 : ℤ) ^ (p * q) • relativeCup R Λ A p q n h a b := by
  apply relativeCochainComplexι_f_injective R Λ A n
  simp [reverse_f_cup_reverse h]

/-- **Graded commutativity of the relative cup product**: for commutative coefficients,
`β ⌣ α = (-1) ^ (p q) α ⌣ β` for `α ∈ Hᵖ(X; Λ)` and `β ∈ H^q(X, A; Λ)`, where `β ⌣ α` is the
product with the relative class on the left (`TauCeti.AlexanderSpanier.relativeCohomologyCupRight`)
and `α ⌣ β` the product with the relative class on the right
(`TauCeti.AlexanderSpanier.relativeCohomologyCup`). -/
theorem relativeCohomologyCupRight_comm {p q n : ℕ} (h : p + q = n) (h' : q + p = n)
    (α : cohomology R X Λ p) (β : relativeCohomology R Λ A q) :
    relativeCohomologyCupRight R Λ A q p n h' β α =
      (-1 : ℤ) ^ (p * q) • relativeCohomologyCup R Λ A p q n h α β := by
  obtain ⟨a, rfl⟩ := (cochainComplex R X Λ).moduleCat_homologyπ_surjective p α
  obtain ⟨b, rfl⟩ := (relativeCochainComplex R Λ A).moduleCat_homologyπ_surjective q β
  -- Replace `a` and `b` by their reversals, then `ρ b ⌣ ρ a` by its reversal, on the left.
  conv_lhs => rw [← homologyπ_cyclesMap_reverse a, ← homologyπ_cyclesMap_relativeReverse b,
    relativeCohomologyCupRight_homologyπ, ← homologyπ_cyclesMap_relativeReverse]
  rw [relativeCohomologyCup_homologyπ, ← map_zsmul]
  congr 1
  apply moduleCat_iCycles_injective
  rw [map_zsmul, moduleCat_iCycles_cyclesMap_apply,
    TauCeti.CochainComplex.iCycles_moduleCatCyclesMap₂,
    TauCeti.CochainComplex.iCycles_moduleCatCyclesMap₂, moduleCat_iCycles_cyclesMap_apply,
    moduleCat_iCycles_cyclesMap_apply, relativeReverse_f_relativeCupRight_relativeReverse A h]

end Relative

end TauCeti.AlexanderSpanier
