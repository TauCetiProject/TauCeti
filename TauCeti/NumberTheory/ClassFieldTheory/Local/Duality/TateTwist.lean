/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.TateTwist.Dual
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.RootsOfUnity
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.Cardinality
public import TauCeti.NumberTheory.ClassFieldTheory.Local.EulerCharacteristic.Theorem
public import TauCeti.NumberTheory.Cyclotomic.WInvariant.Basic
import TauCeti.FieldTheory.GaloisCohomology.TateTwist.Invariants
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Dual
import TauCeti.NumberTheory.Cyclotomic.WInvariant.Finite
import TauCeti.NumberTheory.Cyclotomic.WInvariant.LocalField

/-!
# The Galois cohomology of a local field with coefficients in the finite Tate twists

Let `K` be a nonarchimedean local field, `n` a natural number invertible in `K` and
`ℤ/n(j) = μₙ^{⊗j}` the finite Tate twist of weight `j` (`TauCeti.FiniteTateTwist K n j`), for an
integer `j`. This file determines `H⁰(K, ℤ/n(j))` and `H²(K, ℤ/n(j))`, and the order of
`H¹(K, ℤ/n(j))`, in terms of the numbers `w_j(K) = #H⁰(K, ℚ/ℤ(j))` (`TauCeti.wInvariant`).

The Kummer dual `Hom(ℤ/n(j), μₙ)` is `ℤ/n(1 - j)`, so local Tate duality in degree two is an
isomorphism

```text
H²(K, ℤ/n(j)) ≃ Hom(H⁰(K, ℤ/n(1 - j)), ℤ/n).
```

The group `H⁰(K, ℤ/n(j))` is the `n`-torsion of `H⁰(K, ℚ/ℤ(j))`, which is finite and cyclic for
`j ≠ 0`, and `w_{1-j}(K) = w_{j-1}(K)`. So `H⁰(K, ℤ/n(j))` and `H²(K, ℤ/n(j))` are cyclic, of orders
`gcd(n, w_j(K))` and `gcd(n, w_{j-1}(K))`. For a finite extension `K` of `ℚ_p`, Tate's
Euler characteristic formula then gives

```text
#H¹(K, ℤ/n(j)) = gcd(n, w_j(K)) · gcd(n, w_{j-1}(K)) · p ^ ([K : ℚ_p] · v_p(n)).
```

In weight `0` the group `H⁰(K, ℚ/ℤ(0))` consists of all roots of unity of the separable closure, the
prime-to-`char K` part of `ℚ/ℤ`. It is infinite, and `w_0(K) = 0`. As `gcd(n, 0) = n`, the
formulas hold in all weights, including `H⁰(K, ℤ/n(0)) = ℤ/n` and `H²(K, ℤ/n(1)) ≃ ℤ/n`.

If `n = ℓ ^ m` is a power of `ℓ` and `W_j(K)` is finite, `w_j(K)` can be replaced in
`gcd(n, w_j(K))` by the order of the `ℓ`-primary part of `W_j(K)`, by
`TauCeti.WInvariant.gcd_pow_natCard_primary`.

## Main definitions

* `TauCeti.ClassFieldTheory.h2FiniteTateTwistEquiv`: local Tate duality
  `H²(K, ℤ/n(j)) ≃ Hom(H⁰(K, ℤ/n(i)), ℤ/n)` for `i + j = 1`.

## Main results

* `TauCeti.ClassFieldTheory.natCard_H0_finiteTateTwist`,
  `TauCeti.ClassFieldTheory.natCard_H2_finiteTateTwist`: the orders of `H⁰(K, ℤ/n(j))` and
  `H²(K, ℤ/n(j))`.
* `TauCeti.ClassFieldTheory.nonempty_H2_finiteTateTwist_addEquiv_zmod`: `H²(K, ℤ/n(j))` is cyclic.
* `TauCeti.ClassFieldTheory.natCard_H1_finiteTateTwist`: the order of `H¹(K, ℤ/n(j))` for a finite
  extension `K` of `ℚ_p`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter VI, §7.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (7.2.6) and (7.3.1).
* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., I, Corollary 2.3 and Theorem 2.8.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open ContCohomology FiniteTateTwist

/-! ### Invariants -/

/-- **`#H⁰(K, ℤ/n(j)) = gcd(n, w_j(K))`** for every integer `j`, where `w_0(K) = 0`. -/
theorem natCard_H0_finiteTateTwist (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ) [NeZero (n : K)] (j : ℤ) :
    Nat.card (H0 (AbsoluteGaloisGroup K) (FiniteTateTwist K n j)) =
      n.gcd (wInvariant K (SeparableClosure K) j) := by
  obtain rfl | hj := eq_or_ne j 0
  · have := WInvariant.infinite_zero K (SeparableClosure K)
    rw [natCard_H0_weight_zero, wInvariant_def, Nat.card_eq_zero_of_infinite, Nat.gcd_zero_right]
  · have := WInvariant.finite_of_isNonarchimedeanLocalField K (SeparableClosure K) hj
    exact natCard_H0_eq_gcd j

/-! ### Duality -/

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {n : ℕ} [NeZero (n : K)] {i j : ℤ}

/-- **Local Tate duality for the finite Tate twists**: for `i + j = 1`, the group `H²(K, ℤ/n(j))` is
the dual of `H⁰(K, ℤ/n(i))`. A class `x` is sent to the homomorphism `y ↦ inv (x ∪ y)`, where the
cup product is taken along the multiplication `ℤ/n(i) × ℤ/n(j) → μₙ` and `inv` is the local
invariant. -/
def h2FiniteTateTwistEquiv (h : i + j = 1) :
    H2 (AbsoluteGaloisGroup K) (FiniteTateTwist K n j) ≃+
      (H0 (AbsoluteGaloisGroup K) (FiniteTateTwist K n i) →+ ZMod n) :=
  have : NeZero n := .of_neZero_natCast K
  (AddEquiv.ofBijective
      (dualityMap2 (AbsoluteGaloisGroup K) (FiniteTateTwist K n j) (KummerCoeff K n))
      (dualityMap2_kummerCoeff_bijective (NeZero.ne (n : K)).isUnit
        (FiniteTateTwist K n j) (ZModModule.char_nsmul_eq_zero n))).trans <|
    (invariantsEquivKummerDual (K := K) (n := n) h).symm.addMonoidHomCongrLeft.trans
      (explicitH2MuEquivZMod K (NeZero.ne (n : K)).isUnit).addMonoidHomCongrRight

/-- The duality isomorphism is Tate's duality map `dualityMap2` for `ℤ/n(j)`, followed by the local
invariant `H²(K, μₙ) ≃ ℤ/n`. -/
@[simp]
theorem h2FiniteTateTwistEquiv_apply (h : i + j = 1)
    (x : H2 (AbsoluteGaloisGroup K) (FiniteTateTwist K n j))
    (y : H0 (AbsoluteGaloisGroup K) (FiniteTateTwist K n i)) :
    h2FiniteTateTwistEquiv h x y =
      explicitH2MuEquivZMod K (NeZero.ne (n : K)).isUnit
        (dualityMap2 _ _ _ x (invariantsEquivKummerDual h y)) := by
  simp [h2FiniteTateTwistEquiv]

/-! ### Orders -/

variable (K n) in
/-- **`#H²(K, ℤ/n(j)) = gcd(n, w_{j-1}(K))`** for every integer `j`, where `w_0(K) = 0`. -/
theorem natCard_H2_finiteTateTwist (j : ℤ) :
    Nat.card (H2 (AbsoluteGaloisGroup K) (FiniteTateTwist K n j)) =
      n.gcd (wInvariant K (SeparableClosure K) (j - 1)) := by
  have : NeZero n := .of_neZero_natCast K
  rw [natCard_H2_eq_natCard_H0_internalHom (NeZero.ne (n : K)).isUnit _
      (ZModModule.char_nsmul_eq_zero n),
    ← Nat.card_congr (invariantsEquivKummerDual (sub_add_cancel 1 j)).toEquiv,
    natCard_H0_finiteTateTwist, ← neg_sub, wInvariant_neg]

omit [NeZero (n : K)] in
/-- **`H²(K, ℤ/n(j))` is cyclic**, for every `n` and `j`. -/
instance : IsAddCyclic (H2 (AbsoluteGaloisGroup K) (FiniteTateTwist K n j)) := by
  cases isEmpty_or_nonempty (ZMod n ≃ₗ[ZMod n] KummerCoeff K n) with
  | inl _ => infer_instance -- the coefficients are zero
  | inr h =>
    have : NeZero (n : K) := ⟨nonempty_zmodLinearEquiv_kummerCoeff_iff.1 h⟩
    let e := h2FiniteTateTwistEquiv (K := K) (n := n) (sub_add_cancel 1 j)
    exact isAddCyclic_of_surjective e.symm e.symm.surjective

variable (K n) in
/-- **`H²(K, ℤ/n(j)) ≃ ℤ/gcd(n, w_{j-1}(K))`**, noncanonically. -/
theorem nonempty_H2_finiteTateTwist_addEquiv_zmod (j : ℤ) :
    Nonempty (H2 (AbsoluteGaloisGroup K) (FiniteTateTwist K n j) ≃+
      ZMod (n.gcd (wInvariant K (SeparableClosure K) (j - 1)))) :=
  ⟨addEquivOfAddCyclicCardEq <| by rw [natCard_H2_finiteTateTwist, Nat.card_zmod]⟩

variable (K) in
/-- **The order of `H¹(K, ℤ/n(j))`** for a finite extension `K` of `ℚ_p`, every `n ≠ 0` and every
integer `j`: it is `gcd(n, w_j(K)) · gcd(n, w_{j-1}(K)) · p ^ ([K : ℚ_p] · v_p(n))`, where
`w_0(K) = 0`. -/
theorem natCard_H1_finiteTateTwist (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p] (n : ℕ)
    [NeZero n] (j : ℤ) :
    Nat.card (H1 (AbsoluteGaloisGroup K) (FiniteTateTwist K n j)) =
      n.gcd (wInvariant K (SeparableClosure K) j) *
        n.gcd (wInvariant K (SeparableClosure K) (j - 1)) *
          p ^ (Module.finrank ℚ_[p] K * padicValNat p n) := by
  have := FinitePadicExtension.charZero K p
  rw [natCard_H1_eq_mul p K, natCard_H0_finiteTateTwist, natCard_H2_finiteTateTwist, natCard_eq]

end TauCeti.ClassFieldTheory
