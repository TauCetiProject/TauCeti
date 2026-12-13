/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/

module

public import TauCeti.NumberTheory.ModularForms.Terry.MultisolutionCrumFactors.OperatorAlgebra

/-!
# Finite right division for Serre operators

Triangular quotient coefficients, Laurent transport, operator composition, finite right
division, and first-order composition.

Roadmap: `TauCetiRoadmap/ModularCovariantDifferentialEquations/README.md`, accepted in PR #5007.
Accepted-files packet SHA256:
`a5b3f7d59b738920afd55b87424cb0aecf9b22a00fa120067dda9b4c5dbdbeb6`.
-/


open Matrix UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups ModularForm Topology

namespace TauCeti

@[expose] public noncomputable section

namespace MultisolutionCrum

namespace SerreOperator

/-- Descending triangular division over an arbitrary commutative ring.  In applications `b a`
is the Laurent expansion of the dividend coefficient at order `r+a`, while `m b a` is the
expansion of the corresponding composition-monomial coefficient. -/
noncomputable def triangularQuotientCoeff {A : Type*} [CommRing A] {d : ℕ}
    (b : Fin (d + 1) → A) (m : Fin (d + 1) → Fin (d + 1) → A)
    (a : Fin (d + 1)) : A :=
  b a - ∑ x, if a < x then triangularQuotientCoeff b m x * m x a else 0
termination_by d - (a : ℕ)
decreasing_by
  omega

/-- Triangular right division commutes with every ring homomorphism.  Thus a supplied exact
Laurent-expansion homomorphism computes quotient series by the same finite recursion. -/
theorem map_triangularQuotientCoeff {A B : Type*} [CommRing A] [CommRing B]
    {d : ℕ} (φ : A →+* B) (b : Fin (d + 1) → A)
    (m : Fin (d + 1) → Fin (d + 1) → A) : ∀ a,
    φ (triangularQuotientCoeff b m a) =
      triangularQuotientCoeff (fun j ↦ φ (b j)) (fun j l ↦ φ (m j l)) a := by
  intro a
  generalize hn : d - (a : ℕ) = n
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
      rw [triangularQuotientCoeff, triangularQuotientCoeff, map_sub, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hax : a < x
      · simp only [hax, ↓reduceIte, map_mul]
        rw [ih (d - (x : ℕ)) (by omega) x rfl]
      · simp only [hax, ↓reduceIte, map_zero]

/-- Descending triangular recursion for the coefficients of the right quotient.  At stage `a`,
only the already constructed coefficients of strictly larger index occur. -/
noncomputable def rightQuotientCoeff {r d : ℕ} (L : SerreOperator (r + d))
    (R : SerreOperator r) (k : ℤ) (a : Fin (d + 1)) : ℍ → ℂ :=
  L.coeff (compIndex r a) -
    ∑ b, if a < b then
      rightQuotientCoeff L R k b * (composeMonomial R k b).coeff (compIndex r a)
    else 0
termination_by d - (a : ℕ)
decreasing_by
  omega

/-- The functional right-quotient recursion is exactly the generic triangular recursion. -/
theorem rightQuotientCoeff_eq_triangularQuotientCoeff {r d : ℕ}
    (L : SerreOperator (r + d)) (R : SerreOperator r) (k : ℤ) : ∀ a,
    rightQuotientCoeff L R k a =
      triangularQuotientCoeff
        (fun j ↦ L.coeff (compIndex r j))
        (fun j l ↦ (composeMonomial R k j).coeff (compIndex r l)) a := by
  intro a
  generalize hn : d - (a : ℕ) = n
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
      rw [rightQuotientCoeff, triangularQuotientCoeff]
      congr 1
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hax : a < x
      · simp only [hax, ↓reduceIte]
        rw [ih (d - (x : ℕ)) (by omega) x rfl]
      · simp only [hax, ↓reduceIte]

/-- Exact Laurent-series coefficients of the finite right quotient, for any supplied ring
homomorphism from the coefficient ring to Laurent series. -/
theorem laurentSeries_rightQuotientCoeff {r d : ℕ}
    (L : SerreOperator (r + d)) (R : SerreOperator r) (k : ℤ)
    (E : (ℍ → ℂ) →+* LaurentSeries ℂ) (a : Fin (d + 1)) :
    E (rightQuotientCoeff L R k a) =
      triangularQuotientCoeff
        (fun j ↦ E (L.coeff (compIndex r j)))
        (fun j l ↦ E ((composeMonomial R k j).coeff (compIndex r l))) a := by
  rw [rightQuotientCoeff_eq_triangularQuotientCoeff]
  exact map_triangularQuotientCoeff E _ _ a

/-- A verified lower bound for the actual Laurent order gives a finite principal cutoff. -/
theorem laurentSeries_coeff_eq_zero_below_order (q : LaurentSeries ℂ) {B n : ℤ}
    (hB : (B : WithTop ℤ) ≤ q.orderTop) (hn : n < B) : q.coeff n = 0 := by
  apply HahnSeries.coeff_eq_zero_of_lt_orderTop
  exact (WithTop.coe_lt_coe.mpr hn).trans_le hB

/-- The finite right quotient determined by descending comparison of the high coefficients. -/
noncomputable def rightQuotient {r d : ℕ} (L : SerreOperator (r + d))
    (R : SerreOperator r) (k : ℤ) : SerreOperator d where
  coeff := rightQuotientCoeff L R k

@[simp]
theorem rightQuotient_coeff {r d : ℕ} (L : SerreOperator (r + d))
    (R : SerreOperator r) (k : ℤ) (a : Fin (d + 1)) :
    (rightQuotient L R k).coeff a = rightQuotientCoeff L R k a := rfl

/-- The descending right quotient depends only on the coefficient germs of its right factor. -/
theorem rightQuotient_coeff_eqOn_of_right_eqOn {r d : ℕ} (L : SerreOperator (r + d))
    (R S : SerreOperator r) (k : ℤ) {U : Set ℍ} (hU : IsOpen U)
    (hRS : ∀ j, Set.EqOn (R.coeff j) (S.coeff j) U) :
    ∀ a, Set.EqOn ((rightQuotient L R k).coeff a)
      ((rightQuotient L S k).coeff a) U := by
  intro a
  rw [rightQuotient_coeff, rightQuotient_coeff]
  generalize hn : d - (a : ℕ) = n
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
      intro z hz
      rw [rightQuotientCoeff, rightQuotientCoeff]
      simp only [Pi.sub_apply, Finset.sum_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro b hb
      by_cases hab : a < b
      · simp only [hab, ↓reduceIte, Pi.mul_apply]
        rw [ih (d - (b : ℕ)) (by omega) b rfl hz,
          composeMonomial_coeff_eqOn R S k hU hRS b (compIndex r a) hz]
      · simp only [hab, ↓reduceIte, Pi.zero_apply]

/-- Right division of a monic operator by a monic operator produces a monic quotient. -/
theorem rightQuotient_isMonic {r d : ℕ} (L : SerreOperator (r + d))
    (R : SerreOperator r) (k : ℤ) (hL : L.IsMonic) :
    (rightQuotient L R k).IsMonic := by
  rw [IsMonic, rightQuotient_coeff, rightQuotientCoeff]
  have hidx : compIndex r (Fin.last d) = Fin.last (r + d) := by
    apply Fin.ext
    simp only [compIndex, Fin.val_last]
  rw [hidx, hL]
  have hsum :
      (∑ b, if Fin.last d < b then
        rightQuotientCoeff L R k b *
          (composeMonomial R k b).coeff (Fin.last (r + d)) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro b hb
    have hnot : ¬ Fin.last d < b := not_lt_of_ge (Fin.le_last b)
    simp only [hnot, ↓reduceIte]
  rw [hsum, sub_zero]

/-- Every monic order-zero Serre operator is the identity operator. -/
theorem eq_identity_of_order_zero_isMonic (Q : SerreOperator 0) (hQ : Q.IsMonic) :
    Q = identity := by
  cases Q with
  | mk q =>
      apply congrArg SerreOperator.mk
      funext j
      have hj : j = Fin.last 0 := by
        apply Fin.ext
        omega
      rw [hj]
      exact hQ

/-- In the full-order case, right division of a monic operator has identity quotient. -/
theorem rightQuotient_order_zero_eq_identity {r : ℕ} (L : SerreOperator (r + 0))
    (R : SerreOperator r) (k : ℤ) (hL : L.IsMonic) :
    rightQuotient L R k = identity := by
  apply eq_identity_of_order_zero_isMonic
  exact rightQuotient_isMonic L R k hL

/-- The recursively constructed quotient has holomorphic coefficients whenever the dividend and
right factor do. -/
theorem rightQuotient_coeff_mdifferentiable {r d : ℕ} (L : SerreOperator (r + d))
    (R : SerreOperator r) (k : ℤ) (hL : ∀ j, MDiff (L.coeff j))
    (hR : ∀ j, MDiff (R.coeff j)) : ∀ a, MDiff ((rightQuotient L R k).coeff a) := by
  intro a
  rw [rightQuotient_coeff]
  generalize hn : d - (a : ℕ) = n
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
      rw [rightQuotientCoeff]
      apply (hL (compIndex r a)).sub
      apply MDifferentiable.sum
      intro b hb
      by_cases hab : a < b
      · simp only [hab, ↓reduceIte]
        apply (ih (d - (b : ℕ)) (by omega) b rfl).mul
        exact composeMonomial_coeff_mdifferentiable R k hR b (compIndex r a)
      · simp only [hab, ↓reduceIte]
        exact mdifferentiable_const

/-- Descending triangular right division preserves the standard coefficient weights. -/
theorem rightQuotient_coeffCovariantAt {r d : ℕ} (L : SerreOperator (r + d))
    (R : SerreOperator r) (k : ℤ) (hR : ∀ j, MDiff (R.coeff j))
    (γ : SL(2, ℤ)) (hLcov : L.CoeffCovariantAt ((r + d : ℕ) : ℤ) γ)
    (hRcov : R.CoeffCovariantAt (r : ℤ) γ) :
    (rightQuotient L R k).CoeffCovariantAt (d : ℤ) γ := by
  intro a
  rw [rightQuotient_coeff]
  generalize hn : d - (a : ℕ) = n
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
      rw [rightQuotientCoeff]
      apply sub_slash_eq_of_slash_eq
      · have h := hLcov (compIndex r a)
        convert h using 1; simp only [compIndex]
        push_cast
        ring_nf
      · apply sum_slash_eq_of_slash_eq
        intro b
        by_cases hab : a < b
        · simp only [hab, ↓reduceIte]
          have hq := ih (d - (b : ℕ)) (by omega) b rfl
          have hm := composeMonomial_coeffCovariantAt R k hR γ hRcov b
            (compIndex r a)
          have hp := mul_slash_eq_of_slash_eq hq hm
          have ha : (a : ℕ) ≤ d := Nat.le_of_lt_succ a.isLt
          have hb : (b : ℕ) ≤ d := Nat.le_of_lt_succ b.isLt
          convert hp using 1; simp only [compIndex]
          push_cast
          ring_nf
        · simp only [hab, ↓reduceIte]
          simp

/-- Explicit composition of a quotient operator on the left with a right factor. -/
def comp {d r : ℕ} (Q : SerreOperator d) (R : SerreOperator r) (k : ℤ) :
    SerreOperator (r + d) where
  coeff := fun l z ↦ ∑ a, Q.coeff a z * (composeMonomial R k a).coeff l z

/-- Explicit operator composition agrees with nested semantic application on every holomorphic
input. -/
theorem comp_apply {d r : ℕ} (Q : SerreOperator d) (R : SerreOperator r) (k : ℤ)
    (y : ℍ → ℂ) (hR : ∀ j, MDiff (R.coeff j)) (hy : MDiff y) (z : ℍ) :
    (comp Q R k).apply k y z = Q.apply (k + 2 * r) (fun w ↦ R.apply k y w) z := by
  rw [apply, apply]
  change (∑ l, (∑ a, Q.coeff a z * (composeMonomial R k a).coeff l z) *
      serreIterate k l y z) = _
  calc
    _ = ∑ l, ∑ a, Q.coeff a z *
        ((composeMonomial R k a).coeff l z * serreIterate k l y z) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = ∑ a, ∑ l, Q.coeff a z *
        ((composeMonomial R k a).coeff l z * serreIterate k l y z) :=
      Finset.sum_comm
    _ = ∑ a, Q.coeff a z * (composeMonomial R k a).apply k y z := by
      apply Finset.sum_congr rfl
      intro a _
      rw [apply, Finset.mul_sum]
    _ = ∑ a, Q.coeff a z *
        serreIterate (k + 2 * r) a (fun w ↦ R.apply k y w) z := by
      apply Finset.sum_congr rfl
      intro a _
      rw [composeMonomial_apply R k a y hR hy]

/-- Explicit operator composition agrees with nested semantic application on an open subdomain. -/
theorem comp_apply_on {d r : ℕ} (Q : SerreOperator d) (R : SerreOperator r) (k : ℤ)
    (y : ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U)
    (hR : ∀ j, MDiff[U] (R.coeff j)) (hy : MDiff[U] y) : ∀ z ∈ U,
    (comp Q R k).apply k y z = Q.apply (k + 2 * r) (fun w ↦ R.apply k y w) z := by
  intro z hz
  rw [apply, apply]
  change (∑ l, (∑ a, Q.coeff a z * (composeMonomial R k a).coeff l z) *
      serreIterate k l y z) = _
  calc
    _ = ∑ l, ∑ a, Q.coeff a z *
        ((composeMonomial R k a).coeff l z * serreIterate k l y z) := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ = ∑ a, ∑ l, Q.coeff a z *
        ((composeMonomial R k a).coeff l z * serreIterate k l y z) :=
      Finset.sum_comm
    _ = ∑ a, Q.coeff a z * (composeMonomial R k a).apply k y z := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [apply, Finset.mul_sum]
    _ = ∑ a, Q.coeff a z *
        serreIterate (k + 2 * r) a (fun w ↦ R.apply k y w) z := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [composeMonomial_apply_on R k a y hU hR hy z hz]

/-- A composition annihilates an input locally on an open set whenever its right factor does.
The conclusion uses germ congruence of Serre iterates, so no global vanishing assumption is made. -/
theorem comp_apply_eq_zero_on_open {d r : ℕ} (Q : SerreOperator d) (R : SerreOperator r)
    (k : ℤ) (y : ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U)
    (hR : ∀ j, MDiff (R.coeff j)) (hy : MDiff y)
    (hzero : ∀ z ∈ U, R.apply k y z = 0) :
    ∀ z ∈ U, (comp Q R k).apply k y z = 0 := by
  intro z hz
  rw [comp_apply Q R k y hR hy z, apply]
  apply Finset.sum_eq_zero
  intro a ha
  rw [serreIterate_eq_zero_on_open (k + 2 * r) hU hzero a z hz, mul_zero]

/-- A composition annihilates an input on an open set under coefficient and input holomorphy only
on that set. -/
theorem comp_apply_eq_zero_on_open_of_mdifferentiableOn {d r : ℕ}
    (Q : SerreOperator d) (R : SerreOperator r) (k : ℤ) (y : ℍ → ℂ) {U : Set ℍ}
    (hU : IsOpen U) (hR : ∀ j, MDiff[U] (R.coeff j)) (hy : MDiff[U] y)
    (hzero : ∀ z ∈ U, R.apply k y z = 0) :
    ∀ z ∈ U, (comp Q R k).apply k y z = 0 := by
  intro z hz
  rw [comp_apply_on Q R k y hU hR hy z hz, apply]
  apply Finset.sum_eq_zero
  intro a ha
  rw [serreIterate_eq_zero_on_open (k + 2 * r) hU hzero a z hz, mul_zero]

/-- Composition has holomorphic coefficients when both input operators do. -/
theorem comp_coeff_mdifferentiable {d r : ℕ} (Q : SerreOperator d) (R : SerreOperator r)
    (k : ℤ) (hQ : ∀ j, MDiff (Q.coeff j)) (hR : ∀ j, MDiff (R.coeff j)) :
    ∀ l, MDiff ((comp Q R k).coeff l) := by
  intro l
  have hsum : MDiff (∑ a, fun z ↦
      Q.coeff a z * (composeMonomial R k a).coeff l z) := by
    apply MDifferentiable.sum
    intro a _
    exact (hQ a).mul (composeMonomial_coeff_mdifferentiable R k hR a l)
  convert hsum using 1
  funext z
  simp [comp]

/-- Composition of monic finite Serre operators is monic. -/
theorem comp_isMonic {d r : ℕ} (Q : SerreOperator d) (R : SerreOperator r) (k : ℤ)
    (hQ : Q.IsMonic) (hR : R.IsMonic) : (comp Q R k).IsMonic := by
  funext z
  rw [show (comp Q R k).coeff (Fin.last (r + d)) z =
      ∑ a, Q.coeff a z * (composeMonomial R k a).coeff (Fin.last (r + d)) z by rfl]
  rw [Fin.sum_univ_castSucc]
  simp_rw [composeMonomial_coeff_last_eq_zero R k]
  rw [composeMonomial_last_isMonic R k hR]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Pi.one_apply, mul_one]
  exact congrFun hQ z

/-- At derivative order `r+a`, composition is triangular in the quotient coefficients: its
diagonal term is `Qₐ` times the top coefficient of `R`, and only strictly higher quotient
coefficients remain. -/
theorem comp_coeff_compIndex_eq_mul_last {r d : ℕ} (Q : SerreOperator d)
    (R : SerreOperator r) (k : ℤ) (a : Fin (d + 1)) :
    (comp Q R k).coeff (compIndex r a) = Q.coeff a * R.coeff (Fin.last r) +
      ∑ b, if a < b then Q.coeff b * (composeMonomial R k b).coeff (compIndex r a) else 0 := by
  funext z
  let f : Fin (d + 1) → ℂ := fun b ↦
    Q.coeff b z * (composeMonomial R k b).coeff (compIndex r a) z
  change (∑ b, f b) = Q.coeff a z * R.coeff (Fin.last r) z +
    (∑ b, if a < b then Q.coeff b *
      (composeMonomial R k b).coeff (compIndex r a) else 0) z
  have hsplit :
      (∑ b, f b) =
        (∑ b, if b = a then f b else 0) + (∑ b, if a < b then f b else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    rcases lt_trichotomy b a with hba | hba | hab
    · have hz := congrFun (composeMonomial_coeff_compIndex_eq_zero_of_lt R k a b hba) z
      simp only [Pi.zero_apply] at hz
      simp only [f, hz, mul_zero, ne_of_lt hba, ↓reduceIte, not_lt_of_ge (le_of_lt hba),
        zero_add]
    · subst b
      simp only [↓reduceIte, lt_self_iff_false, add_zero]
    · simp only [ne_of_gt hab, ↓reduceIte, hab, zero_add]
  rw [hsplit]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hdiag := congrFun (composeMonomial_coeff_compIndex_self_eq_last R k a) z
  rw [show f a = Q.coeff a z * R.coeff (Fin.last r) z by simp only [f, hdiag]]
  congr 1
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hab : a < b
  · simp only [hab, ↓reduceIte, f, Pi.mul_apply]
  · simp only [hab, ↓reduceIte, Pi.zero_apply]

/-- For a monic right factor, the diagonal term in the triangular composition formula is `Qₐ`. -/
theorem comp_coeff_compIndex {r d : ℕ} (Q : SerreOperator d) (R : SerreOperator r)
    (k : ℤ) (hR : R.IsMonic) (a : Fin (d + 1)) :
    (comp Q R k).coeff (compIndex r a) = Q.coeff a +
      ∑ b, if a < b then Q.coeff b * (composeMonomial R k b).coeff (compIndex r a) else 0 := by
  rw [comp_coeff_compIndex_eq_mul_last Q R k a, hR, mul_one]

/-- The recursively constructed quotient makes the composition agree with the dividend at every
coefficient of derivative order at least `r`. -/
theorem comp_rightQuotient_coeff_compIndex {r d : ℕ} (L : SerreOperator (r + d))
    (R : SerreOperator r) (k : ℤ) (hR : R.IsMonic) (a : Fin (d + 1)) :
    (comp (rightQuotient L R k) R k).coeff (compIndex r a) =
      L.coeff (compIndex r a) := by
  funext z
  let f : Fin (d + 1) → ℂ := fun b ↦
    rightQuotientCoeff L R k b z * (composeMonomial R k b).coeff (compIndex r a) z
  change (∑ b, f b) = L.coeff (compIndex r a) z
  have hsplit :
      (∑ b, f b) =
        (∑ b, if b = a then f b else 0) + (∑ b, if a < b then f b else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    rcases lt_trichotomy b a with hba | hba | hab
    · have hz := congrFun (composeMonomial_coeff_compIndex_eq_zero_of_lt R k a b hba) z
      simp only [Pi.zero_apply] at hz
      simp only [f, hz, mul_zero, ne_of_lt hba, ↓reduceIte, not_lt_of_ge (le_of_lt hba),
        zero_add]
    · subst b
      simp only [↓reduceIte, lt_self_iff_false, add_zero]
    · simp only [ne_of_gt hab, ↓reduceIte, hab, zero_add]
  rw [hsplit]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [show f a = rightQuotientCoeff L R k a z by
    have hdiag := congrFun (composeMonomial_coeff_compIndex_self R k hR a) z
    simp only [Pi.one_apply] at hdiag
    simp only [f, hdiag, mul_one]]
  rw [rightQuotientCoeff]
  simp only [Pi.sub_apply, Finset.sum_apply]
  have heval :
      (∑ x, (if a < x then rightQuotientCoeff L R k x *
        (composeMonomial R k x).coeff (compIndex r a) else 0) z) =
      ∑ x, if a < x then f x else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hax : a < x
    · simp only [hax, ↓reduceIte, f, Pi.mul_apply]
    · simp only [hax, ↓reduceIte, Pi.zero_apply]
  rw [heval]
  ring

/-- Pointwise high-coefficient matching only needs the right factor to be monic at that point. -/
theorem comp_rightQuotient_coeff_compIndex_at {r d : ℕ} (L : SerreOperator (r + d))
    (R : SerreOperator r) (k : ℤ) (a : Fin (d + 1)) (z : ℍ)
    (hRz : R.coeff (Fin.last r) z = 1) :
    (comp (rightQuotient L R k) R k).coeff (compIndex r a) z =
      L.coeff (compIndex r a) z := by
  have htri := congrFun
    (comp_coeff_compIndex_eq_mul_last (rightQuotient L R k) R k a) z
  simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_apply] at htri
  rw [hRz, mul_one] at htri
  rw [htri]
  simp only [rightQuotient_coeff]
  rw [rightQuotientCoeff]
  simp only [Pi.sub_apply, Finset.sum_apply]
  have heval :
      (∑ x, (if a < x then rightQuotientCoeff L R k x *
        (composeMonomial R k x).coeff (compIndex r a) else 0) z) =
      ∑ x, if a < x then rightQuotientCoeff L R k x z *
        (composeMonomial R k x).coeff (compIndex r a) z else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hax : a < x
    · simp only [hax, ↓reduceIte, Pi.mul_apply]
    · simp only [hax, ↓reduceIte, Pi.zero_apply]
  rw [heval]
  ring

/-- After the high coefficients have been matched by right division, the difference between the
dividend and the composed quotient is exactly its order-`< r` remainder. -/
theorem apply_sub_comp_rightQuotient_eq_low_sum {r d : ℕ} (L : SerreOperator (r + d))
    (R : SerreOperator r) (k : ℤ) (hR : R.IsMonic) (y : ℍ → ℂ) (z : ℍ) :
    L.apply k y z - (comp (rightQuotient L R k) R k).apply k y z =
      ∑ j : Fin r, (L.coeff (lowIndex j) z -
        (comp (rightQuotient L R k) R k).coeff (lowIndex j) z) *
          serreIterate k j y z := by
  rw [apply, apply]
  rw [sum_low_high, sum_low_high]
  simp_rw [comp_rightQuotient_coeff_compIndex L R k hR]
  rw [add_sub_add_right_eq_sub]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [lowIndex]
  ring

/-- The pointwise remainder identity only needs the right factor to be monic at the evaluation
point. -/
theorem apply_sub_comp_rightQuotient_eq_low_sum_at {r d : ℕ}
    (L : SerreOperator (r + d)) (R : SerreOperator r) (k : ℤ) (y : ℍ → ℂ) (z : ℍ)
    (hRz : R.coeff (Fin.last r) z = 1) :
    L.apply k y z - (comp (rightQuotient L R k) R k).apply k y z =
      ∑ j : Fin r, (L.coeff (lowIndex j) z -
        (comp (rightQuotient L R k) R k).coeff (lowIndex j) z) *
          serreIterate k j y z := by
  rw [apply, apply]
  rw [sum_low_high, sum_low_high]
  simp_rw [comp_rightQuotient_coeff_compIndex_at L R k _ z hRz]
  rw [add_sub_add_right_eq_sub]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [lowIndex]
  ring

/-- A quotient whose composition has all the prescribed high coefficients is coefficientwise the
descending quotient constructed above.  Thus finite monic right division has a unique quotient. -/
theorem rightQuotient_coeff_eq_of_comp_coeff_compIndex {r d : ℕ}
    (L : SerreOperator (r + d)) (R : SerreOperator r) (Q : SerreOperator d) (k : ℤ)
    (hR : R.IsMonic)
    (hQ : ∀ a, (comp Q R k).coeff (compIndex r a) = L.coeff (compIndex r a)) :
    ∀ a, Q.coeff a = (rightQuotient L R k).coeff a := by
  intro a
  generalize hn : d - (a : ℕ) = n
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
      let tailQ : ℍ → ℂ := ∑ b, if a < b then
        Q.coeff b * (composeMonomial R k b).coeff (compIndex r a) else 0
      let tailR : ℍ → ℂ := ∑ b, if a < b then
        (rightQuotient L R k).coeff b *
          (composeMonomial R k b).coeff (compIndex r a) else 0
      have htail : tailQ = tailR := by
        apply Finset.sum_congr rfl
        intro b hb
        by_cases hab : a < b
        · simp only [hab, ↓reduceIte]
          rw [ih (d - (b : ℕ)) (by omega) b rfl]
        · simp only [hab, ↓reduceIte]
      have htriQ := comp_coeff_compIndex Q R k hR a
      have htriR := comp_coeff_compIndex (rightQuotient L R k) R k hR a
      change (comp Q R k).coeff (compIndex r a) = Q.coeff a + tailQ at htriQ
      change (comp (rightQuotient L R k) R k).coeff (compIndex r a) =
        (rightQuotient L R k).coeff a + tailR at htriR
      have hmatchQ := hQ a
      have hmatchR := comp_rightQuotient_coeff_compIndex L R k hR a
      calc
        Q.coeff a = (Q.coeff a + tailQ) - tailQ := by abel
        _ = L.coeff (compIndex r a) - tailQ := by rw [← htriQ, hmatchQ]
        _ = L.coeff (compIndex r a) - tailR := by rw [htail]
        _ = ((rightQuotient L R k).coeff a + tailR) - tailR := by
          rw [← htriR, hmatchR]
        _ = (rightQuotient L R k).coeff a := by abel

/-- Operator-level uniqueness of the finite right quotient. -/
theorem rightQuotient_eq_of_comp_coeff_compIndex {r d : ℕ}
    (L : SerreOperator (r + d)) (R : SerreOperator r) (Q : SerreOperator d) (k : ℤ)
    (hR : R.IsMonic)
    (hQ : ∀ a, (comp Q R k).coeff (compIndex r a) = L.coeff (compIndex r a)) :
    Q = rightQuotient L R k := by
  have hc : Q.coeff = (rightQuotient L R k).coeff := by
    funext a
    exact rightQuotient_coeff_eq_of_comp_coeff_compIndex L R Q k hR hQ a
  cases Q with
  | mk q =>
      cases hrq : rightQuotient L R k with
      | mk q' =>
          rw [hrq] at hc
          change q = q' at hc
          cases hc
          rfl

/-- The explicit order-`r+1` operator obtained by composing a first-order Darboux factor on the
left of an order-`r` operator. -/
def firstOrderCompose {r : ℕ} (L : SerreOperator r) (k : ℤ) (g : ℍ → ℂ) :
    SerreOperator (r + 1) where
  coeff := Fin.lastCases (L.coeff (Fin.last r)) <|
    Fin.cases
      (fun z ↦ serreIterate (2 * (r : ℤ)) 1 (L.coeff 0) z -
        serreIterate (k + 2 * r) 1 g z / g z * L.coeff 0 z)
      (fun j z ↦ L.coeff j.castSucc z +
        serreIterate (2 * ((r - ((j : ℕ) + 1) : ℕ) : ℤ)) 1 (L.coeff j.succ) z -
          serreIterate (k + 2 * r) 1 g z / g z * L.coeff j.succ z)

@[simp]
theorem firstOrderCompose_coeff_last {r : ℕ} (L : SerreOperator r) (k : ℤ) (g : ℍ → ℂ) :
    (firstOrderCompose L k g).coeff (Fin.last (r + 1)) = L.coeff (Fin.last r) := by
  simp [firstOrderCompose]

@[simp]
theorem firstOrderCompose_isMonic {r : ℕ} (L : SerreOperator r) (k : ℤ) (g : ℍ → ℂ)
    (hL : L.IsMonic) : (firstOrderCompose L k g).IsMonic := by
  simpa [IsMonic] using hL

@[simp]
theorem firstOrderCompose_coeff_zero {r : ℕ} (L : SerreOperator r) (k : ℤ)
    (g : ℍ → ℂ) :
    (firstOrderCompose L k g).coeff 0 =
      fun z ↦ serreIterate (2 * (r : ℤ)) 1 (L.coeff 0) z -
        serreIterate (k + 2 * r) 1 g z / g z * L.coeff 0 z := by
  rw [show (0 : Fin (r + 2)) = (0 : Fin (r + 1)).castSucc by rfl]
  simp only [firstOrderCompose, Fin.lastCases_castSucc, Fin.cases_zero]

theorem firstOrderCompose_coeff_succ {r : ℕ} (L : SerreOperator r) (k : ℤ)
    (g : ℍ → ℂ) (j : Fin r) :
    (firstOrderCompose L k g).coeff j.succ.castSucc =
      fun z ↦ L.coeff j.castSucc z +
        serreIterate (2 * ((r - ((j : ℕ) + 1) : ℕ) : ℤ)) 1 (L.coeff j.succ) z -
          serreIterate (k + 2 * r) 1 g z / g z * L.coeff j.succ z := by
  rw [show j.succ.castSucc = (j.succ : Fin (r + 1)).castSucc by
    apply Fin.ext
    rfl]
  simp only [firstOrderCompose, Fin.lastCases_castSucc, Fin.cases_succ]

/-- The explicit composed operator represents semantic left composition on every holomorphic
input. -/
theorem firstOrderCompose_apply {r : ℕ} (L : SerreOperator r) (k : ℤ)
    (g y : ℍ → ℂ) (hL : ∀ j, MDiff (L.coeff j)) (hy : MDiff y) (z : ℍ) :
    (firstOrderCompose L k g).apply k y z =
      (firstOrderFactor (k + 2 * r) g).apply (k + 2 * r) (fun w ↦ L.apply k y w) z := by
  rw [firstOrderFactor_comp_apply_sum L k g y hL hy]
  rw [apply, Fin.sum_univ_castSucc, Fin.sum_univ_succ, sum_add_shift]
  rw [show (0 : Fin (r + 1)).castSucc = (0 : Fin (r + 2)) by rfl,
    firstOrderCompose_coeff_zero]
  simp only [firstOrderCompose_coeff_succ, firstOrderCompose_coeff_last, Fin.val_zero,
    Fin.val_castSucc, Fin.val_succ, Fin.val_last, Nat.sub_zero]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The explicit first-order composed operator represents semantic left composition on an open
subdomain. -/
theorem firstOrderCompose_apply_on {r : ℕ} (L : SerreOperator r) (k : ℤ)
    (g y : ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U)
    (hL : ∀ j, MDiff[U] (L.coeff j)) (hy : MDiff[U] y) : ∀ z ∈ U,
    (firstOrderCompose L k g).apply k y z =
      (firstOrderFactor (k + 2 * r) g).apply (k + 2 * r)
        (fun w ↦ L.apply k y w) z := by
  intro z hz
  rw [firstOrderFactor_comp_apply_sum_on L k g y hU hL hy z hz]
  rw [apply, Fin.sum_univ_castSucc, Fin.sum_univ_succ, sum_add_shift]
  rw [show (0 : Fin (r + 1)).castSucc = (0 : Fin (r + 2)) by rfl,
    firstOrderCompose_coeff_zero]
  simp only [firstOrderCompose_coeff_succ, firstOrderCompose_coeff_last, Fin.val_zero,
    Fin.val_castSucc, Fin.val_succ, Fin.val_last, Nat.sub_zero]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  ring

end SerreOperator

end MultisolutionCrum

end

end TauCeti
