/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.Subgroup
public import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Chain.Induction
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Hyperbolic
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Descent
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Discriminant
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.TensorProduct
import Mathlib.Basic.Real.Basic

/-!
# The Hasse invariant of a regular quadratic form

Over a field `K` in which two is invertible, a regular quadratic form `q` is diagonalizable,
`q ≅ ⟨a₁, …, aₙ⟩`, and its **Hasse invariant** is the product of quaternion symbols
`s(q) = ∏_{i<j} [(aᵢ, aⱼ)]` in the Brauer group of `K`, with the empty product in ranks `0`
and `1`. This is the convention of Lam (V.3.17) and of Serre's `ε` (*A Course in Arithmetic*,
IV.2.1); O'Meara's Hasse symbol `∏_{i≤j} (aᵢ, aⱼ)` differs from it by a correction term.

The invariant is defined on `TauCeti.RegularFormClass`, so it depends only on the isometry class
of the form. That the product does not depend on the chosen diagonalization is Witt's chain
theorem, through the descent principle `TauCeti.RegularFormClass.liftDiagonal`: the product is
unchanged by permuting the coefficients because the symbol is symmetric, and by replacing two
coefficients with those of an isometric binary form because the symbol is bilinear and takes
equal values on isometric binary forms (Lam V.3.18).

Every symbol is `2`-torsion, so the Hasse invariant takes values in the `2`-torsion of the Brauer
group. It is a genuine invariant beyond rank and discriminant: over `ℝ` the forms `⟨1, 1⟩` and
`⟨-1, -1⟩` have the same rank and the same discriminant, and different Hasse invariants. Over any
semireal field `K`, however, `(rank, discr, hasseInvariant)` still does not classify regular forms:
`⟨1, 1, 1, 1⟩` and `⟨-1, -1, -1, -1⟩` share rank `4`, trivial discriminant, and trivial Hasse
invariant (`[(-1, -1)]^C(4, 2) = 1`), yet are not isometric because `-1` is not a sum of squares in
`K`.

## Main definitions

* `TauCeti.RegularFormClass.hasseInvariant`: the Hasse invariant of an isometry class of regular
  quadratic forms.

## Main results

* `TauCeti.RegularFormClass.hasseInvariant_mk`: its value `∏_{i<j} [(aᵢ, aⱼ)]` on a diagonal
  presentation `⟨a₁, …, aₙ⟩`.
* `TauCeti.RegularFormClass.omearaHasseSymbol_eq`: O'Meara's `i ≤ j` symbol is the
  Lam–Serre Hasse invariant times the symbol of the discriminant with `-1`.
* `TauCeti.RegularFormClass.hasseInvariant_formClass`: the same value on the class of any regular
  form isometric to `⟨a₁, …, aₙ⟩`.
* `TauCeti.RegularFormClass.hasseInvariant_eq_one_of_rank_le_one`: the invariant is trivial in
  ranks `0` and `1`, in particular on `0`, on `1` and on every `⟨a⟩`.
* `TauCeti.RegularFormClass.hasseInvariant_mk_binary`: `s⟨a, b⟩ = [(a, b)]`.
* `TauCeti.RegularFormClass.hasseInvariant_add_mk`: the orthogonal-sum formula on diagonal
  presentations.
* `TauCeti.RegularFormClass.hasseInvariant_add`: the formula for arbitrary classes, with its
  cross term expressed through their discriminants.
* `TauCeti.RegularFormClass.hasseInvariant_natCast`: the sum of `n` squares `n⟨1⟩` has trivial
  Hasse invariant.
* `TauCeti.RegularFormClass.hasseInvariant_mk_scale`: the formula for scaling a diagonal
  presentation by a unit.
* `TauCeti.RegularFormClass.hasseInvariant_mk_rankOne_mul_mk`: the same scaling formula for
  multiplication by the rank-one class.
* `TauCeti.RegularFormClass.hasseInvariant_mk_rankOne_mul`: the scaling formula for any class.
* `TauCeti.RegularFormClass.hasseInvariant_nsmul_mk_rankOne`: the Hasse invariant of `n • ⟨a⟩`.
* `TauCeti.RegularFormClass.hasseInvariant_mk_neg_neg_mul`: the Hasse invariant of the pure
  quaternion norm form `⟨-a, -b, ab⟩`.
* `TauCeti.RegularFormClass.hasseInvariant_hyperbolicClass`: the hyperbolic plane has trivial
  Hasse invariant.
* `TauCeti.RegularFormClass.hasseInvariant_sq`: the invariant is `2`-torsion.
* `TauCeti.RegularFormClass.four_nsmul_one_ne_four_nsmul_mk_rankOne_neg_one`: over any semireal
  field, `4 • 1 = ⟨1, 1, 1, 1⟩` and `4 • ⟨-1⟩ = ⟨-1, -1, -1, -1⟩` are not isometric, witnessing
  that rank, discriminant, and Hasse invariant do not classify regular forms.

## References

* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics 67,
  American Mathematical Society (2005), Chapter V, Definition 3.17 and Proposition 3.18.
* J.-P. Serre, *A Course in Arithmetic*, Graduate Texts in Mathematics 7, Springer (1973),
  Chapter IV, §2.1.
* O. T. O'Meara, *Introduction to Quadratic Forms*, Springer (1963), §63:20.
-/

public section

open Finset QuadraticMap

namespace TauCeti

universe u

variable {K : Type u} [Field K] [Invertible (2 : K)]

namespace RegularFormClass

open BrauerGroup

private theorem hasseProd_eq_of_permutationStep {n : ℕ} {w w' : Fin n → Kˣ}
    (h : PermutationStep w w') :
    ∏ i, ∏ j ∈ Ioi i, quaternionClass (w i) (w j) =
      ∏ i, ∏ j ∈ Ioi i, quaternionClass (w' i) (w' j) :=
  h.prod_prod_Ioi_eq quaternionClass_comm

private theorem hasseProd_eq_of_binaryStep {n : ℕ} {w w' : Fin n → Kˣ} (h : BinaryStep w w') :
    ∏ i, ∏ j ∈ Ioi i, quaternionClass (w i) (w j) =
      ∏ i, ∏ j ∈ Ioi i, quaternionClass (w' i) (w' j) :=
  h.prod_prod_Ioi_eq quaternionClass_mul_left fun _ _ _ _ => quaternionClass_congr

private theorem hasseProd_rankOne (a b : Kˣ) :
    ∏ i : Fin 1, ∏ _j ∈ Ioi i, quaternionClass a a =
      ∏ i : Fin 1, ∏ _j ∈ Ioi i, quaternionClass b b := by
  simp

private theorem hasseProd_scale (a : Kˣ) {n : ℕ} (w : Fin n → Kˣ) :
    (∏ i, ∏ j ∈ Ioi i, quaternionClass (a * w i) (a * w j)) =
      (∏ i, ∏ j ∈ Ioi i, quaternionClass (w i) (w j)) *
        quaternionClass a (-1) ^ n.choose 2 *
        quaternionClass a (∏ i, w i) ^ (n - 1) :=
  prod_prod_Ioi_scale (s := -1) quaternionClass
    (fun a b c => quaternionClass_mul a b c) quaternionClass_comm a
    (quaternionClass_self a) w

/-- **The Hasse invariant of an isometry class of regular quadratic forms**: for a diagonal
presentation `⟨a₁, …, aₙ⟩` of the class, the product `∏_{i<j} [(aᵢ, aⱼ)]` of quaternion symbols in
the Brauer group, which is `1` in ranks `0` and `1`. It does not depend on the presentation. -/
noncomputable def hasseInvariant : RegularFormClass K → BrauerGroup K :=
  liftDiagonal (fun p => ∏ i, ∏ j ∈ Ioi i, quaternionClass (p.2 i) (p.2 j))
    hasseProd_eq_of_permutationStep hasseProd_eq_of_binaryStep fun a b _ => hasseProd_rankOne a b

/-- The Hasse invariant of the class of a diagonal presentation `⟨a₁, …, aₙ⟩` is
`∏_{i<j} [(aᵢ, aⱼ)]`. -/
@[simp]
theorem hasseInvariant_mk (p : RegularFormPresentation K) :
    hasseInvariant (Quotient.mk (regularFormSetoid K) p) =
      ∏ i, ∏ j ∈ Ioi i, quaternionClass (p.2 i) (p.2 j) :=
  liftDiagonal_mk _ hasseProd_eq_of_permutationStep hasseProd_eq_of_binaryStep
    (fun a b _ => hasseProd_rankOne a b) p

/-- The Hasse invariant belongs to the subgroup generated by quaternion classes. -/
@[simp]
theorem hasseInvariant_mem_quaternionSubgroup (q : RegularFormClass K) :
    hasseInvariant q ∈ quaternionSubgroup K := by
  induction q using Quotient.inductionOn with
  | h p =>
    rw [hasseInvariant_mk]
    exact Subgroup.prod_mem _ fun _ _ =>
      Subgroup.prod_mem _ fun _ _ => quaternionClass_mem_quaternionSubgroup K _ _

/-- O'Meara's Hasse symbol `∏_{i≤j} [(aᵢ,aⱼ)]` equals the Lam–Serre Hasse invariant
`∏_{i<j} [(aᵢ,aⱼ)]` times `[(d(q),-1)]`. The diagonal correction uses
`[(a,a)] = [(a,-1)]`, so the discriminant here is the unsigned one. -/
theorem omearaHasseSymbol_eq (p : RegularFormPresentation K) :
    (∏ i, ∏ j ∈ Ici i, quaternionClass (p.2 i) (p.2 j)) =
      hasseInvariant (Quotient.mk (regularFormSetoid K) p) *
        quaternionClassOnSquareClasses
          (discr (Quotient.mk (regularFormSetoid K) p)) (squareClass (-1 : Kˣ)) := by
  let f : Kˣ →* BrauerGroup K :=
    { toFun := fun a => quaternionClass a (-1)
      map_one' := quaternionClass_one_left _
      map_mul' := fun a b => quaternionClass_mul_left a b _ }
  have hdiag : (∏ i, quaternionClass (p.2 i) (p.2 i)) =
      quaternionClass (∏ i, p.2 i) (-1) := by
    simp_rw [quaternionClass_self]
    exact (map_prod f p.2 Finset.univ).symm
  rw [prod_prod_Ici_eq_prod_prod_Ioi_mul_prod_diag, hasseInvariant_mk, discr_mk,
    quaternionClassOnSquareClasses_squareClass, hdiag, mul_comm]

/-- The Hasse invariant of a regular form isometric to `⟨a₁, …, aₙ⟩` is `∏_{i<j} [(aᵢ, aⱼ)]`. -/
theorem hasseInvariant_formClass {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) {n : ℕ}
    (w : Fin n → Kˣ) (h : Q.Equivalent (weightedSumSquares K fun i => (w i : K))) :
    hasseInvariant (formClass Q hQ) = ∏ i, ∏ j ∈ Ioi i, quaternionClass (w i) (w j) := by
  rw [formClass_mk Q hQ ⟨n, w⟩ (by rwa [presentedForm_eq_weightedSumSquares_coe]),
    hasseInvariant_mk]

/-- The Hasse invariant is trivial in ranks `0` and `1`. -/
theorem hasseInvariant_eq_one_of_rank_le_one {x : RegularFormClass K} (hx : x.rank ≤ 1) :
    hasseInvariant x = 1 := by
  induction x using Quotient.inductionOn with
  | h p =>
    obtain ⟨n, w⟩ := p
    rw [rank_mk] at hx
    rw [hasseInvariant_mk]
    refine prod_eq_one fun i _ => prod_eq_one fun j hj => ?_
    have hij := Fin.lt_def.mp (mem_Ioi.mp hj)
    omega

/-- The zero class has trivial Hasse invariant. -/
@[simp]
theorem hasseInvariant_zero : hasseInvariant (0 : RegularFormClass K) = 1 :=
  hasseInvariant_eq_one_of_rank_le_one (by simp)

/-- The unit class `⟨1⟩` has trivial Hasse invariant. -/
@[simp]
theorem hasseInvariant_one : hasseInvariant (1 : RegularFormClass K) = 1 :=
  hasseInvariant_eq_one_of_rank_le_one rank_one.le

/-- A rank-one form `⟨a⟩` has trivial Hasse invariant. -/
theorem hasseInvariant_mk_rankOne (a : Kˣ) :
    hasseInvariant (Quotient.mk (regularFormSetoid K) ⟨1, fun _ => a⟩) = 1 :=
  hasseInvariant_eq_one_of_rank_le_one (by rw [rank_mk])

/-- The Hasse invariant of a binary form `⟨a, b⟩` is the quaternion symbol `[(a, b)]`. This takes
priority over `hasseInvariant_mk`, whose product the simplifier does not evaluate on `Fin 2`. -/
@[simp high]
theorem hasseInvariant_mk_binary (a b : Kˣ) :
    hasseInvariant (Quotient.mk (regularFormSetoid K) ⟨2, ![a, b]⟩) = quaternionClass a b := by
  rw [hasseInvariant_mk]
  simp [Fin.prod_univ_succ]

/-- **Orthogonal-sum formula** on diagonal presentations: the cross term is the quaternion
symbol of their coefficient products, which represent their discriminants. -/
theorem hasseInvariant_add_mk (p q : RegularFormPresentation K) :
    hasseInvariant (Quotient.mk (regularFormSetoid K) p +
      Quotient.mk (regularFormSetoid K) q) =
      hasseInvariant (Quotient.mk (regularFormSetoid K) p) *
        hasseInvariant (Quotient.mk (regularFormSetoid K) q) *
        quaternionClass (∏ i, p.2 i) (∏ j, q.2 j) := by
  rw [mk_add_mk, RegularFormPresentation.append_def, hasseInvariant_mk,
    hasseInvariant_mk, hasseInvariant_mk]
  exact prod_prod_Ioi_append_of_mul quaternionClass quaternionClass_one_left
    quaternionClass_one_right quaternionClass_mul_left
    (fun a b c => quaternionClass_mul a b c) p.2 q.2

/-- **Scaling formula** on a diagonal presentation: the first correction counts coefficient
pairs, and the second uses the product of coefficients representing the discriminant. -/
theorem hasseInvariant_mk_scale (a : Kˣ) (p : RegularFormPresentation K) :
    hasseInvariant (Quotient.mk (regularFormSetoid K)
      ⟨p.1, fun i => a * p.2 i⟩) =
      hasseInvariant (Quotient.mk (regularFormSetoid K) p) *
        quaternionClass a (-1) ^ p.1.choose 2 *
        quaternionClass a (∏ i, p.2 i) ^ (p.1 - 1) := by
  rw [hasseInvariant_mk, hasseInvariant_mk]
  exact hasseProd_scale a p.2

/-- **Scaling by a rank-one class** is coefficientwise scaling of a diagonal presentation.
The Hasse-invariant correction is expressed through the presentation's rank and coefficient
product. -/
theorem hasseInvariant_mk_rankOne_mul_mk (a : Kˣ) (p : RegularFormPresentation K) :
    hasseInvariant (Quotient.mk (regularFormSetoid K) ⟨1, fun _ => a⟩ *
      Quotient.mk (regularFormSetoid K) p) =
      hasseInvariant (Quotient.mk (regularFormSetoid K) p) *
        quaternionClass a (-1) ^ p.1.choose 2 *
        quaternionClass a (∏ i, p.2 i) ^ (p.1 - 1) := by
  rw [mk_mul_mk, RegularFormPresentation.rankOne_tmul, hasseInvariant_mk_scale]

/-- **Orthogonal-sum formula** for regular-form classes: the cross term is the quaternion
symbol of their discriminants. -/
theorem hasseInvariant_add (x y : RegularFormClass K) :
    hasseInvariant (x + y) = hasseInvariant x * hasseInvariant y *
      quaternionClassOnSquareClasses (discr x) (discr y) := by
  induction x using Quotient.inductionOn with
  | h p =>
    induction y using Quotient.inductionOn with
    | h q =>
      simpa only [discr_mk, quaternionClassOnSquareClasses_squareClass] using
        hasseInvariant_add_mk p q

/-- The sum of `n` squares `n⟨1⟩` has trivial Hasse invariant. -/
@[simp]
theorem hasseInvariant_natCast (n : ℕ) : hasseInvariant (n : RegularFormClass K) = 1 := by
  induction n with
  | zero => rw [Nat.cast_zero, hasseInvariant_zero]
  | succ n ih =>
    rw [Nat.cast_succ, hasseInvariant_add, ih, hasseInvariant_one, discr_natCast, discr_one,
      quaternionClassOnSquareClasses_zero_left, one_mul, one_mul]

/-- The sum of `n` squares `n⟨1⟩` has trivial Hasse invariant, for a numeral `n ≥ 2`. -/
@[simp]
theorem hasseInvariant_ofNat (n : ℕ) [n.AtLeastTwo] :
    hasseInvariant (ofNat(n) : RegularFormClass K) = 1 :=
  hasseInvariant_natCast n

/-- **Scaling formula** for any regular-form class: multiplying by `⟨a⟩` changes the Hasse
invariant by a rank-dependent sign symbol and a symbol with its discriminant. -/
theorem hasseInvariant_mk_rankOne_mul (a : Kˣ) (x : RegularFormClass K) :
    hasseInvariant (Quotient.mk (regularFormSetoid K) ⟨1, fun _ => a⟩ * x) =
      hasseInvariant x * quaternionClass a (-1) ^ (rank x).choose 2 *
        quaternionClassOnSquareClasses (squareClass a) (discr x) ^ (rank x - 1) := by
  induction x using Quotient.inductionOn with
  | h p =>
    simpa only [rank_mk, discr_mk, quaternionClassOnSquareClasses_squareClass] using
      hasseInvariant_mk_rankOne_mul_mk a p

/-- The hyperbolic plane `⟨1, -1⟩` has trivial Hasse invariant. -/
@[simp]
theorem hasseInvariant_hyperbolicClass : hasseInvariant (hyperbolicClass K) = 1 := by
  rw [hyperbolicClass_def, hasseInvariant_mk_binary, quaternionClass_one_left]

/-- The Hasse invariant is `2`-torsion: it lies in the `2`-torsion of the Brauer group. -/
@[simp]
theorem hasseInvariant_sq (x : RegularFormClass K) : hasseInvariant x ^ 2 = 1 := by
  induction x using Quotient.inductionOn with
  | h p =>
    rw [hasseInvariant_mk, ← prod_pow]
    refine prod_eq_one fun i _ => ?_
    rw [← prod_pow]
    exact prod_eq_one fun j _ => quaternionClass_sq _ _

/-- **The Hasse invariant of a pure quaternion norm form**: the ternary form `⟨-a, -b, ab⟩`, which
is the norm form of `ℍ[K,a,b]` on its pure quaternions, has Hasse invariant
`[(a, b)] · [(-1, -1)]`. -/
@[simp 1100]
theorem hasseInvariant_mk_neg_neg_mul (a b : Kˣ) :
    hasseInvariant (Quotient.mk (regularFormSetoid K) ⟨3, ![-a, -b, a * b]⟩) =
      quaternionClass a b * quaternionClass (-1) (-1) := by
  have hexp : hasseInvariant (Quotient.mk (regularFormSetoid K) ⟨3, ![-a, -b, a * b]⟩) =
      quaternionClass (-a) (-b) * quaternionClass (-a) (a * b) * quaternionClass (-b) (a * b) := by
    simp [Fin.prod_univ_succ, mul_assoc]
  -- Write both negations as multiplication by `-1`, expand every symbol bilinearly in `-1`, `a`,
  -- `b`, and order each symbol as `[(-1, a)]`, `[(-1, b)]` or `[(a, b)]`, using
  -- `[(c, c)] = [(c, -1)]`.
  have hna : -a = -1 * a := (neg_one_mul a).symm
  have hnb : -b = -1 * b := (neg_one_mul b).symm
  rw [hexp, hna, hnb]
  simp only [quaternionClass_mul, quaternionClass_mul_left, quaternionClass_self a,
    quaternionClass_self b, quaternionClass_comm a (-1), quaternionClass_comm b (-1),
    quaternionClass_comm b a]
  -- Now `[(-1, a)]` and `[(-1, b)]` each occur four times and `[(a, b)]` three times; the symbols
  -- are `2`-torsion, so only one `[(a, b)]` and the `[(-1, -1)]` survive.
  calc _ = quaternionClass a b * quaternionClass (-1) (-1) *
        (quaternionClass a b * quaternionClass (-1) a ^ 2 * quaternionClass (-1) b ^ 2) ^ 2 := by
          simp only [pow_two]
          ac_rfl
    _ = _ := by simp

/-- The orthogonal sum of `n` copies of a rank-one class `⟨a⟩` has Hasse invariant
`[(a, -1)]^C(n, 2)`. -/
theorem hasseInvariant_nsmul_mk_rankOne (n : ℕ) (a : Kˣ) :
    hasseInvariant (n • Quotient.mk (regularFormSetoid K) ⟨1, fun _ => a⟩) =
      quaternionClass a (-1) ^ n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, hasseInvariant_add, ih]
    simp [discr_mk, quaternionClass_self, Nat.choose_succ_succ, pow_add, mul_comm]

/-! ### Non-classification over semireal fields -/

section Semireal

variable [IsSemireal K]

/-- **Rank, discriminant, and Hasse invariant do not classify regular forms over a semireal
field**: `4 • 1 = ⟨1, 1, 1, 1⟩` and `4 • ⟨-1⟩ = ⟨-1, -1, -1, -1⟩` are not isometric because `-1`
is not a sum of squares in `K`, although both have rank `4`, trivial discriminant, and trivial
Hasse invariant (`[(-1, -1)]` occurs `C(4, 2) = 6` times). In particular this holds over every
ordered field, such as `ℚ` and `ℝ`. -/
theorem four_nsmul_one_ne_four_nsmul_mk_rankOne_neg_one :
    (4 : ℕ) • (1 : RegularFormClass K) ≠
      4 • Quotient.mk (regularFormSetoid K) ⟨1, fun _ => (-1 : Kˣ)⟩ := by
  intro h
  rw [← mk_rankOne_one, ← mk_const, ← mk_const, mk_eq_mk_iff] at h
  obtain ⟨e⟩ := h
  have hneg : presentedForm (⟨4, fun _ => (1 : Kˣ)⟩ : RegularFormPresentation K)
      (e.symm (Pi.single 0 1)) = -1 := by
    rw [e.symm.map_app, presentedForm_apply]
    simp [Pi.single_apply]
  exact IsSemireal.not_isSumSq_neg_one K (by rw [← hneg, presentedForm_apply]; simp)

/-- **Worked example.** Over any semireal field `K`, `4 • 1 = ⟨1, 1, 1, 1⟩` and
`4 • ⟨-1⟩ = ⟨-1, -1, -1, -1⟩` share rank `4`, discriminant `0`, and Hasse invariant `1`, yet are
not isometric. -/
example :
    let posFour : RegularFormClass K := 4 • 1
    let negFour : RegularFormClass K :=
      4 • Quotient.mk (regularFormSetoid K) ⟨1, fun _ => (-1 : Kˣ)⟩
    posFour.rank = 4 ∧ negFour.rank = 4 ∧
      discr posFour = 0 ∧ discr negFour = 0 ∧
      hasseInvariant posFour = 1 ∧ hasseInvariant negFour = 1 ∧
      posFour ≠ negFour := by
  dsimp only
  refine ⟨by rw [rank_nsmul, rank_one, mul_one], by rw [rank_nsmul, rank_mk, mul_one],
    by rw [discr_nsmul, discr_one, smul_zero], ?_,
    by rw [nsmul_one, hasseInvariant_natCast], ?_,
    four_nsmul_one_ne_four_nsmul_mk_rankOne_neg_one⟩
  · rw [nsmul_eq_mul, mul_comm, discr_mk_rankOne_mul_of_even (-1) (by rw [rank_natCast]; decide),
      discr_natCast]
  · rw [hasseInvariant_nsmul_mk_rankOne,
      (quaternionClass_neg_one_neg_one_pow_eq_one_iff (Nat.choose 4 2)).mpr (by decide)]

end Semireal

end RegularFormClass

/-- **Worked example.** Over `ℝ` the binary forms `⟨1, 1⟩` and `⟨-1, -1⟩` have the same rank and
the same discriminant, and they are told apart by their Hasse invariants: `[(1, 1)]` is trivial,
while `[(-1, -1)]` is the class of Hamilton's quaternions, which is not. -/
example : RegularFormClass.hasseInvariant
      (Quotient.mk (regularFormSetoid ℝ) ⟨2, ![(-1 : ℝˣ), -1]⟩) ≠
    RegularFormClass.hasseInvariant (Quotient.mk (regularFormSetoid ℝ) ⟨2, ![(1 : ℝˣ), 1]⟩) := by
  rw [RegularFormClass.hasseInvariant_mk_binary, RegularFormClass.hasseInvariant_mk_binary,
    BrauerGroup.quaternionClass_one_left]
  exact BrauerGroup.quaternionClass_neg_one_neg_one_ne_one

end TauCeti
