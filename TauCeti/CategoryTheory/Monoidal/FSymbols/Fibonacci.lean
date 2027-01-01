/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Tactic.DeriveFintype
public import TauCeti.Algebra.QuadraticAlgebra.GoldenRatio
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Classification
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Reach
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Duality
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Transport
import Mathlib.Tactic.LinearCombination
import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.SelfDual
import TauCeti.CategoryTheory.Monoidal.FSymbols.GeneratorReduction

/-!
# The Fibonacci and Yang–Lee F-symbols

The Fibonacci fusion rules have two labels `1` and `τ`, with `τ ⊗ τ = 1 ⊕ τ`. For an element `x` of
a commutative ring with `x² + x = 1`, this file defines F-symbols whose only F-matrix with an entry
other than `0` and `1` is `F^{τττ}_τ = [[x, x], [1, -x]]`, with rows and columns ordered as `1, τ`.
It is its own inverse, and the pentagon holds.

The entry `F^{τττ}_τ[1, 1] = x` is invariant under gauges and relabelings, so different roots `x`
give F-symbols that are not gauge equivalent, and models that are not related by a linear monoidal
equivalence. A ring homomorphism `f` sends the F-symbols of `x` to those of `f x`.

Both labels are their own duals, over every commutative ring and for every root `x`, because `x` is
a unit with inverse `x + 1`. The zigzag scalar of `τ` is the entry `F^{τττ}_τ[1, 1] = x`.

Over `ℚ(√5)`, with golden ratio `φ`, the two roots are `φ⁻¹ = φ - 1`, which gives the Fibonacci
F-symbols, and `-φ`, which gives the Yang–Lee F-symbols. So the zigzag scalar of `τ` is `φ⁻¹` for
the first and `-φ` for the second. They are Galois conjugate, but they are not gauge equivalent.

## Main definitions

* `TauCeti.FusionRules.fibonacci`: the fusion rules, on the labels `TauCeti.FibonacciLabel`.
* `TauCeti.FSymbols.fibonacci x hx`: the F-symbols of a root `x` of `x² + x = 1`.
* `TauCeti.FSymbols.fibonacciSqrtFive` and `TauCeti.FSymbols.yangLeeSqrtFive`: the F-symbols of the
  roots `φ⁻¹` and `-φ` in `ℚ(√5)`.

## Main results

* `TauCeti.FSymbols.isDuality_fibonacci` and `TauCeti.FSymbols.scalar_fibonacci_tau`: the labels are
  their own duals, and the zigzag scalar of `τ` is `x`.
* `TauCeti.FSymbols.exists_fibonacci_eq_smul_reindex_iff`: the F-symbols of `x` and `y` are related
  by a relabeling and a gauge if and only if `x = y`.
* `TauCeti.FSymbols.exists_linear_monoidal_equivalence_fibonacci_iff`: the same for linear monoidal
  equivalences of their models.
* `TauCeti.FSymbols.map_star_fibonacciSqrtFive`: the Yang–Lee F-symbols are the Galois conjugate of
  the Fibonacci F-symbols.
* `TauCeti.FSymbols.yangLeeSqrtFive_ne_smul_reindex`: the two are not gauge equivalent.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.2, eq. (186), p. 74, for the zigzag scalar over `ℂ`.
* V. Ostrik, *Fusion categories of rank 2*, Math. Res. Lett. 10 (2003), 177–183.
-/

public section

open CategoryTheory
open TauCeti.QuadraticAlgebra (goldenRatioSqrtFive goldenRatioSqrtFive_sq star_goldenRatioSqrtFive
  goldenRatioSqrtFive_sub_one_ne_neg)

namespace TauCeti

universe v w

/-- The labels of the Fibonacci fusion rules. -/
inductive FibonacciLabel
  /-- The label of the tensor unit. -/
  | one
  /-- The label `τ` with `τ ⊗ τ = 1 ⊕ τ`. -/
  | tau
  deriving DecidableEq, Fintype

namespace FibonacciLabel

/-- A sum over the two labels. -/
theorem sum_eq {M : Type*} [AddCommMonoid M] (f : FibonacciLabel → M) :
    ∑ a, f a = f one + f tau := by
  rw [show (Finset.univ : Finset FibonacciLabel) = {one, tau} from rfl,
    Finset.sum_pair (by decide)]

end FibonacciLabel

namespace FusionRules

/-- The Fibonacci fusion rules: the unit laws and `τ ⊗ τ = 1 ⊕ τ`. -/
def fibonacci : FusionRules FibonacciLabel where
  unit := .one
  N
    | .one, .one, .one | .one, .tau, .tau | .tau, .one, .tau | .tau, .tau, _ => 1
    | .one, .one, .tau | .one, .tau, .one | .tau, .one, .one => 0
  N_unit_left_self a := by cases a <;> rfl
  N_unit_left_of_ne a b h := by cases a <;> cases b <;> first | rfl | exact absurd rfl h
  N_unit_right_self a := by cases a <;> rfl
  N_unit_right_of_ne a b h := by cases a <;> cases b <;> first | rfl | exact absurd rfl h

@[simp]
theorem fibonacci_unit : fibonacci.unit = .one := (rfl)

@[simp]
theorem fibonacci_N_tau_tau (a : FibonacciLabel) : fibonacci.N .tau .tau a = 1 := by
  cases a <;> rfl

/-- The multiplicities of `1 ⊗ a = a`. -/
@[simp]
theorem fibonacci_N_one_left (a b : FibonacciLabel) :
    fibonacci.N .one a b = if a = b then 1 else 0 := by
  cases a <;> cases b <;> rfl

/-- The multiplicities of `a ⊗ 1 = a`. -/
@[simp]
theorem fibonacci_N_one_right (a b : FibonacciLabel) :
    fibonacci.N a .one b = if a = b then 1 else 0 := by
  cases a <;> cases b <;> rfl

/-- The Fibonacci fusion rules are multiplicity free. -/
theorem fibonacci_N_le_one (a b c : FibonacciLabel) : fibonacci.N a b c ≤ 1 := by
  cases a <;> cases b <;> cases c <;> decide

/-- Every label of the Fibonacci fusion rules occurs in a word in `τ`. -/
theorem mem_reach_fibonacci (a : FibonacciLabel) : a ∈ fibonacci.reach {.tau} :=
  fibonacci.mem_reach_of_fuse_right (fibonacci.subset_reach _ rfl) rfl
    ((fibonacci_N_tau_tau a).trans_ne one_ne_zero)

/-- The Fibonacci fusion rules have no automorphism other than the identity. -/
@[simp]
theorem fibonacci_equiv_apply (σ : fibonacci.Equiv fibonacci) (a : FibonacciLabel) : σ a = a := by
  have h : σ .one = .one := σ.map_unit
  cases a with
  | one => exact h
  | tau =>
    cases hσ : σ .tau with
    | one => exact σ.toEquiv.injective (h.trans hσ.symm)
    | tau => rfl

end FusionRules

namespace FSymbols

variable {R : Type v} [CommRing R] {S : Type w} [CommRing S]

/-- The entry of the F-matrix `F^{abc}_d` of the root `x` in row `e` and column `f`: the entries of
`[[x, x], [1, -x]]` for `a = b = c = d = τ`, and `1` otherwise. The value is relevant only for
admissible channels. -/
def fibonacciEntry (x : R) : (a b c d e f : FibonacciLabel) → R
  | .tau, .tau, .tau, .tau, .one, _ => x
  | .tau, .tau, .tau, .tau, .tau, .one => 1
  | .tau, .tau, .tau, .tau, .tau, .tau => -x
  | _, _, _, _, _, _ => 1

/-- The row of the unit in `F^{τττ}_τ` has the entries `x`. -/
@[simp]
theorem fibonacciEntry_tau_one (x : R) (f : FibonacciLabel) :
    fibonacciEntry x .tau .tau .tau .tau .one f = x := (rfl)

/-- The entry of `F^{τττ}_τ` in row `τ` and column `1` is `1`. -/
@[simp]
theorem fibonacciEntry_tau_tau_one (x : R) :
    fibonacciEntry x .tau .tau .tau .tau .tau .one = 1 := (rfl)

/-- The entry of `F^{τττ}_τ` in row `τ` and column `τ` is `-x`. -/
@[simp]
theorem fibonacciEntry_tau_tau_tau (x : R) :
    fibonacciEntry x .tau .tau .tau .tau .tau .tau = -x := (rfl)

/-- The entries outside `F^{τττ}_τ` are `1`. -/
@[simp]
theorem fibonacciEntry_eq_one (x : R) {a b c d : FibonacciLabel}
    (h : ¬(a = .tau ∧ b = .tau ∧ c = .tau ∧ d = .tau)) (e f : FibonacciLabel) :
    fibonacciEntry x a b c d e f = 1 := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | exact absurd ⟨rfl, rfl, rfl, rfl⟩ h

/-- A ring homomorphism maps the entries for `x` to the entries for its image. -/
theorem map_fibonacciEntry (f : R →+* S) (x : R) (a b c d e e' : FibonacciLabel) :
    f (fibonacciEntry x a b c d e e') = fibonacciEntry (f x) a b c d e e' := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases e' <;> simp

/-- The matrices with entries `fibonacciEntry x` are their own inverses. The index types `Left` and
`Right` play symmetric roles, so the statement has both forms. -/
private theorem fibonacciEntry_mul_self {x : R} (hx : x ^ 2 + x = 1) (a b c d : FibonacciLabel) :
    (Matrix.of fun (p : FusionRules.fibonacci.Left a b c d)
        (q : FusionRules.fibonacci.Right a b c d) ↦ fibonacciEntry x a b c d p.1 q.1) *
      (Matrix.of fun (q : FusionRules.fibonacci.Right a b c d)
        (p : FusionRules.fibonacci.Left a b c d) ↦ fibonacciEntry x a b c d q.1 p.1) = 1 ∧
    (Matrix.of fun (q : FusionRules.fibonacci.Right a b c d)
        (p : FusionRules.fibonacci.Left a b c d) ↦ fibonacciEntry x a b c d q.1 p.1) *
      (Matrix.of fun (p : FusionRules.fibonacci.Left a b c d)
        (q : FusionRules.fibonacci.Right a b c d) ↦ fibonacciEntry x a b c d p.1 q.1) = 1 := by
  constructor
  all_goals
    ext ⟨e, i, j⟩ ⟨e', i', j'⟩
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    -- The entries do not depend on the multiplicity indices.
    simp only [Matrix.of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, FibonacciLabel.sum_eq]
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
      first | exact i.elim0 | exact j.elim0 | cases e'
    all_goals try first | exact i'.elim0 | exact j'.elim0
    all_goals
      obtain rfl := Fin.eq_zero i
      obtain rfl := Fin.eq_zero j
      obtain rfl := Fin.eq_zero i'
      obtain rfl := Fin.eq_zero j'
      first | rw [Matrix.one_apply_eq] | rw [Matrix.one_apply_ne (by simp)]
      simp only [fibonacciEntry, FusionRules.fibonacci, mul_one, one_smul, zero_smul]
    all_goals first | ring1 | linear_combination hx

/-- The Fibonacci F-matrices of a root `x` of `x² + x = 1`, before the pentagon. -/
private def fibonacciPre (x : R) (hx : x ^ 2 + x = 1) : PreFSymbols R FusionRules.fibonacci where
  F a b c d := Matrix.of fun p q ↦ fibonacciEntry x a b c d p.1 q.1
  Finv a b c d := Matrix.of fun q p ↦ fibonacciEntry x a b c d q.1 p.1
  F_mul_Finv a b c d := (fibonacciEntry_mul_self hx a b c d).1
  Finv_mul_F a b c d := (fibonacciEntry_mul_self hx a b c d).2
  triangle a c d j l := by
    have := Fin.subsingleton_iff_le_one.2 (FusionRules.fibonacci_N_le_one a c d)
    rw [ite_eq_left (Subsingleton.elim j l)]
    -- An F-matrix with the unit in the second slot has all its entries equal to `1`.
    cases a <;> rfl

/-- The pentagon equations with `τ` in the fourth slot. -/
private theorem pentagonAt_fibonacciPre {x : R} (hx : x ^ 2 + x = 1) (a b c e : FibonacciLabel) :
    (fibonacciPre x hx).PentagonAt a b c .tau e := by
  rw [PreFSymbols.pentagonAt_iff]
  intro p q r s i₁ i₂ i₃ k m n
  -- The entries do not depend on the multiplicity indices, so the sums over them are multiples.
  simp only [fibonacciPre, Matrix.of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    FibonacciLabel.sum_eq]
  cases a <;> cases b <;> cases p <;> first | exact i₁.elim0 | cases c
  all_goals cases q <;> first | exact i₂.elim0 | cases e
  all_goals first | exact i₃.elim0 | cases r
  all_goals first | exact k.elim0 | cases s
  all_goals try first | exact m.elim0 | exact n.elim0
  all_goals simp only [fibonacciEntry, FusionRules.fibonacci, one_smul, zero_smul]
  all_goals
    first
    | ring1
    | linear_combination hx
    | linear_combination -hx
    | linear_combination x * hx
    | linear_combination (-x) * hx

/-- The **Fibonacci F-symbols** of a root `x` of `x² + x = 1` in a commutative ring:
`F^{τττ}_τ = [[x, x], [1, -x]]`, and every other F-matrix is empty or the `1 × 1` identity
matrix. -/
def fibonacci (x : R) (hx : x ^ 2 + x = 1) : FSymbols R FusionRules.fibonacci :=
  ofGenerators (fibonacciPre x hx) {.tau} (fun d _ ↦ FusionRules.mem_reach_fibonacci d)
    (fun a b c e _ hv ↦ hv ▸ pentagonAt_fibonacciPre hx a b c e)
    (fun hu ↦ absurd (FusionRules.mem_reach_fibonacci _) hu)

/-- The entries of the Fibonacci F-matrices. -/
@[simp]
theorem fibonacci_F_apply (x : R) (hx : x ^ 2 + x = 1) (a b c d : FibonacciLabel)
    (p : FusionRules.fibonacci.Left a b c d) (q : FusionRules.fibonacci.Right a b c d) :
    (fibonacci x hx).F a b c d p q = fibonacciEntry x a b c d p.1 q.1 := by
  rw [fibonacci, ofGenerators_toPreFSymbols]
  rfl

/-- The entries of the inverse Fibonacci F-matrices: each F-matrix is its own inverse. -/
@[simp]
theorem fibonacci_Finv_apply (x : R) (hx : x ^ 2 + x = 1) (a b c d : FibonacciLabel)
    (q : FusionRules.fibonacci.Right a b c d) (p : FusionRules.fibonacci.Left a b c d) :
    (fibonacci x hx).Finv a b c d q p = fibonacciEntry x a b c d q.1 p.1 := by
  rw [fibonacci, ofGenerators_toPreFSymbols]
  rfl

/-- The gauge-invariant products `F[p, q] * F⁻¹[q, p]` of `F^{τττ}_τ` are `x²` on the diagonal and
`x` elsewhere. They add up to `1` in every row and in every column. -/
example (x : R) (hx : x ^ 2 + x = 1) (p : FusionRules.fibonacci.Left .tau .tau .tau .tau)
    (q : FusionRules.fibonacci.Right .tau .tau .tau .tau) :
    (fibonacci x hx).F .tau .tau .tau .tau p q * (fibonacci x hx).Finv .tau .tau .tau .tau q p =
      if p.1 = q.1 then x ^ 2 else x := by
  rw [fibonacci_F_apply, fibonacci_Finv_apply]
  cases p.1 <;> cases q.1 <;> simp [sq]

/-- A ring homomorphism maps the Fibonacci F-symbols of `x` to those of its image. -/
theorem map_fibonacci (f : R →+* S) (x : R) (hx : x ^ 2 + x = 1) :
    (fibonacci x hx).map f = fibonacci (f x) (by rw [← map_pow, ← map_add, hx, map_one]) := by
  apply toPreFSymbols_injective
  ext a b c d p q
  rw [toPreFSymbols_map, PreFSymbols.map_F, Matrix.map_apply, fibonacci_F_apply,
    fibonacci_F_apply, map_fibonacciEntry]

/-- The Fibonacci F-symbols of `x` and `y` are related by a relabeling and a normalized gauge if and
only if `x = y`. -/
theorem exists_fibonacci_eq_smul_reindex_iff {x y : R} (hx : x ^ 2 + x = 1) (hy : y ^ 2 + y = 1) :
    (∃ (σ : FusionRules.fibonacci.Equiv FusionRules.fibonacci)
      (g : FusionRules.fibonacci.gaugeGroup R),
        fibonacci y hy = g • (fibonacci x hx).reindex σ) ↔ x = y := by
  constructor
  · rintro ⟨σ, g, h⟩
    -- Compare the invariant entries `F^{τττ}_τ[1, 1]`.
    have hN := FusionRules.fibonacci_N_le_one .tau .tau FusionRules.fibonacci.unit
    have hσ := FusionRules.fibonacci_equiv_apply σ .tau
    have key := smul_reindex_F_unit_unit_self g σ (fibonacci x hx) hN
      ⟨0, by simp⟩ ⟨0, by simp⟩ ⟨0, by simp⟩ ⟨0, by simp⟩
    rw [← h, fibonacci_F_apply, fibonacci_F_apply] at key
    dsimp only at key
    rw [hσ, FusionRules.fibonacci_unit, fibonacciEntry_tau_one, fibonacciEntry_tau_one] at key
    exact key.symm
  · rintro rfl
    exact ⟨.refl _, 1, by rw [one_smul, reindex_refl]⟩

/-- The models of the Fibonacci F-symbols of `x` and `y` are related by a linear monoidal
equivalence if and only if `x = y`. -/
theorem exists_linear_monoidal_equivalence_fibonacci_iff {x y : R}
    (hx : x ^ 2 + x = 1) (hy : y ^ 2 + y = 1) :
    (∃ E : Model (fibonacci x hx).toPreFSymbols ≌ Model (fibonacci y hy).toPreFSymbols,
      E.functor.Linear R ∧ Nonempty E.functor.Monoidal) ↔ x = y := by
  cases subsingleton_or_nontrivial R
  · -- Over the zero ring the two systems of F-symbols are equal.
    obtain rfl := Subsingleton.elim x y
    exact iff_of_true ⟨.refl, inferInstanceAs ((𝟭 _).Linear R),
      ⟨inferInstanceAs (𝟭 _).Monoidal⟩⟩ rfl
  · exact (Model.exists_linear_monoidal_equivalence_iff _ _).trans
      (exists_fibonacci_eq_smul_reindex_iff hx hy)

/-! ### Duality -/

/-- Both labels are their own duals for the Fibonacci F-symbols of any root `x` of `x² + x = 1`. -/
theorem isDuality_fibonacci (x : R) (hx : x ^ 2 + x = 1) : (fibonacci x hx).IsDuality id where
  involutive _ := rfl
  N_bar_self_unit a := by cases a <;> simp
  isUnit a i k := by
    cases a
    · rw [fibonacci_F_apply, fibonacciEntry_eq_one _ (by simp)]
      exact isUnit_one
    · rw [fibonacci_F_apply]
      refine .of_mul_eq_one (x + 1) ?_
      simp only [id, FusionRules.fibonacci_unit, fibonacciEntry_tau_one]
      linear_combination hx

/-- The zigzag scalar of the unit label for the Fibonacci F-symbols is `1`. -/
@[simp]
theorem scalar_fibonacci_one (x : R) (hx : x ^ 2 + x = 1) :
    (isDuality_fibonacci x hx).scalar .one = 1 := by
  simpa only [FusionRules.fibonacci_unit] using (isDuality_fibonacci x hx).scalar_unit

/-- **The zigzag scalar of `τ`** for the Fibonacci F-symbols of a root `x` of `x² + x = 1` is
`x`. -/
@[simp]
theorem scalar_fibonacci_tau (x : R) (hx : x ^ 2 + x = 1) :
    (isDuality_fibonacci x hx).scalar .tau = x := by
  refine ((isDuality_fibonacci x hx).F_unit_eq_scalar (a := .tau) (a' := .tau) rfl
    ⟨0, by simp⟩ ⟨0, by simp⟩).symm.trans ?_
  rw [fibonacci_F_apply]
  exact fibonacciEntry_tau_one x _

/-! ### The two roots in `ℚ(√5)` -/

/-- The **Fibonacci F-symbols** over `ℚ(√5)`: the root is `φ⁻¹ = φ - 1`. -/
def fibonacciSqrtFive : FSymbols (QuadraticAlgebra ℚ 5 0) FusionRules.fibonacci :=
  fibonacci (goldenRatioSqrtFive - 1) (by linear_combination goldenRatioSqrtFive_sq)

/-- The **Yang–Lee F-symbols** over `ℚ(√5)`: the root is `-φ`. -/
def yangLeeSqrtFive : FSymbols (QuadraticAlgebra ℚ 5 0) FusionRules.fibonacci :=
  fibonacci (-goldenRatioSqrtFive) (by linear_combination goldenRatioSqrtFive_sq)

/-- The entries of the Fibonacci F-matrices over `ℚ(√5)`. -/
@[simp]
theorem fibonacciSqrtFive_F_apply (a b c d : FibonacciLabel)
    (p : FusionRules.fibonacci.Left a b c d) (q : FusionRules.fibonacci.Right a b c d) :
    fibonacciSqrtFive.F a b c d p q =
      fibonacciEntry (goldenRatioSqrtFive - 1) a b c d p.1 q.1 := by
  rw [fibonacciSqrtFive, fibonacci_F_apply]

/-- The entries of the inverse Fibonacci F-matrices over `ℚ(√5)`. -/
@[simp]
theorem fibonacciSqrtFive_Finv_apply (a b c d : FibonacciLabel)
    (q : FusionRules.fibonacci.Right a b c d) (p : FusionRules.fibonacci.Left a b c d) :
    fibonacciSqrtFive.Finv a b c d q p =
      fibonacciEntry (goldenRatioSqrtFive - 1) a b c d q.1 p.1 := by
  rw [fibonacciSqrtFive, fibonacci_Finv_apply]

/-- The entries of the Yang–Lee F-matrices over `ℚ(√5)`. -/
@[simp]
theorem yangLeeSqrtFive_F_apply (a b c d : FibonacciLabel)
    (p : FusionRules.fibonacci.Left a b c d) (q : FusionRules.fibonacci.Right a b c d) :
    yangLeeSqrtFive.F a b c d p q = fibonacciEntry (-goldenRatioSqrtFive) a b c d p.1 q.1 := by
  rw [yangLeeSqrtFive, fibonacci_F_apply]

/-- The entries of the inverse Yang–Lee F-matrices over `ℚ(√5)`. -/
@[simp]
theorem yangLeeSqrtFive_Finv_apply (a b c d : FibonacciLabel)
    (q : FusionRules.fibonacci.Right a b c d) (p : FusionRules.fibonacci.Left a b c d) :
    yangLeeSqrtFive.Finv a b c d q p = fibonacciEntry (-goldenRatioSqrtFive) a b c d q.1 p.1 := by
  rw [yangLeeSqrtFive, fibonacci_Finv_apply]

/-- Both labels are their own duals for the Fibonacci F-symbols over `ℚ(√5)`. -/
theorem isDuality_fibonacciSqrtFive : fibonacciSqrtFive.IsDuality id :=
  isDuality_fibonacci _ _

/-- Both labels are their own duals for the Yang–Lee F-symbols over `ℚ(√5)`. -/
theorem isDuality_yangLeeSqrtFive : yangLeeSqrtFive.IsDuality id :=
  isDuality_fibonacci _ _

/-- The zigzag scalar of the unit label for the Fibonacci F-symbols over `ℚ(√5)` is `1`. -/
@[simp]
theorem scalar_fibonacciSqrtFive_one : isDuality_fibonacciSqrtFive.scalar .one = 1 :=
  -- `fibonacciSqrtFive` is `fibonacci` for the root `φ - 1`, by definition.
  scalar_fibonacci_one _ _

/-- The zigzag scalar of `τ` for the Fibonacci F-symbols over `ℚ(√5)` is `φ⁻¹ = φ - 1`. -/
@[simp]
theorem scalar_fibonacciSqrtFive_tau :
    isDuality_fibonacciSqrtFive.scalar .tau = goldenRatioSqrtFive - 1 :=
  -- `fibonacciSqrtFive` is `fibonacci` for the root `φ - 1`, by definition.
  scalar_fibonacci_tau _ _

/-- The zigzag scalar of the unit label for the Yang–Lee F-symbols over `ℚ(√5)` is `1`. -/
@[simp]
theorem scalar_yangLeeSqrtFive_one : isDuality_yangLeeSqrtFive.scalar .one = 1 :=
  -- `yangLeeSqrtFive` is `fibonacci` for the root `-φ`, by definition.
  scalar_fibonacci_one _ _

/-- The zigzag scalar of `τ` for the Yang–Lee F-symbols over `ℚ(√5)` is `-φ`. -/
@[simp]
theorem scalar_yangLeeSqrtFive_tau :
    isDuality_yangLeeSqrtFive.scalar .tau = -goldenRatioSqrtFive :=
  -- `yangLeeSqrtFive` is `fibonacci` for the root `-φ`, by definition.
  scalar_fibonacci_tau _ _

/-- The Yang–Lee F-symbols are the Galois conjugate of the Fibonacci F-symbols. -/
theorem map_star_fibonacciSqrtFive :
    fibonacciSqrtFive.map (starRingEnd (QuadraticAlgebra ℚ 5 0)) = yangLeeSqrtFive := by
  rw [fibonacciSqrtFive, yangLeeSqrtFive, map_fibonacci]
  congr 1
  rw [map_sub, map_one, starRingEnd_apply, star_goldenRatioSqrtFive]
  ring

/-- The Fibonacci and Yang–Lee F-symbols are not related by a relabeling and a gauge. -/
theorem yangLeeSqrtFive_ne_smul_reindex (σ : FusionRules.fibonacci.Equiv FusionRules.fibonacci)
    (g : FusionRules.fibonacci.gaugeGroup (QuadraticAlgebra ℚ 5 0)) :
    yangLeeSqrtFive ≠ g • fibonacciSqrtFive.reindex σ := fun h ↦
  goldenRatioSqrtFive_sub_one_ne_neg ((exists_fibonacci_eq_smul_reindex_iff _ _).1 ⟨σ, g, h⟩)

/-- No linear monoidal equivalence relates the models of the Fibonacci and Yang–Lee F-symbols over
`ℚ(√5)`, although the F-symbols are Galois conjugate. -/
theorem not_exists_linear_monoidal_equivalence_yangLeeSqrtFive :
    ¬ ∃ E : Model fibonacciSqrtFive.toPreFSymbols ≌ Model yangLeeSqrtFive.toPreFSymbols,
      E.functor.Linear (QuadraticAlgebra ℚ 5 0) ∧ Nonempty E.functor.Monoidal := fun h ↦
  goldenRatioSqrtFive_sub_one_ne_neg
    ((exists_linear_monoidal_equivalence_fibonacci_iff _ _).1 h)

end FSymbols

end TauCeti
