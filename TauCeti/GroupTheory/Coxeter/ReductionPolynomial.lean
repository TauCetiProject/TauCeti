/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.WithTop
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.GroupTheory.Coxeter.Length
public import TauCeti.GroupTheory.TwistedReduction
import Mathlib.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.MonoidAlgebra.ZeroSumFree
import TauCeti.Algebra.Polynomial.Coeff.Basic

/-!
# Reduction polynomials of the elements of a Coxeter group

Let `φ` be an endomorphism of a Coxeter group `W` that maps simple reflections to simple
reflections, for instance the automorphism induced by an automorphism of the Coxeter diagram.
Consider the following moves on the elements `w` of `W`, for a simple reflection `s`.

* If `ℓ(s w φ(s)) = ℓ(w)`, replace `w` by `s w φ(s)`.
* If `ℓ(s w φ(s)) = ℓ(w) - 2`, so that `ℓ(s w) = ℓ(w) - 1`, replace `w` by the two elements `s w`
  and `s w φ(s)`.

They end at the terminal elements `x`, those that no sequence of length-preserving moves takes to an
element to which the second move applies. The moves occur in the reduction method of Deligne and
Lusztig, and in the cocenter of an Iwahori–Hecke algebra twisted by `φ`, where
`T_w ≡ z T_{s w} + T_{s w φ(s)}` in the second case. In both settings the outcome is recorded by
polynomials `f_x` in one variable `z` with coefficients in `ℕ`, one for each terminal element `x`.
They are determined by a choice of moves through the rules

* `f = δ_w` if `w` is terminal,
* `f` is unchanged under the first move, and
* `f = z f' + f''` under the second move, with `f'` for `s w` and `f''` for `s w φ(s)`.

This file defines the relation `CoxeterSystem.HasReductionPolynomials` between `w` and the families
`f` obtained in this way, and proves that every `w` has such a family. It then solves two recursions
for functions on `W` in terms of `f`. The first is the one satisfied by the nonemptiness of affine
Deligne–Lusztig varieties, and the second the one satisfied by their dimension.

The family `f` depends on the choice of moves. He and Nie prove that in an extended affine Weyl
group the terminal elements are those of minimal length in their `φ`-conjugacy class `O`, and that
the sums `∑ x ∈ O, f_x` do not depend on any choice; these sums are the *class polynomials* of `w`.
Neither statement is proved or used here.

## Main definitions

* `CoxeterSystem.HasReductionPolynomials`: the family `f` is obtained from `w` by some choice of
  moves.

## Main results

* `CoxeterSystem.exists_hasReductionPolynomials`: every element has reduction polynomials.
* `CoxeterSystem.HasReductionPolynomials.isTwistedTerminal`: only terminal elements occur.
* `CoxeterSystem.HasReductionPolynomials.exists_add_length_add_two_mul_eq`: if `z ^ n` occurs in
  `f_x`, then `n ≤ ℓ(w) - ℓ(x)`, and the two sides have the same parity.
* `CoxeterSystem.HasReductionPolynomials.iff_exists_mem_support`: a property of elements of `W` that
  is unchanged under the first move, and holds for `w` exactly when it holds for `s w` or
  `s w φ(s)` in the second, holds for `w` exactly when it holds for some `x` with `f_x ≠ 0`.
* `CoxeterSystem.HasReductionPolynomials.eq_sup_support`: a function `D` that is unchanged under the
  first move and satisfies `D(w) = max(D(s w), D(s w φ(s))) + 1` in the second is given by
  `D(w) = max_x (D(x) + (ℓ(w) - ℓ(x) + deg f_x) / 2)`.
* `CoxeterSystem.HasReductionPolynomials.eq_sup_filter_support`: the same formula when `D(x)` is
  `ℓ(x) - c` or `-∞` for terminal `x`. This is the shape of He's formula for the dimension of an
  affine Deligne–Lusztig variety.
* `CoxeterSystem.HasReductionPolynomials.hasReductionPath` and
  `CoxeterSystem.exists_hasReductionPolynomials_add`: the monomials `z ^ n` of `f_x` come from
  reduction paths `MonoidHom.HasReductionPath` from `w` to `x` with `n` steps `w ↦ s w`, and every
  such path occurs in some family `f`.
* `CoxeterSystem.hasReductionPath_zero_iff_twistedReduces`: the reduction paths without steps
  `w ↦ s w` are the reductions `MonoidHom.TwistedReduces`.
* `CoxeterSystem.isTwistedTerminal_id_of_length_le_two`: for `φ = id`, the elements of length at
  most two are terminal.
* `CoxeterSystem.hasReductionPolynomials_simple_mul_simple_mul_simple`: for `φ = id` and a reduced
  product `w = s t s`, the polynomials are `z` at `t s` and `1` at `t`.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, §2 and Theorem 6.1.
* X. He and S. Nie, *Minimal length elements of extended affine Weyl groups*, Compositio Math. 150
  (2014), 1903–1927, §5.
-/

public section

open Polynomial

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (φ : W →* W)

/-- The family `f` of polynomials in `ℕ[X]` consists of **reduction polynomials** of `w` with
respect to the endomorphism `φ`: it is obtained from `w` by length-preserving conjugations
`w ↦ s w φ(s)` and by the recursion `f = X f' + f''` of a conjugation that lowers the length by
two, where `f'` belongs to `s w` and `f''` to `s w φ(s)`, until terminal elements are reached.

If `φ(s)` is a simple reflection, the two conditions `ℓ(s w) + 1 = ℓ(w)` and
`ℓ(s w φ(s)) + 1 = ℓ(s w)` of the recursion say that `ℓ(s w φ(s)) + 2 = ℓ(w)`. -/
inductive HasReductionPolynomials : W → (W →₀ ℕ[X]) → Prop
  /-- A terminal element is not reduced further. -/
  | of_isTwistedTerminal {w : W} (hw : φ.IsTwistedTerminal cs.length cs.simple w) :
      HasReductionPolynomials w (Finsupp.single w 1)
  /-- A length-preserving conjugation does not change the polynomials. -/
  | conj {w : W} {i : B} {f : W →₀ ℕ[X]}
      (hw : cs.length (cs.simple i * w * φ (cs.simple i)) = cs.length w)
      (hf : HasReductionPolynomials (cs.simple i * w * φ (cs.simple i)) f) :
      HasReductionPolynomials w f
  /-- If both factors of a conjugation shorten the element, the polynomials of `w` are obtained from
  those of `s w` and `s w φ(s)`. -/
  | reduce {w : W} {i : B} {f g : W →₀ ℕ[X]}
      (hw : cs.length (cs.simple i * w) + 1 = cs.length w)
      (hw' : cs.length (cs.simple i * w * φ (cs.simple i)) + 1 = cs.length (cs.simple i * w))
      (hf : HasReductionPolynomials (cs.simple i * w) f)
      (hg : HasReductionPolynomials (cs.simple i * w * φ (cs.simple i)) g) :
      HasReductionPolynomials w ((X : ℕ[X]) • f + g)

variable {cs φ}

local prefix:100 "ℓ " => cs.length

namespace HasReductionPolynomials

variable {w x : W} {f : W →₀ ℕ[X]}

/-! ### Existence -/

/-- If `w` reduces to `v` without a change of length, then reduction polynomials of `v` are
reduction polynomials of `w`. -/
theorem of_twistedReduces {v : W} (hwv : φ.TwistedReduces cs.length cs.simple w v)
    (hv : ℓ v = ℓ w) (hf : cs.HasReductionPolynomials φ v f) :
    cs.HasReductionPolynomials φ w f := by
  rw [MonoidHom.twistedReduces_iff_reflTransGen] at hwv
  induction hwv using Relation.ReflTransGen.head_induction_on with
  | refl => exact hf
  | @head w u hstep huv ih =>
    have huv' := (MonoidHom.twistedReduces_iff_reflTransGen.mpr huv).length_le
    obtain ⟨i, rfl, hle⟩ := MonoidHom.twistedReductionStep_iff.mp hstep
    rw [← map_inv, cs.inv_simple] at ih huv' hle
    have hu : ℓ (cs.simple i * w * φ (cs.simple i)) = ℓ w := by omega
    exact .conj hu (ih (hv.trans hu.symm))

variable (cs φ) in
/-- **Every element has reduction polynomials**, if `φ` maps simple reflections to simple
reflections. -/
theorem _root_.CoxeterSystem.exists_hasReductionPolynomials
    (hφ : ∀ i, ∃ j, φ (cs.simple i) = cs.simple j) (w : W) :
    ∃ f, cs.HasReductionPolynomials φ w f := by
  induction hn : ℓ w using Nat.strong_induction_on generalizing w with
  | _ n ih
  by_cases hw : φ.IsTwistedTerminal cs.length cs.simple w
  · exact ⟨_, .of_isTwistedTerminal hw⟩
  obtain ⟨v, hwv, hv, i, hi⟩ :=
    MonoidHom.exists_twistedReduces_length_lt_of_not_isTwistedTerminal hw
  rw [← map_inv, cs.inv_simple] at hi
  have h₁ := cs.length_simple_mul v i
  have h₂ : ℓ (cs.simple i * v * φ (cs.simple i)) = ℓ (cs.simple i * v) + 1 ∨
      ℓ (cs.simple i * v * φ (cs.simple i)) + 1 = ℓ (cs.simple i * v) := by
    obtain ⟨j, hj⟩ := hφ i
    exact hj ▸ cs.length_mul_simple (cs.simple i * v) j
  obtain ⟨f, hf⟩ := ih _ (by omega) (cs.simple i * v) rfl
  obtain ⟨g, hg⟩ := ih _ (by omega) (cs.simple i * v * φ (cs.simple i)) rfl
  exact ⟨_, .of_twistedReduces hwv hv (.reduce (by omega) (by omega) hf hg)⟩

/-! ### The elements that occur -/

/-- The elements with a nonzero reduction polynomial are terminal. -/
theorem isTwistedTerminal (h : cs.HasReductionPolynomials φ w f) (hx : x ∈ f.support) :
    φ.IsTwistedTerminal cs.length cs.simple x := by
  rw [Finsupp.mem_support_iff] at hx
  induction h with
  | of_isTwistedTerminal hw =>
    obtain rfl := (Finsupp.single_apply_ne_zero.mp hx).1
    exact hw
  | conj _ _ ih => exact ih hx
  | reduce _ _ _ _ ihf ihg =>
    simp only [add_apply, smul_apply, smul_eq_mul, add_ne_zero, mul_ne_zero_iff,
      X_ne_zero, ne_eq, not_false_eq_true, true_and] at hx
    exact hx.elim ihf ihg

/-- **The reduction polynomials of a terminal element.** They are `1` at a single element, which is
a reduction of it. -/
theorem exists_eq_single (h : cs.HasReductionPolynomials φ w f)
    (hw : φ.IsTwistedTerminal cs.length cs.simple w) :
    ∃ x, φ.TwistedReduces cs.length cs.simple w x ∧ f = Finsupp.single x 1 := by
  induction h with
  | of_isTwistedTerminal => exact ⟨_, .refl _, rfl⟩
  | conj hl _ ih =>
    have hred := (MonoidHom.TwistedReduces.refl _).conj_of_mul_self_eq_one
      (cs.simple_mul_simple_self _) hl.le
    obtain ⟨x, hx, rfl⟩ := ih (hw.of_twistedReduces hred)
    exact ⟨x, hred.trans hx, rfl⟩
  | @reduce w i _ _ hl hl' =>
    have hlt : ℓ (cs.simple i * w * φ (cs.simple i)) < ℓ w := by omega
    exact absurd (hw.length_eq ((MonoidHom.TwistedReduces.refl w).conj_of_mul_self_eq_one
      (cs.simple_mul_simple_self i) hlt.le)) hlt.ne

/-! ### Reduction paths and the exponents that occur -/

/-- **Monomials of reduction polynomials come from reduction paths.** If `X ^ n` occurs in the
reduction polynomial of `w` at `x`, then there is a reduction path from `w` to `x` with `n` steps
`w ↦ s w`. -/
theorem hasReductionPath (h : cs.HasReductionPolynomials φ w f) {n : ℕ}
    (hn : (f x).coeff n ≠ 0) : φ.HasReductionPath cs.length cs.simple n w x := by
  have hφ (i : B) : (φ (cs.simple i))⁻¹ = φ (cs.simple i) := by rw [← map_inv, cs.inv_simple]
  induction h generalizing n with
  | of_isTwistedTerminal =>
    obtain ⟨rfl, -⟩ := Finsupp.single_apply_ne_zero.mp (ne_zero_of_coeff_ne_zero hn)
    obtain rfl : n = 0 := by simpa [coeff_one] using hn
    exact .refl _
  | @conj _ i _ hw _ ih => exact .conj i (by rwa [hφ]) (by rw [hφ]; exact ih hn)
  | @reduce _ i _ _ hw hw' _ _ ihf ihg =>
    simp only [add_apply, smul_apply, smul_eq_mul, coeff_add, add_ne_zero] at hn
    rcases hn with hn | hn
    · obtain _ | n := n
      · simp at hn
      rw [coeff_X_mul] at hn
      exact .mul i hw (by rwa [hφ]) (ihf hn)
    · exact .conj_of_lt i hw (by rwa [hφ]) (by rw [hφ]; exact ihg hn)

/-- **The exponents that occur.** If the monomial `X ^ n` occurs in the reduction polynomial of `w`
at `x`, then `ℓ(w) - ℓ(x) - n` is even and nonnegative. -/
theorem exists_add_length_add_two_mul_eq (h : cs.HasReductionPolynomials φ w f) {n : ℕ}
    (hn : (f x).coeff n ≠ 0) : ∃ k, n + ℓ x + 2 * k = ℓ w :=
  (h.hasReductionPath hn).exists_length_add_eq.imp fun _ _ ↦ by omega

/-- **The reduction paths without steps `w ↦ s w` are exactly the reductions**, if `φ` maps simple
reflections to simple reflections. This hypothesis is only needed to turn a reduction into a path;
the other direction is `MonoidHom.HasReductionPath.twistedReduces`. -/
theorem _root_.CoxeterSystem.hasReductionPath_zero_iff_twistedReduces
    (hφ : ∀ i, ∃ j, φ (cs.simple i) = cs.simple j) :
    φ.HasReductionPath cs.length cs.simple 0 w x ↔ φ.TwistedReduces cs.length cs.simple w x := by
  refine ⟨MonoidHom.HasReductionPath.twistedReduces, fun h ↦ ?_⟩
  rw [MonoidHom.twistedReduces_iff_reflTransGen] at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl _
  | @head w _ hstep _ ih =>
    obtain ⟨i, rfl, hle⟩ := MonoidHom.twistedReductionStep_iff.mp hstep
    -- Both factors of the conjugation change the length by one.
    have h₁ := cs.length_simple_mul w i
    have h₂ := cs.length_mul_simple (cs.simple i * w) (hφ i).choose
    rw [← (hφ i).choose_spec, ← cs.inv_simple i, map_inv, cs.inv_simple] at h₂
    obtain h | h := hle.eq_or_lt
    · exact .conj i h ih
    · exact .conj_of_lt i (by omega) (by omega) ih

/-- **Every reduction path occurs in reduction polynomials.** If there is a reduction path from `w`
to `x` with `n` steps `w ↦ s w`, and `x` has the reduction polynomials `g`, then `w` has reduction
polynomials of the form `X ^ n • g + p`. -/
theorem _root_.CoxeterSystem.exists_hasReductionPolynomials_add
    (hφ : ∀ i, ∃ j, φ (cs.simple i) = cs.simple j) {n : ℕ}
    (h : φ.HasReductionPath cs.length cs.simple n w x) {g : W →₀ ℕ[X]}
    (hg : cs.HasReductionPolynomials φ x g) :
    ∃ p, cs.HasReductionPolynomials φ w ((X ^ n : ℕ[X]) • g + p) := by
  have hinv (i : B) : (φ (cs.simple i))⁻¹ = φ (cs.simple i) := by rw [← map_inv, cs.inv_simple]
  induction h with
  | refl => exact ⟨0, by simpa using hg⟩
  | conj i hw _ ih =>
    rw [hinv] at hw ih
    exact (ih hg).imp fun _ ↦ .conj hw
  | mul i hw hw' _ ih =>
    rw [hinv] at hw'
    obtain ⟨p, hp⟩ := ih hg
    obtain ⟨q, hq⟩ := cs.exists_hasReductionPolynomials φ hφ _
    refine ⟨(X : ℕ[X]) • p + q, ?_⟩
    rw [← add_assoc, pow_succ', mul_smul, ← smul_add]
    exact .reduce hw hw' hp hq
  | conj_of_lt i hw hw' _ ih =>
    rw [hinv] at hw' ih
    obtain ⟨p, hp⟩ := ih hg
    obtain ⟨q, hq⟩ := cs.exists_hasReductionPolynomials φ hφ _
    refine ⟨(X : ℕ[X]) • q + p, ?_⟩
    rw [add_left_comm]
    exact .reduce hw hw' hq hp

/-! ### Recursions along simple conjugations -/

/-- **Properties satisfying the recursion for nonemptiness.** Let `P` be a property of the elements
of `W` that is invariant under length-preserving conjugations by simple reflections, and suppose
that `P w` holds exactly when `P (s w)` or `P (s w φ(s))` does whenever `s` and `φ(s)` successively
shorten `w`. Then `P w` holds exactly when `P x` holds for some `x` at which `w` has a nonzero
reduction polynomial. -/
theorem iff_exists_mem_support (h : cs.HasReductionPolynomials φ w f) {P : W → Prop}
    (hconj : ∀ i v, ℓ (cs.simple i * v * φ (cs.simple i)) = ℓ v →
      (P v ↔ P (cs.simple i * v * φ (cs.simple i))))
    (hreduce : ∀ i v, ℓ (cs.simple i * v) + 1 = ℓ v →
      ℓ (cs.simple i * v * φ (cs.simple i)) + 1 = ℓ (cs.simple i * v) →
      (P v ↔ P (cs.simple i * v) ∨ P (cs.simple i * v * φ (cs.simple i)))) :
    P w ↔ ∃ x ∈ f.support, P x := by
  simp only [Finsupp.mem_support_iff]
  induction h with
  | of_isTwistedTerminal => simp [Finsupp.single_apply_ne_zero]
  | conj hw _ ih => rw [hconj _ _ hw, ih]
  | reduce hw hw' _ _ ihf ihg =>
    simp only [hreduce _ _ hw hw', ihf, ihg, add_apply, smul_apply, smul_eq_mul, add_ne_zero,
      mul_ne_zero_iff, X_ne_zero, ne_eq, not_false_eq_true, true_and, or_and_right, exists_or]

/-- Some reduction polynomial of `w` is nonzero. -/
theorem support_nonempty (h : cs.HasReductionPolynomials φ w f) : f.support.Nonempty := by
  obtain ⟨x, hx, -⟩ :=
    (h.iff_exists_mem_support (P := fun _ ↦ True) (by simp) (by simp)).mp trivial
  exact ⟨x, hx⟩

/-- The form of `CoxeterSystem.HasReductionPolynomials.eq_sup_support` that is proved by induction:
it bounds the contribution of each monomial, and allows for a shift by `r`. -/
private theorem add_le_iff (h : cs.HasReductionPolynomials φ w f) {D : W → WithBot ℚ}
    (hconj : ∀ i v, ℓ (cs.simple i * v * φ (cs.simple i)) = ℓ v →
      D v = D (cs.simple i * v * φ (cs.simple i)))
    (hreduce : ∀ i v, ℓ (cs.simple i * v) + 1 = ℓ v →
      ℓ (cs.simple i * v * φ (cs.simple i)) + 1 = ℓ (cs.simple i * v) →
      D v = max (D (cs.simple i * v)) (D (cs.simple i * v * φ (cs.simple i))) + 1)
    (r : ℚ) (a : WithBot ℚ) :
    D w + r ≤ a ↔
      ∀ x n, (f x).coeff n ≠ 0 → D x + (((ℓ w : ℚ) - ℓ x + n) / 2 + r : ℚ) ≤ a := by
  induction h generalizing r with
  | @of_isTwistedTerminal w _ =>
    refine ⟨fun h x n hn ↦ ?_, fun h ↦ by simpa using h w 0 (by simp)⟩
    obtain ⟨rfl, -⟩ := Finsupp.single_apply_ne_zero.mp (ne_zero_of_coeff_ne_zero hn)
    obtain rfl : n = 0 := by simpa [coeff_one] using hn
    simpa using h
  | conj hw _ ih => rw [hconj _ _ hw, ih, hw]
  | @reduce w i f g hw hw' _ _ ihf ihg =>
    have h₁ : (ℓ (cs.simple i * w) : ℚ) = ℓ w - 1 := by
      rw [← hw]; push_cast; ring
    have h₂ : (ℓ (cs.simple i * w * φ (cs.simple i)) : ℚ) = ℓ w - 2 := by
      rw [← hw, ← hw']; push_cast; ring
    have hadd (d : WithBot ℚ) : d + 1 + r = d + ((1 + r : ℚ) : WithBot ℚ) := by
      rw [WithBot.coe_add, WithBot.coe_one, add_assoc]
    rw [hreduce _ _ hw hw', hadd, ← max_add_add_right, max_le_iff, ihf, ihg, h₁, h₂]
    simp only [add_apply, smul_apply, smul_eq_mul, coeff_add, add_ne_zero, or_imp, forall_and]
    refine and_congr (forall_congr' fun x ↦ ?_) ?_
    · refine Iff.trans ?_ Nat.and_forall_add_one
      simp only [coeff_X_mul, coeff_X_mul_zero, ne_eq, not_true_eq_false, false_imp_iff, true_and]
      refine forall₂_congr fun n _ ↦ ?_
      rw [show ((ℓ w : ℚ) - ℓ x + (n + 1 : ℕ)) / 2 + r = ((ℓ w : ℚ) - 1 - ℓ x + n) / 2 + (1 + r) by
        push_cast; ring]
    · refine forall₃_congr fun x n _ ↦ ?_
      rw [show ((ℓ w : ℚ) - 2 - ℓ x + n) / 2 + (1 + r) = ((ℓ w : ℚ) - ℓ x + n) / 2 + r by ring]

/-- **Functions satisfying the recursion for dimensions.** Let `D` be a function on `W` with values
in `ℚ ∪ {-∞}` that is invariant under length-preserving conjugations by simple reflections, and
suppose that `D w = max (D (s w)) (D (s w φ(s))) + 1` whenever `s` and `φ(s)` successively shorten
`w`. Then `D w` is the maximum of `D x + (ℓ(w) - ℓ(x) + deg f_x) / 2` over the elements `x` at which
the reduction polynomial `f_x` of `w` is nonzero. -/
theorem eq_sup_support (h : cs.HasReductionPolynomials φ w f) {D : W → WithBot ℚ}
    (hconj : ∀ i v, ℓ (cs.simple i * v * φ (cs.simple i)) = ℓ v →
      D v = D (cs.simple i * v * φ (cs.simple i)))
    (hreduce : ∀ i v, ℓ (cs.simple i * v) + 1 = ℓ v →
      ℓ (cs.simple i * v * φ (cs.simple i)) + 1 = ℓ (cs.simple i * v) →
      D v = max (D (cs.simple i * v)) (D (cs.simple i * v * φ (cs.simple i))) + 1) :
    D w = f.support.sup fun x ↦ D x + (((ℓ w : ℚ) - ℓ x + (f x).natDegree) / 2 : ℚ) := by
  refine eq_of_forall_ge_iff fun a ↦ ?_
  have key := h.add_le_iff hconj hreduce 0 a
  simp only [WithBot.coe_zero, add_zero] at key
  rw [key, Finset.sup_le_iff]
  refine forall_congr' fun x ↦ ⟨fun h hx ↦ h _ ?_, fun h n hn ↦ ?_⟩
  · simpa using hx
  · have hx : x ∈ f.support := by
      rw [Finsupp.mem_support_iff]
      rintro h0
      simp [h0] at hn
    refine le_trans ?_ (h hx)
    gcongr
    exact Polynomial.le_natDegree_of_ne_zero hn

/-- **The dimension formula in terms of reduction polynomials.** Suppose in addition to the
hypotheses of `CoxeterSystem.HasReductionPolynomials.eq_sup_support` that for terminal `v` the value
`D v` is `ℓ(v) - c` if `v` lies in the set `S`, and `-∞` otherwise. Then `D w` is the maximum of
`(ℓ(w) + ℓ(x) + deg f_x) / 2 - c` over the elements `x` of `S` at which the reduction polynomial
`f_x` of `w` is nonzero.

He's formula for the dimension of the affine Deligne–Lusztig variety `X_w(b)` has this shape, with
`S` the set of elements whose `σ`-conjugacy class maps to that of `b`, and `c = ⟨ν_b, 2ρ⟩`. -/
theorem eq_sup_filter_support (h : cs.HasReductionPolynomials φ w f) {D : W → WithBot ℚ}
    {S : Set W} [DecidablePred (· ∈ S)] {c : ℚ}
    (hS : ∀ v, φ.IsTwistedTerminal cs.length cs.simple v →
      D v = if v ∈ S then (((ℓ v : ℚ) - c : ℚ) : WithBot ℚ) else ⊥)
    (hconj : ∀ i v, ℓ (cs.simple i * v * φ (cs.simple i)) = ℓ v →
      D v = D (cs.simple i * v * φ (cs.simple i)))
    (hreduce : ∀ i v, ℓ (cs.simple i * v) + 1 = ℓ v →
      ℓ (cs.simple i * v * φ (cs.simple i)) + 1 = ℓ (cs.simple i * v) →
      D v = max (D (cs.simple i * v)) (D (cs.simple i * v * φ (cs.simple i))) + 1) :
    D w = (f.support.filter (· ∈ S)).sup fun x ↦
      ((((ℓ w : ℚ) + ℓ x + (f x).natDegree) / 2 - c : ℚ) : WithBot ℚ) := by
  rw [h.eq_sup_support hconj hreduce]
  trans f.support.sup fun x ↦ if x ∈ S then
    ((((ℓ w : ℚ) + ℓ x + (f x).natDegree) / 2 - c : ℚ) : WithBot ℚ) else ⊥
  · refine Finset.sup_congr rfl fun x hx ↦ ?_
    rw [hS x (h.isTwistedTerminal hx)]
    split_ifs
    · rw [← WithBot.coe_add]
      congr 1
      ring
    · rfl
  · rw [Finset.sup_ite, Finset.sup_bot, sup_bot_eq]

end HasReductionPolynomials

/-! ### An example of rank two -/

variable (cs) in
/-- An element of length at most two is terminal for ordinary conjugation, by any family `s` of
elements: the parity of the length is a class function, and only `1` is conjugate to `1`. -/
theorem isTwistedTerminal_id_of_length_le_two {κ : Type*} (s : κ → W) {w : W} (hl : ℓ w ≤ 2) :
    (MonoidHom.id W).IsTwistedTerminal cs.length s w := by
  refine MonoidHom.isTwistedTerminal_of_forall_length_le fun x ↦ ?_
  have hx : ℓ (x * w * x⁻¹) = 0 ↔ ℓ w = 0 := by simp [cs.length_eq_zero_iff]
  have h₁ := cs.length_mul_mod_two (x * w) x⁻¹
  have h₂ := cs.length_mul_mod_two x w
  rw [cs.length_inv] at h₁
  rw [MonoidHom.id_apply]
  omega

/-- **The reduction polynomials of `s t s` for ordinary conjugation.** If the product `s t s` of
simple reflections is reduced, then it has the reduction polynomials `X` at `t s` and `1` at `t`. In
the Hecke algebra this is the relation `T_s T_t T_s ≡ z T_{t s} + T_t` modulo commutators. -/
theorem hasReductionPolynomials_simple_mul_simple_mul_simple {i j : B}
    (h : ℓ (cs.simple i * cs.simple j * cs.simple i) = 3) :
    cs.HasReductionPolynomials (MonoidHom.id W) (cs.simple i * cs.simple j * cs.simple i)
      (Finsupp.single (cs.simple j * cs.simple i) X + Finsupp.single (cs.simple j) 1) := by
  have h₁ : cs.simple i * (cs.simple i * cs.simple j * cs.simple i) =
      cs.simple j * cs.simple i := by
    rw [mul_assoc, cs.simple_mul_simple_cancel_left]
  have h₂ : cs.simple j * cs.simple i * cs.simple i = cs.simple j :=
    cs.simple_mul_simple_cancel_right i
  have hj := cs.length_simple j
  have hji : ℓ (cs.simple j * cs.simple i) = 2 := by
    have h₃ := cs.length_simple_mul (cs.simple j * cs.simple i) i
    have h₄ := cs.length_mul_simple (cs.simple j) i
    rw [← mul_assoc, h] at h₃
    omega
  have key := HasReductionPolynomials.reduce (cs := cs) (φ := MonoidHom.id W) (i := i)
    (w := cs.simple i * cs.simple j * cs.simple i)
    (f := Finsupp.single (cs.simple j * cs.simple i) 1)
    (g := Finsupp.single (cs.simple j) 1) (by rw [h₁, h, hji])
    (by rw [h₁, MonoidHom.id_apply, h₂, hj, hji])
    (by
      rw [h₁]
      exact .of_isTwistedTerminal (cs.isTwistedTerminal_id_of_length_le_two _ hji.le))
    (by
      rw [h₁, MonoidHom.id_apply, h₂]
      exact .of_isTwistedTerminal (cs.isTwistedTerminal_id_of_length_le_two _ (by omega)))
  simpa using key

end CoxeterSystem
