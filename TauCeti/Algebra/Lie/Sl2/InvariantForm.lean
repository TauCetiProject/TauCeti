/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.Standard
public import Mathlib.Algebra.Lie.InvariantForm
import TauCeti.Algebra.Regular.NatCast
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Invariant forms on the standard rank-one modules

An invariant bilinear form on `TauCeti.Sl2Std K n` has reflection sign `(-1)^n` when
`(n.factorial : K)` is regular. The result includes the zero form and degree zero and is stated
over an arbitrary commutative ring, without a field or algebraic-closure assumption.

`LinearMap.BilinForm.descFactorial_mul_apply_sl2StdBasis_rev_of_lieInvariant` states
`n.descFactorial i * B(vᵢ, vₙ₋ᵢ) = (-1)^i * i! * B(v₀, vₙ)`.
`LinearMap.BilinForm.factorial_mul_apply_sl2StdBasis_rev_of_lieInvariant` gives the corresponding
identity with `n!` on the left. Both hold without regularity hypotheses, including when factorials
vanish.
Under factorial regularity, the form vanishes away from the antidiagonal and satisfies
`LinearMap.BilinForm.flip_eq_neg_one_pow_smul_of_lieInvariant_sl2Std`.
Degree one includes characteristic two.

The regularity hypothesis cannot be omitted in general: in characteristic three, the degree-five
module has a nonzero symmetric invariant form, which fails the negative reflection sign.

The second part constructs the invariant form. `TauCeti.Sl2Std.invariantForm` pairs `vᵢ` with
`vₙ₋ᵢ` by `(-1)^i * i! * (n - i)!`, an integral normalisation defined over every commutative ring.

* `TauCeti.Sl2Std.lieInvariant_invariantForm`: it is `sl₂`-invariant.
* `TauCeti.Sl2Std.flip_invariantForm`: swapping its arguments multiplies it by `(-1)^n`, so it is
  symmetric in even degree (`TauCeti.Sl2Std.isSymm_invariantForm`) and alternating in odd degree
  (`TauCeti.Sl2Std.isAlt_invariantForm`), the latter also in characteristic two.
* `TauCeti.Sl2Std.nondegenerate_invariantForm`: it is nondegenerate when `n!` is regular.
* `TauCeti.Sl2Std.invariantForm_lower_pow_basis_zero`: on the `f`-string `wⱼ = fʲ v₀` it takes the
  value `(-1)^j * (n!)^2` at `(wⱼ, wₙ₋ⱼ)`, so over a field of characteristic zero it is `(n!)^2`
  times the form with `β(wⱼ, wₙ₋ⱼ) = (-1)^j`.
* `TauCeti.Sl2Std.factorial_smul_eq_smul_invariantForm_of_lieInvariant`: when `n!` is regular,
  every invariant form `B` satisfies `n! • B = B(v₀, vₙ) • invariantForm`. This is weaker than
  being a multiple: over `ℤ` in degree three the invariant form with antidiagonal entries
  `(3, -1, 1, -3)` is not an integer multiple of `invariantForm`.
* `TauCeti.Sl2Std.exists_eq_smul_invariantForm_of_lieInvariant`: when `n!` is a unit, every
  invariant form is a scalar multiple of it. Both proofs read off the entries above, with no
  irreducibility or algebraic-closure hypothesis.

## References

* P. Etingof, *Lie Groups and Lie Algebras*, Proposition 32.14: the rank-one sign in the
  principal-`sl₂` proof of the invariant-form symmetry criterion.
* A. Kirillov Jr., *Introduction to Lie Groups and Lie Algebras*, lecture notes, Stony Brook,
  <https://www.math.stonybrook.edu/~kirillov/mat552/liegroups.pdf>, Theorem 5.6, equation (5.4),
  p. 61: the action of `sl₂` on the `f`-string of a highest weight vector, used for the
  normalisation of the form.
-/

public section

open LieAlgebra TauCeti TauCeti.Sl2Std

namespace LinearMap.BilinForm

variable {K : Type*} [CommRing K] {n : ℕ}
  (B : LinearMap.BilinForm K (Sl2Std K n))
  (hB : B.lieInvariant (SpecialLinear.sl (Fin 2) K))

include hB

/-- For an invariant form, `n.descFactorial i * B(vᵢ, vₙ₋ᵢ) = (-1)^i * i! * B(v₀, vₙ)`
over every commutative ring, without a characteristic or scalar-regularity hypothesis. -/
theorem descFactorial_mul_apply_sl2StdBasis_rev_of_lieInvariant (i : Fin (n + 1)) :
    (n.descFactorial (i : ℕ) : K) * B (basis K n i) (basis K n i.rev) =
      (-1 : K) ^ (i : ℕ) * ((i : ℕ).factorial : K) *
        B (basis K n 0) (basis K n (Fin.last n)) := by
  have hadj : LinearMap.IsAdjointPair B B (lower K n)
      (-(lower K n) : Module.End K (Sl2Std K n)) := by
    intro v w
    simpa only [lie_slFinTwoBasis_one, LinearMap.neg_apply, map_neg] using
      hB (slFinTwoBasis K 1) v w
  have hleft : (lower K n ^ (i : ℕ)) (basis K n 0) =
      (n.descFactorial (i : ℕ) : K) • basis K n i := by
    simpa only [Finset.prod_range_natCast_sub, ← Nat.descFactorial_eq_prod_range] using
      (lower_pow_basis_zero (K := K) i)
  have h := hadj.pow (i : ℕ) (basis K n 0) (basis K n i.rev)
  rw [hleft, ← neg_one_smul K (lower K n), smul_pow] at h
  simpa only [LinearMap.smul_apply, lower_pow_basis_rev,
    map_smul, smul_eq_mul, mul_assoc] using h

/-- This computes `n!` times each antidiagonal entry of any invariant form.
The identity remains valid when the factorial vanishes or is a zero divisor. -/
theorem factorial_mul_apply_sl2StdBasis_rev_of_lieInvariant (i : Fin (n + 1)) :
    (n.factorial : K) * B (basis K n i) (basis K n i.rev) =
      (-1 : K) ^ (i : ℕ) * ((i : ℕ).factorial : K) * ((n - (i : ℕ)).factorial : K) *
        B (basis K n 0) (basis K n (Fin.last n)) := by
  have h := descFactorial_mul_apply_sl2StdBasis_rev_of_lieInvariant B hB i
  have hfac := congrArg (fun a : ℕ ↦ (a : K))
    (Nat.factorial_mul_descFactorial (Nat.le_of_lt_succ i.isLt))
  simp only [Nat.cast_mul] at hfac
  linear_combination ((n - (i : ℕ)).factorial : K) * h -
    B (basis K n i) (basis K n i.rev) * hfac

/-- An invariant form vanishes at an entry whose Cartan eigenvalue sum is regular. -/
@[simp]
theorem apply_sl2StdBasis_eq_zero_of_lieInvariant_of_isRegular (i j : Fin (n + 1))
    (hreg : IsRegular ((2 : K) * ((n : K) - (i : ℕ) - (j : ℕ)))) :
    B (basis K n i) (basis K n j) = 0 := by
  have h := hB (slFinTwoBasis K 2) (basis K n i) (basis K n j)
  simp only [lie_slFinTwoBasis_two, diag_basis, map_smul, LinearMap.smul_apply,
    smul_eq_mul] at h
  apply hreg.left
  simp only [mul_zero]
  linear_combination h

omit hB in
/-- In degree one the two diagonal entries vanish, including in characteristic two. -/
private theorem apply_sl2StdBasis_one_eq_zero_of_lieInvariant
    (B : LinearMap.BilinForm K (Sl2Std K 1))
    (hB : B.lieInvariant (SpecialLinear.sl (Fin 2) K))
    (i j : Fin 2) (hij : (i : ℕ) + (j : ℕ) ≠ 1) :
    B (basis K 1 i) (basis K 1 j) = 0 := by
  have hr : raise K 1 (basis K 1 (Fin.last 1)) = basis K 1 0 := by
    simpa [basisVector_eq_basis] using
      (raise_basisVector (K := K) (n := 1) (i := 1) (by decide))
  have hl : lower K 1 (basis K 1 0) = basis K 1 (Fin.last 1) := by
    simpa [basisVector_eq_basis] using
      (lower_basisVector (K := K) (n := 1) (i := 0))
  have he := hB (slFinTwoBasis K 0) (basis K 1 (Fin.last 1)) (basis K 1 0)
  have hf := hB (slFinTwoBasis K 1) (basis K 1 0) (basis K 1 (Fin.last 1))
  have he0 : B (basis K 1 0) (basis K 1 0) = 0 := by
    simpa only [lie_slFinTwoBasis_zero, hr, raise_basis_zero, map_zero, neg_zero] using he
  have hf1 : B (basis K 1 (Fin.last 1)) (basis K 1 (Fin.last 1)) = 0 := by
    simpa only [lie_slFinTwoBasis_one, hl, lower_basis_last, map_zero, neg_zero] using hf
  fin_cases i <;> fin_cases j
  · have hindex : (⟨0, by decide⟩ : Fin 2) = 0 := by apply Fin.ext; simp
    rw [hindex]
    exact he0
  · exact (hij rfl).elim
  · exact (hij rfl).elim
  · have hindex : (⟨1, by decide⟩ : Fin 2) = Fin.last 1 := by apply Fin.ext; simp
    rw [hindex]
    exact hf1

/-- Away from the antidiagonal, an invariant form vanishes when the factorial is regular. -/
@[simp]
theorem apply_sl2StdBasis_eq_zero_of_lieInvariant (hreg : IsRegular (n.factorial : K))
    (i j : Fin (n + 1)) (hij : (i : ℕ) + (j : ℕ) ≠ n) :
    B (basis K n i) (basis K n j) = 0 := by
  rcases Nat.lt_or_ge n 2 with hsmall | hlarge
  · interval_cases n
    · omega
    · exact apply_sl2StdBasis_one_eq_zero_of_lieInvariant B hB i j hij
  · apply apply_sl2StdBasis_eq_zero_of_lieInvariant_of_isRegular B hB i j
    have htwo : IsRegular (2 : K) :=
      isRegular_natCast_of_dvd (Nat.dvd_factorial (by decide) hlarge) hreg
    -- The sum of the two truncated differences is the natural absolute index gap.
    let gap := n - ((i : ℕ) + (j : ℕ)) + ((i : ℕ) + (j : ℕ) - n)
    have hd : IsRegular (gap : K) :=
      isRegular_natCast_of_dvd (Nat.dvd_factorial (by dsimp [gap]; omega)
        (by dsimp [gap]; omega)) hreg
    by_cases hsum : (i : ℕ) + (j : ℕ) ≤ n
    · have hgap : gap = n - ((i : ℕ) + (j : ℕ)) := by dsimp [gap]; omega
      rw [hgap] at hd
      simpa only [Nat.cast_sub hsum, Nat.cast_add, sub_add_eq_sub_sub] using htwo.mul hd
    · have hgap : gap = (i : ℕ) + (j : ℕ) - n := by dsimp [gap]; omega
      rw [hgap] at hd
      have hneg : IsRegular (-((((i : ℕ) + (j : ℕ) - n) : ℕ) : K)) :=
        IsRegular.of_mul_right (a := (-1 : K)) (by simpa only [neg_one_mul, neg_neg] using hd)
      convert htwo.mul hneg using 1
      congr 1
      rw [Nat.cast_sub (by omega : n ≤ (i : ℕ) + (j : ℕ)), Nat.cast_add]
      ring

/-- An invariant bilinear form on `V(n)` has reflection sign `(-1)^n` under regularity of `n!`.
The zero form and degree zero are included, without field or algebraic-closure hypotheses. -/
theorem flip_eq_neg_one_pow_smul_of_lieInvariant_sl2Std (hreg : IsRegular (n.factorial : K)) :
    B.flip = (-1 : K) ^ n • B := by
  apply ext_basis (b := basis K n)
  intro i j
  simp only [LinearMap.BilinForm.flip_apply, LinearMap.smul_apply, smul_eq_mul]
  by_cases hij : j = i.rev
  · subst j
    apply hreg.left
    have hi := factorial_mul_apply_sl2StdBasis_rev_of_lieInvariant B hB i
    have hr := factorial_mul_apply_sl2StdBasis_rev_of_lieInvariant B hB i.rev
    have hival : (i : ℕ) ≤ n := Nat.le_of_lt_succ i.isLt
    simp only [Fin.rev_rev, Fin.val_rev, Nat.add_sub_add_right,
      Nat.sub_sub_self hival] at hr
    have hsign : (-1 : K) ^ n * (-1 : K) ^ (i : ℕ) = (-1 : K) ^ (n - (i : ℕ)) := by
      have hexp : n + (i : ℕ) = (n - (i : ℕ)) + 2 * (i : ℕ) := by omega
      rw [← pow_add, hexp, pow_add, pow_mul]
      simp
    calc
      (n.factorial : K) * B (basis K n i.rev) (basis K n i) =
          (-1 : K) ^ (n - (i : ℕ)) * ((n - (i : ℕ)).factorial : K) *
            ((i : ℕ).factorial : K) * B (basis K n 0) (basis K n (Fin.last n)) := hr
      _ = (-1 : K) ^ n * ((-1 : K) ^ (i : ℕ) * ((i : ℕ).factorial : K) *
          ((n - (i : ℕ)).factorial : K) * B (basis K n 0) (basis K n (Fin.last n))) := by
        rw [← hsign]
        ring
      _ = (-1 : K) ^ n * ((n.factorial : K) * B (basis K n i) (basis K n i.rev)) := by rw [hi]
      _ = (n.factorial : K) * ((-1 : K) ^ n * B (basis K n i) (basis K n i.rev)) := by ring
  · have hoff : (i : ℕ) + (j : ℕ) ≠ n := by
      intro h
      apply hij
      apply Fin.ext
      have := i.add_rev_cast
      omega
    rw [apply_sl2StdBasis_eq_zero_of_lieInvariant B hB hreg i j hoff,
      apply_sl2StdBasis_eq_zero_of_lieInvariant B hB hreg j i (by omega), mul_zero]

end LinearMap.BilinForm

/-! ### The explicit invariant form

The form `TauCeti.Sl2Std.invariantForm` pairs `vᵢ` with `vₙ₋ᵢ` by `(-1)^i * i! * (n - i)!` and is
zero elsewhere. All of its entries are integers, so it is defined over every commutative ring. -/

namespace TauCeti.Sl2Std

variable (K : Type*) [CommRing K] (n : ℕ)

/-- **The explicit invariant form** `βₙ` on `V(n)`: in the coordinate basis it pairs `vᵢ` with
`vₙ₋ᵢ` by `(-1)^i * i! * (n - i)!` and vanishes off the antidiagonal.

In the basis `wⱼ = fʲ v₀` of the `f`-string of the highest weight vector it takes the value
`(-1)^j * (n!)^2` at `(wⱼ, wₙ₋ⱼ)` (`TauCeti.Sl2Std.invariantForm_lower_pow_basis_zero`), so when
`n!` is invertible it is `(n!)^2` times the form normalised by `β(wⱼ, wₙ₋ⱼ) = (-1)^j`. The integral
normalisation chosen here makes sense over every commutative ring. -/
noncomputable def invariantForm : LinearMap.BilinForm K (Sl2Std K n) :=
  LinearMap.mk₂ K
    (fun v w ↦ ∑ i : Fin (n + 1), (-1 : K) ^ (i : ℕ) * ((i : ℕ).factorial : K) *
      ((n - (i : ℕ)).factorial : K) * v i * w i.rev)
    (fun v₁ v₂ w ↦ by
      simp only [add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c v w ↦ by
      simp only [smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun v w₁ w₂ ↦ by
      simp only [add_apply, mul_add, Finset.sum_add_distrib])
    (fun c v w ↦ by
      simp only [smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

variable {K n}

/-- The explicit invariant form in coordinates. -/
theorem invariantForm_apply (v w : Sl2Std K n) :
    invariantForm K n v w = ∑ i : Fin (n + 1), (-1 : K) ^ (i : ℕ) *
      ((i : ℕ).factorial : K) * ((n - (i : ℕ)).factorial : K) * v i * w i.rev :=
  (rfl)

/-- The explicit invariant form on two vectors of the coordinate basis indexed by `ℕ`: it pairs
`vₐ` with `v_b` by `(-1)^a * a! * (n - a)!` when `a + b = n`, and vanishes otherwise. -/
@[simp]
theorem invariantForm_basisVector (a b : ℕ) :
    invariantForm K n (basisVector K n a) (basisVector K n b) =
      if a + b = n then (-1 : K) ^ a * (a.factorial : K) * ((n - a).factorial : K) else 0 := by
  rw [invariantForm_apply]
  by_cases ha : a < n + 1
  · rw [Finset.sum_eq_single ⟨a, ha⟩]
    · have hrev : ((Fin.rev ⟨a, ha⟩ : Fin (n + 1)) : ℕ) = b ↔ a + b = n := by
        rw [Fin.val_rev, Fin.val_mk]; omega
      simp only [basisVector_apply, ↓reduceIte, mul_one, hrev]
      split_ifs <;> simp
    · intro k _ hk
      have hka : (k : ℕ) ≠ a := fun h ↦ hk (Fin.ext h)
      simp [basisVector_apply, hka]
    · simp
  · rw [basisVector_eq_zero (by omega)]
    split_ifs with hab
    · omega
    · simp

/-- The explicit invariant form on two vectors of the coordinate basis. -/
@[simp]
theorem invariantForm_basis (i j : Fin (n + 1)) :
    invariantForm K n (basis K n i) (basis K n j) =
      if (i : ℕ) + (j : ℕ) = n then
        (-1 : K) ^ (i : ℕ) * ((i : ℕ).factorial : K) * ((n - (i : ℕ)).factorial : K)
      else 0 := by
  rw [← basisVector_eq_basis i.isLt, ← basisVector_eq_basis j.isLt]
  exact invariantForm_basisVector _ _

/-- Two bilinear forms on `V(n)` agree once they agree on all pairs of coordinate basis vectors
indexed by `ℕ` inside the weight string. -/
private theorem bilinForm_ext_basisVector {B B' : LinearMap.BilinForm K (Sl2Std K n)}
    (h : ∀ a b, a ≤ n → b ≤ n →
      B (basisVector K n a) (basisVector K n b) = B' (basisVector K n a) (basisVector K n b)) :
    B = B' := by
  refine LinearMap.BilinForm.ext_basis (basis K n) fun i j ↦ ?_
  rw [← basisVector_eq_basis i.isLt, ← basisVector_eq_basis j.isLt]
  exact h _ _ (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)

/-- An endomorphism `T` of `V(n)` is skew for a bilinear form once `B(T vₐ, v_b) = -B(vₐ, T v_b)`
on the coordinate basis. -/
private theorem apply_apply_eq_neg_of_basisVector {B : LinearMap.BilinForm K (Sl2Std K n)}
    {T : Module.End K (Sl2Std K n)}
    (h : ∀ a b, a ≤ n → b ≤ n →
      B (T (basisVector K n a)) (basisVector K n b) =
        -B (basisVector K n a) (T (basisVector K n b)))
    (v w : Sl2Std K n) : B (T v) w = -B v (T w) := by
  have key : B.comp T LinearMap.id = -(B.comp LinearMap.id T) :=
    bilinForm_ext_basisVector fun a b ha hb ↦ by
      simpa only [LinearMap.BilinForm.comp_apply, LinearMap.id_apply, LinearMap.neg_apply]
        using h a b ha hb
  simpa only [LinearMap.BilinForm.comp_apply, LinearMap.id_apply, LinearMap.neg_apply] using
    DFunLike.congr_fun (DFunLike.congr_fun key v) w

/-- The raising operator is skew for the explicit invariant form. -/
theorem invariantForm_raise_apply (v w : Sl2Std K n) :
    invariantForm K n (raise K n v) w = -invariantForm K n v (raise K n w) := by
  refine apply_apply_eq_neg_of_basisVector (fun a b ha hb ↦ ?_) v w
  rw [raise_basisVector ha, raise_basisVector hb]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, invariantForm_basisVector]
  by_cases hab : a + b = n + 1 ∧ 0 < a ∧ 0 < b
  · obtain ⟨hab, ha0, hb0⟩ := hab
    obtain ⟨a, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    obtain rfl : n = a + b + 1 := by omega
    simp only [Nat.add_sub_cancel, show a + (b + 1) = a + b + 1 by omega,
      show a + 1 + b = a + b + 1 by omega, ↓reduceIte,
      show a + b + 1 - a = b + 1 by omega, show a + b + 1 - (a + 1) = b by omega,
      Nat.factorial_succ]
    push_cast
    ring
  · -- Off the shifted antidiagonal each side vanishes, either by its `if` or by a zero
    -- coefficient `a = 0` or `b = 0`.
    have hl : (a : K) * (if a - 1 + b = n then (-1 : K) ^ (a - 1) * ((a - 1).factorial : K) *
        ((n - (a - 1)).factorial : K) else 0) = 0 := by
      split_ifs with h
      · obtain rfl : a = 0 := by omega
        simp
      · simp
    have hr : (b : K) * (if a + (b - 1) = n then
        (-1 : K) ^ a * (a.factorial : K) * ((n - a).factorial : K) else 0) = 0 := by
      split_ifs with h
      · obtain rfl : b = 0 := by omega
        simp
      · simp
    rw [hl, hr, neg_zero]

/-- The lowering operator is skew for the explicit invariant form. -/
theorem invariantForm_lower_apply (v w : Sl2Std K n) :
    invariantForm K n (lower K n v) w = -invariantForm K n v (lower K n w) := by
  refine apply_apply_eq_neg_of_basisVector (fun a b ha hb ↦ ?_) v w
  rw [lower_basisVector, lower_basisVector]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, invariantForm_basisVector]
  split_ifs with h₁ h₂ h₂
  · obtain rfl : n = a + b + 1 := by omega
    simp only [show a + b + 1 - (a + 1) = b by omega, show a + b + 1 - a = b + 1 by omega,
      Nat.factorial_succ]
    push_cast
    ring
  · omega
  · omega
  · simp

/-- The Cartan operator is skew for the explicit invariant form. -/
theorem invariantForm_diag_apply (v w : Sl2Std K n) :
    invariantForm K n (diag K n v) w = -invariantForm K n v (diag K n w) := by
  refine apply_apply_eq_neg_of_basisVector (fun a b _ _ ↦ ?_) v w
  rw [diag_basisVector, diag_basisVector]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, invariantForm_basisVector]
  split_ifs with hab
  · obtain rfl := hab
    push_cast
    ring
  · simp

/-- **The explicit form is `sl₂`-invariant**, over every commutative ring. -/
theorem lieInvariant_invariantForm :
    (invariantForm K n).lieInvariant (SpecialLinear.sl (Fin 2) K) := by
  intro x v w
  simp only [lie_eq_rep_apply]
  have hx := (slFinTwoBasis K).mem_span x
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    rw [rep_apply_basis]
    fin_cases k
    · exact invariantForm_raise_apply v w
    · exact invariantForm_lower_apply v w
    · exact invariantForm_diag_apply v w
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy, neg_add]
  | smul c x _ hx =>
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hx, mul_neg]

/-- **Reflection sign of the explicit form**: swapping the arguments multiplies it by `(-1)^n`,
over every commutative ring. -/
theorem flip_invariantForm :
    (invariantForm K n).flip = (-1 : K) ^ n • invariantForm K n := by
  refine bilinForm_ext_basisVector fun a b ha hb ↦ ?_
  simp only [LinearMap.BilinForm.flip_apply, LinearMap.smul_apply, smul_eq_mul,
    invariantForm_basisVector]
  split_ifs with h₁ h₂ h₂
  · obtain rfl : n = a + b := by omega
    simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, pow_add]
    have ha2 : (-1 : K) ^ a * (-1 : K) ^ a = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
    linear_combination (-(a.factorial : K) * (b.factorial : K) * (-1 : K) ^ b) * ha2
  · omega
  · omega
  · rw [mul_zero]

/-- In even degree the explicit invariant form is symmetric. -/
theorem isSymm_invariantForm (hn : Even n) : (invariantForm K n).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_iff_flip]
  exact flip_invariantForm.trans (by rw [hn.neg_one_pow, one_smul])

/-- In odd degree the explicit invariant form is alternating, including in characteristic two:
no coordinate vector is paired with itself. -/
theorem isAlt_invariantForm (hn : Odd n) : (invariantForm K n).IsAlt := by
  intro v
  rw [invariantForm_apply]
  refine Finset.sum_involution (fun i _ ↦ i.rev) (fun i _ ↦ ?_) (fun i _ _ ↦ ?_)
    (fun _ _ ↦ Finset.mem_univ _) (fun i _ ↦ Fin.rev_rev i)
  · obtain ⟨a, ha⟩ : ∃ a, n = (i : ℕ) + a := ⟨n - i, by omega⟩
    have hrev : (i.rev : ℕ) = a := by rw [Fin.val_rev]; omega
    have hpar : (-1 : K) ^ a = -(-1 : K) ^ (i : ℕ) := by
      have h : (-1 : K) ^ n = -1 := hn.neg_one_pow
      rw [ha, pow_add] at h
      have hi2 : (-1 : K) ^ (i : ℕ) * (-1 : K) ^ (i : ℕ) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; simp
      linear_combination (-1 : K) ^ (i : ℕ) * h - (-1 : K) ^ a * hi2
    simp only [Fin.rev_rev, hrev, ha, Nat.add_sub_cancel_left, Nat.add_sub_cancel, hpar]
    ring
  · intro h
    have := congrArg Fin.val h
    rw [Fin.val_rev] at this
    obtain ⟨k, rfl⟩ := hn
    omega

/-- **The explicit invariant form is nondegenerate** when `n!` is regular, for instance over a
field of characteristic zero. -/
theorem nondegenerate_invariantForm (hreg : IsRegular (n.factorial : K)) :
    (invariantForm K n).Nondegenerate := by
  have hleft : ∀ v : Sl2Std K n, (∀ w, invariantForm K n v w = 0) → v = 0 := by
    intro v hv
    funext j
    have hj : (j : ℕ) ≤ n := Nat.le_of_lt_succ j.isLt
    have hcoef : IsRegular ((-1 : K) ^ (j : ℕ) * ((j : ℕ).factorial : K) *
        ((n - (j : ℕ)).factorial : K)) := by
      rw [mul_assoc, ← Nat.cast_mul]
      exact ((isUnit_neg_one (α := K)).pow _).isRegular.mul
        (isRegular_natCast_of_dvd (Nat.factorial_mul_factorial_dvd_factorial hj) hreg)
    have h := hv (basis K n j.rev)
    rw [invariantForm_apply, Finset.sum_eq_single j] at h
    · apply hcoef.left
      simpa only [basis_apply, ↓reduceIte, mul_one, mul_zero, zero_apply] using h
    · intro k _ hk
      have hkj : k.rev ≠ j.rev := fun h ↦ hk (Fin.rev_injective h)
      simp [basis_apply, hkj]
    · simp
  refine ⟨hleft, fun w hw ↦ hleft w fun v ↦ ?_⟩
  have h := DFunLike.congr_fun (DFunLike.congr_fun (flip_invariantForm (K := K) (n := n)) v) w
  simpa only [LinearMap.BilinForm.flip_apply, LinearMap.smul_apply, smul_eq_mul, hw v,
    mul_zero] using h

/-- **Normalisation along the `f`-string.** On the vectors `fʲ v₀` obtained by lowering the
highest weight vector, the explicit form takes the value `(-1)^j * (n!)^2` at `(fʲ v₀, fᵏ v₀)` with
`j + k = n`, and vanishes otherwise. -/
theorem invariantForm_lower_pow_basis_zero (j k : Fin (n + 1)) :
    invariantForm K n ((lower K n ^ (j : ℕ)) (basis K n 0)) ((lower K n ^ (k : ℕ)) (basis K n 0)) =
      if (j : ℕ) + (k : ℕ) = n then (-1 : K) ^ (j : ℕ) * (n.factorial : K) ^ 2 else 0 := by
  simp only [lower_pow_basis_zero, Finset.prod_range_natCast_sub, ←
    Nat.descFactorial_eq_prod_range, map_smul, LinearMap.smul_apply, smul_eq_mul,
    invariantForm_basis]
  split_ifs with hjk
  · have hj := congrArg (fun m : ℕ ↦ (m : K))
      (Nat.factorial_mul_descFactorial (Nat.le_of_lt_succ j.isLt))
    have hk := congrArg (fun m : ℕ ↦ (m : K))
      (Nat.factorial_mul_descFactorial (Nat.le_of_lt_succ k.isLt))
    have hkj : n - (k : ℕ) = (j : ℕ) := by omega
    simp only [Nat.cast_mul, hkj] at hj hk
    linear_combination ((-1 : K) ^ (j : ℕ) * ((n - (j : ℕ)).factorial : K) *
      (n.descFactorial (j : ℕ) : K)) * hk + ((-1 : K) ^ (j : ℕ) * (n.factorial : K)) * hj
  · simp

/-- **Uniqueness up to scale, over a ring.** When `n!` is regular, `n!` times any invariant form
on `V(n)` is the explicit invariant form scaled by the entry `B(v₀, vₙ)`. -/
theorem factorial_smul_eq_smul_invariantForm_of_lieInvariant
    {B : LinearMap.BilinForm K (Sl2Std K n)} (hB : B.lieInvariant (SpecialLinear.sl (Fin 2) K))
    (hreg : IsRegular (n.factorial : K)) :
    (n.factorial : K) • B = B (basis K n 0) (basis K n (Fin.last n)) • invariantForm K n := by
  refine LinearMap.BilinForm.ext_basis (basis K n) fun i j ↦ ?_
  simp only [LinearMap.smul_apply, smul_eq_mul, invariantForm_basis]
  split_ifs with hij
  · have hj : j = i.rev := Fin.ext (by rw [Fin.val_rev]; omega)
    subst hj
    rw [B.factorial_mul_apply_sl2StdBasis_rev_of_lieInvariant hB i]
    ring
  · rw [B.apply_sl2StdBasis_eq_zero_of_lieInvariant hB hreg i j hij, mul_zero, mul_zero]

/-- **Every invariant form on `V(n)` is a multiple of the explicit one** when `n!` is a unit, for
instance over a field of characteristic zero. No irreducibility or algebraic closure is used. -/
theorem exists_eq_smul_invariantForm_of_lieInvariant
    {B : LinearMap.BilinForm K (Sl2Std K n)} (hB : B.lieInvariant (SpecialLinear.sl (Fin 2) K))
    (hunit : IsUnit (n.factorial : K)) :
    ∃ c : K, B = c • invariantForm K n := by
  refine ⟨hunit.unit⁻¹ * B (basis K n 0) (basis K n (Fin.last n)), ?_⟩
  rw [mul_smul, ← factorial_smul_eq_smul_invariantForm_of_lieInvariant hB hunit.isRegular,
    smul_smul, IsUnit.val_inv_mul, one_smul]

end TauCeti.Sl2Std
