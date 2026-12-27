/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.AdicDigit
public import TauCeti.Algebra.Polynomial.Decomposition.Normal
public import TauCeti.Algebra.Polynomial.XPow.PowRoot

/-!
# The Kozen–Landau decomposition procedure

Let `f` be a polynomial over a commutative ring and let `r` be a natural number that is a unit in
the ring. The Kozen–Landau procedure looks for monic `g` and `h` with `f = g ∘ h`, `deg g = r` and
`h(0) = 0`. No factorization is involved: with `s = deg f / r`, the candidate for `h` is the
reflection in degree `s` of the `r`-th root of the reversal of `f` modulo `X ^ s`, obtained by
Newton iteration, and the candidate for `g` collects the constant coefficients of the digits of `f`
with respect to `h`. The answer is `some (g, h)` exactly when these candidates satisfy
`IsNormalDecomposition f r g h`, that is, when they have all the properties required above.

The definition `kozenLandau` specifies this procedure; it is noncomputable, and its final test is a
classical case distinction. That the answer is correct, and is `none` only if there is no such
decomposition, is the content of `kozenLandau_eq_some_iff` and `kozenLandau_eq_none_iff`.

## Main definitions

* `Polynomial.kozenLandau f r`: the pair `(g, h)` found by the procedure, or `none`.

## Main results

* `Polynomial.kozenLandau_eq_some_iff`: correctness of the procedure, for `r` a unit.
* `Polynomial.kozenLandau_eq_none_iff`: for `r` a unit, the procedure fails exactly when there is no
  normal decomposition with outer degree `r`.

## References

* D. Kozen and S. Landau, *Polynomial decomposition algorithms*, J. Symbolic Comput. 7 (1989),
  445–456.
* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press, 2013, Exercise 20.3 (iv) and Algorithm 20.4, pp. 581–582.
* B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>, commit `41d413c`), files
  `POLY/Composition/Decomposition.lean` and `POLY/Composition/PowerSeriesRoot.lean`, is a prior
  formalization of the procedure and its correctness. The proofs here are independent of it.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R] {f g h : R[X]} {r : ℕ}

open Classical in
/-- The **Kozen–Landau procedure**. With `s = deg f / r`, the candidate `h` is the reflection in
degree `s` of the Newton approximation of the `r`-th root of the reversal of `f` modulo `X ^ s`,
and the candidate `g` has as coefficients the constant coefficients of the first `r + 1` digits
of `f` with respect to `h`. The answer is `some (g, h)` if `f = g ∘ h` is a normal decomposition
with outer degree `r`, and `none` otherwise. -/
noncomputable def kozenLandau (f : R[X]) (r : ℕ) : Option (R[X] × R[X]) :=
  let s := f.natDegree / r
  let h := (powRootApprox f.reverse r (s - 1)).reflect s
  let g := ∑ i ∈ Finset.range (r + 1), C ((adicDigit h f i).coeff 0) * X ^ i
  if IsNormalDecomposition f r g h then some (g, h) else none

open Classical in
/-- The Kozen–Landau procedure, unfolded. This describes its answer also when `r` is not a unit. -/
theorem kozenLandau_def (f : R[X]) (r : ℕ) :
    kozenLandau f r =
      let s := f.natDegree / r
      let h := (powRootApprox f.reverse r (s - 1)).reflect s
      let g := ∑ i ∈ Finset.range (r + 1), C ((adicDigit h f i).coeff 0) * X ^ i
      if IsNormalDecomposition f r g h then some (g, h) else none :=
  (rfl)

/-- Every answer of the Kozen–Landau procedure is a normal decomposition, whether or not `r` is a
unit. -/
theorem isNormalDecomposition_of_kozenLandau_eq_some (H : kozenLandau f r = some (g, h)) :
    IsNormalDecomposition f r g h := by
  dsimp only [kozenLandau] at H
  split_ifs at H with hnormal
  simp only [Option.some.injEq, Prod.mk.injEq] at H
  rwa [H.1, H.2] at hnormal

/-- The inner polynomial of a normal decomposition is the reflection of the Newton approximation
of the `r`-th root of the reversal of `f`. -/
private theorem reflect_powRootApprox_reverse_eq [Nontrivial R] (hr : IsUnit (r : R))
    (H : IsNormalDecomposition f r g h) :
    (powRootApprox f.reverse r (f.natDegree / r - 1)).reflect (f.natDegree / r) = h := by
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hr
  have hs := H.natDegree_div_eq hr0
  have hpos : 0 < f.natDegree / r := hs ▸ H.natDegree_right_pos
  have hdvd := X_pow_dvd_powRootApprox_pow_sub hr
    (by rw [coeff_zero_reverse, H.monic.leadingCoeff]) (f.natDegree / r - 1)
  rw [Nat.sub_add_cancel hpos] at hdvd
  rw [(H.dvd_pow_sub_reverse_iff hr.mem_nonZeroDivisors
    ((natDegree_powRootApprox_le _ _ _).trans_lt (Nat.sub_lt hpos one_pos))
    (coeff_zero_powRootApprox _ _ _)).1 hdvd, hs, reverse, reflect_reflect]

/-- **Correctness of the Kozen–Landau procedure**: if `r` is a unit, the procedure returns `(g, h)`
exactly when `f = g ∘ h` with `g` and `h` monic, `deg g = r` and `h(0) = 0`. -/
theorem kozenLandau_eq_some_iff (hr : IsUnit (r : R)) :
    kozenLandau f r = some (g, h) ↔ IsNormalDecomposition f r g h := by
  refine ⟨isNormalDecomposition_of_kozenLandau_eq_some, fun H ↦ ?_⟩
  have key : (powRootApprox f.reverse r (f.natDegree / r - 1)).reflect (f.natDegree / r) = h ∧
      ∑ i ∈ Finset.range (r + 1), C ((adicDigit h f i).coeff 0) * X ^ i = g := by
    nontriviality R
    refine ⟨reflect_powRootApprox_reverse_eq hr H, ?_⟩
    simp only [H.adicDigit_eq, coeff_C_zero]
    rw [← H.natDegree_left, ← as_sum_range_C_mul_X_pow]
  simp only [kozenLandau, key.1, key.2, H, ite_true]

/-- If `r` is a unit, the Kozen–Landau procedure fails exactly when `f` has no normal decomposition
with outer degree `r`. -/
theorem kozenLandau_eq_none_iff (hr : IsUnit (r : R)) :
    kozenLandau f r = none ↔ ∀ g h : R[X], ¬IsNormalDecomposition f r g h := by
  simp only [Option.eq_none_iff_forall_ne_some, Prod.forall, ne_eq, kozenLandau_eq_some_iff hr]

end Polynomial
