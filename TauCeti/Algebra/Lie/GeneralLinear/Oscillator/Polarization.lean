/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.KHighest
public import TauCeti.Algebra.Lie.GeneralLinear.Oscillator.DualPair
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Fischer
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Polarisations of highest harmonic polynomials on the Fock module

On the Fock module `MvPolynomial (I × I') K` of the dual pair `(U(p, q), U(r, s))`
(`TauCeti/Algebra/Lie/GeneralLinear/Oscillator/DualPair.lean`), with signs `ε` on the rows and
`ε'` on the columns, a compact matrix unit `E a b` of the rows, `ε a = ε b`, acts as the difference
of two polarisations (`TauCeti.fockRowHom_single_apply_of_eq`):

`E a b P = ∑_{c even} z a c ∂ P / ∂ z b c - ∑_{c odd} z b c ∂ P / ∂ z a c + δ a b ν₀ a P`,

where `c` runs over the columns for which `z a c` is even, resp. odd, and `ν₀` is the weight of
the vacuum.

Let `P` be killed by the compact raising operators of the rows for an injective order `l`, and by
the Laplacians `TauCeti.fockColLower` of the columns. Over `K = ℝ` or `ℂ`, the Fischer pairing
(`MvPolynomial.fischerRe`) shows that the two polarisations of a raising operator are orthogonal,
so both vanish (`TauCeti.sum_X_mul_pderiv_eq_zero_of_lt`). On the diagonal, if `E a a` acts on `P`
by the weight of the vacuum plus `k ≥ 0`, then `P` does not depend on the odd variables of the row
`a` (`TauCeti.pderiv_eq_zero_of_not_isEvenPair`); for `k ≤ 0` the parities are exchanged
(`TauCeti.pderiv_eq_zero_of_isEvenPair`). This forces the variables of one row occurring in `P`
to have one parity, the first step towards the uniqueness of joint harmonics.

## Main results

* `TauCeti.fockRowHom_single_apply_of_eq`: the compact matrix units as polarisations.
* `TauCeti.fischerRe_polarizations`, `TauCeti.sum_fischerRe_polarizations_eq_zero`: the Fischer
  pairing of the two polarisations as a sum of pairings of second derivatives, and the vanishing
  of its sum over a block of rows for `P` killed by the Laplacians of the columns.
* `TauCeti.fischerRe_sum_X_mul_pderiv_eq_zero`: the two polarisations of a compact matrix unit
  are orthogonal.
* `TauCeti.sum_X_mul_pderiv_eq_zero_of_lt`: both polarisations of a compact raising operator
  vanish.
* `TauCeti.pderiv_eq_zero_of_not_isEvenPair`, `TauCeti.pderiv_eq_zero_of_isEvenPair`: the
  variables of a row have one parity.

## References

* R. Howe, *Transcending classical invariant theory*, J. Amer. Math. Soc. 2 (1989), 535--552.
* Ported from leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
  `src/Lib/DiscreteSeries/Theta/FockJointHarmonics.lean`:
  `New.DiscreteSeries.inner_polarization_eq_zero`,
  `New.DiscreteSeries.polarization_eq_zero_of_isCompactPrimitive` and
  `New.DiscreteSeries.polarization_self_eq_smul_of_isCompactPrimitive`, with
  `New.Fischer.oscRows_E_eq_polarization_sub` of `src/Lib/DiscreteSeries/Theta/FockDualPair.lean`.
  There the argument uses the Fischer inner product over `ℂ`; here its real part, over `ℝ` or
  `ℂ`.
-/

public section

namespace TauCeti

open MvPolynomial Finset Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I I' : Type*} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {ε : I → Bool} {ε' : I' → Bool}

/-- **Compact matrix units as polarisations.** For rows `a`, `b` of one sign, the matrix unit
`E a b` sends `P` to `∑ z a c ∂ P / ∂ z b c` over the columns `c` of the sign of `a`, minus
`∑ z b c ∂ P / ∂ z a c` over the other columns, plus, if `a = b`, the weight
`(#{c | ε a = ε' c} - #{c | ε a ≠ ε' c}) / 2` of the vacuum times `P`. -/
theorem fockRowHom_single_apply_of_eq {K : Type*} [Field K] [NeZero (2 : K)] {a b : I}
    (hab : ε a = ε b) (P : MvPolynomial (I × I') K) :
    fockRowHom K ε ε' (single a b 1) P =
      ∑ c with ε a = ε' c, X (a, c) * pderiv (b, c) P -
        ∑ c with ε a ≠ ε' c, X (b, c) * pderiv (a, c) P +
          (if a = b then ((#{c | ε a = ε' c} : K) - #{c | ε a ≠ ε' c}) / 2 else 0) • P := by
  have h_term (c : I') : oscRaise K (IsEvenPair ε ε') (a, c)
      (oscLower K (IsEvenPair ε ε') (b, c) P) = if ε a = ε' c then X (a, c) * pderiv (b, c) P
        else -(X (b, c) * pderiv (a, c) P) - if a = b then P else 0 := by
    by_cases hc : ε a = ε' c
    · rw [oscLower_apply_of_pos (isEvenPair_iff.2 (hab ▸ hc)),
        oscRaise_apply_of_pos (isEvenPair_iff.2 hc), ite_eq_left_of_eq_true _ _ (eq_true hc)]
    · rw [oscLower_apply_of_neg (fun h ↦ hc (hab.trans (isEvenPair_iff.1 h))),
        oscRaise_apply_of_neg (fun h ↦ hc (isEvenPair_iff.1 h)),
        ite_eq_right_of_eq_false _ _ (eq_false hc), Derivation.leibniz, pderiv_X, smul_eq_mul]
      obtain rfl | hne := eq_or_ne a b
      · simp only [Pi.single_eq_same, ite_true]
        ring
      · simp [hne]
  have h_card : (#{c | ε a = ε' c} : K) + #{c | ε a ≠ ε' c} = Fintype.card I' := by
    rw [← Nat.cast_add, card_filter_add_card_filter_not, card_univ]
  rw [fockRowHom_single, LinearMap.add_apply, LinearMap.sum_apply]
  simp only [mul_apply_eq_comp, h_term, sum_ite]
  obtain rfl | hne := eq_or_ne a b
  · simp only [ite_true, sum_sub_distrib, sum_neg_distrib, sum_const, LinearMap.smul_apply,
      one_apply_eq_self]
    rw [← h_card, ← Nat.cast_smul_eq_nsmul K]
    simp only [ne_eq]
    generalize (#{c | ε a = ε' c} : K) = x
    generalize (#{c | ¬ε a = ε' c} : K) = y
    match_scalars <;> field_simp
    ring
  · simp [hne, sub_eq_add_neg]

section RCLike

variable {K : Type*} [RCLike K]

omit [Fintype I] [DecidableEq I] [DecidableEq I'] in
/-- The Fischer pairing of the two polarisations of `E a b`: for columns `c` of the sign of `a`
and `d` of the other sign, it is the sum of the pairings of `∂² P / ∂ z a c ∂ z a d` with
`∂² P / ∂ z b c ∂ z b d`. -/
theorem fischerRe_polarizations (a b : I) (P : MvPolynomial (I × I') K) :
    fischerRe (∑ d with ε a ≠ ε' d, X (b, d) * pderiv (a, d) P)
        (∑ c with ε a = ε' c, X (a, c) * pderiv (b, c) P) =
      ∑ d with ε a ≠ ε' d, ∑ c with ε a = ε' c,
        fischerRe (pderiv (a, c) (pderiv (a, d) P)) (pderiv (b, c) (pderiv (b, d) P)) := by
  rw [fischerRe_sum_left]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [fischerRe_X_mul_left, map_sum, fischerRe_sum_right]
  refine sum_congr rfl fun c hc ↦ ?_
  have hcd : (a, c) ≠ (b, d) := fun h ↦
    (mem_filter.1 hd).2 ((mem_filter.1 hc).2.trans (congrArg ε' (Prod.mk.inj h).2))
  rw [pderiv_X_mul_of_ne hcd, fischerRe_X_mul_right, pderiv_comm (b, d) (b, c)]

omit [DecidableEq I] [DecidableEq I'] in
/-- Summed over the rows `b` of the sign of `a`, the pairings of `fischerRe_polarizations` vanish
if `P` is killed by the Laplacians of the columns. -/
theorem sum_fischerRe_polarizations_eq_zero (a : I) {P : MvPolynomial (I × I') K}
    (h_lap : ∀ c d, ε' c ≠ ε' d → fockColLower K ε ε' c d P = 0) :
    ∑ b with ε b = ε a, ∑ d with ε a ≠ ε' d, ∑ c with ε a = ε' c,
      fischerRe (pderiv (a, c) (pderiv (a, d) P)) (pderiv (b, c) (pderiv (b, d) P)) = 0 := by
  rw [sum_comm]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  rw [sum_comm]
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  have hd' : ε a ≠ ε' d := (mem_filter.1 hd).2
  have hc' : ε a = ε' c := (mem_filter.1 hc).2
  have h_col : ∑ b with ε b = ε a, pderiv (b, c) (pderiv (b, d) P) =
      fockColLower K ε ε' d c P := by
    rw [fockColLower_apply]
    refine sum_congr (filter_congr fun b _ ↦ ?_) fun b _ ↦ pderiv_comm _ _ _
    revert hd'
    generalize ε b = x
    generalize ε a = y
    generalize ε' d = z
    cases x <;> cases y <;> cases z <;> simp
  rw [← fischerRe_sum_right, h_col, h_lap d c fun h ↦ hd' (hc'.trans h.symm), fischerRe_zero_right]

variable {α : Type*} [LinearOrder α] {l : I → α} {ν : I → K} {P : MvPolynomial (I × I') K}

/-- If `E a b` kills `P` (`ε a = ε b`, `a ≠ b`), its two polarisations agree. -/
theorem polarizations_eq_of_fockRowHom_eq_zero {a b : I} (hab : ε a = ε b) (hne : a ≠ b)
    (h : fockRowHom K ε ε' (single a b 1) P = 0) :
    ∑ d with ε a ≠ ε' d, X (b, d) * pderiv (a, d) P =
      ∑ c with ε a = ε' c, X (a, c) * pderiv (b, c) P := by
  rw [fockRowHom_single_apply_of_eq hab] at h
  simp only [hne, ↓reduceIte, zero_smul, add_zero, sub_eq_zero] at h
  exact h.symm

/-- **The two polarisations are orthogonal.** Let `P` be a `K`-highest vector of the rows for an
injective order `l`, killed by the Laplacians of the columns. For rows `a`, `b` of one sign, the
two polarisations of `E a b` applied to `P` are orthogonal for the Fischer pairing. -/
theorem fischerRe_sum_X_mul_pderiv_eq_zero (hl : Function.Injective l)
    (hP : IsKHighest (fockRowHom K ε ε') ε l ν P)
    (h_lap : ∀ c d, ε' c ≠ ε' d → fockColLower K ε ε' c d P = 0) {a b : I} (hab : ε a = ε b) :
    fischerRe (∑ d with ε a ≠ ε' d, X (b, d) * pderiv (a, d) P)
      (∑ c with ε a = ε' c, X (a, c) * pderiv (b, c) P) = 0 := by
  -- Each term of `sum_fischerRe_polarizations_eq_zero` is nonnegative.
  have h_lt (a b : I) (hab : ε a = ε b) (hlt : l b < l a) :
      0 ≤ fischerRe (∑ d with ε a ≠ ε' d, X (b, d) * pderiv (a, d) P)
        (∑ c with ε a = ε' c, X (a, c) * pderiv (b, c) P) := by
    rw [polarizations_eq_of_fockRowHom_eq_zero hab (fun h ↦ hlt.ne (congrArg l h).symm)
      (hP.map_single_apply_eq_zero hab hlt)]
    exact fischerRe_self_nonneg _
  have h_nonneg (b : I) (hb : b ∈ ({b | ε b = ε a} : Finset I)) :
      0 ≤ ∑ d with ε a ≠ ε' d, ∑ c with ε a = ε' c,
        fischerRe (pderiv (a, c) (pderiv (a, d) P)) (pderiv (b, c) (pderiv (b, d) P)) := by
    have hb : ε b = ε a := (mem_filter.1 hb).2
    rcases lt_trichotomy (l b) (l a) with hlt | heq | hlt
    · rw [← fischerRe_polarizations]
      exact h_lt a b hb.symm hlt
    · obtain rfl := hl heq
      exact sum_nonneg fun d _ ↦ sum_nonneg fun c _ ↦ fischerRe_self_nonneg _
    · have := h_lt b a hb hlt
      rw [fischerRe_polarizations] at this
      simp only [hb] at this
      simpa only [fischerRe_comm] using this
  rw [fischerRe_polarizations]
  exact (sum_eq_zero_iff_of_nonneg h_nonneg).1 (sum_fischerRe_polarizations_eq_zero a h_lap) b
    (mem_filter.2 ⟨mem_univ b, hab.symm⟩)

/-- **The polarisations of a compact raising operator vanish.** Let `P` be a `K`-highest vector
of the rows for an injective order `l`, killed by the Laplacians of the columns. If `ε a = ε b`
and `l b < l a`, then both polarisations of `E a b` kill `P`. -/
theorem sum_X_mul_pderiv_eq_zero_of_lt (hl : Function.Injective l)
    (hP : IsKHighest (fockRowHom K ε ε') ε l ν P)
    (h_lap : ∀ c d, ε' c ≠ ε' d → fockColLower K ε ε' c d P = 0) {a b : I} (hab : ε a = ε b)
    (hlt : l b < l a) :
    ∑ c with ε a = ε' c, X (a, c) * pderiv (b, c) P = 0 ∧
      ∑ d with ε a ≠ ε' d, X (b, d) * pderiv (a, d) P = 0 := by
  have h_eq := polarizations_eq_of_fockRowHom_eq_zero hab
    (fun h ↦ hlt.ne (congrArg l h).symm) (hP.map_single_apply_eq_zero hab hlt)
  have h_zero := fischerRe_sum_X_mul_pderiv_eq_zero hl hP h_lap hab
  rw [h_eq, fischerRe_self_eq_zero] at h_zero
  exact ⟨h_zero, h_eq.trans h_zero⟩

omit [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] in
/-- The Euler operator of the variables `z a c`, `c ∈ s`, as a sum over a finite set of
variables. -/
theorem sum_X_mul_pderiv_eq_sum_map (a : I) (s : Finset I') (P : MvPolynomial (I × I') K) :
    ∑ c ∈ s, X (a, c) * pderiv (a, c) P =
      ∑ i ∈ s.map ⟨Prod.mk a, Prod.mk_right_injective a⟩, X i * pderiv i P := by
  simp only [sum_map, Function.Embedding.coeFn_mk]

/-- On the diagonal, `E a a P - ν₀ a P = E P - E' P` for the Euler operators `E`, `E'` of the
variables `z a c` that are even, resp. odd, where `ν₀` is the weight of the vacuum. -/
theorem euler_sub_euler_eq_smul (hP : IsKHighest (fockRowHom K ε ε') ε l ν P) {a : I} {k : ℝ}
    (ha : ν a = ((#{c | ε a = ε' c} : K) - #{c | ε a ≠ ε' c}) / 2 + k) :
    ∑ c with ε a = ε' c, X (a, c) * pderiv (a, c) P =
      ∑ d with ε a ≠ ε' d, X (a, d) * pderiv (a, d) P + (k : K) • P := by
  have h := hP.map_single_self_apply a
  rw [fockRowHom_single_apply_of_eq rfl, ha, add_smul, add_comm _ ((k : K) • P)] at h
  simp only [↓reduceIte] at h
  rw [← sub_eq_iff_eq_add']
  exact add_right_cancel h

/-- **The odd variables of a row of nonnegative relative weight do not occur.** Let `P` be a
`K`-highest vector of the rows for an injective order `l`, killed by the Laplacians of the
columns. If `E a a` acts on `P` by the weight of the vacuum plus `k ≥ 0`, then `P` does not depend
on the variables `z a c` with `ε a ≠ ε' c`. -/
theorem pderiv_eq_zero_of_not_isEvenPair (hl : Function.Injective l)
    (hP : IsKHighest (fockRowHom K ε ε') ε l ν P)
    (h_lap : ∀ c d, ε' c ≠ ε' d → fockColLower K ε ε' c d P = 0) {a : I} {k : ℝ} (hk : 0 ≤ k)
    (ha : ν a = ((#{c | ε a = ε' c} : K) - #{c | ε a ≠ ε' c}) / 2 + k) {c : I'}
    (hc : ε a ≠ ε' c) :
    pderiv (a, c) P = 0 := by
  have h := fischerRe_sum_X_mul_pderiv_eq_zero hl hP h_lap (b := a) rfl
  rw [euler_sub_euler_eq_smul hP ha, sum_X_mul_pderiv_eq_sum_map] at h
  exact pderiv_eq_zero_of_fischerRe_sum_X_mul_pderiv hk h
    (mem_map_of_mem _ (mem_filter.2 ⟨mem_univ c, hc⟩))

/-- **The even variables of a row of nonpositive relative weight do not occur.** Let `P` be a
`K`-highest vector of the rows for an injective order `l`, killed by the Laplacians of the
columns. If `E a a` acts on `P` by the weight of the vacuum plus `k ≤ 0`, then `P` does not depend
on the variables `z a c` with `ε a = ε' c`. -/
theorem pderiv_eq_zero_of_isEvenPair (hl : Function.Injective l)
    (hP : IsKHighest (fockRowHom K ε ε') ε l ν P)
    (h_lap : ∀ c d, ε' c ≠ ε' d → fockColLower K ε ε' c d P = 0) {a : I} {k : ℝ} (hk : k ≤ 0)
    (ha : ν a = ((#{c | ε a = ε' c} : K) - #{c | ε a ≠ ε' c}) / 2 + k) {c : I'}
    (hc : ε a = ε' c) :
    pderiv (a, c) P = 0 := by
  have h := fischerRe_sum_X_mul_pderiv_eq_zero hl hP h_lap (b := a) rfl
  have h_odd : ∑ d with ε a ≠ ε' d, X (a, d) * pderiv (a, d) P =
      ∑ c with ε a = ε' c, X (a, c) * pderiv (a, c) P + ((-k : ℝ) : K) • P := by
    rw [euler_sub_euler_eq_smul hP ha, RCLike.ofReal_neg, neg_smul, add_neg_cancel_right]
  rw [h_odd, fischerRe_comm, sum_X_mul_pderiv_eq_sum_map] at h
  exact pderiv_eq_zero_of_fischerRe_sum_X_mul_pderiv (neg_nonneg.2 hk) h
    (mem_map_of_mem _ (mem_filter.2 ⟨mem_univ c, hc⟩))

end RCLike

end TauCeti
