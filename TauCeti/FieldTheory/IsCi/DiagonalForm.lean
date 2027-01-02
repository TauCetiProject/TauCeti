/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import TauCeti.FieldTheory.IsCi.Basic
public import TauCeti.RingTheory.MvPolynomial.DiagonalForm
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.FieldTheory.IsCi.Finite
import TauCeti.FieldTheory.IsCi.PurelyInseparable
import TauCeti.FieldTheory.IsCi.TsenLang
import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Isotropy of Pfister multiples of diagonal forms over function fields

For slots `a : κ → K` and coefficients `b : ι → K`, the form `⟨b⟩_d ⊗ ⟨⟨a⟩⟩_d` is the diagonal form
of degree `d` in the `|ι| · dⁿ` variables indexed by `ι × (κ → Fin d)`, where `n = |κ|`, with
coefficients `b j * ∏ᵢ a i ^ e i`. Once the number `n` of slots reaches the transcendence degree of
`K` over a suitable base field `k`, with a correction `ε` depending on `k`, and `|ι| ≥ 2`, this
form has a nontrivial zero over `K` whatever the slots and the coefficients:

* `k` finite, `ε = 1`: `K` is `C_{r+1}` by the Tsen–Lang theorem, where `r` is the transcendence
  degree, and the form has `|ι| · dⁿ ≥ 2 dⁿ > d^{r+1}` variables. This holds in every degree `d`.
* `k` separably closed, `ε = 0`, in degree `d = 3` if `K` has characteristic two and `d = 2`
  otherwise: the perfect closure of `K` in an algebraic closure is `C_r`, since the relative
  algebraic closure of `k` in it is algebraically closed, and zeros of forms of degree `d` descend
  along the purely inseparable extension to `K`.

So no such form with `r + ε` slots is anisotropic. In the finite case the bound is sharp: over
`𝔽_q(t)` with `q` odd and `c` a nonsquare in `𝔽_q`, the one-slot form `⟨1, -c⟩_2 ⊗ ⟨⟨t⟩⟩_2` is
anisotropic, by `TauCeti.anisotropic_diagonalForm_one_neg_iff` and
`TauCeti.anisotropic_diagonalForm_mul_X_pow`. Isotropy of all forms with `r + ε` slots, against
anisotropy of some form with fewer slots, is how such forms detect the transcendence degree.

## Main results

* `TauCeti.IsCi.not_anisotropic_diagonalForm_mul_pfisterCoeff`: over a `C_i` field, the form
  `⟨b⟩_d ⊗ ⟨⟨a⟩⟩_d` with at least `i` slots and at least two coefficients has a nontrivial zero.
* `TauCeti.not_anisotropic_diagonalForm_mul_pfisterCoeff_of_finite`: the case of a field of
  transcendence degree less than the number of slots over a finite field.
* `TauCeti.not_anisotropic_diagonalForm_mul_pfisterCoeff_of_isSepClosed`: the case of a field of
  transcendence degree at most the number of slots over a separably closed field.

## References

* B. Poonen, *Uniform first-order definitions in finitely generated fields*, Duke Math. J. 138
  (2007), 1–21, Appendix A, Proposition A.3 (numbering of the first arXiv version).
-/

public section

open MvPolynomial

namespace TauCeti

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Field K] {d : ℕ}

/-- The form `⟨b⟩_d ⊗ ⟨⟨a⟩⟩_d` with `n ≥ i` slots and at least two coefficients has more than `dⁱ`
variables. -/
private theorem pow_lt_card_prod_fun {i : ℕ} (hd : 0 < d) (hκ : i ≤ Fintype.card κ)
    (hι : 1 < Fintype.card ι) : d ^ i < Fintype.card (ι × (κ → Fin d)) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  exact (Nat.pow_le_pow_right hd hκ).trans_lt (lt_mul_left (by positivity) hι)

/-- **Isotropy of Pfister multiples over a `C_i` field.** Over a `C_i` field, the form
`⟨b⟩_d ⊗ ⟨⟨a⟩⟩_d` of positive degree `d`, with at least `i` slots `a` and at least two coefficients
`b`, has a nontrivial zero. -/
theorem IsCi.not_anisotropic_diagonalForm_mul_pfisterCoeff {i : ℕ} (hK : IsCi i K) (hd : 0 < d)
    (hκ : i ≤ Fintype.card κ) (hι : 1 < Fintype.card ι) (a : κ → K) (b : ι → K) :
    ¬(diagonalForm d fun p : ι × (κ → Fin d) ↦ b p.1 * pfisterCoeff d a p.2).Anisotropic :=
  fun h ↦ (hK.card_le_pow_of_anisotropic hd (isHomogeneous_diagonalForm d _) h).not_gt
    (pow_lt_card_prod_fun hd hκ hι)

/-- **Isotropy above the dimension over a finite field** (Poonen, Proposition A.3). Let `K` be a
field of transcendence degree `r` over a finite field `k`. The form `⟨b⟩_d ⊗ ⟨⟨a⟩⟩_d` of positive
degree `d`, with more than `r` slots `a` and at least two coefficients `b`, has a nontrivial zero
over `K`. -/
theorem not_anisotropic_diagonalForm_mul_pfisterCoeff_of_finite (k : Type*) [Field k] [Finite k]
    [Algebra k K] (hd : 0 < d) (hκ : Algebra.trdeg k K < Fintype.card κ)
    (hι : 1 < Fintype.card ι) (a : κ → K) (b : ι → K) :
    ¬(diagonalForm d fun p : ι × (κ → Fin d) ↦ b p.1 * pfisterCoeff d a p.2).Anisotropic := by
  obtain ⟨r, hr⟩ := Cardinal.lt_aleph0.1 (hκ.trans (Cardinal.natCast_lt_aleph0))
  rw [hr, Nat.cast_lt] at hκ
  exact ((isCi_one_of_finite k).of_trdeg_le K hr.le).not_anisotropic_diagonalForm_mul_pfisterCoeff
    hd (by omega) hι a b

/-- **Isotropy above the dimension over a separably closed field** (Poonen, Proposition A.3).
Let `n = 3` if `K` has characteristic two and `n = 2` otherwise, and let `K` be a field of
transcendence degree `r` over a separably closed field `k`. The form `⟨b⟩_n ⊗ ⟨⟨a⟩⟩_n`, with at
least `r` slots `a` and at least two coefficients `b`, has a nontrivial zero over `K`. -/
theorem not_anisotropic_diagonalForm_mul_pfisterCoeff_of_isSepClosed (k : Type*) [Field k]
    [IsSepClosed k] [Algebra k K] (hκ : Algebra.trdeg k K ≤ Fintype.card κ)
    (hι : 1 < Fintype.card ι) (a : κ → K) (b : ι → K) :
    ¬(diagonalForm (if ringChar K = 2 then 3 else 2)
      fun p : ι × (κ → Fin (if ringChar K = 2 then 3 else 2)) ↦
        b p.1 * pfisterCoeff _ a p.2).Anisotropic := by
  -- The perfect closure `P` of `K` in an algebraic closure is purely inseparable over `K`, perfect,
  -- and of the same transcendence degree over `k` as `K`, so it is `C_r`.
  let P := perfectClosure K (AlgebraicClosure K)
  have hP := (trdeg_eq_of_isAlgebraic_top (R := k) (S := K) (A := P)).symm
  exact (isCi_of_trdeg_le_of_isSepClosed k P (hP ▸ hκ)).not_anisotropic_of_isPurelyInseparable
    (isHomogeneous_diagonalForm _ _)
    (pow_lt_card_prod_fun (by split_ifs <;> norm_num) le_rfl hι :
      (if ringChar K = 2 then 3 else 2) ^ Fintype.card κ < _)

end TauCeti
