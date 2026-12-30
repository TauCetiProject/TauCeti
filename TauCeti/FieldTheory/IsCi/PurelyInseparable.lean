/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import TauCeti.FieldTheory.IsCi.Basic
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Anisotropic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.FieldExtension

/-!
# Zeros of forms over fields with a purely inseparable `C_i` extension

Let `n = 3` if the field `K` has characteristic two and `n = 2` otherwise. Zeros of forms of degree
`n` descend along purely inseparable extensions, so if some purely inseparable extension of `K` is
`C_i`, then every form of degree `n` over `K` in more than `nⁱ` variables has a nontrivial zero.

The field `K` itself need not be `C_i`. A separably closed field has a purely inseparable extension
that is algebraically closed, hence `C₀`, but it is `C₀` only if it is perfect: over a separable
closure of `𝔽₂(s)`, the form `x² + s y²` has no nontrivial zero.

## Main results

* `TauCeti.IsCi.not_anisotropic_of_isPurelyInseparable`: the statement above.
* `MvPolynomial.IsHomogeneous.not_anisotropic_of_isSepClosed`: over a separably closed field, every
  form of degree `n` in at least two variables has a nontrivial zero.

## References

* B. Poonen, *Uniform first-order definitions in finitely generated fields*, Duke Math. J. 138
  (2007), 1–21, Appendix A, proof of Proposition A.3 (numbering of the first arXiv version).
-/

public section

open MvPolynomial

namespace TauCeti

variable {σ K : Type*} [Field K] {f : MvPolynomial σ K}

/-- Let `n = 3` if `K` has characteristic two and `n = 2` otherwise. If a purely inseparable
extension `E` of `K` is `C_i`, then a form of degree `n` over `K` in more than `nⁱ` variables has a
nontrivial zero over `K`. -/
theorem IsCi.not_anisotropic_of_isPurelyInseparable [Fintype σ] {i : ℕ} {E : Type*} [Field E]
    [Algebra K E] [IsPurelyInseparable K E] (hE : IsCi i E)
    (hf : f.IsHomogeneous (if ringChar K = 2 then 3 else 2))
    (hσ : (if ringChar K = 2 then 3 else 2) ^ i < Fintype.card σ) : ¬f.Anisotropic := by
  rw [← hf.anisotropic_map_algebraMap_iff_of_isPurelyInseparable E, not_anisotropic_iff_exists]
  exact hE.exists_ne_zero_eval_eq_zero (by split_ifs <;> simp) (hf.map _) hσ

/-- Let `n = 3` if `K` has characteristic two and `n = 2` otherwise. Over a separably closed field
`K`, a form of degree `n` in at least two variables has a nontrivial zero. -/
theorem _root_.MvPolynomial.IsHomogeneous.not_anisotropic_of_isSepClosed [IsSepClosed K]
    [Nontrivial σ] (hf : f.IsHomogeneous (if ringChar K = 2 then 3 else 2)) : ¬f.Anisotropic := by
  intro h
  have := h.finite_of_constantCoeff_eq_zero
    (hf.constantCoeff_eq_zero (by split_ifs <;> simp))
  have := Fintype.ofFinite σ
  exact (isCi_zero_of_isAlgClosed (F := AlgebraicClosure K)).not_anisotropic_of_isPurelyInseparable
    hf (by simpa using Fintype.one_lt_card) h

end TauCeti
