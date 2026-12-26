/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Expand
import TauCeti.Data.Finsupp.DivMod
import TauCeti.Data.Finsupp.Pointwise

/-!
# Range of `MvPolynomial.expand`

A multivariate polynomial lies in the range of `MvPolynomial.expand p` whenever every exponent of
every monomial in its support is divisible by `p` (`MvPolynomial.mem_range_expand_of_forall_dvd`).
-/

public section

namespace MvPolynomial

/-- If every exponent of every monomial in the support of `f` is divisible by `p`, then `f` lies in
the range of `MvPolynomial.expand p`. -/
theorem mem_range_expand_of_forall_dvd {σ R : Type*} [CommSemiring R] {f : MvPolynomial σ R}
    {p : ℕ} (hdvd : ∀ m ∈ f.support, ∀ i, p ∣ m i) : f ∈ (expand p).range := by
  rw [f.as_sum]
  refine sum_mem fun m hm ↦ ?_
  obtain ⟨a, ha⟩ := Finsupp.exists_pointwise_smul_eq_of_forall_dvd (s := fun _ ↦ p) (hdvd m hm)
  rw [Finsupp.const_pointwise_smul] at ha
  rw [AlgHom.mem_range]
  exact ⟨monomial a (f.coeff m), by rw [expand_monomial, ha]⟩

end MvPolynomial
