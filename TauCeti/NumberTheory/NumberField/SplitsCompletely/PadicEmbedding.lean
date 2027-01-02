/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.TotallySplit
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.NumberTheory.Padics.NumberFieldEmbedding
import TauCeti.RingTheory.TotallySplit

/-!
# Embeddings into `ℚ_[p]` at a completely split prime

Let `K` be a number field and `p` a prime number. The embeddings `K → ℚ_[p]` correspond to the
primes of `𝓞 K` above `p` of ramification index and residue degree one
(`NumberField.ringHomPadicEquivPrimesOver`). If `p` splits completely, that is if there are
`[K : ℚ]` primes above `p`, then there are `[K : ℚ]` embeddings, so `ℚ_[p] ⊗[ℚ] K` is the product of
copies of `ℚ_[p]` indexed by the embeddings (`TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPi`).

## Main results

* `NumberField.natCard_algHom_padic_eq_finrank`: if `p` splits completely in `K`, there are
  `[K : ℚ]` embeddings of `K` into `ℚ_[p]`.
* `NumberField.isFiniteSplit_padic_tensorProduct`: then `ℚ_[p] ⊗[ℚ] K` is a finite split algebra
  over `ℚ_[p]`.
-/

public section

open Module
open scoped NumberField TensorProduct

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

/-- **A completely split prime has the maximal number of embeddings into `ℚ_[p]`.** If there are
`[K : ℚ]` primes of `𝓞 K` above `p`, then there are `[K : ℚ]` embeddings of `K` into `ℚ_[p]`. -/
theorem natCard_algHom_padic_eq_finrank
    (h : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = finrank ℚ K) :
    Nat.card (K →ₐ[ℚ] ℚ_[p]) = finrank ℚ K := by
  rw [← h, ← Nat.card_coe_set_eq, ← Nat.card_congr (RingHom.equivRatAlgHom K ℚ_[p]),
    Nat.card_congr (ringHomPadicEquivPrimesOver K p)]
  -- every prime above `p` has ramification index and residue degree one
  refine Nat.card_congr (Equiv.subtypeEquivRight fun P ↦ and_iff_left_of_imp fun hP ↦ ?_)
  obtain ⟨_, _⟩ := hP
  exact Ideal.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
    (Ideal.span {(p : ℤ)}) P (by rwa [RingOfIntegers.rank])

/-- **A number field is split over `ℚ_[p]` at a completely split prime**: `ℚ_[p] ⊗[ℚ] K` is a finite
product of copies of `ℚ_[p]`. -/
theorem isFiniteSplit_padic_tensorProduct
    (h : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = finrank ℚ K) :
    Algebra.IsFiniteSplit ℚ_[p] (ℚ_[p] ⊗[ℚ] K) :=
  .of_finrank_le_card_algHom <| by
    rw [finrank_baseChange, ← natCard_algHom_padic_eq_finrank h]
    exact (Nat.card_congr (Algebra.TensorProduct.liftEquivRight ℚ ℚ_[p] K ℚ_[p])).le

end NumberField
