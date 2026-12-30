/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import TauCeti.Combinatorics.Expanders.RotationMap.Spectral

/-!
# The spectral parameter of a Cayley graph of a finite commutative group

Let `A` be a finite commutative group and `s : P → A` a finite family of elements. A rotation map
`R : A × P → A × P` whose `i`-th edge at `a` leads to `a + s i` describes the Cayley multigraph of
`A` with respect to `s`; an involutive such `R` exists only when the family `s` is symmetric.
Every character `ψ` of `A` is an eigenvector of the normalized adjacency matrix, for the average
`𝔼 i, ψ (s i)` of `ψ` over the family (`TauCeti.normAdj_map_mulVec_addChar`). So, for nontrivial
`A`, the spectral parameter of `R` is the largest absolute value of these averages over the
nontrivial characters (`TauCeti.isGreatest_secondEigenvalue_of_fst_eq_add`).

The family may take the value `0`, which gives half-loops or loops, and may repeat values, which
gives parallel edges.

## References

* S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bulletin of the
  American Mathematical Society 43 (2006), §11.
* M. Krebs and A. Shaheen, *Expander Families and Cayley Graphs*, Oxford University Press (2011),
  Corollary 7.14, p. 193.
-/

public section

open Finset Matrix
open scoped BigOperators

namespace TauCeti

variable {A P : Type*} [AddCommGroup A] [Fintype P] {R : A × P → A × P} {s : P → A}

/-- The family of steps of an involutive rotation map of a Cayley graph is symmetric, so a character
has the same sum over the family and over its negative. -/
private theorem sum_addChar_neg_eq [Finite A] (hR : Function.Involutive R)
    (hs : ∀ a i, (R (a, i)).1 = a + s i) (ψ : AddChar A ℂ) :
    ∑ i, ψ (-s i) = ∑ i, ψ (s i) := by
  have := Fintype.ofFinite A
  have hstep (x : A × P) : s x.2 = (R x).1 - x.1 := by rw [hs x.1 x.2, add_sub_cancel_left]
  -- Reindex the sum over all vertices and ports by `R`, which reverses every step.
  have h : ∑ x : A × P, ψ (-s x.2) = ∑ x : A × P, ψ (s x.2) := by
    rw [← Equiv.sum_comp (hR.toPerm R) fun x : A × P ↦ ψ (s x.2)]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [hR.coe_toPerm, hstep (R x), hR x, hstep x, neg_sub]
  simpa [Fintype.sum_prod_type, Fintype.card_ne_zero] using h

variable [Fintype A] [DecidableEq A]

/-- The normalized adjacency matrix of a Cayley graph averages over the translates by the steps. -/
private theorem normAdj_mulVec_of_fst_eq_add (hs : ∀ a i, (R (a, i)).1 = a + s i) (x : A → ℝ)
    (a : A) : (normAdj R *ᵥ x) a = (∑ i, x (a + s i)) / Fintype.card P := by
  simp only [normAdj_mulVec_apply, hs]

/-- **Characters are eigenvectors of a Cayley graph.** If the `i`-th edge at `a` leads to `a + s i`,
then every character `ψ` of `A` is an eigenvector of the complexified normalized adjacency matrix,
for the average `𝔼 i, ψ (s i)` of `ψ` over the steps. No involutivity is needed. -/
theorem normAdj_map_mulVec_addChar (hs : ∀ a i, (R (a, i)).1 = a + s i) (ψ : AddChar A ℂ) :
    (normAdj R).map ((↑) : ℝ → ℂ) *ᵥ ⇑ψ = (𝔼 i, ψ (s i)) • ⇑ψ := by
  have h : (normAdj R).map ((↑) : ℝ → ℂ) =
      (Fintype.card P : ℂ)⁻¹ • (adjCount R).map (Nat.cast : ℕ → ℂ) := by
    ext v w
    simp [div_eq_inv_mul]
  funext a
  rw [h, smul_mulVec, adjCount_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, hs, AddChar.map_add_eq_mul, ← mul_sum,
    Fintype.expect_eq_sum_div_card]
  ring

/-- Pairing with a character `ψ` turns the normalized adjacency matrix of a Cayley graph into
multiplication by the average of `ψ` over the steps. -/
private theorem sum_addChar_mul_normAdj_mulVec (hR : Function.Involutive R)
    (hs : ∀ a i, (R (a, i)).1 = a + s i) (ψ : AddChar A ℂ) (x : A → ℝ) :
    ∑ a, ψ a * ((normAdj R *ᵥ x) a : ℂ) = (𝔼 i, ψ (s i)) * ∑ a, ψ a * (x a : ℂ) := by
  have hi (i : P) : ∑ a, ψ a * (x (a + s i) : ℂ) = ψ (-s i) * ∑ a, ψ a * (x a : ℂ) := by
    rw [← Equiv.sum_comp (Equiv.addRight (s i)) fun a ↦ ψ a * (x a : ℂ), mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [Equiv.coe_addRight, ← mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel_comm_assoc]
  simp only [normAdj_mulVec_of_fst_eq_add hs, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast, ← mul_div_assoc, mul_sum]
  rw [← sum_div, sum_comm]
  simp only [← mul_sum, hi]
  rw [← sum_mul, sum_addChar_neg_eq hR hs, Fintype.expect_eq_sum_div_card]
  ring

/-- **The spectral parameter of a Cayley graph of a finite commutative group.** Let `R` be an
involutive rotation map on a nontrivial finite commutative group `A` whose `i`-th edge at `a` leads
to `a + s i`. Then `λ(R)` is the largest absolute value of the average `𝔼 i, ψ (s i)` over the
nontrivial complex characters `ψ` of `A`. -/
theorem isGreatest_secondEigenvalue_of_fst_eq_add [Nontrivial A] (hR : Function.Involutive R)
    (hs : ∀ a i, (R (a, i)).1 = a + s i) :
    IsGreatest ((fun ψ : AddChar A ℂ ↦ ‖𝔼 i, ψ (s i)‖) '' {0}ᶜ) (secondEigenvalue R) := by
  constructor
  · obtain ⟨μ, x, hx0, hx, hμ, hR'⟩ := (isGreatest_secondEigenvalue hR).1
    -- The characters span the functions on `A`, so one of them pairs nontrivially with `x`.
    obtain ⟨ψ, hψ⟩ : ∃ ψ : AddChar A ℂ, ∑ a, ψ a * (x a : ℂ) ≠ 0 := by
      by_contra! h
      have h0 : Fintype.linearCombination ℂ (fun a ↦ (x a : ℂ)) = 0 :=
        (AddChar.complexBasis A).ext fun ψ ↦ by
          simpa [Fintype.linearCombination_apply] using h ψ
      refine hx0 (funext fun a ↦ ?_)
      simpa [Fintype.linearCombination_apply_single] using
        LinearMap.congr_fun h0 (Pi.single a 1)
    refine ⟨ψ, fun h0 ↦ hψ ?_, ?_⟩
    · rw [Set.mem_singleton_iff.1 h0]
      simpa using congrArg ((↑) : ℝ → ℂ) hx
    · have h := sum_addChar_mul_normAdj_mulVec hR hs ψ x
      have hμ' : ∑ a, ψ a * ((normAdj R *ᵥ x) a : ℂ) = μ * ∑ a, ψ a * (x a : ℂ) := by
        rw [hμ, mul_sum]
        refine sum_congr rfl fun a _ ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_left_comm]
      simp only [hR', ← mul_right_cancel₀ hψ (hμ'.symm.trans h), Complex.norm_real,
        Real.norm_eq_abs]
  · rintro _ ⟨ψ, hψ, rfl⟩
    -- The average `r` is real, and the real part of `ψ` is an eigenvector for it.
    obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : ℂ) = 𝔼 i, ψ (s i) := by
      refine Complex.conj_eq_iff_real.1 ?_ |>.imp fun _ ↦ Eq.symm
      rw [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]
      simp only [← AddChar.map_neg_eq_conj, sum_addChar_neg_eq hR hs]
    have hx0 : (fun a ↦ (ψ a).re) ≠ 0 := fun h ↦ by simpa using congrFun h 0
    have hx : ∑ a, (ψ a).re = 0 := by
      rw [← Complex.re_sum, AddChar.sum_eq_zero_iff_ne_zero.2 hψ, Complex.zero_re]
    have hμ : normAdj R *ᵥ (fun a ↦ (ψ a).re) = r • fun a ↦ (ψ a).re := by
      funext a
      have h := congrArg (fun f ↦ (f a).re) (normAdj_map_mulVec_addChar hs ψ)
      simpa [mulVec, dotProduct, Complex.re_sum, ← hr] using h
    have h := abs_le_secondEigenvalue_of_mulVec_eq_smul R hx0 hx hμ
    rwa [← Real.norm_eq_abs, ← Complex.norm_real, hr] at h

end TauCeti
