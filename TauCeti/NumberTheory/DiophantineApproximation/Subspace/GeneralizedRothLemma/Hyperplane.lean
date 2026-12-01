/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.GeneralizedRothLemma.Basic
public import TauCeti.NumberTheory.Height.Subspace.Basic
public import TauCeti.RingTheory.MvPolynomial.Block.Subst
import TauCeti.Data.ENNReal.NatCastDiv
import TauCeti.LinearAlgebra.ExteriorPower.Hyperplane
import TauCeti.RingTheory.MvPolynomial.FormIndex.Hyperplane

/-!
# The generalized Roth lemma along a chain of hyperplanes

`MvPolynomial.exists_sum_div_le_aeval_hasseDeriv_ne_zero` restates the generalized Roth lemma
`MvPolynomial.formIndex_le_of_degree_ratio` for hyperplanes `V h` of `ι → K` spanned by vectors
`y h a`, instead of for their normal forms. A multihomogeneous `P ≠ 0` with
`log H(P) ≤ C₂ ∑ h, d h`, for weights with `d (h + 1) ≤ σ d h`, `0 < σ ≤ 1 / 2`, and hyperplanes of
large height `(card ι - 1) σ⁻¹ (C₂ + 4 m [K : ℚ]) ∑ h', d h' ≤ d h · h(V h)`, has a Hasse
derivative of weighted order at most `2 m σ ^ (1 / 2 ^ (m - 1))` that does not vanish identically
on `∏ h, V h`.

The normal form of `V h` comes from
`TauCeti.exists_ne_zero_mem_iff_dotProduct_eq_zero_and_plucker_omitOne`, and has the height of
`V h` by `Submodule.relativeSubspaceLogHeight_eq_logHeight_of_forall_dotProduct_eq_zero`. The
index bound then yields the derivative through
`MvPolynomial.exists_aeval_blockLinearForm_hasseDeriv_ne_zero_of_formIndex_ne_top`.

In Schmidt's proof of the Subspace Theorem this is the step of the penultimate-minimum theorem
that applies Roth's lemma to the auxiliary polynomial along the chain of hyperplanes `V(Q h)`.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
  Lemma 7.5.19 and Theorem 7.5.13, Step IV.
-/

public section

namespace MvPolynomial

open Finset Height Module Submodule
open scoped ENNReal

section NumberField

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι]

/-- **The generalized Roth lemma along a chain of hyperplanes.** A nonzero multihomogeneous `P` of
multidegree `e ≤ d` and height at most `C₂ ∑ h, d h` has a derivative of weighted order at most
`2 m σ ^ (1 / 2 ^ (m - 1))` that does not vanish on the product of the hyperplanes spanned by the
`y h`, provided `(card ι - 1) σ⁻¹ (C₂ + 4 m [K : ℚ]) ∑ h', d h'` is at most `d h` times the height
of the `h`-th hyperplane. -/
theorem exists_sum_div_le_aeval_hasseDeriv_ne_zero [LinearOrder ι] [Nontrivial ι] {m : ℕ}
    [NeZero m] {d e : Fin m → ℕ} (hd : ∀ h, 0 < d h) {σ : ℝ} (hσ₀ : 0 < σ) (hσ : σ ≤ 1 / 2)
    (hratio : ∀ h h' : Fin m, (h' : ℕ) = h + 1 → (d h' : ℝ) ≤ σ * d h)
    {P : MvPolynomial (Fin m × ι) K} (hP0 : P ≠ 0) (hPhom : IsMultiHomogeneous e P)
    (hed : ∀ h, e h ≤ d h) {C₂ : ℝ} (hPlog : P.logHeight ≤ C₂ * ∑ h, (d h : ℝ)) {τ : Type*}
    [Fintype τ] {y : Fin m → τ → ι → K}
    (hy : ∀ h, finrank K (span K (Set.range (y h))) + 1 = Fintype.card ι)
    (hV : ∀ h, (Fintype.card ι - 1) * σ⁻¹ * (C₂ + 4 * m * finrank ℚ K) * ∑ h', (d h' : ℝ) ≤
      d h * relativeSubspaceLogHeight (span K (Set.range (y h)))) :
    ∃ I : Fin m × ι →₀ ℕ, ∑ h, (∑ i, (I (h, i) : ℝ)) / d h ≤ 2 * m * σ ^ ((1 : ℝ) / 2 ^ (m - 1)) ∧
      aeval (blockLinearForm fun h i a ↦ y h a i) (hasseDeriv I P) ≠ 0 := by
  -- Normal vectors of the hyperplanes, whose heights are those of the hyperplanes.
  have hn (h : Fin m) :
      ∃ a : ι → K, a ≠ 0 ∧ ∀ x, x ∈ span K (Set.range (y h)) ↔ x ⬝ᵥ a = 0 := by
    obtain ⟨a, ha, hiff, -⟩ :=
      TauCeti.exists_ne_zero_mem_iff_dotProduct_eq_zero_and_plucker_omitOne (hy h)
    exact ⟨a, ha, hiff⟩
  choose M hM0 hMV using hn
  -- The generalized Roth lemma bounds the index of `P` along the normal vectors.
  have hidx : formIndex d M P ≤ ENNReal.ofReal (2 * m * σ ^ ((1 : ℝ) / 2 ^ (m - 1))) := by
    refine formIndex_le_of_degree_ratio hP0 hPhom hed hd hσ₀ hσ hratio fun h ↦ ?_
    rw [← relativeSubspaceLogHeight_eq_logHeight_of_forall_dotProduct_eq_zero (hy h) (hM0 h)
      fun x hx ↦ (hMV h x).mp hx]
    refine le_trans ?_ (hV h)
    have hc : 0 ≤ (Fintype.card ι - 1 : ℝ) * σ⁻¹ := by
      have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
      exact mul_nonneg (by linarith) (inv_nonneg.mpr hσ₀.le)
    have hd0 : (d 0 : ℝ) ≤ ∑ h', (d h' : ℝ) :=
      single_le_sum (f := fun h' ↦ (d h' : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ 0)
    have hK : (0 : ℝ) ≤ 4 * m * finrank ℚ K := by positivity
    calc (Fintype.card ι - 1 : ℝ) * σ⁻¹ * (P.logHeight + 4 * m * d 0 * finrank ℚ K)
        ≤ (Fintype.card ι - 1 : ℝ) * σ⁻¹ * ((C₂ + 4 * m * finrank ℚ K) * ∑ h', (d h' : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hc
          nlinarith
      _ = _ := by ring
  -- A derivative of that order does not vanish on the product of the hyperplanes, each vector of
  -- `V h` being a combination of the `y h a`.
  obtain ⟨I, hIeq, hIne⟩ := exists_aeval_blockLinearForm_hasseDeriv_ne_zero_of_formIndex_ne_top
    (B := fun h i a ↦ y h a i) hM0 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hidx)
    fun h v hv ↦ by
      obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun K).mp
        ((hMV h v).mpr (by rwa [dotProduct_comm]))
      refine ⟨c, fun i ↦ ?_⟩
      rw [← hc, Finset.sum_apply]
      exact sum_congr rfl fun b _ ↦ by simp [mul_comm]
  refine ⟨I, ?_, hIne⟩
  have hI := hIeq.trans_le hidx
  simp only [← Nat.cast_sum] at hI ⊢
  exact (ENNReal.sum_natCast_div_natCast_le_ofReal_iff (fun h _ ↦ hd h) (by positivity)).mp hI

end NumberField

end MvPolynomial
