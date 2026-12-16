/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import TauCeti.Analysis.InnerProductSpace.EigenvalueInequalities.WeylMajorant

import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Yamamoto's theorem

For an endomorphism `T` of a finite-dimensional complex inner product space, the `i`-th singular
value of `T ^ m`, raised to the power `1 / m`, tends to the `i`-th eigenvalue modulus of `T` as
`m → ∞`, for every `i`. The case `i = 0` is Gelfand's formula for the spectral radius.

For the upper bound, `T` is restricted to an invariant subspace `W` of codimension `i` on which
all eigenvalues have modulus at most `|λ|ᵢ(T)`. By the min–max principle `sᵢ(Tᵐ) ≤ ‖(T|W)ᵐ‖`,
and Gelfand's formula applies to `T|W`. The lower bound is by induction on `i`, from the case of
Weyl's majorant theorem `∏_{j≤i} |λ|ⱼ(T)ᵐ ≤ ∏_{j≤i} sⱼ(Tᵐ)`: the factors on the right with
`j < i` are controlled by the induction hypothesis.

## Main results

* `LinearMap.gelfandRadius_toContinuousLinearMap_le`: the Gelfand radius is at most every `c ≥ 0`
  that bounds the moduli of the eigenvalues.
* `LinearMap.prod_eigenvalueModuli_pow_le_prod_singularValues_pow`: for `m ≠ 0`, the inequality
  `(∏_{j<k} |λ|ⱼ(T))ᵐ ≤ ∏_{j<k} sⱼ(Tᵐ)`.
* `LinearMap.tendsto_singularValues_pow_rpow`: **Yamamoto's theorem**.

## References

* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press (1991),
  Theorem 3.3.21, p. 180. The proof there uses compound matrices instead.
-/

public section

open Filter Finset Module Topology

namespace LinearMap

/-- If every eigenvalue of an endomorphism of a finite-dimensional complex normed space has modulus
at most `c`, with `0 ≤ c`, then the limit `gelfandRadius` of `‖T ^ m‖ ^ (1 / m)` is at most `c`. -/
theorem gelfandRadius_toContinuousLinearMap_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ μ ∈ T.charpoly.roots, ‖μ‖ ≤ c) :
    gelfandRadius (Module.End.toContinuousLinearMap V T) ≤ c := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  rw [← ENNReal.ofReal_le_ofReal_iff hc, ← spectrum.spectralRadius_eq_gelfandRadius]
  refine iSup₂_le fun μ hμ ↦ ?_
  obtain rfl | hμ := mem_quasispectrum_iff.1 hμ
  · simp
  rw [AlgEquiv.spectrum_eq, Module.End.mem_spectrum_iff_isRoot_charpoly] at hμ
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h μ ((Polynomial.mem_roots T.charpoly_monic.ne_zero).2 hμ))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (T : E →ₗ[ℂ] E)

/-- Weyl's majorant theorem for powers: for `m ≠ 0`, the `m`-th power of the product of the `k`
largest eigenvalue moduli of `T` is at most the product of the `k` largest singular values of
`T ^ m`. -/
theorem prod_eigenvalueModuli_pow_le_prod_singularValues_pow (k : ℕ) {m : ℕ} (hm : m ≠ 0) :
    (∏ i ∈ Finset.range k, T.eigenvalueModuli i) ^ m ≤
      ∏ i ∈ Finset.range k, (T ^ m).singularValues i := by
  rcases le_or_gt k (finrank ℂ E) with hk | hk
  · obtain ⟨V, hV, hfin, h⟩ := T.exists_prod_eigenvalueModuli_eq_norm_det_restrict hk
    rw [h, ← norm_pow, ← map_pow, Module.End.pow_restrict m hV, ← hfin]
    exact (T ^ m).norm_det_restrict_le _
  · -- Past the dimension the left side has the factor `|λ|_{dim E} = 0`.
    rw [prod_eq_zero (Finset.mem_range.2 hk) (T.eigenvalueModuli_of_finrank_le le_rfl),
      zero_pow hm]
    exact prod_nonneg fun i _ ↦ (T ^ m).singularValues_nonneg i

/-- The `m`-th roots of the singular values of `T ^ m` are nonnegative. -/
private theorem singularValues_pow_rpow_nonneg (m j : ℕ) :
    0 ≤ (T ^ m).singularValues j ^ (1 / (m : ℝ)) :=
  Real.rpow_nonneg ((T ^ m).singularValues_nonneg j) _

/-- The lower bound for `sᵢ(Tᵐ)^(1/m)` from Weyl's inequality for `T ^ m`, in terms of the singular
values with smaller index. -/
private theorem prod_eigenvalueModuli_div_le_singularValues_pow_rpow (i : ℕ) {m : ℕ}
    (hm : m ≠ 0) :
    (∏ j ∈ Finset.range (i + 1), T.eigenvalueModuli j) /
        ∏ j ∈ Finset.range i, (T ^ m).singularValues j ^ (1 / (m : ℝ)) ≤
      (T ^ m).singularValues i ^ (1 / (m : ℝ)) := by
  refine div_le_of_le_mul₀ (prod_nonneg fun j _ ↦ T.singularValues_pow_rpow_nonneg m j)
    (T.singularValues_pow_rpow_nonneg m i) ?_
  rw [mul_comm, ← prod_range_succ (fun j ↦ (T ^ m).singularValues j ^ (1 / (m : ℝ))),
    Real.finsetProd_rpow _ _ fun j _ ↦ (T ^ m).singularValues_nonneg j, one_div]
  refine (Real.le_rpow_inv_iff_of_pos (prod_nonneg fun j _ ↦ T.eigenvalueModuli_nonneg j)
    (prod_nonneg fun j _ ↦ (T ^ m).singularValues_nonneg j) (by positivity)).2 ?_
  rw [Real.rpow_natCast]
  exact T.prod_eigenvalueModuli_pow_le_prod_singularValues_pow (i + 1) hm

/-- The upper half of Yamamoto's theorem: for `m ≠ 0`, `sᵢ(Tᵐ)^(1/m)` is bounded by a sequence
whose limit is at most the `i`-th eigenvalue modulus of `T`. -/
private theorem exists_tendsto_singularValues_pow_rpow_le (i : ℕ) :
    ∃ (b : ℕ → ℝ) (r : ℝ), Tendsto b atTop (𝓝 r) ∧ r ≤ T.eigenvalueModuli i ∧
      ∀ m : ℕ, m ≠ 0 → (T ^ m).singularValues i ^ (1 / (m : ℝ)) ≤ b m := by
  rcases le_or_gt (finrank ℂ E) i with hi | hi
  · refine ⟨fun _ ↦ 0, 0, tendsto_const_nhds, T.eigenvalueModuli_nonneg i, fun m hm ↦ ?_⟩
    rw [(T ^ m).singularValues_of_finrank_le hi, Real.zero_rpow (by positivity)]
  obtain ⟨W, hW, hfin, hroots⟩ := T.exists_invariant_norm_roots_charpoly_restrict_le hi.le
  set R := Module.End.toContinuousLinearMap W (T.restrict hW)
  refine ⟨_, _, tendsto_gelfandRadius R,
    (T.restrict hW).gelfandRadius_toContinuousLinearMap_le (T.eigenvalueModuli_nonneg i) hroots,
    fun m _ ↦ ?_⟩
  rw [one_div]
  refine Real.rpow_le_rpow ((T ^ m).singularValues_nonneg i) ?_ (inv_nonneg.2 m.cast_nonneg)
  -- `T ^ m` is bounded by `‖R ^ m‖` on `W`, which has codimension `i`.
  refine (T ^ m).singularValues_le_of_forall_mem_norm_apply_le (norm_nonneg _) hfin.ge
    fun x hx ↦ ?_
  have hRx : (((R ^ m) ⟨x, hx⟩ : W) : E) = (T ^ m) x := by
    rw [← map_pow, Module.End.pow_restrict m hW]
    -- both sides are the value at `x` of the restriction of `T ^ m` to `W`
    rfl
  simpa [hRx] using (R ^ m).le_opNorm ⟨x, hx⟩

/-- **Yamamoto's theorem.** For every `i`, the `i`-th singular value of `T ^ m` raised to the
power `1 / m` tends to the `i`-th eigenvalue modulus of `T` as `m → ∞`. -/
theorem tendsto_singularValues_pow_rpow (i : ℕ) :
    Tendsto (fun m : ℕ ↦ (T ^ m).singularValues i ^ (1 / (m : ℝ))) atTop
      (𝓝 (T.eigenvalueModuli i)) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    -- A lower bound with limit `|λ|ᵢ(T)`: `0` if `|λ|ᵢ(T) = 0`, else from Weyl's inequality.
    obtain ⟨a, ha, hab⟩ : ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (T.eigenvalueModuli i)) ∧
        ∀ m ≠ 0, a m ≤ (T ^ m).singularValues i ^ (1 / (m : ℝ)) := by
      rcases (T.eigenvalueModuli_nonneg i).eq_or_lt with h0 | h0
      · exact ⟨fun _ ↦ 0, h0 ▸ tendsto_const_nhds, fun m _ ↦ T.singularValues_pow_rpow_nonneg m i⟩
      refine ⟨_, ?_, fun m hm ↦ T.prod_eigenvalueModuli_div_le_singularValues_pow_rpow i hm⟩
      have hpos : ∏ j ∈ Finset.range i, T.eigenvalueModuli j ≠ 0 := (prod_pos fun j hj ↦
        h0.trans_le (T.eigenvalueModuli_antitone (Finset.mem_range.1 hj).le)).ne'
      have hquot : (∏ j ∈ Finset.range (i + 1), T.eigenvalueModuli j) /
          ∏ j ∈ Finset.range i, T.eigenvalueModuli j = T.eigenvalueModuli i := by
        rw [prod_range_succ, mul_div_cancel_left₀ _ hpos]
      rw [← hquot]
      exact tendsto_const_nhds.div
        (tendsto_finsetProd _ fun j hj ↦ ih j (Finset.mem_range.1 hj)) hpos
    obtain ⟨b, r, hb, hr, hsb⟩ := T.exists_tendsto_singularValues_pow_rpow_le i
    have hab' := (eventually_ne_atTop 0).mono hab
    have hsb' := (eventually_ne_atTop 0).mono hsb
    have hr' : r = T.eigenvalueModuli i := hr.antisymm
      (le_of_tendsto_of_tendsto ha hb (hab'.and hsb' |>.mono fun m hm ↦ hm.1.trans hm.2))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ha (hr' ▸ hb) hab' hsb'

end LinearMap
