/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
public import TauCeti.LinearAlgebra.Charpoly.EigenvalueModuli
import TauCeti.Analysis.Normed.Algebra.GelfandRadius
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.FiniteDimensional

/-!
# Yamamoto's theorem

For an endomorphism `T` of a finite-dimensional complex inner product space, the `m`-th roots
of the singular values of the powers `Tᵐ` converge to the eigenvalue moduli of `T`:
`sᵢ(Tᵐ)^(1/m) → |λ|ᵢ(T)` as `m → ∞`, for every `i`. For `i = 0` this is Gelfand's spectral radius
formula `‖Tᵐ‖^(1/m) → ρ(T)`; for general `i` the singular values `sᵢ(Tᵐ)` are compared with norms
of powers of the restrictions of `T` to invariant subspaces.

Order the eigenvalues of `T` by decreasing modulus. Schur triangularization gives an invariant
subspace `W` of codimension `i` carrying the eigenvalues `λᵢ, …, λ_{n-1}`, and an invariant
subspace `V` of dimension `i + 1` carrying `λ₀, …, λᵢ`.

* Upper bound: every subspace of codimension `i` bounds `sᵢ(Tᵐ)` by the norm of `Tᵐ` on it
  (the orthogonal-tail bound for approximation numbers), so `sᵢ(Tᵐ) ≤ ‖(T|_W)ᵐ‖`. The spectral
  radius of `T|_W` is at most `|λ|ᵢ(T)`, and Gelfand's formula for `T|_W` bounds the `m`-th roots
  from above in the limit.
* Lower bound: if `|λ|ᵢ(T) > 0`, then `T|_V` is invertible, `‖x‖ ≤ ‖(T|_V)⁻ᵐ‖ ‖Tᵐ x‖` on `V`, and
  Courant–Fischer for singular values gives `1 ≤ ‖(T|_V)⁻ᵐ‖ sᵢ(Tᵐ)`. The spectral radius of
  `(T|_V)⁻¹` is at most `|λ|ᵢ(T)⁻¹`, and Gelfand's formula for it bounds the `m`-th roots from
  below in the limit.

Horn and Johnson argue through compound matrices instead; the argument here needs only the
invariant subspaces and Gelfand's formula.

## Main results

* `LinearMap.tendsto_singularValues_pow_rpow`: **Yamamoto's theorem**.

## References

* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press (1991),
  Theorem 3.3.21, p. 180.
* T. Yamamoto, *On the extreme values of the roots of matrices*, J. Math. Soc. Japan 19 (1967),
  173–178.
-/

public section

open Module Filter Topology Polynomial

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (T : E →ₗ[ℂ] E)

/-- The upper half of Yamamoto's theorem: for `a > |λ|ᵢ(T)`, eventually `sᵢ(Tᵐ)^(1/m) < a`. -/
private theorem eventually_singularValues_pow_rpow_lt {i : ℕ} {a : ℝ}
    (ha : T.eigenvalueModuli i < a) :
    ∀ᶠ m : ℕ in atTop, (T ^ m).singularValues i ^ (1 / (m : ℝ)) < a := by
  obtain ⟨W, hW, hfin, hroots⟩ :=
    T.exists_invariant_finrank_eq_forall_norm_le_eigenvalueModuli i
  set S : W →L[ℂ] W := toContinuousLinearMap (T.restrict hW)
  -- every eigenvalue of `T|_W` has modulus at most `|λ|ᵢ(T) < a`
  have hS : ∀ z ∈ spectrum ℂ S, ‖z‖ ≤ T.eigenvalueModuli i := fun z hz ↦ by
    rw [S.mem_spectrum_iff_mem_roots_charpoly, coe_toContinuousLinearMap] at hz
    exact hroots z hz
  -- the orthogonal complement of `W` has dimension `i`
  have hWc : Module.rank ℂ Wᗮ ≤ i := by
    have := W.finrank_add_finrank_orthogonal
    rw [← finrank_eq_rank]
    exact_mod_cast (by omega : finrank ℂ Wᗮ ≤ i)
  filter_upwards [TauCeti.eventually_norm_pow_one_div_lt_of_forall_norm_le S
    (T.eigenvalueModuli_nonneg i) hS ha] with m hm
  refine lt_of_le_of_lt (Real.rpow_le_rpow ((T ^ m).singularValues_nonneg i) ?_
    (by positivity)) hm
  -- `sᵢ(Tᵐ)` is at most the norm of `Tᵐ` on `W = Wᗮᗮ`, which is that of `(T|_W)ᵐ`
  set Tm : E →L[ℂ] E := toContinuousLinearMap (T ^ m)
  have h := Tm.singularValue_le_nnnorm_comp_orthogonal hWc
  rw [← NNReal.coe_le_coe, Tm.singularValue_eq_linearMap_singularValues,
    coe_toContinuousLinearMap, coe_nnNorm] at h
  refine h.trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (S ^ m)) fun y ↦ ?_)
  have hy : (y : E) ∈ W := W.orthogonal_orthogonal.le y.property
  calc ‖(Tm ∘L Wᗮᗮ.subtypeL) y‖ = ‖(S ^ m) ⟨y, hy⟩‖ := by
        rw [← Submodule.norm_coe, toContinuousLinearMap_restrict_pow_apply]
        simp [Tm]
    _ ≤ ‖S ^ m‖ * ‖(⟨y, hy⟩ : W)‖ := (S ^ m).le_opNorm _
    _ = ‖S ^ m‖ * ‖y‖ := by simp

/-- The lower half of Yamamoto's theorem: for `0 < a < |λ|ᵢ(T)`, eventually `a < sᵢ(Tᵐ)^(1/m)`. -/
private theorem eventually_lt_singularValues_pow_rpow {i : ℕ} (hi : i < finrank ℂ E) {a : ℝ}
    (ha₀ : 0 < a) (ha : a < T.eigenvalueModuli i) :
    ∀ᶠ m : ℕ in atTop, a < (T ^ m).singularValues i ^ (1 / (m : ℝ)) := by
  have hμ : 0 < T.eigenvalueModuli i := ha₀.trans ha
  obtain ⟨V, hV, hfin, hroots⟩ :=
    T.exists_invariant_finrank_eq_forall_eigenvalueModuli_le_norm hi
  set R : V →L[ℂ] V := toContinuousLinearMap (T.restrict hV)
  have hmem : ∀ z ∈ spectrum ℂ R, T.eigenvalueModuli i ≤ ‖z‖ := fun z hz ↦ by
    rw [R.mem_spectrum_iff_mem_roots_charpoly, coe_toContinuousLinearMap] at hz
    exact hroots z hz
  -- `0` is not an eigenvalue of `T|_V`, so `T|_V` is invertible
  have hR : IsUnit R :=
    (spectrum.zero_notMem_iff ℂ).1 fun h ↦ by simpa using hμ.trans_le (hmem 0 h)
  set S : V →L[ℂ] V := ↑hR.unit⁻¹
  -- every eigenvalue of `(T|_V)⁻¹` has modulus at most `|λ|ᵢ(T)⁻¹ < a⁻¹`
  have hS : ∀ z ∈ spectrum ℂ S, ‖z‖ ≤ (T.eigenvalueModuli i)⁻¹ := fun z hz ↦ by
    rw [← spectrum.map_inv, Set.mem_inv] at hz
    have h := hmem _ hz
    rw [norm_inv] at h
    exact (le_inv_comm₀ hμ (inv_pos.1 (hμ.trans_le h))).1 h
  filter_upwards [TauCeti.eventually_norm_pow_one_div_lt_of_forall_norm_le S
    (inv_nonneg.2 hμ.le) hS ((inv_lt_inv₀ hμ ha₀).2 ha)] with m hm
  -- `1 ≤ ‖Sᵐ‖ sᵢ(Tᵐ)`, from a unit vector `x ∈ V` with `‖Tᵐ x‖ ≤ sᵢ(Tᵐ)`
  obtain ⟨x, hxV, hx1, hx⟩ :=
    (T ^ m).exists_unit_vector_norm_apply_le_singularValues V hfin.ge
  have hSR : S ^ m * R ^ m = 1 := by
    have hc : Commute S R := by rw [Commute, SemiconjBy, hR.val_inv_mul, hR.mul_val_inv]
    rw [← hc.mul_pow, hR.val_inv_mul, one_pow]
  have h1 : 1 ≤ ‖S ^ m‖ * (T ^ m).singularValues i :=
    calc (1 : ℝ) = ‖(⟨x, hxV⟩ : V)‖ := hx1.symm
      _ = ‖(S ^ m) ((R ^ m) ⟨x, hxV⟩)‖ := by rw [← mul_apply_eq_comp, hSR, one_apply_eq_self]
      _ ≤ ‖S ^ m‖ * ‖(R ^ m) ⟨x, hxV⟩‖ := (S ^ m).le_opNorm _
      _ = ‖S ^ m‖ * ‖(T ^ m) x‖ := by
        rw [← Submodule.norm_coe, toContinuousLinearMap_restrict_pow_apply]
      _ ≤ ‖S ^ m‖ * (T ^ m).singularValues i := by gcongr
  -- take `m`-th roots and compare with `‖Sᵐ‖^(1/m) < a⁻¹`
  have h1m := Real.rpow_le_rpow zero_le_one h1 (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
  rw [Real.one_rpow, Real.mul_rpow (norm_nonneg (S ^ m)) ((T ^ m).singularValues_nonneg i)] at h1m
  by_contra! hle
  have hpos := Real.rpow_nonneg (norm_nonneg (S ^ m)) (1 / (m : ℝ))
  refine h1m.not_gt ?_
  calc ‖S ^ m‖ ^ (1 / (m : ℝ)) * (T ^ m).singularValues i ^ (1 / (m : ℝ))
      ≤ ‖S ^ m‖ ^ (1 / (m : ℝ)) * a := mul_le_mul_of_nonneg_left hle hpos
    _ < a⁻¹ * a := mul_lt_mul_of_pos_right hm ha₀
    _ = 1 := inv_mul_cancel₀ ha₀.ne'

/-- **Yamamoto's theorem.** For every `i`, `sᵢ(Tᵐ)^(1/m)` tends to the `i`-th eigenvalue modulus
`|λ|ᵢ(T)` as `m → ∞`. -/
theorem tendsto_singularValues_pow_rpow (i : ℕ) :
    Tendsto (fun m : ℕ ↦ (T ^ m).singularValues i ^ (1 / (m : ℝ))) atTop
      (𝓝 (T.eigenvalueModuli i)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ T.eventually_singularValues_pow_rpow_lt ha⟩
  rcases (T.eigenvalueModuli_nonneg i).eq_or_lt with hμ | hμ
  · exact Eventually.of_forall fun m ↦ (hμ ▸ ha).trans_le
      (Real.rpow_nonneg ((T ^ m).singularValues_nonneg i) _)
  · -- a positive eigenvalue modulus has its index below the dimension
    have hi : i < finrank ℂ E :=
      lt_of_not_ge fun hi ↦ hμ.ne' (T.eigenvalueModuli_of_finrank_le hi)
    obtain ⟨b, hb, hbμ⟩ := exists_between (max_lt ha hμ)
    exact (T.eventually_lt_singularValues_pow_rpow hi ((le_max_right _ _).trans_lt hb) hbμ).mono
      fun _ hm ↦ ((le_max_left _ _).trans_lt hb).trans hm

end LinearMap
