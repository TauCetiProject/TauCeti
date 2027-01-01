/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Topology.Algebra.Module.Equiv.Pi
public import TauCeti.Topology.Algebra.Module.Equiv.SMul
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Real.Sqrt

/-!
# Normalizing continuous linear equivalences

The file also bounds the inverse of a continuous linear equivalence from a quadratic lower
bound on the equivalence itself. `ContinuousLinearEquiv.isBounded_image_iff` shows that
continuous semilinear equivalences over isometrically isomorphic fields preserve and reflect
norm-bounded sets, using their Lipschitz bounds in both directions. A linear isometric change of
coordinates preserves a pointwise inverse bound (`ContinuousLinearEquiv.norm_symm_conj_apply_le`).

Rescaling a continuous linear equivalence `T` between normed spaces by a nonzero scalar does not
change `‖T‖ * ‖T⁻¹‖`. Using Mathlib's `rescale_to_shell`, every equivalence
can be rescaled to have norm at most `1`, with its inverse then of norm at most
`‖c‖ * ‖T‖ * ‖T⁻¹‖` for any scalar `c` with `1 < ‖c‖`. This bounds both operators at once, as
needed in compactness arguments over the set of equivalences.

For finite index types `S` and `T`, the splitting `ContinuousLinearEquiv.sumPiEquivProdPi` of a
family indexed by `S ⊕ T` into its restrictions to `S` and to `T` preserves the sup norms
(`ContinuousLinearEquiv.norm_sumPiEquivProdPi_apply`), so it and its inverse have operator norm
at most `1`.

For two continuous linear equivalences `e` and `e'`, the resolvent identity
`e⁻¹ - e'⁻¹ = e⁻¹ (e' - e) e'⁻¹` bounds the difference of the inverses by `‖e⁻¹‖ ‖e' - e‖ ‖e'⁻¹‖`
(`ContinuousLinearEquiv.norm_coe_symm_sub_coe_symm_le`, the equivalence form of
`ContinuousLinearMap.IsInvertible.norm_inverse_sub_inverse_le`): under uniform bounds on the
inverses, inversion is Lipschitz, as in the dependence of the solution operator of a linear problem
on its coefficients. A map read as a continuous linear map `L` through equivalences `e₁` and `e₂`
is bounded by `‖e₂⁻¹‖ ‖L‖ ‖e₁‖` (`ContinuousLinearEquiv.norm_apply_le_of_apply_eq`).

A continuous linear map `T` with `a ‖x‖ ≤ ‖T x‖ ≤ b ‖x‖`, where `0 < a`, is an equivalence onto its
range, of norm at most `b` and with inverse of norm at most `a⁻¹`
(`ContinuousLinearMap.exists_equiv_range_norm_le`).
-/

public section

namespace ContinuousLinearEquiv

/-- A continuous semilinear equivalence over isometrically isomorphic nontrivially normed fields
preserves and reflects norm-bounded sets. -/
@[simp]
theorem isBounded_image_iff {K L E F : Type*} [NontriviallyNormedField K]
    [NontriviallyNormedField L] [SeminormedAddCommGroup E] [NormedSpace K E]
    [SeminormedAddCommGroup F] [NormedSpace L F] {σ : K →+* L} {τ : L →+* K}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] [RingHomIsometric σ]
    (e : E ≃SL[σ] F) {s : Set E} :
    Bornology.IsBounded (e '' s) ↔ Bornology.IsBounded s := by
  have : RingHomIsometric τ := RingHomIsometric.inv σ
  refine ⟨fun h ↦ ?_, e.lipschitzWith.isBounded_image⟩
  simpa only [e.symm_image_image] using e.symm.lipschitzWith.isBounded_image h

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Given a scalar with `1 < ‖c‖`, every continuous linear equivalence `T` can be rescaled, without
changing `‖T‖ * ‖T⁻¹‖`, to have norm at most `1` and inverse of norm at most
`‖c‖ * ‖T‖ * ‖T⁻¹‖`. -/
theorem exists_norm_le_one_and_norm_symm_le {c : 𝕜} (hc : 1 < ‖c‖)
    (T : E ≃L[𝕜] F) :
    ∃ U : E ≃L[𝕜] F, ‖(U : E →L[𝕜] F)‖ ≤ 1 ∧
      ‖(U.symm : F →L[𝕜] E)‖ ≤ ‖c‖ * (‖(T : E →L[𝕜] F)‖ * ‖(T.symm : F →L[𝕜] E)‖) ∧
      ‖(U : E →L[𝕜] F)‖ * ‖(U.symm : F →L[𝕜] E)‖ =
        ‖(T : E →L[𝕜] F)‖ * ‖(T.symm : F →L[𝕜] E)‖ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : Subsingleton F := T.toEquiv.symm.subsingleton
    refine ⟨T, ?_, ?_, ?_⟩ <;>
      simp [ContinuousLinearMap.opNorm_subsingleton]
  have hT : (T : E →L[𝕜] F) ≠ 0 := fun h ↦ by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact hx (T.injective (by simpa using congr($h x)))
  obtain ⟨d, hd, hlt, hge, -⟩ := rescale_to_shell hc one_pos hT
  obtain ⟨U, hU, hUs⟩ := T.exists_coe_eq_smul hd
  have hd' : 0 < ‖d‖ := norm_pos_iff.2 hd
  rw [norm_smul] at hlt hge
  refine ⟨U, by rw [hU, norm_smul]; exact hlt.le, ?_, ?_⟩
  · rw [hUs, norm_smul, norm_inv, ← mul_assoc]
    gcongr
    rw [inv_le_iff_one_le_mul₀ hd']
    calc 1 = ‖c‖ * ‖c‖⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
      _ ≤ ‖c‖ * (‖d‖ * ‖(T : E →L[𝕜] F)‖) := by gcongr; simpa [one_div] using hge
      _ = _ := by ring
  · rw [hU, hUs, norm_smul, norm_smul, norm_inv]
    field_simp

section SumPi

variable {S T : Type*} [Fintype S] [Fintype T] {A : S ⊕ T → Type*}
  [∀ st, SeminormedAddCommGroup (A st)]

/-- Splitting a family indexed by `S ⊕ T` into its restrictions to `S` and to `T` preserves the
sup norm. -/
theorem norm_sumPiEquivProdPi_apply (R : Type*) [Semiring R] [∀ st, Module R (A st)]
    (x : (st : S ⊕ T) → A st) : ‖sumPiEquivProdPi R S T A x‖ = ‖x‖ := by
  rw [sumPiEquivProdPi_apply, Prod.norm_def]
  refine le_antisymm (max_le ?_ ?_) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun st ↦ ?_)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun s ↦ norm_le_pi_norm x _
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun t ↦ norm_le_pi_norm x _
  · cases st with
    | inl s => exact (norm_le_pi_norm (fun s ↦ x (.inl s)) s).trans (le_max_left _ _)
    | inr t => exact (norm_le_pi_norm (fun t ↦ x (.inr t)) t).trans (le_max_right _ _)

/-- Gluing a family on `S` and a family on `T` into a family on `S ⊕ T` preserves the sup norm. -/
theorem norm_sumPiEquivProdPi_symm_apply (R : Type*) [Semiring R] [∀ st, Module R (A st)]
    (p : ((s : S) → A (.inl s)) × ((t : T) → A (.inr t))) :
    ‖(sumPiEquivProdPi R S T A).symm p‖ = ‖p‖ := by
  rw [← norm_sumPiEquivProdPi_apply R, apply_symm_apply]

variable [∀ st, NormedSpace 𝕜 (A st)]

/-- The splitting `sumPiEquivProdPi` has operator norm at most `1`. -/
theorem opNorm_sumPiEquivProdPi_le :
    ‖(sumPiEquivProdPi 𝕜 S T A :
      ((st : S ⊕ T) → A st) →L[𝕜] ((s : S) → A (.inl s)) × ((t : T) → A (.inr t)))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [coe_coe, norm_sumPiEquivProdPi_apply, one_mul]

/-- The inverse of the splitting `sumPiEquivProdPi` has operator norm at most `1`. -/
theorem opNorm_sumPiEquivProdPi_symm_le :
    ‖((sumPiEquivProdPi 𝕜 S T A).symm :
      ((s : S) → A (.inl s)) × ((t : T) → A (.inr t)) →L[𝕜] (st : S ⊕ T) → A st)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
    rw [coe_coe, norm_sumPiEquivProdPi_symm_apply, one_mul]

end SumPi

end ContinuousLinearEquiv

namespace ContinuousLinearEquiv

variable {𝕜 E F : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
  [SeminormedAddCommGroup F] [Module 𝕜 F]

/-- A quadratic lower bound `λ ‖y‖ ^ 2 ≤ ‖e y‖ ^ 2` with `0 < λ` on a continuous linear
equivalence `e` bounds its inverse: `‖e⁻¹ x‖ ≤ ‖x‖ / √λ`. -/
theorem norm_symm_apply_le_inv_sqrt_mul_norm (e : E ≃L[𝕜] F) {lam : ℝ} (hlam : 0 < lam)
    (h : ∀ y, lam * ‖y‖ ^ 2 ≤ ‖e y‖ ^ 2) (x : F) : ‖e.symm x‖ ≤ (√lam)⁻¹ * ‖x‖ := by
  -- `√λ ‖y‖ ≤ ‖e y‖`, applied to `y = e⁻¹ x`.
  have hx := h (e.symm x)
  rw [e.apply_symm_apply] at hx
  have hsq : ‖e.symm x‖ ^ 2 ≤ lam⁻¹ * ‖x‖ ^ 2 := by
    rw [inv_mul_eq_div, le_div_iff₀ hlam, mul_comm]
    exact hx
  rw [← Real.sqrt_inv]
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq
    (by rw [Real.sqrt_mul_sq, abs_norm])

/-- Conjugating a continuous linear automorphism by a linear isometric equivalence preserves
any pointwise norm bound on its inverse. -/
theorem norm_symm_conj_apply_le (e : E ≃L[𝕜] E) (j : E ≃ₗᵢ[𝕜] F) {C : ℝ}
    (h : ∀ x, ‖e.symm x‖ ≤ C * ‖x‖) (y : F) :
    ‖((j.toContinuousLinearEquiv.symm.trans e).trans j.toContinuousLinearEquiv).symm y‖ ≤
      C * ‖y‖ := by
  simpa only [symm_trans_apply, symm_symm, LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map]
    using h (j.symm y)

end ContinuousLinearEquiv

namespace ContinuousLinearEquiv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The affine map `z ↦ x + L⁻¹ (t • z)` sends a subset of the unit ball into the ball of radius
`R` around `x` as soon as `t ‖L⁻¹‖ < R`. -/
theorem image_add_symm_smul_subset_ball (L : E ≃L[ℝ] F) (x : E) {t R : ℝ} (ht : 0 ≤ t)
    (htR : t * ‖(L.symm : F →L[ℝ] E)‖ < R) {S : Set F} (hS : S ⊆ Metric.ball 0 1) :
    (fun z ↦ x + L.symm (t • z)) '' S ⊆ Metric.ball x R := by
  rintro _ ⟨z, hz, rfl⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 (hS hz)
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  calc ‖L.symm (t • z)‖
      ≤ ‖(L.symm : F →L[ℝ] E)‖ * ‖t • z‖ := (L.symm : F →L[ℝ] E).le_opNorm _
    _ = t * ‖(L.symm : F →L[ℝ] E)‖ * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg ht]; ring
    _ ≤ t * ‖(L.symm : F →L[ℝ] E)‖ := mul_le_of_le_one_right (by positivity) hz1.le
    _ < R := htR

end ContinuousLinearEquiv

namespace ContinuousLinearEquiv

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The inverses of two continuous linear equivalences differ in operator norm by at most
`‖e⁻¹‖ ‖e' - e‖ ‖e'⁻¹‖`: the equivalence form of
`ContinuousLinearMap.IsInvertible.norm_inverse_sub_inverse_le`. With uniform bounds on the
inverses, inversion is thus Lipschitz on a family of equivalences. -/
theorem norm_coe_symm_sub_coe_symm_le (e e' : E ≃L[𝕜] F) :
    ‖(e.symm : F →L[𝕜] E) - e'.symm‖ ≤
      ‖(e.symm : F →L[𝕜] E)‖ * ‖(e' : E →L[𝕜] F) - (e : E →L[𝕜] F)‖ * ‖(e'.symm : F →L[𝕜] E)‖ := by
  simpa only [ContinuousLinearMap.inverse_equiv] using
    ContinuousLinearMap.IsInvertible.norm_inverse_sub_inverse_le
      (⟨e, rfl⟩ : (e : E →L[𝕜] F).IsInvertible) (⟨e', rfl⟩ : (e' : E →L[𝕜] F).IsInvertible)

/-- Inverses bounded by `C` of two continuous linear equivalences at distance at most `D` are at
distance at most `C D C`, by `ContinuousLinearEquiv.norm_coe_symm_sub_coe_symm_le`. -/
theorem norm_coe_symm_sub_coe_symm_le_of_le {e e' : E ≃L[𝕜] F} {C D : ℝ}
    (he : ‖(e.symm : F →L[𝕜] E)‖ ≤ C) (he' : ‖(e'.symm : F →L[𝕜] E)‖ ≤ C)
    (hD : ‖(e' : E →L[𝕜] F) - (e : E →L[𝕜] F)‖ ≤ D) :
    ‖(e.symm : F →L[𝕜] E) - e'.symm‖ ≤ C * D * C :=
  (e.norm_coe_symm_sub_coe_symm_le e').trans <| mul_le_mul
    (mul_le_mul he hD (norm_nonneg _) ((norm_nonneg _).trans he)) he' (norm_nonneg _)
    (mul_nonneg ((norm_nonneg _).trans he) ((norm_nonneg _).trans hD))

/-- A map `g : E → E'` that reads as a continuous linear map `L : F →L[𝕜] F'` through continuous
linear equivalences `e₁ : E ≃L[𝕜] F` and `e₂ : E' ≃L[𝕜] F'`, that is `e₂ ∘ g = L ∘ e₁`, is bounded
by `‖e₂⁻¹‖ ‖L‖ ‖e₁‖`. -/
theorem norm_apply_le_of_apply_eq {E' F' : Type*} [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F'] {e₁ : E ≃L[𝕜] F} {e₂ : E' ≃L[𝕜] F'}
    {g : E → E'} {L : F →L[𝕜] F'} (hg : ∀ v, e₂ (g v) = L (e₁ v)) (v : E) :
    ‖g v‖ ≤ ‖(e₂.symm : F' →L[𝕜] E')‖ * ‖L‖ * ‖(e₁ : E →L[𝕜] F)‖ * ‖v‖ := by
  have hv : g v = ((e₂.symm : F' →L[𝕜] E').comp (L.comp (e₁ : E →L[𝕜] F))) v :=
    e₂.injective (by simp [hg])
  rw [hv, mul_assoc _ ‖L‖]
  refine (ContinuousLinearMap.le_opNorm _ v).trans ?_
  gcongr
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)

end ContinuousLinearEquiv

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A continuous linear map `T` with `a * ‖x‖ ≤ ‖T x‖ ≤ b * ‖x‖`, where `0 < a`, is a continuous
linear equivalence onto its range, of norm at most `b` and with inverse of norm at most `a⁻¹`.
Neither the spaces nor the field need be complete. -/
theorem exists_equiv_range_norm_le {T : E →L[𝕜] F} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hT : ∀ x, a * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ b * ‖x‖) :
    ∃ e : E ≃L[𝕜] LinearMap.range (T : E →ₗ[𝕜] F), (∀ x, (e x : F) = T x) ∧
      ‖(e : E →L[𝕜] LinearMap.range (T : E →ₗ[𝕜] F))‖ ≤ b ∧
      ‖(e.symm : LinearMap.range (T : E →ₗ[𝕜] F) →L[𝕜] E)‖ ≤ a⁻¹ := by
  have hlow (x : E) : ‖x‖ ≤ a⁻¹ * ‖T x‖ := (le_inv_mul_iff₀ ha).2 (hT x).1
  let e₀ : E ≃ₗ[𝕜] LinearMap.range (T : E →ₗ[𝕜] F) :=
    LinearEquiv.ofInjective (T : E →ₗ[𝕜] F) (injective_of_forall_norm_le hlow)
  have he (x : E) : (e₀ x : F) = T x := by simp [e₀]
  have hto (x : E) : ‖e₀ x‖ ≤ b * ‖x‖ := by simpa [← Submodule.norm_coe, he] using (hT x).2
  have hinv (y : LinearMap.range (T : E →ₗ[𝕜] F)) : ‖e₀.symm y‖ ≤ a⁻¹ * ‖y‖ := by
    obtain ⟨x, rfl⟩ := e₀.surjective y
    simpa [← Submodule.norm_coe, he] using hlow x
  exact ⟨e₀.toContinuousLinearEquivOfBounds b a⁻¹ hto hinv, he,
    opNorm_le_bound _ hb hto, opNorm_le_bound _ (inv_nonneg.2 ha.le) hinv⟩

end ContinuousLinearMap
