/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.LocalExtr
public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Eutactic
public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Hermite.Constant
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.LogDet.TraceInequality
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Continuity

/-!
# Extreme forms and Voronoi's theorem

A positive definite real form is *extreme* when it is a local maximum of the Hermite invariant
`γ(A) = min A / (det A)^{1/n}`, equivalently of the center density. **Voronoi's theorem** says that
a form is extreme if and only if it is perfect and eutactic.

## The argument

The theorem is proved through the first-order condition

```text
(∗)   tr(A⁻¹H) > 0 for every symmetric H ≠ 0 with xᵀHx ≥ 0 for all x ∈ S(A),
```

which is equivalent to `A` being perfect and eutactic
(`TauCeti.PosDefForm.isPerfect_and_isEutactic_iff`).

* If `A` is extreme and `H` is such a direction, then for small `t > 0` the form `A + tH` has
  minimum at least `min A`, because near `A` the minimum is attained on `S(A)`. By the strict
  inequality `log det (A + tH) < log det A + t tr(A⁻¹H)`, a trace `tr(A⁻¹H) ≤ 0` would make the
  determinant smaller than `det A`, and the Hermite invariant larger than `γ(A)`.
* Conversely, scale a form near `A` to a form `B` with `min B = min A`. Then `H = B - A` is
  nonnegative on `S(A)`, and by compactness `(∗)` gives `tr(A⁻¹H) ≥ c‖H‖` with a constant `c > 0`.
  This first-order growth of the determinant dominates the error `o(‖H‖)`, so `det B ≥ det A`.

## Main definitions

* `TauCeti.PosDefForm.IsExtreme`: extreme forms.

## Main results

* `TauCeti.PosDefForm.IsPerfect.isExtreme`: perfect eutactic forms are extreme.
* `TauCeti.PosDefForm.IsExtreme.isPerfect`, `TauCeti.PosDefForm.IsExtreme.isEutactic`: extreme forms
  are perfect and eutactic.
* `TauCeti.PosDefForm.isExtreme_iff`: **Voronoi's theorem**.
* `TauCeti.PosDefForm.isExtreme_iff_forall_trace_pos`: the first-order condition `(∗)`.
* `TauCeti.PosDefForm.isExtreme_iff_isLocalMax_centerDensity`: extreme forms are the local maxima of
  the center density.
* `TauCeti.PosDefForm.IsCritical.isExtreme`: critical forms are extreme.
* `TauCeti.PosDefForm.Similar.isExtreme_iff`: extremality is a similarity invariant.

## References

* G. Voronoi, *Nouvelles applications des paramètres continus à la théorie des formes quadratiques.
  Premier mémoire. Sur quelques propriétés des formes quadratiques positives parfaites*, J. Reine
  Angew. Math. 133 (1908), 97–178.
* A. Ash, *On eutactic forms*, Canad. J. Math. 29 (1977), 1040–1054, §4, Corollary, p. 1052.
* J. Martinet, *Perfect Lattices in Euclidean Spaces*, Grundlehren 327, Springer, 2003, Ch. 3.
-/

public section

open Filter Matrix
open scoped Topology

namespace TauCeti

namespace PosDefForm

variable {n : ℕ}

/-! ### Extreme forms -/

/-- A form is *extreme* when it is a local maximum of the Hermite invariant. -/
def IsExtreme (A : PosDefForm n) : Prop :=
  IsLocalMax hermite A

theorem isExtreme_iff_isLocalMax_hermite (A : PosDefForm n) :
    A.IsExtreme ↔ IsLocalMax hermite A :=
  Iff.rfl

/-- A form is extreme if and only if it is a local maximum of the center density. -/
theorem isExtreme_iff_isLocalMax_centerDensity (A : PosDefForm n) :
    A.IsExtreme ↔ IsLocalMax centerDensity A := by
  rw [isExtreme_iff_isLocalMax_hermite]
  simp only [IsLocalMax, IsMaxFilter]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  refine eventually_congr (Eventually.of_forall fun B ↦ ?_)
  have hn' : 0 < (n : ℝ) / 2 := by positivity
  rw [centerDensity_eq_rpow, centerDensity_eq_rpow, Real.rpow_le_rpow_iff
    (div_nonneg B.hermite_nonneg zero_le_four) (div_nonneg A.hermite_nonneg zero_le_four) hn',
    div_le_div_iff_of_pos_right zero_lt_four]

/-- Critical forms, the global maxima of the Hermite invariant, are extreme. -/
theorem IsCritical.isExtreme {A : PosDefForm n} (hA : A.IsCritical) : A.IsExtreme :=
  A.isExtreme_iff_isLocalMax_hermite.2 <| IsMaxOn.isLocalMax (isMaxOn_univ_iff.2 fun B ↦
    B.hermite_le_hermiteConstant.trans_eq (A.isCritical_iff.1 hA).symm) univ_mem

/-! ### The first-order condition -/

/-- The first-order condition at an extreme form `A`: a nonzero symmetric direction `H` that is
nonnegative on the minimal vectors of `A` has `tr(A⁻¹H) > 0`. -/
theorem IsExtreme.trace_inv_mul_pos {A : PosDefForm n} (hA : A.IsExtreme)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (hH0 : H ≠ 0)
    (hx : ∀ x ∈ A.minimalVectors, 0 ≤ intCast x ⬝ᵥ (H *ᵥ intCast x)) :
    0 < (A.val⁻¹ * H).trace := by
  classical
  have : NeZero n := ⟨by rintro rfl; exact hH0 (Subsingleton.elim _ _)⟩
  by_contra! hle
  -- Move `A` along the line `t ↦ A + tH`, which stays positive definite for small `t`.
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, (A.val + t • H).PosDef :=
    (isOpen_setOf_posDef_add_smul A.val H (isHermitian_iff_isSymm.2 hH)).mem_nhds
      (by simpa using A.prop)
  let B : ℝ → PosDefForm n := fun t ↦
    if h : (A.val + t • H).PosDef then ⟨A.val + t • H, h⟩ else A
  have hB {t : ℝ} (h : (A.val + t • H).PosDef) : (B t).val = A.val + t • H := by simp [B, h]
  have hlim : Tendsto B (𝓝[>] 0) (𝓝 A) := by
    refine (tendsto_subtype_rng.2 ?_).mono_left nhdsWithin_le_nhds
    have hline : Tendsto (fun t : ℝ ↦ A.val + t • H) (𝓝 0) (𝓝 A.val) := by
      have h : Continuous fun t : ℝ ↦ A.val + t • H := by fun_prop
      simpa using h.tendsto 0
    exact hline.congr' (hpos.mono fun t ht ↦ (hB ht).symm)
  have hmax := A.isExtreme_iff_isLocalMax_hermite.1 hA
  rw [IsLocalMax, IsMaxFilter] at hmax
  obtain ⟨μ, hμ, hgap⟩ := A.exists_minimum_lt_eventually_lt_eval
  obtain ⟨t, htmax, htgap, htpos, ht⟩ := ((hlim.eventually hmax).and
    ((hlim.eventually hgap).and ((eventually_nhdsWithin_of_eventually_nhds hpos).and
      eventually_mem_nhdsWithin))).exists
  have ht0 : 0 < t := Set.mem_Ioi.1 ht
  -- The minimum of `A + tH` is at least that of `A`.
  have hmin : A.minimum ≤ (B t).minimum := by
    refine (B t).le_minimum_iff.2 fun x hx0 ↦ ?_
    by_cases hxA : x ∈ A.minimalVectors
    · rw [← ((A.mem_minimalVectors_iff x).1 hxA).2, eval_apply, eval_apply, hB htpos, add_mulVec,
        smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      exact le_add_of_nonneg_right (mul_nonneg ht0.le (hx x hxA))
    · exact hμ.le.trans (htgap x hx0 hxA).le
  -- Its determinant is smaller, by the strict trace inequality for `log det`.
  have hdet : (B t).val.det < A.val.det := by
    have hne : A.val ≠ (B t).val := by simp [hB htpos, ht0.ne', hH0]
    have hlt := ((B t).prop.log_re_det_add_card_le_log_re_det_add_re_trace_mul_inv A.prop).lt_of_ne
      (((B t).prop.log_re_det_add_card_eq_log_re_det_add_re_trace_mul_inv_iff A.prop).not.2 hne)
    simp only [RCLike.re_to_real] at hlt
    have htr : ((B t).val * A.val⁻¹).trace = n + t * (A.val⁻¹ * H).trace := by
      rw [hB htpos, add_mul, trace_add, mul_nonsing_inv _ A.prop.det_pos.ne'.isUnit, trace_one,
        smul_mul_assoc, trace_smul, trace_mul_comm H, Fintype.card_fin, smul_eq_mul]
    rw [htr, Fintype.card_fin] at hlt
    refine (Real.log_lt_log_iff (B t).prop.det_pos A.prop.det_pos).1 ?_
    linarith [mul_nonpos_of_nonneg_of_nonpos ht0.le hle]
  exact (hermite_lt_hermite hmin hdet).not_ge htmax

open scoped Matrix.Norms.Operator in
/-- If the trace `tr(A⁻¹H)` is positive on the nonzero symmetric matrices `H` that are nonnegative
on the minimal vectors of `A`, then on all such symmetric matrices it is bounded below by a fixed
positive multiple of `‖H‖`. -/
private theorem exists_pos_forall_mul_norm_le_trace {A : PosDefForm n}
    (h : ∀ H : Matrix (Fin n) (Fin n) ℝ, H.IsSymm → H ≠ 0 →
      (∀ x ∈ A.minimalVectors, 0 ≤ intCast x ⬝ᵥ (H *ᵥ intCast x)) → 0 < (A.val⁻¹ * H).trace) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : Matrix (Fin n) (Fin n) ℝ, H.IsSymm →
      (∀ x ∈ A.minimalVectors, 0 ≤ intCast x ⬝ᵥ (H *ᵥ intCast x)) →
        c * ‖H‖ ≤ (A.val⁻¹ * H).trace := by
  set K : Set (Matrix (Fin n) (Fin n) ℝ) := {H | H.IsSymm ∧
    ∀ x ∈ A.minimalVectors, 0 ≤ intCast x ⬝ᵥ (H *ᵥ intCast x)}
  have hK : IsClosed K := by
    simp only [K, IsSymm, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_eq continuous_id'.matrix_transpose continuous_id').inter <|
      isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) (by fun_prop)
  have hcomp : IsCompact (Metric.sphere 0 1 ∩ K) := (isCompact_sphere _ _).inter_right hK
  have hcont : Continuous fun H : Matrix (Fin n) (Fin n) ℝ ↦ (A.val⁻¹ * H).trace := by fun_prop
  -- By compactness of the unit sphere, the minimum of `tr(A⁻¹H)` on unit vectors of the cone is
  -- positive.
  obtain ⟨c, hc, hle⟩ : ∃ c : ℝ, 0 < c ∧
      ∀ H ∈ Metric.sphere 0 1 ∩ K, c ≤ (A.val⁻¹ * H).trace := by
    rcases (Metric.sphere 0 1 ∩ K).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨H₀, hH₀, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
      exact ⟨_, h H₀ hH₀.2.1 (ne_zero_of_mem_unit_sphere ⟨H₀, hH₀.1⟩) hH₀.2.2,
        isMinOn_iff.1 hmin⟩
  refine ⟨c, hc, fun H hH hx ↦ ?_⟩
  rcases eq_or_ne H 0 with rfl | hH0
  · simp
  have hnorm : 0 < ‖H‖ := norm_pos_iff.2 hH0
  have := hle (‖H‖⁻¹ • H) ⟨by simp [norm_smul, hnorm.ne'], hH.smul _, fun x hxA ↦ by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (inv_pos.2 hnorm).le (hx x hxA)⟩
  rwa [Matrix.mul_smul, trace_smul, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hnorm] at this

open scoped Matrix.Norms.Operator in
/-- If `tr(A⁻¹H) > 0` for every symmetric matrix `H ≠ 0` with `xᵀHx ≥ 0` for all minimal vectors `x`
of `A`, then `A` has the least determinant among the nearby forms whose values at the minimal
vectors of `A` are at least `min A`. -/
private theorem eventually_det_le_det {A : PosDefForm n}
    (h : ∀ H : Matrix (Fin n) (Fin n) ℝ, H.IsSymm → H ≠ 0 →
      (∀ x ∈ A.minimalVectors, 0 ≤ intCast x ⬝ᵥ (H *ᵥ intCast x)) → 0 < (A.val⁻¹ * H).trace) :
    ∀ᶠ B in 𝓝 A, (∀ x ∈ A.minimalVectors, A.minimum ≤ B.eval (intCast x)) →
      A.val.det ≤ B.val.det := by
  obtain ⟨c, hc, hle⟩ := exists_pos_forall_mul_norm_le_trace h
  have hdet := A.prop.det_pos
  -- The error of the linear approximation of `det` at `A` is at most `c det A ‖B - A‖`.
  have herr := (differentiable_det (𝕜 := ℝ) A.val).hasFDerivAt.isLittleO.def (mul_pos hdet hc)
  filter_upwards [(continuous_subtypeVal (p := fun A : Matrix (Fin n) (Fin n) ℝ ↦
    A.PosDef)).continuousAt.eventually herr] with B hB hx
  have hsymm : (B.val - A.val).IsSymm :=
    isHermitian_iff_isSymm.1 (B.prop.isHermitian.sub A.prop.isHermitian)
  have htr := hle _ hsymm fun x hxA ↦ by
    rw [sub_mulVec, dotProduct_sub, ← eval_apply, ← eval_apply,
      ((A.mem_minimalVectors_iff x).1 hxA).2]
    exact sub_nonneg.2 (hx x hxA)
  have hB' : |B.val.det - A.val.det - A.val.det * (A.val⁻¹ * (B.val - A.val)).trace| ≤
      A.val.det * (c * ‖B.val - A.val‖) := by
    rw [← fderiv_det_apply hdet.ne'.isUnit, ← mul_assoc, ← Real.norm_eq_abs]
    exact hB
  linarith [neg_abs_le (B.val.det - A.val.det - A.val.det * (A.val⁻¹ * (B.val - A.val)).trace),
    mul_le_mul_of_nonneg_left htr hdet.le]

/-- **The first-order criterion for extremality.** A form `A` is extreme if and only if
`tr(A⁻¹H) > 0` for every symmetric matrix `H ≠ 0` with `xᵀHx ≥ 0` for all minimal vectors `x`
of `A`. -/
theorem isExtreme_iff_forall_trace_pos (A : PosDefForm n) :
    A.IsExtreme ↔ ∀ H : Matrix (Fin n) (Fin n) ℝ, H.IsSymm → H ≠ 0 →
      (∀ x ∈ A.minimalVectors, 0 ≤ intCast x ⬝ᵥ (H *ᵥ intCast x)) → 0 < (A.val⁻¹ * H).trace := by
  refine ⟨fun hA H hH hH0 hx ↦ hA.trace_inv_mul_pos hH hH0 hx, fun h ↦ ?_⟩
  rw [isExtreme_iff_isLocalMax_hermite, IsLocalMax, IsMaxFilter]
  rcases eq_or_ne n 0 with rfl | hn
  · exact Eventually.of_forall fun B ↦ by simp
  have : NeZero n := ⟨hn⟩
  -- Scale the forms `B` near `A` to have the same minimum as `A`.
  let Φ : PosDefForm n → PosDefForm n := fun B ↦
    smulPos (A.minimum / B.minimum) (div_pos A.minimum_pos B.minimum_pos) B
  have hΦmin (B : PosDefForm n) : (Φ B).minimum = A.minimum := by
    simp [Φ, div_mul_cancel₀ _ B.minimum_pos.ne']
  have hΦ : Tendsto Φ (𝓝 A) (𝓝 A) := by
    have hcont : Continuous Φ := by
      refine continuous_induced_rng.2 ?_
      simp only [Φ, Function.comp_def, coe_smulPos]
      exact (continuous_const.div continuous_minimum fun B : PosDefForm n ↦ B.minimum_pos.ne').smul
        continuous_subtypeVal
    have hA : Φ A = A := by simp [Φ, div_self A.minimum_pos.ne']
    simpa only [hA] using hcont.tendsto A
  refine (hΦ.eventually (eventually_det_le_det h)).mono fun B hB ↦ ?_
  have hdet := hB fun x hx ↦ (hΦmin B).ge.trans
    ((Φ B).minimum_le_eval ((A.mem_minimalVectors_iff x).1 hx).1)
  calc B.hermite = (Φ B).hermite := by simp only [Φ, hermite_smulPos]
    _ ≤ A.hermite := hermite_le_hermite (hΦmin B).le hdet

/-! ### Voronoi's theorem -/

/-- **Voronoi's theorem**: a form is extreme if and only if it is perfect and eutactic. -/
theorem isExtreme_iff (A : PosDefForm n) : A.IsExtreme ↔ A.IsPerfect ∧ A.IsEutactic := by
  rw [isExtreme_iff_forall_trace_pos, isPerfect_and_isEutactic_iff]

variable {A B : PosDefForm n}

/-- Perfect eutactic forms are extreme. -/
theorem IsPerfect.isExtreme (hA : A.IsPerfect) (hA' : A.IsEutactic) : A.IsExtreme :=
  A.isExtreme_iff.2 ⟨hA, hA'⟩

/-- Extreme forms are perfect. -/
theorem IsExtreme.isPerfect (hA : A.IsExtreme) : A.IsPerfect :=
  (A.isExtreme_iff.1 hA).1

/-- Extreme forms are eutactic. -/
theorem IsExtreme.isEutactic (hA : A.IsExtreme) : A.IsEutactic :=
  (A.isExtreme_iff.1 hA).2

/-- Extremality is a similarity invariant. -/
theorem Similar.isExtreme_iff (h : Similar A B) : A.IsExtreme ↔ B.IsExtreme := by
  rw [A.isExtreme_iff, B.isExtreme_iff, h.isPerfect_iff, h.isEutactic_iff]

@[simp]
theorem isExtreme_actGL_iff (U : GL (Fin n) ℤ) : (actGL U A).IsExtreme ↔ A.IsExtreme :=
  (similar_actGL U A).isExtreme_iff.symm

@[simp]
theorem isExtreme_smulPos_iff (c : ℝ) (hc : 0 < c) :
    (smulPos c hc A).IsExtreme ↔ A.IsExtreme :=
  (similar_smulPos c hc A).isExtreme_iff.symm

/-- The standard form `xᵀx` is extreme exactly in rank at most one. -/
theorem isExtreme_one_iff : IsExtreme (⟨1, .one⟩ : PosDefForm n) ↔ n ≤ 1 := by
  -- The form is eutactic in every rank, but not perfect in rank at least two.
  rw [isExtreme_iff, isPerfect_one_iff, and_iff_left isEutactic_one]

end PosDefForm

end TauCeti
