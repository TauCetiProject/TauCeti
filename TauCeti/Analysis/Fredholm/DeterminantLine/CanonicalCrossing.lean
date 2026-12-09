/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.AlmostComplex
public import TauCeti.Analysis.Fredholm.DeterminantLine.Crossing
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The canonical orientation across a regular crossing

Let `A` be a Fredholm operator intertwining almost complex structures and `B` a compact
perturbation of `A`. The canonical orientation of the determinant line of `B`
(`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`) is the complex orientation of `A`
transported along the segment `A + t (B - A)`, `0 ≤ t ≤ 1`. When every operator of the segment
is bijective its sign is `1`
(`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_of_forall_bijective`).

This file computes the sign when the segment degenerates exactly once, at a regular crossing
`t₀ ∈ (0, 1)`: the crossing map `ker T(t₀) → F ⧸ range T(t₀)`, `v ↦ [(B - A) v]`, of the segment
`T(t) = A + t (B - A)` (`ContinuousLinearMap.parameterToCoker`) is bijective. Then the sign of `B`
is `(-1) ^ k`, where `k = dim ker T(t₀)` (`TauCeti.IsComplexLinearMap.`
`detLineSign_canonicalDetLineOrientation_of_bijective_parameterToCoker`).
Transport from `0` to a point `s ∈ (0, t₀)` stays among invertible operators, so it carries the
complex orientation of `A` to the orientation given by bijectivity (`TauCeti.IsComplexLinearMap.`
`detLineOrientationTransport_rayOfNeZero_detLineCongrOfEq_of_isComplexPositiveDetLine`),
and transport from `s` to `1` across the crossing multiplies the orientation given by
bijectivity by `(-1) ^ k` (`TauCeti.detLineOrientationTransport_rayOfNeZero_eq_neg_one_pow_smul`).

In Taubes's count of pseudoholomorphic curves, this is how a twisted normal operator of a torus
acquires the determinant sign `-1`: its segment from the complex-linear part crosses the
degenerate operators once, with a one-dimensional kernel.

## Main results

* `TauCeti.IsComplexLinearMap.`
  `detLineSign_canonicalDetLineOrientation_of_bijective_parameterToCoker`: across one regular
  crossing with kernel of dimension `k`, the canonical orientation has sign `(-1) ^ k`.
* `ContinuousLinearMap.bijective_parameterToCoker_of_forall_eq_smul`: a crossing of a Fredholm
  operator of index `0` whose kernel is spanned by one vector `w₀` is regular as soon as the
  crossing direction moves `w₀` off the range.

## References

* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc. 27
  (1995), 1–33, §4 (regular crossings).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix A.2 (determinant line bundles).
-/

public section

noncomputable section

open Set Module

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Regular crossings with a one-dimensional kernel.** Let `T` be Fredholm of index `0` with
kernel spanned by `w₀`, and let `K` be an operator with `K w₀ ∉ range T`. Then the crossing map
`ker T → F ⧸ range T`, `v ↦ [K v]`, is bijective: it is injective, and its source and target have
the same dimension. -/
theorem bijective_parameterToCoker_of_forall_eq_smul {T K : E →L[ℝ] F} (hT : T.IsFredholm)
    (hind : T.index = 0) {w₀ : E}
    (hker : ∀ v ∈ LinearMap.ker (T : E →ₗ[ℝ] F), ∃ y : ℝ, v = y • w₀)
    (hK : K w₀ ∉ LinearMap.range (T : E →ₗ[ℝ] F)) :
    Function.Bijective
      (parameterToCoker T (K ∘L (LinearMap.ker (T : E →ₗ[ℝ] F)).subtypeL)) := by
  have := hT.finite_ker
  have := hT.finite_coker
  have hdim := T.index_eq_finrank_sub
  rw [hind] at hdim
  have hinj : Function.Injective
      (parameterToCoker T (K ∘L (LinearMap.ker (T : E →ₗ[ℝ] F)).subtypeL)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    obtain ⟨y, hy⟩ := hker v v.property
    rw [parameterToCoker_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      comp_apply, Submodule.subtypeL_apply, hy, map_smul] at hv
    by_cases hy0 : y = 0
    · exact Subtype.ext (by rw [hy, hy0, zero_smul, Submodule.coe_zero])
    · exact absurd ((Submodule.smul_mem_iff _ hy0).1 hv) hK
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).1 hinj⟩

end ContinuousLinearMap

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {J : AlmostComplexStructure E} {J' : AlmostComplexStructure F} {A B : E →L[ℝ] F}

/-- **The canonical orientation across a regular crossing.** Let `A` intertwine almost complex
structures, be Fredholm, and let `B - A` be compact. Suppose that the segment
`T(t) = A + t (B - A)` is bijective for `t ∈ [0, 1]` except at one `t₀ ∈ (0, 1)`, where the
crossing map `ker T(t₀) → F ⧸ range T(t₀)`, `v ↦ [(B - A) v]`, is bijective. Then the canonical
orientation of the determinant line of `B` has sign `(-1) ^ dim ker T(t₀)`. -/
theorem IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_of_bijective_parameterToCoker
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ t₀ → Function.Bijective ⇑(A + t • (B - A)))
    (hΓ : Function.Bijective (ContinuousLinearMap.parameterToCoker (A + t₀ • (B - A))
      ((B - A) ∘L (LinearMap.ker ((A + t₀ • (B - A) : E →L[ℝ] F) : E →ₗ[ℝ] F)).subtypeL))) :
    (hA.canonicalDetLineOrientation hAF hK).detLineSign =
      (-1) ^ finrank ℝ (LinearMap.ker ((A + t₀ • (B - A) : E →L[ℝ] F) : E →ₗ[ℝ] F)) := by
  have := hAF.finite_ker
  have := hAF.finite_coker
  have hTc : Continuous fun t : ℝ ↦ A + t • (B - A) := by fun_prop
  have hTF (t : ℝ) : (A + t • (B - A)).IsFredholm :=
    hAF.add_of_isCompactOperator (by simpa using hK.smul t)
  -- An intermediate point `s ∈ (0, t₀)`: the segment is invertible on `[0, s]`.
  set s := t₀ / 2 with hs
  have hs0 : 0 < s := by linarith [ht₀.1]
  have hst : s < t₀ := by linarith [ht₀.1]
  have hinv (t : ℝ) (ht : t ∈ uIcc 0 s) : (A + t • (B - A)).IsInvertible := by
    rw [uIcc_of_le hs0.le] at ht
    exact ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.2
      ⟨hTF t, hb t ⟨ht.1, by linarith [ht.2, ht₀.2]⟩ (by linarith [ht.2])⟩
  have hb₁ : Function.Bijective ⇑(A + (1 : ℝ) • (B - A)) :=
    hb 1 (right_mem_Icc.2 zero_le_one) (ht₀.2.ne')
  -- The complex orientation of `A` is that of a complex positive element `z`.
  obtain ⟨z, hz, hz0⟩ := hA.exists_isComplexPositiveDetLine
  rw [canonicalDetLineOrientation_def, hA.complexDetLineOrientation_eq hz hz0,
    Module.Ray.map_apply, Module.Ray.detLineSign_map_detLineCongrOfEq,
    ← detLineOrientationTransport_trans (b := s) hTc.continuousOn hTc.continuousOn
      hTc.continuousOn (fun t _ ↦ hTF t) (fun t _ ↦ hTF t),
    detLineOrientationTransport_rayOfNeZero_detLineCongrOfEq_of_isComplexPositiveDetLine
      hTc.continuousOn hinv _ hz hz0,
    detLineOrientationTransport_rayOfNeZero_eq_neg_one_pow_smul (T' := B - A) hst ht₀.2
      hTc.continuousOn (fun t _ ↦ hTF t)
      (fun t ht htt ↦ hb t ((uIcc_of_le (hst.trans ht₀.2).le ▸ ht).elim
        fun h₁ h₂ ↦ ⟨hs0.le.trans h₁, h₂⟩) htt)
      (by simpa using HasDerivAt.const_add A (HasDerivAt.smul_const (hasDerivAt_id t₀) (B - A))) hΓ]
  -- The orientation given by bijectivity has sign `1`, and `(-1) ^ k` scales it.
  rw [smul_rayOfNeZero, Module.Ray.detLineSign_rayOfNeZero hb₁, Units.smul_def,
    LinearEquiv.map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  simp [sign_pow]

end TauCeti
