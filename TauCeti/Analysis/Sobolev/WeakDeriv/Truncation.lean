/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.PosPart
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Calculus.BumpFunction.TruncatedIdentity
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates
import TauCeti.Analysis.Sobolev.WeakDeriv.DominatedLimit
import TauCeti.Analysis.Sobolev.WeakDeriv.LevelSet.FDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.PointwiseNorm

/-!
# Weak derivatives of truncations

Let `u` and `v` be real functions with weak derivatives `Du` and `Dv` on an open set `Ω` of a
finite-dimensional real normed space `E`, for an additive Haar measure. Then `|u|`, `max u v`,
`min u v`, the positive and negative parts of `u` and the truncations of `u` at constant levels
have the weak derivatives that the classical formulas give where the operation is differentiable:

* `D|u| = sign(u) Du` (`TauCeti.HasWeakFDerivOn.abs`);
* `D(max u v)` is `Du` where `v ≤ u` and `Dv` elsewhere, and `D(min u v)` is `Du` where `u ≤ v` and
  `Dv` elsewhere (`TauCeti.HasWeakFDerivOn.max`, `TauCeti.HasWeakFDerivOn.min`);
* `D(max u c) = 1_{c < u} Du` and `D(min u c) = 1_{u < c} Du`
  (`TauCeti.HasWeakFDerivOn.max_const`, `TauCeti.HasWeakFDerivOn.min_const`), so that
  `D(u⁺) = 1_{0 < u} Du` and `D(u⁻) = -1_{u < 0} Du` (`TauCeti.HasWeakFDerivOn.posPart`,
  `TauCeti.HasWeakFDerivOn.negPart`);
* `D(max a (min u b)) = 1_{a < u < b} Du` (`TauCeti.HasWeakFDerivOn.max_min_const`).

The values chosen on the sets `{u = v}` and `{u = c}` do not matter: two weakly differentiable
functions have the same weak derivative almost everywhere on the set where they agree
(`TauCeti.HasWeakFDerivOn.ae_eq_on_eq`).

## Reconstruction from truncations

Conversely a weak derivative can be reconstructed from truncations. Let `T n : ℝ → ℝ` be equal to
the identity on `[-n, n]` and suppose that every `T n ∘ u` has a weak derivative `Dn n`. These
derivatives agree on the increasing regions `{|u| ≤ n}`, so they determine almost everywhere a
single field `D` (`TauCeti.exists_forall_ae_eq_of_forall_truncation`,
`TauCeti.ae_eq_of_forall_truncation`). If the `T n` are monotone and `u` and `D` are locally
integrable, then `D` is the weak derivative of `u`
(`TauCeti.hasWeakFDerivOn_of_forall_truncation`).

For a map `u` into a finite-dimensional space `F` the same is true with the compactly supported `C¹`
functions `φ : F → ℝ` in place of truncations: if `φ ∘ u` has the weak derivative `Dφ(u) ∘ D` for
every such `φ`, and `u` and `D` are locally integrable, then `D` is the weak derivative of `u`
(`TauCeti.hasWeakFDerivOn_of_forall_hasCompactSupport`). Local integrability cannot be dropped:
`x ↦ x⁻¹` on `ℝ` is not locally integrable, although its compositions with such `φ` are `C¹` up to
the value at `0`.

## References

* A. Convent and J. Van Schaftingen, *Intrinsic colocal weak derivatives and Sobolev spaces
  between manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 16 (2016), for weak derivatives
  detected by compactly supported `C¹` functions on the target.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-! ### Absolute value, maximum and minimum -/

section Lattice

variable {u v : E → ℝ} {Du Dv : E → E →L[ℝ] ℝ}

/-- **The weak derivative of the absolute value** is `sign(u) Du`. -/
protected theorem HasWeakFDerivOn.abs (hu : HasWeakFDerivOn μ Ω u Du) :
    HasWeakFDerivOn μ Ω (fun x ↦ |u x|) fun x ↦ (SignType.sign (u x) : ℝ) • Du x := by
  refine hu.norm.congr_ae_deriv (.of_forall fun x ↦ ?_)
  ext w
  rcases lt_trichotomy (u x) 0 with h | h | h
  · simp [h, abs_of_neg h, h.ne, inv_neg, neg_mul, mul_comm (Du x w)]
  · simp [h]
  · simp [h, abs_of_pos h, h.ne', mul_comm (Du x w)]

/-- **The weak derivative of a maximum** of two functions is the derivative of the larger one. On
`{u = v}` the two derivatives agree almost everywhere. -/
protected theorem HasWeakFDerivOn.max (hu : HasWeakFDerivOn μ Ω u Du)
    (hv : HasWeakFDerivOn μ Ω v Dv) :
    HasWeakFDerivOn μ Ω (fun x ↦ max (u x) (v x)) fun x ↦ if v x ≤ u x then Du x else Dv x := by
  refine (((hu.add hv).add (hu.sub hv).abs).const_smul (2⁻¹ : ℝ)).congr_ae (.of_forall fun x ↦ ?_)
    |>.congr_ae_deriv ?_
  · rcases le_total (u x) (v x) with h | h
    · simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, abs_of_nonpos (sub_nonpos.2 h),
        max_eq_right h, smul_eq_mul]
      ring
    · simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, abs_of_nonneg (sub_nonneg.2 h),
        max_eq_left h, smul_eq_mul]
      ring
  · filter_upwards [hu.ae_eq_on_eq hv] with x hx
    ext w
    rcases lt_trichotomy (u x) (v x) with h | h | h
    · simp [h.not_ge, sign_neg (sub_neg.2 h)]
      ring
    · simp [h, hx h]
      ring
    · simp [h.le, sign_pos (sub_pos.2 h)]
      ring

/-- **The weak derivative of a minimum** of two functions is the derivative of the smaller one. On
`{u = v}` the two derivatives agree almost everywhere. -/
protected theorem HasWeakFDerivOn.min (hu : HasWeakFDerivOn μ Ω u Du)
    (hv : HasWeakFDerivOn μ Ω v Dv) :
    HasWeakFDerivOn μ Ω (fun x ↦ min (u x) (v x)) fun x ↦ if u x ≤ v x then Du x else Dv x := by
  refine (hu.neg.max hv.neg).neg.congr_ae (.of_forall fun x ↦ ?_)
    |>.congr_ae_deriv (.of_forall fun x ↦ ?_)
  · simp [max_neg_neg]
  · by_cases h : u x ≤ v x <;> simp [h]

/-- The weak derivative of `max u c`, for a constant `c`, is `Du` on `{c < u}` and `0` elsewhere. -/
theorem HasWeakFDerivOn.max_const (hu : HasWeakFDerivOn μ Ω u Du) (c : ℝ) :
    HasWeakFDerivOn μ Ω (fun x ↦ max (u x) c) ({x | c < u x}.indicator Du) := by
  refine (hu.max (hasWeakFDerivOn_const c)).congr_ae_deriv ?_
  filter_upwards [hu.ae_eq_zero_on_level_set c] with x hx
  rcases lt_trichotomy (u x) c with h | h | h
  · simp [h.not_ge, h.not_gt]
  · simp [h, hx h]
  · simp [h, h.le]

/-- The weak derivative of `min u c`, for a constant `c`, is `Du` on `{u < c}` and `0` elsewhere. -/
theorem HasWeakFDerivOn.min_const (hu : HasWeakFDerivOn μ Ω u Du) (c : ℝ) :
    HasWeakFDerivOn μ Ω (fun x ↦ min (u x) c) ({x | u x < c}.indicator Du) := by
  refine (hu.min (hasWeakFDerivOn_const c)).congr_ae_deriv ?_
  filter_upwards [hu.ae_eq_zero_on_level_set c] with x hx
  rcases lt_trichotomy (u x) c with h | h | h
  · simp [h, h.le]
  · simp [h, hx h]
  · simp [h.not_ge, h.not_gt]

/-- The weak derivative of the positive part `u⁺` is `Du` on `{0 < u}` and `0` elsewhere. -/
protected theorem HasWeakFDerivOn.posPart (hu : HasWeakFDerivOn μ Ω u Du) :
    HasWeakFDerivOn μ Ω (fun x ↦ (u x)⁺) ({x | 0 < u x}.indicator Du) :=
  hu.max_const 0

/-- The weak derivative of the negative part `u⁻` is `-Du` on `{u < 0}` and `0` elsewhere. -/
protected theorem HasWeakFDerivOn.negPart (hu : HasWeakFDerivOn μ Ω u Du) :
    HasWeakFDerivOn μ Ω (fun x ↦ (u x)⁻) ({x | u x < 0}.indicator (-Du)) := by
  refine (hu.neg.max_const 0).congr_ae_deriv (.of_forall fun x ↦ ?_)
  simp [indicator_apply]

/-- **The weak derivative of a bounded truncation.** The truncation `max a (min u b)` of
`u` has the weak derivative `Du` on `{a < u < b}` and `0` elsewhere. -/
theorem HasWeakFDerivOn.max_min_const (hu : HasWeakFDerivOn μ Ω u Du) (a b : ℝ) :
    HasWeakFDerivOn μ Ω (fun x ↦ max a (min (u x) b)) ({x | u x ∈ Ioo a b}.indicator Du) := by
  refine ((hu.min_const b).max_const a).congr_ae (.of_forall fun x ↦ max_comm _ _)
    |>.congr_ae_deriv ?_
  filter_upwards with x
  by_cases ha : a < u x <;> by_cases hb : u x < b
  · simp [ha, hb, ha.trans hb]
  all_goals simp [ha, hb, indicator_apply]

end Lattice

/-! ### Reconstruction from truncations -/

section Reconstruction

variable {u : E → ℝ} {D D' : E → E →L[ℝ] ℝ} {T : ℕ → ℝ → ℝ} {Dn : ℕ → E → E →L[ℝ] ℝ}

/-- **Truncations determine a single derivative field.** Let `T n` be the identity on `[-n, n]` and
let `Dn n` be a weak derivative of `T n ∘ u` for every `n`. Then there is a field `D` that agrees
almost everywhere with `Dn n` on `{|u| ≤ n}`, for every `n`. Nothing is assumed on `u` itself, and
`D` need not be locally integrable. -/
theorem exists_forall_ae_eq_of_forall_truncation (hT : ∀ n : ℕ, EqOn (T n) id (Icc (-n : ℝ) n))
    (h : ∀ n, HasWeakFDerivOn μ Ω (fun x ↦ T n (u x)) (Dn n)) :
    ∃ D : E → E →L[ℝ] ℝ, ∀ n : ℕ, ∀ᵐ x ∂μ.restrict Ω, |u x| ≤ n → Dn n x = D x := by
  refine ⟨fun x ↦ Dn ⌈|u x|⌉₊ x, fun n ↦ ?_⟩
  have hae : ∀ᵐ x ∂μ.restrict Ω, ∀ m : ℕ, T n (u x) = T m (u x) → Dn n x = Dn m x :=
    ae_all_iff.2 fun m ↦ (h n).ae_eq_on_eq (h m)
  filter_upwards [hae] with x hx hxn
  exact hx _ ((hT n (abs_le.1 hxn)).trans (hT _ (abs_le.1 (Nat.le_ceil _))).symm)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The field determined by the derivatives of the truncations is unique almost everywhere. -/
theorem ae_eq_of_forall_truncation
    (hD : ∀ n : ℕ, ∀ᵐ x ∂μ.restrict Ω, |u x| ≤ n → Dn n x = D x)
    (hD' : ∀ n : ℕ, ∀ᵐ x ∂μ.restrict Ω, |u x| ≤ n → Dn n x = D' x) :
    D =ᵐ[μ.restrict Ω] D' := by
  filter_upwards [ae_all_iff.2 hD, ae_all_iff.2 hD'] with x hx hx'
  exact (hx _ (Nat.le_ceil _)).symm.trans (hx' _ (Nat.le_ceil _))

/-- For a monotone function `f` that is the identity on `[-c, c]`, the values `f s` and `s` lie in
`(-c, c)` for the same `s` and have the same truncation to `[-c, c]`. -/
private theorem mem_Ioo_iff_and_max_min_eq {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hfm : Monotone f)
    (hf : EqOn f id (Icc (-c) c)) (s : ℝ) :
    (f s ∈ Ioo (-c) c ↔ s ∈ Ioo (-c) c) ∧ max (-c) (min (f s) c) = max (-c) (min s c) := by
  have hneg : -c ≤ c := neg_le_self hc
  rcases lt_or_ge s (-c) with hs | hs
  · have h1 : f s ≤ -c := (hfm hs.le).trans_eq (hf (left_mem_Icc.2 hneg))
    refine ⟨iff_of_false (fun h ↦ h.1.not_ge h1) fun h ↦ h.1.not_ge hs.le, ?_⟩
    rw [max_eq_left ((min_le_left _ _).trans h1), max_eq_left ((min_le_left _ _).trans hs.le)]
  rcases le_or_gt s c with hs' | hs'
  · rw [hf ⟨hs, hs'⟩, id]
    exact ⟨Iff.rfl, rfl⟩
  · have h1 : c ≤ f s := (hf (right_mem_Icc.2 hneg)).symm.trans_le (hfm hs'.le)
    refine ⟨iff_of_false (fun h ↦ h.2.not_ge h1) fun h ↦ h.2.not_ge hs'.le, ?_⟩
    rw [min_eq_right h1, min_eq_right hs'.le]

/-- **Reconstruction of a weak derivative from truncations.** Let the monotone functions `T n` be
the identity on `[-n, n]`, let `Dn n` be a weak derivative of `T n ∘ u`, and let `D` be the field
that agrees almost everywhere with `Dn n` on `{|u| ≤ n}` for every `n`
(`TauCeti.exists_forall_ae_eq_of_forall_truncation`). If `u` and `D` are locally integrable on `Ω`,
then `D` is a weak derivative of `u`. -/
theorem hasWeakFDerivOn_of_forall_truncation (hTm : ∀ n, Monotone (T n))
    (hT : ∀ n : ℕ, EqOn (T n) id (Icc (-n : ℝ) n))
    (h : ∀ n, HasWeakFDerivOn μ Ω (fun x ↦ T n (u x)) (Dn n))
    (hu : LocallyIntegrableOn u Ω μ) (hD : LocallyIntegrableOn D Ω μ)
    (hDn : ∀ n : ℕ, ∀ᵐ x ∂μ.restrict Ω, |u x| ≤ n → Dn n x = D x) :
    HasWeakFDerivOn μ Ω u D := by
  -- The truncations of `u` to `[-n, n]` are those of `T n ∘ u`.
  have hcases (n : ℕ) := mem_Ioo_iff_and_max_min_eq n.cast_nonneg (hTm n) (hT n)
  have hclamp (n : ℕ) : HasWeakFDerivOn μ Ω (fun x ↦ max (-n : ℝ) (min (u x) n))
      ({x | u x ∈ Ioo (-n : ℝ) n}.indicator D) := by
    refine ((h n).max_min_const (-n) n).congr_ae (.of_forall fun x ↦ (hcases n (u x)).2)
      |>.congr_ae_deriv ?_
    filter_upwards [hDn n] with x hx
    by_cases hxn : u x ∈ Ioo (-n : ℝ) n
    · simp only [indicator_apply, mem_ofPred_eq, (hcases n (u x)).1, hxn, ite_true]
      exact hx (abs_le.2 ⟨hxn.1.le, hxn.2.le⟩)
    · simp only [indicator_apply, mem_ofPred_eq, (hcases n (u x)).1, hxn, ite_false]
  have hev (x : E) : ∀ᶠ n : ℕ in atTop, u x ∈ Ioo (-n : ℝ) n := by
    filter_upwards [eventually_gt_atTop ⌈|u x|⌉₊] with n hn
    exact abs_lt.1 (Nat.lt_of_ceil_lt hn)
  refine hasWeakFDerivOn_of_dominated_convergence hclamp hu.norm hD.norm
    (fun n ↦ .of_forall fun x ↦ ?_) (fun n ↦ .of_forall fun x ↦ norm_indicator_le_norm_self _ _)
    (.of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
  · have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    refine ⟨?_, max_le ((neg_nonpos.2 hn).trans (abs_nonneg _))
      ((min_le_left _ _).trans (le_abs_self _))⟩
    exact le_max_of_le_right (le_min (neg_abs_le _) ((neg_nonpos.2 (abs_nonneg _)).trans hn))
  · refine tendsto_const_nhds.congr' ((hev x).mono fun n hn ↦ ?_)
    simp only [min_eq_left hn.2.le, max_eq_right hn.1.le]
  · refine tendsto_const_nhds.congr' ((hev x).mono fun n hn ↦ ?_)
    exact (indicator_of_mem (s := {x | u x ∈ Ioo (-n : ℝ) n}) hn D).symm

end Reconstruction

/-! ### Reconstruction from compactly supported functions of a vector-valued map -/

section CompactSupport

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {u : E → F} {D : E → E →L[ℝ] F}

omit [μ.IsAddHaarMeasure] in
/-- **Reconstruction of a weak derivative from compactly supported test functions on the target.**
Let `u` take values in a finite-dimensional space `F`, and let `D` be such that `φ ∘ u` has the weak
derivative `Dφ(u) ∘ D` on `Ω` for every compactly supported `C¹` function `φ : F → ℝ`. If `u` and
`D` are locally integrable on `Ω`, then `D` is a weak derivative of `u`. -/
theorem hasWeakFDerivOn_of_forall_hasCompactSupport (hu : LocallyIntegrableOn u Ω μ)
    (hD : LocallyIntegrableOn D Ω μ)
    (h : ∀ φ : F → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      HasWeakFDerivOn μ Ω (fun x ↦ φ (u x)) fun x ↦ (fderiv ℝ φ (u x)).comp (D x)) :
    HasWeakFDerivOn μ Ω u D := by
  obtain ⟨Φ, C, hΦ, hΦc, hΦle, hΦC, hΦev⟩ :=
    exists_seq_contDiff_hasCompactSupport_eventuallyEq_id F
  -- The hypothesis passes to the `F`-valued maps `Φ n` through coordinates.
  have hΦu (n : ℕ) : HasWeakFDerivOn μ Ω (fun x ↦ Φ n (u x))
      fun x ↦ (fderiv ℝ (Φ n) (u x)).comp (D x) := by
    refine (hasWeakFDerivOn_iff_coordinates (Module.finBasis ℝ F)).2 fun i ↦ ?_
    set L : F →L[ℝ] ℝ := ((Module.finBasis ℝ F).coord i).toContinuousLinearMap
    refine (h (fun y ↦ L (Φ n y)) (L.contDiff.comp ((hΦ n).of_le (by simp)))
      ((hΦc n).comp_left (map_zero L))).congr_ae_deriv (.of_forall fun x ↦ ?_)
    have hd : fderiv ℝ (fun y ↦ L (Φ n y)) (u x) = L.comp (fderiv ℝ (Φ n) (u x)) :=
      (L.hasFDerivAt.comp _ ((hΦ n).differentiable (by simp) (u x)).hasFDerivAt).fderiv
    exact (congrArg (·.comp (D x)) hd).trans (ContinuousLinearMap.comp_assoc _ _ _)
  refine hasWeakFDerivOn_of_dominated_convergence hΦu hu.norm
    ((ContinuousLinearMap.mul ℝ ℝ C).locallyIntegrableOn_comp hD.norm)
    (fun n ↦ .of_forall fun x ↦ hΦle n _) (fun n ↦ .of_forall fun x ↦ ?_)
    (.of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hΦC n _) (norm_nonneg _))
  · exact tendsto_const_nhds.congr' ((hΦev (u x)).mono fun n hn ↦ hn.eq_of_nhds.symm)
  · refine tendsto_const_nhds.congr' ((hΦev (u x)).mono fun n hn ↦ ?_)
    simp only [hn.fderiv_eq, fderiv_id, ContinuousLinearMap.id_comp]

end CompactSupport

end TauCeti
