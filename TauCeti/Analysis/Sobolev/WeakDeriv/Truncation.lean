/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.PosPart
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Algebra.Order.Module.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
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
* `D(max a (min u b)) = 1_{a < u < b} Du` (`TauCeti.HasWeakFDerivOn.const_max_min_const`).

The values chosen on the sets `{u = v}` and `{u = c}` do not matter: two weakly differentiable
functions have the same weak derivative almost everywhere on the set where they agree
(`TauCeti.HasWeakFDerivOn.ae_eq_on_eq`).

## Reconstruction from truncations

Conversely a weak derivative can be reconstructed from truncations. Let `T n : ℝ → ℝ` be equal to
the identity on `[-n, n]` and suppose that every `T n ∘ u` has a weak derivative `Dn n`. These
derivatives agree on the increasing regions `{|u| ≤ n}`, so they determine almost everywhere a
single field `D` (`TauCeti.exists_forall_ae_eq_of_forall_truncation`,
`TauCeti.ae_eq_of_forall_ae_abs_le_imp_eq`). If `u` and `D` are locally integrable, and if `T n s`
is `0` or at least `n` in absolute value for large `|s|`, then `D` is the weak derivative of `u`
(`TauCeti.hasWeakFDerivOn_of_forall_truncation`). This covers monotone and compactly supported
truncations (`TauCeti.hasWeakFDerivOn_of_forall_monotone_truncation`,
`TauCeti.hasWeakFDerivOn_of_forall_hasCompactSupport_truncation`).

Some condition on `T n s` for large `|s|` is needed, even for smooth `T n`. There is an integrable
function `u` on `[0, 1]` that is smooth and nondecreasing on each gap of a null Cantor set, with
total increase less than `1` over all the gaps and with values that are unbounded near the Cantor
set, and there are smooth `T n` for which `T n ∘ u` is constant on all but finitely many gaps and
agrees almost everywhere with a smooth function that goes from `T n 0` to `T n 1`. Extend `u` by `0`
to the left and by `1` to the right. The derivative `D` of `u` on the gaps is integrable and is the
field determined by the `T n ∘ u`, but its integral is less than `1`, so it is not the weak
derivative of `u`.

For a map `u` into a finite-dimensional space `F` the same is true with the compactly supported `C¹`
functions `φ : F → ℝ` in place of truncations: if `φ ∘ u` has the weak derivative `Dφ(u) ∘ D` for
every such `φ` with `φ 0 = 0`, and `u` and `D` are locally integrable, then `D` is the weak
derivative of `u` (`TauCeti.hasWeakFDerivOn_of_forall_hasCompactSupport`). The two integrability
hypotheses cannot both be dropped: `x ↦ x⁻¹` on `ℝ` is not locally integrable, and neither is its
derivative, although its compositions with such `φ` are `C¹` up to the value at `0`. Nor can that on
`D` alone: `x ↦ |x| ^ (-1/2)` is locally integrable on `ℝ`, but its derivative is not.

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

/-- The weak derivative of the absolute value of an affine functional
`x ↦ |ℓ x - c|` is the linear part `ℓ` multiplied by the sign of `ℓ x - c`. -/
theorem _root_.ContinuousLinearMap.hasWeakFDerivOn_abs_sub (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    HasWeakFDerivOn μ Ω (fun x ↦ |ℓ x - c|) (fun x ↦ (SignType.sign (ℓ x - c) : ℝ) • ℓ) := by
  have h : HasWeakFDerivOn μ Ω ℓ (fun _ ↦ ℓ) :=
    hasWeakFDerivOn_of_eqOn_continuousLinearMap (Set.eqOn_refl _ _)
  simpa using (h.sub (hasWeakFDerivOn_const c)).abs

/-- **The weak derivative of a maximum** of two functions is the derivative of the larger one. On
`{u = v}` the two derivatives agree almost everywhere. -/
protected theorem HasWeakFDerivOn.max (hu : HasWeakFDerivOn μ Ω u Du)
    (hv : HasWeakFDerivOn μ Ω v Dv) :
    HasWeakFDerivOn μ Ω (fun x ↦ max (u x) (v x)) fun x ↦ if v x ≤ u x then Du x else Dv x := by
  refine (((hu.add hv).add (hu.sub hv).abs).const_smul (2⁻¹ : ℝ)).congr_ae (.of_forall fun x ↦ ?_)
    |>.congr_ae_deriv ?_
  · simpa only [abs_sub_comm (v x), Pi.smul_apply, Pi.add_apply, Pi.sub_apply] using
      (sup_eq_half_smul_add_add_abs_sub' ℝ (u x) (v x)).symm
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
    HasWeakFDerivOn μ Ω (fun x ↦ (u x)⁺) ({x | 0 < u x}.indicator Du) := by
  simpa only [posPart_def] using hu.max_const 0

/-- The weak derivative of the negative part `u⁻` is `-Du` on `{u < 0}` and `0` elsewhere. -/
protected theorem HasWeakFDerivOn.negPart (hu : HasWeakFDerivOn μ Ω u Du) :
    HasWeakFDerivOn μ Ω (fun x ↦ (u x)⁻) ({x | u x < 0}.indicator (-Du)) := by
  have h := hu.neg.max_const 0
  simp only [Pi.neg_apply, ← negPart_def] at h
  refine h.congr_ae_deriv (.of_forall fun x ↦ ?_)
  simp [indicator_apply]

/-- **The weak derivative of a bounded truncation.** The truncation `max a (min u b)` of
`u` has the weak derivative `Du` on `{a < u < b}` and `0` elsewhere. -/
theorem HasWeakFDerivOn.const_max_min_const (hu : HasWeakFDerivOn μ Ω u Du) (a b : ℝ) :
    HasWeakFDerivOn μ Ω (fun x ↦ max a (min (u x) b)) ({x | u x ∈ Ioo a b}.indicator Du) := by
  refine ((hu.min_const b).max_const a).congr_ae (.of_forall fun x ↦ max_comm _ _)
    |>.congr_ae_deriv ?_
  filter_upwards with x
  by_cases ha : a < u x <;> by_cases hb : u x < b
  · simp [ha, hb, ha.trans hb]
  all_goals simp [ha, hb, indicator_apply]

end Lattice

/-! ### The derivative field determined by truncations -/

section DerivativeField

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
theorem ae_eq_of_forall_ae_abs_le_imp_eq
    (hD : ∀ n : ℕ, ∀ᵐ x ∂μ.restrict Ω, |u x| ≤ n → Dn n x = D x)
    (hD' : ∀ n : ℕ, ∀ᵐ x ∂μ.restrict Ω, |u x| ≤ n → Dn n x = D' x) :
    D =ᵐ[μ.restrict Ω] D' := by
  filter_upwards [ae_all_iff.2 hD, ae_all_iff.2 hD'] with x hx hx'
  exact (hx _ (Nat.le_ceil _)).symm.trans (hx' _ (Nat.le_ceil _))

end DerivativeField

/-! ### Reconstruction from compactly supported functions of a vector-valued map -/

section CompactSupport

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {u : E → F} {D : E → E →L[ℝ] F}

omit [μ.IsAddHaarMeasure] in
/-- **Reconstruction of a weak derivative from compactly supported test functions on the target.**
Let `u` take values in a finite-dimensional space `F`, and let `D` be such that `φ ∘ u` has the weak
derivative `Dφ(u) ∘ D` on `Ω` for every compactly supported `C¹` function `φ : F → ℝ` with
`φ 0 = 0`. If `u` and `D` are locally integrable on `Ω`, then `D` is a weak derivative of `u`. -/
theorem hasWeakFDerivOn_of_forall_hasCompactSupport (hu : LocallyIntegrableOn u Ω μ)
    (hD : LocallyIntegrableOn D Ω μ)
    (h : ∀ φ : F → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → φ 0 = 0 →
      HasWeakFDerivOn μ Ω (fun x ↦ φ (u x)) fun x ↦ (fderiv ℝ φ (u x)).comp (D x)) :
    HasWeakFDerivOn μ Ω u D := by
  obtain ⟨Φ, C, hΦ, hΦc, hΦle, hΦC, hΦev⟩ :=
    exists_seq_contDiff_hasCompactSupport_eventuallyEq_id F
  have hΦ0 (n : ℕ) : Φ n 0 = 0 := norm_le_zero_iff.1 (by simpa using hΦle n 0)
  -- The hypothesis passes to the `F`-valued maps `Φ n` through coordinates.
  have hΦu (n : ℕ) : HasWeakFDerivOn μ Ω (fun x ↦ Φ n (u x))
      fun x ↦ (fderiv ℝ (Φ n) (u x)).comp (D x) := by
    refine (hasWeakFDerivOn_iff_coordinates (Module.finBasis ℝ F)).2 fun i ↦ ?_
    rw [← LinearMap.coe_toContinuousLinearMap' ((Module.finBasis ℝ F).coord i)]
    set L : F →L[ℝ] ℝ := ((Module.finBasis ℝ F).coord i).toContinuousLinearMap
    refine (h (fun y ↦ L (Φ n y)) (L.contDiff.comp ((hΦ n).of_le (by simp)))
      ((hΦc n).comp_left (map_zero L)) (by rw [hΦ0, map_zero])).congr_ae_deriv
      (.of_forall fun x ↦ ?_)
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

/-! ### Reconstruction from truncations -/

section TruncationReconstruction

variable {u : E → ℝ} {D : E → E →L[ℝ] ℝ} {T : ℕ → ℝ → ℝ} {Dn : ℕ → E → E →L[ℝ] ℝ}

/-- Let `T n` be the identity on `[-n, n]`, and for large `|s|` let `T n s` be `0` or at least `n`
in absolute value. Then a function `φ` that vanishes at `0` and outside `[-M, M]` satisfies
`φ s = φ (T n s) * χ (T m s)`, for some `n` and `m`, whenever `χ` is `1` on `[-M, M]` and `0`
outside `(-(M + 1), M + 1)`. -/
private theorem exists_eq_comp_mul_comp_of_forall_truncation {φ χ : ℝ → ℝ} {M : ℕ}
    (hT : ∀ n : ℕ, EqOn (T n) id (Icc (-n : ℝ) n))
    (hT' : ∀ n : ℕ, ∀ᶠ s in cocompact ℝ, T n s = 0 ∨ n ≤ |T n s|) (hφ0 : φ 0 = 0)
    (hφ : ∀ s : ℝ, M < |s| → φ s = 0) (hχ1 : ∀ s : ℝ, |s| ≤ M → χ s = 1)
    (hχ0 : ∀ s : ℝ, M + 1 ≤ |s| → χ s = 0) :
    ∃ n m : ℕ, ∀ s, φ (T n s) * χ (T m s) = φ s := by
  have hTn (n : ℕ) {s : ℝ} (hs : |s| ≤ n) : T n s = s := hT n (abs_le.1 hs)
  have hev := hT' (M + 1)
  rw [← Metric.cobounded_eq_cocompact, hasBasis_cobounded_norm.eventually_iff] at hev
  obtain ⟨R, -, hR⟩ := hev
  simp only [mem_ofPred_eq] at hR
  refine ⟨M + 1, max (M + 1) ⌈R⌉₊, fun s ↦ ?_⟩
  have hM : (M : ℝ) < M + 1 := lt_add_one _
  rcases le_or_gt |s| (M + 1 : ℕ) with hs | hs
  · rw [hTn _ hs, hTn _ (hs.trans (by exact_mod_cast le_max_left _ _))]
    rcases le_or_gt |s| M with hsM | hsM
    · rw [hχ1 s hsM, mul_one]
    · rw [hφ s hsM, zero_mul]
  push_cast at hs
  rw [hφ s (hM.trans hs)]
  rcases le_or_gt |s| (max (M + 1) ⌈R⌉₊ : ℕ) with hsm | hsm
  · rw [hTn _ hsm, hχ0 s hs.le, mul_zero]
  · have hRs : R ≤ ‖s‖ := (Nat.le_ceil R).trans
      ((Nat.cast_le.2 (le_max_right _ _)).trans hsm.le)
    rcases hR hRs with h | h
    · rw [h, hφ0, zero_mul]
    · push_cast at h
      rw [hφ _ (hM.trans_le h), zero_mul]

/-- **Reconstruction of a weak derivative from truncations.** Let `T n` be the identity on
`[-n, n]`, and for large `|s|` let `T n s` be `0` or at least `n` in absolute value. Let `Dn n` be a
weak derivative of `T n ∘ u`, and let `D` be the field that agrees almost everywhere with `Dn n` on
`{|u| ≤ n}` for every `n` (`TauCeti.exists_forall_ae_eq_of_forall_truncation`). If `u` and `D` are
locally integrable on `Ω`, then `D` is a weak derivative of `u`.

Monotone and compactly supported truncations satisfy the condition for large `|s|`
(`TauCeti.hasWeakFDerivOn_of_forall_monotone_truncation`,
`TauCeti.hasWeakFDerivOn_of_forall_hasCompactSupport_truncation`). -/
theorem hasWeakFDerivOn_of_forall_truncation (hT : ∀ n : ℕ, EqOn (T n) id (Icc (-n : ℝ) n))
    (hT' : ∀ n : ℕ, ∀ᶠ s in cocompact ℝ, T n s = 0 ∨ n ≤ |T n s|)
    (h : ∀ n, HasWeakFDerivOn μ Ω (fun x ↦ T n (u x)) (Dn n))
    (hu : LocallyIntegrableOn u Ω μ) (hD : LocallyIntegrableOn D Ω μ)
    (hDn : ∀ n : ℕ, ∀ᵐ x ∂μ.restrict Ω, |u x| ≤ n → Dn n x = D x) :
    HasWeakFDerivOn μ Ω u D := by
  refine hasWeakFDerivOn_of_forall_hasCompactSupport hu hD fun φ hφ hφc hφ0 ↦ ?_
  obtain ⟨r, hr⟩ := hφc.isCompact.isBounded.exists_norm_le
  have hφM (s : ℝ) (hs : ⌈r⌉₊ + 1 < |s|) : φ s = 0 := by
    by_contra hne
    exact absurd (hr s (subset_tsupport φ hne)) (not_le.2 (by
      rw [Real.norm_eq_abs]; linarith [Nat.le_ceil r]))
  let χ : ContDiffBump (0 : ℝ) := ⟨(⌈r⌉₊ + 1 : ℕ), (⌈r⌉₊ + 1 : ℕ) + 1, by positivity, lt_add_one _⟩
  obtain ⟨n, m, hnm⟩ := exists_eq_comp_mul_comp_of_forall_truncation (M := ⌈r⌉₊ + 1) (χ := χ) hT hT'
    hφ0 (by exact_mod_cast hφM) (fun s hs ↦ χ.one_of_mem_closedBall (by simpa [χ] using hs))
    fun s hs ↦ χ.zero_of_le_dist (by simpa [χ] using hs)
  -- `φ ∘ u` is a compactly supported `C¹` function of the pair `(T n ∘ u, T m ∘ u)`.
  have hψ : ContDiff ℝ 1 fun y : ℝ × ℝ ↦ φ y.1 * χ y.2 :=
    (hφ.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd)
  have hψc : HasCompactSupport fun y : ℝ × ℝ ↦ φ y.1 * χ y.2 := by
    refine .intro (hφc.isCompact.prod χ.hasCompactSupport.isCompact) fun y hy ↦ ?_
    rcases not_and_or.1 (mt mem_prod.2 hy) with hy | hy
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  obtain ⟨K, hK⟩ := hψ.lipschitzWith_of_hasCompactSupport hψc one_ne_zero
  have hφu := (((h n).prodMk (h m)).contDiff_comp_of_lipschitzWith hψ hK).congr_ae
    (.of_forall fun x ↦ hnm (u x))
  -- Its derivative is found by comparison with `φ ∘ T k ∘ u` on `{|u| ≤ k}`.
  obtain ⟨C, hC⟩ := hφ.lipschitzWith_of_hasCompactSupport hφc one_ne_zero
  have hloc := ae_all_iff.2 fun k ↦ hφu.ae_eq_on_eq ((h k).contDiff_comp_of_lipschitzWith hφ hC)
  refine hφu.congr_ae_deriv ?_
  filter_upwards [hloc, ae_all_iff.2 hDn] with x hx hxD
  have hTx : T ⌈|u x|⌉₊ (u x) = u x := hT _ (abs_le.1 (Nat.le_ceil _))
  rw [hx ⌈|u x|⌉₊ (by rw [hTx]), hTx, hxD _ (Nat.le_ceil _)]

/-- **Reconstruction of a weak derivative from monotone truncations.** This is
`TauCeti.hasWeakFDerivOn_of_forall_truncation` for monotone functions `T n`. -/
theorem hasWeakFDerivOn_of_forall_monotone_truncation (hTm : ∀ n, Monotone (T n))
    (hT : ∀ n : ℕ, EqOn (T n) id (Icc (-n : ℝ) n))
    (h : ∀ n, HasWeakFDerivOn μ Ω (fun x ↦ T n (u x)) (Dn n))
    (hu : LocallyIntegrableOn u Ω μ) (hD : LocallyIntegrableOn D Ω μ)
    (hDn : ∀ n : ℕ, ∀ᵐ x ∂μ.restrict Ω, |u x| ≤ n → Dn n x = D x) :
    HasWeakFDerivOn μ Ω u D := by
  refine hasWeakFDerivOn_of_forall_truncation hT (fun n ↦ ?_) h hu hD hDn
  rw [← Metric.cobounded_eq_cocompact, hasBasis_cobounded_norm.eventually_iff]
  have hn : (-n : ℝ) ≤ n := neg_le_self n.cast_nonneg
  refine ⟨n, trivial, fun s hs ↦ .inr ?_⟩
  rw [mem_ofPred_eq, Real.norm_eq_abs] at hs
  rcases le_abs'.1 hs with hs | hs
  · exact le_abs'.2 (.inl ((hTm n hs).trans_eq (hT n (left_mem_Icc.2 hn))))
  · exact le_abs'.2 (.inr ((hT n (right_mem_Icc.2 hn)).symm.trans_le (hTm n hs)))

/-- **Reconstruction of a weak derivative from compactly supported truncations.** This is
`TauCeti.hasWeakFDerivOn_of_forall_truncation` for compactly supported functions `T n`. -/
theorem hasWeakFDerivOn_of_forall_hasCompactSupport_truncation (hTc : ∀ n, HasCompactSupport (T n))
    (hT : ∀ n : ℕ, EqOn (T n) id (Icc (-n : ℝ) n))
    (h : ∀ n, HasWeakFDerivOn μ Ω (fun x ↦ T n (u x)) (Dn n))
    (hu : LocallyIntegrableOn u Ω μ) (hD : LocallyIntegrableOn D Ω μ)
    (hDn : ∀ n : ℕ, ∀ᵐ x ∂μ.restrict Ω, |u x| ≤ n → Dn n x = D x) :
    HasWeakFDerivOn μ Ω u D := by
  refine hasWeakFDerivOn_of_forall_truncation hT (fun n ↦ ?_) h hu hD hDn
  filter_upwards [(hTc n).isCompact.compl_mem_cocompact] with s hs
  exact .inl (image_eq_zero_of_notMem_tsupport hs)

end TruncationReconstruction

end TauCeti
