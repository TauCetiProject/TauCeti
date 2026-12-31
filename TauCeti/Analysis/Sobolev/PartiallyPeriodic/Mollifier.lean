/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Translation
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Group.FundamentalDomain.Invariant
import TauCeti.MeasureTheory.Integral.Bochner.Lp

/-!
# Friedrichs mollifiers on partially periodic Sobolev spaces

Let `Λ` be a discrete subgroup of `E = ℝⁿ`, of any rank, and `φ : E → ℝ` an integrable kernel. For
`ε : ℝ` the **Friedrichs mollifier** `J_ε` on `Hᵏ_Λ` is the Bochner integral of translates

`J_ε u = ∫ φ(y) τ_{-εy} u dy`, where `(τ_a u)(z) = u(z + a)`.

It is the convolution `z ↦ ∫ φ(y) u(z - εy) dy` (`TauCeti.PartiallyPeriodicSobolev.mollify_ae_eq`),
which for `ε > 0` is `φ_ε ⋆ u` with `φ_ε = ε⁻ⁿ φ(·/ε)`, by the substitution `w = εy`. Since every
translation is an isometry of `Hᵏ_Λ` that commutes with the partial derivatives, `J_ε` is a bounded
operator on every `Hᵏ_Λ` commuting with them. The bounds and the convergence below follow from the
continuity of the translations and the bound on their increments, with no convolution inequality.

Mollifiers are the regularization of the energy method for symmetric hyperbolic systems: energy
identities are proved for `J_ε u` and passed to the limit `ε → 0`.

## Main definitions

* `TauCeti.PartiallyPeriodicSobolev.mollify φ ε`: the mollifier `J_ε` with kernel `φ`, a continuous
  linear operator on `Hᵏ_Λ`. It vanishes when `φ` is not integrable.

## Main results

* `TauCeti.PartiallyPeriodicSobolev.mollify_ae_eq`: `J_ε u` is the convolution
  `z ↦ ∫ φ(y) u(z - εy) dy`.
* `TauCeti.PartiallyPeriodicSobolev.norm_mollify_le`: `‖J_ε‖ ≤ ∫ |φ|`, and
  `TauCeti.PartiallyPeriodicSobolev.norm_mollify_apply_le`: for `φ ≥ 0` with `∫ φ = 1`, `J_ε` is a
  contraction of `Hᵏ_Λ`.
* `TauCeti.PartiallyPeriodicSobolev.weakDeriv_mollify`,
  `TauCeti.PartiallyPeriodicSobolev.inclusion_mollify`,
  `TauCeti.PartiallyPeriodicSobolev.translate_mollify`: `J_ε` commutes with the partial derivatives,
  the inclusions `Hᵏ_Λ ⊆ Hˡ_Λ` and the translations.
* `TauCeti.PartiallyPeriodicSobolev.tendsto_mollify_of_integral_eq_one`: for `∫ φ = 1`,
  `J_ε u → u` in `Hᵏ_Λ` as `ε → 0`.
* `TauCeti.PartiallyPeriodicSobolev.exists_norm_mollify_sub_le`: for `∫ φ = 1` and `u ∈ Hᵏ⁺¹_Λ`,
  `‖J_ε u - u‖_{Hᵏ_Λ} ≤ C (∫ ‖y‖ |φ(y)| dy) |ε| ‖u‖_{Hᵏ⁺¹_Λ}`, with `C` depending on `Λ` and `k`
  only.
* `TauCeti.PartiallyPeriodicSobolev.inner_mollify_left`,
  `TauCeti.PartiallyPeriodicSobolev.isSelfAdjoint_mollify`: for an even kernel, `J_ε` is
  self-adjoint on `Hᵏ_Λ`; for `k = 0` this is its symmetry for the `L²` pairing over a fundamental
  domain.

## References

* K. O. Friedrichs, *The identity of weak and strong extensions of differential operators*,
  Trans. Amer. Math. Soc. 55 (1944), 132–151.
* A. Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space
  Variables*, Applied Mathematical Sciences 53, Springer, 1984, Ch. 2, §2.1.
-/

public section

open Filter Function MeasureTheory Set
open scoped InnerProductSpace Topology

namespace TauCeti.PartiallyPeriodicSobolev

variable {n k : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} [DiscreteTopology Λ]
  {φ : EuclideanSpace ℝ (Fin n) → ℝ}

/-! ### The integrand -/

private theorem continuous_translate_neg_smul (ε : ℝ) (x : sobolevSpace Λ k) :
    Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ translate (-(ε • y)) x :=
  (continuous_translate x).comp (continuous_const_smul ε).neg

private theorem norm_smul_translate (ε : ℝ) (x : sobolevSpace Λ k) (y : EuclideanSpace ℝ (Fin n)) :
    ‖φ y • translate (-(ε • y)) x‖ = |φ y| * ‖x‖ := by
  rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]

private theorem integrable_smul_translate (hφ : Integrable φ) (ε : ℝ) (x : sobolevSpace Λ k) :
    Integrable fun y ↦ φ y • translate (-(ε • y)) x :=
  Integrable.mono' (hφ.abs.mul_const ‖x‖)
    (hφ.aestronglyMeasurable.smul (continuous_translate_neg_smul ε x).aestronglyMeasurable)
    (.of_forall fun y ↦ (norm_smul_translate ε x y).le)

/-- For `x ≠ 0` the integrand of the mollifier is integrable only for an integrable kernel: the
kernel is recovered from it by pairing with the translates of `x`, whose norm is `‖x‖`. -/
private theorem integrable_of_integrable_smul_translate {ε : ℝ} {x : sobolevSpace Λ k}
    (hx : x ≠ 0) (h : Integrable fun y ↦ φ y • translate (-(ε • y)) x) : Integrable φ := by
  have hT := continuous_translate_neg_smul ε x
  have hi : Integrable fun y ↦ ⟪φ y • translate (-(ε • y)) x, translate (-(ε • y)) x⟫_ℝ :=
    Integrable.mono' (h.norm.mul_const ‖x‖) (h.aestronglyMeasurable.inner hT.aestronglyMeasurable)
      (.of_forall fun y ↦ (norm_inner_le_norm _ _).trans_eq (by
        rw [LinearIsometryEquiv.norm_map]))
  refine (hi.div_const (‖x‖ ^ 2)).congr (.of_forall fun y ↦ ?_)
  have hx' : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map]
  rw [mul_div_assoc, div_self hx', mul_one]

private theorem integral_smul_translate_of_not_integrable (hφ : ¬Integrable φ) (ε : ℝ)
    (x : sobolevSpace Λ k) : ∫ y, φ y • translate (-(ε • y)) x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact integral_undef fun h ↦ hφ (integrable_of_integrable_smul_translate hx h)

private theorem norm_integral_smul_translate_le (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (x : sobolevSpace Λ k) :
    ‖∫ y, φ y • translate (-(ε • y)) x‖ ≤ (∫ y, |φ y|) * ‖x‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_smul_translate, integral_mul_const]

/-! ### The mollifier -/

/-- The **Friedrichs mollifier** `J_ε` with kernel `φ` on `Hᵏ_Λ`: the Bochner integral
`J_ε x = ∫ φ(y) τ_{-εy} x dy` of the translates `(τ_a x)(z) = x(z + a)`. It is the convolution
`z ↦ ∫ φ(y) x(z - εy) dy` (`mollify_ae_eq`), which for `ε > 0` is `φ_ε ⋆ x` with
`φ_ε = ε⁻ⁿ φ(·/ε)`. For a kernel that is not integrable it is `0` (`mollify_of_not_integrable`). -/
noncomputable def mollify (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) :
    sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∫ y, φ y • translate (-(ε • y)) x
      map_add' := fun x x' ↦ by
        by_cases hφ : Integrable φ
        · simp only [map_add, smul_add]
          exact integral_add (integrable_smul_translate hφ ε x) (integrable_smul_translate hφ ε x')
        · simp only [integral_smul_translate_of_not_integrable hφ, add_zero]
      map_smul' := fun c x ↦ by
        simp only [map_smul, smul_comm (φ _) c, integral_smul, RingHom.id_apply] }
    (∫ y, |φ y|) (norm_integral_smul_translate_le φ ε)

/-- The mollifier is the integral of the translates weighted by the kernel. -/
theorem mollify_apply (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) (x : sobolevSpace Λ k) :
    mollify φ ε x = ∫ y, φ y • translate (-(ε • y)) x :=
  (rfl)

/-- The mollifier with a kernel that is not integrable is `0`. -/
theorem mollify_of_not_integrable (hφ : ¬Integrable φ) (ε : ℝ) :
    (mollify φ ε : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k) = 0 :=
  ContinuousLinearMap.ext fun x ↦ by
    rw [mollify_apply, integral_smul_translate_of_not_integrable hφ, zero_apply]

/-- **The mollifier as a convolution**: `J_ε x` is the class of `z ↦ ∫ φ(y) x(z - εy) dy`. -/
theorem mollify_ae_eq (hφ : Integrable φ) (ε : ℝ) (x : sobolevSpace Λ k) :
    (mollify φ ε x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume]
      fun z ↦ ∫ y, φ y * (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) (z - ε • y) := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
  set u := (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)
  have hint := integrable_smul_translate hφ ε x
  -- On a fundamental domain, restrict to `L²` there and integrate the representatives.
  have hrestrict : (mollify φ ε x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)
      =ᵐ[volume.restrict F] fun z ↦ ∫ y, φ y * u (z - ε • y) := by
    have h := toLpRestrict_ae_eq hF (mollify φ ε x)
    rw [mollify_apply, ← (toLpRestrict hF).integral_comp_comm hint] at h
    refine h.symm.trans (((toLpRestrict hF).integrable_comp hint).coeFn_integral_Lp ?_ ?_)
    · exact hφ.aestronglyMeasurable.comp_fst.mul (u.stronglyMeasurable.comp_measurable
        (measurable_snd.sub (measurable_fst.const_smul ε))).aestronglyMeasurable
    · refine .of_forall fun y ↦ ?_
      filter_upwards [toLpRestrict_ae_eq hF (φ y • translate (-(ε • y)) x),
        ae_restrict_of_ae (AEEqFun.coeFn_smul (φ y)
          (translate (-(ε • y)) x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)),
        ae_restrict_of_ae (translate_ae_eq (-(ε • y)) x)] with z h₁ h₂ h₃
      rw [h₁, Submodule.coe_smul, h₂, Pi.smul_apply, h₃, smul_eq_mul, ← sub_eq_add_neg]
  -- Both sides are almost everywhere periodic, so they agree almost everywhere.
  refine hF.ae_eq_of_ae_eq_restrict (Λ.forall_vadd_ae_eq_iff.2 fun _ ha ↦ ae_periodic _ ha)
    (Λ.forall_vadd_ae_eq_iff (f := fun z ↦ ∫ y, φ y * u (z - ε • y)) |>.2 fun a ha ↦ ?_)
    hrestrict
  have hu := u.stronglyMeasurable.measurable
  have hS : MeasurableSet {w | u (w + a) = u w} :=
    measurableSet_eq_fun (hu.comp (measurable_add_const a)) hu
  have h : ∀ᵐ z, ∀ᵐ y, u (z - ε • y + a) = u (z - ε • y) := by
    rw [Measure.ae_ae_comm (hS.preimage (measurable_fst.sub (measurable_snd.const_smul ε)))]
    exact .of_forall fun y ↦
      (measurePreserving_sub_right volume (ε • y)).quasiMeasurePreserving.ae (ae_periodic x ha)
  filter_upwards [h] with z hz
  refine integral_congr_ae ?_
  filter_upwards [hz] with y hy
  rw [add_sub_right_comm, hy]

/-! ### Norm bounds -/

/-- The norm of the mollifier is at most the `L¹` norm of the kernel. -/
theorem norm_mollify_le (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) :
    ‖(mollify φ ε : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k)‖ ≤ ∫ y, |φ y| :=
  ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ ↦ abs_nonneg _)
    (norm_integral_smul_translate_le φ ε)

/-- **The mollifier is a contraction** of `Hᵏ_Λ` for a nonnegative kernel of integral `1`. -/
theorem norm_mollify_apply_le (h0 : 0 ≤ φ) (h1 : ∫ y, φ y = 1) (ε : ℝ) (x : sobolevSpace Λ k) :
    ‖mollify φ ε x‖ ≤ ‖x‖ := by
  have habs : ∫ y, |φ y| = 1 := by simpa only [abs_of_nonneg (h0 _)] using h1
  simpa only [habs, one_mul, mollify_apply] using norm_integral_smul_translate_le φ ε x

/-! ### Commutation -/

/-- A continuous linear map between partially periodic Sobolev spaces that commutes with the
translations commutes with the mollifiers. -/
theorem map_mollify {l : ℕ} (L : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ l)
    (hL : ∀ a x, L (translate a x) = translate a (L x)) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ε : ℝ) (x : sobolevSpace Λ k) : L (mollify φ ε x) = mollify φ ε (L x) := by
  by_cases hφ : Integrable φ
  · simp only [mollify_apply, ← L.integral_comp_comm (integrable_smul_translate hφ ε x), map_smul,
      hL]
  · simp only [mollify_of_not_integrable hφ, zero_apply, map_zero]

/-- The mollifiers commute with the partial derivatives. -/
theorem weakDeriv_mollify (i : Fin n) (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (x : sobolevSpace Λ (k + 1)) : weakDeriv i (mollify φ ε x) = mollify φ ε (weakDeriv i x) :=
  map_mollify _ (weakDeriv_translate i) φ ε x

/-- The mollifiers commute with the inclusions `Hᵏ_Λ ⊆ Hˡ_Λ`. -/
theorem inclusion_mollify {l : ℕ} (h : l ≤ k) (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (x : sobolevSpace Λ k) : inclusion h (mollify φ ε x) = mollify φ ε (inclusion h x) :=
  map_mollify _ (inclusion_translate h) φ ε x

/-- The mollifiers commute with the translations. -/
theorem translate_mollify (a : EuclideanSpace ℝ (Fin n)) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ε : ℝ) (x : sobolevSpace Λ k) : translate a (mollify φ ε x) = mollify φ ε (translate a x) :=
  map_mollify ((translate a : sobolevSpace Λ k ≃ₗᵢ[ℝ] sobolevSpace Λ k) :
      sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k)
    (fun b y ↦ by simp [← translate_add, add_comm]) φ ε x

/-! ### Convergence -/

/-- The mollifiers of `x` tend to `(∫ φ) • x` as `ε → 0`. -/
theorem tendsto_mollify (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : sobolevSpace Λ k) :
    Tendsto (fun ε ↦ mollify φ ε x) (𝓝 0) (𝓝 ((∫ y, φ y) • x)) := by
  by_cases hφ : Integrable φ
  · simp only [mollify_apply, ← integral_smul_const]
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ |φ y| * ‖x‖)
      (.of_forall fun ε ↦ (integrable_smul_translate hφ ε x).aestronglyMeasurable)
      (.of_forall fun ε ↦ .of_forall fun y ↦ (norm_smul_translate ε x y).le)
      (hφ.abs.mul_const ‖x‖) (.of_forall fun y ↦ ?_)
    have hc : Continuous fun ε : ℝ ↦ -(ε • y) := (continuous_id.smul continuous_const).neg
    have h := ((continuous_translate x).comp hc).tendsto 0
    simp only [comp_apply, zero_smul, neg_zero, translate_zero] at h
    exact h.const_smul (φ y)
  · simp only [mollify_of_not_integrable hφ, integral_undef hφ, zero_apply,
      zero_smul, tendsto_const_nhds]

/-- **Strong convergence of the mollifiers**: for a kernel of integral `1`, `J_ε x → x` in `Hᵏ_Λ` as
`ε → 0`. -/
theorem tendsto_mollify_of_integral_eq_one (h1 : ∫ y, φ y = 1) (x : sobolevSpace Λ k) :
    Tendsto (fun ε ↦ mollify φ ε x) (𝓝 0) (𝓝 x) := by
  simpa only [h1, one_smul] using tendsto_mollify φ x

variable (Λ k) in
/-- **The rate of convergence of the mollifiers**: for a kernel of integral `1` with finite first
moment and `x ∈ Hᵏ⁺¹_Λ`, `‖J_ε x - x‖_{Hᵏ_Λ} ≤ C (∫ ‖y‖ |φ(y)| dy) |ε| ‖x‖_{Hᵏ⁺¹_Λ}`, with a
constant `C` that depends on `Λ` and `k` only. -/
theorem exists_norm_mollify_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ∫ y, φ y = 1 →
      Integrable (fun y ↦ ‖y‖ * φ y) → ∀ (ε : ℝ) (x : sobolevSpace Λ (k + 1)),
        ‖mollify φ ε (inclusion k.le_succ x) - inclusion k.le_succ x‖ ≤
          C * (∫ y, ‖y‖ * |φ y|) * |ε| * ‖x‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_translate_sub_le k Λ
  refine ⟨C, hC0, fun φ h1 hm ε x ↦ ?_⟩
  have hφ : Integrable φ := by
    by_contra h
    rw [integral_undef h] at h1
    exact zero_ne_one h1
  set w := inclusion k.le_succ x
  -- Since `∫ φ = 1`, `J_ε w - w` is the integral of the weighted increments `τ_{-εy} w - w`.
  have hw : mollify φ ε w - w = ∫ y, φ y • (translate (-(ε • y)) w - w) := by
    simp only [smul_sub]
    rw [integral_sub (integrable_smul_translate hφ ε w) (hφ.smul_const w), integral_smul_const, h1,
      one_smul, mollify_apply]
  rw [hw]
  refine (norm_integral_le_of_norm_le (hm.norm.const_mul (C * |ε| * ‖x‖))
    (.of_forall fun y ↦ ?_)).trans_eq ?_
  · rw [norm_smul, Real.norm_eq_abs, norm_mul, norm_norm, Real.norm_eq_abs]
    calc |φ y| * ‖translate (-(ε • y)) w - w‖ ≤ |φ y| * (C * ‖-(ε • y)‖ * ‖x‖) := by
          gcongr
          exact hC _ x
      _ = C * |ε| * ‖x‖ * (‖y‖ * |φ y|) := by
          rw [norm_neg, norm_smul, Real.norm_eq_abs]
          ring
  · simp only [norm_mul, Real.norm_eq_abs, abs_norm, integral_const_mul]
    ring

/-! ### Symmetry -/

/-- **Symmetry of the mollifiers**: for an even kernel, `⟪J_ε x, y⟫ = ⟪x, J_ε y⟫` in `Hᵏ_Λ`. -/
theorem inner_mollify_left (hφ : ∀ y, φ (-y) = φ y) (ε : ℝ) (x y : sobolevSpace Λ k) :
    ⟪mollify φ ε x, y⟫_ℝ = ⟪x, mollify φ ε y⟫_ℝ := by
  by_cases hi : Integrable φ
  · have key (a : EuclideanSpace ℝ (Fin n)) (u v : sobolevSpace Λ k) :
        ⟪translate a u, v⟫_ℝ = ⟪u, translate (-a) v⟫_ℝ := by
      rw [← (translate a).inner_map_map u, ← translate_add, add_neg_cancel, translate_zero]
    rw [real_inner_comm, mollify_apply, mollify_apply,
      ← integral_inner (integrable_smul_translate hi ε x),
      ← integral_inner (integrable_smul_translate hi ε y), ← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [real_inner_smul_right, hφ, smul_neg, neg_neg]
    rw [real_inner_comm, key]
  · simp only [mollify_of_not_integrable hi, zero_apply, inner_zero_left,
      inner_zero_right]

/-- For an even kernel the mollifier is self-adjoint on `Hᵏ_Λ`. -/
theorem isSelfAdjoint_mollify (hφ : ∀ y, φ (-y) = φ y) (ε : ℝ) :
    IsSelfAdjoint (mollify φ ε : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (inner_mollify_left hφ ε)

end TauCeti.PartiallyPeriodicSobolev
