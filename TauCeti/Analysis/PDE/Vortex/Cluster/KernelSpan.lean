/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Cluster.Kernel
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.PDE.Vortex.Divisor.Basic
import TauCeti.Analysis.PDE.Vortex.Kernel.Decay
import TauCeti.Analysis.PDE.Vortex.Kernel.Dimension
import TauCeti.Analysis.PDE.Vortex.ScalarEquation

/-!
# The kernel of a split plane vortex is spanned by the kernels of its clusters

Let `x` and `y` be plane vortices of degrees `m₁` and `m₂` whose zero divisors `D₁` and `D₂` are
at distance at least `δ`, and let `X` be a plane vortex within `ε` of the product field
`mulField x y` (`TauCeti.Analysis.PDE.Vortex.Product`). A kernel element `k` of the gauge-fixed
operator `L_x` is transported to the variation `mulVariation k y` of the product field, and a
kernel element `k'` of `L_y` to `mulVariation k' x`, since the product is commutative
(`TauCeti.Vortex.mulField_comm`). Each transport lies near the weak kernel of `L_X`
(`TauCeti.Vortex.exists_norm_sub_starProjection_mulVariation_le`). This file proves the converse
needed to compare kernel projections at a split vortex: for `δ` large and `ε` small, the
orthogonal projections of the transported kernels span the weak kernel of `L_X`, and form a basis
of it.

**Near orthogonality.** Kernel elements decay exponentially away from the zeros, uniformly over the
moduli space, so for every rate `0 ≤ c < 1 / 2`, kernel elements `k` of `L_x` and `k'` of `L_y`
satisfy `∫ |k| |k'| ≤ K exp (-(c δ)) ‖k‖₂ ‖k'‖₂`
(`TauCeti.Vortex.exists_eLpNorm_norm_mul_norm_le`).

**The lower bound.** The transports are almost isometric, almost orthogonal and near the kernel of
`L_X`. Hence the orthogonal projection `P` to the weak kernel of `L_X` satisfies

`(1 - A exp (-(c δ)) - B ε) (‖k‖₂ + ‖k'‖₂) ≤ 2 ‖P (mulVariation k y + mulVariation k' x)‖`,

with `A` and `B` depending only on the degrees and the rate
(`TauCeti.Vortex.exists_mul_add_le_two_mul_norm_starProjection`).

**The basis.** For `δ ≥ δ₀` and `ε ≤ ε₀` the factor is positive, so the linear map
`(k, k') ↦ P (mulVariation k y + mulVariation k' x)` from `gaugeFixedKernel x × gaugeFixedKernel y`
to the weak kernel of `L_X` is injective. When `X` has degree `m₁ + m₂` and bounded derivatives,
both sides have real dimension `2 (m₁ + m₂)`, so it is bijective
(`TauCeti.Vortex.exists_bijective_orthogonalProjectionOnto_comp_coprod_mulVariationToLp`).

## Main definitions

* `TauCeti.Vortex.mulVariationToLp`: the `L²` class of the transport `mulVariation k y`, as a
  linear map on the kernel of `L_x`.

## Main results

* `TauCeti.Vortex.exists_eLpNorm_norm_mul_norm_le`: kernel elements of separated clusters are
  almost orthogonal.
* `TauCeti.Vortex.exists_mul_add_le_two_mul_norm_starProjection`: the transported kernels stay
  independent after projection to the kernel at a nearby vortex.
* `TauCeti.Vortex.exists_bijective_orthogonalProjectionOnto_comp_coprod_mulVariationToLp`: the
  projections of the transported kernels form a basis of the kernel at a nearby vortex.

## References

* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Module
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

namespace TauCeti.Vortex

variable {k x y : ℂ → EuclideanSpace ℝ (Fin 4)}

/-! ### The `L²` class of a transported variation -/

/-- The transported variation of a kernel element is square integrable. -/
private theorem memLp_mulVariation_of_mem_gaugeFixedKernel (hy : Continuous y)
    (hy₁ : ∀ z, 4 * (y z 2 ^ 2 + y z 3 ^ 2) ≤ 1) (hk : k ∈ gaugeFixedKernel x) :
    MemLp (mulVariation k y) 2 volume :=
  memLp_mulVariation (mem_gaugeFixedKernel.1 hk).1.continuous (memLp_of_mem_gaugeFixedKernel hk)
    hy hy₁

/-- The `L²` class of the transported variation `mulVariation k y` of a kernel element `k` of
`L_x`, as a real-linear map on `gaugeFixedKernel x`, for a continuous field `y` with
`|α_y| ≤ 1`. -/
def mulVariationToLp (x : ℂ → EuclideanSpace ℝ (Fin 4)) (hy : Continuous y)
    (hy₁ : ∀ z, 4 * (y z 2 ^ 2 + y z 3 ^ 2) ≤ 1) :
    gaugeFixedKernel x →ₗ[ℝ] Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ) where
  toFun k := (memLp_mulVariation_of_mem_gaugeFixedKernel hy hy₁ k.property).toLp _
  map_add' k k' := by
    simp only [Submodule.coe_add, mulVariation_add_left]
    exact MemLp.toLp_add _ _
  map_smul' t k := by
    simp only [Submodule.coe_smul, mulVariation_smul_left, RingHom.id_apply]
    exact MemLp.toLp_const_smul _ _

/-- The `L²` class `mulVariationToLp x hy hy₁ k` agrees almost everywhere with
`mulVariation k y`. -/
theorem coeFn_mulVariationToLp (hy : Continuous y) (hy₁ : ∀ z, 4 * (y z 2 ^ 2 + y z 3 ^ 2) ≤ 1)
    (k : gaugeFixedKernel x) : mulVariationToLp x hy hy₁ k =ᵐ[volume] mulVariation k y :=
  (memLp_mulVariation_of_mem_gaugeFixedKernel hy hy₁ k.property).coeFn_toLp

/-! ### Kernel elements of separated clusters are almost orthogonal -/

/-- A point is at total distance at least `δ` from two nonempty families of points that are
`δ`-separated. -/
private theorem le_infDist_add_infDist {D₁ D₂ : Multiset ℂ} (hD₁ : D₁ ≠ 0) (hD₂ : D₂ ≠ 0)
    {δ : ℝ} (hsep : ∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) (z : ℂ) :
    δ ≤ infDist z (D₁.toFinset : Set ℂ) + infDist z (D₂.toFinset : Set ℂ) := by
  have hne {D : Multiset ℂ} (hD : D ≠ 0) : (D.toFinset : Set ℂ).Nonempty := by
    simpa [Finset.coe_nonempty, Multiset.toFinset_nonempty] using hD
  obtain ⟨a, ha, h₁⟩ := D₁.toFinset.finite_toSet.isCompact.exists_infDist_eq_dist (hne hD₁) z
  obtain ⟨a', ha', h₂⟩ := D₂.toFinset.finite_toSet.isCompact.exists_infDist_eq_dist (hne hD₂) z
  rw [h₁, h₂]
  calc δ ≤ ‖a - a'‖ := hsep a (Multiset.mem_toFinset.1 ha) a' (Multiset.mem_toFinset.1 ha')
    _ = dist a a' := (dist_eq_norm a a').symm
    _ ≤ dist z a + dist z a' := dist_triangle_left a a' z

/-- At a framed vortex without zeros, the kernel of `L_x` is trivial. -/
private theorem eq_zero_of_mem_gaugeFixedKernel_of_isZeroMultiplicity_zero {m : ℕ}
    (hx : ContDiff ℝ ∞ x) (hxsol : ∀ z, equation x z = 0)
    (hxframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    (hD : IsZeroMultiplicity (sectionValue x) fun z ↦ (0 : Multiset ℂ).count z)
    (hk : k ∈ gaugeFixedKernel x) : k = 0 := by
  have hbot := gaugeFixedKernel_eq_bot_of_forall_sectionValue_ne_zero (hx.of_le (by simp))
    (fun w ↦ by simp [hxsol w]) (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hxframe)
    fun z h ↦ by simpa using (hD.pos_iff (z := z)).2 h
  rwa [hbot, Submodule.mem_bot] at hk

/-- **Kernel elements of separated clusters are almost orthogonal.** For degrees `m₁`, `m₂` and a
rate `0 ≤ c < 1 / 2` there is `K` with the following property. Let `x` and `y` be smooth plane
vortices with the degree-`m₁` and degree-`m₂` end framings and zero divisors `D₁` and `D₂`, with
every zero of `D₁` at distance at least `δ` from every zero of `D₂`. Every `C²` square-integrable
solution `k` of `L_x k = 0` and every `C²` square-integrable solution `k'` of `L_y k' = 0` satisfy

`∫ |k| |k'| ≤ K exp (-(c δ)) ‖k‖₂ ‖k'‖₂`.

The constant depends only on the degrees and the rate: `k` decays exponentially away from the
zeros of `D₁` and `k'` away from those of `D₂`, uniformly over the moduli spaces
(`TauCeti.Vortex.exists_forall_eLpNorm_exp_mul_infDist_smul_le_of_mem_gaugeFixedKernel`), and the
two distances add up to at least `δ`. -/
theorem exists_eLpNorm_norm_mul_norm_le (m₁ m₂ : ℕ) {c : ℝ} (hc₀ : 0 ≤ c) (hc : c < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ),
      ContDiff ℝ ∞ x → ContDiff ℝ ∞ y → (∀ z, equation x z = 0) → (∀ z, equation y z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D₁.count z) →
      IsZeroMultiplicity (sectionValue y) (fun z ↦ D₂.count z) →
      ∀ δ : ℝ, (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) →
      ∀ k ∈ gaugeFixedKernel x, ∀ k' ∈ gaugeFixedKernel y,
        eLpNorm (fun z ↦ ‖k z‖ * ‖k' z‖) 1 ≤
          K * ENNReal.ofReal (Real.exp (-(c * δ))) * eLpNorm k 2 * eLpNorm k' 2 := by
  obtain ⟨K₁, hK₁⟩ := exists_forall_eLpNorm_exp_mul_infDist_smul_le_of_mem_gaugeFixedKernel m₁ hc
  obtain ⟨K₂, hK₂⟩ := exists_forall_eLpNorm_exp_mul_infDist_smul_le_of_mem_gaugeFixedKernel m₂ hc
  refine ⟨K₁ * K₂, fun x y D₁ D₂ hx hy hxsol hysol hxframe hyframe hD₁ hD₂ δ hsep k hk k' hk' ↦
    ?_⟩
  -- Without zeros, the kernel is trivial.
  rcases eq_or_ne D₁ 0 with rfl | hD₁0
  · simp [eq_zero_of_mem_gaugeFixedKernel_of_isZeroMultiplicity_zero hx hxsol hxframe hD₁ hk]
  rcases eq_or_ne D₂ 0 with rfl | hD₂0
  · simp [eq_zero_of_mem_gaugeFixedKernel_of_isZeroMultiplicity_zero hy hysol hyframe hD₂ hk']
  set d₁ : ℂ → ℝ := fun z ↦ infDist z (D₁.toFinset : Set ℂ)
  set d₂ : ℂ → ℝ := fun z ↦ infDist z (D₂.toFinset : Set ℂ)
  have hkc : Continuous k := (mem_gaugeFixedKernel.1 hk).1.continuous
  have hkc' : Continuous k' := (mem_gaugeFixedKernel.1 hk').1.continuous
  have hw₁ : Continuous fun z ↦ Real.exp (c * d₁ z) • k z :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_infDist_pt _))).smul hkc
  have hw₂ : Continuous fun z ↦ Real.exp (c * d₂ z) • k' z :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_infDist_pt _))).smul hkc'
  -- Pointwise, `|k| |k'| ≤ exp (-(c δ)) |exp (c d₁) k| |exp (c d₂) k'|`, as `d₁ + d₂ ≥ δ`.
  have hpt (z : ℂ) : ‖‖k z‖ * ‖k' z‖‖ ≤
      Real.exp (-(c * δ)) * ‖‖Real.exp (c * d₁ z) • k z‖ * ‖Real.exp (c * d₂ z) • k' z‖‖ := by
    have hδ := le_infDist_add_infDist hD₁0 hD₂0 hsep z
    have he : 1 ≤ Real.exp (-(c * δ)) * (Real.exp (c * d₁ z) * Real.exp (c * d₂ z)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    simp only [norm_mul, norm_norm, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc ‖k z‖ * ‖k' z‖ ≤ (Real.exp (-(c * δ)) * (Real.exp (c * d₁ z) * Real.exp (c * d₂ z))) *
          (‖k z‖ * ‖k' z‖) := le_mul_of_one_le_left (by positivity) he
      _ = _ := by ring
  calc eLpNorm (fun z ↦ ‖k z‖ * ‖k' z‖) 1
      ≤ ENNReal.ofReal (Real.exp (-(c * δ))) * eLpNorm (fun z ↦
          ‖Real.exp (c * d₁ z) • k z‖ * ‖Real.exp (c * d₂ z) • k' z‖) 1 :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          (by fun_prop : Continuous fun z ↦ ‖k z‖ * ‖k' z‖).aestronglyMeasurable (.of_forall hpt) 1
    _ ≤ ENNReal.ofReal (Real.exp (-(c * δ))) * (1 * eLpNorm (fun z ↦ Real.exp (c * d₁ z) • k z) 2 *
          eLpNorm (fun z ↦ Real.exp (c * d₂ z) • k' z) 2) := by
        gcongr
        exact eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun u v : EuclideanSpace ℝ (Fin 4) ↦
          ‖u‖ * ‖v‖) 1 (by fun_prop) hw₁.aestronglyMeasurable hw₂.aestronglyMeasurable
          (.of_forall fun z ↦ by simp)
    _ ≤ ENNReal.ofReal (Real.exp (-(c * δ))) * (1 * (K₁ * eLpNorm k 2) * (K₂ * eLpNorm k' 2)) := by
        gcongr
        · exact hK₁ x D₁ hx hxsol hxframe hD₁ k hk
        · exact hK₂ y D₂ hy hysol hyframe hD₂ k' hk'
    _ = ((K₁ * K₂ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(c * δ))) * eLpNorm k 2 *
          eLpNorm k' 2 := by
        push_cast
        ring

/-! ### The transported kernels stay independent at a nearby vortex -/

/-- The real inequality behind the lower bound: if `a ≤ v₁ + η a`, `b ≤ v₂ + η b`,
`v₁² + v₂² - 2 ζ a b ≤ N²` and `N ≤ P + θ (a + b)`, then `(1 - (2η + ζ) - 2θ) (a + b) ≤ 2P`. -/
private theorem mul_add_le_two_mul_of_le {a b v₁ v₂ N P η ζ θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hN : 0 ≤ N) (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (h₁ : a ≤ v₁ + η * a) (h₂ : b ≤ v₂ + η * b) (hN2 : v₁ ^ 2 + v₂ ^ 2 - 2 * (ζ * a * b) ≤ N ^ 2)
    (hP : N ≤ P + θ * (a + b)) :
    (1 - (2 * η + ζ) - 2 * θ) * (a + b) ≤ 2 * P := by
  have hsq (v a : ℝ) (hv : 0 ≤ v) (ha : 0 ≤ a) (h : a ≤ v + η * a) :
      (1 - 2 * η) * a ^ 2 ≤ v ^ 2 := by
    rcases le_total 0 (1 - η) with h' | h'
    · have h'' : (1 - η) * a ≤ v := by linarith
      nlinarith [mul_le_mul h'' h'' (mul_nonneg h' ha) hv, sq_nonneg (η * a)]
    · nlinarith [sq_nonneg a, sq_nonneg v]
  set t := 1 - (2 * η + ζ)
  have hN2' : t * (a ^ 2 + b ^ 2) ≤ N ^ 2 := by
    nlinarith [hsq v₁ a hv₁ ha h₁, hsq v₂ b hv₂ hb h₂, mul_nonneg hζ (sq_nonneg (a - b))]
  have htN : t * (a + b) ≤ 2 * N := by
    rcases le_total t 0 with ht | ht
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg ht (add_nonneg ha hb)]
    · have ht1 : t ≤ 1 := by linarith
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
      nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg (a - b)),
        mul_nonneg (mul_nonneg ht (sub_nonneg.2 ht1)) (add_nonneg (sq_nonneg a) (sq_nonneg b)),
        sq_nonneg N]
  linarith

/-- The `L²` inner product of two classes is at most the `L¹` norm of a pointwise bound for the
product of the norms of their representatives. -/
private theorem ofReal_abs_inner_le_eLpNorm
    {u₁ u₂ : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)}
    {f₁ f₂ : ℂ → EuclideanSpace ℝ (Fin 4)} {g : ℂ → ℝ} (h₁ : u₁ =ᵐ[volume] f₁)
    (h₂ : u₂ =ᵐ[volume] f₂) (hgm : AEStronglyMeasurable g volume)
    (hg : ∀ z, ‖f₁ z‖ * ‖f₂ z‖ ≤ g z) :
    ENNReal.ofReal |⟪u₁, u₂⟫_ℝ| ≤ eLpNorm g 1 := by
  rw [L2.inner_def, eLpNorm_one_eq_lintegral_eNorm hgm, ← Real.eNorm_eq_ofReal_abs]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [h₁, h₂] with z hz₁ hz₂
  rw [hz₁, hz₂, eNorm_le_iff_norm_le]
  exact (norm_inner_le_norm _ _).trans ((hg z).trans (le_abs_self _))

/-- The real form of the lower bound `‖k‖₂ ≤ ‖V‖₂ + K e ‖k‖₂` for a transported variation `V`. -/
private theorem toReal_eLpNorm_le_norm_toLp_add {V w : ℂ → EuclideanSpace ℝ (Fin 4)}
    {K : ℝ≥0} {e : ℝ} (he : 0 ≤ e) (hk : MemLp k 2 volume) (hV : MemLp V 2 volume)
    (h₁ : eLpNorm k 2 ≤ eLpNorm V 2 + eLpNorm w 2)
    (h₂ : eLpNorm w 2 ≤ K * ENNReal.ofReal e * eLpNorm k 2) :
    (eLpNorm k 2).toReal ≤ ‖hV.toLp V‖ + K * e * (eLpNorm k 2).toReal := by
  have hk2 := hk.eLpNorm_ne_top
  have hV2 := hV.eLpNorm_ne_top
  have h := ENNReal.toReal_mono (by finiteness) (h₁.trans (add_le_add le_rfl h₂))
  rwa [ENNReal.toReal_add hV2 (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal he, ENNReal.coe_toReal, ← Lp.norm_toLp V hV] at h

/-- The `L²` inner product of the transports `mulVariation k y` and `mulVariation k' x` is at most
`K e ‖k‖₂ ‖k'‖₂` when `∫ |k| |k'| ≤ K e ‖k‖₂ ‖k'‖₂` and `|α_x|, |α_y| ≤ 1`. -/
private theorem abs_inner_toLp_mulVariation_le {k' : ℂ → EuclideanSpace ℝ (Fin 4)} {K : ℝ≥0}
    {e : ℝ} (he : 0 ≤ e) (hk : Continuous k) (hk' : Continuous k') (hk₂ : MemLp k 2 volume)
    (hk₂' : MemLp k' 2 volume) (hx₁ : ∀ z, 4 * (x z 2 ^ 2 + x z 3 ^ 2) ≤ 1)
    (hy₁ : ∀ z, 4 * (y z 2 ^ 2 + y z 3 ^ 2) ≤ 1) (hV₁ : MemLp (mulVariation k y) 2 volume)
    (hV₂ : MemLp (mulVariation k' x) 2 volume)
    (h : eLpNorm (fun z ↦ ‖k z‖ * ‖k' z‖) 1 ≤
      K * ENNReal.ofReal e * eLpNorm k 2 * eLpNorm k' 2) :
    |⟪hV₁.toLp _, hV₂.toLp _⟫_ℝ| ≤ K * e * (eLpNorm k 2).toReal * (eLpNorm k' 2).toReal := by
  have h' := (ofReal_abs_inner_le_eLpNorm hV₁.coeFn_toLp hV₂.coeFn_toLp
    (by fun_prop : Continuous fun z ↦ ‖k z‖ * ‖k' z‖).aestronglyMeasurable fun z ↦
      mul_le_mul (norm_mulVariation_le (hy₁ z)) (norm_mulVariation_le (hx₁ z)) (norm_nonneg _)
        (norm_nonneg _)).trans h
  have hk2 := hk₂.eLpNorm_ne_top
  have hk2' := hk₂'.eLpNorm_ne_top
  rw [← ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (by finiteness),
    ENNReal.toReal_ofReal (abs_nonneg _)] at h'
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal he] using h'

/-- The Hilbert space estimate behind the lower bound. Let `u = u₁ + u₂` with `a ≤ ‖u₁‖ + η a`,
`b ≤ ‖u₂‖ + η b`, `|⟪u₁, u₂⟫| ≤ ζ a b`, and `u₁`, `u₂` within `θ a` and `θ b` of a closed subspace
`W`. Then the orthogonal projection `P u` of `u` to `W` satisfies
`(1 - (2η + ζ) - 2θ) (a + b) ≤ 2 ‖P u‖`. -/
private theorem mul_add_le_two_mul_norm_starProjection_of_le
    {W : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ))}
    [W.HasOrthogonalProjection] {u u₁ u₂ : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)}
    {a b η ζ θ : ℝ} (hu : u = u₁ + u₂) (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (ha : a ≤ ‖u₁‖ + η * a) (hb : b ≤ ‖u₂‖ + η * b) (hinner : |⟪u₁, u₂⟫_ℝ| ≤ ζ * a * b)
    (h₁ : ‖u₁ - W.starProjection u₁‖ ≤ θ * a) (h₂ : ‖u₂ - W.starProjection u₂‖ ≤ θ * b) :
    (1 - (2 * η + ζ) - 2 * θ) * (a + b) ≤ 2 * ‖W.starProjection u‖ := by
  have hN2 : ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 - 2 * (ζ * a * b) ≤ ‖u‖ ^ 2 := by
    rw [hu, norm_add_sq_real]
    linarith [neg_abs_le ⟪u₁, u₂⟫_ℝ]
  have hproj : ‖u - W.starProjection u‖ ≤ θ * (a + b) := by
    rw [hu, map_add, add_sub_add_comm, mul_add]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  exact mul_add_le_two_mul_of_le ha₀ hb₀ (norm_nonneg u₁) (norm_nonneg u₂) (norm_nonneg u) hη hζ
    ha hb hN2 ((norm_le_norm_add_norm_sub' u (W.starProjection u)).trans (add_le_add le_rfl hproj))

/-- The zero multiplicities of a smooth framed plane vortex are the counts of a divisor. -/
private theorem exists_multiset_isZeroMultiplicity_of_contDiff {m : ℕ} (hx : ContDiff ℝ ∞ x)
    (hxsol : ∀ z, equation x z = 0)
    (hxframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1)) :
    ∃ D : Multiset ℂ, IsZeroMultiplicity (sectionValue x) fun z ↦ D.count z := by
  have hxi (i : Fin 4) : ContDiff ℝ ∞ fun w ↦ x w i := contDiff_euclidean.1 hx i
  exact exists_multiset_isZeroMultiplicity_sectionValue_of_tendsto ((hxi 0).of_le (by simp))
    ((hxi 1).of_le (by simp)) ((hxi 2).differentiable (by simp)) ((hxi 3).differentiable (by simp))
    (fun w ↦ by simp [hxsol w]) (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hxframe)

/-- **The transported kernels stay independent at a nearby vortex.** For degrees `m₁`, `m₂`, `m`
and a rate `0 ≤ c < 1 / 2` there are constants `A` and `B` with the following property. Let `x`
and `y` be smooth plane vortices with the degree-`m₁` and degree-`m₂` end framings and zero
divisors `D₁` and `D₂`, every zero of `D₁` at distance at least `δ` from every zero of `D₂`, and
let `X` be a smooth plane vortex with the degree-`m` end framing within `ε` of the product field
`mulField x y` at every point. Let `k` and `k'` be `C²` square-integrable solutions of `L_x k = 0`
and `L_y k' = 0`, and `u` the `L²` class of `mulVariation k y + mulVariation k' x`, the sum of
their transports to the product field (`TauCeti.Vortex.mulField_comm`). Then the orthogonal
projection `P u` of `u` to the weak kernel of `L_X` satisfies

`(1 - A exp (-(c δ)) - B ε) (‖k‖₂ + ‖k'‖₂) ≤ 2 ‖P u‖`.

The constants depend only on the degrees and the rate. The transports are almost isometric
(`TauCeti.Vortex.eLpNorm_le_eLpNorm_mulVariation_add`), almost orthogonal
(`TauCeti.Vortex.exists_eLpNorm_norm_mul_norm_le`) and close to the weak kernel of `L_X`
(`TauCeti.Vortex.exists_norm_sub_starProjection_mulVariation_le`). -/
theorem exists_mul_add_le_two_mul_norm_starProjection (m₁ m₂ m : ℕ) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc : c < 1 / 2) :
    ∃ A B : ℝ, ∀ (x y X : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ),
      ContDiff ℝ ∞ x → ContDiff ℝ ∞ y → ContDiff ℝ ∞ X →
      (∀ z, equation x z = 0) → (∀ z, equation y z = 0) → (∀ z, equation X z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue X z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D₁.count z) →
      IsZeroMultiplicity (sectionValue y) (fun z ↦ D₂.count z) →
      ∀ ε δ : ℝ, (∀ z, ‖X z - mulField x y z‖ ≤ ε) → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) →
      ∀ k ∈ gaugeFixedKernel x, ∀ k' ∈ gaugeFixedKernel y,
      ∀ u : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ),
        u =ᵐ[volume] mulVariation k y + mulVariation k' x →
        (1 - A * Real.exp (-(c * δ)) - B * ε) * ((eLpNorm k 2).toReal + (eLpNorm k' 2).toReal) ≤
          2 * ‖(weakGaugeFixedKernel X).starProjection u‖ := by
  obtain ⟨K₁, hK₁⟩ := exists_eLpNorm_one_sub_normSq_smul_le m₁ m₂ hc₀ hc
  obtain ⟨K₂, hK₂⟩ := exists_eLpNorm_one_sub_normSq_smul_le m₂ m₁ hc₀ hc
  obtain ⟨K₃, hK₃⟩ := exists_eLpNorm_norm_mul_norm_le m₁ m₂ hc₀ hc
  obtain ⟨A₁, B₁, hAB₁⟩ := exists_norm_sub_starProjection_mulVariation_le m₁ m₂ m hc₀ hc
  obtain ⟨A₂, B₂, hAB₂⟩ := exists_norm_sub_starProjection_mulVariation_le m₂ m₁ m hc₀ hc
  refine ⟨2 * (K₁ + K₂) + K₃ + 2 * max A₁ A₂, 2 * max B₁ B₂, fun x y X D₁ D₂ hx hy hX hxsol hysol
    hXsol hxframe hyframe hXframe hD₁ hD₂ ε δ hε hsep k hk k' hk' u hu ↦ ?_⟩
  set e := Real.exp (-(c * δ))
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans (hε 0)
  obtain ⟨D, hD⟩ := exists_multiset_isZeroMultiplicity_of_contDiff hX hXsol hXframe
  have hx₁ := normSq_le_one_of_tendsto_sectionValue_mul_inv_pow (hx.of_le (by simp)) hxsol hxframe
  have hy₁ := normSq_le_one_of_tendsto_sectionValue_mul_inv_pow (hy.of_le (by simp)) hysol hyframe
  have hk₂ := memLp_of_mem_gaugeFixedKernel hk
  have hk₂' := memLp_of_mem_gaugeFixedKernel hk'
  have hV₁ := memLp_mulVariation_of_mem_gaugeFixedKernel hy.continuous hy₁ hk
  have hV₂ := memLp_mulVariation_of_mem_gaugeFixedKernel hx.continuous hx₁ hk'
  set u₁ := hV₁.toLp _
  set u₂ := hV₂.toLp _
  have hu₁₂ : u = u₁ + u₂ := Lp.ext (hu.trans ((hV₁.coeFn_toLp.add hV₂.coeFn_toLp).symm.trans
    (Lp.coeFn_add _ _).symm))
  -- Each transport loses at most `(K₁ + K₂) e` of its norm.
  have ha := toReal_eLpNorm_le_norm_toLp_add he hk₂ hV₁
    (eLpNorm_le_eLpNorm_mulVariation_add one_le_two (mem_gaugeFixedKernel.1 hk).1.continuous
      hy.continuous hy₁)
    (hK₁ x y D₁ D₂ hx hy hxsol hysol hxframe hyframe hD₁ hD₂ δ hsep k hk)
  have hb := toReal_eLpNorm_le_norm_toLp_add he hk₂' hV₂
    (eLpNorm_le_eLpNorm_mulVariation_add one_le_two (mem_gaugeFixedKernel.1 hk').1.continuous
      hx.continuous hx₁)
    (hK₂ y x D₂ D₁ hy hx hysol hxsol hyframe hxframe hD₂ hD₁ δ
      (fun a ha a' ha' ↦ norm_sub_rev a' a ▸ hsep a' ha' a ha) k' hk')
  -- The transports are almost orthogonal.
  have hinner := abs_inner_toLp_mulVariation_le he (mem_gaugeFixedKernel.1 hk).1.continuous
    (mem_gaugeFixedKernel.1 hk').1.continuous hk₂ hk₂' hx₁ hy₁ hV₁ hV₂
    (hK₃ x y D₁ D₂ hx hy hxsol hysol hxframe hyframe hD₁ hD₂ δ hsep k hk k' hk')
  -- Each transport lies near the weak kernel of `L_X`.
  have h₁ := hAB₁ x y X D₁ D₂ D hx hy hX hxsol hysol hXsol hxframe hyframe hXframe hD₁ hD₂ hD ε δ
    hε hsep k hk u₁ hV₁.coeFn_toLp
  have h₂ := hAB₂ y x X D₂ D₁ D hy hx hX hysol hxsol hXsol hyframe hxframe hXframe hD₂ hD₁ hD ε δ
    (mulField_comm x y ▸ hε) (fun a ha a' ha' ↦ norm_sub_rev a' a ▸ hsep a' ha' a ha) k' hk' u₂
    hV₂.coeFn_toLp
  have h := mul_add_le_two_mul_norm_starProjection_of_le (η := (K₁ + K₂) * e) (ζ := K₃ * e)
    (θ := max A₁ A₂ * e + max B₁ B₂ * ε) hu₁₂ ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg (mul_nonneg (by positivity) he) (mul_nonneg (NNReal.coe_nonneg K₃) he)
    (ha.trans (by gcongr; simp)) (hb.trans (by gcongr; simp)) hinner
    (h₁.trans (by gcongr <;> simp)) (h₂.trans (by gcongr <;> simp))
  linarith

/-! ### The transported kernels span the kernel at a nearby vortex -/

/-- A kernel element of `L_x` with zero `L²` norm vanishes. -/
private theorem eq_zero_of_toReal_eLpNorm_eq_zero (hk : k ∈ gaugeFixedKernel x)
    (h : (eLpNorm k 2).toReal = 0) : k = 0 := by
  have hkc := (mem_gaugeFixedKernel.1 hk).1.continuous
  have h0 := ((ENNReal.toReal_eq_zero_iff _).1 h).resolve_right
    (memLp_of_mem_gaugeFixedKernel hk).eLpNorm_ne_top
  exact (hkc.ae_eq_iff_eq volume continuous_zero).1
    ((eLpNorm_eq_zero_iff two_ne_zero).1 h0)

/-- For `δ ≥ 4 log (2 (|A| + 1))` and `0 ≤ ε ≤ 1 / (2 (|B| + 1))`, the factor
`1 - A exp (-(δ / 4)) - B ε` is positive. -/
private theorem one_sub_mul_exp_sub_mul_pos {A B δ ε : ℝ} (hδ : 4 * Real.log (2 * (|A| + 1)) ≤ δ)
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / (2 * (|B| + 1))) :
    0 < 1 - A * Real.exp (-(1 / 4 * δ)) - B * ε := by
  have he : Real.exp (-(1 / 4 * δ)) ≤ 1 / (2 * (|A| + 1)) := by
    calc Real.exp (-(1 / 4 * δ)) ≤ Real.exp (-Real.log (2 * (|A| + 1))) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 1 / (2 * (|A| + 1)) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
  have hA : A * Real.exp (-(1 / 4 * δ)) ≤ |A| * (1 / (2 * (|A| + 1))) :=
    (mul_le_mul_of_nonneg_right (le_abs_self A) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left he (abs_nonneg A))
  have hB : B * ε ≤ |B| * (1 / (2 * (|B| + 1))) :=
    (mul_le_mul_of_nonneg_right (le_abs_self B) hε₀).trans
      (mul_le_mul_of_nonneg_left hε (abs_nonneg B))
  have hA' : |A| * (1 / (2 * (|A| + 1))) < 1 / 2 := by
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith [abs_nonneg A]
  have hB' : |B| * (1 / (2 * (|B| + 1))) < 1 / 2 := by
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith [abs_nonneg B]
  linarith

/-- **The kernel of a split vortex is spanned by the kernels of its clusters.** For degrees `m₁`
and `m₂` there are a separation `δ₀` and a closeness `ε₀ > 0` with the following property. Let `x`
and `y` be smooth plane vortices with the degree-`m₁` and degree-`m₂` end framings and zero
divisors `D₁` and `D₂`, every zero of `D₁` at distance at least `δ ≥ δ₀` from every zero of `D₂`,
and let `X` be a smooth plane vortex with bounded derivatives and the degree-`(m₁ + m₂)` end
framing within `ε ≤ ε₀` of the product field `mulField x y` at every point. Then the real-linear
map

`(k, k') ↦ P (mulVariation k y + mulVariation k' x)`

from `gaugeFixedKernel x × gaugeFixedKernel y` to the weak kernel of `L_X`, where `P` is the
orthogonal projection, is bijective. So the projections of the transported cluster kernels form a
basis of the kernel at the split vortex. It is injective by the lower bound
`TauCeti.Vortex.exists_mul_add_le_two_mul_norm_starProjection`, and both sides have real dimension
`2 (m₁ + m₂)` (`TauCeti.Vortex.finrank_gaugeFixedKernel_eq_two_mul`,
`TauCeti.Vortex.finrank_weakGaugeFixedKernel_eq_two_mul_of_tendsto_sectionValue_mul_inv_pow`). -/
theorem exists_bijective_orthogonalProjectionOnto_comp_coprod_mulVariationToLp (m₁ m₂ : ℕ) :
    ∃ δ₀ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (x y X : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ)
      (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y), ContDiff ℝ ∞ X →
      ∀ (hxsol : ∀ z, equation x z = 0) (hysol : ∀ z, equation y z = 0), (∀ z, equation X z = 0) →
      ∀ (hxframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ)
          (𝓝 1))
        (hyframe : Tendsto (fun z ↦ sectionValue y z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ)
          (𝓝 1)),
      Tendsto (fun z ↦ sectionValue X z * ((z / (‖z‖ : ℂ)) ^ (m₁ + m₂))⁻¹) (cocompact ℂ) (𝓝 1) →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ X z i) z‖ ≤ C) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D₁.count z) →
      IsZeroMultiplicity (sectionValue y) (fun z ↦ D₂.count z) →
      ∀ ε δ : ℝ, (∀ z, ‖X z - mulField x y z‖ ≤ ε) → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) →
      δ₀ ≤ δ → ε ≤ ε₀ →
      Function.Bijective ((weakGaugeFixedKernel X).orthogonalProjectionOnto.toLinearMap ∘ₗ
        (mulVariationToLp x hy.continuous (normSq_le_one_of_tendsto_sectionValue_mul_inv_pow
          (hy.of_le (by simp)) hysol hyframe)).coprod
        (mulVariationToLp y hx.continuous (normSq_le_one_of_tendsto_sectionValue_mul_inv_pow
          (hx.of_le (by simp)) hxsol hxframe))) := by
  obtain ⟨A, B, hAB⟩ := exists_mul_add_le_two_mul_norm_starProjection m₁ m₂ (m₁ + m₂)
    (c := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨4 * Real.log (2 * (|A| + 1)), 1 / (2 * (|B| + 1)), by positivity, fun x y X D₁ D₂ hx hy
    hX hxsol hysol hXsol hxframe hyframe hXframe hbound hD₁ hD₂ ε δ hε hsep hδ hεε₀ ↦ ?_⟩
  -- For `δ ≥ δ₀` and `ε ≤ ε₀` the factor `1 - A exp (-(δ / 4)) - B ε` is positive.
  have hpos := one_sub_mul_exp_sub_mul_pos hδ ((norm_nonneg _).trans (hε 0)) hεε₀
  have hhol (v : ℂ → EuclideanSpace ℝ (Fin 4)) (hv : ∀ z, equation v z = 0) :
      ∀ z, equation v z 1 = 0 ∧ equation v z 2 = 0 := fun z ↦ by simp [hv z]
  have := finiteDimensional_gaugeFixedKernel (hx.of_le (by simp)) (hhol x hxsol) hxframe
  have := finiteDimensional_gaugeFixedKernel (hy.of_le (by simp)) (hhol y hysol) hyframe
  have := finiteDimensional_weakGaugeFixedKernel_of_tendsto_normSq hX hbound (hhol X hXsol)
    (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hXframe)
  have hx₁ := normSq_le_one_of_tendsto_sectionValue_mul_inv_pow (hx.of_le (by simp)) hxsol hxframe
  have hy₁ := normSq_le_one_of_tendsto_sectionValue_mul_inv_pow (hy.of_le (by simp)) hysol hyframe
  have hinj : Function.Injective ((weakGaugeFixedKernel X).orthogonalProjectionOnto.toLinearMap ∘ₗ
      (mulVariationToLp x hy.continuous hy₁).coprod (mulVariationToLp y hx.continuous hx₁)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨k, k'⟩ h0
    have h := hAB x y X D₁ D₂ hx hy hX hxsol hysol hXsol hxframe hyframe hXframe hD₁ hD₂ ε δ hε
      hsep k k.property k' k'.property _ ((Lp.coeFn_add _ _).trans
        ((coeFn_mulVariationToLp hy.continuous hy₁ k).add
          (coeFn_mulVariationToLp hx.continuous hx₁ k')))
    simp only [LinearMap.comp_apply, LinearMap.coprod_apply, ContinuousLinearMap.coe_coe] at h0
    rw [← Submodule.coe_orthogonalProjectionOnto_apply, h0, ZeroMemClass.coe_zero, norm_zero,
      mul_zero] at h
    have hab : (eLpNorm (k : ℂ → EuclideanSpace ℝ (Fin 4)) 2).toReal +
        (eLpNorm (k' : ℂ → EuclideanSpace ℝ (Fin 4)) 2).toReal ≤ 0 :=
      nonpos_of_mul_nonpos_right h hpos
    have hk₀ : 0 ≤ (eLpNorm (k : ℂ → EuclideanSpace ℝ (Fin 4)) 2).toReal := ENNReal.toReal_nonneg
    have hk₀' : 0 ≤ (eLpNorm (k' : ℂ → EuclideanSpace ℝ (Fin 4)) 2).toReal :=
      ENNReal.toReal_nonneg
    exact Prod.ext (Subtype.ext (eq_zero_of_toReal_eLpNorm_eq_zero k.property (by linarith)))
      (Subtype.ext (eq_zero_of_toReal_eLpNorm_eq_zero k'.property (by linarith)))
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  rw [Module.finrank_prod, finrank_gaugeFixedKernel_eq_two_mul hx (hhol x hxsol) hxframe,
    finrank_gaugeFixedKernel_eq_two_mul hy (hhol y hysol) hyframe,
    finrank_weakGaugeFixedKernel_eq_two_mul_of_tendsto_sectionValue_mul_inv_pow hX hbound
      (hhol X hXsol) hXframe, mul_add]

end TauCeti.Vortex
