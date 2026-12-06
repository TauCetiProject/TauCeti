/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Right invariant Haar measures

On a second countable locally compact group whose left Haar measure `μ` is also right invariant,
every s-finite right invariant measure is a multiple of `μ`
(`MeasureTheory.Measure.exists_eq_smul_of_isMulRightInvariant`). On any measurable group, an
s-finite measure that is left and right invariant, such as this `μ`, is invariant under inversion
(`MeasureTheory.Measure.isInvInvariant_of_isMulRightInvariant`). Mathlib's uniqueness
theorem for Haar measures on second countable groups (`MeasureTheory.Measure.haarMeasure_unique`)
asks for a σ-finite left invariant measure; the first statement weakens σ-finiteness to
s-finiteness and is about right invariant measures.

A continuous involutive anti-automorphism preserves integrals of continuous compactly supported
functions against any left and right invariant measure finite on compact sets
(`TauCeti.integral_comp_eq_self_of_involutive_antiHom`). This needs neither local compactness of
the group nor regularity, full support or σ-finiteness of the measure.

## References

The first statement and its proof are adapted from grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
`src/Lib/Adelic/QuotientMeasure/Basic.lean` (`New.exists_eq_smul_haar`). The second statement
generalises the instance there for `IsInvInvariant` of a right invariant Haar measure, with a
different proof.
-/

public section

open Set

open scoped ENNReal Pointwise

namespace MeasureTheory.Measure

/-- An s-finite measure on a group that is left and right invariant is invariant under inversion.
No topology on the group is needed. On a commutative group, right invariance follows from left
invariance. -/
@[to_additive /-- An s-finite measure on an additive group that is left and right invariant is
invariant under negation. No topology on the group is needed. On a commutative group, right
invariance follows from left invariance. -/]
theorem isInvInvariant_of_isMulRightInvariant {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] : μ.IsInvInvariant := by
  -- Fubini's theorem compares the masses of `s` and `s⁻¹`; this decides every `s` whose mass is
  -- neither `0` nor `∞`, and null sets are preserved by inversion.
  have key {s : Set G} (hs : MeasurableSet s) : μ s * μ s⁻¹ = μ s * μ s := by
    let f : G → ℝ≥0∞ := s.indicator 1
    have hf : Measurable f := measurable_one.indicator hs
    have h := lintegral_lintegral_mul_inv μ μ (fun x y ↦ f x * f y) (by fun_prop)
    have hμ : ∫⁻ x, f x ∂μ = μ s := lintegral_indicator_one hs
    have hμ' : ∫⁻ x, f x⁻¹ ∂μ = μ s⁻¹ := lintegral_indicator_one hs.inv
    have hy (x : G) : ∫⁻ y, f (y * x) * f x⁻¹ ∂μ = μ s * f x⁻¹ := by
      rw [lintegral_mul_const _ (by fun_prop), lintegral_mul_right_eq_self f x, hμ]
    simp_rw [hy, lintegral_const_mul _ hf, hμ] at h
    rwa [lintegral_const_mul _ (by fun_prop), lintegral_mul_const _ hf, hμ, hμ'] at h
  refine ⟨Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.inv_apply]
  by_cases h0 : μ s = 0
  · rw [h0, measure_inv_null, h0]
  have h0' : μ s⁻¹ ≠ 0 := mt (measure_inv_null μ).1 h0
  by_cases htop : μ s = ∞
  · by_contra h
    have h' := (ENNReal.mul_right_inj h0' (htop ▸ h)).1 (key hs.inv)
    rw [inv_inv] at h'
    exact h h'.symm
  · exact (ENNReal.mul_right_inj h0 htop).1 (key hs)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

/-- On a group with a right invariant left Haar measure `μ`, every s-finite right invariant measure
is `d • μ` for some `d ∈ [0, ∞]`. -/
theorem exists_eq_smul_of_isMulRightInvariant [SecondCountableTopology G] [μ.IsMulRightInvariant]
    {ν : Measure G} [SFinite ν] [ν.IsMulRightInvariant] : ∃ d : ℝ≥0∞, ν = d • μ := by
  -- Compare `ν.inv` with `(μ V)⁻¹ • μ` for a set `V` of finite positive measure, by
  -- `measure_mul_lintegral_eq`; right invariance of `μ` makes the weight there one.
  obtain ⟨V, hV_meas, -, hV_pos, hV_fin⟩ :
      ∃ V : Set G, MeasurableSet V ∧ V ⊆ univ ∧ 0 < μ V ∧ μ V < ∞ :=
    μ.exists_subset_measure_lt_top .univ (NeZero.pos _)
  refine ⟨ν.inv V * (μ V)⁻¹, Eq.symm (ext_of_lintegral _ fun f hf ↦ ?_)⟩
  have h_compare : ν.inv V * ∫⁻ y, f y ∂(μ V)⁻¹ • μ =
      ∫⁻ x, ((μ V)⁻¹ • μ) ((· * x) ⁻¹' V) * f x⁻¹ ∂ν.inv :=
    measure_mul_lintegral_eq ν.inv ((μ V)⁻¹ • μ) hV_meas f hf
  have h_weight (x : G) : ((μ V)⁻¹ • μ) ((· * x) ⁻¹' V) = 1 := by
    simp [measure_preimage_mul_right, ENNReal.inv_mul_cancel hV_pos.ne' hV_fin.ne]
  simpa [h_weight, mul_assoc, measurableEmbedding_inv.lintegral_map, inv_def] using h_compare

end MeasureTheory.Measure

namespace TauCeti

open MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The real-valued case of `integral_comp_eq_self_of_involutive_antiHom`. -/
private theorem integral_comp_eq_self_of_involutive_antiHom_real [μ.IsMulRightInvariant]
    (σ : G ≃ₜ G) (hσmul : ∀ x y, σ (x * y) = σ y * σ x)
    (hσσ : Function.Involutive σ) {F : G → ℝ} (hF : Continuous F) (hFc : HasCompactSupport F) :
    ∫ x, F (σ x) ∂μ = ∫ x, F x ∂μ := by
  -- Without local compactness every continuous compactly supported function vanishes.
  rcases hFc.eq_zero_or_locallyCompactSpace_of_group hF with rfl | _
  · simp
  -- The image `ν` of `μ` under `σ` is left invariant because `μ` is right invariant.
  set ν := μ.map σ
  have : IsFiniteMeasureOnCompacts ν := Measure.IsFiniteMeasureOnCompacts.map μ σ
  have : ν.IsMulLeftInvariant := ⟨fun g => by
    have h : (g * ·) ∘ σ = σ ∘ (· * σ g) := funext fun x => by
      rw [Function.comp_apply, Function.comp_apply, hσmul, hσσ g]
    rw [Measure.map_map (measurable_const_mul g) σ.continuous.measurable, h,
      ← Measure.map_map σ.continuous.measurable (measurable_mul_const _), map_mul_right_eq_self]⟩
  have hmap {H : G → ℝ} : ∫ x, H (σ x) ∂μ = ∫ x, H x ∂ν :=
    (integral_map_equiv σ.toMeasurableEquiv H).symm
  -- Both `ν` and `μ` are multiples `a` and `b` of a Haar measure on compactly supported
  -- continuous functions; testing against `g` and `g ∘ σ` gives `a = b`.
  have hscale (κ : Measure G) [IsFiniteMeasureOnCompacts κ] [κ.IsMulLeftInvariant]
      {H : G → ℝ} (hH : Continuous H) (hHc : HasCompactSupport H) :
      ∫ x, H x ∂κ = Measure.haarScalarFactor κ Measure.haar * ∫ x, H x ∂Measure.haar := by
    rw [Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport κ Measure.haar hH hHc,
      integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  obtain ⟨g, hgc, hgn, hg1⟩ := exists_continuous_nonneg_pos (1 : G)
  have hgσc : HasCompactSupport (g ∘ σ) := hgc.comp_homeomorph σ
  have hI : 0 < ∫ x, g x ∂Measure.haar :=
    g.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hgc hgn hg1
  have hJ : 0 ≤ ∫ x, g (σ x) ∂Measure.haar := integral_nonneg fun x => hgn (σ x)
  have h₁ := hscale μ g.continuous hgc
  have h₂ := hscale ν (g.continuous.comp σ.continuous) hgσc
  have h₃ := hscale ν g.continuous hgc
  have h₄ := hscale μ (g.continuous.comp σ.continuous) hgσc
  rw [← hmap] at h₂ h₃
  simp only [Function.comp_apply, hσσ _] at h₂ h₄
  have hab : (Measure.haarScalarFactor ν Measure.haar : ℝ) =
      Measure.haarScalarFactor μ Measure.haar := by
    have h0 : ((Measure.haarScalarFactor μ Measure.haar : ℝ) -
        Measure.haarScalarFactor ν Measure.haar) *
        ((∫ x, g x ∂Measure.haar) + ∫ x, g (σ x) ∂Measure.haar) = 0 := by
      linear_combination h₂ - h₁ + h₃ - h₄
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · linarith
  rw [hmap, hscale ν hF hFc, hscale μ hF hFc, hab]

/-- **Integrals are invariant under a continuous involutive anti-automorphism** `σ`
(`σ (x y) = σ y σ x` and `σ (σ x) = x`) of a group whose measure `μ` is left and right invariant
and finite on compact sets, such as a Haar measure of a unimodular group:
`∫ f (σ x) dμ = ∫ f dμ` for a continuous compactly supported `f`. For `σ = Inv.inv` this is the
inversion formula of a unimodular group. No full-support or regularity assumption on `μ` and no
local compactness of `G` is needed. -/
theorem integral_comp_eq_self_of_involutive_antiHom [μ.IsMulRightInvariant] {σ : G → G}
    (hσc : Continuous σ) (hσmul : ∀ x y, σ (x * y) = σ y * σ x) (hσσ : Function.Involutive σ)
    {f : G → E} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∫ x, f (σ x) ∂μ = ∫ x, f x ∂μ := by
  -- Pass from real-valued integrands to `E`-valued ones by testing against the dual of `E`.
  by_cases hE : CompleteSpace E
  · refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ => ?_
    let e : G ≃ₜ G := ⟨hσσ.toPerm σ, hσc, hσc⟩
    have he : ⇑e = σ := rfl
    have hfi : Integrable f μ := hf.integrable_of_hasCompactSupport hfc
    have hgi : Integrable (fun x => f (σ x)) μ :=
      (hf.comp hσc).integrable_of_hasCompactSupport (by
        simpa only [he] using hfc.comp_homeomorph e)
    rw [← φ.integral_comp_comm hfi, ← φ.integral_comp_comm hgi]
    simpa only [he, Function.comp_apply] using integral_comp_eq_self_of_involutive_antiHom_real e
      (by simpa only [he] using hσmul) (by simpa only [he] using hσσ)
      (φ.continuous.comp hf) (hfc.comp_left φ.map_zero)
  · simp [integral_of_not_completeSpace hE]

end TauCeti
