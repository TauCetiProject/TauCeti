/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Normed
public import TauCeti.MeasureTheory.Function.Campanato.Space
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Campanato's characterization with equivalent norms

Let `μ` be an additive Haar measure on a finite-dimensional real normed space `E` of dimension
`n`, let `p ≥ 1` and `α > 0`, and let `Ω ⊆ E` have the measure density property below a scale
`ρ > 0`: `c μ(B(x, r)) ≤ μ(B(x, r) ∩ Ω)` for `x ∈ Ω` and `0 < r ≤ ρ`. Campanato's theorem
(`TauCeti.MeasureTheory.exists_holderOnWith_ae_eq_iff_campanatoSeminormPow_ne_top`) identifies the
Campanato space `𝓛^{p,λ}(Ω)`, `λ = n + p α`, with the functions agreeing almost everywhere on
`Ω` with an `α`-Hölder function. This file adds the norms: on `Lᵖ(Ω) ∩ 𝓛^{p,λ}(Ω)`, the norm

`‖f‖_{Lᵖ(Ω)} + [f]_{p,λ}`

bounds, up to a constant, the norm `‖g‖_∞ + [g]_α` of the bounded Hölder space
`C^{0,α}(closure Ω)` (`TauCeti.HolderSpace α (closure Ω) F`) of the continuous representative `g`
of `f`, where `[f]_{p,λ}` is the `p`-th root of `TauCeti.MeasureTheory.campanatoSeminormPow`. When
`μ(Ω) < ∞` the converse bound is finite too, so the two norms are equivalent; when `μ(Ω) = ∞` only
the first bound carries information. In the namespace `TauCeti.MeasureTheory`:

* `exists_holderSpace_ae_eq_and_enorm_le_mul_eLpNorm_add_campanatoSeminormPow_rpow`: there is
  a constant `C` such that every `f ∈ Lᵖ(Ω)` with `[f]_{p,λ} < ∞` agrees almost everywhere on
  `Ω` with some `g ∈ C^{0,α}(closure Ω)` with `‖g‖ ≤ C (‖f‖_{Lᵖ(Ω)} + [f]_{p,λ})`;
* `eLpNorm_add_campanatoSeminormPow_rpow_le_mul_enorm`: conversely, for every null-measurable
  set `Ω` and every `p > 0`, a function agreeing almost everywhere on `Ω` with a bounded `α`-Hölder
  function `g` on a set containing `Ω` satisfies
  `‖f‖_{Lᵖ(Ω)} + [f]_{p,λ} ≤ (μ(Ω)^{1/p} + 2^α μ(B(0, 1))^{1/p}) ‖g‖`.

When `μ(Ω) < ∞`, these bounds make restriction to `Ω` an isomorphism of Banach spaces from
`C^{0,α}(closure Ω)` onto the Campanato space `TauCeti.CampanatoSpace μ Ω p (n + p α) F`. In the
namespace `TauCeti`:

* `HolderSpace.toCampanatoSpace`: restriction to `Ω`, as a continuous linear map from `C^{0,α}(s)`,
  `Ω ⊆ s`, to the Campanato space, with the bound `HolderSpace.norm_toCampanatoSpace_le`;
* `holderSpaceEquivCampanatoSpace`: the isomorphism
  `C^{0,α}(closure Ω) ≃L[ℝ] 𝓛^{p,n + p α}(Ω)` on a set with the measure density property. Its
  inverse takes `f` to its continuous representative
  (`holderSpaceEquivCampanatoSpace_symm_ae_eq`).

On a bounded set `Ω` the Lebesgue norm is needed on the left: the Campanato seminorm vanishes on
constants. The first estimate also bounds the supremum of `g`, from the average of `f` over a ball
of radius `ρ`, which the Lebesgue norm controls through the measure density property
(`TauCeti.MeasureTheory.enorm_setAverage_closedBall_restrict_le_mul_eLpNorm`). Bounded Lipschitz
domains have the measure density property at every scale, and there the two estimates are
Campanato's characterization `𝓛^{p,λ}(Ω) = C^{0,α}(closure Ω)` with equivalent norms, for
`n < λ ≤ n + p`.

## References

* S. Campanato, *Proprietà di hölderianità di alcune classi di funzioni*, Ann. Scuola Norm. Sup.
  Pisa (3) 17 (1963), 175–188.
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Theorem 5.5.
-/

public section

noncomputable section

open Filter Metric Set MeasureTheory Module
open scoped NNReal ENNReal

namespace TauCeti

namespace MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {Ω : Set E} {c : ℝ≥0} {p : ℝ}

/-- The Hölder representative behind
`exists_holderSpace_ae_eq_and_enorm_le_mul_eLpNorm_add_campanatoSeminormPow_rpow`. With real
bounds `L` on the Lebesgue norm of `f` and `M` on its mean oscillation constant below the scale
`ρ`, the precise representative of `f` for `μ.restrict Ω` agrees on `Ω` with an element of
`C^{0,α}(closure Ω)` of norm at most `a L + D M ρ^α + 2 · 2^α (D M + a L ρ^(-α))`, where
`a = (c ρⁿ μ(B(0, 1)))^(-1/p)` and `D = 2ⁿ / (c (1 - 2^(-α)))`: the first two terms bound its
supremum and the last its Hölder constant. -/
private lemma exists_holderSpace_eq_preciseRepresentative_and_norm_le [CompleteSpace F]
    {α : ℝ≥0} {ρ L M : ℝ} (hα : 0 < α) (hp : 1 ≤ p) (hc : 0 < c) (hρ : 0 < ρ)
    (hdens : ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ ρ →
      (c : ℝ≥0∞) * μ (closedBall x r) ≤ μ (closedBall x r ∩ Ω))
    (hf : LocallyIntegrable f (μ.restrict Ω)) (hL0 : 0 ≤ L) (hM0 : 0 ≤ M)
    (hL : eLpNorm f (ENNReal.ofReal p) (μ.restrict Ω) ≤ ENNReal.ofReal L)
    (hosc : ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ ρ →
      ⨍ y in closedBall x r, ‖f y - ⨍ z in closedBall x r, f z ∂μ.restrict Ω‖ ∂μ.restrict Ω ≤
        M * r ^ (α : ℝ)) :
    ∃ g : HolderSpace α (closure Ω) F,
      (∀ x (hx : x ∈ Ω), g ⟨x, subset_closure hx⟩ = preciseRepresentative (μ.restrict Ω) f x) ∧
      ‖g‖ ≤ (c * ρ ^ (finrank ℝ E : ℝ) * μ.real (closedBall 0 1)) ^ (-p⁻¹) * L +
        2 ^ finrank ℝ E / (c * (1 - 2 ^ (-(α : ℝ)))) * (M * ρ ^ (α : ℝ)) +
        2 * 2 ^ (α : ℝ) * (2 ^ finrank ℝ E / (c * (1 - 2 ^ (-(α : ℝ)))) * M +
          (c * ρ ^ (finrank ℝ E : ℝ) * μ.real (closedBall 0 1)) ^ (-p⁻¹) * L *
            ρ ^ (-(α : ℝ))) := by
  set a : ℝ := (c * ρ ^ (finrank ℝ E : ℝ) * μ.real (closedBall 0 1)) ^ (-p⁻¹)
  set D : ℝ := 2 ^ finrank ℝ E / (c * (1 - 2 ^ (-(α : ℝ))))
  have ha : 0 ≤ a := Real.rpow_nonneg (by positivity) _
  have hD : 0 ≤ D := two_pow_div_mul_one_sub_two_rpow_neg_nonneg (NNReal.coe_pos.2 hα)
  have hfρ : ∀ x, IntegrableOn f (closedBall x ρ) (μ.restrict Ω) := fun x ↦
    hf.integrableOn_isCompact (isCompact_closedBall x ρ)
  -- The Lebesgue norm bounds the averages over the balls of radius `ρ`.
  have havg : ∀ x ∈ Ω, ‖⨍ y in closedBall x ρ, f y ∂μ.restrict Ω‖ ≤ a * L := fun x hx ↦ by
    have h := (enorm_setAverage_closedBall_restrict_le_mul_eLpNorm hp hc hρ
      (hdens x hx ρ hρ le_rfl)).trans (mul_le_mul' le_rfl hL)
    rw [← ENNReal.ofReal_mul ha, ← ofReal_norm] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha hL0)).1 h
  -- So do the values of the precise representative, which lie near these averages.
  have hsup : ∀ x ∈ Ω, ‖preciseRepresentative (μ.restrict Ω) f x‖ ≤ a * L + D * (M * ρ ^ (α : ℝ)) :=
    fun x hx ↦ by
      have h := norm_setAverage_closedBall_restrict_sub_preciseRepresentative_le
        (α := (α : ℝ)) hα hc (hfρ x) (hdens x hx) (hosc x hx) hρ le_rfl
      rw [norm_sub_rev] at h
      exact (norm_le_insert' _ _).trans (add_le_add (havg x hx) h)
  obtain ⟨g, hg, hgS⟩ := HolderSpace.exists_apply_eq_and_norm_le_of_holderOnWith hα
    (by positivity) hsup
    (holderOnWith_preciseRepresentative_restrict_of_setAverage_norm_sub_le_of_norm_le hα hc hρ
      hdens (fun x _ ↦ hfρ x) hosc havg)
  exact ⟨g, hg, hgS.trans_eq (by rw [Real.coe_toNNReal _ (by positivity)])⟩

/-- **Campanato's characterization with norms, from the Campanato space to the Hölder space.**
Let `α > 0`, `p ≥ 1`, `c > 0` and `ρ > 0`, and let `Ω` be a null-measurable set with density at
least `c` in every closed ball centred in `Ω` of radius `0 < r ≤ ρ`:
`c μ(B(x, r)) ≤ μ(B(x, r) ∩ Ω)`. There is a constant `C` such that every `f ∈ Lᵖ(Ω)` lying in the
Campanato space `𝓛^{p,λ}(Ω)`, `λ = n + p α` with `n` the dimension, agrees almost everywhere on `Ω`
with an element `g` of the bounded Hölder space `C^{0,α}(closure Ω)` of norm

`‖g‖_∞ + [g]_α ≤ C (‖f‖_{Lᵖ(Ω)} + [f]_{p,λ})`,

where `[f]_{p,λ}` is the `p`-th root of `campanatoSeminormPow`. The set `Ω` need not be bounded.
-/
theorem exists_holderSpace_ae_eq_and_enorm_le_mul_eLpNorm_add_campanatoSeminormPow_rpow
    [CompleteSpace F] {α : ℝ≥0} {ρ : ℝ} (hα : 0 < α) (hp : 1 ≤ p) (hc : 0 < c) (hρ : 0 < ρ)
    (hΩ : NullMeasurableSet Ω μ)
    (hdens : ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ ρ →
      (c : ℝ≥0∞) * μ (closedBall x r) ≤ μ (closedBall x r ∩ Ω)) :
    ∃ C : ℝ≥0, ∀ f : E → F, MemLp f (ENNReal.ofReal p) (μ.restrict Ω) →
      campanatoSeminormPow μ Ω p (finrank ℝ E + p * α) f ≠ ⊤ →
      ∃ g : HolderSpace α (closure Ω) F,
        (∀ᵐ x ∂μ.restrict Ω, ∀ hx : x ∈ closure Ω, g ⟨x, hx⟩ = f x) ∧
        ‖g‖ₑ ≤ C * (eLpNorm f (ENNReal.ofReal p) (μ.restrict Ω) +
          campanatoSeminormPow μ Ω p (finrank ℝ E + p * α) f ^ p⁻¹) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  set n : ℝ := (finrank ℝ E : ℝ)
  set ω : ℝ := μ.real (closedBall (0 : E) 1)
  set D : ℝ := 2 ^ finrank ℝ E / (c * (1 - 2 ^ (-(α : ℝ))))
  set a : ℝ := (c * ρ ^ n * ω) ^ (-p⁻¹)
  set b : ℝ := (c * ω) ^ (-p⁻¹)
  set C₁ : ℝ := a * (1 + 2 * 2 ^ (α : ℝ) * ρ ^ (-(α : ℝ)))
  set C₂ : ℝ := b * D * (ρ ^ (α : ℝ) + 2 * 2 ^ (α : ℝ))
  have hω : 0 < ω := measureReal_closedBall_pos μ 0 one_pos
  have hD : 0 ≤ D := two_pow_div_mul_one_sub_two_rpow_neg_nonneg (NNReal.coe_pos.2 hα)
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨Real.toNNReal (C₁ + C₂), fun f hf hfin ↦ ?_⟩
  set L : ℝ := (eLpNorm f (ENNReal.ofReal p) (μ.restrict Ω)).toReal
  set Mp : ℝ≥0 := (campanatoSeminormPow μ Ω p (n + p * α) f).toNNReal
  have hL : eLpNorm f (ENNReal.ofReal p) (μ.restrict Ω) = ENNReal.ofReal L :=
    (ENNReal.ofReal_toReal hf.eLpNorm_ne_top).symm
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hm0 : 0 ≤ (Mp : ℝ) ^ p⁻¹ := Real.rpow_nonneg Mp.coe_nonneg _
  have hloc : LocallyIntegrable f (μ.restrict Ω) :=
    hf.locallyIntegrable (ENNReal.one_le_ofReal.2 hp)
  -- The Campanato seminorm bounds the mean oscillation by `M r^α`, `M = b Mp^(1/p)`.
  have hM : ((Mp : ℝ) / (c * ω)) ^ p⁻¹ = b * (Mp : ℝ) ^ p⁻¹ := by
    rw [Real.div_rpow Mp.coe_nonneg (by positivity), div_eq_mul_inv, mul_comm,
      ← Real.rpow_neg (by positivity)]
  obtain ⟨g, hg, hgS⟩ := exists_holderSpace_eq_preciseRepresentative_and_norm_le
    (M := ((Mp : ℝ) / (c * ω)) ^ p⁻¹) hα hp hc hρ hdens hloc hL0 (by positivity) hL.le
    fun x hx r hr hrρ ↦ setAverage_norm_sub_le_of_campanatoSeminormPow_le hp hc
      (ENNReal.coe_toNNReal hfin).ge hx hr (hdens x hx r hr hrρ)
  refine ⟨g, ?_, ?_⟩
  · filter_upwards [ae_eq_preciseRepresentative_of_hasBesicovitchCovering hloc,
      ae_restrict_mem₀ hΩ] with x hx hxΩ _
    exact (hg x hxΩ).trans hx.symm
  -- The bound `C₁ L + C₂ m ≤ (C₁ + C₂) (L + m)` with `m = Mp^(1/p)`, read in `ℝ≥0∞`.
  have hreal : ‖g‖ ≤ (C₁ + C₂) * (L + (Mp : ℝ) ^ p⁻¹) :=
    calc ‖g‖ ≤ C₁ * L + C₂ * (Mp : ℝ) ^ p⁻¹ := hgS.trans_eq <| by
          rw [hM]
          simp only [C₁, C₂, a, b, D, n]
          ring
      _ ≤ (C₁ + C₂) * (L + (Mp : ℝ) ^ p⁻¹) := by nlinarith
  have hcamp : campanatoSeminormPow μ Ω p (n + p * α) f ^ p⁻¹ =
      ENNReal.ofReal ((Mp : ℝ) ^ p⁻¹) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg Mp.coe_nonneg (inv_nonneg.2 hp0.le),
      ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hfin]
  calc ‖g‖ₑ = ENNReal.ofReal ‖g‖ := (ofReal_norm g).symm
    _ ≤ ENNReal.ofReal ((C₁ + C₂) * (L + (Mp : ℝ) ^ p⁻¹)) := ENNReal.ofReal_le_ofReal hreal
    _ = _ := by rw [ENNReal.ofReal_mul (add_nonneg hC₁ hC₂), ENNReal.ofReal_add hL0 hm0, ← hL,
      ← hcamp, ENNReal.ofNNReal_toNNReal]

/-- **Campanato's characterization with norms, from the Hölder space to the Campanato space.** Let
`p > 0` and let `Ω ⊆ s` be a null-measurable set. If `f` agrees almost everywhere on `Ω` with an
element `g` of the bounded Hölder space `C^{0,α}(s)`, then

`‖f‖_{Lᵖ(Ω)} + [f]_{p,λ} ≤ (μ(Ω)^(1/p) + 2^α μ(B(0, 1))^(1/p)) (‖g‖_∞ + [g]_α)`,

where `λ = n + p α` with `n` the dimension and `[f]_{p,λ}` is the `p`-th root of
`campanatoSeminormPow`. -/
theorem eLpNorm_add_campanatoSeminormPow_rpow_le_mul_enorm [CompleteSpace F] {α : ℝ≥0} {s : Set E}
    (hp : 0 < p) (hΩ : NullMeasurableSet Ω μ) (hΩs : Ω ⊆ s) (g : HolderSpace α s F)
    (hfg : ∀ᵐ x ∂μ.restrict Ω, ∀ hx : x ∈ s, g ⟨x, hx⟩ = f x) :
    eLpNorm f (ENNReal.ofReal p) (μ.restrict Ω) +
        campanatoSeminormPow μ Ω p (finrank ℝ E + p * α) f ^ p⁻¹ ≤
      (μ Ω ^ p⁻¹ + 2 ^ (α : ℝ) * μ (closedBall 0 1) ^ p⁻¹) * ‖g‖ₑ := by
  -- The values of `g`, extended by zero off `s`.
  set h : E → F := Function.extend Subtype.val g 0
  have hgh : ∀ x : s, h x = g x := fun x ↦ Subtype.val_injective.extend_apply _ _ x
  have hfh : f =ᵐ[μ.restrict Ω] h := by
    filter_upwards [hfg, ae_restrict_mem₀ hΩ] with x hx hxΩ
    rw [← hx (hΩs hxΩ), hgh ⟨x, hΩs hxΩ⟩]
  have hcont : ContinuousOn h s := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert g.continuous using 1
    exact funext hgh
  have hhm : AEStronglyMeasurable h (μ.restrict Ω) := by
    obtain ⟨t, htΩ, ht, htae⟩ := hΩ.exists_measurable_subset_ae_eq
    rw [← Measure.restrict_congr_set htae]
    exact (hcont.mono (htΩ.trans hΩs)).aestronglyMeasurable ht
  rw [eLpNorm_congr_ae hfh, campanatoSeminormPow_congr_ae hfh, add_mul]
  refine add_le_add ?_ ?_
  · -- The supremum norm bounds the Lebesgue norm.
    refine (eLpNorm_le_of_ae_bound hhm (ae_of_all _ fun x ↦ ?_ : ∀ᵐ x ∂μ.restrict Ω,
      ‖h x‖ ≤ ‖g‖)).trans_eq ?_
    · by_cases hx : x ∈ s
      · rw [hgh ⟨x, hx⟩]
        exact g.norm_apply_le _
      · rw [show h x = 0 from Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx (hy ▸ y.property)]
        simp
    · rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hp.le, ofReal_norm]
  · -- The Hölder seminorm bounds the Campanato seminorm.
    have hH : HolderOnWith ‖g‖₊ α h Ω :=
      (g.holderOnWith_of_apply_eq fun x ↦ (hgh x).symm).mono hΩs
    calc campanatoSeminormPow μ Ω p (finrank ℝ E + p * α) h ^ p⁻¹
        ≤ (ENNReal.ofReal ((2 ^ (α : ℝ) * ‖g‖₊) ^ p) * μ (closedBall 0 1)) ^ p⁻¹ :=
          ENNReal.rpow_le_rpow (campanatoSeminormPow_le_of_holderOnWith hp.le hΩ hH hhm)
            (inv_nonneg.2 hp.le)
      _ = 2 ^ (α : ℝ) * μ (closedBall 0 1) ^ p⁻¹ * ‖g‖ₑ := by
        -- Taking the `p`-th root undoes the `p`-th power of the Hölder constant `2^α ‖g‖`.
        have hK : ((2 ^ (α : ℝ) * ‖g‖₊ : ℝ) ^ p) ^ p⁻¹ = 2 ^ (α : ℝ) * ‖g‖₊ :=
          Real.rpow_rpow_inv (by positivity) hp.ne'
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp.le),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.2 hp.le), hK,
          ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos two_pos]
        simp only [ENNReal.ofReal_ofNat, coe_nnNorm, ofReal_norm]
        ring

end MeasureTheory

/-! ### The isomorphism of Banach spaces -/

section Equiv

open MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} {Ω s : Set E} {α : ℝ≥0}
  {p lam : ℝ} [hp : Fact (1 ≤ ENNReal.ofReal p)]

namespace HolderSpace

omit [BorelSpace E] in
/-- The constant `μ(Ω)^(1/p) + 2^α μ(B(0, 1))^(1/p)` of `norm_toCampanatoSpace_le` is finite. -/
private theorem rpow_add_mul_rpow_ne_top (hμ : μ Ω ≠ ⊤) (α : ℝ≥0) :
    μ Ω ^ p⁻¹ + 2 ^ (α : ℝ) * μ (closedBall 0 1) ^ p⁻¹ ≠ ⊤ := by
  have hpi : 0 ≤ p⁻¹ := inv_nonneg.2 (ENNReal.ofReal_pos.1 (zero_lt_one.trans_le hp.out)).le
  exact ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg hpi hμ, ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg α.coe_nonneg ENNReal.ofNat_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg hpi measure_closedBall_lt_top.ne)⟩

/-- A function agreeing almost everywhere on `Ω` with a bounded Hölder function lies in
`Lᵖ(Ω) ∩ 𝓛^{p,λ}(Ω)`, `λ = n + p α`, when `Ω` has finite measure. -/
private theorem memLp_and_campanatoSeminormPow_ne_top (hΩ : NullMeasurableSet Ω μ)
    (hμ : μ Ω ≠ ⊤) (hΩs : Ω ⊆ s) (hlam : lam = finrank ℝ E + p * α) (g : HolderSpace α s F)
    (hfg : ∀ᵐ x ∂μ.restrict Ω, ∀ hx : x ∈ s, g ⟨x, hx⟩ = f x) :
    MemLp f (ENNReal.ofReal p) (μ.restrict Ω) ∧ campanatoSeminormPow μ Ω p lam f ≠ ⊤ := by
  have hp0 : 0 < p := ENNReal.ofReal_pos.1 (zero_lt_one.trans_le hp.out)
  have h := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (rpow_add_mul_rpow_ne_top hμ α) eNorm_ne_top)
    (eLpNorm_add_campanatoSeminormPow_rpow_le_mul_enorm hp0 hΩ hΩs g hfg)
  rw [ENNReal.add_ne_top, ← hlam] at h
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.2 hp0).ne').2 h.1.lt_top,
    fun htop ↦ h.2 (by rw [htop, ENNReal.top_rpow_of_pos (inv_pos.2 hp0)])⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
  [CompleteSpace F] in
/-- The extension by zero of `g` agrees with `g`. -/
private theorem ae_apply_eq_extend (g : HolderSpace α s F) :
    ∀ᵐ x ∂μ.restrict Ω, ∀ hx : x ∈ s, g ⟨x, hx⟩ = Function.extend Subtype.val g 0 x :=
  ae_of_all _ fun x hx ↦ (Subtype.val_injective.extend_apply g 0 ⟨x, hx⟩).symm

/-- The class on `Ω` of the extension by zero of `g`, as an element of the Campanato space. -/
private def toCampanatoSpaceFun (hΩ : NullMeasurableSet Ω μ) (hμ : μ Ω ≠ ⊤) (hΩs : Ω ⊆ s)
    (hlam : lam = finrank ℝ E + p * α) (g : HolderSpace α s F) : CampanatoSpace μ Ω p lam F :=
  have h := memLp_and_campanatoSeminormPow_ne_top hΩ hμ hΩs hlam g g.ae_apply_eq_extend
  .of (Function.extend Subtype.val g 0) h.1 h.2

private theorem toLp_toCampanatoSpaceFun_ae_eq (hΩ : NullMeasurableSet Ω μ) (hμ : μ Ω ≠ ⊤)
    (hΩs : Ω ⊆ s) (hlam : lam = finrank ℝ E + p * α) (g : HolderSpace α s F) :
    ∀ᵐ x ∂μ.restrict Ω, ∀ hx : x ∈ s,
      CampanatoSpace.toLp (toCampanatoSpaceFun hΩ hμ hΩs hlam g) x = g ⟨x, hx⟩ := by
  have h : CampanatoSpace.toLp (toCampanatoSpaceFun hΩ hμ hΩs hlam g) =ᵐ[μ.restrict Ω]
      Function.extend Subtype.val g 0 := CampanatoSpace.toLp_of_ae_eq _ _
  filter_upwards [h, g.ae_apply_eq_extend] with x hx hgx hxs
  rw [hx, hgx hxs]

/-- The linear map underlying `toCampanatoSpace`. -/
private def toCampanatoSpaceₗ (hΩ : NullMeasurableSet Ω μ) (hμ : μ Ω ≠ ⊤) (hΩs : Ω ⊆ s)
    (hlam : lam = finrank ℝ E + p * α) : HolderSpace α s F →ₗ[ℝ] CampanatoSpace μ Ω p lam F where
  toFun := toCampanatoSpaceFun hΩ hμ hΩs hlam
  map_add' g₁ g₂ := CampanatoSpace.ext <| by
    have h := toLp_toCampanatoSpaceFun_ae_eq (F := F) hΩ hμ hΩs hlam
    rw [map_add]
    filter_upwards [h (g₁ + g₂), h g₁, h g₂,
      Lp.coeFn_add (toCampanatoSpaceFun hΩ hμ hΩs hlam g₁).toLp
        (toCampanatoSpaceFun hΩ hμ hΩs hlam g₂).toLp,
      ae_restrict_mem₀ hΩ] with x h h₁ h₂ hadd hx
    rw [h (hΩs hx), hadd, Pi.add_apply, h₁ (hΩs hx), h₂ (hΩs hx), add_apply]
  map_smul' c g := CampanatoSpace.ext <| by
    have h := toLp_toCampanatoSpaceFun_ae_eq (F := F) hΩ hμ hΩs hlam
    rw [RingHom.id_apply, map_smul]
    filter_upwards [h (c • g), h g, Lp.coeFn_smul c (toCampanatoSpaceFun hΩ hμ hΩs hlam g).toLp,
      ae_restrict_mem₀ hΩ] with x h h₁ hsmul hx
    rw [h (hΩs hx), hsmul, Pi.smul_apply, h₁ (hΩs hx), smul_apply]

private theorem norm_toCampanatoSpaceₗ_le (hΩ : NullMeasurableSet Ω μ) (hμ : μ Ω ≠ ⊤)
    (hΩs : Ω ⊆ s) (hlam : lam = finrank ℝ E + p * α) (g : HolderSpace α s F) :
    ‖toCampanatoSpaceₗ hΩ hμ hΩs hlam g‖ ≤
      (μ Ω ^ p⁻¹ + 2 ^ (α : ℝ) * μ (closedBall 0 1) ^ p⁻¹).toReal * ‖g‖ := by
  have hp0 : 0 < p := ENNReal.ofReal_pos.1 (zero_lt_one.trans_le hp.out)
  subst hlam
  have h := eLpNorm_add_campanatoSeminormPow_rpow_le_mul_enorm hp0 hΩ hΩs g g.ae_apply_eq_extend
  have h' := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (rpow_add_mul_rpow_ne_top hμ α) eNorm_ne_top) h
  rw [ENNReal.toReal_mul, toReal_eNorm] at h'
  refine le_of_eq_of_le ?_ h'
  rw [← toReal_eNorm]
  exact congrArg _ (CampanatoSpace.enorm_of _ _)

/-- **Hölder functions lie in the Campanato space.** For a null-measurable set `Ω` of finite
measure, `Ω ⊆ s`, restricting to `Ω` is a continuous linear map from the bounded Hölder space
`C^{0,α}(s)` to the Campanato space `𝓛^{p,λ}(Ω)`, where `λ = n + p α` with `n` the dimension. -/
def toCampanatoSpace (hΩ : NullMeasurableSet Ω μ) (hμ : μ Ω ≠ ⊤) (hΩs : Ω ⊆ s)
    (hlam : lam = finrank ℝ E + p * α) : HolderSpace α s F →L[ℝ] CampanatoSpace μ Ω p lam F :=
  (toCampanatoSpaceₗ hΩ hμ hΩs hlam).mkContinuous _ (norm_toCampanatoSpaceₗ_le hΩ hμ hΩs hlam)

/-- The image of a Hölder function `g` in the Campanato space is represented by `g` on `Ω`. -/
theorem toLp_toCampanatoSpace_ae_eq (hΩ : NullMeasurableSet Ω μ) (hμ : μ Ω ≠ ⊤) (hΩs : Ω ⊆ s)
    (hlam : lam = finrank ℝ E + p * α) (g : HolderSpace α s F) :
    ∀ᵐ x ∂μ.restrict Ω, ∀ hx : x ∈ s,
      CampanatoSpace.toLp (toCampanatoSpace hΩ hμ hΩs hlam g) x = g ⟨x, hx⟩ :=
  toLp_toCampanatoSpaceFun_ae_eq hΩ hμ hΩs hlam g

/-- The Campanato norm is at most `μ(Ω)^(1/p) + 2^α μ(B(0, 1))^(1/p)` times the Hölder norm. -/
theorem norm_toCampanatoSpace_le (hΩ : NullMeasurableSet Ω μ) (hμ : μ Ω ≠ ⊤) (hΩs : Ω ⊆ s)
    (hlam : lam = finrank ℝ E + p * α) :
    ‖toCampanatoSpace (F := F) hΩ hμ hΩs hlam‖ ≤
      (μ Ω ^ p⁻¹ + 2 ^ (α : ℝ) * μ (closedBall 0 1) ^ p⁻¹).toReal :=
  LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- On a set with positive density around each of its points, a continuous function on the closure
is determined by its values at almost every point of the set. -/
private theorem eq_of_ae_eq
    (hdens : ∃ c : ℝ≥0, 0 < c ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ ρ →
      (c : ℝ≥0∞) * μ (closedBall x r) ≤ μ (closedBall x r ∩ Ω))
    (hΩ : NullMeasurableSet Ω μ) {g₁ g₂ : HolderSpace α (closure Ω) F}
    (h : ∀ᵐ x ∂μ.restrict Ω, ∀ hx : x ∈ closure Ω, g₁ ⟨x, hx⟩ = g₂ ⟨x, hx⟩) : g₁ = g₂ := by
  obtain ⟨c, hc, ρ, hρ, hdens⟩ := hdens
  have hclosed : IsClosed {x : closure Ω | g₁ x = g₂ x} := isClosed_eq g₁.continuous g₂.continuous
  -- Near each point of `Ω` there are points of `Ω` at which `g₁` and `g₂` agree.
  have hmem (x : E) (hx : x ∈ Ω) : g₁ ⟨x, subset_closure hx⟩ = g₂ ⟨x, subset_closure hx⟩ := by
    refine hclosed.closure_subset_iff.2 subset_rfl (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
    set r := min (ε / 2) ρ
    have hr : 0 < r := lt_min (half_pos hε) hρ
    have hpos : μ.restrict Ω (closedBall x r) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_closedBall]
      exact ((ENNReal.mul_pos (ENNReal.coe_ne_zero.2 hc.ne')
        (measure_closedBall_pos μ x hr).ne').trans_le (hdens x hx r hr (min_le_right _ _))).ne'
    have hne : (ae ((μ.restrict Ω).restrict (closedBall x r))).NeBot := ae_restrict_neBot.2 hpos
    have hae : ∀ᵐ y ∂(μ.restrict Ω).restrict (closedBall x r),
        (∀ hy : y ∈ closure Ω, g₁ ⟨y, hy⟩ = g₂ ⟨y, hy⟩) ∧ y ∈ Ω ∧ y ∈ closedBall x r := by
      filter_upwards [ae_restrict_of_ae h, ae_restrict_of_ae (ae_restrict_mem₀ hΩ),
        ae_restrict_mem measurableSet_closedBall] with y h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩
    obtain ⟨y, hy, hyΩ, hyr⟩ := hae.exists
    refine ⟨⟨y, subset_closure hyΩ⟩, hy _, ?_⟩
    rw [Subtype.dist_eq, dist_comm]
    linarith [mem_closedBall.1 hyr, min_le_left (ε / 2) ρ]
  ext ⟨x, hx⟩
  have hd : Dense ((↑) ⁻¹' Ω : Set (closure Ω)) := by
    rw [Subtype.dense_iff]
    simp [Subtype.image_preimage_coe, inter_eq_right.2 subset_closure]
  exact hclosed.closure_subset_iff.2 (fun y hy ↦ hmem y hy) (hd ⟨x, hx⟩)

end HolderSpace

/-- **Campanato's theorem: `C^{0,α}(closure Ω) = 𝓛^{p,λ}(Ω)` as Banach spaces.** Let `α > 0`,
`1 ≤ p < ∞` and `λ = n + p α`, where `n` is the dimension, and let `Ω` be a null-measurable set of
finite measure with the measure density property below some scale `ρ > 0`: there is `c > 0` with
`c μ(B(x, r)) ≤ μ(B(x, r) ∩ Ω)` for `x ∈ Ω` and `0 < r ≤ ρ`. Restricting to `Ω` is an isomorphism
from the bounded Hölder space `C^{0,α}(closure Ω)` onto the Campanato space `𝓛^{p,λ}(Ω)`. Its
inverse takes `f` to its continuous representative
(`TauCeti.holderSpaceEquivCampanatoSpace_symm_ae_eq`). -/
def holderSpaceEquivCampanatoSpace (hα : 0 < α) (hΩ : NullMeasurableSet Ω μ) (hμ : μ Ω ≠ ⊤)
    (hdens : ∃ c : ℝ≥0, 0 < c ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ ρ →
      (c : ℝ≥0∞) * μ (closedBall x r) ≤ μ (closedBall x r ∩ Ω))
    (hlam : lam = finrank ℝ E + p * α) :
    HolderSpace α (closure Ω) F ≃L[ℝ] CampanatoSpace μ Ω p lam F :=
  .ofBijective (HolderSpace.toCampanatoSpace hΩ hμ subset_closure hlam)
    (LinearMap.ker_eq_bot.2 fun g₁ g₂ h ↦ HolderSpace.eq_of_ae_eq hdens hΩ <| by
      filter_upwards [g₁.toLp_toCampanatoSpace_ae_eq hΩ hμ subset_closure hlam,
        g₂.toLp_toCampanatoSpace_ae_eq hΩ hμ subset_closure hlam] with x h₁ h₂ hx
      rw [← h₁ hx, ← h₂ hx]
      exact congrArg (fun f ↦ CampanatoSpace.toLp f x) h)
    (LinearMap.range_eq_top.2 fun f ↦ by
      obtain ⟨c, hc, ρ, hρ, hdens⟩ := hdens
      obtain ⟨C, hC⟩ :=
        exists_holderSpace_ae_eq_and_enorm_le_mul_eLpNorm_add_campanatoSeminormPow_rpow (F := F)
          hα (ENNReal.one_le_ofReal.1 hp.out) hc hρ hΩ hdens
      obtain ⟨g, hg, -⟩ := hC _ (Lp.memLp f.toLp)
        (by rw [← hlam]; exact f.campanatoSeminormPow_toLp_ne_top)
      refine ⟨g, CampanatoSpace.ext ?_⟩
      filter_upwards [hg, g.toLp_toCampanatoSpace_ae_eq hΩ hμ subset_closure hlam,
        ae_restrict_mem₀ hΩ] with x h₁ h₂ hx
      exact (h₂ (subset_closure hx)).trans (h₁ _))

section

variable (hα : 0 < α) (hΩ : NullMeasurableSet Ω μ) (hμ : μ Ω ≠ ⊤)
  (hdens : ∃ c : ℝ≥0, 0 < c ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ ρ →
    (c : ℝ≥0∞) * μ (closedBall x r) ≤ μ (closedBall x r ∩ Ω))
  (hlam : lam = finrank ℝ E + p * α)

/-- The isomorphism `C^{0,α}(closure Ω) ≃ 𝓛^{p,λ}(Ω)` is the restriction map
`TauCeti.HolderSpace.toCampanatoSpace`. -/
@[simp]
theorem holderSpaceEquivCampanatoSpace_apply (g : HolderSpace α (closure Ω) F) :
    holderSpaceEquivCampanatoSpace hα hΩ hμ hdens hlam g =
      g.toCampanatoSpace hΩ hμ subset_closure hlam := (rfl)

/-- The inverse of `C^{0,α}(closure Ω) ≃ 𝓛^{p,λ}(Ω)` takes `f` to a Hölder continuous function on
the closure of `Ω` agreeing with `f` almost everywhere on `Ω`. -/
theorem holderSpaceEquivCampanatoSpace_symm_ae_eq (f : CampanatoSpace μ Ω p lam F) :
    ∀ᵐ x ∂μ.restrict Ω, ∀ hx : x ∈ closure Ω,
      (holderSpaceEquivCampanatoSpace hα hΩ hμ hdens hlam).symm f ⟨x, hx⟩ =
        CampanatoSpace.toLp f x := by
  have h := HolderSpace.toLp_toCampanatoSpace_ae_eq hΩ hμ subset_closure hlam
    ((holderSpaceEquivCampanatoSpace hα hΩ hμ hdens hlam).symm f)
  rw [← holderSpaceEquivCampanatoSpace_apply hα hΩ hμ hdens hlam,
    ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.mono fun x hx hxs ↦ (hx hxs).symm

end

end Equiv

end TauCeti
