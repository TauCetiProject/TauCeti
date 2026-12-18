/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.VanishingMeanOscillation
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.InnerProductSpace.Trace.OpNorm
import TauCeti.Analysis.PDE.Ellipticity.Mollification
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Sarason

/-!
# The `W^{2,p}` Dirichlet estimate with small mean oscillation at one radius

Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary, let `W` be an open set
containing `closure Ω`, and let

`L u = tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u`

have a measurable principal coefficient `A`, neither symmetric nor continuous in general, bounded
by `Λ` on `ℝ^{n+1}` and elliptic with constant `λ > 0` on `W`, and measurable lower-order
coefficients with `‖b‖ ≤ β`, `|c| ≤ κ` and `c ≤ 0` on `Ω`. This file proves that for every
`1 < p < ∞` and every radius `r₀ > 0` there are a threshold `δ > 0` and a constant `C` such that
every `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` satisfies

`‖u‖_{W^{2,p}(Ω)} ≤ C ‖L u‖_{Lᵖ(Ω)}`

for all such coefficients whose VMO modulus at the single radius `r₀` is at most `δ`
(in the `TauCeti.PDE` namespace,
`exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_vmoModulus_le_of_pos`).
Nothing is assumed about the mean oscillation of `A` above the radius `r₀`, and `A` need not have
vanishing mean oscillation: smallness at the one radius `r₀` suffices.

This complements the two estimates of
`TauCeti/Analysis/PDE/Regularity/Hessian/Dirichlet/VanishingMeanOscillation.lean`, both in the
`TauCeti.PDE` namespace. For `p ≥ n + 1` the Aleksandrov–Bakelman–Pucci estimate gives the same
conclusion with a threshold independent of `r₀`
(`exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_vmoModulus_le`); for
every `p` the compactness argument gives it with a constant depending on a whole VMO modulus
`η_A ≤ η`
(`exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_forall_vmoModulus_le`).
Here the threshold depends on `r₀`, as do all the constants.

## The argument

Mollify `A` with a normalized bump of radius `ρ = min (ε / 2) r₀`, where the `ε`-thickening of
`closure Ω` lies in `W`. The mollification `Ã` is bounded by `Λ`, elliptic with constant `λ` on the
`ε / 2`-thickening `W'` of `closure Ω` (`TauCeti.PDE.mul_norm_sq_le_inner_normed_convolution`),
and its increments are bounded in terms of `Λ`, `ρ` and the kernel only, so all mollified fields
share one VMO modulus `η` (`TauCeti.exists_tendsto_forall_vmoModulus_normed_convolution_le`).
The estimate uniform in the VMO modulus therefore applies to `Ã` at any exponent `s`, with a
constant independent of `A`.

Choose `N` with `1/N < 1/(n + 1)` and `1/N < 1 - 1/p`, and `1 < s < p` with `1/s = 1/N + 1/p`.
At the exponent `s`, `u` solves `L' u = L u + tr ((Ã - A) ∘ D²u)`, where `L'` has principal
coefficient `Ã`. By Hölder's inequality the error is bounded in `Lˢ(Ω)` by
`(n + 1) ‖Ã - A‖_{L^N(Ω)} ‖D²u‖_{Lᵖ(Ω)}`. Since `‖Ã - A‖ ≤ 2 Λ`,
`‖Ã - A‖_{L^N}^N ≤ (2 Λ)^{N-1} ‖Ã - A‖_{L¹}`, and the `L¹` distance from `A` to its
mollification is controlled by the VMO modulus of `A` at the radius `ρ ≤ r₀`
(`TauCeti.setLIntegral_enorm_sub_convolution_le`). So the error is at most `e(δ) ‖u‖` with
`e(δ) → 0` as `δ → 0` (`TauCeti.exists_tendsto_forall_eLpNorm_normed_convolution_sub_le`).

Since `1/s - 1/p = 1/N < 1/(n + 1)`, the Sobolev inequality on `W^{1,s}_0(Ω)` bounds `‖u‖_{Lᵖ}`
by a multiple of `‖u‖_{W^{2,s}}` (`TauCeti.Wkp.exists_norm_value_le_mul_norm_ofExponentLEL`),
and the estimate at the exponent `s` bounds this by `‖L u‖_{Lᵖ} + e(δ) ‖u‖_{W^{2,p}}`. Inserted
into the estimate `‖u‖_{W^{2,p}} ≤ C₁ (‖L u‖_{Lᵖ} + ‖u‖_{Lᵖ})` with the compact error
(`TauCeti.PDE.exists_norm_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph`), whose constant
depends on `A` only through `η_A(r₀)` below a threshold, this gives the estimate once `δ` is so
small that the error term is absorbed.

## References

* F. Chiarenza, M. Frasca, P. Longo, *`W^{2,p}`-solvability of the Dirichlet problem for
  nondivergence elliptic equations with VMO coefficients*, Trans. Amer. Math. Soc. **336** (1993),
  841–853, Theorem 4.4.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 7.10 and Lemma 7.12 (the Sobolev inequality on a set of finite measure).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Metric InnerProductSpace Filter Module
open scoped ENNReal NNReal Topology Convolution

namespace TauCeti

namespace PDE

open Wkp
open ContinuousLinearMap (lsmul)

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- For `1 < p < ∞` and every `d` there are `N ≠ 0` with `1/N < 1/(d + 1)` and an exponent
`1 < s ≤ p` with `1/s = 1/N + 1/p`. -/
private theorem exists_holderTriple_natCast {p : ℝ≥0∞} (hp : 1 < p) (d : ℕ) :
    ∃ N : ℕ, N ≠ 0 ∧ (N : ℝ)⁻¹ < ((d + 1 : ℕ) : ℝ)⁻¹ ∧ ∃ s : ℝ≥0∞, 1 < s ∧ s ≤ p ∧ s ≠ ⊤ ∧
      ENNReal.HolderTriple N p s ∧ s.toReal⁻¹ - p.toReal⁻¹ = (N : ℝ)⁻¹ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  obtain ⟨N₀, hN₀⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt (ENNReal.inv_lt_one.2 hp)).ne'
  have hdN : d + 1 < max N₀ (d + 2) := (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have hN0 : max N₀ (d + 2) ≠ 0 := (Nat.zero_lt_of_lt hdN).ne'
  have hNinv : ((max N₀ (d + 2) : ℕ) : ℝ≥0∞)⁻¹ < 1 - p⁻¹ :=
    (ENNReal.inv_le_inv.2 (by exact_mod_cast le_max_left _ _)).trans_lt hN₀
  have hNtop : ((max N₀ (d + 2) : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast hN0)
  refine ⟨max N₀ (d + 2), hN0, inv_strictAnti₀ (by positivity) (by exact_mod_cast hdN),
    _, ENNReal.one_lt_inv.2 (lt_tsub_iff_right.1 hNinv), ENNReal.inv_le_iff_inv_le.2 le_add_self,
    ENNReal.inv_ne_top.2 ((ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)).trans_le le_self_add).ne',
    ⟨by rw [inv_inv]⟩, ?_⟩
  rw [← ENNReal.toReal_inv, inv_inv, ENNReal.toReal_add hNtop (ENNReal.inv_ne_top.2 hp0),
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast, add_sub_cancel_right]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- If `u ∈ W^{2,p}(Ω)` solves `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f`, and its copy in `W^{2,s}(Ω)`,
`s ≤ p`, satisfies `tr (Ã ∘ D²u) + ⟪b, ∇u⟫ + c u = g`, then `g = f + tr ((Ã - A) ∘ D²u)`. -/
private theorem ae_traceCLM_comp_ofExponentLEL_add_inner_add_mul_eq {p s : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ s)] (hsp : s ≤ p) {Omega : Opens E}
    [IsFiniteMeasure (volume.restrict (Omega : Set E))] {A Ã : E → E →L[ℝ] E} {b : E → E}
    {c₀ : E → ℝ} {u : Wkp volume Omega p 2} {f : Lp ℝ p (volume.restrict (Omega : Set E))}
    {g : E → ℝ}
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set E),
      traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x)
    (hg : ∀ᵐ x ∂volume.restrict (Omega : Set E),
      traceCLM ℝ E (Ã x ∘L iteratedGradient 1 (ofExponentLEL hsp 2 u) x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 (ofExponentLEL hsp 2 u)) x⟫_ℝ +
          c₀ x * value 2 (ofExponentLEL hsp 2 u) x = g x) :
    g =ᵐ[volume.restrict (Omega : Set E)] fun x =>
      f x + traceCLM ℝ E ((Ã x - A x) ∘L iteratedGradient 1 u x) := by
  filter_upwards [hg, heq, iteratedGradient_ofExponentLEL_ae hsp 1 u,
    iteratedGradient_lowerOrder_ofExponentLEL_ae hsp 0 u,
    value_ofExponentLEL_ae hsp 2 u] with x h₁ h₂ h₃ h₄ h₅
  rw [← h₁, h₃, h₄, h₅, ← h₂, ContinuousLinearMap.sub_comp, map_sub]
  ring

/-- Given a bounded set `Ω` with `closure Ω ⊆ W`, `W` open, and `r₀ > 0`, there are a normalized
bump of outer radius at most `r₀` with `rOut ≤ 2 rIn` and an open neighbourhood `W'` of
`closure Ω` such that `B(y, rOut) ⊆ W` for every `y ∈ W'`. -/
private theorem exists_contDiffBump_and_isOpen_forall_ball_subset {Ω W : Set E}
    (hΩ : Bornology.IsBounded Ω) (hW : IsOpen W) (hΩW : closure Ω ⊆ W) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ φ : ContDiffBump (0 : E), φ.rOut ≤ 2 * φ.rIn ∧ φ.rOut ≤ r₀ ∧ ∃ W' : Set E, IsOpen W' ∧
      closure Ω ⊆ W' ∧ ∀ y ∈ W', ball y φ.rOut ⊆ W := by
  obtain ⟨ε, hε, hεW⟩ := hΩ.isCompact_closure.exists_cthickening_subset_open hW hΩW
  have hρ : 0 < min (ε / 2) r₀ := lt_min (half_pos hε) hr₀
  refine ⟨⟨min (ε / 2) r₀ / 2, min (ε / 2) r₀, half_pos hρ, half_lt_self hρ⟩,
    (mul_div_cancel₀ _ two_ne_zero).ge,
    min_le_right _ _, thickening (ε / 2) (closure Ω), isOpen_thickening,
    self_subset_thickening (half_pos hε) _, fun y hy => ?_⟩
  refine (ball_subset_thickening hy _).trans ((thickening_thickening_subset _ _ _).trans
    ((thickening_mono ?_ _).trans ((thickening_subset_cthickening _ _).trans hεW)))
  linarith [min_le_left (ε / 2) r₀]

/-- For a function `e` with `e(δ) → 0` as `δ → 0`, a constant `D` and `δ₁ > 0`, some
`0 < δ ≤ δ₁` has `D e(δ) ≤ 1/2`. -/
private theorem exists_pos_le_and_mul_le_half {e : ℝ → ℝ} (he : Tendsto e (𝓝 0) (𝓝 0)) (D : ℝ)
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁) : ∃ δ, (D * e δ ≤ 1 / 2 ∧ δ ≤ δ₁) ∧ 0 < δ := by
  have h1 : Tendsto (fun δ => D * e δ) (𝓝 0) (𝓝 0) := by simpa using he.const_mul D
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), D * e δ ≤ 1 / 2 ∧ δ ≤ δ₁ :=
    ((h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (ge_mem_nhds hδ₁)).filter_mono nhdsWithin_le_nhds
  exact (hev.and (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists

/-- **Changing the principal coefficient at a lower exponent.** Let `1 ≤ s ≤ p < ∞` with
`1/s = 1/N + 1/p`, let `Ω` have finite measure, and let `u ∈ W^{2,p}(Ω)` solve
`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f` almost everywhere on `Ω`. Then `u`, as an element of
`W^{2,s}(Ω)`, solves `tr (Ã ∘ D²u) + ⟪b, ∇u⟫ + c u = g` for some `g ∈ Lˢ(Ω)` with
`‖g‖ ≤ μ(Ω)^{1/s - 1/p} ‖f‖ + (n + 1) ε ‖D²u‖_{Lᵖ(Ω)}` whenever `‖Ã - A‖_{L^N(Ω)} ≤ ε`: the datum
is `f + tr ((Ã - A) ∘ D²u)`, bounded by Hölder's inequality. -/
private theorem exists_traceCLM_comp_ofExponentLEL_add_inner_add_mul_eq_and_norm_le
    {p s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ s)] (hsp : s ≤ p) (hp_top : p ≠ ⊤) {N : ℕ}
    [ENNReal.HolderTriple N p s] {Omega : Opens E}
    [IsFiniteMeasure (volume.restrict (Omega : Set E))] {A Ã : E → E →L[ℝ] E}
    (hAm : AEStronglyMeasurable A (volume.restrict (Omega : Set E)))
    (hÃm : AEStronglyMeasurable Ã (volume.restrict (Omega : Set E))) {Λ : ℝ}
    (hÃΛ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖Ã x‖ ≤ Λ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) {u : Wkp volume Omega p 2}
    {f : Lp ℝ p (volume.restrict (Omega : Set E))}
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set E),
      traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : eLpNorm (fun x => Ã x - A x) N (volume.restrict (Omega : Set E)) ≤ ENNReal.ofReal ε) :
    ∃ g : Lp ℝ s (volume.restrict (Omega : Set E)),
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (Ã x ∘L iteratedGradient 1 (ofExponentLEL hsp 2 u) x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 (ofExponentLEL hsp 2 u)) x⟫_ℝ +
            c₀ x * value 2 (ofExponentLEL hsp 2 u) x = g x) ∧
      ‖g‖ ≤ (volume (Omega : Set E) ^ (1 / s.toReal - 1 / p.toReal)).toReal * ‖f‖ +
        (n + 1 : ℕ) * ε * ‖iteratedGradient 1 u‖ := by
  set v := ofExponentLEL hsp 2 u
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := s)
    (μ := volume) (Omega := Omega) hÃm hÃΛ hb hbβ hc hcκ
  refine ⟨T v, (hT v).mono fun _ hx => hx.symm, ?_⟩
  have hTv := ae_traceCLM_comp_ofExponentLEL_add_inner_add_mul_eq hsp heq
    (((hT v).mono fun _ hx => hx.symm))
  -- The error term, by Hölder's inequality with `1/s = 1/N + 1/p`.
  have herr : eLpNorm (fun x => traceCLM ℝ E ((Ã x - A x) ∘L iteratedGradient 1 u x)) s
      (volume.restrict (Omega : Set E)) ≤ ((n + 1 : ℕ) : ℝ≥0) * ENNReal.ofReal ε *
        eLpNorm (iteratedGradient 1 u) p (volume.restrict (Omega : Set E)) := by
    refine (eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := (N : ℝ≥0∞)) (q := p) (r := s)
      (fun (D H : E →L[ℝ] E) => traceCLM ℝ E (D ∘L H)) ((n + 1 : ℕ) : ℝ≥0)
      ((traceCLM ℝ E).continuous.comp (continuous_fst.clm_comp continuous_snd))
      (hÃm.sub hAm) (Lp.aestronglyMeasurable (iteratedGradient 1 u))
      (ae_of_all _ fun x => ?_)).trans (mul_le_mul_left (mul_le_mul_right hε _) _)
    refine (ContinuousLinearMap.norm_traceCLM_le _).trans ?_
    rw [finrank_euclideanSpace_fin, mul_assoc]
    push_cast
    gcongr
    exact ContinuousLinearMap.opNorm_comp_le _ _
  have hV : volume (Omega : Set E) ^ (1 / s.toReal - 1 / p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le
      (ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ s)).ne'
        (ne_top_of_le_ne_top hp_top hsp)) (ENNReal.toReal_mono hp_top hsp)))
      (by simpa using measure_ne_top (volume.restrict (Omega : Set E)) univ)
  have hfs : eLpNorm f s (volume.restrict (Omega : Set E)) ≤
      eLpNorm f p (volume.restrict (Omega : Set E)) *
        volume (Omega : Set E) ^ (1 / s.toReal - 1 / p.toReal) := by
    simpa [Measure.restrict_apply_univ] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ hsp (Lp.aestronglyMeasurable f)
  have hsum := (eLpNorm_add_le (μ := volume.restrict (Omega : Set E))
    (f := fun x => f x) (g := fun x => traceCLM ℝ E ((Ã x - A x) ∘L iteratedGradient 1 u x))
    Fact.out).trans (add_le_add hfs herr)
  have hfin₁ := ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hV
  have hfin₂ : ((n + 1 : ℕ) : ℝ≥0) * ENNReal.ofReal ε *
      eLpNorm (iteratedGradient 1 u) p (volume.restrict (Omega : Set E)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      (Lp.eLpNorm_ne_top (iteratedGradient 1 u))
  rw [Lp.norm_def, eLpNorm_congr_ae hTv, Lp.norm_def, Lp.norm_def]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin₁, hfin₂⟩) hsum).trans_eq ?_
  rw [ENNReal.toReal_add hfin₁ hfin₂, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp only [ENNReal.coe_toReal, NNReal.coe_natCast, ENNReal.toReal_ofReal hε0]
  ring

/-- **Absorbing the error.** If `‖u‖ ≤ C₁ (‖f‖ + v)` and `v ≤ a ‖f‖ + b ‖u‖` with `C₁ b ≤ 1/2`,
then `‖u‖ ≤ 2 C₁ (1 + a) ‖f‖`. -/
private theorem le_two_mul_mul_one_add_mul_of_le_mul_add {x y v C₁ a b : ℝ} (hC₁ : 0 ≤ C₁)
    (hx : x ≤ C₁ * (y + v)) (hv : v ≤ a * y + b * x) (hb : C₁ * b ≤ 1 / 2) (hx0 : 0 ≤ x) :
    x ≤ 2 * C₁ * (1 + a) * y := by
  have h1 := mul_le_mul_of_nonneg_left hv hC₁
  have h2 : C₁ * b * x ≤ 1 / 2 * x := mul_le_mul_of_nonneg_right hb hx0
  nlinarith

/-- **The a priori estimate for the Dirichlet problem with a drift, with small mean oscillation at
one radius, for every `p`.** Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph
boundary, let `W` be an open set containing the closure of `Ω`, let `1 < p < ∞`, fix `λ > 0` and
bounds `Λ`, `β`, `κ`, and let `r₀ > 0`. There are a threshold `δ > 0` and a constant `C` with the
following property. Let `A` be a measurable field of endomorphisms of `ℝ^{n+1}`, neither symmetric
nor continuous in general, bounded by `Λ` on `ℝ^{n+1}` and elliptic with constant `λ` on `W`,
whose VMO modulus satisfies `η_A(r₀) ≤ δ`, and let `b`, `c` be measurable with `‖b‖ ≤ β`,
`|c| ≤ κ` and `c ≤ 0` almost everywhere on `Ω`. Then every `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solving
`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω` satisfies

`‖u‖_{W^{2,p}(Ω)} ≤ C ‖f‖_{Lᵖ(Ω)}`.

The threshold and the constant depend only on `Ω`, `W`, `p`, `λ`, `Λ`, `β`, `κ` and `r₀`: beyond
its bound and ellipticity, the coefficient field enters only through the size of its mean
oscillation on balls of radius at most `r₀`. This is the a priori estimate of
Chiarenza–Frasca–Longo's Theorem 4.4 with their hypothesis of vanishing mean oscillation replaced
by small mean oscillation at the one scale `r₀`. For `p ≥ n + 1` the threshold can be taken
independent of `r₀`
(`exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_vmoModulus_le`). -/
theorem
    exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_vmoModulus_le_of_pos
    (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {W : Set E} (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) (Λ : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) (β κ : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ {A : E → E →L[ℝ] E},
      AEStronglyMeasurable A volume → (∀ y, ‖A y‖ ≤ Λ) →
      (∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) →
      vmoModulus A volume r₀ ≤ ENNReal.ofReal δ →
      ∀ {b : E → E} {c₀ : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) →
        AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
        ‖u‖ ≤ C * ‖f‖ := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  -- The lower exponent `s`, with `1/s = 1/N + 1/p` and `1/N < 1/(n + 1)`.
  obtain ⟨N, hN0, hNn, s, hs1, hsp, hs_top, hH, hδs⟩ := exists_holderTriple_natCast hp n
  have : Fact (1 ≤ s) := ⟨hs1.le⟩
  -- A bump `φ` of radius at most `r₀` and an open neighbourhood `W'` of `closure Ω` with
  -- `B(y, rOut) ⊆ W` on `W'`.
  obtain ⟨φ, hφ2, hφr₀, W', hW', hΩW', hball⟩ :=
    exists_contDiffBump_and_isOpen_forall_ball_subset hΩ hW hΩW hr₀
  -- The mollified fields share one VMO modulus `η`.
  obtain ⟨η, hη, hηA⟩ :=
    exists_tendsto_forall_vmoModulus_normed_convolution_le (μ := volume) (F := E →L[ℝ] E) φ Λ
  -- The estimate at exponent `s`, uniformly in the VMO modulus `η`.
  obtain ⟨Cs, hCs⟩ :=
    exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_forall_vmoModulus_le
      (p := s) hs1 hs_top hΩ hbdry hW' hΩW' Λ hlam β κ hη
  -- The estimate at exponent `p` with the compact error `‖u‖_{Lᵖ}`.
  obtain ⟨δ₁, hδ₁, hunif⟩ := exists_norm_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph hp
    hp_top hΩ hbdry hW hΩW Λ hlam β κ
  obtain ⟨C₁, hC₁⟩ := hunif hr₀
  -- The Sobolev inequality from `W^{2,s}` to `Lᵖ`.
  obtain ⟨S, hS⟩ := Wkp.exists_norm_value_le_mul_norm_ofExponentLEL (mu := volume) (Omega := Omega)
    hsp hp_top hδs (by rwa [finrank_euclideanSpace_fin])
  -- The error `e(δ)` of the mollification in `L^N(Ω)`.
  obtain ⟨e, he, he0, hAe⟩ := exists_tendsto_forall_eLpNorm_normed_convolution_sub_le
    (μ := volume) (F := E →L[ℝ] E) φ hφ2 Λ hΩ hN0
  -- The constant of the Hölder inequality from `Lᵖ(Ω)` to `Lˢ(Ω)`.
  set V : ℝ := (volume (Omega : Set E) ^ (1 / s.toReal - 1 / p.toReal)).toReal
  set D : ℝ := max C₁ 0 * (|S| * (max Cs 0 * (n + 1 : ℕ)))
  obtain ⟨δ, ⟨hDe, hδδ₁⟩, hδ⟩ := exists_pos_le_and_mul_le_half he D hδ₁
  refine ⟨δ, hδ, 2 * max C₁ 0 * (1 + |S| * max Cs 0 * V),
    fun {A} hAm hAΛ hell hAη {b c₀} hb hbβ hc hcκ hc0 u f hu0 heq => ?_⟩
  set Ã := φ.normed volume ⋆[lsmul ℝ ℝ, volume] A
  have hAloc : LocallyIntegrable A volume :=
    (memLp_top_of_bound hAm Λ (ae_of_all _ hAΛ)).locallyIntegrable le_top
  have hÃm : AEStronglyMeasurable Ã volume :=
    (φ.contDiff_normed_convolution hAloc (n := 0)).continuous.aestronglyMeasurable
  have hÃΛ (y : E) : ‖Ã y‖ ≤ Λ := φ.norm_normed_convolution_le (ae_of_all _ hAΛ) y
  have hÃell (y : E) (hy : y ∈ W') (ξ : E) : lam * ‖ξ‖ ^ 2 ≤ ⟪Ã y ξ, ξ⟫_ℝ :=
    mul_norm_sq_le_inner_normed_convolution φ hAloc hW hell (hball y hy) ξ
  -- The estimate at exponent `p` with the compact error.
  have h1 : ‖u‖ ≤ max C₁ 0 * (‖f‖ + ‖value 2 u‖) :=
    (hC₁ hAm hAΛ hell (hAη.trans (ENNReal.ofReal_le_ofReal hδδ₁)) hb hbβ hc hcκ u f hu0
      heq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  -- At exponent `s`, `u` solves the equation with principal coefficient `Ã` and a datum `g`,
  -- which the estimate uniform in `η` and the Sobolev inequality turn into a bound on `‖u‖_{Lᵖ}`.
  obtain ⟨g, hg, hgf⟩ :=
    exists_traceCLM_comp_ofExponentLEL_add_inner_add_mul_eq_and_norm_le (n := n) hsp hp_top
      hAm.restrict hÃm.restrict (ae_of_all _ fun y => hÃΛ y) hb hbβ hc hcκ heq (he0 δ)
      (hAe δ hAm (ae_of_all _ hAΛ) ((monotone_vmoModulus A volume hφr₀).trans hAη))
  have hval : ‖value 2 u‖ ≤ |S| * max Cs 0 * V * ‖f‖ +
      |S| * max Cs 0 * ((n + 1 : ℕ) * e δ) * ‖u‖ := by
    have h2 := (hCs hÃm hÃΛ hÃell (hηA hAm (ae_of_all _ hAΛ)) hb hbβ hc hcκ hc0 _ g
      (firstOrder_ofExponentLEL_mem_w1p0Submodule hsp hu0) hg).trans
      (mul_le_mul_of_nonneg_right (le_max_left Cs 0) (norm_nonneg _))
    calc ‖value 2 u‖ ≤ |S| * (max Cs 0 * (V * ‖f‖ + (n + 1 : ℕ) * e δ * ‖u‖)) := by
          refine (hS u hu0).trans ((mul_le_mul_of_nonneg_right (le_abs_self S)
            (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left (h2.trans
              (mul_le_mul_of_nonneg_left (hgf.trans ?_) (le_max_right _ _))) (abs_nonneg S)))
          have := he0 δ
          gcongr
          exact norm_iteratedGradient_le 1 u
      _ = _ := by ring
  exact le_two_mul_mul_one_add_mul_of_le_mul_add (le_max_right C₁ 0) h1 hval
    (by calc max C₁ 0 * (|S| * max Cs 0 * ((n + 1 : ℕ) * e δ)) = D * e δ := by ring
      _ ≤ 1 / 2 := hDe) (norm_nonneg u)

end PDE

end TauCeti
