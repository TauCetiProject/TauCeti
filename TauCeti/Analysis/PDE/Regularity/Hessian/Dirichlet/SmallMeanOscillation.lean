/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.VanishingMeanOscillation
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.InnerProductSpace.Trace.OpNorm
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.PDE.Ellipticity.Mollification
import TauCeti.Analysis.PDE.Regularity.Hessian.VanishingMeanOscillation.Extension
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Sarason

/-!
# The `W^{2,p}` Dirichlet estimate with small mean oscillation at one radius

Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary, and let

`L u = tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u`

have a measurable principal coefficient `A`, neither symmetric nor continuous in general, bounded by
`Λ` and elliptic with constant `λ > 0` almost everywhere on `Ω`, and measurable lower-order
coefficients with `‖b‖ ≤ β`, `|c| ≤ κ` and `c ≤ 0` on `Ω`. This file proves that for every
`1 < p < ∞` and every radius `r₀ > 0` there are a threshold `δ > 0` and a constant `C` such that
every `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` satisfies

`‖u‖_{W^{2,p}(Ω)} ≤ C ‖L u‖_{Lᵖ(Ω)}`

for all such coefficients whose VMO modulus at the single radius `r₀` is at most `δ`
(in the `TauCeti.PDE` namespace,
`exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_vmoModulus_le`).
Nothing is assumed about the mean oscillation of `A` above the radius `r₀`, and `A` need not have
vanishing mean oscillation: smallness at the one radius `r₀` suffices.

Dividing `A`, `b`, `c` and `f` by `λ` does not change the solutions, so the estimate also holds in
the form `λ ‖u‖_{W^{2,p}(Ω)} ≤ C ‖L u‖_{Lᵖ(Ω)}` for all `λ > 0` at once, with `δ` and `C`
depending on the coefficients only through a bound `K ≥ Λ / λ`, the normalized bounds
`‖b‖ / λ ≤ β` and `|c| / λ ≤ κ`, and the normalized VMO modulus `η_A(r₀) / λ ≤ δ` (in the
`TauCeti.PDE` namespace,
`exists_mul_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_vmoModulus_le`).

This complements the two estimates of
`TauCeti/Analysis/PDE/Regularity/Hessian/Dirichlet/VanishingMeanOscillation.lean`, both in the
`TauCeti.PDE` namespace. For `p ≥ n + 1` the Aleksandrov–Bakelman–Pucci estimate gives the same
conclusion with a threshold independent of `r₀`
(`exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_vmoModulus_le_of_le`);
for every `p` the compactness argument gives it with a constant depending on a whole VMO modulus
`η_A ≤ η`
(`exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_forall_vmoModulus_le`).
Here the threshold depends on `r₀`, as do all the constants.

## The argument

First let `A` be bounded by `Λ` and elliptic with constant `λ` at every point of `ℝ^{n+1}`. Mollify
`A` with a normalized bump of radius `r₀`. The mollification `Ã` is bounded by `Λ` and elliptic with
constant `λ` everywhere (`ContDiffBump.mul_norm_sq_le_inner_normed_convolution`), and its increments
are bounded in terms of `Λ`, `r₀` and the kernel only, so all mollified fields share one VMO modulus
`η` (`ContDiffBump.exists_tendsto_forall_vmoModulus_normed_convolution_le`). The estimate uniform in
the VMO modulus therefore applies to `Ã` at any exponent `s`, with a constant independent of `A`.

Choose `N` with `1/N < 1/(n + 1)` and `1/N < 1 - 1/p`, and `1 < s < p` with `1/s = 1/N + 1/p`.
At the exponent `s`, `u` solves `L' u = L u + tr ((Ã - A) ∘ D²u)`, where `L'` has principal
coefficient `Ã`. By Hölder's inequality the error is bounded in `Lˢ(Ω)` by
`(n + 1) ‖Ã - A‖_{L^N(Ω)} ‖D²u‖_{Lᵖ(Ω)}`. Since `‖Ã - A‖ ≤ 2 Λ`,
`‖Ã - A‖_{L^N}^N ≤ (2 Λ)^{N-1} ‖Ã - A‖_{L¹}`, and the `L¹` distance from `A` to its
mollification is controlled by the VMO modulus of `A` at the radius `r₀`
(`TauCeti.setLIntegral_enorm_sub_convolution_le`). So the error is at most `e(δ) ‖u‖` with
`e(δ) → 0` as `δ → 0` (`ContDiffBump.exists_tendsto_forall_eLpNorm_normed_convolution_sub_le`).

Since `1/s - 1/p = 1/N < 1/(n + 1)`, the Sobolev inequality on `W^{1,s}_0(Ω)` bounds `‖u‖_{Lᵖ}` by a
multiple of `‖u‖_{W^{2,s}}` (`TauCeti.Wkp.exists_norm_value_le_mul_norm_ofExponentLEL`), and the
estimate at the exponent `s` bounds this by a multiple of `‖L u‖_{Lᵖ} + e(δ) ‖u‖_{W^{2,p}}`.

If `A` is bounded and elliptic only almost everywhere on `Ω`, the same bound for `‖u‖_{Lᵖ}` holds:
`A` agrees almost everywhere on `Ω` with a field `A'` that is bounded and elliptic everywhere, whose
VMO modulus is at most a dimensional constant times that of `A`
(`TauCeti.PDE.exists_forall_elliptic_ae_eq_and_vmoModulus_le`), so `u` solves the same equation with
`A'`. Inserted into the estimate `‖u‖_{W^{2,p}} ≤ C₁ (‖L u‖_{Lᵖ} + ‖u‖_{Lᵖ})` with the compact error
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

/-- The bookkeeping of the constants in
`exists_norm_value_le_add_mul_norm_of_vmoModulus_le`: chaining `a ≤ S v`, `v ≤ C g` and
`g ≤ V f + m h` bounds `a` by a multiple of `f` and `ε w`, if `h ≤ w` and `|S| C m ≤ ε`. -/
private theorem le_mul_add_mul_of_le_mul_of_le_mul_add {a v g f h w S C V m ε : ℝ}
    (ha : a ≤ S * v) (hv0 : 0 ≤ v) (hv : v ≤ C * g) (hC : 0 ≤ C) (hg : g ≤ V * f + m * h)
    (hhw : h ≤ w) (hw : 0 ≤ w) (hm : 0 ≤ m) (hε : |S| * C * m ≤ ε) :
    a ≤ |S| * C * V * f + ε * w :=
  calc a ≤ |S| * (C * (V * f + m * w)) := by
        refine (ha.trans (mul_le_mul_of_nonneg_right (le_abs_self S) hv0)).trans ?_
        gcongr
        exact hv.trans (by gcongr; exact hg.trans (by gcongr))
    _ = |S| * C * V * f + |S| * C * m * w := by ring
    _ ≤ |S| * C * V * f + ε * w := by gcongr

/-- **The `Lᵖ` norm of a solution up to a small multiple of its `W^{2,p}` norm.** Let `Ω`, `p`, `λ`,
`Λ`, `β`, `κ` and `r₀` be as in
`exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_vmoModulus_le`. For every
`ε > 0` there are `δ > 0` and `D` such that `‖u‖_{Lᵖ(Ω)} ≤ D ‖f‖ + ε ‖u‖_{W^{2,p}(Ω)}` for all
solutions `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` with coefficients as there, `A` being bounded by `Λ` and
elliptic with constant `λ` at every point of `ℝ^{n+1}`, and `η_A(r₀) ≤ δ`. The estimate uniform in
the VMO modulus is applied to the mollified equation at a lower exponent. -/
private theorem exists_norm_value_le_add_mul_norm_of_vmoModulus_le (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens E} (hΩ : Bornology.IsBounded (Omega : Set E))
    (hbdry : (Omega : Set E).HasC11GraphBoundary) (Λ : ℝ≥0) {lam : ℝ} (hlam : 0 < lam) (β κ : ℝ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ D : ℝ, ∀ {A : E → E →L[ℝ] E},
      AEStronglyMeasurable A volume → (∀ y, ‖A y‖ ≤ Λ) →
      (∀ y ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) → vmoModulus A volume r₀ ≤ ENNReal.ofReal δ →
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
        ‖value 2 u‖ ≤ D * ‖f‖ + ε * ‖u‖ := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  -- The lower exponent `s`, with `1/s = 1/N + 1/p` and `1/N < 1/(n + 1)`.
  obtain ⟨N, hN0, hNn, s, hs1, hsp, hs_top, hH, hδs⟩ := ENNReal.exists_holderTriple_natCast hp n
  have : Fact (1 ≤ s) := ⟨hs1.le⟩
  -- The fields mollified with a bump `φ` of radius `r₀` share one VMO modulus `η`.
  let φ : ContDiffBump (0 : E) := ⟨r₀ / 2, r₀, half_pos hr₀, half_lt_self hr₀⟩
  obtain ⟨η, hη, hηA⟩ :=
    φ.exists_tendsto_forall_vmoModulus_normed_convolution_le (μ := volume) (F := E →L[ℝ] E) Λ
  -- The estimate at exponent `s`, uniformly in the VMO modulus `η`.
  obtain ⟨Cs, hCs⟩ :=
    exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_forall_vmoModulus_le
      (p := s) hs1 hs_top hΩ hbdry Λ hlam β κ hη
  -- The Sobolev inequality from `W^{2,s}` to `Lᵖ`.
  obtain ⟨S, hS⟩ := Wkp.exists_norm_value_le_mul_norm_ofExponentLEL (mu := volume) (Omega := Omega)
    hsp hp_top hδs (by rwa [finrank_euclideanSpace_fin])
  -- The error `e(δ)` of the mollification in `L^N(Ω)`.
  obtain ⟨e, he, he0, hAe⟩ := φ.exists_tendsto_forall_eLpNorm_normed_convolution_sub_le
    (μ := volume) (F := E →L[ℝ] E) (mul_div_cancel₀ _ two_ne_zero).ge Λ hΩ
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN0) (ENNReal.natCast_ne_top N)
  -- A threshold with `|S| Cs (n + 1) e(δ) ≤ ε`, since `e(δ) → 0`.
  obtain ⟨δ, hδε, hδ⟩ := (((he.const_mul (|S| * max Cs 0 * (n + 1 : ℕ))).eventually_le_const
    (by rwa [mul_zero])).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨δ, hδ, |S| * max Cs 0 * (volume (Omega : Set E) ^ (1 / s.toReal - 1 / p.toReal)).toReal,
    fun {A} hAm hAΛ hell hAη {b c₀} hb hbβ hc hcκ hc0 u f hu0 heq => ?_⟩
  have hAloc : LocallyIntegrable A volume :=
    (memLp_top_of_bound hAm Λ (ae_of_all _ hAΛ)).locallyIntegrable le_top
  have hÃm := (φ.contDiff_normed_convolution (μ := volume) hAloc
    (n := 0)).continuous.aestronglyMeasurable (μ := volume)
  have hÃΛ (y : E) := φ.norm_normed_convolution_le (μ := volume) (ae_of_all _ hAΛ) y
  -- At exponent `s`, `u` solves the equation with the mollified coefficient and a datum `g`.
  obtain ⟨g, hg, hgf⟩ :=
    exists_traceCLM_comp_ofExponentLEL_add_inner_add_mul_eq_and_norm_le (n := n) hsp hp_top
      hAm.restrict hÃm.restrict (ae_of_all _ hÃΛ) hb hbβ hc hcκ heq (he0 δ)
      (hAe δ hAm (ae_of_all _ hAΛ) hAη)
  have hÃell (y : E) := φ.mul_norm_sq_le_inner_normed_convolution (μ := volume) hAloc
    MeasurableSet.univ (fun y _ => hell y) (subset_univ (ball y φ.rOut))
  have h2 := (hCs hÃm (ae_of_all _ hÃΛ) (ae_of_all _ hÃell) (hηA hAm (ae_of_all _ hAΛ)) hb hbβ hc
    hcκ hc0 _ g (firstOrder_ofExponentLEL_mem_w1p0Submodule hsp hu0) hg).trans
    (mul_le_mul_of_nonneg_right (le_max_left Cs 0) (norm_nonneg _))
  exact le_mul_add_mul_of_le_mul_of_le_mul_add (hS 1 u hu0) (norm_nonneg _) h2 (le_max_right _ _)
    hgf (norm_iteratedGradient_le 1 u) (norm_nonneg u) (mul_nonneg (Nat.cast_nonneg _) (he0 δ))
    (by rwa [← mul_assoc])

/-- **The a priori estimate for the Dirichlet problem with a drift, with small mean oscillation at
one radius, for every `p`.** Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary,
let `1 < p < ∞`, fix `λ > 0` and bounds `Λ`, `β`, `κ`, and let `r₀ > 0`. There are a threshold
`δ > 0` and a constant `C` with the following property. Let `A` be a measurable field of
endomorphisms of `ℝ^{n+1}`, neither symmetric nor continuous in general, bounded by `Λ` and elliptic
with constant `λ` almost everywhere on `Ω`, whose VMO modulus on `ℝ^{n+1}` satisfies `η_A(r₀) ≤ δ`,
and let `b`, `c` be measurable with `‖b‖ ≤ β`, `|c| ≤ κ` and `c ≤ 0` almost everywhere on `Ω`. Then
every `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solving `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost
everywhere on `Ω` satisfies

`‖u‖_{W^{2,p}(Ω)} ≤ C ‖f‖_{Lᵖ(Ω)}`.

The threshold and the constant depend only on `Ω`, `p`, `λ`, `Λ`, `β`, `κ` and `r₀`: beyond its
bound and ellipticity, the coefficient field enters only through the size of its mean oscillation on
balls of radius at most `r₀`. This is the a priori estimate of Chiarenza–Frasca–Longo's Theorem 4.4
with their hypothesis of vanishing mean oscillation replaced by small mean oscillation at the one
scale `r₀`. For `p ≥ n + 1` the threshold can be taken independent of `r₀`
(`exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_vmoModulus_le_of_le`). -/
theorem
    exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_vmoModulus_le
    (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    (Λ : ℝ≥0) {lam : ℝ} (hlam : 0 < lam) (β κ : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ {A : E → E →L[ℝ] E},
      AEStronglyMeasurable A volume →
      (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖A x‖ ≤ Λ) →
      (∀ᵐ x ∂volume.restrict (Omega : Set E), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ) →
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
  -- The estimate at exponent `p` with the compact error `‖u‖_{Lᵖ}`.
  obtain ⟨δ₁, hδ₁, hunif⟩ := exists_norm_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph hp
    hp_top hΩ hbdry Λ hlam β κ
  obtain ⟨C₁, hC₁⟩ := hunif hr₀
  set C₂ : ℝ := max C₁ 0
  have hC₂ : 0 ≤ C₂ := le_max_right _ _
  -- Coefficients that are elliptic and bounded everywhere, for which `‖u‖_{Lᵖ}` is small up to `f`.
  obtain ⟨L, hL, hext⟩ := exists_forall_elliptic_ae_eq_and_vmoModulus_le E E
  obtain ⟨δ₂, hδ₂, D, hD⟩ := exists_norm_value_le_add_mul_norm_of_vmoModulus_le hp hp_top hΩ hbdry
    (max Λ lam.toNNReal) hlam β κ hr₀ (ε := 1 / (2 * (C₂ + 1))) (by positivity)
  refine ⟨min δ₁ (δ₂ / L), by positivity, 2 * (C₂ * (1 + D)),
    fun {A} hAm hAΛ hell hAη {b c₀} hb hbβ hc hcκ hc0 u f hu0 heq => ?_⟩
  obtain ⟨A', hA'm, hA'Λ, hA'ell, hA', hA'η⟩ := hext (μ := volume) hAm hlam.le hAΛ hell
  have h1 : ‖u‖ ≤ C₂ * (‖f‖ + ‖value 2 u‖) :=
    (hC₁ hAm hAΛ hell (hAη.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) hb hbβ hc hcκ u f hu0
      heq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h2 : ‖value 2 u‖ ≤ D * ‖f‖ + 1 / (2 * (C₂ + 1)) * ‖u‖ := by
    refine hD hA'm (fun y => by simpa [hlam.le] using hA'Λ y) hA'ell ?_ hb hbβ hc hcκ hc0 u f hu0 ?_
    · refine (hA'η r₀).trans ((mul_le_mul_right
        (hAη.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) _).trans_eq ?_)
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul L.coe_nonneg,
        mul_div_cancel₀ _ (NNReal.coe_ne_zero.2 hL.ne')]
    · filter_upwards [heq, hA'] with x hx hxA
      rwa [hxA]
  -- Absorb the error term, since `C₂ / (2 (C₂ + 1)) ≤ 1 / 2`.
  refine (le_two_mul_of_le_add_mul (X := C₂ * (1 / (2 * (C₂ + 1))))
    (Y := C₂ * (1 + D) * ‖f‖) (norm_nonneg u) ?_
    ((h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) hC₂)).trans_eq
      (by ring))).trans_eq (by ring)
  rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
  linarith

/-- **The a priori estimate for the Dirichlet problem with a drift, with small mean oscillation at
one radius, for every `p`, with constants depending on the coefficients only through the ellipticity
ratio.** Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary, let `1 < p < ∞`, fix
a bound `K` on the ellipticity ratio and bounds `β`, `κ` on the normalized lower-order coefficients,
and let `r₀ > 0`. There are a threshold `δ > 0` and a constant `C` with the following property. Let
`λ > 0`, let `A` be a measurable field of endomorphisms of `ℝ^{n+1}`, bounded by `K λ` and elliptic
with constant `λ` almost everywhere on `Ω`, whose VMO modulus on `ℝ^{n+1}` satisfies
`η_A(r₀) ≤ λ δ`, and let `b`, `c` be measurable with `‖b‖ ≤ β λ`, `|c| ≤ κ λ` and `c ≤ 0` almost
everywhere on `Ω`. Then every `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solving
`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω` satisfies

`λ ‖u‖_{W^{2,p}(Ω)} ≤ C ‖f‖_{Lᵖ(Ω)}`.

The threshold and the constant depend only on `Ω`, `p`, `K`, `β`, `κ` and `r₀`, not on `λ`. This is
the normalized form of
`exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_vmoModulus_le`: the
equation is invariant under dividing `A`, `b`, `c` and `f` by `λ`, which turns the coefficients into
ones with ellipticity constant `1`, bound `K`, VMO modulus `η_A / λ`, `‖b‖ / λ ≤ β` and
`|c| / λ ≤ κ`. The factor `λ` in the conclusion cannot be dropped: for `A = λ I` and `b = 0`,
`c = 0` the solution of `λ Δu = f` is `λ⁻¹` times that of `Δu = f`. -/
theorem
    exists_mul_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_vmoModulus_le
    (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    (K : ℝ≥0) (β κ : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ {lam : ℝ}, 0 < lam →
      ∀ {A : E → E →L[ℝ] E}, AEStronglyMeasurable A volume →
      (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖A x‖ ≤ K * lam) →
      (∀ᵐ x ∂volume.restrict (Omega : Set E), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ) →
      vmoModulus A volume r₀ ≤ ENNReal.ofReal (lam * δ) →
      ∀ {b : E → E} {c₀ : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β * lam) →
        AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ * lam) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
        lam * ‖u‖ ≤ C * ‖f‖ := by
  -- The estimate for ellipticity constant `1`, applied to the coefficients and data divided by `λ`.
  obtain ⟨δ, hδ, C, hC⟩ :=
    exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_vmoModulus_le hp
      hp_top hΩ hbdry K one_pos β κ hr₀
  refine ⟨δ, hδ, C, fun {lam} hlam {A} hAm hAΛ hell hη {b c₀} hb hbβ hc hcκ hc0 u f hu0 heq => ?_⟩
  obtain ⟨hAΛ', hell'⟩ := Filter.eventually_and.1 <| (hAΛ.and hell).mono fun y h =>
    inv_smul_principal_const_of_le_mul hlam h.1 h.2
  have hη' := vmoModulus_inv_smul_le hlam (hη.trans_eq (ENNReal.ofReal_mul hlam.le))
  obtain ⟨hbβ', hcκ', heq'⟩ := inv_smul_coefficients_of_le_mul hlam hbβ hcκ heq
  exact mul_norm_le_of_norm_le_mul_norm_inv_smul hlam
    (hC (A := lam⁻¹ • A) (b := lam⁻¹ • b) (c₀ := fun x => lam⁻¹ * c₀ x) (hAm.const_smul _)
      hAΛ' hell' hη' (hb.const_smul _) hbβ' (hc.const_mul _) hcκ'
      (hc0.mono fun x hx => mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hlam).le hx) u _ hu0 heq')

end PDE

end TauCeti
