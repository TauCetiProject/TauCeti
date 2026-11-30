/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.WeakLimit
import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Paraproduct.Commutator
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Paraproduct.Endpoint
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Product
import TauCeti.Analysis.Sobolev.BesselPotential.Besov
import TauCeti.MeasureTheory.Function.Holder

/-!
# The Kato–Ponce commutator estimate

Let `E` be a finite-dimensional real inner product space, `H` a complex Hilbert space and `s > 0`.
The commutator of the Bessel potential `J^s` with multiplication by a function `f` satisfies

`‖J^s (f g) - f J^s g‖₂ ≤ C (‖∇f‖_∞ ‖J^{s-1} g‖₂ + ‖J^s f‖₂ ‖g‖_∞)`

for bounded `f : E → ℂ` and `g : E → H`, with `C` depending only on `E`, `H` and `s`
(`TemperedDistribution.exists_besselPotential_smul_eq_and_norm_sub_smul_le`). The quantity
`‖∇f‖_∞` enters as a Lipschitz constant of `f`. On the right-hand side no more than `s` derivatives
fall on `f`, and no more than `s - 1` on `g`. This is the estimate that closes the energy estimates
in `H^s` for transport-type equations such as the incompressible Euler equations, where `f` is the
velocity and `g` is the gradient of the transported quantity.

## The proof

Both `f g` and `f J^s g` are decomposed into paraproducts and a resonant part. With `T_f g` the
paraproduct with `f` at low frequency, the difference `J^s (f g) - f J^s g` is the sum of

* the commutator `J^s T_f g - T_f J^s g`, bounded in `L²` by the Lipschitz constant of `f` times
  `‖J^{s-1} g‖₂` (`TauCeti.BesovSpace.exists_toDistr_eq_besselPotential_paraproductLpCLM_sub`);
* `J^s` applied to `T_g f` and to the resonant part of `f g`. Since `s > 0`, both lie in
  `B^s_{2,2} = H^s`, with norm `O(‖J^s f‖₂ ‖g‖_∞)`;
* minus the paraproduct with `J^s g` at low frequency. It is `O(‖J^s f‖₂ ‖g‖_∞)`, since `J^s g` lies
  in `B^{-s}_{∞,∞}` with norm `O(‖g‖_∞)` and `-s < 0`;
* minus the resonant part of `f J^s g`, whose factors have regularities `s` and `-s`. This is the
  endpoint estimate `TauCeti.BesovSpace.exists_norm_sum_block_smul_sum_block_le`, which uses that
  `g` is bounded and not only that `J^s g ∈ B^{-s}_{∞,∞}`.

## References

* T. Kato and G. Ponce, *Commutator estimates and the Euler and Navier–Stokes equations*, Comm.
  Pure Appl. Math. **41** (1988), 891–907.
* L. Grafakos and S. Oh, *The Kato–Ponce inequality*, Comm. Partial Differential Equations **39**
  (2014), 1128–1157.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Sections 2.8 and
  2.10.
-/

public section

open MeasureTheory Filter Topology TauCeti TauCeti.BesovSpace
open scoped ENNReal NNReal SchwartzMap

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

namespace TemperedDistribution

/-- The Bessel potential of order `s` of an element of `B^s_{2,2}` is an `L²` function, with norm
controlled by the Besov norm. -/
private theorem exists_besselPotential_toDistr_eq_and_norm_le (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : BesovSpace H φ s 2 2, ∃ w : Lp H 2 (volume : Measure E),
      besselPotential E H s z.toDistr = w ∧ ‖w‖ ≤ C * ‖z‖ := by
  let e := besselPotentialSpaceEquiv H φ s
  refine ⟨‖(e : BesovSpace H φ s 2 2 →L[ℂ] BesselPotentialSpace E H s 2)‖, norm_nonneg _,
    fun z ↦ ⟨(e z).toLp, ?_, ?_⟩⟩
  · rw [← (e z).bessel_toDistr_eq_toLp, toDistr_besselPotentialSpaceEquiv]
  · rw [BesselPotentialSpace.norm_toLp_eq]
    exact (e : BesovSpace H φ s 2 2 →L[ℂ] BesselPotentialSpace E H s 2).le_opNorm z

/-- A tempered distribution whose Bessel potential of order `s` is an `L²` function lies in
`B^s_{2,2}`, with Besov norm controlled by the norm of that function. -/
private theorem exists_toDistr_eq_and_norm_le_of_besselPotential_eq (φ : ContDiffBump (0 : E))
    (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : 𝓢'(E, H)) (w : Lp H 2 (volume : Measure E)),
      besselPotential E H s u = w → ∃ z : BesovSpace H φ s 2 2, z.toDistr = u ∧
        ‖z‖ ≤ C * ‖w‖ := by
  let e := besselPotentialSpaceEquiv H φ s
  refine ⟨‖(e.symm : BesselPotentialSpace E H s 2 →L[ℂ] BesovSpace H φ s 2 2)‖, norm_nonneg _,
    fun u w hw ↦ ⟨e.symm ⟨u, w, hw⟩, toDistr_besselPotentialSpaceEquiv_symm _, ?_⟩⟩
  refine ((e.symm : BesselPotentialSpace E H s 2 →L[ℂ] BesovSpace H φ s 2 2).le_opNorm
    ⟨u, w, hw⟩).trans_eq ?_
  rw [← BesselPotentialSpace.norm_toLp_eq]

/-- The low-frequency cut-offs of an element of a Besov space that is an `L²` function converge to
it in `L²`. -/
private theorem tendsto_lowPass_of_toDistr_eq {φ : ContDiffBump (0 : E)} {s : ℝ} {q : ℝ≥0∞}
    {z : BesovSpace H φ s 2 q} {w : Lp H 2 (volume : Measure E)} (hz : z.toDistr = w) :
    Tendsto z.lowPass atTop (𝓝 w) := by
  have hm (j : ℕ) : MemLp (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) ∞
      (volume : Measure E) :=
    ((φ.contDiff_inhomogeneousLittlewoodPaley j (n := 0)).continuous.memLp_top_of_hasCompactSupport
      (φ.hasCompactSupport_inhomogeneousLittlewoodPaley j) volume).ofReal
  refine (Lp.tendsto_sum_fourierMultiplierCLM_inhomogeneousLittlewoodPaley φ
    (fun j ↦ (hm j).coeFn_toLp) w).congr fun M ↦ ?_
  rw [lowPass_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Lp.toTemperedDistribution_injective ?_
  dsimp only
  rw [coe_block, hz, littlewoodPaleyBlock_apply]
  exact (Lp.fourierMultiplierCLM_toTemperedDistribution_eq w
    (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j) (hm j)).symm

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- Products of `Lᵖ` functions whose factors agree almost everywhere define the same tempered
distribution, also when the factors and the products lie in different Lebesgue spaces. -/
private theorem toTemperedDistribution_smul_eq_of_ae_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {p q r p' q' r' : ℝ≥0∞} [p.HolderTriple q r]
    [p'.HolderTriple q' r'] [Fact (1 ≤ r)] [Fact (1 ≤ r')] {f : Lp ℂ p (volume : Measure E)}
    {g : Lp F q (volume : Measure E)} {f' : Lp ℂ p' (volume : Measure E)}
    {g' : Lp F q' (volume : Measure E)} (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') :
    ((f • g : Lp F r (volume : Measure E)) : 𝓢'(E, F)) =
      ((f' • g' : Lp F r' (volume : Measure E)) : 𝓢'(E, F)) := by
  refine Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.2 ?_
  filter_upwards [Lp.coeFn_lpSMul (r := r) f g, Lp.coeFn_lpSMul (r := r') f' g', hf, hg]
    with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.smul_apply', Pi.smul_apply', h₃, h₄]

/-- The products of the low-frequency cut-offs of `u ∈ B^s_{2,2}`, `s > 0`, and of `v` converge to
the product `f w` in the tempered distributions, if `u` is the bounded function `f` and `v`, an
element of a Besov space on `L^∞`, is the `L²` function `w`. -/
private theorem tendsto_lowPass_smul_lowPass_of_toDistr_eq {φ : ContDiffBump (0 : E)} {s β β' : ℝ}
    {q : ℝ≥0∞} (hs : 0 < s) {u : BesovSpace ℂ φ s 2 2} {f : Lp ℂ ∞ (volume : Measure E)}
    (hu : u.toDistr = f) {v : BesovSpace H φ β ∞ q} {v₀ : BesovSpace H φ β' 2 2}
    {w : Lp H 2 (volume : Measure E)} (hv : v.toDistr = w) (hv₀ : v₀.toDistr = w) :
    Tendsto (fun M ↦ ((u.lowPass M • v.lowPass M : Lp H 2 (volume : Measure E)) : 𝓢'(E, H)))
      atTop (𝓝 ((f • w : Lp H 2 (volume : Measure E)) : 𝓢'(E, H))) := by
  -- All products are computed in `L¹`.
  have hlim := ((Lp.toTemperedDistributionCLM H volume 1).continuous.tendsto _).comp
    (Lp.tendsto_lpSMul (r := 1) (tendsto_lowPass hs u) (tendsto_lowPass_of_toDistr_eq hv₀))
  have huf : toLpCLM ℂ φ 2 2 hs u =ᵐ[volume] f :=
    Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.1 (by rw [coe_toLpCLM, hu])
  have hv (M : ℕ) : v₀.lowPass M =ᵐ[volume] v.lowPass M :=
    Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.1 (by
      rw [coe_lowPass, coe_lowPass, hv, hv₀])
  rw [← toTemperedDistribution_smul_eq_of_ae_eq (r := 1) huf .rfl]
  exact hlim.congr fun M ↦ toTemperedDistribution_smul_eq_of_ae_eq .rfl (hv M)

/-- **Bony's decomposition of `f J^s g`.** For `s > 0`, let `u ∈ B^s_{2,2}` be the bounded function
`f`, let `g` be bounded, and let `J^s g` be the `L²` function `w`, represented by `v₀` in a space
`B^{β'}_{2,2}` and by `v` in a space `B^β_{∞,∞}` with `β < 0`. Then `f w` is the sum of the
paraproducts `T_f w` and `T_w f` and of an `L²` function of norm at most `C ‖u‖ ‖g‖_∞`. -/
private theorem exists_smul_eq_paraproduct_add_and_norm_le (φ : ContDiffBump (0 : E)) {N : ℕ}
    (hN : φ.rOut < 2 ^ N * φ.rIn) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {β β' : ℝ} (hβ : β < 0) {u : BesovSpace ℂ φ s 2 2}
      {f : Lp ℂ ∞ (volume : Measure E)} (_ : u.toDistr = f) {g : Lp H ∞ (volume : Measure E)}
      {w : Lp H 2 (volume : Measure E)} (_ : besselPotential E H s (g : 𝓢'(E, H)) = w)
      {v : BesovSpace H φ β ∞ ∞} {v₀ : BesovSpace H φ β' 2 2} (_ : v.toDistr = w)
      (_ : v₀.toDistr = w), ∃ r : Lp H 2 (volume : Measure E),
      ((f • w : Lp H 2 (volume : Measure E)) : 𝓢'(E, H)) =
        (paraproductLpCLM 2 hN f v₀).toDistr + (paraproductRightNegCLM 2 2 hN hβ u v).toDistr +
          (r : 𝓢'(E, H)) ∧ ‖r‖ ≤ C * ‖u‖ * ‖g‖ := by
  obtain ⟨C, hC, hCR⟩ := exists_norm_sum_block_smul_sum_block_le (H := H) φ N s
  refine ⟨C, hC, fun {β β'} hβ {u f} hu {g w} hw {v v₀} hv hv₀ ↦ ?_⟩
  -- The first paraproduct, written with the blocks of `v`, and the second one.
  have h₁ : HasSum (fun j ↦ ((u.lowPass (j - N) • v.block j : Lp H 2 (volume : Measure E)) :
      𝓢'(E, H))) (paraproductLpCLM 2 hN f v₀).toDistr :=
    (hasSum_paraproductLpCLM (r := 2) hN f v₀).congr_fun fun j ↦
      toTemperedDistribution_smul_eq_of_ae_eq
        (Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.1 (by
          rw [coe_lowPass, coe_lowPass, toDistr_ofLpCLM, hu]))
        (Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.1 (by
          rw [coe_block, coe_block, hv, hv₀]))
  have h₂ := hasSum_paraproductRightNegCLM (r := 2) (q := 2) hN hβ u v
  -- The truncated resonant sums converge in the tempered distributions and are bounded in `L²`.
  set ρ : ℕ → Lp H 2 (volume : Measure E) := fun M ↦ ∑ j ∈ Finset.range M, (u.block j •
    ∑ k ∈ (Finset.range M).filter (fun k ↦ k ≤ j + N ∧ j ≤ k + N), v.block k :
      Lp H 2 (volume : Measure E))
  have hρ (M : ℕ) : ((u.lowPass M • v.lowPass M : Lp H 2 (volume : Measure E)) : 𝓢'(E, H)) -
      (∑ j ∈ Finset.range M, ((u.lowPass (j - N) • v.block j : Lp H 2 (volume : Measure E)) :
        𝓢'(E, H)) + ∑ j ∈ Finset.range M, ((u.block j • v.lowPass (j - N) :
          Lp H 2 (volume : Measure E)) : 𝓢'(E, H))) = (ρ M : 𝓢'(E, H)) := by
    rw [lowPass_smul_lowPass N M u v, Lp.toTemperedDistribution_add,
      Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_sum,
      Lp.toTemperedDistribution_sum, add_sub_cancel_left]
  have hlim : Tendsto (fun M ↦ (ρ M : 𝓢'(E, H))) atTop
      (𝓝 (((f • w : Lp H 2 (volume : Measure E)) : 𝓢'(E, H)) -
        ((paraproductLpCLM 2 hN f v₀).toDistr +
          (paraproductRightNegCLM 2 2 hN hβ u v).toDistr))) :=
    ((tendsto_lowPass_smul_lowPass_of_toDistr_eq hs hu hv hv₀).sub
      (h₁.tendsto_sum_nat.add h₂.tendsto_sum_nat)).congr hρ
  obtain ⟨r, hr, hrn⟩ := Lp.exists_eq_toTemperedDistribution_and_norm_le_of_tendsto
    (hCR u v g (hv.trans hw.symm)) hlim
  exact ⟨r, by rw [← hr, add_sub_cancel], hrn⟩

/-- For `s > 0`, let `u ∈ B^s_{2,2}` be the bounded function `f`, let `g` be bounded, and let
`J^s g` be the `L²` function `w`, represented by `v₀` in a space `B^{β'}_{2,2}`. Then `f w` differs
from the paraproduct `T_f w` by an `L²` function of norm at most `C ‖u‖ ‖g‖_∞`. -/
private theorem exists_smul_eq_paraproductLpCLM_add_and_norm_le (φ : ContDiffBump (0 : E))
    {N : ℕ} (hN : φ.rOut < 2 ^ N * φ.rIn) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {β' : ℝ} {u : BesovSpace ℂ φ s 2 2} {f : Lp ℂ ∞ (volume : Measure E)}
      (_ : u.toDistr = f) {g : Lp H ∞ (volume : Measure E)} {w : Lp H 2 (volume : Measure E)}
      (_ : besselPotential E H s (g : 𝓢'(E, H)) = w) {v₀ : BesovSpace H φ β' 2 2}
      (_ : v₀.toDistr = w), ∃ r : Lp H 2 (volume : Measure E),
      ((f • w : Lp H 2 (volume : Measure E)) : 𝓢'(E, H)) =
        (paraproductLpCLM 2 hN f v₀).toDistr + (r : 𝓢'(E, H)) ∧ ‖r‖ ≤ C * ‖u‖ * ‖g‖ := by
  have hs0 : -s < 0 := neg_lt_zero.2 hs
  obtain ⟨C₀, hC₀, h₀⟩ := exists_smul_eq_paraproduct_add_and_norm_le (H := H) φ hN hs
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_paraproductRightNegCLM_le (F := H) hN s hs0
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_ofLpCLM_le H φ
  obtain ⟨C₃, hC₃, h₃⟩ := exists_besselPotential_toDistr_eq_and_norm_le (H := H) φ 0
  let J := besselPotentialEquiv H φ ∞ ∞ s (by ring : -s = 0 - s)
  set CJ := ‖(J : BesovSpace H φ 0 ∞ ∞ →L[ℂ] BesovSpace H φ (-s) ∞ ∞)‖
  refine ⟨C₃ * (C₁ * (CJ * C₂)) + C₀, by positivity,
    fun {β' u f} hu {g w} hw {v₀} hv₀ ↦ ?_⟩
  set v := J (ofLpCLM H φ ∞ g)
  have hv : v.toDistr = w := by rw [toDistr_besselPotentialEquiv, toDistr_ofLpCLM, hw]
  have hvn : ‖v‖ ≤ CJ * (C₂ * ‖g‖) :=
    ((J : BesovSpace H φ 0 ∞ ∞ →L[ℂ] BesovSpace H φ (-s) ∞ ∞).le_opNorm _).trans
      (by gcongr; exact h₂ g)
  obtain ⟨r, hr, hrn⟩ := h₀ hs0 hu hw hv hv₀
  -- The paraproduct `T_w f` lies in `B^0_{2,2} = L²`.
  set y := inclusion H φ 2 (by linarith : (0 : ℝ) ≤ s + -s) le_rfl
    (paraproductRightNegCLM 2 2 hN hs0 u v)
  obtain ⟨r', hr', hrn'⟩ := h₃ y
  have hyn : ‖y‖ ≤ C₁ * ‖u‖ * (CJ * (C₂ * ‖g‖)) := (norm_inclusion_le _ _ _).trans <|
    ((paraproductRightNegCLM 2 2 hN hs0).le_opNorm₂ u v).trans (by gcongr; exact h₁)
  refine ⟨r' + r, ?_, (norm_add_le _ _).trans ?_⟩
  · rw [hr, Lp.toTemperedDistribution_add, ← hr', besselPotential_zero, toDistr_inclusion,
      ContinuousLinearMap.id_apply, add_assoc]
  · calc ‖r'‖ + ‖r‖ ≤ C₃ * (C₁ * ‖u‖ * (CJ * (C₂ * ‖g‖))) + C₀ * ‖u‖ * ‖g‖ :=
          add_le_add (hrn'.trans (by gcongr)) hrn
      _ = (C₃ * (C₁ * (CJ * C₂)) + C₀) * ‖u‖ * ‖g‖ := by ring

/-- For `s > 0`, let `u, v ∈ B^s_{2,2}` be the bounded functions `f` and `g`. Then `J^s (f g)`
differs from `J^s T_f g` by an `L²` function of norm at most `C ‖u‖ ‖g‖_∞`. -/
private theorem exists_besselPotential_smul_eq_add_and_norm_le (φ : ContDiffBump (0 : E)) {N : ℕ}
    (hN : φ.rOut < 2 ^ N * φ.rIn) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : BesovSpace ℂ φ s 2 2} {v : BesovSpace H φ s 2 2}
      {f : Lp ℂ ∞ (volume : Measure E)} {g : Lp H ∞ (volume : Measure E)} (_ : u.toDistr = f)
      (_ : v.toDistr = g), ∃ r : Lp H 2 (volume : Measure E),
      besselPotential E H s ((f • g : Lp H ∞ (volume : Measure E)) : 𝓢'(E, H)) =
        besselPotential E H s (paraproductLpCLM 2 hN f v).toDistr + (r : 𝓢'(E, H)) ∧
          ‖r‖ ≤ C * ‖u‖ * ‖g‖ := by
  have hs0 : 0 < s + 0 := by linarith
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_paraproductRightLpCLM_le (F := H) hN s
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_resonantCLM_le (F := H) (φ := φ) N s 0 hs0
  obtain ⟨C₀, hC₀, h₀⟩ := exists_norm_ofLpCLM_le H φ
  obtain ⟨C₃, hC₃, h₃⟩ := exists_besselPotential_toDistr_eq_and_norm_le (H := H) φ s
  refine ⟨C₃ * (C₁ + C₂ * C₀), by positivity, fun {u v f g} hu hv ↦ ?_⟩
  -- The paraproduct `T_g f` and the resonant part lie in `B^s_{2,2}`.
  set y := paraproductRightLpCLM 2 hN u g + inclusion H φ 2 (by linarith : s ≤ s + 0) le_rfl
    (resonantCLM 2 2 N hs0 u (ofLpCLM H φ ∞ g))
  obtain ⟨r, hr, hrn⟩ := h₃ y
  have hyn : ‖y‖ ≤ C₁ * ‖u‖ * ‖g‖ + C₂ * ‖u‖ * (C₀ * ‖g‖) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_inclusion_le _ _ _).trans ?_))
    · refine ((paraproductRightLpCLM 2 hN).le_opNorm₂ u g).trans ?_
      gcongr
      exact h₁
    · refine ((resonantCLM 2 2 N hs0).le_opNorm₂ u _).trans ?_
      gcongr
      exacts [h₂, h₀ g]
  have huf : toLpCLM ℂ φ 2 2 hs u =ᵐ[volume] f :=
    Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.1 (by rw [coe_toLpCLM, hu])
  refine ⟨r, ?_, hrn.trans ?_⟩
  · rw [← hr, ← map_add, ← toTemperedDistribution_smul_eq_of_ae_eq (r := 2) huf .rfl,
      ← toDistr_paraproductLpCLM_add hN hs u v hu hv, toDistr_add, toDistr_inclusion, add_assoc]
  · calc C₃ * ‖y‖ ≤ C₃ * (C₁ * ‖u‖ * ‖g‖ + C₂ * ‖u‖ * (C₀ * ‖g‖)) := by gcongr
      _ = C₃ * (C₁ + C₂ * C₀) * ‖u‖ * ‖g‖ := by ring

/-- **The Kato–Ponce commutator estimate.** Let `s > 0`. There is `C ≥ 0`, depending only on `E`,
`H` and `s`, with the following property. Let `f` and `g` be bounded functions on `E`, `f` scalar
and `g` with values in a complex Hilbert space `H`, whose Bessel potentials `J^s f = fs`,
`J^s g = gs` and `J^{s-1} g = gs'` are `L²` functions, and let `f` be `K`-Lipschitz. Then
`J^s (f g)` is an `L²` function, and

`‖J^s (f g) - f J^s g‖₂ ≤ C (K ‖J^{s-1} g‖₂ + ‖J^s f‖₂ ‖g‖_∞)`.

The Lipschitz constant `K` plays the role of `‖∇f‖_∞`. -/
theorem exists_besselPotential_smul_eq_and_norm_sub_smul_le {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Lp ℂ ∞ (volume : Measure E)} {g : Lp H ∞ (volume : Measure E)}
      {a : E → ℂ} {K : ℝ≥0} {fs : Lp ℂ 2 (volume : Measure E)}
      {gs gs' : Lp H 2 (volume : Measure E)}, LipschitzWith K a → f =ᵐ[volume] a →
      besselPotential E ℂ s (f : 𝓢'(E, ℂ)) = fs → besselPotential E H s (g : 𝓢'(E, H)) = gs →
      besselPotential E H (s - 1) (g : 𝓢'(E, H)) = gs' →
      ∃ w : Lp H 2 (volume : Measure E),
        besselPotential E H s ((f • g : Lp H ∞ (volume : Measure E)) : 𝓢'(E, H)) = w ∧
        ‖w - f • gs‖ ≤ C * (K * ‖gs'‖ + ‖fs‖ * ‖g‖) := by
  let φ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨N, hN⟩ := φ.exists_rOut_lt_two_pow_mul_rIn
  obtain ⟨A, hA, hf⟩ := exists_toDistr_eq_and_norm_le_of_besselPotential_eq (H := ℂ) φ s
  obtain ⟨_, -, hg⟩ := exists_toDistr_eq_and_norm_le_of_besselPotential_eq (H := H) φ s
  obtain ⟨A', hA', hg'⟩ :=
    exists_toDistr_eq_and_norm_le_of_besselPotential_eq (H := H) φ (s - 1)
  obtain ⟨C₀, hC₀, h₀⟩ := exists_besselPotential_toDistr_eq_and_norm_le (H := H) φ 0
  obtain ⟨C₁, hC₁, h₁⟩ := exists_toDistr_eq_besselPotential_paraproductLpCLM_sub (F := H) φ hN s
    (s := s - 1) rfl (by ring : (0 : ℝ) = s - 1 - s + 1)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_smul_eq_paraproductLpCLM_add_and_norm_le (H := H) φ hN hs
  obtain ⟨C₃, hC₃, h₃⟩ := exists_besselPotential_smul_eq_add_and_norm_le (H := H) φ hN hs
  refine ⟨C₀ * C₁ * A' + (C₂ + C₃) * A, by positivity,
    fun {f g a K fs gs gs'} ha hfa hfs hgs hgs' ↦ ?_⟩
  obtain ⟨u, hu, hun⟩ := hf f fs hfs
  obtain ⟨v, hv, -⟩ := hg g gs hgs
  obtain ⟨v', hv', hvn'⟩ := hg' g gs' hgs'
  -- The commutator of `J^s` with `T_f` lies in `B^0_{2,2} = L²`.
  obtain ⟨z, hz, hzn⟩ := h₁ ha hfa v'
  obtain ⟨r₁, hr₁, hrn₁⟩ := h₀ z
  obtain ⟨r₂, hr₂, hrn₂⟩ := h₂ hu hgs
    (v₀ := besselPotentialEquiv H φ 2 2 s rfl v')
    (by rw [toDistr_besselPotentialEquiv, hv', hgs])
  obtain ⟨r₃, hr₃, hrn₃⟩ := h₃ hu hv
  have hT : (paraproductLpCLM 2 hN f v).toDistr = (paraproductLpCLM 2 hN f v').toDistr :=
    (hasSum_paraproductLpCLM (r := 2) hN f v).unique <|
      (hasSum_paraproductLpCLM (r := 2) hN f v').congr_fun fun j ↦ by
        rw [block_eq_of_toDistr_eq (hv.trans hv'.symm) j]
  refine ⟨f • gs + (r₁ + (r₃ - r₂)), ?_, ?_⟩
  · rw [besselPotential_zero, ContinuousLinearMap.id_apply] at hr₁
    simp only [Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_sub, hr₃, hr₂, ← hr₁, hz,
      hT]
    abel
  · rw [add_sub_cancel_left]
    calc ‖r₁ + (r₃ - r₂)‖ ≤ ‖r₁‖ + (‖r₃‖ + ‖r₂‖) :=
          (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ ≤ C₀ * (C₁ * K * (A' * ‖gs'‖)) +
            (C₃ * (A * ‖fs‖) * ‖g‖ + C₂ * (A * ‖fs‖) * ‖g‖) := by
          gcongr
          · exact hrn₁.trans (by gcongr; exact hzn.trans (by gcongr))
          · exact hrn₃.trans (by gcongr)
          · exact hrn₂.trans (by gcongr)
      _ ≤ (C₀ * C₁ * A' + (C₂ + C₃) * A) * (K * ‖gs'‖ + ‖fs‖ * ‖g‖) := by
          have h₄ : 0 ≤ C₀ * C₁ * A' * (‖fs‖ * ‖g‖) := by positivity
          have h₅ : 0 ≤ (C₂ + C₃) * A * (K * ‖gs'‖) := by positivity
          linarith

end TemperedDistribution
