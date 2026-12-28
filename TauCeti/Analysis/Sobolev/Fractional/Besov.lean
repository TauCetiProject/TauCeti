/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic
public import TauCeti.Analysis.Sobolev.Fractional.RealInterpolation
import TauCeti.Analysis.Distribution.TemperedDistribution.HaarMeasure
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Embedding
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.RealInterpolation
import TauCeti.Analysis.Normed.Interpolation.RealMethod.Ambient
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Sobolev.BesselPotential.Besov
import TauCeti.Analysis.Sobolev.GraphStep.Besov

/-!
# The Sobolev–Slobodeckij space `W^{s,p}` is the Besov space `B^s_{p,p}`

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, let `F`
be a complex Banach space, `φ` a smooth bump function on `E` and `0 < s < 1`. This file compares
three descriptions of smoothness of order `s` for functions in `Lᵖ(μ; F)`:

* the real interpolation space `(Lᵖ, W^{1,p})_{s,q}` of the `K`-method
  (`TauCeti.CompatibleCouple.lpWeakDerivStep`);
* the Littlewood–Paley Besov space `B^s_{p,q}(E, F)` built from `φ` (`TauCeti.BesovSpace`);
* for `q = p < ∞`, the fractional Sobolev space `W^{s,p}(μ; F)` of functions with finite
  Gagliardo–Slobodeckij energy (`TauCeti.FractionalSobolev`).

A function in `Lᵖ(μ; F)` is identified with the tempered distribution that it defines through `μ`.
For all `1 ≤ p, q ≤ ∞` the first two spaces agree, with equivalent norms:

`(Lᵖ(μ; F), W^{1,p}(μ; F))_{s,q} = B^s_{p,q}(E, F)`.

For `1 ≤ p < ∞` the space `(Lᵖ, W^{1,p})_{s,p}` is `W^{s,p}`
(`TauCeti.FractionalSobolev.kMethodEquiv`), so

`W^{s,p}(μ; F) = B^s_{p,p}(E, F)`,

and `‖f‖ₚ + [f]_{s,p}` is an equivalent norm on `B^s_{p,p}`, where

`[f]_{s,p}ᵖ = ∫ ∫ ‖f x - f y‖ᵖ / ‖x - y‖ ^ (d + s p) dμ(x) dμ(y)`

and `d` is the dimension of `E`. No geometric condition on `F` is needed, and `p = 1` is included.

## The argument

Each endpoint of the couple `(Lᵖ, W^{1,p})` lies between two Besov spaces that differ only in the
fine index:

`B^0_{p,1} ⊆ Lᵖ ⊆ B^0_{p,∞}` and `B^1_{p,1} ⊆ W^{1,p} ⊆ B^1_{p,∞}`

(`TauCeti.WeakDerivStep.ofBesovCLM`, `TauCeti.WeakDerivStep.toBesovCLM`). Interpolation preserves
inclusions of couples (`TauCeti.CompatibleCouple.exists_mem_kMethod_and_sumSpaceEmbed_eq`), so

`(B^0_{p,1}, B^1_{p,1})_{s,q} ⊆ (Lᵖ, W^{1,p})_{s,q} ⊆ (B^0_{p,∞}, B^1_{p,∞})_{s,q}`,

and both outer spaces are `B^s_{p,q}`, because the real method does not see the fine indices of the
endpoints (`TauCeti.CompatibleCouple.mem_kMethod_besov_iff`). All these spaces embed continuously in
the tempered distributions, so equality of the subspaces gives equivalence of the norms by the
closed graph theorem.

## Main statements

* `TauCeti.fstToSum_mem_kMethod_lpWeakDerivStep_iff_memBesov`: `f ∈ Lᵖ` lies in
  `(Lᵖ, W^{1,p})_{s,q}` if and only if it lies in `B^s_{p,q}`.
* `TauCeti.CompatibleCouple.lpWeakDerivStepKMethodEquiv`: the isomorphism of Banach spaces
  `(Lᵖ, W^{1,p})_{s,q} ≃ B^s_{p,q}`.
* `TauCeti.slobodeckijEnergy_lt_top_iff_memBesov`: `f ∈ Lᵖ` has finite Gagliardo–Slobodeckij energy
  if and only if it lies in `B^s_{p,p}`; `TauCeti.slobodeckijEnergy_lt_top_iff_memBesov_ofReal` is
  the version for real functions.
* `TauCeti.FractionalSobolev.besovEquiv`: the isomorphism of Banach spaces `W^{s,p} ≃ B^s_{p,p}`.
  It is compatible with the identification of `W^{s,p}` with `(Lᵖ, W^{1,p})_{s,p}`
  (`TauCeti.FractionalSobolev.besovEquiv_eq_lpWeakDerivStepKMethodEquiv`).
* `TauCeti.slobodeckijEnergy_two_lt_top_iff_memSobolev`: for a Hilbert space `H`, a function in
  `L²(μ; H)` has finite energy for `p = 2` if and only if it lies in the Bessel-potential space
  `H^{s,2}(E, H)`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Grundlehren 223, Springer,
  1976, Section 6.2 and Theorem 6.4.5.
* E. Gagliardo, *Caratterizzazioni delle tracce sulla frontiera relative ad alcune classi di
  funzioni in `n` variabili*, Rend. Sem. Mat. Univ. Padova **27** (1957), 284–305.
* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, Section 2.5.12.
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution TopologicalSpace Set
open scoped ENNReal SchwartzMap

namespace TauCeti

open CompatibleCouple

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Membership -/

/-- `(Lᵖ, W^{1,p})_{s,q} ⊆ (B^0_{p,∞}, B^1_{p,∞})_{s,q}`. -/
private theorem exists_mem_kMethod_besov_of_fstToSum_mem (φ : ContDiffBump (0 : E)) {f : Lp F p μ}
    (hf : (lpWeakDerivStep F μ p).fstToSum f ∈ (lpWeakDerivStep F μ p).kMethod s q) :
    ∃ v ∈ (besov F φ 0 1 p ∞ ∞).kMethod s q, (besov F φ 0 1 p ∞ ∞).sumSpaceEmbed v = f := by
  obtain ⟨C, hC⟩ := Lp.exists_toTemperedDistribution_eq_and_norm_le (F := F) (p := p) μ volume
  obtain ⟨K, hK, hKn⟩ := BesovSpace.exists_norm_ofLpCLM_le F φ
  obtain ⟨v, hv, hvf⟩ := exists_mem_kMethod_and_sumSpaceEmbed_eq
    (D := besov F φ 0 1 p ∞ ∞) (Lp.toTemperedDistributionCLM F μ p).toLinearMap.toAddMonoidHom
    (AddMonoidHom.id 𝓢'(E, F)) Function.injective_id
    ⟨K * C, fun g ↦ by
      obtain ⟨g', hg', hgn⟩ := hC g
      refine ⟨BesovSpace.ofLpCLM F φ p g', by simpa using hg', (hKn g').trans ?_⟩
      rw [mul_assoc]
      gcongr⟩
    ⟨‖WeakDerivStep.toBesovCLM F μ p φ‖, fun u ↦ ⟨WeakDerivStep.toBesovCLM F μ p φ u,
      by simp [-TopologicalSpace.Opens.coe_top, lpWeakDerivStep_embed₁],
      ContinuousLinearMap.le_opNorm _ u⟩⟩ hf
  exact ⟨v, hv, by simpa using hvf⟩

/-- `(B^0_{p,1}, B^1_{p,1})_{s,q} ⊆ (Lᵖ, W^{1,p})_{s,q}`. -/
private theorem fstToSum_mem_kMethod_of_mem_kMethod_besov {φ : ContDiffBump (0 : E)}
    {v : (besov F φ 0 1 p 1 1).SumSpace} (hv : v ∈ (besov F φ 0 1 p 1 1).kMethod s q)
    {f : Lp F p μ} (hvf : (besov F φ 0 1 p 1 1).sumSpaceEmbed v = f) :
    (lpWeakDerivStep F μ p).fstToSum f ∈ (lpWeakDerivStep F μ p).kMethod s q := by
  obtain ⟨C, hC⟩ := Lp.exists_toTemperedDistribution_eq_and_norm_le (F := F) (p := p) volume μ
  obtain ⟨g, hg, hgf⟩ := exists_mem_kMethod_and_sumSpaceEmbed_eq
    (D := lpWeakDerivStep F μ p) (AddMonoidHom.id 𝓢'(E, F))
    (Lp.toTemperedDistributionCLM F μ p).toLinearMap.toAddMonoidHom
    Lp.toTemperedDistribution_injective
    ⟨max C 0, fun w ↦ by
      obtain ⟨f', hf', hfn⟩ := BesovSpace.exists_toDistr_eq_and_norm_le_of_zero_one w
      obtain ⟨g, hg, hgn⟩ := hC f'
      refine ⟨g, by simpa [hf'] using hg, hgn.trans ?_⟩
      gcongr
      exact le_max_left _ _⟩
    ⟨‖WeakDerivStep.ofBesovCLM F μ p φ‖, fun w ↦ ⟨WeakDerivStep.ofBesovCLM F μ p φ w,
      by simp [-TopologicalSpace.Opens.coe_top, lpWeakDerivStep_embed₁],
      ContinuousLinearMap.le_opNorm _ w⟩⟩ hv
  have hgf' : (lpWeakDerivStep F μ p).sumSpaceEmbed g = f :=
    Lp.toTemperedDistribution_injective (hgf.trans hvf)
  rwa [← hgf', fstToSum_sumSpaceEmbed_lpWeakDerivStep]

/-- **`(Lᵖ, W^{1,p})_{s,q} = B^s_{p,q}`**, membership form. For an additive Haar measure `μ`, a
complex Banach space `F`, `0 < s < 1` and `1 ≤ p, q ≤ ∞`, a function in `Lᵖ(μ; F)` lies in the real
interpolation space `(Lᵖ, W^{1,p})_{s,q}` if and only if it lies in the Besov space `B^s_{p,q}`. -/
theorem fstToSum_mem_kMethod_lpWeakDerivStep_iff_memBesov (φ : ContDiffBump (0 : E))
    (hs : s ∈ Ioo 0 1) (hq : 1 ≤ q) {f : Lp F p μ} :
    (lpWeakDerivStep F μ p).fstToSum f ∈ (lpWeakDerivStep F μ p).kMethod s q ↔
      (f : 𝓢'(E, F)).MemBesov φ s p q := by
  have hs' : (1 - s) * 0 + s * 1 = s := by ring
  constructor
  · intro hf
    obtain ⟨v, hv, hvf⟩ := exists_mem_kMethod_besov_of_fstToSum_mem φ hf
    have h := (mem_kMethod_besov_iff zero_ne_one hs hq).1 hv
    rwa [hvf, hs'] at h
  · intro hf
    rw [← hs'] at hf
    obtain ⟨v, hv⟩ := mem_range_sumSpaceEmbed_besov (q₀ := 1) (q₁ := 1) zero_ne_one hs hf
    rw [← hv] at hf
    exact fstToSum_mem_kMethod_of_mem_kMethod_besov
      ((mem_kMethod_besov_iff zero_ne_one hs hq).2 hf) hv

/-- **`W^{s,p} = B^s_{p,p}`**, membership form. For an additive Haar measure `μ`, a complex Banach
space `F`, `1 ≤ p < ∞` and `0 < s < 1`, a function in `Lᵖ(μ; F)` has finite Gagliardo–Slobodeckij
energy if and only if it lies in the Besov space `B^s_{p,p}`. -/
theorem slobodeckijEnergy_lt_top_iff_memBesov (φ : ContDiffBump (0 : E)) (hp : p ≠ ∞)
    (hs : s ∈ Ioo 0 1) {f : Lp F p μ} :
    slobodeckijEnergy μ s p f < ∞ ↔ (f : 𝓢'(E, F)).MemBesov φ s p p :=
  (fstToSum_mem_kMethod_lpWeakDerivStep_iff hp hs).symm.trans
    (fstToSum_mem_kMethod_lpWeakDerivStep_iff_memBesov φ hs Fact.out)

/-- A real function in `Lᵖ(μ)`, `1 ≤ p < ∞`, has finite Gagliardo–Slobodeckij energy of order
`0 < s < 1` if and only if it lies in the Besov space `B^s_{p,p}`, as a complex function. -/
theorem slobodeckijEnergy_lt_top_iff_memBesov_ofReal (φ : ContDiffBump (0 : E)) (hp : p ≠ ∞)
    (hs : s ∈ Ioo 0 1) {f : Lp ℝ p μ} :
    slobodeckijEnergy μ s p f < ∞ ↔
      (Complex.ofRealCLM.compLp f : 𝓢'(E, ℂ)).MemBesov φ s p p := by
  rw [← slobodeckijEnergy_lt_top_iff_memBesov φ hp hs,
    slobodeckijEnergy_congr_ae (Complex.ofRealCLM.coeFn_compLp f), slobodeckijEnergy_def,
    slobodeckijEnergy_def]
  simp only [Complex.ofRealCLM_apply, ← Complex.ofReal_sub, eNorm_eq_nnNorm,
    Complex.nnNorm_real]

/-- **`W^{s,2} = H^{s,2}`** for functions with values in a Hilbert space `H`. For `0 < s < 1`, a
function in `L²(μ; H)` has finite Gagliardo–Slobodeckij energy with `p = 2` if and only if it lies
in the Bessel-potential space `H^{s,2}(E, H)`. -/
theorem slobodeckijEnergy_two_lt_top_iff_memSobolev {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (hs : s ∈ Ioo 0 1) {f : Lp H 2 μ} :
    slobodeckijEnergy μ s 2 f < ∞ ↔ (f : 𝓢'(E, H)).MemSobolev s 2 :=
  let φ : ContDiffBump (0 : E) := default
  (slobodeckijEnergy_lt_top_iff_memBesov (p := 2) φ ENNReal.ofNat_ne_top hs).trans
    (memBesov_two_two_iff_memSobolev φ)

/-! ### The isomorphisms of Banach spaces -/

namespace CompatibleCouple

variable [Fact (1 ≤ q)]

private theorem exists_equiv_toDistr_eq (φ : ContDiffBump (0 : E)) (hs : s ∈ Ioo 0 1) :
    ∃ e : (lpWeakDerivStep F μ p).KMethodSpace s q ≃L[ℝ] BesovSpace F φ s p q,
      ∀ u, (e u).toDistr =
        ((lpWeakDerivStep F μ p).sumSpaceEmbed (KMethodSpace.toSumₗ u) : Lp F p μ) := by
  obtain ⟨e, he⟩ := ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_of_range_eq
    (((Lp.toTemperedDistributionCLM F μ p).restrictScalars ℝ).comp
      ((lpWeakDerivStep F μ p).sumSpaceEmbed.comp (KMethodSpace.toSum (θ := s) (q := q))))
    ((BesovSpace.toDistrCLM F φ s p q).restrictScalars ℝ)
    (Lp.toTemperedDistribution_injective.comp <|
      (lpWeakDerivStep F μ p).sumSpaceEmbed_injective.comp fun u v h ↦
        KMethodSpace.toSumₗ_injective (by simpa using h))
    BesovSpace.toDistrCLM_injective (by
      ext T
      constructor
      · rintro ⟨u, rfl⟩
        have hu := KMethodSpace.toSumₗ_mem u
        rw [← fstToSum_sumSpaceEmbed_lpWeakDerivStep (KMethodSpace.toSumₗ u),
          fstToSum_mem_kMethod_lpWeakDerivStep_iff_memBesov φ hs Fact.out] at hu
        exact ⟨hu.toBesovSpace, by simp⟩
      · rintro ⟨w, rfl⟩
        obtain ⟨f, hf⟩ := BesovSpace.exists_toTemperedDistribution_eq_toDistr μ hs.1 w
        have hw := (fstToSum_mem_kMethod_lpWeakDerivStep_iff_memBesov φ hs Fact.out).2
          (hf ▸ w.memBesov_toDistr)
        refine ⟨KMethodSpace.mk _ hw, ?_⟩
        simpa using hf)
  exact ⟨e, fun u ↦ by simpa using DFunLike.congr_fun he u⟩

variable (F μ p q) in
/-- **`(Lᵖ, W^{1,p})_{s,q} ≃ B^s_{p,q}`.** For an additive Haar measure `μ`, a complex Banach space
`F`, `0 < s < 1` and `1 ≤ p, q ≤ ∞`, the isomorphism of Banach spaces between the `K`-method space
of the couple `(Lᵖ(μ; F), W^{1,p}(μ; F))` and the Besov space `B^s_{p,q}(E, F)` that sends a
function to its tempered distribution. -/
def lpWeakDerivStepKMethodEquiv (φ : ContDiffBump (0 : E)) (hs : s ∈ Ioo 0 1) :
    (lpWeakDerivStep F μ p).KMethodSpace s q ≃L[ℝ] BesovSpace F φ s p q :=
  (exists_equiv_toDistr_eq φ hs).choose

/-- The tempered distribution of `lpWeakDerivStepKMethodEquiv F μ p q φ hs u` is that of `u`, viewed
in the ambient space `Lᵖ(μ; F)` of the couple. -/
@[simp]
theorem toDistr_lpWeakDerivStepKMethodEquiv (φ : ContDiffBump (0 : E)) (hs : s ∈ Ioo 0 1)
    (u : (lpWeakDerivStep F μ p).KMethodSpace s q) :
    (lpWeakDerivStepKMethodEquiv F μ p q φ hs u).toDistr =
      ((lpWeakDerivStep F μ p).sumSpaceEmbed (KMethodSpace.toSumₗ u) : Lp F p μ) :=
  (exists_equiv_toDistr_eq φ hs).choose_spec u

/-- The ambient `Lᵖ` class of the inverse image of `w` under `lpWeakDerivStepKMethodEquiv`
represents the tempered distribution of `w`. -/
-- Simplify before `Opens.coe_top` rewrites the restriction in the graph type.
@[simp↓]
theorem toTemperedDistribution_sumSpaceEmbed_lpWeakDerivStepKMethodEquiv_symm
    (φ : ContDiffBump (0 : E)) (hs : s ∈ Ioo 0 1) (w : BesovSpace F φ s p q) :
    ((lpWeakDerivStep F μ p).sumSpaceEmbed
      (KMethodSpace.toSumₗ ((lpWeakDerivStepKMethodEquiv F μ p q φ hs).symm w)) : 𝓢'(E, F)) =
        w.toDistr := by
  rw [← toDistr_lpWeakDerivStepKMethodEquiv φ hs, ContinuousLinearEquiv.apply_symm_apply]

end CompatibleCouple

namespace FractionalSobolev

private theorem exists_equiv_toDistr_eq (φ : ContDiffBump (0 : E)) (hp : p ≠ ∞)
    (hs : s ∈ Ioo 0 1) :
    ∃ e : FractionalSobolev ℂ F μ s p ≃L[ℂ] BesovSpace F φ s p p,
      ∀ u, (e u).toDistr = toLp ℂ F μ s p u := by
  obtain ⟨e, he⟩ := ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_of_range_eq
    ((Lp.toTemperedDistributionCLM F μ p).comp (toLp ℂ F μ s p)) (BesovSpace.toDistrCLM F φ s p p)
    (Lp.toTemperedDistribution_injective.comp toLp_injective) BesovSpace.toDistrCLM_injective (by
      ext T
      constructor
      · rintro ⟨u, rfl⟩
        have hu := (slobodeckijEnergy_lt_top_iff_memBesov φ hp hs).1
          ((mem_range_toLp_iff (𝕜 := ℂ) hp).1 ⟨u, rfl⟩)
        exact ⟨hu.toBesovSpace, by simp⟩
      · rintro ⟨w, rfl⟩
        obtain ⟨f, hf⟩ := BesovSpace.exists_toTemperedDistribution_eq_toDistr μ hs.1 w
        exact ⟨mk hp f ((slobodeckijEnergy_lt_top_iff_memBesov φ hp hs).2
          (hf ▸ w.memBesov_toDistr)), by simpa using hf⟩)
  exact ⟨e, fun u ↦ by simpa using DFunLike.congr_fun he u⟩

variable (F μ) in
/-- **`W^{s,p} ≃ B^s_{p,p}`** (Gagliardo–Slobodeckij). For an additive Haar measure `μ`, a complex
Banach space `F`, `1 ≤ p < ∞` and `0 < s < 1`, the isomorphism of Banach spaces between the
fractional Sobolev space `W^{s,p}(μ; F)` and the Besov space `B^s_{p,p}(E, F)` that sends a function
to its tempered distribution. So `‖f‖ₚ + [f]_{s,p}` is an equivalent norm on `B^s_{p,p}`. -/
def besovEquiv (φ : ContDiffBump (0 : E)) (hp : p ≠ ∞) (hs : s ∈ Ioo 0 1) :
    FractionalSobolev ℂ F μ s p ≃L[ℂ] BesovSpace F φ s p p :=
  (exists_equiv_toDistr_eq φ hp hs).choose

/-- The tempered distribution of `besovEquiv F μ φ hp hs u` is that of the `Lᵖ` class of `u`. -/
@[simp]
theorem toDistr_besovEquiv (φ : ContDiffBump (0 : E)) (hp : p ≠ ∞) (hs : s ∈ Ioo 0 1)
    (u : FractionalSobolev ℂ F μ s p) :
    (besovEquiv F μ φ hp hs u).toDistr = toLp ℂ F μ s p u :=
  (exists_equiv_toDistr_eq φ hp hs).choose_spec u

/-- The `Lᵖ` class of `(besovEquiv F μ φ hp hs).symm w` represents the tempered distribution of
`w`. -/
@[simp]
theorem toTemperedDistribution_toLp_besovEquiv_symm (φ : ContDiffBump (0 : E)) (hp : p ≠ ∞)
    (hs : s ∈ Ioo 0 1) (w : BesovSpace F φ s p p) :
    (toLp ℂ F μ s p ((besovEquiv F μ φ hp hs).symm w) : 𝓢'(E, F)) = w.toDistr := by
  rw [← toDistr_besovEquiv φ hp hs, ContinuousLinearEquiv.apply_symm_apply]

/-- **The two identifications of `(Lᵖ, W^{1,p})_{s,p}` agree.** Let `v ∈ W^{s,p}` have the same `Lᵖ`
class as the image of `u ∈ (Lᵖ, W^{1,p})_{s,p}` under the identification
`TauCeti.FractionalSobolev.kMethodEquiv` with `W^{s,p}`. Then `v` and `u` define the same element
of `B^s_{p,p}`. -/
theorem besovEquiv_eq_lpWeakDerivStepKMethodEquiv (φ : ContDiffBump (0 : E)) (hp : p ≠ ∞)
    (hs : s ∈ Ioo 0 1) {v : FractionalSobolev ℂ F μ s p}
    {u : (lpWeakDerivStep F μ p).KMethodSpace s p}
    (h : toLp ℂ F μ s p v = toLp ℝ F μ s p (kMethodEquiv F μ hp hs u)) :
    besovEquiv F μ φ hp hs v = lpWeakDerivStepKMethodEquiv F μ p p φ hs u :=
  BesovSpace.ext <| by
    rw [toDistr_besovEquiv, toDistr_lpWeakDerivStepKMethodEquiv, h, coe_kMethodEquiv,
      toLp_ofKMethod]

end FractionalSobolev

end TauCeti
