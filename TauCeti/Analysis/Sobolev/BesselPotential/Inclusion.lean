/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.Sobolev.BesselPotential.Kernel
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Besov
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# The inclusion `H^{s,p} ⊆ H^{r,p}` of Bessel-potential spaces

For real orders `r ≤ s`, `1 ≤ p ≤ ∞` and a complex Banach space `G`, every tempered distribution
in Mathlib's Bessel-potential space `H^{s,p}(E, G)` lies in `H^{r,p}(E, G)`
(`TemperedDistribution.MemSobolev.of_le`, through the Besov spaces). This file bundles that
inclusion as a continuous linear map `BesselPotentialSpace.inclusion : H^{s,p}(E, G) →L[ℂ]
H^{r,p}(E, G)`, which keeps the underlying tempered distribution.

Its continuity comes from the closed graph theorem rather than from a norm computation: every
`H^{s,p}` embeds continuously in the tempered distributions
(`BesselPotentialSpace.continuous_toDistr`), so a linear map into `H^{s,p}` from a Banach space is
continuous as soon as its composite with this embedding is
(`BesselPotentialSpace.continuous_of_continuous_toDistr`). The same argument restricts every
continuous linear operator `A` on tempered distributions that maps `H^{s,p}(E, G)` into
`H^{r,q}(E, G')` to a bounded operator between these spaces (`BesselPotentialSpace.mapCLM`), for
any two exponents `p` and `q`; the inclusion is the restriction of the identity. Taking `r = 0`
gives the continuous inclusion `H^{s,p}(E, G) ⊆ H^{0,p}(E, G) = Lᵖ(E, G)` for `0 ≤ s`.

The inclusion does not increase norms, for every `1 ≤ p ≤ ∞`
(`BesselPotentialSpace.norm_inclusion_apply_le`). It sends `J^s u` to `J^r u = J^{-(s - r)} J^s u`,
and for `δ > 0` the Bessel potential `J^{-δ}` is convolution with the Bessel kernel `G_δ`
(`TauCeti.besselKernel`; `BesselPotentialSpace.coeFn_toLp_inclusion_ae_eq_convolution`). Since
`G_δ` is nonnegative with mass one, Young's inequality makes `J^{-δ}` a contraction of `Lᵖ`
(`TemperedDistribution.exists_besselPotential_neg_eq_and_norm_le_norm`). Convolution with `G_δ`
also preserves integrals, so for `f ∈ L¹` the `L¹` norm of `J^{-δ} f` lies between `‖∫ f‖` and
`‖f‖₁` (`BesselPotentialSpace.norm_integral_le_norm_inclusion_ofLp`); the two agree when
`‖∫ f‖ = ‖f‖₁`, for instance for nonnegative `f`
(`BesselPotentialSpace.norm_inclusion_ofLp_of_norm_integral_eq`).

For `p = 2` and a complex Hilbert space `F`, Plancherel's theorem computes these norms on the
Fourier side: the `H^s` norm of `u` is the `L²` norm of `⟨ξ⟩ ^ s 𝓕 u`
(`BesselPotentialSpace.norm_eq_of_smulLeftCLM_fourier_eq`), where `⟨ξ⟩ = (1 + ‖ξ‖ ^ 2) ^ (1 / 2)`,
and `⟨ξ⟩ ^ r 𝓕 u = ⟨ξ⟩ ^ (r - s) ⟨ξ⟩ ^ s 𝓕 u`. The same computation bounds every Fourier
multiplier `H^s → H^r` whose symbol `g` satisfies `‖g ξ‖ ⟨ξ⟩ ^ r ≤ C ⟨ξ⟩ ^ s`
(`BesselPotentialSpace.norm_le_of_toDistr_eq_fourierMultiplierCLM`).

Compactness properties of the inclusion, such as the Rellich theorem for distributions with a
common compact support, are statements about this map.

## Main declarations

* `BesselPotentialSpace.continuous_toLp`: the `Lᵖ` function `J^s u` depends continuously on `u`.
* `BesselPotentialSpace.continuous_toDistr`: `H^{s,p}(E, G)` embeds continuously in `𝓢'(E, G)`.
* `BesselPotentialSpace.toDistr_real_smul`: the real action on `H^{s,p}(E, G)` obtained from its
  complex structure acts on the underlying tempered distribution, and
  `BesselPotentialSpace.real_smul_eq_coe_smul`: Mathlib's direct real action is the restriction of
  the complex one.
* `BesselPotentialSpace.continuous_of_continuous_toDistr`: the closed graph criterion for linear
  maps into `H^{s,p}`.
* `BesselPotentialSpace.mapCLM`: the restriction `H^{s,p}(E, G) →L[ℂ] H^{r,q}(E, G')` of an
  operator on tempered distributions that maps `H^{s,p}` into `H^{r,q}`.
* `BesselPotentialSpace.inclusion`: the inclusion `H^{s,p}(E, G) →L[ℂ] H^{r,p}(E, G)` for
  `r ≤ s`.
* `BesselPotentialSpace.toDistr_inclusion`: it does not change the tempered distribution, and
  `BesselPotentialSpace.inclusion_injective`: it is injective.
* `BesselPotentialSpace.inclusion_self`, `BesselPotentialSpace.inclusion_inclusion`: the inclusion
  of a space into itself is the identity, and inclusions compose.
* `BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM`: it is the identity on Schwartz
  functions.
* `BesselPotentialSpace.inclusionLp`: the inclusion `H^{s,p}(E, G) →L[ℂ] Lᵖ(E, G)` for `0 ≤ s`,
  characterised by `BesselPotentialSpace.toTemperedDistribution_inclusionLp` and
  `BesselPotentialSpace.inclusionLp_eq_iff`, and injective
  (`BesselPotentialSpace.inclusionLp_injective`; a.e. form
  `BesselPotentialSpace.ext_of_ae_eq_inclusionLp`, and
  `BesselPotentialSpace.eq_zero_iff_of_inclusionLp_ae_eq` for an element whose `Lᵖ` function is
  continuous). Its normal forms are
  `BesselPotentialSpace.toLp_inclusion`, `BesselPotentialSpace.inclusionLp_zero`,
  `BesselPotentialSpace.inclusionLp_inclusion`, `BesselPotentialSpace.inclusionLp_copy` and
  `BesselPotentialSpace.inclusionLp_toBesselPotentialSpaceCLM`.
* `BesselPotentialSpace.copy_zero`, `BesselPotentialSpace.copy_neg`,
  `BesselPotentialSpace.copy_add`, `BesselPotentialSpace.copy_sub`,
  `BesselPotentialSpace.copy_smul`: transferring an element along `s = s'` is linear.
* `BesselPotentialSpace.hasDerivWithinAt_inclusionLp`: a path differentiable in `H^{r,p}`,
  `0 ≤ r ≤ s`, is differentiable in `Lᵖ`.
* `BesselPotentialSpace.toLp_inclusion_injective`: an element is determined by the `Lᵖ` function
  of its inclusion, and `BesselPotentialSpace.coeFn_toLp_inclusion_add`,
  `BesselPotentialSpace.coeFn_toLp_inclusion_smul`: that function is additive and homogeneous
  almost everywhere; `BesselPotentialSpace.coeFn_inclusionLp_add_ae_eq`,
  `BesselPotentialSpace.coeFn_inclusionLp_sub_ae_eq`,
  `BesselPotentialSpace.coeFn_inclusionLp_add_ae_eq_map_add`,
  `BesselPotentialSpace.coeFn_inclusionLp_sub_ae_eq_map_sub` and
  `BesselPotentialSpace.coeFn_inclusionLp_smul_ae_eq` compute the `Lᵖ` function of a sum,
  difference or multiple from those of its terms.
* `BesselPotentialSpace.toTemperedDistribution_toLp_inclusion`: for `s ≥ 0`, the inclusion into
  `H^{0,p}(E, G) = Lᵖ` exhibits every element of `H^{s,p}(E, G)` as an `Lᵖ` function, which lies
  in `H^{s,p}` (`BesselPotentialSpace.memSobolev_inclusionLp`) and defines `u` again
  (`BesselPotentialSpace.toBesselPotentialSpace_memSobolev_inclusionLp`).
* `BesselPotentialSpace.toLp_inclusion_toBesselPotentialSpace`: for `s ≥ 0`, the `Lᵖ` function of
  the element of `H^{s,p}(E, G)` defined by an `Lᵖ` function `g` is `g`.
* `TemperedDistribution.exists_besselPotential_neg_eq_and_norm_le_norm`: for `δ > 0`,
  `J^{-δ} f = G_δ ⋆ f` is an `Lᵖ` function of norm at most `‖f‖_p`;
  `BesselPotentialSpace.toTemperedDistribution_toLp_inclusion_eq_besselPotential`: for `r ≤ s`,
  the `Lᵖ` function of the inclusion of `u` in `H^{r,p}` is `J^{-(s - r)} J^s u`, and
  `BesselPotentialSpace.coeFn_toLp_inclusion_ae_eq_convolution`: for `r < s`, it is
  `G_{s - r} ⋆ J^s u`.
* `BesselPotentialSpace.norm_inclusion_le`, `BesselPotentialSpace.norm_inclusionLp_le`: the
  operator norms of `inclusion` and `inclusionLp` are at most `1`, and
  `BesselPotentialSpace.norm_le_of_toDistr_eq`: an element of `H^{r,p}` with the tempered
  distribution of `u ∈ H^{s,p}` has norm at most `‖u‖`;
  `BesselPotentialSpace.norm_inclusion_le_and_ae_eq`: a finite family of elements of `H^{s,p}`
  with given `Lᵖ` functions serves at every lower order.
* `BesselPotentialSpace.norm_integral_le_norm_inclusion_ofLp`,
  `BesselPotentialSpace.norm_inclusion_ofLp_of_norm_integral_eq`: the `L¹` norm of `J^{-δ} f`.
* `BesselPotentialSpace.coeFn_fourier_toLp_inclusion`: for `p = 2`, on the Fourier side the
  inclusion `H^s ⊆ H^r` is multiplication by `⟨ξ⟩ ^ (r - s)`, and conversely
  `BesselPotentialSpace.toDistr_eq_of_fourier_toLp_ae_eq`: elements of `H^s` and `H^t` whose
  weighted Fourier transforms differ by the weight `⟨ξ⟩ ^ (t - s)` are the same distribution;
  `BesselPotentialSpace.ext_of_fourier_toLp_ae_eq` and
  `BesselPotentialSpace.norm_le_of_fourier_toLp` compare elements of `H^s` on the Fourier side,
  `BesselPotentialSpace.coeFn_fourier_toLp_smul_of_ae_eq` computes scalar multiples there, and
  `BesselPotentialSpace.tendsto_norm_of_coeFn_fourier_toLp` is dominated convergence there.
* `BesselPotentialSpace.norm_le_of_toDistr_eq_fourierMultiplierCLM`: for `p = 2`, the norm bound
  `‖v‖ ≤ C ‖u‖` when `v ∈ H^r` is the image of `u ∈ H^s` under a Fourier multiplier with symbol
  bounded by `C ⟨ξ⟩ ^ (s - r)`.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap BesselPotentialSpace Convolution

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

namespace BesselPotentialSpace

variable {r s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The `Lᵖ` function `J^s u` of an element `u` of `H^{s,p}(E, G)` depends continuously on it. -/
@[fun_prop]
theorem continuous_toLp : Continuous fun u : H^{s, p}(E, G) ↦ u.toLp :=
  (toLpₗᵢ E G s p).continuous.congr toLpₗᵢ_apply

/-- The underlying tempered distribution of an element of `H^{s,p}(E, G)` depends continuously on
it: it is the Bessel potential of order `-s` of the `Lᵖ` function `toLp u`. -/
theorem continuous_toDistr : Continuous fun u : H^{s, p}(E, G) ↦ u.toDistr := by
  have h := ((besselPotential E G (-s)).comp ((Lp.toTemperedDistributionCLM G volume p).comp
    (toLpₗᵢ E G s p).toContinuousLinearEquiv.toContinuousLinearMap)).continuous
  exact h.congr fun u ↦ by simp

/-- The real action on `H^{s,p}(E, G)` obtained from its complex structure, which is the one
carried by real-linear structures such as products and their submodules, acts on the underlying
tempered distribution. The expression `a • u` instead elaborates to Mathlib's direct real action,
for which `BesselPotentialSpace.toDistr_smul` holds; the two actions agree, but only after
unfolding more than `simp` and `rw` do, so this lemma names the action explicitly. -/
@[simp]
theorem toDistr_real_smul (a : ℝ) (u : H^{s, p}(E, G)) :
    (@HSMul.hSMul ℝ _ _ (@instHSMul _ _ (Module.complexToReal H^{s, p}(E, G)).toSMul) a u).toDistr =
      a • u.toDistr :=
  (rfl)

/-- The real action on `H^{s,p}(E, G)` is the restriction of the complex one. -/
theorem real_smul_eq_coe_smul (a : ℝ) (u : H^{s, p}(E, G)) : a • u = (a : ℂ) • u :=
  -- `a • u` is Mathlib's direct real action, which `rw [← Complex.coe_smul]` does not match (see
  -- `BesselPotentialSpace.toDistr_real_smul`); the term unifies the two actions.
  (Complex.coe_smul a u).symm

/-- **Closed graph criterion.** A real-linear map `L` from a Banach space into `H^{s,p}(E, G)` is
continuous as soon as `x ↦ (L x).toDistr` is continuous into the tempered distributions. -/
theorem continuous_of_continuous_toDistr {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (L : X →ₗ[ℝ] H^{s, p}(E, G))
    (hL : Continuous fun x ↦ (L x).toDistr) : Continuous L := by
  refine L.continuous_of_seq_closed_graph fun u x y hu hy ↦ ext ?_
  exact tendsto_nhds_unique ((continuous_toDistr.tendsto y).comp hy) ((hL.tendsto x).comp hu)

section mapCLM

variable {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℂ G'] [CompleteSpace G']
  {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **Restriction of an operator on tempered distributions to Bessel-potential spaces.** A
continuous linear map `A : 𝓢'(E, G) →L[ℂ] 𝓢'(E, G')` that maps `H^{s,p}(E, G)` into
`H^{r,q}(E, G')` restricts to a bounded operator between these spaces; its continuity is the
closed graph theorem. The exponents `p` and `q` may differ. The restriction keeps the action of
`A` on the underlying tempered distributions (`BesselPotentialSpace.toDistr_mapCLM`). -/
def mapCLM (A : 𝓢'(E, G) →L[ℂ] 𝓢'(E, G'))
    (hA : ∀ u : H^{s, p}(E, G), MemSobolev r q (A u.toDistr)) :
    H^{s, p}(E, G) →L[ℂ] H^{r, q}(E, G') :=
  let L : H^{s, p}(E, G) →ₗ[ℂ] H^{r, q}(E, G') :=
    { toFun u := (hA u).toBesselPotentialSpace
      map_add' u v := ext (by simp)
      map_smul' c u := ext (by simp) }
  { L with
    cont := continuous_of_continuous_toDistr (L.restrictScalars ℝ) <|
      (A.continuous.comp continuous_toDistr).congr fun u ↦ by simp [L] }

/-- `mapCLM A hA` acts on the underlying tempered distributions by `A`. -/
@[simp]
theorem toDistr_mapCLM (A : 𝓢'(E, G) →L[ℂ] 𝓢'(E, G'))
    (hA : ∀ u : H^{s, p}(E, G), MemSobolev r q (A u.toDistr)) (u : H^{s, p}(E, G)) :
    (mapCLM A hA u).toDistr = A u.toDistr :=
  MemSobolev.toBesselPotentialSpace_toDistr _

end mapCLM

/-- The inclusion `H^{s,p}(E, G) ⊆ H^{r,p}(E, G)` of Bessel-potential spaces for `r ≤ s`, as a
continuous linear map: the restriction `BesselPotentialSpace.mapCLM` of the identity of `𝓢'(E, G)`.
It keeps the underlying tempered distribution (`BesselPotentialSpace.toDistr_inclusion`), and it
has operator norm at most `1` for every `p` (`BesselPotentialSpace.norm_inclusion_le`). -/
def inclusion (h : r ≤ s) : H^{s, p}(E, G) →L[ℂ] H^{r, p}(E, G) :=
  mapCLM (.id ℂ _) fun u ↦ u.memSobolev_toDistr.of_le h

@[simp]
theorem toDistr_inclusion (h : r ≤ s) (u : H^{s, p}(E, G)) : (inclusion h u).toDistr = u.toDistr :=
  toDistr_mapCLM _ _ u

/-- The inclusion `H^{s,p} ⊆ H^{r,p}` is injective. -/
theorem inclusion_injective (h : r ≤ s) :
    Function.Injective (inclusion h : H^{s, p}(E, G) → H^{r, p}(E, G)) := fun u v huv ↦
  ext (by simpa using congrArg toDistr huv)

/-- The inclusion of `H^{s,p}` into itself is the identity. -/
@[simp]
theorem inclusion_self (u : H^{s, p}(E, G)) : inclusion le_rfl u = u :=
  ext (by simp)

/-- Inclusions compose: `H^{s,p} ⊆ H^{r,p} ⊆ H^{t,p}` is `H^{s,p} ⊆ H^{t,p}`. -/
@[simp]
theorem inclusion_inclusion {t : ℝ} (h₁ : r ≤ s) (h₂ : t ≤ r) (u : H^{s, p}(E, G)) :
    inclusion h₂ (inclusion h₁ u) = inclusion (h₂.trans h₁) u :=
  ext (by simp)

/-- On Schwartz functions the inclusion `H^{s,p} ⊆ H^{r,p}` is the identity. -/
@[simp]
theorem inclusion_toBesselPotentialSpaceCLM (h : r ≤ s) (u : 𝓢(E, G)) :
    inclusion h (SchwartzMap.toBesselPotentialSpaceCLM s p u) =
      SchwartzMap.toBesselPotentialSpaceCLM r p u :=
  ext (by simp)

/-- The continuous inclusion `H^{s,p}(E, G) ⊆ H^{0,p}(E, G) = Lᵖ(E, G)` for `0 ≤ s`. It sends `u`
to the `Lᵖ` function whose tempered distribution is `u.toDistr`
(`BesselPotentialSpace.toTemperedDistribution_inclusionLp`), unlike `BesselPotentialSpace.toLp`,
which sends `u` to its Bessel potential of order `s`. -/
def inclusionLp (hs : 0 ≤ s) : H^{s, p}(E, G) →L[ℂ] Lp G p (volume : Measure E) :=
  (toLpₗᵢ E G 0 p).toContinuousLinearEquiv.toContinuousLinearMap.comp (inclusion hs)

@[simp]
theorem toTemperedDistribution_inclusionLp (hs : 0 ≤ s) (u : H^{s, p}(E, G)) :
    (inclusionLp hs u : 𝓢'(E, G)) = u.toDistr := by
  simpa [inclusionLp] using besselPotential_neg_toLp_eq (f := inclusion hs u)

/-- On `H^{0,p}` the `Lᵖ` part `toLp` has tempered distribution `u.toDistr`. -/
@[simp]
theorem toTemperedDistribution_toLp_zero (u : H^{0, p}(E, G)) :
    (u.toLp : 𝓢'(E, G)) = u.toDistr := by
  simpa using besselPotential_neg_toLp_eq (f := u)

/-- `inclusionLp hs u` is the `Lᵖ` function whose tempered distribution is `u.toDistr`. -/
theorem inclusionLp_eq_iff (hs : 0 ≤ s) {u : H^{s, p}(E, G)} {f : Lp G p (volume : Measure E)} :
    inclusionLp hs u = f ↔ (f : 𝓢'(E, G)) = u.toDistr := by
  refine ⟨fun h ↦ h ▸ toTemperedDistribution_inclusionLp hs u, fun h ↦ ?_⟩
  refine LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot ?_
  simp [h]

/-- The inclusion `H^{s,p} ⊆ Lᵖ` is injective. -/
theorem inclusionLp_injective (hs : 0 ≤ s) :
    Function.Injective (inclusionLp hs : H^{s, p}(E, G) → Lp G p (volume : Measure E)) :=
  fun u v huv ↦ ext (by rw [← toTemperedDistribution_inclusionLp hs, huv,
    toTemperedDistribution_inclusionLp])

/-- Two elements of `H^{s,p}` whose `Lᵖ` functions agree almost everywhere are equal. -/
theorem ext_of_ae_eq_inclusionLp (hs : 0 ≤ s) {u v : H^{s, p}(E, G)}
    (huv : inclusionLp hs u =ᵐ[volume] inclusionLp hs v) : u = v :=
  inclusionLp_injective hs (Lp.ext huv)

/-- An element of `H^{s,p}`, `0 ≤ s`, whose `Lᵖ` function is almost everywhere a continuous
function `g` vanishes exactly when `g` does. -/
theorem eq_zero_iff_of_inclusionLp_ae_eq (hs : 0 ≤ s) {u : H^{s, p}(E, G)} {g : E → G}
    (hg : Continuous g) (hu : inclusionLp hs u =ᵐ[volume] g) : u = 0 ↔ g = 0 := by
  constructor
  · rintro rfl
    rw [map_zero] at hu
    exact Measure.eq_of_ae_eq (hu.symm.trans (Lp.coeFn_zero _ _ _)) hg continuous_zero
  · rintro rfl
    refine ext_of_ae_eq_inclusionLp hs ?_
    rw [map_zero]
    exact hu.trans (Lp.coeFn_zero _ _ _).symm

/-- Elements of Bessel-potential spaces of nonnegative orders, of possibly different orders and
exponents, have the same tempered distribution exactly when their `Lᵖ` functions agree almost
everywhere. -/
theorem toDistr_eq_toDistr_iff_inclusionLp_ae_eq {t : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hs : 0 ≤ s)
    (ht : 0 ≤ t) {u : H^{s, p}(E, G)} {v : H^{t, q}(E, G)} :
    u.toDistr = v.toDistr ↔ inclusionLp hs u =ᵐ[volume] inclusionLp ht v := by
  rw [← toTemperedDistribution_inclusionLp hs, ← toTemperedDistribution_inclusionLp ht]
  exact Lp.toTemperedDistribution_eq_toTemperedDistribution_iff

/-- The `Lᵖ` part of the inclusion of `u` in `H^{0,p}` is the inclusion of `u` into `Lᵖ`. -/
@[simp]
theorem toLp_inclusion (hs : 0 ≤ s) (u : H^{s, p}(E, G)) :
    (inclusion hs u).toLp = inclusionLp hs u := by
  simp [inclusionLp]

/-- On `H^{0,p}` the inclusion into `Lᵖ` is the `Lᵖ` part `toLp`. -/
@[simp]
theorem inclusionLp_zero (u : H^{0, p}(E, G)) : inclusionLp le_rfl u = u.toLp := by
  rw [← toLp_inclusion, inclusion_self]

/-- The inclusion into `Lᵖ` of an included element is the inclusion of the original element. -/
@[simp]
theorem inclusionLp_inclusion (h : r ≤ s) (hr : 0 ≤ r) (u : H^{s, p}(E, G)) :
    inclusionLp hr (inclusion h u) = inclusionLp (hr.trans h) u := by
  rw [← toLp_inclusion, inclusion_inclusion, toLp_inclusion]

section copy

variable {s' : ℝ} (h : s = s')

/-- Transferring along `s = s'` commutes with `0`. -/
@[simp]
theorem copy_zero : (0 : H^{s, p}(E, G)).copy s' h = 0 :=
  ext (by simp [toDistr_copy _ h])

/-- Transferring along `s = s'` commutes with negation. -/
@[simp]
theorem copy_neg (u : H^{s, p}(E, G)) : (-u).copy s' h = -u.copy s' h :=
  ext (by simp [toDistr_copy _ h])

/-- Transferring along `s = s'` commutes with addition. -/
@[simp]
theorem copy_add (u v : H^{s, p}(E, G)) : (u + v).copy s' h = u.copy s' h + v.copy s' h :=
  ext (by simp [toDistr_copy _ h])

/-- Transferring along `s = s'` commutes with subtraction. -/
@[simp]
theorem copy_sub (u v : H^{s, p}(E, G)) : (u - v).copy s' h = u.copy s' h - v.copy s' h :=
  ext (by simp [toDistr_copy _ h])

/-- Transferring along `s = s'` commutes with complex scalar multiplication. -/
@[simp]
theorem copy_smul (c : ℂ) (u : H^{s, p}(E, G)) : (c • u).copy s' h = c • u.copy s' h :=
  ext (by simp [toDistr_copy _ h])

end copy

/-- The inclusion into `Lᵖ` of `u.copy` is that of `u`. -/
@[simp]
theorem inclusionLp_copy {s' : ℝ} (hs' : 0 ≤ s') (h : s = s') (u : H^{s, p}(E, G)) :
    inclusionLp hs' (u.copy s' h) = inclusionLp (h ▸ hs') u := by
  rw [inclusionLp_eq_iff, toTemperedDistribution_inclusionLp]
  exact (toDistr_copy u h).symm

/-- **Differentiability in `Lᵖ`.** For `0 ≤ r ≤ s`, if a path `w` in `H^{s,p}` has the derivative
`w₀'` in `H^{r,p}`, then it has the derivative `w₀'` in `Lᵖ`. -/
theorem hasDerivWithinAt_inclusionLp (h : r ≤ s) (hr : 0 ≤ r) {w : ℝ → H^{s, p}(E, G)}
    {w₀' : H^{r, p}(E, G)} {I : Set ℝ} {t : ℝ}
    (hd : HasDerivWithinAt (fun τ ↦ inclusion h (w τ)) w₀' I t) :
    HasDerivWithinAt (fun τ ↦ inclusionLp (hr.trans h) (w τ)) (inclusionLp hr w₀') I t := by
  have := ((inclusionLp (E := E) (G := G) (p := p) hr).restrictScalars ℝ).hasFDerivAt
    (x := inclusion h (w t))
  simpa [Function.comp_def] using this.comp_hasDerivWithinAt t hd

/-- On Schwartz functions the inclusion `H^{s,p} ⊆ Lᵖ` is the inclusion of `𝓢` into `Lᵖ`. -/
@[simp]
theorem inclusionLp_toBesselPotentialSpaceCLM (hs : 0 ≤ s) (u : 𝓢(E, G)) :
    inclusionLp hs (SchwartzMap.toBesselPotentialSpaceCLM s p u) = u.toLp p := by
  simp only [inclusionLp, ContinuousLinearMap.comp_apply, inclusion_toBesselPotentialSpaceCLM,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv, toLpₗᵢ_apply]
  exact SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero u

/-- An element of `H^{s,p}(E, G)` is determined by the `Lᵖ` function of its inclusion into
`H^{r,p}(E, G)`. For `r = 0` this is the inclusion into `Lᵖ` (`toLp_inclusion`). -/
theorem toLp_inclusion_injective (h : r ≤ s) :
    Function.Injective fun u : H^{s, p}(E, G) ↦ (inclusion h u).toLp :=
  (injective_toLp E G r p).comp (inclusion_injective h)

/-- The `Lᵖ` function of the inclusion of `u + v` is almost everywhere the sum of those of `u`
and `v`. -/
theorem coeFn_toLp_inclusion_add (h : r ≤ s) (u v : H^{s, p}(E, G)) :
    ⇑(inclusion h (u + v)).toLp =ᵐ[volume] ⇑(inclusion h u).toLp + ⇑(inclusion h v).toLp := by
  rw [map_add, toLp_add]
  exact Lp.coeFn_add _ _

/-- The `Lᵖ` function of the inclusion of `u - v` is almost everywhere the difference of those of
`u` and `v`. -/
theorem coeFn_toLp_inclusion_sub (h : r ≤ s) (u v : H^{s, p}(E, G)) :
    ⇑(inclusion h (u - v)).toLp =ᵐ[volume] ⇑(inclusion h u).toLp - ⇑(inclusion h v).toLp := by
  rw [map_sub, toLp_sub]
  exact Lp.coeFn_sub _ _

/-- The `Lᵖ` function of the inclusion of `-u` is almost everywhere the negative of that of
`u`. -/
theorem coeFn_toLp_inclusion_neg (h : r ≤ s) (u : H^{s, p}(E, G)) :
    ⇑(inclusion h (-u)).toLp =ᵐ[volume] -⇑(inclusion h u).toLp := by
  rw [map_neg, toLp_neg]
  exact Lp.coeFn_neg _

/-- The `Lᵖ` function of the inclusion of `c • u` is almost everywhere `c` times that of `u`. -/
theorem coeFn_toLp_inclusion_smul (h : r ≤ s) (c : ℂ) (u : H^{s, p}(E, G)) :
    ⇑(inclusion h (c • u)).toLp =ᵐ[volume] c • ⇑(inclusion h u).toLp := by
  rw [map_smul, toLp_smul]
  exact Lp.coeFn_smul _ _

/-- If the `Lᵖ` functions of `u` and `v` are almost everywhere `F` and `F'`, then that of `u + v`
is almost everywhere `F + F'`. -/
theorem coeFn_inclusionLp_add_ae_eq (hs : 0 ≤ s) {u v : H^{s, p}(E, G)} {F F' : E → G}
    (hu : ⇑(inclusionLp hs u) =ᵐ[volume] F) (hv : ⇑(inclusionLp hs v) =ᵐ[volume] F') :
    ⇑(inclusionLp hs (u + v)) =ᵐ[volume] fun z ↦ F z + F' z := by
  rw [map_add]
  exact (Lp.coeFn_add _ _).trans (hu.add hv)

/-- If the `Lᵖ` functions of `u` and `v` are almost everywhere `F` and `F'`, then that of `u - v`
is almost everywhere `F - F'`. -/
theorem coeFn_inclusionLp_sub_ae_eq (hs : 0 ≤ s) {u v : H^{s, p}(E, G)} {F F' : E → G}
    (hu : ⇑(inclusionLp hs u) =ᵐ[volume] F) (hv : ⇑(inclusionLp hs v) =ᵐ[volume] F') :
    ⇑(inclusionLp hs (u - v)) =ᵐ[volume] fun z ↦ F z - F' z := by
  rw [map_sub]
  exact (Lp.coeFn_sub _ _).trans (hu.sub hv)

/-- If the `Lᵖ` functions of `u` and `v` agree `volume`-almost everywhere with `A · (f ·)` and
`A · (g ·)` for `f, g ∈ L^{q}(μ; V)`, where `A z : V →+ G` is additive at each point and
`ae volume ≤ ae μ`, then the `Lᵖ` function of `u + v` agrees `volume`-almost everywhere with
`A · ((f + g) ·)`. -/
theorem coeFn_inclusionLp_add_ae_eq_map_add {V : Type*} [NormedAddCommGroup V] {q : ℝ≥0∞}
    {μ : Measure E} (hμ : ae (volume : Measure E) ≤ ae μ) (hs : 0 ≤ s) (A : E → V →+ G)
    {u v : H^{s, p}(E, G)} {f g : Lp V q μ}
    (hu : ⇑(inclusionLp hs u) =ᵐ[volume] fun z ↦ A z (f z))
    (hv : ⇑(inclusionLp hs v) =ᵐ[volume] fun z ↦ A z (g z)) :
    ⇑(inclusionLp hs (u + v)) =ᵐ[volume] fun z ↦ A z ((f + g) z) := by
  filter_upwards [coeFn_inclusionLp_add_ae_eq hs hu hv, (Lp.coeFn_add f g).filter_mono hμ]
    with z hz hfg
  rw [hz, hfg, Pi.add_apply, map_add]

/-- If the `Lᵖ` functions of `u` and `v` agree `volume`-almost everywhere with `A · (f ·)` and
`A · (g ·)` for `f, g ∈ L^{q}(μ; V)`, where `A z : V →+ G` is additive at each point and
`ae volume ≤ ae μ`, then the `Lᵖ` function of `u - v` agrees `volume`-almost everywhere with
`A · ((f - g) ·)`. -/
theorem coeFn_inclusionLp_sub_ae_eq_map_sub {V : Type*} [NormedAddCommGroup V] {q : ℝ≥0∞}
    {μ : Measure E} (hμ : ae (volume : Measure E) ≤ ae μ) (hs : 0 ≤ s) (A : E → V →+ G)
    {u v : H^{s, p}(E, G)} {f g : Lp V q μ}
    (hu : ⇑(inclusionLp hs u) =ᵐ[volume] fun z ↦ A z (f z))
    (hv : ⇑(inclusionLp hs v) =ᵐ[volume] fun z ↦ A z (g z)) :
    ⇑(inclusionLp hs (u - v)) =ᵐ[volume] fun z ↦ A z ((f - g) z) := by
  filter_upwards [coeFn_inclusionLp_sub_ae_eq hs hu hv, (Lp.coeFn_sub f g).filter_mono hμ]
    with z hz hfg
  rw [hz, hfg, Pi.sub_apply, map_sub]

/-- If the `Lᵖ` function of `u` is almost everywhere `F`, then that of `-u` is almost everywhere
`-F`. -/
theorem coeFn_inclusionLp_neg_ae_eq (hs : 0 ≤ s) {u : H^{s, p}(E, G)} {F : E → G}
    (hu : ⇑(inclusionLp hs u) =ᵐ[volume] F) :
    ⇑(inclusionLp hs (-u)) =ᵐ[volume] fun z ↦ -F z := by
  rw [map_neg]
  exact (Lp.coeFn_neg _).trans hu.neg

/-- If the `Lᵖ` function of `u` is almost everywhere `F`, then that of `c • u` is almost everywhere
`c • F`. -/
theorem coeFn_inclusionLp_smul_ae_eq (hs : 0 ≤ s) (c : ℂ) {u : H^{s, p}(E, G)} {F : E → G}
    (hu : ⇑(inclusionLp hs u) =ᵐ[volume] F) :
    ⇑(inclusionLp hs (c • u)) =ᵐ[volume] fun z ↦ c • F z := by
  rw [map_smul]
  exact (Lp.coeFn_smul _ _).trans (hu.const_smul c)

/-- If the `Lᵖ` function of each `u i`, `i ∈ S`, is almost everywhere `F i`, then that of
`∑ i ∈ S, u i` is almost everywhere `∑ i ∈ S, F i`. -/
theorem coeFn_inclusionLp_sum_ae_eq {ι : Type*} (hs : 0 ≤ s) (S : Finset ι)
    {u : ι → H^{s, p}(E, G)} {F : ι → E → G}
    (hu : ∀ i ∈ S, ⇑(inclusionLp hs (u i)) =ᵐ[volume] F i) :
    ⇑(inclusionLp hs (∑ i ∈ S, u i)) =ᵐ[volume] fun z ↦ ∑ i ∈ S, F i z := by
  rw [map_sum]
  filter_upwards [Lp.coeFn_fun_finsetSum S fun i ↦ inclusionLp hs (u i),
    (Filter.eventually_all_finset S).2 hu] with z hz hz'
  rw [hz]
  exact Finset.sum_congr rfl hz'

/-- **Elements of `H^{s,p}`, `s ≥ 0`, are `Lᵖ` functions.** The `Lᵖ` function underlying the
inclusion of `u ∈ H^{s,p}(E, G)` into `H^{0,p}(E, G)` has the tempered distribution `u`. -/
theorem toTemperedDistribution_toLp_inclusion (h : 0 ≤ s) (u : H^{s, p}(E, G)) :
    ((inclusion h u).toLp : 𝓢'(E, G)) = u := by
  simp

/-- For `s ≥ 0`, the `Lᵖ` function `inclusionLp h u` of `u ∈ H^{s,p}(E, G)` lies in `H^{s,p}`. -/
theorem memSobolev_inclusionLp (h : 0 ≤ s) (u : H^{s, p}(E, G)) :
    MemSobolev s p (inclusionLp h u : 𝓢'(E, G)) := by
  rw [toTemperedDistribution_inclusionLp]
  exact u.memSobolev_toDistr

/-- For `s ≥ 0`, the element of `H^{s,p}(E, G)` defined by the `Lᵖ` function `inclusionLp h u` of
`u ∈ H^{s,p}(E, G)` is `u`. -/
theorem toBesselPotentialSpace_memSobolev_inclusionLp (h : 0 ≤ s) (u : H^{s, p}(E, G)) :
    (memSobolev_inclusionLp h u).toBesselPotentialSpace = u :=
  ext (by simp)

/-- For `s ≥ 0`, the `Lᵖ` function of the element of `H^{s,p}(E, G)` defined by an `Lᵖ` function
`g` is `g`. -/
theorem toLp_inclusion_toBesselPotentialSpace (h : 0 ≤ s) {f : 𝓢'(E, G)} (hf : MemSobolev s p f)
    {g : Lp G p (volume : Measure E)} (hg : (g : 𝓢'(E, G)) = f) :
    (inclusion h hf.toBesselPotentialSpace).toLp = g := by
  rw [toLp_inclusion, inclusionLp_eq_iff, hg, MemSobolev.toBesselPotentialSpace_toDistr]

section Contraction

/-- **The Bessel potential `J^{-δ}` is a contraction of `Lᵖ`.** For `δ > 0`, `1 ≤ p ≤ ∞` and
`f ∈ Lᵖ`, the tempered distribution `J^{-δ} f` is the `Lᵖ` function `G_δ ⋆ f`, of norm at most
`‖f‖_p`: the Bessel kernel `G_δ` is nonnegative with mass one. -/
theorem _root_.TemperedDistribution.exists_besselPotential_neg_eq_and_norm_le_norm {δ : ℝ}
    (hδ : 0 < δ) (f : Lp G p (volume : Measure E)) :
    ∃ g : Lp G p (volume : Measure E), besselPotential E G (-δ) (f : 𝓢'(E, G)) = g ∧
      g =ᵐ[volume] (fun y ↦ (TauCeti.besselKernel δ y : ℂ)) ⋆[ContinuousLinearMap.lsmul ℂ ℂ]
        (f : E → G) ∧ ‖g‖ ≤ ‖f‖ := by
  set K : E → ℂ := fun y ↦ (TauCeti.besselKernel δ y : ℂ)
  have hK : Integrable K := (TauCeti.integrable_besselKernel hδ).ofReal
  have hK₁ : eLpNorm K 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm hK.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hK]
    simp_rw [K, Complex.norm_real, Real.norm_of_nonneg (TauCeti.besselKernel_nonneg hδ _)]
    rw [TauCeti.integral_besselKernel hδ, ENNReal.ofReal_one]
  have hL : ‖ContinuousLinearMap.lsmul ℂ ℂ (E := G)‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 ContinuousLinearMap.opNorm_lsmul_le
  have hbound : eLpNorm (K ⋆[ContinuousLinearMap.lsmul ℂ ℂ] (f : E → G)) p volume ≤
      eLpNorm f p volume :=
    calc eLpNorm (K ⋆[ContinuousLinearMap.lsmul ℂ ℂ] (f : E → G)) p volume
        ≤ ‖ContinuousLinearMap.lsmul ℂ ℂ (E := G)‖ₑ * eLpNorm K 1 volume * eLpNorm f p volume :=
          eLpNorm_convolution_le_of_inv_add_inv_eq _ le_rfl Fact.out (by rw [inv_one])
            hK.aestronglyMeasurable (Lp.aestronglyMeasurable f)
      _ ≤ eLpNorm f p volume := by
          rw [hK₁, mul_one]
          exact mul_le_of_le_one_left zero_le hL
  have hsymbol : besselPotential E G (-δ) =
      fourierMultiplierCLM G (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-δ / 2) : ℝ) : ℂ)) := by
    rw [besselPotential]
  obtain ⟨g, hg, hgK, hgf⟩ := exists_fourierMultiplierCLM_toTemperedDistribution_eq_of_eLpNorm_le
    hK (by fun_prop) (funext (TauCeti.fourier_besselKernel hδ)) f (Lp.eLpNorm_lt_top f).ne hbound
  refine ⟨g, by rw [hsymbol]; exact hg, hgK, ?_⟩
  rwa [← Lp.norm_def] at hgf

/-- For `r ≤ s`, the `Lᵖ` function `J^r u` of the inclusion of `u ∈ H^{s,p}` in `H^{r,p}` is
`J^{-(s - r)}` applied to the `Lᵖ` function `J^s u` of `u`, as tempered distributions. -/
theorem toTemperedDistribution_toLp_inclusion_eq_besselPotential (h : r ≤ s)
    (u : H^{s, p}(E, G)) :
    ((inclusion h u).toLp : 𝓢'(E, G)) = besselPotential E G (-(s - r)) (u.toLp : 𝓢'(E, G)) := by
  rw [← (inclusion h u).bessel_toDistr_eq_toLp, toDistr_inclusion,
    ← u.besselPotential_neg_toLp_eq, besselPotential_besselPotential_apply,
    show -s + r = -(s - r) by ring]

/-- For `r < s`, the `Lᵖ` function of the inclusion of `u ∈ H^{s,p}` in `H^{r,p}` is the `Lᵖ`
function `g` representing `J^{-(s - r)}` applied to that of `u`. -/
private theorem toLp_inclusion_eq (h : r < s) (u : H^{s, p}(E, G))
    {g : Lp G p (volume : Measure E)}
    (hg : besselPotential E G (-(s - r)) (u.toLp : 𝓢'(E, G)) = g) :
    (inclusion h.le u).toLp = g :=
  Lp.toTemperedDistribution_injective <| by
    -- `simp only` beta-reduces the injectivity goal to an equation of tempered distributions.
    simp only
    rw [toTemperedDistribution_toLp_inclusion_eq_besselPotential, hg]

/-- **The inclusion is convolution with the Bessel kernel.** For `r < s` and `u ∈ H^{s,p}`, the
`Lᵖ` function `J^r u` of the inclusion of `u` in `H^{r,p}` is `G_{s - r} ⋆ J^s u`. -/
theorem coeFn_toLp_inclusion_ae_eq_convolution (h : r < s) (u : H^{s, p}(E, G)) :
    ⇑(inclusion h.le u).toLp =ᵐ[volume]
      (fun y ↦ (TauCeti.besselKernel (s - r) y : ℂ)) ⋆[ContinuousLinearMap.lsmul ℂ ℂ]
        (u.toLp : E → G) := by
  obtain ⟨g, hg, hgK, -⟩ := exists_besselPotential_neg_eq_and_norm_le_norm (sub_pos.2 h) u.toLp
  rw [toLp_inclusion_eq h u hg]
  exact hgK

/-- **The inclusion `H^{s,p} ⊆ H^{r,p}`, `r ≤ s`, does not increase norms**, for every exponent
`1 ≤ p ≤ ∞`. -/
theorem norm_inclusion_apply_le (h : r ≤ s) (u : H^{s, p}(E, G)) : ‖inclusion h u‖ ≤ ‖u‖ := by
  rcases h.eq_or_lt with rfl | hlt
  · rw [inclusion_self]
  obtain ⟨g, hg, -, hgu⟩ := exists_besselPotential_neg_eq_and_norm_le_norm (sub_pos.2 hlt) u.toLp
  rw [← norm_toLp_eq, toLp_inclusion_eq hlt u hg, ← norm_toLp_eq u]
  exact hgu

/-- The inclusion `H^{s,p} ⊆ H^{r,p}`, `r ≤ s`, has operator norm at most `1`. -/
theorem norm_inclusion_le (h : r ≤ s) :
    ‖(inclusion h : H^{s, p}(E, G) →L[ℂ] H^{r, p}(E, G))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using norm_inclusion_apply_le h u

/-- The inclusion `H^{s,p} ⊆ Lᵖ`, `0 ≤ s`, does not increase norms. -/
theorem norm_inclusionLp_apply_le (hs : 0 ≤ s) (u : H^{s, p}(E, G)) :
    ‖inclusionLp hs u‖ ≤ ‖u‖ := by
  rw [← toLp_inclusion, norm_toLp_eq]
  exact norm_inclusion_apply_le hs u

/-- The inclusion `H^{s,p} ⊆ Lᵖ`, `0 ≤ s`, has operator norm at most `1`. -/
theorem norm_inclusionLp_le (hs : 0 ≤ s) :
    ‖(inclusionLp hs : H^{s, p}(E, G) →L[ℂ] Lp G p (volume : Measure E))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using norm_inclusionLp_apply_le hs u

/-- A finite family `u` of elements of `H^{s,p}(E, G)` with `Lᵖ` functions `g` (for `0 ≤ r ≤ s`)
also serves, through the inclusion, at the lower order `r`: the included family has the same `Lᵖ`
functions and no larger norm. -/
theorem norm_inclusion_le_and_ae_eq {ι : Type*} [Fintype ι] (h : r ≤ s) (hr : 0 ≤ r)
    {u : ι → H^{s, p}(E, G)} {g : ι → E → G}
    (hu : ∀ a, ⇑(inclusionLp (hr.trans h) (u a)) =ᵐ[volume] g a) :
    ‖fun a ↦ inclusion h (u a)‖ ≤ ‖u‖ ∧
      ∀ a, ⇑(inclusionLp hr (inclusion h (u a))) =ᵐ[volume] g a :=
  ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun a ↦
      (norm_inclusion_apply_le h _).trans (norm_le_pi_norm u a),
    fun a ↦ by rw [inclusionLp_inclusion]; exact hu a⟩

/-- An element of `H^{r,p}` with the tempered distribution of `u ∈ H^{s,p}`, `r ≤ s`, is the image
of `u` under the inclusion, so its norm is at most `‖u‖`. -/
theorem norm_le_of_toDistr_eq (h : r ≤ s) {u : H^{s, p}(E, G)} {v : H^{r, p}(E, G)}
    (huv : u.toDistr = v.toDistr) : ‖v‖ ≤ ‖u‖ := by
  obtain rfl : v = inclusion h u := ext (by rw [toDistr_inclusion, huv])
  exact norm_inclusion_apply_le h u

/-- **A lower bound for the `L¹` norm of `J^{-δ} f`.** For `r ≤ s` and `f ∈ L¹`, the inclusion in
`H^{r,1}` of the element of `H^{s,1}` defined by `f` (`BesselPotentialSpace.ofLp`) has norm at
least `‖∫ f‖`. This holds because that inclusion is the function `J^{-(s - r)} f = G_{s - r} ⋆ f`,
which has the same integral as `f`. -/
theorem norm_integral_le_norm_inclusion_ofLp (h : r ≤ s) (f : Lp G 1 (volume : Measure E)) :
    ‖∫ x, f x‖ ≤ ‖inclusion h (ofLp s f)‖ := by
  rcases h.eq_or_lt with rfl | hlt
  · rw [inclusion_self, ← norm_toLp_eq, toLp_ofLp, ← L1.integral_eq_integral]
    exact L1.norm_integral_le f
  set g := (inclusion h (ofLp s f)).toLp
  have hK : Integrable fun y : E ↦ (TauCeti.besselKernel (s - r) y : ℂ) :=
    (TauCeti.integrable_besselKernel (sub_pos.2 hlt)).ofReal
  have hint : ∫ x, g x = ∫ x, f x := by
    rw [integral_congr_ae (coeFn_toLp_inclusion_ae_eq_convolution hlt (ofLp s f)), toLp_ofLp,
      integral_convolution (ContinuousLinearMap.lsmul ℂ ℂ) hK (L1.integrable_coeFn f),
      integral_complex_ofReal, TauCeti.integral_besselKernel (sub_pos.2 hlt),
      ContinuousLinearMap.lsmul_apply, Complex.ofReal_one, one_smul]
  rw [← hint, ← norm_toLp_eq, ← L1.integral_eq_integral]
  exact L1.norm_integral_le g

/-- **The two norms of the element of `H^{s,1}` defined by `f` agree when `‖∫ f‖ = ‖f‖₁`**, for
instance when `f` is nonnegative: for `r ≤ s`, its inclusion in `H^{r,1}` also has norm `‖f‖₁`. -/
theorem norm_inclusion_ofLp_of_norm_integral_eq (h : r ≤ s) {f : Lp G 1 (volume : Measure E)}
    (hf : ‖∫ x, f x‖ = ‖f‖) : ‖inclusion h (ofLp s f)‖ = ‖f‖ := by
  refine le_antisymm ?_ (hf ▸ norm_integral_le_norm_inclusion_ofLp h f)
  calc ‖inclusion h (ofLp s f)‖ ≤ ‖ofLp s f‖ := norm_inclusion_apply_le h _
    _ = ‖f‖ := by rw [← norm_toLp_eq, toLp_ofLp]

end Contraction

section Hilbert

/-- **The inclusion on the Fourier side.** For `r ≤ s` and `u ∈ H^s`, the `L²` Fourier transform
of the `L²` part of `u`, viewed in `H^r`, is `⟨ξ⟩ ^ (r - s)` times that of `u`. -/
theorem coeFn_fourier_toLp_inclusion (h : r ≤ s) (u : H^{s}(E, F)) :
    ⇑(𝓕 (inclusion h u).toLp : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) : ℝ) : ℂ) • 𝓕 u.toLp ξ :=
  fourier_toLp_ae_eq_of_toDistr_eq (toDistr_inclusion h u).symm

/-- **Scalar multiples on the Fourier side.** If the weighted Fourier transform of `v ∈ Hʳ` is
`m ξ` times that of `u ∈ Hˢ`, then that of `a • v` is `a * m ξ` times that of `u`. -/
theorem coeFn_fourier_toLp_smul_of_ae_eq {a : ℂ} {m : E → ℂ} {u : H^{s}(E, F)}
    {v : H^{r}(E, F)}
    (h : ⇑(𝓕 v.toLp : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ m ξ • (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ) :
    ⇑(𝓕 (a • v).toLp : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ (a * m ξ) • (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ := by
  filter_upwards [Lp.coeFn_smul a (𝓕 v.toLp : Lp F 2 (volume : Measure E)), h] with ξ h₁ h₂
  rw [toLp_smul, fourier_smul, h₁, Pi.smul_apply, h₂, smul_smul]

/-- Two elements of `Hˢ` whose weighted Fourier transforms agree almost everywhere are equal. -/
theorem ext_of_fourier_toLp_ae_eq {u v : H^{s}(E, F)}
    (h : ⇑(𝓕 u.toLp : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      ⇑(𝓕 v.toLp : Lp F 2 (volume : Measure E))) : u = v :=
  injective_toLp E F s 2 ((Lp.fourierTransformₗᵢ E F).injective (Lp.ext h))

/-- **Norms on the Fourier side.** If the weighted Fourier transform of `v ∈ Hʳ` is pointwise at
most `C` times that of `u ∈ Hˢ`, then `‖v‖ ≤ C ‖u‖`. -/
theorem norm_le_of_fourier_toLp {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    [CompleteSpace F'] {u : H^{s}(E, F)} {v : H^{r}(E, F')} {C : ℝ}
    (h : ∀ᵐ ξ, ‖(𝓕 v.toLp : Lp F' 2 (volume : Measure E)) ξ‖ ≤
      C * ‖(𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ‖) :
    ‖v‖ ≤ C * ‖u‖ := by
  rw [← norm_toLp_eq, ← norm_toLp_eq u, ← Lp.norm_fourier_eq, ← Lp.norm_fourier_eq u.toLp]
  exact Lp.norm_le_mul_norm_of_ae_le_mul h

open Filter Topology in
/-- **Dominated convergence on the Fourier side.** If the weighted Fourier transforms of
`v i ∈ Hʳ` are eventually `n i ξ` times that of `u ∈ Hˢ`, where the symbols `n i` are eventually
bounded by a constant and tend to `0` at almost every frequency, then `‖v i‖ → 0`. -/
theorem tendsto_norm_of_coeFn_fourier_toLp {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {n : ι → E → ℂ} {B : ℝ} (hB : ∀ᶠ i in l, ∀ᵐ ξ, ‖n i ξ‖ ≤ B)
    (hlim : ∀ᵐ ξ, Tendsto (fun i ↦ n i ξ) l (𝓝 0))
    {u : H^{s}(E, F)} {v : ι → H^{r}(E, F)}
    (hv : ∀ᶠ i in l, ⇑(𝓕 (v i).toLp : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ n i ξ • (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ) :
    Tendsto (fun i ↦ ‖v i‖) l (𝓝 0) := by
  set G : Lp F 2 (volume : Measure E) := 𝓕 u.toLp
  have h := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (g := 0) ENNReal.ofNat_ne_top
    (f := fun i ξ ↦ n i ξ • G ξ)
    (hv.mono fun i hi ↦ (Lp.aestronglyMeasurable _).congr hi) (Lp.memLp G) (C := B.toNNReal)
    (hB.mono fun i hi ↦ hi.mono fun ξ hξ ↦ by
      rw [Pi.zero_apply, sub_zero, eNorm_smul]
      gcongr
      exact (ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal hξ))
    (hlim.mono fun ξ hξ ↦ by simpa using hξ.smul_const (G ξ))
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at h'
  refine h'.congr' ?_
  filter_upwards [hv] with i hi
  rw [Function.comp_apply, sub_zero, ← eLpNorm_congr_ae hi, ← Lp.norm_def, Lp.norm_fourier_eq,
    norm_toLp_eq]

/-- **Equal distributions from the Fourier side.** If the weighted Fourier transforms of `u ∈ Hˢ`
and `v ∈ Hᵗ` are related by the weight `⟨ξ⟩ ^ (t - s)`, then `u` and `v` are the same tempered
distribution. This is the converse of `BesselPotentialSpace.fourier_toLp_ae_eq_of_toDistr_eq`. -/
theorem toDistr_eq_of_fourier_toLp_ae_eq {t : ℝ} {u : H^{s}(E, F)} {v : H^{t}(E, F)}
    (h : ⇑(𝓕 v.toLp : Lp F 2 (volume : Measure E)) =ᵐ[volume] fun ξ ↦
      (((1 + ‖ξ‖ ^ 2) ^ ((t - s) / 2) : ℝ) : ℂ) • (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ) :
    u.toDistr = v.toDistr := by
  have huv : inclusion (min_le_left s t) u = inclusion (min_le_right s t) v := by
    refine ext_of_fourier_toLp_ae_eq ?_
    filter_upwards [coeFn_fourier_toLp_inclusion (min_le_left s t) u,
      coeFn_fourier_toLp_inclusion (min_le_right s t) v, h] with ξ h₁ h₂ h₃
    rw [h₁, h₂, h₃, smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
      show (min s t - t) / 2 + (t - s) / 2 = (min s t - s) / 2 by ring]
  rw [← toDistr_inclusion (min_le_left s t) u, huv, toDistr_inclusion]

/-- **Fourier multipliers between the Hilbert Bessel-potential spaces.** Let `g` be a symbol of
temperate growth with `‖g ξ‖ ⟨ξ⟩ ^ r ≤ C ⟨ξ⟩ ^ s` for every frequency `ξ`, where
`⟨ξ⟩ = (1 + ‖ξ‖ ^ 2) ^ (1 / 2)`. If `v ∈ H^r` is the image of `u ∈ H^s` under the Fourier
multiplier with symbol `g`, then `‖v‖ ≤ C ‖u‖`. -/
theorem norm_le_of_toDistr_eq_fourierMultiplierCLM {g : E → ℂ} (hg : g.HasTemperateGrowth)
    {C : ℝ} (hC : ∀ ξ : E, ‖g ξ‖ * (1 + ‖ξ‖ ^ 2) ^ (r / 2) ≤ C * (1 + ‖ξ‖ ^ 2) ^ (s / 2))
    {u : H^{s}(E, F)} {v : H^{r}(E, F)}
    (huv : v.toDistr = fourierMultiplierCLM F g u.toDistr) : ‖v‖ ≤ C * ‖u‖ := by
  -- The weighted Fourier transform of `v` is `w • 𝓕 u.toLp`, with `w = g ⟨ξ⟩ ^ (r - s)`.
  set w : E → ℂ := fun ξ ↦ g ξ * (((1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) : ℝ) : ℂ)
  have hw : w.HasTemperateGrowth := by fun_prop
  have hw_le (ξ : E) : ‖w ξ‖ ≤ C := by
    have hpos : 0 < (1 + ‖ξ‖ ^ 2) ^ (s / 2) := by positivity
    have hsplit : (1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) =
        (1 + ‖ξ‖ ^ 2) ^ (r / 2) / (1 + ‖ξ‖ ^ 2) ^ (s / 2) := by
      rw [eq_div_iff hpos.ne', ← TauCeti.one_add_norm_sq_rpow_add, sub_add_cancel]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hsplit, ← mul_div_assoc,
      div_le_iff₀ hpos]
    exact hC ξ
  set G₀ : Lp F 2 (volume : Measure E) := 𝓕 u.toLp
  have hG₀ : smulLeftCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 u.toDistr) =
      G₀ :=
    (toTemperedDistribution_fourier_toLp u).symm
  have hmem : MemLp (fun x ↦ w x • G₀ x) 2 (volume : Measure E) :=
    (Lp.memLp G₀).of_le_mul ((hw.1.continuous.aestronglyMeasurable).smul
      (Lp.aestronglyMeasurable G₀)) (.of_forall fun x ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hw_le x) (norm_nonneg _))
  have hweight : g * (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) =
      (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) * w := by
    ext x
    simp only [w, Pi.mul_apply]
    rw [mul_left_comm, ← Complex.ofReal_mul, ← TauCeti.one_add_norm_sq_rpow_add]
    congr 3
    ring
  have hs : (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
    TauCeti.hasTemperateGrowth_ofReal_one_add_norm_sq_rpow _
  have hfourier : smulLeftCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (r / 2) : ℝ) : ℂ))
      (𝓕 v.toDistr) = hmem.toLp := by
    rw [huv, fourierMultiplierCLM_apply, fourier_fourierInv_eq,
      smulLeftCLM_smulLeftCLM_apply hg (by fun_prop), hweight,
      ← smulLeftCLM_smulLeftCLM_apply hs hw, hG₀]
    ext φ
    rw [Lp.smulLeftCLM_toTemperedDistribution_apply hw, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ by simp only [hx])
  rw [norm_eq_of_smulLeftCLM_fourier_eq hfourier, ← norm_fourier_toLp_eq u]
  exact Lp.norm_le_mul_norm_of_ae_le_mul (hmem.coeFn_toLp.mono fun x hx ↦ by
    rw [hx, norm_smul]
    exact mul_le_mul_of_nonneg_right (hw_le x) (norm_nonneg _))

end Hilbert

end BesselPotentialSpace
