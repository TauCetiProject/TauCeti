/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.LocalRegularity
public import TauCeti.Analysis.Distribution.MicrolocalRegularity
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.ChangeOfVariables
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Little
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Local
import TauCeti.Analysis.Distribution.ChangeOfVariables.Tempered
import TauCeti.Analysis.Distribution.OfFun
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.Schwartz
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft

/-!
# Local little Besov regularity of distributions

The little Besov space `b^s_{p,∞}` is the closure of the Schwartz functions in the Besov space
`B^s_{p,∞}` (`TemperedDistribution.MemLittleBesov`); for `p < ∞` it consists of the elements of
`B^s_{p,∞}` whose weighted Littlewood–Paley blocks `2^{js} ‖Δⱼ u‖_p` tend to zero. This file makes
membership in it a local notion, as `Distribution.IsLocallyMemBesovAt` does for `B^s_{p,q}`, so
that it can be read chart by chart on manifolds.

* **Pullback.** The pullback `Φ^*` along a bijection `Φ` of `E` with bounded derivatives preserves
  `b^s_{p,∞}` (`TemperedDistribution.MemLittleBesov.compCLM`): it is bounded on `B^s_{p,∞}` and
  sends Schwartz functions to Schwartz functions, hence preserves their closure.
* **Local regularity.** A complex distribution `T` on an open set `Ω ⊆ E` is **`b^s_{p,∞}` near
  `x`** (`Distribution.IsLocallyMemLittleBesovAt`) when `x` has a neighbourhood `U ⊆ Ω` such that
  `ψ T ∈ b^s_{p,∞}` for every test function `ψ` supported in `U`. It does not depend on the bump
  function, it can be tested with a single cutoff not vanishing at `x`
  (`Distribution.isLocallyMemLittleBesovAt_iff_exists_ne_zero_memLittleBesov_cutoffTempered`), and
  regularity near every point of the support of `χ` gives `χ T ∈ b^s_{p,∞}`
  (`Distribution.memLittleBesov_cutoffTempered_of_forall_isLocallyMemLittleBesovAt`). For
  `1 < p ≤ ∞` every cut-off distribution `χ T` lies in some `b^s_{p,∞}`
  (`Distribution.exists_memLittleBesov_cutoffTempered`).
* **Smooth points and conjugation.** Every distribution is `b^s_{p,∞}` near every point outside
  its singular support, where its cut-offs are Schwartz functions
  (`Distribution.isLocallyMemLittleBesovAt_of_notMem_singularSupport`). Its complex conjugate
  is `b^s_{p,∞}` near the same points (`Distribution.isLocallyMemLittleBesovAt_conj_iff`), and so
  is its real part (`Distribution.IsLocallyMemLittleBesovAt.re`).
* **Invariance.** Being `b^s_{p,∞}` near a point is an invariant notion of local regularity
  (`Distribution.isInvariantLocalRegularity_isLocallyMemLittleBesovAt`): it is preserved by smooth
  multiples, restriction and pullback along smooth changes of variables
  (`Distribution.isLocallyMemLittleBesovAt_compCLMOfOpenPartialHomeomorph_iff`). Read as a notion
  of microlocal regularity which does not depend on the covector, it is invariant as well
  (`Distribution.isInvariantMicrolocalRegularity_isLocallyMemLittleBesovAt`), so it transfers to
  distributional sections of vector bundles over manifolds.

Local `b^s_{p,∞}` regularity implies local `B^s_{p,∞}` regularity
(`Distribution.IsLocallyMemLittleBesovAt.isLocallyMemBesovAt`), and for `p < ∞` it follows from
local `B^s_{p,q}` regularity with `q < ∞`
(`Distribution.IsLocallyMemBesovAt.isLocallyMemLittleBesovAt_of_ne_top`). For a regular
distribution it does not depend on the add Haar measure defining it
(`Distribution.isLocallyMemLittleBesovAt_ofFun_iff_volume`).

## References

* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, §2.4.7 (localization of Besov
  spaces), §2.10.2 (diffeomorphisms preserve the Besov spaces) and §3.2.2 (Besov spaces on
  manifolds, defined chart by chart).
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, §2.7 (the closure of the Schwartz functions in `B^s_{p,∞}`).
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace TemperedDistribution
open scoped ENNReal Topology SchwartzMap Distributions ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TemperedDistribution

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {φ : ContDiffBump (0 : E)} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Pullback of little Besov distributions.** If `u ∈ b^s_{p,∞}` and `Φ` is a bijection such
that `Φ` and `Φ⁻¹` have temperate growth, with bounded derivatives of `Φ` of orders `1` to
`⌊|s|⌋₊ + 1` and of `Φ⁻¹` of orders `1` to `⌊|s|⌋₊ + 2`, then `Φ^* u ∈ b^s_{p,∞}`. -/
theorem MemLittleBesov.compCLM {u : 𝓢'(E, F)} (hu : u.MemLittleBesov φ s p) {Φ : E ≃ E}
    (hΦ : (Φ : E → E).HasTemperateGrowth) (hΨ : (Φ.symm : E → E).HasTemperateGrowth)
    (hΦb : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 1 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ C)
    (hΨb : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ C) :
    (compCLM F Φ hΦ hΨ u).MemLittleBesov φ s p := by
  have hv := hu.memBesov.toBesovSpace_mem_littleBesov_iff.2 hu
  -- The bounded pullback on `B^s_{p,∞}` sends the Schwartz function `f` to `f ∘ Φ`.
  have hw := TauCeti.BesovSpace.map_mem_littleBesov_of_toBesovSpaceCLM
    (TauCeti.BesovSpace.compCLM F φ s p ∞ Φ hΦ hΨ hΦb hΨb) (fun f ↦ ?_) hv
  · rwa [← TauCeti.BesovSpace.memLittleBesov_toDistr_iff, TauCeti.BesovSpace.toDistr_compCLM,
      MemBesov.toDistr_toBesovSpace] at hw
  rw [← TauCeti.BesovSpace.memLittleBesov_toDistr_iff, TauCeti.BesovSpace.toDistr_compCLM,
    SchwartzMap.toDistr_toBesovSpaceCLM]
  exact (compCLM_toTemperedDistributionCLM volume hΦ hΨ f).symm ▸
    SchwartzMap.memLittleBesov φ s p _

/-- **Pullback invariance of `MemLittleBesov`.** If `Φ` and `Φ⁻¹` have temperate growth and
bounded derivatives of orders `1` to `⌊|s|⌋₊ + 2`, a tempered distribution `u` lies in
`b^s_{p,∞}` if and only if its pullback `Φ^* u` does. -/
theorem memLittleBesov_compCLM_iff {u : 𝓢'(E, F)} {Φ : E ≃ E}
    (hΦ : (Φ : E → E).HasTemperateGrowth) (hΨ : (Φ.symm : E → E).HasTemperateGrowth)
    (hΦb : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ x‖ ≤ C)
    (hΨb : ∀ n, 1 ≤ n → n ≤ ⌊|s|⌋₊ + 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ n Φ.symm x‖ ≤ C) :
    (compCLM F Φ hΦ hΨ u).MemLittleBesov φ s p ↔ u.MemLittleBesov φ s p := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.compCLM hΦ hΨ (fun n h₁ h₂ ↦ hΦb n h₁ (by omega)) hΨb⟩
  simpa only [compCLM_symm_compCLM hΦ hΨ hΦ] using
    h.compCLM hΨ hΦ (fun n h₁ h₂ ↦ hΨb n h₁ (by omega)) hΦb

/-- Multiplying a tempered distribution in `b^s_{p,∞}` by a test function keeps it in
`b^s_{p,∞}`. -/
theorem MemLittleBesov.smulLeftCLM_testFunction {Ω : Opens E} {u : 𝓢'(E, F)}
    (hu : u.MemLittleBesov φ s p) (ψ : 𝓓(Ω, ℂ)) :
    (TemperedDistribution.smulLeftCLM F (ψ : E → ℂ) u).MemLittleBesov φ s p := by
  simpa [TestFunction.coe_toSchwartzMapCLM] using
    hu.smulLeftCLM (g := TestFunction.toSchwartzMapCLM ℂ ψ)
      fun k _ ↦ ⟨_, SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ _ k⟩

end TemperedDistribution

namespace Distribution

variable {Ω : Opens E} (φ : ContDiffBump (0 : E)) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A complex distribution `T` on `Ω` is **`b^s_{p,∞}` near `x`**, for the little Besov space
built from the Littlewood–Paley partition of `φ`, if `x` has a neighbourhood `U ⊆ Ω` such that the
cut-off distribution `ψ T` lies in `b^s_{p,∞}` for every test function `ψ` supported in `U`. -/
def IsLocallyMemLittleBesovAt (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : 𝓓'(Ω, ℂ)) (x : E) : Prop :=
  ∃ U ∈ 𝓝 x, U ⊆ Ω ∧ ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → (T.cutoffTempered ψ).MemLittleBesov φ s p

variable {φ} {s : ℝ} {T : 𝓓'(Ω, ℂ)} {x : E}

/-- Unfolds `IsLocallyMemLittleBesovAt` into its neighbourhood and the regularity of the cut-off
distributions. -/
theorem isLocallyMemLittleBesovAt_iff : T.IsLocallyMemLittleBesovAt φ s p x ↔ ∃ U ∈ 𝓝 x,
    U ⊆ Ω ∧ ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → (T.cutoffTempered ψ).MemLittleBesov φ s p :=
  Iff.rfl

/-- A distribution can only be `b^s_{p,∞}` near points of its domain. -/
theorem IsLocallyMemLittleBesovAt.mem (h : T.IsLocallyMemLittleBesovAt φ s p x) : x ∈ Ω :=
  let ⟨_, hU, hUΩ, _⟩ := h
  hUΩ (mem_of_mem_nhds hU)

/-- **Monotonicity.** Being `b^s_{p,∞}` near a point implies being `b^{s'}_{p,∞}` there for
`s' ≤ s`. -/
theorem IsLocallyMemLittleBesovAt.mono (h : T.IsLocallyMemLittleBesovAt φ s p x) {s' : ℝ}
    (hs : s' ≤ s) : T.IsLocallyMemLittleBesovAt φ s' p x :=
  exists_mem_nhds_forall_cutoffTempered_mono h fun _ hu ↦ hu.mono hs

/-- **Independence of the bump function.** A distribution `b^s_{p,∞}` near `x` for the
Littlewood–Paley partition of `φ` is `b^s_{p,∞}` near `x` for that of any other bump function. -/
theorem IsLocallyMemLittleBesovAt.of_bump (h : T.IsLocallyMemLittleBesovAt φ s p x)
    (φ' : ContDiffBump (0 : E)) : T.IsLocallyMemLittleBesovAt φ' s p x :=
  exists_mem_nhds_forall_cutoffTempered_mono h fun _ hu ↦ hu.of_bump φ'

/-- A distribution `b^s_{p,∞}` near `x` is `B^s_{p,∞}` near `x`. -/
theorem IsLocallyMemLittleBesovAt.isLocallyMemBesovAt (h : T.IsLocallyMemLittleBesovAt φ s p x) :
    T.IsLocallyMemBesovAt φ s p ∞ x :=
  isLocallyMemBesovAt_iff.2 <| exists_mem_nhds_forall_cutoffTempered_mono h fun _ hu ↦ hu.memBesov

/-- For `p < ∞`, a distribution `B^s_{p,q}` near `x` with `q < ∞` is `b^s_{p,∞}` near `x`. -/
theorem IsLocallyMemBesovAt.isLocallyMemLittleBesovAt_of_ne_top {q : ℝ≥0∞}
    (h : T.IsLocallyMemBesovAt φ s p q x) (hp : p ≠ (∞ : ℝ≥0∞)) (hq : q ≠ (∞ : ℝ≥0∞)) :
    T.IsLocallyMemLittleBesovAt φ s p x :=
  exists_mem_nhds_forall_cutoffTempered_mono (isLocallyMemBesovAt_iff.1 h) fun _ hu ↦
    hu.memLittleBesov_of_ne_top hp hq

variable (φ) in
/-- The set of points near which a distribution is `b^s_{p,∞}` is open. -/
theorem isOpen_setOf_isLocallyMemLittleBesovAt (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : 𝓓'(Ω, ℂ)) : IsOpen {x : E | T.IsLocallyMemLittleBesovAt φ s p x} :=
  isOpen_setOf_exists_mem_nhds_forall_cutoffTempered _ T

/-- The zero distribution is `b^s_{p,∞}` near every point of its domain. -/
@[simp]
theorem isLocallyMemLittleBesovAt_zero_iff :
    (0 : 𝓓'(Ω, ℂ)).IsLocallyMemLittleBesovAt φ s p x ↔ x ∈ Ω :=
  ⟨IsLocallyMemLittleBesovAt.mem, exists_mem_nhds_forall_cutoffTempered_zero
    (P := (·.MemLittleBesov φ s p)) MemLittleBesov.zero⟩

/-- A scalar multiple of a distribution `b^s_{p,∞}` near `x` is `b^s_{p,∞}` near `x`. -/
theorem IsLocallyMemLittleBesovAt.smul (h : T.IsLocallyMemLittleBesovAt φ s p x) (c : ℂ) :
    (c • T).IsLocallyMemLittleBesovAt φ s p x :=
  exists_mem_nhds_forall_cutoffTempered_smul (P := (·.MemLittleBesov φ s p))
    (fun c _ hu ↦ hu.smul c) h c

/-- A nonzero scalar multiple of `T` is `b^s_{p,∞}` near `x` exactly when `T` is. -/
theorem isLocallyMemLittleBesovAt_smul_iff {c : ℂ} (hc : c ≠ 0) :
    (c • T).IsLocallyMemLittleBesovAt φ s p x ↔ T.IsLocallyMemLittleBesovAt φ s p x :=
  ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hc] using h.smul c⁻¹, fun h ↦ h.smul c⟩

/-- The negative of `T` is `b^s_{p,∞}` near `x` exactly when `T` is. -/
@[simp]
theorem isLocallyMemLittleBesovAt_neg_iff :
    (-T).IsLocallyMemLittleBesovAt φ s p x ↔ T.IsLocallyMemLittleBesovAt φ s p x := by
  rw [← neg_one_smul ℂ T, isLocallyMemLittleBesovAt_smul_iff (neg_ne_zero.2 one_ne_zero)]

/-- Local `b^s_{p,∞}` regularity of a regular distribution does not depend on the add Haar measure
defining it. -/
theorem isLocallyMemLittleBesovAt_ofFun_iff_volume (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℂ} :
    (ofFun Ω f μ ⊤).IsLocallyMemLittleBesovAt φ s p x ↔
      (ofFun Ω f volume ⊤).IsLocallyMemLittleBesovAt φ s p x := by
  rw [ofFun_addHaar_eq_smul f μ volume, ← Complex.coe_smul]
  exact isLocallyMemLittleBesovAt_smul_iff <| Complex.ofReal_ne_zero.2 <| NNReal.coe_ne_zero.2
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume).ne'

/-- The sum of two distributions `b^s_{p,∞}` near `x` is `b^s_{p,∞}` near `x`. -/
theorem IsLocallyMemLittleBesovAt.add {S : 𝓓'(Ω, ℂ)} (hS : S.IsLocallyMemLittleBesovAt φ s p x)
    (hT : T.IsLocallyMemLittleBesovAt φ s p x) : (S + T).IsLocallyMemLittleBesovAt φ s p x :=
  exists_mem_nhds_forall_cutoffTempered_add (P := (·.MemLittleBesov φ s p))
    (fun _ _ ↦ MemLittleBesov.add) hS hT

/-- A finite sum of distributions `b^s_{p,∞}` near a point `x ∈ Ω` is `b^s_{p,∞}` near `x`. -/
theorem IsLocallyMemLittleBesovAt.sum {ι : Type*} {t : Finset ι} {T : ι → 𝓓'(Ω, ℂ)} (hx : x ∈ Ω)
    (h : ∀ i ∈ t, (T i).IsLocallyMemLittleBesovAt φ s p x) :
    (∑ i ∈ t, T i).IsLocallyMemLittleBesovAt φ s p x :=
  Finset.sum_induction _ (fun S : 𝓓'(Ω, ℂ) ↦ S.IsLocallyMemLittleBesovAt φ s p x)
    (fun _ _ ↦ .add) (isLocallyMemLittleBesovAt_zero_iff.2 hx) h

/-- The difference of two distributions `b^s_{p,∞}` near `x` is `b^s_{p,∞}` near `x`. -/
theorem IsLocallyMemLittleBesovAt.sub {S : 𝓓'(Ω, ℂ)} (hS : S.IsLocallyMemLittleBesovAt φ s p x)
    (hT : T.IsLocallyMemLittleBesovAt φ s p x) : (S - T).IsLocallyMemLittleBesovAt φ s p x := by
  rw [sub_eq_add_neg]
  exact hS.add (isLocallyMemLittleBesovAt_neg_iff.2 hT)

/-- The complex conjugate of `T` is `b^s_{p,∞}` near `x` exactly when `T` is. -/
@[simp]
theorem isLocallyMemLittleBesovAt_conj_iff :
    (mapCLM Complex.conjCLE.toContinuousLinearMap T).IsLocallyMemLittleBesovAt φ s p x ↔
      T.IsLocallyMemLittleBesovAt φ s p x := by
  have hconj {S : 𝓓'(Ω, ℂ)} (h : S.IsLocallyMemLittleBesovAt φ s p x) :
      (mapCLM Complex.conjCLE.toContinuousLinearMap S).IsLocallyMemLittleBesovAt φ s p x :=
    exists_mem_nhds_forall_cutoffTempered_mapCLM_conjCLE (P := (·.MemLittleBesov φ s p))
      (fun _ hu ↦ hu.conjPostcompCLM _) h
  exact ⟨fun h ↦ mapCLM_conj_mapCLM_conj T ▸ hconj h, hconj⟩

/-- The real part of a distribution `b^s_{p,∞}` near `x` is `b^s_{p,∞}` near `x`. -/
theorem IsLocallyMemLittleBesovAt.re (h : T.IsLocallyMemLittleBesovAt φ s p x) :
    (mapCLM (Complex.ofRealCLM ∘L Complex.reCLM) T).IsLocallyMemLittleBesovAt φ s p x := by
  rw [mapCLM_ofRealCLM_comp_reCLM]
  exact (h.add (isLocallyMemLittleBesovAt_conj_iff.2 h)).smul _

/-- At a point of an open subset `Ω' ≤ Ω`, the restriction `T|_{Ω'}` is `b^s_{p,∞}` near `x`
exactly when `T` is. -/
theorem isLocallyMemLittleBesovAt_restrictCLM_iff {Ω' : Opens E} (h : Ω' ≤ Ω) (hx : x ∈ Ω') :
    (restrictCLM T : 𝓓'(Ω', ℂ)).IsLocallyMemLittleBesovAt φ s p x ↔
      T.IsLocallyMemLittleBesovAt φ s p x :=
  exists_mem_nhds_forall_cutoffTempered_restrictCLM_iff (P := (·.MemLittleBesov φ s p)) h hx

/-- A smooth multiple `g T` of a distribution `b^s_{p,∞}` near `x` is `b^s_{p,∞}` near `x`. -/
theorem IsLocallyMemLittleBesovAt.smulLeftCLM (h : T.IsLocallyMemLittleBesovAt φ s p x)
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) :
    (Distribution.smulLeftCLM Ω ℂ ⊤ g T).IsLocallyMemLittleBesovAt φ s p x :=
  exists_mem_nhds_forall_cutoffTempered_smulLeftCLM (P := (·.MemLittleBesov φ s p)) h hg

/-- **Testing with one cutoff.** A distribution is `b^s_{p,∞}` near `x` exactly when `χ T` lies in
`b^s_{p,∞}` for some test function `χ` equal to one near `x`. -/
theorem isLocallyMemLittleBesovAt_iff_exists_memLittleBesov_cutoffTempered :
    T.IsLocallyMemLittleBesovAt φ s p x ↔
      ∃ χ : 𝓓(Ω, ℂ), (∀ᶠ y in 𝓝 x, χ y = 1) ∧ (T.cutoffTempered χ).MemLittleBesov φ s p :=
  exists_mem_nhds_forall_cutoffTempered_iff_exists_eventually_eq_one (P := (·.MemLittleBesov φ s p))
    fun _ ψ hu ↦ hu.smulLeftCLM_testFunction ψ

/-- **Testing with one nonvanishing cutoff.** A distribution is `b^s_{p,∞}` near `x` exactly when
`χ T` lies in `b^s_{p,∞}` for some test function `χ` with `χ x ≠ 0`. -/
theorem isLocallyMemLittleBesovAt_iff_exists_ne_zero_memLittleBesov_cutoffTempered :
    T.IsLocallyMemLittleBesovAt φ s p x ↔
      ∃ χ : 𝓓(Ω, ℂ), χ x ≠ 0 ∧ (T.cutoffTempered χ).MemLittleBesov φ s p :=
  exists_mem_nhds_forall_cutoffTempered_iff_exists_ne_zero (P := (·.MemLittleBesov φ s p))
    fun _ ψ hu ↦ hu.smulLeftCLM_testFunction ψ

/-- Where a smooth function `g` does not vanish, the smooth multiple `g T` is `b^s_{p,∞}` near `x`
exactly when `T` is. -/
theorem isLocallyMemLittleBesovAt_smulLeftCLM_iff {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    (hx : g x ≠ 0) :
    (Distribution.smulLeftCLM Ω ℂ ⊤ g T).IsLocallyMemLittleBesovAt φ s p x ↔
      T.IsLocallyMemLittleBesovAt φ s p x :=
  exists_mem_nhds_forall_cutoffTempered_smulLeftCLM_iff (P := (·.MemLittleBesov φ s p))
    (fun _ ψ hu ↦ hu.smulLeftCLM_testFunction ψ) hg hx

/-- **Smooth points.** A distribution is `b^s_{p,∞}` near every point of `Ω` outside its singular
support: near such a point it is a smooth function, whose cut-offs are Schwartz functions. -/
theorem isLocallyMemLittleBesovAt_of_notMem_singularSupport (hx : x ∈ Ω)
    (hxT : x ∉ T.singularSupport) : T.IsLocallyMemLittleBesovAt φ s p x :=
  let ⟨χ, hχ, _, hg⟩ :=
    exists_eventually_eq_one_and_cutoffTempered_eq_of_notMem_singularSupport hx hxT
  isLocallyMemLittleBesovAt_iff_exists_memLittleBesov_cutoffTempered.2
    ⟨χ, hχ, hg ▸ SchwartzMap.memLittleBesov φ s p _⟩

/-- A tempered distribution in `b^s_{p,∞}` is `b^s_{p,∞}` near every point, as a distribution on
`Ω`. -/
theorem _root_.TemperedDistribution.MemLittleBesov.isLocallyMemLittleBesovAt_toDistribution
    {u : 𝓢'(E, ℂ)} (hu : u.MemLittleBesov φ s p) (hx : x ∈ Ω) :
    (toDistribution Ω u).IsLocallyMemLittleBesovAt φ s p x :=
  exists_mem_nhds_forall_cutoffTempered_toDistribution (P := (·.MemLittleBesov φ s p))
    (fun _ ψ hu ↦ hu.smulLeftCLM_testFunction ψ) hu hx

/-- **From local to global regularity.** If `T` is `b^s_{p,∞}` near every point of the support of
a test function `χ`, then `χ T ∈ b^s_{p,∞}`. -/
theorem memLittleBesov_cutoffTempered_of_forall_isLocallyMemLittleBesovAt {χ : 𝓓(Ω, ℂ)}
    (h : ∀ x ∈ tsupport χ, T.IsLocallyMemLittleBesovAt φ s p x) :
    (T.cutoffTempered χ).MemLittleBesov φ s p :=
  cutoffTempered_induction (fun u : 𝓢'(E, ℂ) ↦ u.MemLittleBesov φ s p) MemLittleBesov.zero
    (fun _ _ ↦ MemLittleBesov.add) fun x hx ↦ (h x hx).imp fun _ hU ↦ ⟨hU.1, hU.2.2⟩

variable (φ) in
/-- **Finite order on the little Besov scale.** Let `1 < p ≤ ∞`. Every cut-off distribution `χ T`
lies in the little Besov space `b^s_{p,∞}` for some real order `s`. -/
theorem exists_memLittleBesov_cutoffTempered (hp : 1 < p) (T : 𝓓'(Ω, ℂ)) (χ : 𝓓(Ω, ℂ)) :
    ∃ s : ℝ, (T.cutoffTempered χ).MemLittleBesov φ s p := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · obtain ⟨s, hs⟩ := exists_memBesov_cutoffTempered φ (q := 1) ENNReal.one_lt_two one_ne_zero T χ
    exact ⟨_, hs.memLittleBesov_top ENNReal.ofNat_ne_top ENNReal.one_ne_top⟩
  · obtain ⟨s, hs⟩ := exists_memBesov_cutoffTempered φ (q := 1) hp one_ne_zero T χ
    exact ⟨s, hs.memLittleBesov_of_ne_top hp_top ENNReal.one_ne_top⟩

/-! ### Changes of variables -/

section ChangeOfVariables

variable {e : OpenPartialHomeomorph E E} {U Ω' : Opens E}
  {he : ContDiffOn ℝ (⊤ : ℕ∞) e e.source} {he' : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target}
  {hU : (U : Set E) ⊆ e.source} {hUΩ : MapsTo e U Ω'}

variable (φ p) in
/-- Being `b^s_{p,∞}` near a point is a notion of local regularity: it is open and linear. -/
theorem isLocalRegularity_isLocallyMemLittleBesovAt (s : ℝ) :
    IsLocalRegularity fun (Ω : Opens E) (T : 𝓓'(Ω, ℂ)) x ↦ T.IsLocallyMemLittleBesovAt φ s p x where
  isOpen_setOf _ T := isOpen_setOf_isLocallyMemLittleBesovAt φ s p T
  zero hx := isLocallyMemLittleBesovAt_zero_iff.2 hx
  add hS hT := hS.add hT
  smul c hT := hT.smul c

/-- **Pulling back preserves local little Besov regularity.** If `T` is `b^s_{p,∞}` near `e x`,
then its pullback `e^* T` along `e` is `b^s_{p,∞}` near `x`. -/
theorem IsLocallyMemLittleBesovAt.compCLMOfOpenPartialHomeomorph {T : 𝓓'(Ω', ℂ)} (hx : x ∈ U)
    (hT : T.IsLocallyMemLittleBesovAt φ s p (e x)) :
    (compCLMOfOpenPartialHomeomorph e he he' hU hUΩ T).IsLocallyMemLittleBesovAt φ s p x := by
  -- `ψ T ∈ b^s_{p,∞}` for every test function `ψ` supported in a neighbourhood `W` of `e x`.
  obtain ⟨W, hW, -, hWT⟩ := isLocallyMemLittleBesovAt_iff.1 hT
  obtain ⟨Φ, hΦ, hΨ, N, hNU, χ, hΦb, hΨb, hxN, hχW, hT⟩ :=
    exists_restrictCLM_compCLMOfOpenPartialHomeomorph_eq_toDistribution he he' hU hUΩ hx hW T
  rw [← isLocallyMemLittleBesovAt_restrictCLM_iff hNU hxN, hT]
  exact ((hWT χ hχW).compCLM hΦ hΨ (fun n hn _ ↦ hΦb n hn) (fun n hn _ ↦ hΨb n hn))
    |>.isLocallyMemLittleBesovAt_toDistribution hxN

variable (φ p) in
/-- Being `b^s_{p,∞}` near a point is an invariant notion of local regularity: it is open, linear,
preserved by smooth multiples and pullback along smooth changes of variables, and unchanged by
restriction to smaller open sets. -/
theorem isInvariantLocalRegularity_isLocallyMemLittleBesovAt (s : ℝ) :
    IsInvariantLocalRegularity
      fun (Ω : Opens E) (T : 𝓓'(Ω, ℂ)) x ↦ T.IsLocallyMemLittleBesovAt φ s p x where
  toIsLocalRegularity := isLocalRegularity_isLocallyMemLittleBesovAt φ p s
  smulLeftCLM hg hT := hT.smulLeftCLM hg
  restrictCLM_iff h _ _ hx := isLocallyMemLittleBesovAt_restrictCLM_iff h hx
  compCLMOfOpenPartialHomeomorph _ _ _ _ _ _ hx hT := hT.compCLMOfOpenPartialHomeomorph hx

variable (φ p) in
/-- Being `b^s_{p,∞}` near a point, read as a notion of microlocal regularity which does not depend
on the covector, is invariant. So the constructions for invariant notions of microlocal regularity,
such as their transfer to vector bundles over manifolds, apply to local little Besov regularity. -/
theorem isInvariantMicrolocalRegularity_isLocallyMemLittleBesovAt (s : ℝ) :
    IsInvariantMicrolocalRegularity
      fun (Ω : Opens E) (T : 𝓓'(Ω, ℂ)) x (_ : E) ↦ T.IsLocallyMemLittleBesovAt φ s p x where
  isOpen_setOf _ T := (isOpen_setOf_isLocallyMemLittleBesovAt φ s p T).preimage continuous_fst
  zero hx _ := isLocallyMemLittleBesovAt_zero_iff.2 hx
  add hS hT := hS.add hT
  smul c hT := hT.smul c
  smul_covector _ hT := hT
  smulLeftCLM hg hT := hT.smulLeftCLM hg
  smulLeftCLM_iff hg hx := isLocallyMemLittleBesovAt_smulLeftCLM_iff hg hx
  restrictCLM_iff h _ _ hx _ := isLocallyMemLittleBesovAt_restrictCLM_iff h hx
  compCLMOfOpenPartialHomeomorph _ _ _ _ _ _ _ hx hT := hT.compCLMOfOpenPartialHomeomorph hx

/-- **Local little Besov regularity is invariant under changes of variables.** The pullback `e^* T`
of a distribution `T` along `e` is `b^s_{p,∞}` near a point `x ∈ U` exactly when `T` is
`b^s_{p,∞}` near `e x`. -/
theorem isLocallyMemLittleBesovAt_compCLMOfOpenPartialHomeomorph_iff {T : 𝓓'(Ω', ℂ)}
    (hx : x ∈ U) :
    (compCLMOfOpenPartialHomeomorph e he he' hU hUΩ T).IsLocallyMemLittleBesovAt φ s p x ↔
      T.IsLocallyMemLittleBesovAt φ s p (e x) :=
  (isInvariantLocalRegularity_isLocallyMemLittleBesovAt φ p s).compCLMOfOpenPartialHomeomorph_iff
    hx

end ChangeOfVariables

end Distribution
