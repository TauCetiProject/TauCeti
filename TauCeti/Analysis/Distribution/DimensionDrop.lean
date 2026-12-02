/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Flat.LipschitzPushforward
public import TauCeti.Analysis.Distribution.Mass.Measure
public import TauCeti.Analysis.Distribution.Rectifiable.Basic
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Pushforwards of currents that lose dimension vanish

A `k`-current pushed forward along a map that squeezes it into fewer than `k` dimensions is zero.
This file proves the forms of this statement that apply to the currents and pushforwards in
Euclidean charts:

* **Forms above the dimension.** A test form of degree greater than the dimension of the space is
  zero (`TestFunction.eq_zero_of_finrank_lt`), so every current of such a degree is zero.
* **Smooth maps of low rank.** Let `T` be a `k`-current of locally finite mass and `Φ` a map
  smooth on `Ω`. If the derivative `DΦ(x)` has rank less than `k` at `‖T‖`-almost every point,
  then the pushforward `T ∘ (χ Φ^*)` is zero, for every cutoff `χ`
  (`Distribution.HasLocallyFiniteMass.comp_cutoffPullbackCLM_eq_zero_of_ae_finrank_range_lt`).
  The pulled-back form `χ Φ^* ω` vanishes at such points
  (`TestFunction.cutoffPullbackCLM_apply_eq_zero_of_finrank_range_lt`), and a current of locally
  finite mass only sees the values of a test form `‖T‖`-almost everywhere.
* **Low tangential rank.** For the current
  `T ω = ∫ θ(x) ω_x(τ(x)) dμHE[k](x)` of an oriented set with multiplicity
  (`Distribution.frameCurrent`), only the derivative along the oriented planes matters: the
  pushforward is zero when, at almost every point where `θ` does not vanish, `DΦ(x)` maps the
  frame `τ(x)` to a linearly dependent family
  (`Distribution.frameCurrent_comp_cutoffPullbackCLM_eq_zero`). For an integer-rectifiable
  current, whose frames span its approximate tangent planes, this is the condition that `DΦ(x)`
  restricted to the approximate tangent plane has rank less than `k`. It is weaker than the rank
  condition on all of `DΦ(x)`: the projection of `ℝ²` onto the first coordinate has rank one, so
  the rank condition says nothing about `1`-currents, yet it kills the current of the second
  coordinate axis, along which its derivative vanishes.
* **Factorization through fewer dimensions.** For a normal current `T` with compact support and
  Lipschitz maps `h : E → E''` and `g : E'' → E'`, the Lipschitz pushforward of `T` along `g ∘ h`
  is zero when `dim E'' < k` (`Distribution.lipschitzPushforward_comp_eq_zero_of_finrank_lt`):
  it is `g_# (h_# T)`, and `h_# T` is a `k`-current on a space of dimension less than `k`. In
  particular a Lipschitz map sending a neighbourhood of the support of `T` into an affine subspace
  `p + W` with `dim W < k` pushes `T` forward to zero
  (`Distribution.lipschitzPushforward_eq_zero_of_forall_sub_mem`); for `W = 0` this is the
  pushforward of a current of positive degree along a constant map.

These are the vanishing statements by which degenerate pieces of geometric chains, such as faces
or broken strata mapped into lower-dimensional sets, drop out of the boundary and evaluation
identities of currents.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, Proc. Centre Math. Anal. Austral. Nat. Univ. 3,
  1983, §27 (the pushforward of an integer multiplicity current along a smooth map, which only
  involves the derivative along the approximate tangent planes).
* H. Federer, *Geometric Measure Theory*, Springer, 1969, §4.1.7 and §4.1.14 (pushforward of
  currents along smooth and Lipschitz maps).
-/

public section

open Set Filter TopologicalSpace TestFunction MeasureTheory
open scoped Distributions Topology NNReal ENNReal

namespace TestFunction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}

/-- A test form of degree greater than the dimension of the space is zero. -/
theorem eq_zero_of_finrank_lt [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (ω : 𝓓^{n}(Ω, E [⋀^ι]→L[ℝ] F)) (h : Module.finrank ℝ E < Fintype.card ι) : ω = 0 := by
  ext x : 1
  simpa using (ω x).eq_zero_of_finrank_lt h

end TestFunction

namespace Distribution

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {Ω' : Opens E'}
  {k : ℕ}

/-- **Pushforwards along smooth maps of low rank vanish.** Let `T` be a `k`-current of locally
finite mass on `Ω` and `Φ` a map smooth on `Ω`. If the derivative of `Φ` has rank less than `k` at
`‖T‖`-almost every point, then the pushforward `T ∘ (χ Φ^*)` is zero, for every cutoff `χ`. -/
theorem HasLocallyFiniteMass.comp_cutoffPullbackCLM_eq_zero_of_ae_finrank_range_lt
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ} (hT : HasLocallyFiniteMass T) {Φ : E → E'}
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω) (χ : 𝓓(Ω, ℝ))
    (h : ∀ᵐ x : Ω ∂massMeasure T,
      Module.finrank ℝ (LinearMap.range (fderiv ℝ Φ x : E →ₗ[ℝ] E')) < k) :
    (T ∘L cutoffPullbackCLM χ Φ hΦ : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) = 0 := by
  ext ω
  have hzero : ∫⁻ x, ‖cutoffPullbackCLM χ Φ hΦ ω x‖ₑ ∂massMeasure T = 0 :=
    lintegral_eq_zero_of_ae_eq_zero <| h.mono fun x hx ↦ by
      dsimp only [Pi.zero_apply]
      rw [cutoffPullbackCLM_apply_eq_zero_of_finrank_range_lt ω hx]
      -- The type of the values must be given for `eNorm_zero` to find its instance.
      exact eNorm_zero (E := E [⋀^Fin k]→L[ℝ] F)
  have hle := enorm_apply_le_lintegral_massMeasure hT (cutoffPullbackCLM χ Φ hΦ ω)
  rw [hzero, nonpos_iff_eq_zero, eNorm_eq_zero] at hle
  simpa using hle

section FrameCurrent

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Opens V}

/-- **Pushforwards of frame currents along maps of low tangential rank vanish.** The pushforward
of the current `ω ↦ ∫ θ(x) ω_x(τ(x)) dμHE[k](x)` along a map `Φ` smooth on `Ω` is zero, for every
cutoff `χ`, when at `μHE[k]`-almost every point of `Ω` where `θ` does not vanish the derivative
`DΦ(x)` maps the frame `τ(x)` to a linearly dependent family. For an integer-rectifiable current
this says that `DΦ(x)` has rank less than `k` on the approximate tangent plane. -/
theorem frameCurrent_comp_cutoffPullbackCLM_eq_zero {θ : V → ℝ} {τ : V → Fin k → V} {Φ : V → E'}
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω) (χ : 𝓓(Ω, ℝ))
    (h : ∀ᵐ x ∂μHE[k], x ∈ Ω → θ x ≠ 0 → ¬LinearIndependent ℝ (fderiv ℝ Φ x ∘ τ x)) :
    (frameCurrent θ τ ∘L cutoffPullbackCLM χ Φ hΦ : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) =
      0 := by
  ext ω
  rw [ContinuousLinearMap.comp_apply, frameCurrent_def, integralAgainstBilinCLM_apply]
  split_ifs
  · refine integral_eq_zero_of_ae (h.mono fun x hx ↦ ?_)
    dsimp only [Pi.zero_apply]
    rw [formVectorPairing_frameDensity, cutoffPullbackCLM_apply]
    by_cases hθ : θ x = 0
    · simp [hθ]
    by_cases hxΩ : x ∈ Ω
    · simp [ContinuousAlternatingMap.map_linearDependent _ _ (hx hxΩ hθ)]
    · simp [image_eq_zero_of_notMem_tsupport fun h' ↦ hxΩ (χ.tsupport_subset h')]
  · rfl

end FrameCurrent

section Lipschitz

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [CompleteSpace F]
  {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ} {U : Set E} {L : ℝ≥0}

/-- **Lipschitz pushforwards factoring through fewer dimensions vanish.** Let `h : E → E''` be
Lipschitz on a neighbourhood of the support of a `k`-current `T`, with `dim E'' < k`, and `g`
Lipschitz on a neighbourhood of the image of the support. Then the Lipschitz pushforward of `T`
along `g ∘ h` is zero. -/
theorem lipschitzPushforward_comp_eq_zero_of_finrank_lt {E'' : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {h : E → E''} {g : E'' → E'} {W : Set E''}
    {L' : ℝ≥0} (hk : Module.finrank ℝ E'' < k) (hh : LipschitzOnWith L h U)
    (hU : U ∈ 𝓝ˢ (dsupport T)) (hg : LipschitzOnWith L' g W) (hW : W ∈ 𝓝ˢ (h '' dsupport T)) :
    (lipschitzPushforward T (g ∘ h) : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) = 0 := by
  by_cases hT : IsNormal T
  swap
  · exact lipschitzPushforward_of_not_isNormal hT
  by_cases hK : IsCompact (dsupport T) ∧ dsupport T ⊆ Ω
  swap
  · exact lipschitzPushforward_of_not_isCompact_and_subset hK
  rw [← lipschitzPushforward_lipschitzPushforward (Ω' := ⊤) hT hK.1 hK.2 hh hU (by simp) hg hW]
  -- The intermediate pushforward is a `k`-current on a space of dimension less than `k`.
  have h0 :
      (lipschitzPushforward T h : 𝓓((⊤ : Opens E''), E'' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) = 0 := by
    ext ω
    simp [TestFunction.eq_zero_of_finrank_lt ω (by simpa using hk)]
  rw [h0, lipschitzPushforward_zero]

/-- **Lipschitz pushforwards into affine subspaces of low dimension vanish.** If a map `f`,
Lipschitz on a neighbourhood `U` of the support of a `k`-current `T`, sends `U` into the affine
subspace `p + W`, where `W` is a linear subspace of dimension less than `k`, then the Lipschitz
pushforward of `T` along `f` is zero. For `W = 0` and `k ≥ 1` this is the pushforward along a map
which is constant near the support. -/
theorem lipschitzPushforward_eq_zero_of_forall_sub_mem {f : E → E'} (W : Submodule ℝ E')
    (hk : Module.finrank ℝ W < k) (p : E') (hf : LipschitzOnWith L f U)
    (hU : U ∈ 𝓝ˢ (dsupport T)) (hfW : ∀ x ∈ U, f x - p ∈ W) :
    (lipschitzPushforward T f : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) = 0 := by
  classical
  -- Factor `f` near the support as the translation by `p` after a map into `W`.
  let h : E → W := fun x ↦ if hx : f x - p ∈ W then ⟨f x - p, hx⟩ else 0
  have hh : LipschitzOnWith L h U := LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    simpa [h, hfW x hx, hfW y hy, Subtype.dist_eq] using hf.dist_le_mul x hx y hy
  have hg : LipschitzOnWith 1 (fun w : W ↦ (w : E') + p) univ :=
    (LipschitzWith.of_dist_le_mul fun v w ↦ by simp [Subtype.dist_eq]).lipschitzOnWith
  have hfg : EqOn f ((fun w : W ↦ (w : E') + p) ∘ h) (dsupport T) := fun x hx ↦ by
    simp [h, hfW x (subset_of_mem_nhdsSet hU hx)]
  rw [lipschitzPushforward_congr hfg]
  exact lipschitzPushforward_comp_eq_zero_of_finrank_lt hk hh hU hg univ_mem

end Lipschitz

end Distribution
