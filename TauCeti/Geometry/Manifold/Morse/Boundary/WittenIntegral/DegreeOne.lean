/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.FundamentalChain
public import TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral
import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective
import TauCeti.Geometry.Manifold.DeRham.Integration.Surjective
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Parametrization
import TauCeti.Geometry.Manifold.Measure
import TauCeti.Geometry.Manifold.Morse.Boundary.OneDimensional
import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice
import TauCeti.Geometry.Manifold.Morse.Stable.Manifold
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The Witten integration map in degree one on a one-dimensional manifold

Helffer and Sjöstrand compare Witten's deformation `d_t = e^{-t f} d e^{t f}` of the de Rham complex
with the Morse cochain complex through the integration map `I_t(ω)(p) = ∫_{W^u(p)} e^{t f} ω`. In
degrees zero and one it is defined in every dimension
(`TauCeti.MorseOrientation.wittenIntegralZero`, `TauCeti.IsAdaptedPseudoGradient.wittenIntegralOne`)
and satisfies the cochain identity `I_t (d_t g) = -(I_t g) ∘ ∂`
(`TauCeti.IsAdaptedPseudoGradient.wittenIntegralOne_wittenExtDerivₗ`). This file shows that on a
compact oriented manifold `M` of dimension `1`, for every Morse function `f`, every adapted
pseudo-gradient, all orientation data and every `t`, the map `I_t` induces an isomorphism from the
cohomology of `d_t` in degree one onto real Morse cohomology of degree one. With the degree-zero
statements of `TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral.OneDimensional`, this is the
comparison of the Witten complex with the Morse complex in dimension one, in both degrees.

* **Tiling by trajectories.** In dimension `1` the stable manifold of a critical point of index `1`
  and the unstable manifold of a critical point of index `0` are points, so every point where `df`
  does not vanish lies on a trajectory from a critical point of index `1` to one of index `0`.
  Parametrized by the flow, these trajectories are disjoint, run along or against the orientation of
  `M`, and cover `M` outside the finitely many critical points. Integrating along them
  (`TauCeti.integralTopForm_eq_oriented_parametrizations`) gives
  `I_t(α)([M]) = ∫_M e^{t f} α` on the fundamental chain `[M]`
  (`wittenIntegralOne_subtypeDomain_signedMorseFundamentalChain_of_finrank_eq_one`). Whether a
  trajectory runs along the orientation is read off from its sign and the fundamental sign of its
  source (`TauCeti.IsAdaptedPseudoGradient.fundamentalSign_mul_trajectorySign_of_finrank_eq_one`).
* **Exactness.** The form `α` is `d_t`-exact exactly when `e^{t f} α` is exact, which on a
  connected manifold means `∫_M e^{t f} α = 0`. So `α` is `d_t`-exact exactly when `I_t(α)([M]) = 0`
  (`wittenIntegralOne_subtypeDomain_signedMorseFundamentalChain_eq_zero_iff_of_finrank_eq_one`), and
  exactly when `I_t α` is a Morse coboundary
  (`exists_wittenExtDerivₗ_eq_iff_exists_wittenIntegralOne_eq_comp_of_finrank_eq_one`): a coboundary
  vanishes on the cycle `[M]`, and the converse is the cochain identity.
* **Surjectivity.** The unstable manifold of a critical point `p` of index `1` is open. The Witten
  integral of a form supported in it vanishes at the other critical points of index `1`
  (`TauCeti.IsAdaptedPseudoGradient.wittenIntegralOne_single_eq_zero_of_tsupport_subset`), and at
  `p` it is the integral over `M` up to the fundamental sign of `p`. So `I_t` is onto all Morse
  cochains of degree one (`wittenIntegralOne_surjective_of_finrank_eq_one`).
* **Morse cohomology of degree one.** Consequently a real Morse cochain of degree one is a
  coboundary exactly when it vanishes on `[M]`
  (`exists_eq_comp_signedMorseBoundaryAt_iff_of_finrank_eq_one`): evaluation on `[M]` identifies the
  Morse cohomology of degree one with `ℝ`. This statement about the Morse complex is proved here
  through de Rham cohomology.

Every compact manifold of dimension `1` is orientable, but the orientation `oM` is a hypothesis of
these theorems. The fundamental chain and fundamental signs use `oM` reindexed by
`Fin 1 ≃ Fin (finrank ℝ E)`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `wittenIntegralOne_subtypeDomain_signedMorseFundamentalChain_of_finrank_eq_one`:
  `I_t(α)([M]) = ∫_M e^{t f} α`.
* `wittenIntegralOne_subtypeDomain_signedMorseFundamentalChain_eq_zero_iff_of_finrank_eq_one`: on a
  connected manifold, `I_t(α)([M]) = 0` exactly when `α` is `d_t`-exact.
* `exists_wittenExtDerivₗ_eq_iff_exists_wittenIntegralOne_eq_comp_of_finrank_eq_one`: on a
  connected manifold, `α` is `d_t`-exact exactly when `I_t α` is a Morse coboundary.
* `wittenIntegralOne_surjective_of_finrank_eq_one`: every Morse cochain of degree one is a Witten
  integral.
* `exists_eq_comp_signedMorseBoundaryAt_iff_of_finrank_eq_one`: on a connected manifold, a Morse
  cochain of degree one is a coboundary exactly when it vanishes on the fundamental chain.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du
  complexe de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340 (the
  comparison of the Witten complex with the Morse complex by integration over the unstable
  manifolds).
-/

public section

noncomputable section

open Function Module Set MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {hX : IsAdaptedPseudoGradient (⇑f) X} {𝔬 : MorseOrientation (⇑f) X}

/-- The orientation sign of a trajectory from a critical point `p` of index `1` to a critical
point `q` of index `0` through `y`, on a manifold of dimension `1` oriented by `oM`: `1` when the
trajectory runs along the orientation of `M`, `-1` when it runs against it. -/
private def trajectoryOrientationSign (hE : finrank ℝ E = 1)
    (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin 1))
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1})
    (q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}) (y : M) : ℤ :=
  -(hX.fundamentalSign 𝔬 (oM.reindex (finCongr hE.symm)) p.val * hX.indexOneTrajectorySign 𝔬 p q y)

/-- A basis of the tangent line at a point `Φ_s y` of a trajectory whose vector is the orientation
sign of the trajectory times the pseudo-gradient is positive for `oM`. -/
private theorem orientation_eq_orientationAt_of_apply_zero_eq_smul (hf : IsMorse 𝓘(ℝ, E) f)
    (hE : finrank ℝ E = 1) (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin 1))
    {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1}}
    {q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}} {y : M}
    (hy : y ∈ hX.flow.unstableSet p.val.val ∩ hX.flow.stableSet q.val.val) (s : ℝ)
    (b : Module.Basis (Fin 1) ℝ (TangentSpace 𝓘(ℝ, E) (hX.flow s y)))
    (hb : b 0 = (hX.trajectoryOrientationSign (𝔬 := 𝔬) hE oM p q y : ℝ) • X (hX.flow s y)) :
    b.orientation = oM.orientationAt (hX.flow s y) := by
  set oM' := oM.reindex (finCongr hE.symm)
  have hMS := hX.isMorseSmale_of_finrank_eq_one hf hE
  have hpq : manifoldMorseIndex 𝓘(ℝ, E) f p.val = manifoldMorseIndex 𝓘(ℝ, E) f q.val + 1 := by
    rw [p.property, q.property]
  have hne : p.val.val ≠ q.val.val := fun h ↦ by
    have : p.val = q.val := Subtype.ext h
    rw [this] at hpq
    omega
  have hz : hX.flow s y ∈ hX.flow.unstableSet p.val.val ∩ hX.flow.stableSet q.val.val :=
    ⟨(Flow.apply_mem_unstableSet_iff _ s).2 hy.1, (Flow.apply_mem_stableSet_iff _ s).2 hy.2⟩
  have hlt : mvfderiv 𝓘(ℝ, E) f (hX.flow s y) (X (hX.flow s y)) < 0 :=
    hX.mvfderiv_apply_lt_zero _ (hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet hne hz)
  set ε := hX.fundamentalSign 𝔬 oM' p.val
  set η := 𝔬.augmentationSign q.val
  obtain ⟨τ, hτdef⟩ : ∃ τ, hX.trajectorySign (𝔬.chart p.val) (𝔬.chart q.val)
      (𝔬.orientation p.val) (𝔬.orientation q.val) hpq y = τ := ⟨_, rfl⟩
  have hiots : hX.indexOneTrajectorySign 𝔬 p q y = η * τ := by
    rw [indexOneTrajectorySign_def, ← signBasis_mul_trajectorySign (oq := 𝔬.orientation q.val),
      ← 𝔬.augmentationSign_of_morseIndex_eq_zero q.property, hτdef]
  have hτ : τ = 1 ∨ τ = -1 := hτdef ▸ trajectorySign_eq_one_or_eq_neg_one
    (𝔬.coord_mfderiv_chart _) (𝔬.coord_mfderiv_chart _) hMS hf hy
  have hσ : hX.trajectoryOrientationSign (𝔬 := 𝔬) hE oM p q y = -(ε * (η * τ)) := by
    rw [trajectoryOrientationSign, hiots]
  rcases b.orientation_eq_or_eq_neg (oM.orientationAt (hX.flow s y)) with h | h
  · exact h.symm
  exfalso
  -- Otherwise the reversed basis is positive, and the sign of the trajectory at `Φ_s y` then
  -- forces the opposite orientation sign.
  set b' := (b.unitsSMul fun _ ↦ -1).reindex (finCongr hE.symm)
  have hb' : b'.orientation = oM'.orientationAt (hX.flow s y) := by
    rw [Manifold.Orientation.orientationAt_reindex, Module.Basis.orientation_reindex,
      Module.Basis.orientation_unitsSMul, h]
    simp
  have key := fundamentalSign_mul_trajectorySign_of_finrank_eq_one hf hE 𝔬 oM' hpq hz b' hb'
    (finCongr hE.symm 0)
  rw [trajectorySign_flow (𝔬.coord_mfderiv_chart _) (𝔬.coord_mfderiv_chart _) hMS hf hy,
    hτdef] at key
  have hb'0 : b' (finCongr hE.symm 0) = -b 0 := by
    simp [b', Module.Basis.unitsSMul_apply]
  rw [hb'0, hb, map_neg, map_smul, smul_eq_mul, hσ] at key
  rcases hτ with hτ | hτ <;>
    rcases 𝔬.augmentationSign_eq_one_or_eq_neg_one q.property with hη' | hη' <;>
    rcases fundamentalSign_eq_one_or_eq_neg_one (hX := hX) (𝔬 := 𝔬) (oM := oM')
      (p := p.val) (by rw [p.property, hE]) with hε' | hε' <;>
    simp [hτ, hη', hε', η, ε, sign_neg hlt, sign_pos (neg_pos.2 hlt)] at key

/-! ### Parametrizing the trajectories -/

section Parametrization

variable (hE : finrank ℝ E = 1)

/-- A linear identification of the line `E` with `ℝ`. -/
private def lineEquiv : E ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [hE, finrank_self])

/-- The basis of `E` sent to `1` by `lineEquiv`. -/
private def lineBasis : Module.Basis (Fin 1) ℝ E :=
  (Module.Basis.singleton (Fin 1) ℝ).map (lineEquiv hE).symm.toLinearEquiv

private theorem lineEquiv_lineBasis (j : Fin 1) : lineEquiv hE (lineBasis hE j) = 1 := by
  simp [lineBasis]

/-- For a nonzero tangent vector `v` at `x`, the linear map `w ↦ c w • v` from the line `E` to the
tangent line at `x` is an isomorphism. -/
private def lineScale {x : M} {v : TangentSpace 𝓘(ℝ, E) x} (hv : v ≠ 0) :
    E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  (LinearEquiv.ofBijective ((LinearMap.toSpanSingleton ℝ _ v).comp (lineEquiv hE).toLinearMap)
    (by
      have hinj : Injective ((LinearMap.toSpanSingleton ℝ _ v).comp
          (lineEquiv hE).toLinearMap) := fun a b hab ↦
        (lineEquiv hE).injective (smul_left_injective ℝ hv hab)
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1 hinj⟩)
    ).toContinuousLinearEquiv

omit [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
private theorem lineScale_apply {x : M} {v : TangentSpace 𝓘(ℝ, E) x} (hv : v ≠ 0) (w : E) :
    lineScale hE hv w = lineEquiv hE w • v :=
  (rfl)

/-- The Haar measure of `lineBasis` corresponds to Lebesgue measure under `lineEquiv`. -/
private theorem integral_comp_lineEquiv [MeasurableSpace E] [BorelSpace E] (g : ℝ → ℝ) :
    ∫ z, g (lineEquiv hE z) ∂(lineBasis hE).addHaar = ∫ s, g s := by
  have hmap : Measure.map (lineEquiv hE) (lineBasis hE).addHaar = volume := by
    rw [Module.Basis.map_addHaar, ← (OrthonormalBasis.singleton (Fin 1) ℝ).addHaar_eq_volume,
      OrthonormalBasis.toBasis_singleton]
    congr 1
    ext j
    simp [lineBasis]
  rw [← hmap]
  exact ((lineEquiv hE).toHomeomorph.measurableEmbedding.integral_map g).symm

end Parametrization

section Trajectories

variable (hf : IsMorse 𝓘(ℝ, E) f) (hE : finrank ℝ E = 1)
include hf hE

/-- The orientation sign of a trajectory is `1` or `-1`. -/
private theorem trajectoryOrientationSign_eq_one_or_eq_neg_one
    (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin 1))
    {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1}}
    {q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}} {y : M}
    (hy : y ∈ hX.flow.unstableSet p.val.val ∩ hX.flow.stableSet q.val.val) :
    hX.trajectoryOrientationSign (𝔬 := 𝔬) hE oM p q y = 1 ∨
      hX.trajectoryOrientationSign (𝔬 := 𝔬) hE oM p q y = -1 := by
  have hMS := hX.isMorseSmale_of_finrank_eq_one hf hE
  rcases fundamentalSign_eq_one_or_eq_neg_one (hX := hX) (𝔬 := 𝔬)
      (oM := oM.reindex (finCongr hE.symm)) (p := p.val) (by rw [p.property, hE]) with h | h <;>
    rcases trajectorySign_eq_one_or_eq_neg_one (𝔬.coord_mfderiv_chart _)
      (𝔬.coord_mfderiv_chart _) hMS hf (op := 𝔬.orientation p.val)
      (oq := (Module.finBasisOfFinrankEq ℝ _
        (𝔬.chart q.val).finrank_negativeWeight_fun).orientation)
      (hpq := by rw [p.property, q.property]) hy with h' | h' <;>
    simp [trajectoryOrientationSign, indexOneTrajectorySign_def, h, h']

/-- In dimension `1`, every point where `df` does not vanish lies on a trajectory from a critical
point of index `1` to a critical point of index `0`, through a point of its middle-level slice. -/
private theorem exists_flow_eq_of_mfderiv_ne_zero {x : M}
    (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0) :
    ∃ (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1})
      (q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}),
      ∃ y ∈ hX.morseTrajectorySlice p.val.val q.val.val, ∃ s, hX.flow s y = x := by
  obtain ⟨a, ha, hta⟩ := hX.exists_tendsto_atBot x
  obtain ⟨b, hb, htb⟩ := hX.exists_tendsto_atTop x
  have hxu : x ∈ hX.flow.unstableSet a := Flow.mem_unstableSet.2 hta
  have hxs : x ∈ hX.flow.stableSet b := Flow.mem_stableSet.2 htb
  have hb0 : manifoldMorseIndex 𝓘(ℝ, E) f b = 0 := by
    by_contra h
    exact hx (hX.eq_of_mem_stableSet_of_finrank_eq_one hE hb h hxs ▸ hb)
  have ha1 : manifoldMorseIndex 𝓘(ℝ, E) f a = 1 := by
    rcases manifoldMorseIndex_eq_zero_or_eq_finrank_of_finrank_eq_one (I := 𝓘(ℝ, E)) (M := M) hE
      f a with h | h
    · rw [hX.unstableSet_eq_singleton_of_manifoldMorseIndex_eq_zero hf ha h,
        mem_singleton_iff] at hxu
      exact absurd (hxu ▸ ha) hx
    · rw [h, hE]
  have hab : a ≠ b := by
    rintro rfl
    omega
  obtain ⟨s, hs, -⟩ :=
    hX.existsUnique_flow_eq_midpoint_of_mem_unstableSet_inter_stableSet hab ⟨hxu, hxs⟩
  refine ⟨⟨⟨a, mem_criticalPoints_iff_mfderiv_eq_zero.2 ha⟩, ha1⟩,
    ⟨⟨b, mem_criticalPoints_iff_mfderiv_eq_zero.2 hb⟩, hb0⟩, hX.flow s x,
    hX.mem_morseTrajectorySlice.2 ⟨(Flow.apply_mem_unstableSet_iff _ s).2 hxu,
      (Flow.apply_mem_stableSet_iff _ s).2 hxs, hs⟩, -s, ?_⟩
  rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]

omit hf hE in
/-- Two trajectories through points of middle-level slices that meet are the same trajectory,
through the same point of the slice. -/
private theorem eq_of_flow_eq_flow
    {p p' : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1}}
    {q q' : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}} {y y' : M}
    (hy : y ∈ hX.morseTrajectorySlice p.val.val q.val.val)
    (hy' : y' ∈ hX.morseTrajectorySlice p'.val.val q'.val.val) {s s' : ℝ}
    (h : hX.flow s y = hX.flow s' y') : p = p' ∧ q = q' ∧ y = y' := by
  rw [mem_morseTrajectorySlice] at hy hy'
  have hy'eq : y' = hX.flow (-s' + s) y := by
    rw [Flow.map_add, h, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
  have hu : y' ∈ hX.flow.unstableSet p.val.val :=
    hy'eq ▸ (Flow.apply_mem_unstableSet_iff _ _).2 hy.1
  have hs : y' ∈ hX.flow.stableSet q.val.val :=
    hy'eq ▸ (Flow.apply_mem_stableSet_iff _ _).2 hy.2.1
  have hpp : p = p' := by
    by_contra hne
    exact (Flow.disjoint_unstableSet fun h ↦ hne (Subtype.ext (Subtype.ext h))).ne_of_mem hu
      hy'.1 rfl
  have hqq : q = q' := by
    by_contra hne
    exact (Flow.disjoint_stableSet fun h ↦ hne (Subtype.ext (Subtype.ext h))).ne_of_mem hs
      hy'.2.1 rfl
  subst hpp hqq
  refine ⟨rfl, rfl, ?_⟩
  have hne : p.val.val ≠ q.val.val := fun h ↦ by
    have h1 := p.property
    rw [show p.val = q.val from Subtype.ext h, q.property] at h1
    exact zero_ne_one h1
  obtain ⟨t, -, ht⟩ :=
    hX.existsUnique_flow_eq_midpoint_of_mem_unstableSet_inter_stableSet hne ⟨hy.1, hy.2.1⟩
  have h0 := ht 0 (by beta_reduce; rw [Flow.map_zero_apply, hy.2.2])
  have h1 := ht (-s' + s) (by beta_reduce; rw [← hy'eq, hy'.2.2])
  rw [hy'eq, h1, ← h0, Flow.map_zero_apply]

omit hf in
/-- The derivative of the parametrization `z ↦ Φ_{σ c z} y` of a trajectory. -/
private theorem hasMFDerivAt_flow_mul_lineEquiv (y : M) (σ : ℝ) (z : E)
    (hv : σ • X (hX.flow (σ * lineEquiv hE z) y) ≠ 0) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z ↦ hX.flow (σ * lineEquiv hE z) y) z
      ((lineScale hE hv).toContinuousLinearMap.comp
        (NormedSpace.fromTangentSpace z).toContinuousLinearMap) := by
  have h1 := hX.isMIntegralCurve_flow y (σ * lineEquiv hE z)
  have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun z ↦ σ * lineEquiv hE z) z
      (σ • ((lineEquiv hE : E →L[ℝ] ℝ))) :=
    hasMFDerivAt_iff_hasFDerivAt.2
      (((lineEquiv hE : E →L[ℝ] ℝ).hasFDerivAt (x := z)).const_mul σ)
  refine (h1.comp z h2).congr_mfderiv (ContinuousLinearMap.ext fun (w : E) ↦ ?_)
  -- The tangent spaces of `ℝ` and `E` are `ℝ` and `E` themselves, so both sides are vectors of `E`;
  -- `NormedSpace.fromTangentSpace` is the identity.
  change (σ * lineEquiv hE w) • X (hX.flow (σ * lineEquiv hE z) y) =
    lineEquiv hE w • σ • X (hX.flow (σ * lineEquiv hE z) y)
  rw [smul_smul, mul_comm (lineEquiv hE w)]

/-- The trajectories from the critical points of index `1` to those of index `0`, as the points of
their middle-level slices. -/
private abbrev Trajectory (hX : IsAdaptedPseudoGradient (⇑f) X) :=
  Σ pq : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1} ×
    {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0},
    ↥(hX.morseTrajectorySlice pq.1.val.val pq.2.val.val)

omit hf hE in
private theorem Trajectory.mem (i : Trajectory hX) :
    i.2.val ∈ hX.flow.unstableSet i.1.1.val.val ∩ hX.flow.stableSet i.1.2.val.val :=
  hX.morseTrajectorySlice_subset _ _ i.2.property

omit hf hE in
private theorem Trajectory.ne (i : Trajectory hX) : i.1.1.val.val ≠ i.1.2.val.val := fun h ↦ by
  have h1 := i.1.1.property
  rw [show i.1.1.val = i.1.2.val from Subtype.ext h, i.1.2.property] at h1
  exact zero_ne_one h1

omit hf hE in
/-- Along a trajectory, a nonzero multiple of the pseudo-gradient does not vanish. -/
private theorem smul_apply_flow_ne_zero (i : Trajectory hX) {σ : ℝ} (hσ : σ ≠ 0) (t : ℝ) :
    σ • X (hX.flow t i.2.val) ≠ 0 := by
  refine smul_ne_zero hσ fun h0 ↦ ?_
  have hlt := hX.mvfderiv_apply_lt_zero _ (hX.mfderiv_flow_ne_zero
    (hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet i.ne i.mem) t)
  rw [h0, map_zero] at hlt
  exact lt_irrefl 0 hlt

/-- The trajectories, parametrized by `z ↦ Φ_{σ c z} y` for signs `σ`, cover the complement of the
critical points. -/
private theorem iUnion_image_flow_mul_lineEquiv (σ : Trajectory hX → ℝ)
    (hσσ : ∀ i, σ i * σ i = 1) :
    (⋃ i, (fun z ↦ hX.flow (σ i * lineEquiv hE z) i.2.val) '' univ) =
      (criticalPoints 𝓘(ℝ, E) f)ᶜ := by
  refine Subset.antisymm (iUnion_subset fun i ↦ ?_) fun x hx ↦ ?_
  · rintro _ ⟨z, -, rfl⟩ h
    exact hX.mfderiv_flow_ne_zero (hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet i.ne
      i.mem) _ (mem_criticalPoints_iff_mfderiv_eq_zero.1 h)
  · obtain ⟨p, q, y, hyS, s, hs⟩ := exists_flow_eq_of_mfderiv_ne_zero hf hE
      fun h ↦ hx (mem_criticalPoints_iff_mfderiv_eq_zero.2 h)
    let i : Trajectory hX := ⟨(p, q), ⟨y, hyS⟩⟩
    refine mem_iUnion.2 ⟨i, (lineEquiv hE).symm (σ i * s), mem_univ _, ?_⟩
    simp only [ContinuousLinearEquiv.apply_symm_apply, ← mul_assoc, hσσ, one_mul]
    exact hs

omit hf in
/-- Along the parametrization `z ↦ Φ_{σ c z} y` with `σ = ±1`, the integral of a `1`-form is `σ`
times its orbit integral through `y`. -/
private theorem integral_flow_mul_lineEquiv [MeasurableSpace E] [BorelSpace E]
    (φ : SmoothForm 𝓘(ℝ, E) M ℝ 1) (y : M) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hv : ∀ z, σ • X (hX.flow (σ * lineEquiv hE z) y) ≠ 0) :
    ∫ z, (φ.val (hX.flow (σ * lineEquiv hE z) y) fun j ↦ lineScale hE (hv z) (lineBasis hE j))
        ∂(lineBasis hE).addHaar = σ * hX.orbitIntegral φ y := by
  have hval (z : E) :
      (φ.val (hX.flow (σ * lineEquiv hE z) y) fun j ↦ lineScale hE (hv z) (lineBasis hE j)) =
        σ * hX.orbitIntegrand φ y (σ * lineEquiv hE z) := by
    have hvec (j : Fin 1) : lineScale hE (hv z) (lineBasis hE j) =
        σ • X (hX.flow (σ * lineEquiv hE z) y) := by
      rw [lineScale_apply, lineEquiv_lineBasis, one_smul]
    simp only [hvec]
    rw [(φ.val _).map_smul_univ (fun _ ↦ σ) fun _ ↦ X (hX.flow (σ * lineEquiv hE z) y)]
    simp
  rw [integral_congr_ae (Filter.Eventually.of_forall hval),
    integral_comp_lineEquiv hE (fun s ↦ σ * hX.orbitIntegrand φ y (σ * s)),
    integral_const_mul, Measure.integral_comp_mul_left, orbitIntegral_def]
  rcases hσ with rfl | rfl <;> simp

/-- **Tiling a one-dimensional manifold by trajectories.** On a compact manifold of dimension `1`
oriented by `oM`, the integral of a `1`-form `φ` is the sum of its orbit integrals along the
trajectories from the critical points of index `1` to those of index `0`, each weighted by the
orientation sign of the trajectory. The trajectories, parametrized by the flow, cover the
complement of the finite set of critical points. -/
private theorem integralTopForm_eq_sum_orbitIntegral (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin 1))
    (φ : SmoothForm 𝓘(ℝ, E) M ℝ 1) [Fintype (Trajectory hX)] :
    integralTopForm oM φ.val = ∑ i : Trajectory hX,
      (trajectoryOrientationSign (hX := hX) (𝔬 := 𝔬) hE oM i.1.1 i.1.2 i.2.val : ℝ) *
        hX.orbitIntegral φ i.2.val := by
  classical
  borelize E
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  set σ : Trajectory hX → ℝ := fun i ↦
    trajectoryOrientationSign (hX := hX) (𝔬 := 𝔬) hE oM i.1.1 i.1.2 i.2.val
  have hσ (i : Trajectory hX) : σ i = 1 ∨ σ i = -1 := by
    rcases trajectoryOrientationSign_eq_one_or_eq_neg_one hf hE (𝔬 := 𝔬) oM i.mem with h | h <;>
      simp [σ, h]
  have hσ0 (i : Trajectory hX) : σ i ≠ 0 := by rcases hσ i with h | h <;> simp [h]
  have hv (i : Trajectory hX) (z : E) := smul_apply_flow_ne_zero i (hσ0 i) (σ i * lineEquiv hE z)
  obtain ⟨l, hl⟩ := oM.exists_lift
  set Q : Trajectory hX → E → M := fun i z ↦ hX.flow (σ i * lineEquiv hE z) i.2.val
  -- Different trajectories are disjoint.
  have hdisj : Pairwise fun i j ↦ Disjoint (Q i '' univ) (Q j '' univ) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, -, rfl⟩ ⟨z', -, hz'⟩
    obtain ⟨hp, hq, hyy⟩ := eq_of_flow_eq_flow j.2.property i.2.property hz'
    exact hij (Sigma.subtype_ext (Prod.ext hp hq).symm hyy.symm)
  -- Each trajectory is parametrized injectively, since `f` decreases strictly along it.
  have hinj (i : Trajectory hX) : InjOn (Q i) univ := fun z _ z' _ h ↦
    (lineEquiv hE).injective (mul_left_cancel₀ (hσ0 i)
      ((hX.strictAnti_flow_of_mfderiv_ne_zero
        (hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet i.ne i.mem)).injective
          (congrArg f h)))
  -- The parametrizations are positively oriented.
  have ho (i : Trajectory hX) (z : E) (_ : z ∈ univ) :
      Orientation.map (Fin 1) (lineScale hE (hv i z)).toLinearEquiv (lineBasis hE).orientation =
        l.orientationAt (Q i z) := by
    rw [← Manifold.Orientation.orientationAt_mk, hl, ← Module.Basis.orientation_map]
    refine orientation_eq_orientationAt_of_apply_zero_eq_smul (𝔬 := 𝔬) hf hE oM i.mem _ _ ?_
    refine (Module.Basis.map_apply _ _ _).trans ((lineScale_apply hE (hv i z) _).trans ?_)
    rw [lineEquiv_lineBasis, one_smul]
  obtain ⟨-, hint⟩ := integralTopForm_eq_oriented_parametrizations l (lineBasis hE) φ.val
    (φ.isSmoothForm.integrableTopForm (isClosed_tsupport _).isCompact (lineBasis hE)) (Q := Q)
    (D := univ) MeasurableSet.univ (Z := criticalPoints 𝓘(ℝ, E) f)
    hf.finite_criticalPoints.countable.isNullSet
    (iUnion_image_flow_mul_lineEquiv hf hE σ fun i ↦ by rcases hσ i with h | h <;> simp [h])
    hdisj (fun i ↦ hinj i) (fun i z ↦ lineScale hE (hv i z))
    (fun i z _ ↦ hasMFDerivAt_flow_mul_lineEquiv hE i.2.val (σ i) z (hv i z)) ho
  rw [show integralTopForm oM φ.val = integralTopForm (Manifold.Orientation.mk l) φ.val by
    rw [hl], hint]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Measure.restrict_univ, integral_flow_mul_lineEquiv hE φ i.2.val (hσ i) (hv i)]

end Trajectories

/-! ### The integral over the fundamental chain -/

section Comparison

variable {hf : IsMorse 𝓘(ℝ, E) f} (hE : finrank ℝ E = 1)
  (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin 1))

/-- **The Witten integral on the fundamental chain is the integral over `M`.** On a compact
manifold of dimension `1` oriented by `oM`, the Witten integration map in degree one, evaluated on
the fundamental chain `[M]` of the integral Morse complex, gives `∫_M e^{t f} α`: the unstable
manifolds of the critical points of index `1` tile `M` up to the finitely many critical points. -/
theorem wittenIntegralOne_subtypeDomain_signedMorseFundamentalChain_of_finrank_eq_one (t : ℝ)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ 1) :
    hX.wittenIntegralOne 𝔬 hf t α
        ((hX.signedMorseFundamentalChain 𝔬 (oM.reindex (finCongr hE.symm)) hf ℤ).subtypeDomain
          fun p : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f p = 1) =
      integralTopForm oM (expSMulEquiv 1 f t α).val := by
  classical
  have hMS := hX.isMorseSmale_of_finrank_eq_one hf hE
  have := hf.finite_criticalPoints.to_subtype
  have : Fintype {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1} :=
    Fintype.ofFinite _
  have : Fintype {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0} :=
    Fintype.ofFinite _
  have hS (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1})
      (q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}) :=
    hMS.finite_morseTrajectorySlice hf (p := p.val.val) (q := q.val.val)
      (by rw [p.property, q.property])
  have (pq : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1} ×
      {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}) :
      Fintype ↥(hX.morseTrajectorySlice pq.1.val.val pq.2.val.val) :=
    (hS pq.1 pq.2).fintype
  rw [integralTopForm_eq_sum_orbitIntegral hf hE (𝔬 := 𝔬) oM, Fintype.sum_sigma,
    Fintype.sum_prod_type, ← Finsupp.sum_single (Finsupp.subtypeDomain _ _), map_finsuppSum,
    Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finsupp.subtypeDomain_apply, signedMorseFundamentalChain_apply, wittenIntegralOne_single hMS,
    finsum_eq_sum_of_fintype, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← finsum_eq_sum_of_fintype]
  dsimp only
  rw [finsum_set_coe_eq_finsum_mem (f := fun y ↦ (hX.trajectoryOrientationSign (𝔬 := 𝔬) hE oM p q y
    : ℝ) * hX.orbitIntegral (expSMulEquiv 1 f t α) y), ← neg_mul, mul_finsum_mem]
  refine finsum_mem_congr rfl fun y _ ↦ ?_
  simp only [trajectoryOrientationSign]
  push_cast
  ring

/-- **The fundamental chain detects `d_t`-exactness in degree one.** On a compact connected
manifold of dimension `1` oriented by `oM`, the Witten integral of a `1`-form `α` vanishes on the
fundamental chain exactly when `α` is `d_t`-exact. -/
theorem wittenIntegralOne_subtypeDomain_signedMorseFundamentalChain_eq_zero_iff_of_finrank_eq_one
    [PreconnectedSpace M] {t : ℝ} {α : SmoothForm 𝓘(ℝ, E) M ℝ 1} :
    hX.wittenIntegralOne 𝔬 hf t α
        ((hX.signedMorseFundamentalChain 𝔬 (oM.reindex (finCongr hE.symm)) hf ℤ).subtypeDomain
          fun p : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f p = 1) = 0 ↔
      ∃ g, wittenExtDerivₗ f t 0 g = α := by
  rw [wittenIntegralOne_subtypeDomain_signedMorseFundamentalChain_of_finrank_eq_one hE oM,
    exists_wittenExtDerivₗ_eq_iff_expSMulEquiv_mem_exactForms,
    mem_exactForms_iff_integralTopForm_eq_zero oM]

include hE oM in
/-- **Comparison in degree one: exactness.** On a compact connected oriented manifold of
dimension `1`, for every Morse function, every adapted pseudo-gradient and all orientation data, a
`1`-form `α` is exact for the Witten differential, `α = d_t g`, exactly when its Witten integral
`I_t α` is a Morse coboundary `a ∘ ∂`. -/
theorem exists_wittenExtDerivₗ_eq_iff_exists_wittenIntegralOne_eq_comp_of_finrank_eq_one
    [PreconnectedSpace M] (t : ℝ) (α : SmoothForm 𝓘(ℝ, E) M ℝ 1) :
    (∃ g, wittenExtDerivₗ f t 0 g = α) ↔
      ∃ a, hX.wittenIntegralOne 𝔬 hf t α = a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 0 := by
  have hMS := hX.isMorseSmale_of_finrank_eq_one hf hE
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨-𝔬.wittenIntegralZero t g, by
      rw [wittenIntegralOne_wittenExtDerivₗ hMS, LinearMap.neg_comp]⟩
  · rintro ⟨a, ha⟩
    rw [← wittenIntegralOne_subtypeDomain_signedMorseFundamentalChain_eq_zero_iff_of_finrank_eq_one
      (hX := hX) (𝔬 := 𝔬) (hf := hf) hE oM, ha,
      LinearMap.comp_apply]
    -- The fundamental chain is a cycle.
    have hcyc : hX.signedMorseBoundaryAt 𝔬 hf ℤ 0
        ((hX.signedMorseFundamentalChain 𝔬 (oM.reindex (finCongr hE.symm)) hf ℤ).subtypeDomain
          fun p : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f p = 0 + 1) = 0 := by
      rw [signedMorseBoundaryAt_subtypeDomain,
        hMS.signedMorseBoundary_signedMorseFundamentalChain, Finsupp.subtypeDomain_zero]
    rw [hcyc, map_zero]

/-- The Witten integral of a `1`-form `α` for which `e^{t f} α` is supported in the unstable
manifold of a critical point `p` of index `1` is, at `p`, the fundamental sign of `p` times the
integral of `e^{t f} α` over `M`. -/
private theorem wittenIntegralOne_single_eq_of_tsupport_subset {t : ℝ}
    {α : SmoothForm 𝓘(ℝ, E) M ℝ 1}
    {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1}}
    (hα : _root_.tsupport (α := E [⋀^Fin 1]→L[ℝ] ℝ) (expSMulEquiv 1 f t α).val ⊆
      hX.flow.unstableSet p.val.val) :
    hX.wittenIntegralOne 𝔬 hf t α (Finsupp.single p 1) =
      hX.fundamentalSign 𝔬 (oM.reindex (finCongr hE.symm)) p.val *
        integralTopForm oM (expSMulEquiv 1 f t α).val := by
  classical
  have := hf.finite_criticalPoints.to_subtype
  have : Fintype {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1} :=
    Fintype.ofFinite _
  have hε : (hX.fundamentalSign 𝔬 (oM.reindex (finCongr hE.symm)) p.val : ℝ) *
      hX.fundamentalSign 𝔬 (oM.reindex (finCongr hE.symm)) p.val = 1 :=
    fundamentalSign_mul_self (by rw [p.property, hE])
  -- On the fundamental chain only the term of `p` survives.
  rw [← wittenIntegralOne_subtypeDomain_signedMorseFundamentalChain_of_finrank_eq_one (hX := hX)
      (𝔬 := 𝔬) (hf := hf) hE oM, ← Finsupp.sum_single (Finsupp.subtypeDomain _ _), map_finsuppSum,
    Finsupp.sum_fintype _ _ (by simp), Finset.sum_eq_single p (fun p' _ hpp ↦ by
      rw [← Finsupp.smul_single_one, map_zsmul,
        wittenIntegralOne_single_eq_zero_of_tsupport_subset (hX.isMorseSmale_of_finrank_eq_one
          hf hE) hpp hα, smul_zero]) (by simp),
    Finsupp.subtypeDomain_apply, signedMorseFundamentalChain_apply, Int.cast_id,
    ← Finsupp.smul_single_one p (hX.fundamentalSign 𝔬 (oM.reindex (finCongr hE.symm)) p.val),
    map_zsmul, zsmul_eq_mul, ← mul_assoc, hε, one_mul]

include hE oM in
/-- **Comparison in degree one: surjectivity.** On a compact oriented manifold of dimension `1`,
every integral Morse cochain `b` of degree one is the Witten integral `I_t α` of some `1`-form `α`:
a form supported in the open unstable manifold of a critical point `p` of index `1` has Witten
integral concentrated at `p`. -/
theorem wittenIntegralOne_surjective_of_finrank_eq_one (t : ℝ) :
    Surjective (hX.wittenIntegralOne 𝔬 hf t) := by
  classical
  intro b
  have := hf.finite_criticalPoints.to_subtype
  have : Fintype {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1} :=
    Fintype.ofFinite _
  set ε := fun p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1} ↦
    (hX.fundamentalSign 𝔬 (oM.reindex (finCongr hE.symm)) p.val : ℝ)
  -- A form `ψ p` of integral one supported in the open unstable manifold of each `p`.
  have hbump (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1}) :
      ∃ ψ : SmoothForm 𝓘(ℝ, E) M ℝ 1,
        _root_.tsupport (α := E [⋀^Fin 1]→L[ℝ] ℝ) ψ.val ⊆ hX.flow.unstableSet p.val.val ∧
          integralTopForm oM ψ.val = 1 := by
    obtain ⟨ψ, hψU, hψ⟩ := exists_compactlySupportedClosedForms_integralTopForm_eq_one oM
      p.val.val ((hX.isOpen_unstableSet_of_manifoldMorseIndex_eq_finrank hf
        (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.val.property)
        (by rw [p.property, hE])).mem_nhds (hX.mem_unstableSet_self p.val.property))
    exact ⟨ψ.val, hψU, hψ⟩
  choose ψ hψU hψ using hbump
  -- The Witten integral of `e^{-t f} ψ p` is `ε_p` at `p` and `0` elsewhere.
  have hφ (p) : expSMulEquiv 1 f t (expSMulEquiv 1 f (-t) (ψ p)) = ψ p := by
    rw [← expSMulEquiv_symm, LinearEquiv.apply_symm_apply]
  have hval (p p') : hX.wittenIntegralOne 𝔬 hf t (expSMulEquiv 1 f (-t) (ψ p))
      (Finsupp.single p' 1) = if p' = p then ε p else 0 := by
    split_ifs with hpp
    · rw [hpp, wittenIntegralOne_single_eq_of_tsupport_subset hE oM ((hφ p).symm ▸ hψU p), hφ,
        hψ, mul_one]
    · exact wittenIntegralOne_single_eq_zero_of_tsupport_subset
        (hX.isMorseSmale_of_finrank_eq_one hf hE) hpp ((hφ p).symm ▸ hψU p)
  refine ⟨∑ p, (ε p * b (Finsupp.single p 1)) • expSMulEquiv 1 f (-t) (ψ p),
    Finsupp.lhom_ext fun p' n ↦ ?_⟩
  rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul, map_sum, LinearMap.sum_apply]
  congr 1
  simp only [map_smul, LinearMap.smul_apply, hval, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hε : ε p' * ε p' = 1 := fundamentalSign_mul_self (by rw [p'.property, hE])
  rw [mul_assoc, mul_comm (b _), ← mul_assoc, hε, one_mul]

/-- **Degree-one Morse cohomology of a one-dimensional manifold.** On a compact connected manifold
of dimension `1` oriented by `oM`, for every Morse function, every adapted pseudo-gradient and all
orientation data, a real Morse cochain `b` of degree one is a coboundary `a ∘ ∂` exactly when it
vanishes on the fundamental chain `[M]`. So `b ↦ b([M])` identifies the Morse cohomology of degree
one with `ℝ`. The proof goes through the Witten integration map: `b` is the Witten integral of a
`1`-form, which is exact exactly when its integral over `M` vanishes. -/
theorem exists_eq_comp_signedMorseBoundaryAt_iff_of_finrank_eq_one
    [PreconnectedSpace M]
    (b : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1} →₀ ℤ) →ₗ[ℤ] ℝ) :
    (∃ a, b = a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 0) ↔
      b ((hX.signedMorseFundamentalChain 𝔬 (oM.reindex (finCongr hE.symm)) hf ℤ).subtypeDomain
        fun p : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f p = 1) = 0 := by
  obtain ⟨α, rfl⟩ :=
    wittenIntegralOne_surjective_of_finrank_eq_one (hX := hX) (𝔬 := 𝔬) (hf := hf) hE oM 0 b
  rw [wittenIntegralOne_subtypeDomain_signedMorseFundamentalChain_eq_zero_iff_of_finrank_eq_one hE
      oM,
    exists_wittenExtDerivₗ_eq_iff_exists_wittenIntegralOne_eq_comp_of_finrank_eq_one hE oM]

end Comparison

end IsAdaptedPseudoGradient

end TauCeti
