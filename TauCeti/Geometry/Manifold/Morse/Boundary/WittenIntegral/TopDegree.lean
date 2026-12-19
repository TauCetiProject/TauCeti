/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Witten
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.NullSet
public import TauCeti.Geometry.Manifold.Morse.Boundary.FundamentalChain
import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective
import TauCeti.Geometry.Manifold.DeRham.Integration.Surjective
import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.Morse.Stable.Disc
import TauCeti.Geometry.Manifold.Morse.Stable.Manifold
import TauCeti.Geometry.Manifold.Sard.Basic

/-!
# The Witten integration map in top degree

Helffer and Sjöstrand compare Witten's deformation `d_t = e^{-t f} d e^{t f}` of the de Rham complex
with the Morse cochain complex through the integration map `I_t(ω)(p) = ∫_{W^u(p)} e^{t f} ω`,
which integrates a form of degree `ind p` against the weight `e^{t f}` over the unstable manifold of
the critical point `p`. Degrees zero and one are
`TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral`. This file constructs the map in the top
degree `n = dim M`, on a compact manifold `M` with an orientation `oM`.

**The map.** Let `X` be an adapted pseudo-gradient of a Morse function `f` and `𝔬` orientation data
of its unstable manifolds. At a critical point `p` of index `n` the unstable manifold `W^u(p)` is an
open subset of `M`, which `𝔬` orients; the fundamental sign `ε_p = ±1`
(`TauCeti.IsAdaptedPseudoGradient.fundamentalSign`) compares this orientation with `oM`. The
integration map sends an `n`-form `ω` to the integral Morse cochain of index `n` whose value at `p`
is `ε_p ∫_M 1_{W^u(p)} e^{t f} ω` (`TauCeti.IsAdaptedPseudoGradient.wittenIntegralTop`). Since
`𝔬` and `ε_p oM` orient `W^u(p)` in the same way at each of its points
(`TauCeti.IsAdaptedPseudoGradient.map_unstableFrame_eq_orientationAt_iff`), this is the integral of
`e^{t f} ω` over `W^u(p)` oriented by `𝔬`. Reversing `oM` reverses both `ε_p` and the integral, so
it does not change the map (`TauCeti.IsAdaptedPseudoGradient.wittenIntegralTop_neg`).

**The fundamental cycle.** Every point of `M` flows backwards to a critical point, so `M` is the
disjoint union of the unstable manifolds. Those of the critical points of index `k < n` are images
of smooth embeddings of `k`-dimensional discs, hence null
(`TauCeti.IsAdaptedPseudoGradient.isNullSet_unstableSet`). So the unstable manifolds of the critical
points of index `n` cover `M` up to a null set, and the integrals over them add up to the integral
over `M`. Weighted by the fundamental signs, that is, evaluated on the fundamental chain `[M]` of
the integral Morse complex (`TauCeti.IsAdaptedPseudoGradient.signedMorseFundamentalChain`),

`I_t(ω)([M]) = ∫_M e^{t f} ω`

(`TauCeti.IsAdaptedPseudoGradient.wittenIntegralTop_subtypeDomain_signedMorseFundamentalChain`). By
Stokes' theorem the right-hand side vanishes when `e^{t f} ω` is exact, that is, when `ω` is
`d_t`-exact (`TauCeti.exists_wittenExtDerivₗ_eq_iff_expSMulEquiv_mem_exactForms`); on a connected
manifold this characterizes the `d_t`-exact top forms, since there top-degree de Rham cohomology is
detected by integration. So `ω ↦ I_t(ω)([M])` induces an injective map from the top cohomology of
`d_t` to `ℝ`, for every `t`. This is the pairing of the top-degree comparison with the
fundamental cycle; the cochain identity of `I_t` with the Morse coboundary into the top degree,
which needs Stokes' theorem on the compactified unstable manifolds of index `n`, is not proved here.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.wittenIntegralTop`: the Witten integration map on top forms.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `isNullSet_unstableSet`: the unstable manifold of a critical point of index less than `dim M` is
  null.
* `wittenIntegralTop_single`: the value of the integration map at a critical point of top index.
* `wittenIntegralTop_neg`: reversing the orientation of `M` does not change the integration map.
* `wittenIntegralTop_subtypeDomain_signedMorseFundamentalChain`: `I_t(ω)([M]) = ∫_M e^{t f} ω`.
* `wittenIntegralTop_subtypeDomain_signedMorseFundamentalChain_eq_zero_iff`: on a connected
  manifold, `I_t(ω)([M]) = 0` exactly when `e^{t f} ω` is exact.
* `surjective_wittenIntegralTop_subtypeDomain_signedMorseFundamentalChain`: on a nonempty
  manifold, `ω ↦ I_t(ω)([M])` is onto `ℝ`.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du
  complexe de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340 (the
  comparison of the Witten complex with the Morse complex by integration over the unstable
  manifolds).
-/

public section

noncomputable section

open Function Module Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

section NullSet

variable {f : M → ℝ} (hX : IsAdaptedPseudoGradient f X)

/-- **The unstable manifolds of nonmaximal index are null.** The unstable manifold of a critical
point of a Morse function of index less than `dim M` is the image of a smooth embedding of a disc
of smaller dimension, so its images in all charts are null. -/
theorem isNullSet_unstableSet [MeasurableSpace E] [BorelSpace E] (hf : IsMorse 𝓘(ℝ, E) f) {x : M}
    (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0) (hind : manifoldMorseIndex 𝓘(ℝ, E) f x < finrank ℝ E) :
    IsNullSet 𝓘(ℝ, E) (hX.flow.unstableSet x) := by
  obtain ⟨ι, hι, hrange, -⟩ := hX.exists_isSmoothEmbedding_unitBall_unstableSet hf hx
  rw [← hrange, ← image_univ]
  exact isNullSet_image_of_finrank_lt_finrank (by simpa using hind)
    fun y _ ↦ hι.contMDiff.mdifferentiableAt (by simp)

/-- Off the unstable manifolds of the critical points of index less than `dim M`, a point lies on
the unstable manifold of exactly one critical point of index `dim M`: the indicator functions of
these unstable manifolds add up to `1` there. -/
private theorem sum_indicator_unstableSet_eq_one
    [Fintype {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E}]
    {y : M} (hy : y ∉ ⋃ x ∈ {x : M | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 ∧
      manifoldMorseIndex 𝓘(ℝ, E) f x < finrank ℝ E}, hX.flow.unstableSet x) :
    ∑ p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E},
      (hX.flow.unstableSet p.val.val).indicator (1 : M → ℝ) y = 1 := by
  obtain ⟨x, hx, hyx⟩ := hX.exists_tendsto_atBot y
  have hind : manifoldMorseIndex 𝓘(ℝ, E) f x = finrank ℝ E :=
    (manifoldMorseIndex_le_finrank).antisymm <| not_lt.1 fun h ↦
      hy <| mem_biUnion ⟨hx, h⟩ (Flow.mem_unstableSet.2 hyx)
  let p₀ : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E} :=
    ⟨⟨x, mem_criticalPoints_iff_mfderiv_eq_zero.2 hx⟩, hind⟩
  rw [Finset.sum_eq_single p₀ (fun p _ hp ↦ indicator_of_notMem (fun h ↦ ?_) _)
    (fun h ↦ absurd (Finset.mem_univ p₀) h), indicator_of_mem (Flow.mem_unstableSet.2 hyx),
    Pi.one_apply]
  refine Flow.disjoint_unstableSet (fun hpx ↦ hp ?_) |>.ne_of_mem h (Flow.mem_unstableSet.2 hyx) rfl
  exact Subtype.ext (Subtype.ext hpx)

end NullSet

section Top

variable {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hX : IsAdaptedPseudoGradient (⇑f) X)
  (𝔬 : MorseOrientation (⇑f) X) (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E)))
  (hf : IsMorse 𝓘(ℝ, E) f)

omit [T2Space M] in
/-- A smooth top form cut off by an open set is integrable. -/
private theorem integrableTopForm_indicator_smul {U : Set M} (hU : IsOpen U)
    (φ : SmoothForm 𝓘(ℝ, E) M ℝ (finrank ℝ E)) :
    IntegrableTopForm fun x ↦ U.indicator (1 : M → ℝ) x • φ.val x := by
  borelize E
  exact (φ.isSmoothForm.integrableTopForm (isClosed_tsupport _).isCompact
    (Module.finBasisOfFinrankEq ℝ E rfl)).indicator_smul hU.isChartMeasurable

include hf in
/-- **The Witten integration map in top degree.** For an adapted pseudo-gradient of a Morse
function `f`, orientation data `𝔬` of its unstable manifolds, an orientation `oM` of `M` and
`t : ℝ`, the linear map sending a top form `ω` to the integral Morse cochain of index `n = dim M`
whose value at a critical point `p` of index `n` is `ε_p ∫_M 1_{W^u(p)} e^{t f} ω`, where `ε_p` is
the fundamental sign of `p` (`TauCeti.IsAdaptedPseudoGradient.wittenIntegralTop_single`). This is
the integral of `e^{t f} ω` over the open subset `W^u(p)` of `M`, oriented by `𝔬`; reversing `oM`
does not change it (`TauCeti.IsAdaptedPseudoGradient.wittenIntegralTop_neg`). -/
def wittenIntegralTop (t : ℝ) :
    SmoothForm 𝓘(ℝ, E) M ℝ (finrank ℝ E) →ₗ[ℝ]
      (({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E} →₀ ℤ) →ₗ[ℤ]
        ℝ) where
  toFun φ := Finsupp.llift ℝ ℤ ℝ _ fun p ↦ hX.fundamentalSign 𝔬 oM p.val *
    integralTopForm oM fun x ↦
      (hX.flow.unstableSet p.val.val).indicator (1 : M → ℝ) x • (expSMulEquiv _ f t φ).val x
  map_add' φ ψ := by
    rw [← map_add]
    congr 1
    funext p
    have hU := hX.isOpen_unstableSet_of_manifoldMorseIndex_eq_finrank hf
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.val.property) p.property
    rw [Pi.add_apply, map_add, ← mul_add, ← integralTopForm_add_of_integrable oM
      (integrableTopForm_indicator_smul hU _) (integrableTopForm_indicator_smul hU _)]
    congr 2
    funext x
    simp [smul_add]
  map_smul' c φ := by
    rw [← map_smul]
    congr 1
    funext p
    have h : (fun x ↦ (hX.flow.unstableSet p.val.val).indicator (1 : M → ℝ) x •
        (expSMulEquiv _ f t (c • φ)).val x) =
          c • fun x ↦ (hX.flow.unstableSet p.val.val).indicator (1 : M → ℝ) x •
            (expSMulEquiv _ f t φ).val x :=
      funext fun x ↦ by
        simp only [map_smul, Submodule.coe_smul, Pi.smul_apply]
        exact smul_comm _ _ _
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    rw [h, integralTopForm_smul, mul_left_comm]

/-- The value of the Witten integration map in top degree at a critical point `p` of top index:
the fundamental sign of `p` times the integral of `e^{t f} φ` over `W^u(p)`. -/
@[simp]
theorem wittenIntegralTop_single (t : ℝ) (φ : SmoothForm 𝓘(ℝ, E) M ℝ (finrank ℝ E))
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E}) (n : ℤ) :
    hX.wittenIntegralTop 𝔬 oM hf t φ (Finsupp.single p n) =
      n * (hX.fundamentalSign 𝔬 oM p.val * integralTopForm oM fun x ↦
        (hX.flow.unstableSet p.val.val).indicator (1 : M → ℝ) x •
          (expSMulEquiv _ f t φ).val x) := by
  simp [wittenIntegralTop, Finsupp.llift_apply, zsmul_eq_mul]

/-- **Reversing the orientation of `M` does not change the Witten integration map in top
degree**, since it reverses both the fundamental signs and the integrals. -/
@[simp]
theorem wittenIntegralTop_neg (t : ℝ) :
    hX.wittenIntegralTop 𝔬 (-oM) hf t = hX.wittenIntegralTop 𝔬 oM hf t :=
  LinearMap.ext fun φ ↦ Finsupp.lhom_ext fun p n ↦ by
    simp [integralTopForm_neg]

/-- **The Witten integral on the fundamental chain is the integral over `M`.** Evaluated on the
fundamental chain `[M]`, the sum of the critical points of index `dim M` weighted by their
fundamental signs, the Witten integration map in top degree gives `∫_M e^{t f} φ`: the unstable
manifolds of the critical points of top index cover `M` up to the null unstable manifolds of the
critical points of smaller index. -/
theorem wittenIntegralTop_subtypeDomain_signedMorseFundamentalChain (t : ℝ)
    (φ : SmoothForm 𝓘(ℝ, E) M ℝ (finrank ℝ E)) :
    hX.wittenIntegralTop 𝔬 oM hf t φ ((hX.signedMorseFundamentalChain 𝔬 oM hf ℤ).subtypeDomain
      fun p : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E) =
        integralTopForm oM (expSMulEquiv _ f t φ).val := by
  classical
  borelize E
  have := hf.finite_criticalPoints.to_subtype
  have : Fintype
      {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E} :=
    Fintype.ofFinite _
  let c (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E}) :
      RoughForm 𝓘(ℝ, E) M ℝ (finrank ℝ E) := fun x ↦
    (hX.flow.unstableSet p.val.val).indicator (1 : M → ℝ) x • (expSMulEquiv _ f t φ).val x
  have hc p : IntegrableTopForm (c p) := integrableTopForm_indicator_smul
    (hX.isOpen_unstableSet_of_manifoldMorseIndex_eq_finrank hf
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.val.property) p.property) _
  -- Evaluating on the fundamental chain squares the fundamental signs away.
  have hL : hX.wittenIntegralTop 𝔬 oM hf t φ
      ((hX.signedMorseFundamentalChain 𝔬 oM hf ℤ).subtypeDomain
        fun p : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E) =
          ∑ p, integralTopForm oM (c p) := by
    rw [← Finsupp.sum_single (Finsupp.subtypeDomain _ _), map_finsuppSum,
      Finsupp.sum_fintype _ _ (by simp)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [wittenIntegralTop_single, Finsupp.subtypeDomain_apply, signedMorseFundamentalChain_apply,
      Int.cast_id, ← mul_assoc, fundamentalSign_mul_self p.property, one_mul]
  rw [hL, ← integralTopForm_sum oM c Finset.univ fun p _ ↦ hc p]
  -- Off the null union of the unstable manifolds of smaller index, the cut-offs add up to `φ`.
  have hN : IsNullSet 𝓘(ℝ, E) (⋃ x ∈ {x : M | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 ∧
      manifoldMorseIndex 𝓘(ℝ, E) f x < finrank ℝ E}, hX.flow.unstableSet x) :=
    IsNullSet.biUnion (hf.finite_criticalPoints.subset
      fun x hx ↦ mem_criticalPoints_iff_mfderiv_eq_zero.2 (mem_ofPred_eq ▸ hx).1).countable
      fun x hx ↦ hX.isNullSet_unstableSet hf hx.1 hx.2
  let b := Module.finBasisOfFinrankEq ℝ E (rfl : finrank ℝ E = finrank ℝ E)
  refine integralTopForm_congr_of_isNullSet oM (IntegrableTopForm.sum b c _ fun p _ ↦ hc p)
    ((expSMulEquiv _ f t φ).isSmoothForm.integrableTopForm (isClosed_tsupport _).isCompact b)
    (hN.mono fun y hy ↦ ?_)
  by_contra hyN
  refine hy ?_
  rw [Finset.sum_apply, ← Finset.sum_smul, sum_indicator_unstableSet_eq_one hX hyN, one_smul]

/-- **Stokes' theorem for the Witten integral on the fundamental chain.** If `e^{t f} φ` is exact,
that is, if `φ` is `d_t`-exact, the Witten integral of `φ` vanishes on the fundamental chain. -/
theorem wittenIntegralTop_subtypeDomain_signedMorseFundamentalChain_eq_zero {t : ℝ}
    {φ : SmoothForm 𝓘(ℝ, E) M ℝ (finrank ℝ E)}
    (hφ : expSMulEquiv _ f t φ ∈ exactForms 𝓘(ℝ, E) M (finrank ℝ E)) :
    hX.wittenIntegralTop 𝔬 oM hf t φ ((hX.signedMorseFundamentalChain 𝔬 oM hf ℤ).subtypeDomain
      fun p : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E) = 0 := by
  rw [wittenIntegralTop_subtypeDomain_signedMorseFundamentalChain]
  exact integralTopForm_eq_zero_of_mem_exactForms oM hφ

/-- **The Witten integral on the fundamental chain detects `d_t`-exactness in top degree.** On a
connected manifold, the Witten integral of a top form `φ` vanishes on the fundamental chain exactly
when `e^{t f} φ` is exact, that is, when `φ` is `d_t`-exact
(`TauCeti.exists_wittenExtDerivₗ_eq_iff_expSMulEquiv_mem_exactForms`). -/
theorem wittenIntegralTop_subtypeDomain_signedMorseFundamentalChain_eq_zero_iff
    [PreconnectedSpace M] {t : ℝ} {φ : SmoothForm 𝓘(ℝ, E) M ℝ (finrank ℝ E)} :
    hX.wittenIntegralTop 𝔬 oM hf t φ ((hX.signedMorseFundamentalChain 𝔬 oM hf ℤ).subtypeDomain
      fun p : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E) = 0 ↔
        expSMulEquiv _ f t φ ∈ exactForms 𝓘(ℝ, E) M (finrank ℝ E) := by
  rw [wittenIntegralTop_subtypeDomain_signedMorseFundamentalChain,
    mem_exactForms_iff_integralTopForm_eq_zero oM]

/-- **The Witten integral on the fundamental chain takes every value.** On a nonempty manifold,
every real number is the Witten integral of some top form on the fundamental chain: `e^{-t f}`
times a top form of integral one gives `1`. Together with the exactness criterion
`wittenIntegralTop_subtypeDomain_signedMorseFundamentalChain_eq_zero_iff` above, the map
`φ ↦ I_t(φ)([M])` induces an isomorphism from the top cohomology of `d_t` onto `ℝ` on a connected
manifold. -/
theorem surjective_wittenIntegralTop_subtypeDomain_signedMorseFundamentalChain [Nonempty M]
    (t : ℝ) :
    Surjective fun φ ↦ hX.wittenIntegralTop 𝔬 oM hf t φ
      ((hX.signedMorseFundamentalChain 𝔬 oM hf ℤ).subtypeDomain
        fun p : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E) := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨ψ, -, hψ⟩ := exists_compactlySupportedClosedForms_integralTopForm_eq_one oM x
    (U := univ) Filter.univ_mem
  intro c
  refine ⟨c • expSMulEquiv _ f (-t) ψ.val, ?_⟩
  beta_reduce
  rw [wittenIntegralTop_subtypeDomain_signedMorseFundamentalChain, map_smul, ← expSMulEquiv_symm,
    LinearEquiv.apply_symm_apply, Submodule.coe_smul, integralTopForm_smul, hψ, mul_one]

end Top

end IsAdaptedPseudoGradient

end TauCeti
