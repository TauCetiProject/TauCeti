/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral
import TauCeti.Geometry.Manifold.Morse.Boundary.Augmentation
import TauCeti.Geometry.Manifold.Morse.Stable.ClosedOneForm

/-!
# The Witten integration map in degree one detects exactness

Helffer and Sjöstrand compare Witten's deformation `d_t = e^{-t f} d e^{t f}` of the de Rham complex
with the Morse cochain complex through the integration map `I_t(ω)(p) = ∫_{W^u(p)} e^{t f} ω`. In
degrees zero and one it is defined on every compact manifold
(`TauCeti.MorseOrientation.wittenIntegralZero`, `TauCeti.IsAdaptedPseudoGradient.wittenIntegralOne`)
and satisfies the cochain identity `I_t (d_t g) = -(I_t g) ∘ ∂`
(`TauCeti.IsAdaptedPseudoGradient.wittenIntegralOne_wittenExtDerivₗ`). This file proves that it
detects exactness in degree one, in every dimension: for every Morse function `f`, every
Morse–Smale adapted pseudo-gradient, all orientation data and every `t`, a `1`-form `α` with
`d_t α = 0` is `d_t`-exact exactly when `I_t α` is a Morse coboundary. So two `d_t`-closed `1`-forms
whose Witten integrals differ by a Morse coboundary have the same class in the cohomology of `d_t`.
Neither an orientation of the manifold nor connectedness is needed.

One direction is the cochain identity. For the other, let `I_t α = -(a ∘ ∂)`. The form `e^{t f} α`
is closed, and `α = d_t g` amounts to `e^{t f} α = d (e^{t f} g)`. At a critical point `p` of index
`1`, two trajectories leave `p`, with opposite signs, so the equation `I_t α = -(a ∘ ∂)` at `p` says
that integrating `e^{t f} α` backwards to `p` along either of them, from the value `η_q a(q)` at its
end `q`, gives the same value at `p`; here `η_q = ±1` is the augmentation sign. By
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_mextDerivₗ_eq_of_forall_sub_orbitIntegral_eq`
these are the only obstructions to a primitive of `e^{t f} α` with the values `η_q a(q)` at the
critical points of index `0`. The resulting function `g` even satisfies `I_t g = a`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_wittenExtDerivₗ_eq_and_wittenIntegralZero_eq`: if `d_t α = 0` and `I_t α = -(a ∘ ∂)`, then
  `α = d_t g` for a function `g` with `I_t g = a`.
* `exists_wittenExtDerivₗ_eq_iff_exists_wittenIntegralOne_eq_comp`: if `d_t α = 0`, then `α` is
  `d_t`-exact exactly when `I_t α` is a Morse coboundary.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du
  complexe de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340 (the
  comparison of the Witten complex with the Morse complex by integration over the unstable
  manifolds).
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {hX : IsAdaptedPseudoGradient (⇑f) X} {𝔬 : MorseOrientation (⇑f) X}
  {hf : IsMorse 𝓘(ℝ, E) f}

/-- **Sums over the two trajectories leaving a critical point of index `1`.** If the trajectories
from `p` cross the middle levels at the two points `w i`, ending at `b i`, then a sum over the
critical points `q` of index `0` and the trajectories from `p` to `q` has these two terms. -/
private theorem finsum_finsum_mem_morseTrajectorySlice (hf : IsMorse 𝓘(ℝ, E) f)
    {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1}} {w : Fin 2 → M}
    {b : Fin 2 → {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}}
    (hw : Function.Injective w)
    (hslice : ∀ q, hX.morseTrajectorySlice p.val.val q.val.val = w '' {i | b i = q})
    (F : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0} → M → ℝ) :
    ∑ᶠ q, ∑ᶠ y ∈ hX.morseTrajectorySlice p.val.val q.val.val, F q y = ∑ i, F (b i) (w i) := by
  classical
  have := hf.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise Finset.univ b]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hslice, finsum_mem_image hw.injOn, finsum_mem_eq_finite_toFinset_sum _ (toFinite _)]
  refine Finset.sum_congr (by ext; simp) fun i hi ↦ ?_
  rw [(Finset.mem_filter.1 hi).2]

/-- A Morse coboundary at a critical point `p` of index `1`, as a sum over the trajectories leaving
`p`: the value `η_q a(q)` at the end `q` of each trajectory, weighted by its sign. -/
private theorem apply_signedMorseBoundaryAt_single_eq_finsum (h : hX.IsMorseSmale)
    (a : ({q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0} →₀ ℤ) →ₗ[ℤ] ℝ)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1}) :
    a (hX.signedMorseBoundaryAt 𝔬 hf ℤ 0 (Finsupp.single p 1)) =
      ∑ᶠ (q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}),
        ∑ᶠ y ∈ hX.morseTrajectorySlice p.val.val q.val.val,
          (hX.indexOneTrajectorySign 𝔬 p q y : ℝ) *
            (𝔬.augmentationSign q.val * a (Finsupp.single q 1)) := by
  rw [apply_signedMorseBoundaryAt_single]
  refine finsum_congr fun q ↦ ?_
  have hcast := (Int.castAddHom ℝ).map_finsum_mem (hX.indexOneTrajectorySign 𝔬 p q)
    (h.finite_morseTrajectorySlice hf (p := p.val.val) (q := q.val.val)
      (by rw [p.property, q.property]))
  simp only [Int.coe_castAddHom] at hcast
  rw [← finsum_mem_mul, ← hcast, finsum_mem_indexOneTrajectorySign]
  push_cast
  linear_combination (-(a (Finsupp.single q 1) * hX.signedMorseBoundaryCoeff 𝔬 p.val q.val)) *
    𝔬.augmentationSign_mul_self (R := ℝ) q.property

/-- **The two trajectories leaving a critical point of index `1`.** If the Witten integral of `α`
is `-(a ∘ ∂)`, then integrating `e^{t f} α` backwards to `p` along the two trajectories leaving `p`,
from the values `η_q a(q)` at their ends, gives the same value. -/
private theorem exists_forall_sub_orbitIntegral_eq (h : hX.IsMorseSmale) {t : ℝ}
    {α : SmoothForm 𝓘(ℝ, E) M ℝ 1}
    {a : ({q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0} →₀ ℤ) →ₗ[ℤ] ℝ}
    (ha : hX.wittenIntegralOne 𝔬 hf t α = -(a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 0))
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1}) :
    ∃ c, ∀ q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0},
      ∀ y ∈ hX.morseTrajectorySlice p.val.val q.val.val,
        𝔬.augmentationSign q.val * a (Finsupp.single q 1) -
          hX.orbitIntegral (expSMulEquiv 1 f t α) y = c := by
  -- The two trajectories leaving `p` cross the middle levels at `w i`, and end at `b i`.
  obtain ⟨w, b₀, hb, hwmem, hw1, hwinj, hslice₀⟩ :=
    h.exists_morseTrajectorySlice_eq_image_of_morseIndex_eq_one hf
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.val.property) p.property
  let b (i : Fin 2) : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0} :=
    ⟨⟨b₀ i, mem_criticalPoints_iff_mfderiv_eq_zero.2 (hb i).1⟩, (hb i).2⟩
  have hpq (q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}) :
      manifoldMorseIndex 𝓘(ℝ, E) f p.val = manifoldMorseIndex 𝓘(ℝ, E) f q.val + 1 := by
    rw [p.property, q.property]
  have hslice (q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}) :
      hX.morseTrajectorySlice p.val.val q.val.val = w '' {i | b i = q} := by
    rw [hslice₀ _ (ne_of_manifoldMorseIndex_eq_add_one (hpq q))]
    simp [b, Subtype.ext_iff]
  set val : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0} → ℝ :=
    fun q ↦ 𝔬.augmentationSign q.val * a (Finsupp.single q 1)
  set β := expSMulEquiv 1 f t α
  have hcrit (i : Fin 2) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (w i) ≠ 0 :=
    hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet
      (ne_of_manifoldMorseIndex_eq_add_one (hpq (b i))) (hwmem i)
  have hs : hX.indexOneTrajectorySign 𝔬 p (b 1) (w 1) =
      -hX.indexOneTrajectorySign 𝔬 p (b 0) (w 0) := by
    rw [indexOneTrajectorySign_def, indexOneTrajectorySign_def]
    exact trajectorySign_eq_neg_of_notMem_orbit hf (𝔬.coord_mfderiv_chart p.val) _ p.property
      (hpq (b 0)) (hpq (b 1)) (hwmem 0).1 (hwmem 1).1 (hcrit 0) (hcrit 1) hw1
  have hs0 : (hX.indexOneTrajectorySign 𝔬 p (b 0) (w 0) : ℝ) ≠ 0 := by
    rw [indexOneTrajectorySign_def]
    rcases trajectorySign_eq_one_or_eq_neg_one (𝔬.coord_mfderiv_chart p.val)
      (𝔬.coord_mfderiv_chart (b 0).val) h hf (op := 𝔬.orientation p.val) (hpq := hpq (b 0))
      (hwmem 0) with hs | hs <;> rw [hs] <;> simp
  -- Their signs are opposite, so the two terms of the Witten integral give the same value.
  have hp := LinearMap.congr_fun ha (Finsupp.single p 1)
  rw [wittenIntegralOne_single h, finsum_finsum_mem_morseTrajectorySlice hf hwinj hslice
      fun q y ↦ hX.indexOneTrajectorySign 𝔬 p q y * hX.orbitIntegral β y,
    LinearMap.neg_apply, LinearMap.comp_apply, apply_signedMorseBoundaryAt_single_eq_finsum h,
    finsum_finsum_mem_morseTrajectorySlice hf hwinj hslice
      fun q y ↦ hX.indexOneTrajectorySign 𝔬 p q y * val q,
    Fin.sum_univ_two, Fin.sum_univ_two, hs] at hp
  push_cast at hp
  have hvalue : val (b 1) - hX.orbitIntegral β (w 1) = val (b 0) - hX.orbitIntegral β (w 0) :=
    mul_left_cancel₀ hs0 (by linarith)
  refine ⟨val (b 0) - hX.orbitIntegral β (w 0), fun q y hy ↦ ?_⟩
  rw [hslice] at hy
  obtain ⟨i, rfl, rfl⟩ := hy
  fin_cases i
  exacts [rfl, hvalue]

/-- If the Witten integral of `α` is `-(a ∘ ∂)`, integrating `e^{t f} α` backwards to a critical
point `p` of index `1` along any trajectory leaving `p`, from the value `η_q a(q)` at its end,
gives the same value. -/
private theorem sub_orbitIntegral_eq_of_wittenIntegralOne_eq (h : hX.IsMorseSmale) {t : ℝ}
    {α : SmoothForm 𝓘(ℝ, E) M ℝ 1}
    {a : ({q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0} →₀ ℤ) →ₗ[ℤ] ℝ}
    (ha : hX.wittenIntegralOne 𝔬 hf t α = -(a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 0))
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1})
    (q₁ q₂ : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}) {y₁ y₂ : M}
    (hy₁ : y₁ ∈ hX.flow.unstableSet p.val.val ∩ hX.flow.stableSet q₁.val.val)
    (hy₂ : y₂ ∈ hX.flow.unstableSet p.val.val ∩ hX.flow.stableSet q₂.val.val) :
    𝔬.augmentationSign q₁.val * a (Finsupp.single q₁ 1) -
        hX.orbitIntegral (expSMulEquiv 1 f t α) y₁ =
      𝔬.augmentationSign q₂.val * a (Finsupp.single q₂ 1) -
        hX.orbitIntegral (expSMulEquiv 1 f t α) y₂ := by
  obtain ⟨c, hc⟩ := exists_forall_sub_orbitIntegral_eq h ha p
  -- Every trajectory crosses the middle level, and its orbit integral can be computed there.
  have hred {q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}} {y : M}
      (hy : y ∈ hX.flow.unstableSet p.val.val ∩ hX.flow.stableSet q.val.val) :
      𝔬.augmentationSign q.val * a (Finsupp.single q 1) -
        hX.orbitIntegral (expSMulEquiv 1 f t α) y = c := by
    obtain ⟨s, hs, -⟩ := hX.existsUnique_flow_eq_midpoint_of_mem_unstableSet_inter_stableSet
      (ne_of_manifoldMorseIndex_eq_add_one (by rw [p.property, q.property])) hy
    rw [← orbitIntegral_flow _ s y]
    exact hc q _ (hX.mem_morseTrajectorySlice.2
      ⟨(Flow.apply_mem_unstableSet_iff _ s).2 hy.1, (Flow.apply_mem_stableSet_iff _ s).2 hy.2, hs⟩)
  rw [hred hy₁, hred hy₂]

/-- **Comparison in degree one: primitives of closed forms.** For a Morse–Smale pseudo-gradient on
a compact manifold, let `α` be a `1`-form with `d_t α = 0` whose Witten integral is the Morse
coboundary `-(a ∘ ∂)`. Then `α = d_t g` for a function `g` whose Witten integral is `a`. -/
theorem exists_wittenExtDerivₗ_eq_and_wittenIntegralZero_eq (h : hX.IsMorseSmale) {t : ℝ}
    {α : SmoothForm 𝓘(ℝ, E) M ℝ 1} (hα : wittenExtDerivₗ f t 1 α = 0)
    {a : ({q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0} →₀ ℤ) →ₗ[ℤ] ℝ}
    (ha : hX.wittenIntegralOne 𝔬 hf t α = -(a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 0)) :
    ∃ g, wittenExtDerivₗ f t 0 g = α ∧ 𝔬.wittenIntegralZero t g = a := by
  classical
  -- A primitive `ψ` of `e^{t f} α` with the value `η_q a(q)` at each critical point of index `0`.
  let v (q : M) : ℝ := if hq : ∃ _ : q ∈ criticalPoints 𝓘(ℝ, E) f,
    manifoldMorseIndex 𝓘(ℝ, E) f q = 0 then
      𝔬.augmentationSign ⟨q, hq.1⟩ * a (Finsupp.single ⟨⟨q, hq.1⟩, hq.2⟩ 1) else 0
  have hv (q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}) :
      v q.val.val = 𝔬.augmentationSign q.val * a (Finsupp.single q 1) :=
    dite_eq_left ⟨q.val.property, q.property⟩
  obtain ⟨ψ, hψ, hψv⟩ := h.exists_mextDerivₗ_eq_of_forall_sub_orbitIntegral_eq hf
    (φ := expSMulEquiv 1 f t α) (a := v)
    (by rw [← expSMulEquiv_wittenExtDerivₗ, hα, map_zero])
    fun p q₁ q₂ hp hq₁ hq₂ y₁ hy₁ y₂ hy₂ ↦ by
      have hval := sub_orbitIntegral_eq_of_wittenIntegralOne_eq h ha
        ⟨⟨p, hX.mem_criticalPoints_of_mem_unstableSet hy₁.1⟩, hp⟩
        ⟨⟨q₁, hX.mem_criticalPoints_of_mem_stableSet hy₁.2⟩, hq₁⟩
        ⟨⟨q₂, hX.mem_criticalPoints_of_mem_stableSet hy₂.2⟩, hq₂⟩ hy₁ hy₂
      rwa [← hv, ← hv] at hval
  refine ⟨expSMulEquiv 0 f (-t) ψ, (expSMulEquiv 1 f t).injective ?_, Finsupp.lhom_ext fun q n ↦ ?_⟩
  · rw [expSMulEquiv_wittenExtDerivₗ, ← expSMulEquiv_symm, LinearEquiv.apply_symm_apply, hψ]
  · have hq := hψv q.val.val (mem_criticalPoints_iff_mfderiv_eq_zero.1 q.val.property) q.property
    have hψq : (expSMulEquiv 0 f (-t) ψ).val q.val.val 0 =
        Real.exp (-(t * f q.val.val)) * ψ.val q.val.val 0 := by
      simp [coe_expSMulEquiv]
    rw [𝔬.wittenIntegralZero_single, hψq, hq, hv, ← Finsupp.smul_single_one q n, map_zsmul,
      zsmul_eq_mul]
    -- `e^{t f} e^{-t f} = 1` and `η_q² = 1`.
    have he : Real.exp (t * f q.val.val) * Real.exp (-(t * f q.val.val)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (n * (𝔬.augmentationSign q.val : ℝ) * 𝔬.augmentationSign q.val *
        a (Finsupp.single q 1)) * he +
      (n * a (Finsupp.single q 1)) * 𝔬.augmentationSign_mul_self (R := ℝ) q.property

/-- **Comparison in degree one: exactness.** For every Morse function on a compact manifold, every
Morse–Smale adapted pseudo-gradient, all orientation data and every `t`, a `1`-form `α` with
`d_t α = 0` is exact for the Witten differential, `α = d_t g`, exactly when its Witten integral
`I_t α` is a Morse coboundary `a ∘ ∂`. -/
theorem exists_wittenExtDerivₗ_eq_iff_exists_wittenIntegralOne_eq_comp (h : hX.IsMorseSmale) {t : ℝ}
    {α : SmoothForm 𝓘(ℝ, E) M ℝ 1} (hα : wittenExtDerivₗ f t 1 α = 0) :
    (∃ g, wittenExtDerivₗ f t 0 g = α) ↔
      ∃ a, hX.wittenIntegralOne 𝔬 hf t α = a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨-𝔬.wittenIntegralZero t g, by
      rw [wittenIntegralOne_wittenExtDerivₗ h, LinearMap.neg_comp]⟩
  · rintro ⟨a, ha⟩
    obtain ⟨g, hg, -⟩ := exists_wittenExtDerivₗ_eq_and_wittenIntegralZero_eq (a := -a) h hα
      (by rw [ha, LinearMap.neg_comp, neg_neg])
    exact ⟨g, hg⟩

end IsAdaptedPseudoGradient

end TauCeti
