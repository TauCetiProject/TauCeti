/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Witten
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.Morse.Boundary.GradedIntegral
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedAugmentation
public import TauCeti.Geometry.Manifold.Morse.Stable.OrbitIntegral
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The Witten integration map in degrees zero and one

Helffer and Sjöstrand compare Witten's deformation `d_t = e^{-t f} d e^{t f}` of the de Rham complex
with the Morse cochain complex through the integration map `I_t(ω)(p) = ∫_{W^u(p)} e^{t f} ω`,
which integrates a form of degree `ind p` against the weight `e^{t f}` over the unstable manifold of
the critical point `p`. This file constructs that map in degrees zero and one, on every compact
manifold, and proves the cochain identity relating them.

**Degree zero.** At a critical point `q` of index `0` the unstable manifold is the point `q`
itself, oriented by the augmentation sign `η_q = ±1` of the orientation data
(`TauCeti.MorseOrientation.augmentationSign`). So in degree zero the integration map needs no
integration theory: it sends a function `g` to the integral Morse cochain
`q ↦ η_q e^{t f(q)} g(q)` of index `0` (`TauCeti.MorseOrientation.wittenIntegralZero`), for every
function `f`, every vector field `X` and all orientation data on any manifold.

**Degree one.** Let `X` be an adapted pseudo-gradient of a Morse function `f` on a compact
manifold. At a critical point `p` of index `1` the unstable manifold is a line through `p`, made of
`p` and of the trajectories leaving it. The integration map sends a `1`-form `α` to the integral
Morse cochain of index `1` whose value at `p` is the sum, over these trajectories, of the integral
of `e^{t f} α` along the trajectory, oriented by the orientation of `W^u(p)` chosen by the
orientation data (`TauCeti.IsAdaptedPseudoGradient.wittenIntegralOne`). The integrals along the
trajectories are the orbit integrals of `TauCeti.Geometry.Manifold.Morse.Stable.OrbitIntegral`,
which converge since the integrands decay exponentially at both ends.

**The cochain identity.** Under the Morse–Smale condition each trajectory leaving `p` ends at a
critical point `q` of index `0`. Since `e^{t f} d_t g = d (e^{t f} g)`, the integral of
`e^{t f} d_t g` along it is the change of `e^{t f} g` from `p` to `q`. The values at the ends `q`
assemble, with the signs of the trajectories, into the value of `I_t g` on the integral Morse
boundary of `p`. The values at `p` cancel, since the augmentation vanishes on boundaries: the two
trajectories leaving `p` run in opposite directions (in the namespace
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`,
`finsum_augmentationSign_mul_signedMorseBoundaryCoeff`). Hence `I_t (d_t g) = -(I_t g) ∘ ∂`
(`TauCeti.IsAdaptedPseudoGradient.wittenIntegralOne_wittenExtDerivₗ`). The sign records that the
boundary coefficients orient the ends of the unstable line opposite to the outward-normal-first
convention of Stokes' theorem; equivalently, `I_t` in degree zero and `-I_t` in degree one commute
with the differentials. On the circle with `f = δ cos (2 (θ - r))` this is
`TauCeti.IsAdaptedPseudoGradient.circleCosTwoWittenIntegralOne_wittenExtDerivₗ`.

## Main definitions

* `TauCeti.MorseOrientation.wittenIntegralZero`: the Witten integration map on functions.
* `TauCeti.IsAdaptedPseudoGradient.indexOneTrajectorySign`: the sign of a trajectory from a
  critical point of index `1` to one of index `0`, measured against the orientation data at its
  start.
* `TauCeti.IsAdaptedPseudoGradient.wittenIntegralOne`: the Witten integration map on `1`-forms.

## Main results

* `TauCeti.MorseOrientation.wittenIntegralZero_single`: its value at a critical point `q` of
  index `0` is `η_q e^{t f(q)} g(q)`.
* `TauCeti.MorseOrientation.wittenIntegralZero_expSMulEquiv_neg_ofFunction_one_single`: it sends
  `e^{-t f}`, which spans the kernel of Witten's differential `d_t` on functions on a connected
  manifold, to the cochain `q ↦ η_q`.
* `TauCeti.MorseOrientation.eq_zero_of_wittenExtDerivₗ_eq_zero_of_wittenIntegralZero_eq_zero`: on a
  connected manifold with a critical point of index `0`, it is injective on the kernel of `d_t`.
* `TauCeti.IsAdaptedPseudoGradient.finsum_mem_indexOneTrajectorySign`: the signs of the
  trajectories from `p` to `q` add up to the augmentation sign of `q` times the boundary
  coefficient.
* `TauCeti.IsAdaptedPseudoGradient.wittenIntegralOne_single`: the value of the integration map on
  `1`-forms at a critical point of index `1`, as a signed sum of orbit integrals.
* `TauCeti.IsAdaptedPseudoGradient.wittenIntegralOne_wittenExtDerivₗ`: the cochain identity
  `I_t (d_t g) = -(I_t g) ∘ ∂`.
* `TauCeti.IsAdaptedPseudoGradient.wittenIntegralZero_comp_signedMorseBoundaryAt_eq_zero`: the
  integral of a function `g` with `d_t g = 0` is a Morse cocycle.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du
  complexe de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340 (the
  comparison of the Witten complex with the Morse complex by integration over the unstable
  manifolds).
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace MorseOrientation

variable (𝔬 : MorseOrientation f X)

/-- **The Witten integration map in degree zero.** For orientation data of the unstable manifolds of
`f` and `t : ℝ`, the linear map sending a function `g` to the integral Morse cochain of index `0`
whose value at a critical point `q` of index `0` is the integral `η_q e^{t f(q)} g(q)` of
`e^{t f} g` over the point `W^u(q) = {q}`, oriented by the augmentation sign `η_q`
(`TauCeti.MorseOrientation.wittenIntegralZero_single`). -/
def wittenIntegralZero (t : ℝ) :
    SmoothForm 𝓘(ℝ, E) M ℝ 0 →ₗ[ℝ]
      (({q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0} →₀ ℤ) →ₗ[ℤ] ℝ) where
  toFun g := Finsupp.llift ℝ ℤ ℝ _ fun q ↦
    𝔬.augmentationSign q.val * (Real.exp (t * f q.val.val) * g.val q.val.val 0)
  map_add' g h := by
    rw [← map_add]
    congr 1
    funext q
    simp [mul_add]
  map_smul' c g := by
    rw [← map_smul]
    congr 1
    funext q
    simp [mul_left_comm]

/-- The Witten integration map in degree zero at a critical point `q` of index `0`: the value of
`e^{t f} g` at `q`, weighted by the augmentation sign of `q`. -/
@[simp]
theorem wittenIntegralZero_single (t : ℝ) (g : SmoothForm 𝓘(ℝ, E) M ℝ 0)
    (q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}) (n : ℤ) :
    𝔬.wittenIntegralZero t g (Finsupp.single q n) =
      n * (𝔬.augmentationSign q.val * (Real.exp (t * f q.val.val) * g.val q.val.val 0)) := by
  simp [wittenIntegralZero, Finsupp.llift_apply, zsmul_eq_mul]

section Witten

variable {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (𝔬 : MorseOrientation (⇑f) X)

/-- The Witten integration map in degree zero sends `e^{-t f}` to the cochain `q ↦ η_q` of
augmentation signs at the critical points of index `0`. -/
theorem wittenIntegralZero_expSMulEquiv_neg_ofFunction_one_single (t : ℝ)
    (q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}) (n : ℤ) :
    𝔬.wittenIntegralZero t (expSMulEquiv 0 f (-t) (SmoothForm.ofFunction (ContMDiffMap.const 1)))
      (Finsupp.single q n) = n * 𝔬.augmentationSign q.val := by
  rw [wittenIntegralZero_single]
  simp only [coe_expSMulEquiv, _root_.smul_apply, SmoothForm.coe_ofFunction,
    RoughForm.ofFunction_apply, ContMDiffMap.const_apply, smul_eq_mul, mul_one, ← Real.exp_add,
    neg_mul, add_neg_cancel, Real.exp_zero]

/-- **The Witten integration map in degree zero is injective on the kernel of `d_t`.** On a
connected manifold with a critical point `q` of index `0`, a function `g` with `d_t g = 0` whose
Witten integral vanishes is zero: `g` is a multiple `c e^{-t f}`, and its integral at `q` is
`c η_q`. -/
theorem eq_zero_of_wittenExtDerivₗ_eq_zero_of_wittenIntegralZero_eq_zero [IsManifold 𝓘(ℝ, E) 2 M]
    [PreconnectedSpace M]
    (q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}) {t : ℝ}
    {g : SmoothForm 𝓘(ℝ, E) M ℝ 0} (hg : wittenExtDerivₗ f t 0 g = 0)
    (hI : 𝔬.wittenIntegralZero t g = 0) : g = 0 := by
  obtain ⟨c, rfl⟩ := (wittenExtDerivₗ_apply_eq_zero_iff_exists_eq_smul g).1 hg
  have h := LinearMap.congr_fun hI (Finsupp.single q 1)
  rw [map_smul, LinearMap.smul_apply, wittenIntegralZero_expSMulEquiv_neg_ofFunction_one_single,
    LinearMap.zero_apply, Int.cast_one, one_mul, smul_eq_mul, mul_eq_zero] at h
  have hη := 𝔬.augmentationSign_mul_self (R := ℝ) q.property
  rcases h with rfl | h
  · rw [zero_smul]
  · rw [h, zero_mul] at hη
    exact absurd hη zero_ne_one

end Witten

end MorseOrientation

/-! ### The integration map in degree one -/

namespace IsAdaptedPseudoGradient

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hX : IsAdaptedPseudoGradient (⇑f) X) (𝔬 : MorseOrientation (⇑f) X)
  (hf : IsMorse 𝓘(ℝ, E) f)

/-- The sign of a trajectory from a critical point `p` of index `1` to a critical point `q` of
index `0` through `y`, measured against the orientation `𝔬` of `W^u(p)` at `p` and the positive
orientation of the point `W^u(q)`, that of the empty basis. It is `1` when `𝔬` orients `W^u(p)`
in the direction in which `f` increases, against the flow, and `-1` when it orients it along the
flow (`TauCeti.IsAdaptedPseudoGradient.trajectorySign_eq_signBasis`). -/
def indexOneTrajectorySign
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1})
    (q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}) (y : M) : ℤ :=
  hX.trajectorySign (𝔬.chart p.val) (𝔬.chart q.val) (𝔬.orientation p.val)
    (Module.finBasisOfFinrankEq ℝ _ (𝔬.chart q.val).finrank_negativeWeight_fun).orientation
    (by rw [p.property, q.property]) y

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The sign of a trajectory from a critical point of index `1` to one of index `0` is the
trajectory sign against the orientation of `W^u(p)` chosen by `𝔬` and the orientation of the empty
basis at `q`. -/
theorem indexOneTrajectorySign_def
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1})
    (q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}) (y : M) :
    hX.indexOneTrajectorySign 𝔬 p q y =
      hX.trajectorySign (𝔬.chart p.val) (𝔬.chart q.val) (𝔬.orientation p.val)
        (Module.finBasisOfFinrankEq ℝ _ (𝔬.chart q.val).finrank_negativeWeight_fun).orientation
        (by rw [p.property, q.property]) y :=
  (rfl)

/-- **The Witten integration map in degree one.** For an adapted pseudo-gradient of a Morse
function `f`, orientation data of its unstable manifolds and `t : ℝ`, the linear map sending a
`1`-form `α` to the integral Morse cochain of index `1` whose value at a critical point `p` of
index `1` is the sum, over the critical points `q` of index `0` and the trajectories from `p` to
`q`, of the integral of `e^{t f} α` along the trajectory, oriented by `𝔬`: the orbit integral
`TauCeti.IsAdaptedPseudoGradient.orbitIntegral` through the point `y` where the trajectory crosses
the middle level, which integrates along the flow, times the opposite of the sign
`TauCeti.IsAdaptedPseudoGradient.indexOneTrajectorySign`, which compares `𝔬` with the direction
against the flow (`TauCeti.IsAdaptedPseudoGradient.wittenIntegralOne_single`).

Apart from `p`, the unstable manifold `W^u(p)` is made of two trajectories leaving `p`. Under the
Morse–Smale condition each of them ends at a critical point of index `0`, so the value at `p` is
the integral of `e^{t f} α` over `W^u(p)`, oriented by `𝔬`. -/
def wittenIntegralOne (t : ℝ) :
    SmoothForm 𝓘(ℝ, E) M ℝ 1 →ₗ[ℝ]
      (({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1} →₀ ℤ) →ₗ[ℤ] ℝ) :=
  (Finsupp.llift ℝ ℤ ℝ _).toLinearMap ∘ₗ LinearMap.pi fun p ↦
    -∑ᶠ (q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}),
      ∑ᶠ y ∈ hX.morseTrajectorySlice p.val.val q.val.val,
        (hX.indexOneTrajectorySign 𝔬 p q y : ℝ) •
          (hX.orbitIntegralₗ hf y ∘ₗ (expSMulEquiv 1 f t).toLinearMap)

variable {hX 𝔬 hf}

/-- **The Witten integration map in degree one at a critical point `p` of index `1`.** Under the
Morse–Smale condition, it is minus the sum, over the critical points `q` of index `0` and the
trajectories from `p` to `q`, of the sign of the trajectory times the orbit integral of
`e^{t f} α` through its point `y` on the middle level. -/
theorem wittenIntegralOne_single (h : hX.IsMorseSmale) (t : ℝ) (α : SmoothForm 𝓘(ℝ, E) M ℝ 1)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1}) (n : ℤ) :
    hX.wittenIntegralOne 𝔬 hf t α (Finsupp.single p n) =
      n * -∑ᶠ (q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}),
        ∑ᶠ y ∈ hX.morseTrajectorySlice p.val.val q.val.val,
          (hX.indexOneTrajectorySign 𝔬 p q y : ℝ) *
            hX.orbitIntegral (expSMulEquiv 1 f t α) y := by
  classical
  have := hf.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}
  have hS (q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}) :=
    h.finite_morseTrajectorySlice hf (p := p.val.val) (q := q.val.val)
      (by rw [p.property, q.property])
  simp only [wittenIntegralOne, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply, Finsupp.llift_apply, Finsupp.lift_apply, LinearMap.pi_apply,
    zsmul_eq_mul]
  rw [Finsupp.sum_single_index (by simp)]
  congr 1
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.neg_apply,
    LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [finsum_mem_eq_finite_toFinset_sum _ (hS q), finsum_mem_eq_finite_toFinset_sum _ (hS q),
    LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    orbitIntegralₗ_apply, smul_eq_mul]

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The signs of the trajectories from `p` to a critical point `q` of index `0`, measured against
the positive orientation at `q`, add up to the boundary coefficient of `q` in the boundary of `p`
times the augmentation sign of `q`. -/
theorem finsum_mem_indexOneTrajectorySign
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1})
    (q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}) :
    ∑ᶠ y ∈ hX.morseTrajectorySlice p.val.val q.val.val, hX.indexOneTrajectorySign 𝔬 p q y =
      𝔬.augmentationSign q.val * hX.signedMorseBoundaryCoeff 𝔬 p.val q.val := by
  have hpq : manifoldMorseIndex 𝓘(ℝ, E) f p.val = manifoldMorseIndex 𝓘(ℝ, E) f q.val + 1 := by
    rw [p.property, q.property]
  rw [𝔬.augmentationSign_of_morseIndex_eq_zero q.property,
    signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpq, signedTrajectoryCount_def,
    mul_finsum_mem]
  exact finsum_mem_congr rfl fun y _ ↦ by
    rw [indexOneTrajectorySign_def]
    exact (signBasis_mul_trajectorySign _ _).symm

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The boundary coefficients of a critical point, weighted by the augmentation signs, add up to
zero over the critical points of index `0`, the only ones with a nonzero augmentation sign. -/
private theorem sum_augmentationSign_mul_signedMorseBoundaryCoeff_eq_zero (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) [Fintype (criticalPoints 𝓘(ℝ, E) f)] (p : criticalPoints 𝓘(ℝ, E) f) :
    ∑ q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0},
      𝔬.augmentationSign q.val * hX.signedMorseBoundaryCoeff 𝔬 p q.val = 0 := by
  classical
  have h0 := h.finsum_augmentationSign_mul_signedMorseBoundaryCoeff hf 𝔬 p
  rw [finsum_eq_sum_of_fintype, ← Fintype.sum_subtype_add_sum_subtype
    (fun q : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f q = 0)] at h0
  have hne : ∑ q : {q : criticalPoints 𝓘(ℝ, E) f // ¬manifoldMorseIndex 𝓘(ℝ, E) f q = 0},
      𝔬.augmentationSign q.val * hX.signedMorseBoundaryCoeff 𝔬 p q.val = 0 :=
    Finset.sum_eq_zero fun q _ ↦ by
      rw [𝔬.augmentationSign_of_morseIndex_ne_zero q.property, zero_mul]
  rwa [hne, add_zero] at h0

/-- **The cochain identity of the Witten integration map in degree zero.** For an adapted
pseudo-gradient of a Morse function satisfying the Morse–Smale condition and all orientation data,
the Witten integration maps intertwine the Witten differential `d_t` with the integral Morse
coboundary `δa = a ∘ ∂` up to sign: `I_t (d_t g) = -(I_t g) ∘ ∂` for every function `g`. -/
theorem wittenIntegralOne_wittenExtDerivₗ (h : hX.IsMorseSmale) (t : ℝ)
    (g : SmoothForm 𝓘(ℝ, E) M ℝ 0) :
    hX.wittenIntegralOne 𝔬 hf t (wittenExtDerivₗ f t 0 g) =
      -(𝔬.wittenIntegralZero t g ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 0) := by
  classical
  have := hf.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite ↥(criticalPoints 𝓘(ℝ, E) f)
  have hψ (z : M) : (expSMulEquiv 0 f t g).val z 0 = Real.exp (t * f z) * g.val z 0 := by
    simp [coe_expSMulEquiv]
  refine Finsupp.lhom_ext fun p n ↦ ?_
  rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul]
  congr 1
  rw [wittenIntegralOne_single h, expSMulEquiv_wittenExtDerivₗ, LinearMap.neg_apply,
    LinearMap.comp_apply, apply_signedMorseBoundaryAt_single, Int.cast_one, one_mul]
  -- Along each trajectory from `p` to `q`, the orbit integral of `d (e^{t f} g)` is the change of
  -- `e^{t f} g`, and the signs of these trajectories add up to `η_q` times the coefficient.
  have hval (q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}) :
      ∑ᶠ y ∈ hX.morseTrajectorySlice p.val.val q.val.val,
          (hX.indexOneTrajectorySign 𝔬 p q y : ℝ) *
            hX.orbitIntegral (mextDerivₗ 𝓘(ℝ, E) 0 (expSMulEquiv 0 f t g)) y =
        (𝔬.augmentationSign q.val * hX.signedMorseBoundaryCoeff 𝔬 p.val q.val : ℤ) *
          ((expSMulEquiv 0 f t g).val q.val.val 0 - (expSMulEquiv 0 f t g).val p.val.val 0) := by
    have hpq : manifoldMorseIndex 𝓘(ℝ, E) f p.val = manifoldMorseIndex 𝓘(ℝ, E) f q.val + 1 := by
      rw [p.property, q.property]
    rw [finsum_mem_congr rfl fun y hy ↦ by
        rw [orbitIntegral_mextDerivₗ hf _ (hX.morseTrajectorySlice_subset _ _ hy)],
      ← finsum_mem_mul, ← finsum_mem_indexOneTrajectorySign]
    have hcast := (Int.castAddHom ℝ).map_finsum_mem (hX.indexOneTrajectorySign 𝔬 p q)
      (h.finite_morseTrajectorySlice hf hpq)
    simp only [Int.coe_castAddHom] at hcast
    rw [hcast]
  -- The coefficients weighted by the augmentation signs add up to zero.
  have hzero : ∑ q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0},
      ((𝔬.augmentationSign q.val * hX.signedMorseBoundaryCoeff 𝔬 p.val q.val : ℤ) : ℝ) = 0 := by
    exact_mod_cast sum_augmentationSign_mul_signedMorseBoundaryCoeff_eq_zero h hf p.val
  simp only [hval, finsum_eq_sum_of_fintype, MorseOrientation.wittenIntegralZero_single, hψ,
    mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hzero, zero_mul, sub_zero, neg_inj]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  push_cast
  ring

/-- **The Witten integral of a `d_t`-closed function is a Morse cocycle.** Under the Morse–Smale
condition, if `d_t g = 0`, then `(I_t g) ∘ ∂ = 0`. -/
theorem wittenIntegralZero_comp_signedMorseBoundaryAt_eq_zero (h : hX.IsMorseSmale) {t : ℝ}
    {g : SmoothForm 𝓘(ℝ, E) M ℝ 0} (hg : wittenExtDerivₗ f t 0 g = 0) :
    𝔬.wittenIntegralZero t g ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 0 = 0 := by
  rw [← neg_eq_zero, ← wittenIntegralOne_wittenExtDerivₗ h, hg, map_zero]

end IsAdaptedPseudoGradient

end TauCeti
