/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Broken.Sign
public import TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral
import TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.Differential
import TauCeti.Data.Set.Card

/-!
# The Witten integral of a closed one-form is a Morse cocycle

Let `f` be a Morse function on a compact manifold `M`, `X` an adapted pseudo-gradient satisfying the
Morse–Smale condition, and `d_t = e^{-t f} d e^{t f}` Witten's deformation of the exterior
derivative. The integration map `I_t` of Helffer and Sjöstrand sends a `1`-form `α` to the Morse
cochain whose value at a critical point of index `1` is the integral of `e^{t f} α` over its
unstable manifold (`TauCeti.IsAdaptedPseudoGradient.wittenIntegralOne`). This file proves that if
`d_t α = 0`, then `I_t α` is a cocycle: `(I_t α) ∘ ∂ = 0`
(`TauCeti.IsAdaptedPseudoGradient.wittenIntegralOne_comp_signedMorseBoundaryAt_eq_zero`). With the
cochain identity `I_t (d_t g) = -(I_t g) ∘ ∂`
(`TauCeti.IsAdaptedPseudoGradient.wittenIntegralOne_wittenExtDerivₗ`), `I_t` therefore sends
`d_t`-closed `1`-forms to cocycles and `d_t`-exact ones to coboundaries. Neither an orientation nor
connectedness of `M` is needed.

The cocycle identity at a critical point `p` of index `2` is Stokes' theorem for the closed form
`φ = e^{t f} α` on the unstable manifold of `p`, which holds in every degree
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.unstableIntegral_mextDerivₗ`). It is proved here
without integrating over surfaces.

* **Homotopy invariance.** Since `φ` is closed, its integral along a trajectory only depends on the
  homotopy class of the path the trajectory traces
  (`TauCeti.IsAdaptedPseudoGradient.orbitIntegral_eq_pathClassIntegral`). So the sum of the
  integrals of `φ` along the two components of a broken trajectory from `p` to a critical point `q`
  of index `0` only depends on the class of the concatenated path.
* **Cancellation of broken trajectories.** Within each homotopy class of paths, the signs of the
  broken trajectories from `p` to `q` sum to zero. So these sums of two integrals, weighted by the
  signs, add up to zero
  (`IsMorseSmale.finsum_mem_brokenTrajectorySign_mul_orbitIntegral_add_eq_zero`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`).
* **The augmentation.** Add this up over `q` with the augmentation signs. The integrals along the
  first components drop out, since the augmentation vanishes on the boundary of every critical point
  of index `1`. The integrals along the second components give `-(I_t α)(∂ p)`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmale.finsum_mem_brokenTrajectorySign_mul_orbitIntegral_add_eq_zero`: the signed integrals
  of a closed `1`-form along the broken index-two trajectories between two critical points cancel.
* `wittenIntegralOne_comp_signedMorseBoundaryAt_eq_zero`: the Witten integral of a `1`-form `α` with
  `d_t α = 0` is a Morse cocycle.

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
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

section BrokenTrajectories

variable {f : M → ℝ} {hX : IsAdaptedPseudoGradient f X}

/-- **The integrals of a closed form along broken trajectories cancel.** For a Morse–Smale
pseudo-gradient, a closed `1`-form `φ` and critical points `p` and `r`, the sum over the broken
index-two trajectories from `p` to `r` of their signs times the integral of `φ` along both
components vanishes: the integral only depends on the homotopy class of the concatenated path. -/
theorem IsMorseSmale.finsum_mem_brokenTrajectorySign_mul_orbitIntegral_add_eq_zero
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (𝔬 : MorseOrientation f X)
    {φ : SmoothForm 𝓘(ℝ, E) M ℝ 1} (hφ : φ ∈ closedForms 𝓘(ℝ, E) M 1)
    (p r : criticalPoints 𝓘(ℝ, E) f) :
    ∑ᶠ x ∈ hX.morseBrokenTrajectorySet p r, (hX.brokenTrajectorySign 𝔬 p r x : ℝ) *
      (hX.orbitIntegral φ x.2.1 + hX.orbitIntegral φ x.2.2) = 0 := by
  rw [← finsum_set_coe_eq_finsum_mem (hX.morseBrokenTrajectorySet p r),
    ← h.finsum_brokenTrajectorySign_smul_apply_brokenTrajectoryPathClass_eq_zero hf 𝔬 p r
      (pathClassIntegral (φ : RoughForm 𝓘(ℝ, E) M ℝ 1))]
  refine finsum_congr fun x ↦ ?_
  obtain ⟨-, -, hy, hz⟩ := hX.mem_morseBrokenTrajectorySet.1 x.property
  have hy' := hX.mem_morseTrajectorySlice.1 hy
  have hz' := hX.mem_morseTrajectorySlice.1 hz
  rw [brokenTrajectoryPathClass_def, pathClassIntegral_trans, trajectoryPathClass_def,
    trajectoryPathClass_def, orbitIntegral_eq_pathClassIntegral hf hφ hy'.1 hy'.2.1,
    orbitIntegral_eq_pathClassIntegral hf hφ hz'.1 hz'.2.1, zsmul_eq_mul]

variable (hX) in
/-- The sum of a function `u` over the trajectories from `p` to `q`, weighted by their signs when
`ind p = ind q + 1`, and `0` otherwise. For `u = 1` it is the boundary coefficient. -/
private def weightedCoeff (𝔬 : MorseOrientation f X) (u : M → ℝ) (p q : criticalPoints 𝓘(ℝ, E) f) :
    ℝ :=
  ∑ᶠ y ∈ hX.morseTrajectorySlice p q,
    (if hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 then
      (hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq y : ℝ)
    else 0) * u y

/-- The defining formula of the weighted coefficient. -/
private theorem weightedCoeff_def (𝔬 : MorseOrientation f X) (u : M → ℝ)
    (p q : criticalPoints 𝓘(ℝ, E) f) :
    hX.weightedCoeff 𝔬 u p q = ∑ᶠ y ∈ hX.morseTrajectorySlice p q,
      (if hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 then
        (hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq y : ℝ)
      else 0) * u y :=
  rfl

/-- The weighted coefficient vanishes unless the index drops by one. -/
private theorem weightedCoeff_eq_zero {𝔬 : MorseOrientation f X} {u : M → ℝ}
    {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : ¬manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) :
    hX.weightedCoeff 𝔬 u p q = 0 :=
  finsum_mem_eq_zero_of_forall_eq_zero fun y _ ↦ by rw [dite_eq_right hpq, zero_mul]

/-- For the weight `1`, the weighted coefficient is the boundary coefficient. -/
private theorem weightedCoeff_one (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (𝔬 : MorseOrientation f X) (p q : criticalPoints 𝓘(ℝ, E) f) :
    hX.weightedCoeff 𝔬 (fun _ ↦ 1) p q = hX.signedMorseBoundaryCoeff 𝔬 p q := by
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · rw [signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpq, signedTrajectoryCount_def,
      ← Int.coe_castAddHom,
      (Int.castAddHom ℝ).map_finsum_mem _ (h.finite_morseTrajectorySlice hf hpq)]
    exact finsum_mem_congr rfl fun y _ ↦ by rw [dite_eq_left hpq, mul_one, Int.coe_castAddHom]
  · rw [weightedCoeff_eq_zero hpq, signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hpq,
      Int.cast_zero]

/-- The products `u y₁ * v y₂` over the broken trajectories `(q, y₁, y₂)` from `p` to `r`, weighted
by their signs, sum to the matrix product of the weighted coefficients. -/
private theorem finsum_mem_brokenTrajectorySign_mul_mul [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (𝔬 : MorseOrientation f X) (u v : M → ℝ)
    (p r : criticalPoints 𝓘(ℝ, E) f) :
    ∑ᶠ x ∈ hX.morseBrokenTrajectorySet p r,
        (hX.brokenTrajectorySign 𝔬 p r x : ℝ) * (u x.2.1 * v x.2.2) =
      ∑ q, hX.weightedCoeff 𝔬 u p q * hX.weightedCoeff 𝔬 v q r := by
  rw [← finsum_mem_setOf_and_and_mem_and_mem
    (P := fun q : criticalPoints 𝓘(ℝ, E) f ↦
      manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    (Q := fun q ↦ manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
    (fun _ ↦ h.finite_morseTrajectorySlice hf) (fun _ ↦ h.finite_morseTrajectorySlice hf)
    (fun _ _ ↦ weightedCoeff_def ..) (fun _ ↦ weightedCoeff_eq_zero)
    (fun _ _ ↦ weightedCoeff_def ..) (fun _ ↦ weightedCoeff_eq_zero)]
  refine finsum_mem_congr (Set.ext fun _ ↦ hX.mem_morseBrokenTrajectorySet) fun x hx ↦ ?_
  rw [brokenTrajectorySign_of_morseIndex_eq_add_one hx.1 hx.2.1, dite_eq_left hx.1,
    dite_eq_left hx.2.1, Int.cast_mul, mul_mul_mul_comm]

/-- Between critical points `p` and `r`, the signed orbit integrals of a closed form, composed on
either side with the boundary coefficients, cancel. -/
private theorem sum_weightedCoeff_orbitIntegral_eq_zero [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (𝔬 : MorseOrientation f X)
    {φ : SmoothForm 𝓘(ℝ, E) M ℝ 1} (hφ : φ ∈ closedForms 𝓘(ℝ, E) M 1)
    (p r : criticalPoints 𝓘(ℝ, E) f) :
    ∑ q, hX.weightedCoeff 𝔬 (hX.orbitIntegral φ) p q * hX.signedMorseBoundaryCoeff 𝔬 q r +
      ∑ q, hX.signedMorseBoundaryCoeff 𝔬 p q * hX.weightedCoeff 𝔬 (hX.orbitIntegral φ) q r = 0 := by
  simp only [← weightedCoeff_one h hf]
  rw [← finsum_mem_brokenTrajectorySign_mul_mul h hf,
    ← finsum_mem_brokenTrajectorySign_mul_mul h hf,
    ← finsum_mem_add_distrib (h.finite_morseBrokenTrajectorySet hf p r),
    ← h.finsum_mem_brokenTrajectorySign_mul_orbitIntegral_add_eq_zero hf 𝔬 hφ p r]
  exact finsum_mem_congr rfl fun x _ ↦ by ring

/-- Summed over the critical points `q` of index `0` with their augmentation signs, the signed orbit
integrals of a closed form from the critical points `r` to `q` vanish on the boundary of `p`. -/
private theorem sum_signedMorseBoundaryCoeff_mul_sum_eq_zero [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (𝔬 : MorseOrientation f X)
    {φ : SmoothForm 𝓘(ℝ, E) M ℝ 1} (hφ : φ ∈ closedForms 𝓘(ℝ, E) M 1)
    (p : criticalPoints 𝓘(ℝ, E) f) :
    ∑ r, hX.signedMorseBoundaryCoeff 𝔬 p r *
      ∑ q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0},
        𝔬.augmentationSign q.val * hX.weightedCoeff 𝔬 (hX.orbitIntegral φ) r q.val = 0 := by
  -- The other half of the cancellation vanishes, since the augmentation vanishes on boundaries.
  have hzero (r : criticalPoints 𝓘(ℝ, E) f) :
      ∑ q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0},
        (𝔬.augmentationSign q.val : ℝ) * hX.signedMorseBoundaryCoeff 𝔬 r q.val = 0 := by
    exact_mod_cast h.sum_augmentationSign_mul_signedMorseBoundaryCoeff_eq_zero hf 𝔬 r
  have hhalf : ∑ q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0},
      (𝔬.augmentationSign q.val : ℝ) *
        ∑ r, hX.weightedCoeff 𝔬 (hX.orbitIntegral φ) p r *
          hX.signedMorseBoundaryCoeff 𝔬 r q.val = 0 := by
    simp only [Finset.mul_sum, mul_left_comm (𝔬.augmentationSign _ : ℝ)]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hzero, mul_zero, Finset.sum_const_zero]
  simp only [Finset.mul_sum, mul_left_comm _ (𝔬.augmentationSign _ : ℝ)]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  refine (add_eq_right.2 hhalf).symm.trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [← mul_add, sum_weightedCoeff_orbitIntegral_eq_zero h hf 𝔬 hφ, mul_zero]

end BrokenTrajectories

variable {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {hX : IsAdaptedPseudoGradient (⇑f) X}
  {𝔬 : MorseOrientation (⇑f) X} {hf : IsMorse 𝓘(ℝ, E) f}

/-- The Witten integral at a critical point `p` of index `1` in terms of the weighted coefficients
from `p` to the critical points of index `0`. -/
private theorem wittenIntegralOne_single_one_eq_neg_sum [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    (h : hX.IsMorseSmale) (t : ℝ) (α : SmoothForm 𝓘(ℝ, E) M ℝ 1)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1}) :
    hX.wittenIntegralOne 𝔬 hf t α (Finsupp.single p 1) =
      -∑ q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0},
        𝔬.augmentationSign q.val *
          hX.weightedCoeff 𝔬 (hX.orbitIntegral (expSMulEquiv 1 f t α)) p.val q.val := by
  rw [wittenIntegralOne_single h, Int.cast_one, one_mul, finsum_eq_sum_of_fintype]
  refine congrArg _ (Finset.sum_congr rfl fun q _ ↦ ?_)
  have hpq : manifoldMorseIndex 𝓘(ℝ, E) f p.val = manifoldMorseIndex 𝓘(ℝ, E) f q.val + 1 := by
    rw [p.property, q.property]
  rw [weightedCoeff, mul_finsum_mem]
  refine finsum_mem_congr rfl fun y _ ↦ ?_
  rw [indexOneTrajectorySign_eq_augmentationSign_mul_trajectorySign, dite_eq_left hpq,
    Int.cast_mul, mul_assoc]

/-- **The Witten integral of a `d_t`-closed `1`-form is a Morse cocycle.** For an adapted
pseudo-gradient of a Morse function satisfying the Morse–Smale condition and all orientation data,
if `d_t α = 0`, then `(I_t α) ∘ ∂ = 0`. -/
theorem wittenIntegralOne_comp_signedMorseBoundaryAt_eq_zero (h : hX.IsMorseSmale) {t : ℝ}
    {α : SmoothForm 𝓘(ℝ, E) M ℝ 1} (hα : wittenExtDerivₗ f t 1 α = 0) :
    hX.wittenIntegralOne 𝔬 hf t α ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 1 = 0 := by
  classical
  have := hf.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f)
  set φ := expSMulEquiv 1 f t α with hφ
  have hclosed : φ ∈ closedForms 𝓘(ℝ, E) M 1 := (expSMulEquiv_mem_closedForms_iff f t α).2 hα
  refine Finsupp.lhom_ext fun p n ↦ ?_
  suffices hp : hX.wittenIntegralOne 𝔬 hf t α
      (hX.signedMorseBoundaryAt 𝔬 hf ℤ 1 (Finsupp.single p 1)) = 0 by
    rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul, LinearMap.zero_apply,
      LinearMap.comp_apply, hp]
  rw [apply_signedMorseBoundaryAt_single, finsum_eq_sum_of_fintype]
  simp only [wittenIntegralOne_single_one_eq_neg_sum h, ← hφ, neg_mul, Finset.sum_neg_distrib]
  -- Only the critical points of index `1` contribute to the sum over all critical points.
  rw [neg_eq_zero, ← sum_signedMorseBoundaryCoeff_mul_sum_eq_zero h hf 𝔬 hclosed p.val,
    ← Fintype.sum_subtype_add_sum_subtype
      (fun r : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f r = 1)]
  rw [Fintype.sum_eq_zero (fun r : {r : criticalPoints 𝓘(ℝ, E) f //
    ¬manifoldMorseIndex 𝓘(ℝ, E) f r = 1} ↦ _) fun r ↦ ?_, add_zero]
  · exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  · rw [signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one fun hr ↦ r.property (by
      rw [p.property] at hr; omega), Int.cast_zero, zero_mul]

end IsAdaptedPseudoGradient

end TauCeti
