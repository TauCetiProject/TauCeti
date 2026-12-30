/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
public import TauCeti.LinearAlgebra.Orientation.LinearMapSign

/-!
# The orientation sign of a map at a point

Let `f : M → N` be a map between real manifolds of the same finite dimension, with orientations
`o` of `M` and `o'` of `N`. The *orientation sign* of `f` at `x` is `1` where `f` preserves the
orientations, `-1` where it reverses them, and `0` where its manifold derivative is not invertible.
It is the local contribution of a preimage to the mapping degree [Lee, Ch. 17, Degree Theory;
Milnor, §5].

The orientation sign vanishes where the derivative is singular rather than being forced to `±1`.
With this convention reversing either orientation negates the sign unconditionally, and the sign of
a composite of differentiable maps is the product of the signs.

## Main definitions

* `TauCeti.Manifold.Orientation.orientationSign o o' f x`: the local orientation sign of `f` at
  `x`.

## Main results

* `TauCeti.Manifold.Orientation.orientationSign_eq_one_iff`,
  `TauCeti.Manifold.Orientation.orientationSign_eq_neg_one_iff`,
  `TauCeti.Manifold.Orientation.orientationSign_eq_zero_iff`: the sign is `1`, `-1` or `0` exactly
  where `f` preserves orientations, reverses them, or has singular derivative.
* `TauCeti.Manifold.Orientation.orientationSign_eq_linearMapSign`: the orientation sign is the sign
  of the derivative as a linear map between oriented tangent spaces.
* `TauCeti.Manifold.Orientation.orientationSign_comp`: the orientation sign of a composite of
  differentiable maps is the product of the orientation signs.
* `TauCeti.Manifold.Orientation.orientationSign_self_eq`: the sign of a self-map of a
  preconnected manifold is independent of the common orientation.
* `IsLocalDiffeomorphAt.orientationSign_comp`, `Diffeomorph.orientationSign_comp_diffeomorph`:
  precomposing an arbitrary map with a `C^n` local diffeomorphism or diffeomorphism (`n ≠ 0`)
  multiplies the orientation sign.
* `TauCeti.Manifold.Orientation.orientationSign_eq_one_or_eq_neg_one_of_isRegularPoint`: at a
  regular point the orientation sign is `1` or `-1`.
* `TauCeti.Manifold.Orientation.eventually_orientationSign_eq`: the orientation sign is constant
  near a point where the map is `C¹` with invertible derivative.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 17, section Degree Theory.
* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5.
-/

public section

noncomputable section

open Function
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J 1 N]
  {E'' H'' P : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace P]
  [ChartedSpace H'' P] [IsManifold K 1 P]
  {ι : Type*} [Fintype ι]

namespace Manifold.Orientation

variable {o : Manifold.Orientation I M ι} {o' : Manifold.Orientation J N ι}
  {o'' : Manifold.Orientation K P ι} {f : M → N} {g : N → P} {x : M}

open scoped Classical in
/-- The orientation sign of `f` at `x` with respect to orientations `o` of the source and `o'` of
the target: `1` where `f` preserves orientations, `-1` where it reverses them, and `0` where the
manifold derivative of `f` at `x` is not invertible. -/
def orientationSign (o : Manifold.Orientation I M ι) (o' : Manifold.Orientation J N ι)
    (f : M → N) (x : M) : ℤ :=
  if IsOrientationPreservingAt o o' f x then 1
  else if IsOrientationReversingAt o o' f x then -1 else 0

open scoped Classical in
/-- The defining case split of `orientationSign`: `1` where `f` preserves the orientations, `-1`
where it reverses them, and `0` otherwise. -/
theorem orientationSign_def : orientationSign o o' f x =
    if IsOrientationPreservingAt o o' f x then 1
    else if IsOrientationReversingAt o o' f x then -1 else 0 :=
  (rfl)

theorem orientationSign_of_isOrientationPreservingAt (h : IsOrientationPreservingAt o o' f x) :
    orientationSign o o' f x = 1 := by
  simp [orientationSign, h]

theorem orientationSign_of_isOrientationReversingAt (h : IsOrientationReversingAt o o' f x) :
    orientationSign o o' f x = -1 := by
  have hp : ¬IsOrientationPreservingAt o o' f x := fun hp ↦
    not_isOrientationPreservingAt_and_isOrientationReversingAt o o' f x ⟨hp, h⟩
  simp [orientationSign, hp, h]

theorem orientationSign_of_not_isInvertible (h : ¬(mfderiv I J f x).IsInvertible) :
    orientationSign o o' f x = 0 := by
  have hp : ¬IsOrientationPreservingAt o o' f x := fun hp ↦ h hp.isInvertible_mfderiv
  have hr : ¬IsOrientationReversingAt o o' f x := fun hr ↦ h hr.isInvertible_mfderiv
  simp [orientationSign, hp, hr]

/-- The orientation sign of `f` at `x` is the sign of the linear map `d_x f` for the tangent
orientations at `x` and `f x`. -/
theorem orientationSign_eq_linearMapSign :
    orientationSign o o' f x =
      _root_.Orientation.linearMapSign (o.orientationAt x) (o'.orientationAt (f x))
        (mfderiv I J f x).toLinearMap := by
  by_cases h : (mfderiv I J f x).IsInvertible
  · obtain ⟨e, he⟩ := h
    have hL : ∀ v, e.toLinearEquiv v = (mfderiv I J f x).toLinearMap v := DFunLike.congr_fun he
    rcases isOrientationPreservingAt_or_isOrientationReversingAt o o' f x e he with hp | hr
    · rw [orientationSign_of_isOrientationPreservingAt hp,
        _root_.Orientation.linearMapSign_eq_of_map_eq (u := 1) e.toLinearEquiv hL
          (by simpa using (isOrientationPreservingAt_iff_of_coe_eq _ _ _ _ e he).1 hp),
        Units.val_one]
    · -- For the opposite orientation of `N` the derivative preserves orientations.
      have hneg : _root_.Orientation.linearMapSign (o.orientationAt x) (-o'.orientationAt (f x))
          (mfderiv I J f x).toLinearMap = 1 :=
        _root_.Orientation.linearMapSign_eq_of_map_eq (u := 1) e.toLinearEquiv hL
          (by simpa using (isOrientationReversingAt_iff_of_coe_eq _ _ _ _ e he).1 hr)
      have h := (_root_.Orientation.linearMapSign_neg_right o'.card_eq).symm.trans hneg
      rw [orientationSign_of_isOrientationReversingAt hr]
      exact (neg_eq_iff_eq_neg.1 h).symm
  · rw [orientationSign_of_not_isInvertible h, _root_.Orientation.linearMapSign_of_not_bijective]
    exact fun hb ↦ h ⟨(LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv, rfl⟩

/-- Where the manifold derivative is invertible, the orientation sign is `1` or `-1`. -/
theorem orientationSign_eq_one_or_eq_neg_one (h : (mfderiv I J f x).IsInvertible) :
    orientationSign o o' f x = 1 ∨ orientationSign o o' f x = -1 := by
  obtain ⟨e, he⟩ := h
  exact (isOrientationPreservingAt_or_isOrientationReversingAt o o' f x e he).imp
    orientationSign_of_isOrientationPreservingAt orientationSign_of_isOrientationReversingAt

/-- The orientation sign is `1` exactly where `f` preserves the orientations. -/
@[simp]
theorem orientationSign_eq_one_iff :
    orientationSign o o' f x = 1 ↔ IsOrientationPreservingAt o o' f x := by
  refine ⟨fun h ↦ ?_, orientationSign_of_isOrientationPreservingAt⟩
  unfold orientationSign at h
  split_ifs at h with hp <;> first | exact hp | omega

/-- The orientation sign is `-1` exactly where `f` reverses the orientations. -/
@[simp]
theorem orientationSign_eq_neg_one_iff :
    orientationSign o o' f x = -1 ↔ IsOrientationReversingAt o o' f x := by
  refine ⟨fun h ↦ ?_, orientationSign_of_isOrientationReversingAt⟩
  unfold orientationSign at h
  split_ifs at h with _ hr
  exact hr

/-- The orientation sign is `0` exactly where the manifold derivative of `f` is singular, that is,
not invertible. -/
@[simp]
theorem orientationSign_eq_zero_iff :
    orientationSign o o' f x = 0 ↔ ¬(mfderiv I J f x).IsInvertible := by
  refine ⟨fun h hinv ↦ ?_, orientationSign_of_not_isInvertible⟩
  rcases orientationSign_eq_one_or_eq_neg_one (o := o) (o' := o') hinv with h' | h' <;>
    simp [h'] at h

theorem abs_orientationSign_le_one : |orientationSign o o' f x| ≤ 1 := by
  unfold orientationSign
  split_ifs <;> simp

/-- Reversing the orientation of the source negates the orientation sign. -/
@[simp]
theorem orientationSign_neg_left : orientationSign (-o) o' f x = -orientationSign o o' f x := by
  simp only [orientationSign, isOrientationPreservingAt_neg_left,
    isOrientationReversingAt_neg_left]
  by_cases hp : IsOrientationPreservingAt o o' f x
  · have hr : ¬IsOrientationReversingAt o o' f x := fun hr ↦
      not_isOrientationPreservingAt_and_isOrientationReversingAt o o' f x ⟨hp, hr⟩
    simp [hp, hr]
  · by_cases hr : IsOrientationReversingAt o o' f x <;> simp [hp, hr]

/-- Reversing the orientation of the target negates the orientation sign. -/
@[simp]
theorem orientationSign_neg_right : orientationSign o (-o') f x = -orientationSign o o' f x := by
  simp only [orientationSign, isOrientationPreservingAt_neg_right,
    isOrientationReversingAt_neg_right]
  by_cases hp : IsOrientationPreservingAt o o' f x
  · have hr : ¬IsOrientationReversingAt o o' f x := fun hr ↦
      not_isOrientationPreservingAt_and_isOrientationReversingAt o o' f x ⟨hp, hr⟩
    simp [hp, hr]
  · by_cases hr : IsOrientationReversingAt o o' f x <;> simp [hp, hr]

/-- For a self-map of a preconnected manifold, the orientation sign is independent of the
orientation used on both the source and target. -/
theorem orientationSign_self_eq [PreconnectedSpace M] (o₁ o₂ : Manifold.Orientation I M ι)
    {f : M → M} {x : M} : orientationSign o₁ o₁ f x = orientationSign o₂ o₂ f x := by
  rcases o₁.eq_or_eq_neg o₂ with rfl | rfl
  · rfl
  · rw [orientationSign_neg_left, orientationSign_neg_right, neg_neg]

@[simp]
theorem orientationSign_id : orientationSign (I := I) (J := I) (N := M) o o id x = 1 :=
  orientationSign_of_isOrientationPreservingAt (isOrientationPreservingAt_id o x)

/-- At a regular point the orientation sign is `1` or `-1`. -/
theorem orientationSign_eq_one_or_eq_neg_one_of_isRegularPoint (h : IsRegularPoint I J f x) :
    orientationSign o o' f x = 1 ∨ orientationSign o o' f x = -1 :=
  -- The two orientations force the source and target models to have the same dimension.
  orientationSign_eq_one_or_eq_neg_one
    ((isRegularPoint_iff_isInvertible_mfderiv (o.card_eq.symm.trans o'.card_eq)).1 h)

/-- The orientation sign of a composite of differentiable maps is the product of the orientation
signs. -/
theorem orientationSign_comp (hg : MDifferentiableAt J K g (f x))
    (hf : MDifferentiableAt I J f x) :
    orientationSign o o'' (g ∘ f) x =
      orientationSign o' o'' g (f x) * orientationSign o o' f x := by
  by_cases hinv : (mfderiv I J f x).IsInvertible ∧ (mfderiv J K g (f x)).IsInvertible
  · obtain ⟨⟨e, he⟩, ⟨e', he'⟩⟩ := hinv
    rcases isOrientationPreservingAt_or_isOrientationReversingAt o o' f x e he with hpf | hrf <;>
      rcases isOrientationPreservingAt_or_isOrientationReversingAt o' o'' g (f x) e' he'
        with hpg | hrg
    · rw [orientationSign_of_isOrientationPreservingAt (hpg.comp hpf),
        orientationSign_of_isOrientationPreservingAt hpg,
        orientationSign_of_isOrientationPreservingAt hpf, one_mul]
    · rw [orientationSign_of_isOrientationReversingAt (hrg.comp_preserving hpf),
        orientationSign_of_isOrientationReversingAt hrg,
        orientationSign_of_isOrientationPreservingAt hpf, mul_one]
    · rw [orientationSign_of_isOrientationReversingAt (hpg.comp_reversing hrf),
        orientationSign_of_isOrientationPreservingAt hpg,
        orientationSign_of_isOrientationReversingAt hrf, one_mul]
    · rw [orientationSign_of_isOrientationPreservingAt (hrg.comp hrf),
        orientationSign_of_isOrientationReversingAt hrg,
        orientationSign_of_isOrientationReversingAt hrf, neg_one_mul, neg_neg]
  · rw [orientationSign_of_not_isInvertible fun h ↦
      hinv (isInvertible_mfderiv_of_isInvertible_mfderiv_comp
        (o'.card_eq.symm.trans o''.card_eq) hg hf h)]
    rcases not_and_or.1 hinv with h | h
    · rw [orientationSign_of_not_isInvertible h, mul_zero]
    · rw [orientationSign_of_not_isInvertible h, zero_mul]

/-- The orientation sign is locally constant near a point where the map is `C¹` with invertible
derivative. -/
theorem eventually_orientationSign_eq (hf : ContMDiffAt I J 1 f x)
    (hd : (mfderiv I J f x).IsInvertible) :
    ∀ᶠ z in 𝓝 x, orientationSign o o' f z = orientationSign o o' f x := by
  obtain ⟨e, he⟩ := hd
  rcases isOrientationPreservingAt_or_isOrientationReversingAt o o' f x e he with h | h
  · filter_upwards [eventually_isOrientationPreservingAt hf h] with z hz
    rw [orientationSign_of_isOrientationPreservingAt hz,
      orientationSign_of_isOrientationPreservingAt h]
  · filter_upwards [eventually_isOrientationReversingAt hf h] with z hz
    rw [orientationSign_of_isOrientationReversingAt hz,
      orientationSign_of_isOrientationReversingAt h]

@[simp]
theorem orientationSign_congrModel_left {I₁ I₂ : ModelWithCorners ℝ E H} (h : I₁ = I₂)
    [IsManifold I₁ 1 M] [IsManifold I₂ 1 M]
    (o : Manifold.Orientation I₁ M ι) (o' : Manifold.Orientation J N ι) (f : M → N) (x : M) :
    orientationSign (o.congrModel h) o' f x = orientationSign o o' f x := by
  subst h
  rw [congrModel_refl]

@[simp]
theorem orientationSign_congrModel_right {J₁ J₂ : ModelWithCorners ℝ E' H'} (h : J₁ = J₂)
    [IsManifold J₁ 1 N] [IsManifold J₂ 1 N]
    (o : Manifold.Orientation I M ι) (o' : Manifold.Orientation J₁ N ι) (f : M → N) (x : M) :
    orientationSign o (o'.congrModel h) f x = orientationSign o o' f x := by
  subst h
  rw [congrModel_refl]

end Manifold.Orientation

end TauCeti

section LocalDiffeomorph

open TauCeti TauCeti.Manifold.Orientation

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  {ι : Type*} [Fintype ι] {n : ℕ∞ω}

/-- Precomposing an arbitrary map `f : M → N` with a `C^n` local diffeomorphism `φ` at `x`
(`n ≠ 0`) multiplies the orientation sign by that of `φ`. Where `f` is not differentiable at `φ x`,
neither `f` nor `f ∘ φ` has invertible derivative, so both sides vanish. -/
theorem IsLocalDiffeomorphAt.orientationSign_comp {φ : M' → M} {x : M'}
    (hφ : IsLocalDiffeomorphAt I' I n φ x) (hn : n ≠ 0)
    (o' : Manifold.Orientation I' M' ι) (o : Manifold.Orientation I M ι)
    (oN : Manifold.Orientation J N ι) (f : M → N) :
    orientationSign o' oN (f ∘ φ) x =
      orientationSign o oN f (φ x) * orientationSign o' o φ x := by
  by_cases hf : MDifferentiableAt I J f (φ x)
  · exact Manifold.Orientation.orientationSign_comp hf (hφ.mdifferentiableAt hn)
  · have hnf : ¬(mfderiv I J f (φ x)).IsInvertible :=
      fun hinv ↦ hf (mdifferentiableAt_of_isInvertible_mfderiv hinv)
    have hncomp : ¬(mfderiv I' J (f ∘ φ) x).IsInvertible :=
      fun hinv ↦ ((hφ.mdifferentiableAt_comp_iff hn).not.mpr hf)
        (mdifferentiableAt_of_isInvertible_mfderiv hinv)
    rw [orientationSign_of_not_isInvertible hncomp, orientationSign_of_not_isInvertible hnf,
      zero_mul]

/-- Precomposing an arbitrary map `f : M → N` with a `C^n` diffeomorphism `Φ` (`n ≠ 0`) multiplies
the orientation sign by that of `Φ`. Where `f` is not differentiable at `Φ x`, neither `f` nor
`f ∘ Φ` has invertible derivative, so both sides vanish. -/
theorem Diffeomorph.orientationSign_comp_diffeomorph (Φ : M' ≃ₘ^n⟮I', I⟯ M) (hn : n ≠ 0)
    (o' : Manifold.Orientation I' M' ι) (o : Manifold.Orientation I M ι)
    (oN : Manifold.Orientation J N ι) (f : M → N) (x : M') :
    orientationSign o' oN (f ∘ Φ) x =
      orientationSign o oN f (Φ x) * orientationSign o' o Φ x :=
  (Φ.isLocalDiffeomorph x).orientationSign_comp hn o' o oN f

end LocalDiffeomorph
