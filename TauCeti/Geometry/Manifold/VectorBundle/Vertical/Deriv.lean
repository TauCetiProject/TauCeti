/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Pullback

/-!
# The vertical derivative along the zero section

Let `N` be a vector bundle over a manifold `B`, and let `Θ` be a map from the total space of `N` to
a manifold `X` which is `f : B → X` on the zero section, such as the parametrization of a tubular
neighbourhood by the normal bundle. The **vertical derivative** of `Θ` at `y`
(`TauCeti.verticalDeriv`) is the restriction of the differential of `Θ` at the zero vector `0_y` to
the vertical tangent vectors, which form the fibre `N y`. Its values are tangent vectors of `X` at
`f y`, so it is a map from `N` to the pullback of the tangent bundle of `X` along `f`.

## Main definitions

* `TauCeti.verticalDeriv`: the vertical derivative along the zero section of a map from the total
  space of a vector bundle.

## Main results

* `TauCeti.verticalDeriv_comp`: the vertical derivative of the composite with a map of total spaces
  which is linear on the fibre.
* `TauCeti.contMDiff_mk_verticalDeriv`: the vertical derivative of a `C^n` map is a `C^k` map of
  total spaces, for `k + 1 ≤ n` and `k ≤ ∞`.
* `TauCeti.contMDiff_verticalDeriv`: it then sends `C^k` sections to `C^k` fields along `f`.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 EB HB B E H X F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {N : B → Type*} [TopologicalSpace (TotalSpace F N)] [∀ y, AddCommMonoid (N y)]
  [∀ y, Module 𝕜 (N y)] [∀ y, TopologicalSpace (N y)] [FiberBundle F N] [VectorBundle 𝕜 F N]

variable (IB I) in
/-- The **vertical derivative** at `y`, along the zero section, of a map `Θ` from the total space of
a vector bundle `N` to `X`: the restriction of the differential of `Θ` at the zero vector `0_y` to
the fibre `N y`. If `Θ` is `f` on the zero section, its values are tangent vectors of `X` at
`f y`. -/
def verticalDeriv (f : B → X) (Θ : TotalSpace F N → X) (y : B) :
    N y →L[𝕜] (f *ᵖ (TangentSpace I)) y :=
  ((mfderiv (IB.prod 𝓘(𝕜, F)) I Θ (zeroSection F N y)).comp
    (((TauCeti.Bundle.zeroSectionTangentEquiv (I := IB) (F := F) (V := N) y).symm :
      TangentSpace IB y × N y →L[𝕜] _).comp
      (ContinuousLinearMap.inr 𝕜 (TangentSpace IB y) (N y))) : N y →L[𝕜] E)

/-- The vertical derivative is the differential on the vertical tangent vectors `(0, v)`. -/
theorem verticalDeriv_apply (f : B → X) (Θ : TotalSpace F N → X) (y : B) (v : N y) :
    verticalDeriv IB I f Θ y v =
      (mfderiv (IB.prod 𝓘(𝕜, F)) I Θ (zeroSection F N y)
        ((TauCeti.Bundle.zeroSectionTangentEquiv (I := IB) y).symm (0, v)) : E) :=
  (rfl)

/-- Where `Θ` is `f` on the zero section, the vertical derivative and the differential of `Θ` on the
vertical tangent vectors define the same element of the tangent bundle of `X`. -/
theorem mk_verticalDeriv {f : B → X} {Θ : TotalSpace F N → X} {y : B}
    (h0 : Θ (zeroSection F N y) = f y) (v : N y) :
    (⟨f y, verticalDeriv IB I f Θ y v⟩ : TangentBundle I X) =
      ⟨Θ (zeroSection F N y), mfderiv (IB.prod 𝓘(𝕜, F)) I Θ (zeroSection F N y)
        ((TauCeti.Bundle.zeroSectionTangentEquiv (I := IB) y).symm (0, v))⟩ := by
  -- Tangent spaces at equal points are the same model space, so only the base points differ.
  have key {p q : X} (h : p = q) (e : E) : (⟨p, e⟩ : TangentBundle I X) = ⟨q, e⟩ := by
    subst h
    rfl
  exact key h0.symm _

/-- **The vertical derivative of a composite with a fibrewise linear map.** If `Ψ` is a map of total
spaces which is the linear map `L` on the fibre over `y`, then the vertical derivative of `Θ ∘ Ψ` at
`y` is that of `Θ` after `L`. -/
theorem verticalDeriv_comp {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {N' : B → Type*} [TopologicalSpace (TotalSpace F' N')] [∀ y, AddCommMonoid (N' y)]
    [∀ y, Module 𝕜 (N' y)] [∀ y, TopologicalSpace (N' y)] [FiberBundle F' N'] [VectorBundle 𝕜 F' N']
    (f : B → X) {Θ : TotalSpace F' N' → X} {Ψ : TotalSpace F N → TotalSpace F' N'}
    {y : B} {L : N y →ₗ[𝕜] N' y} (hL : ∀ v : N y, Ψ ⟨y, v⟩ = ⟨y, L v⟩)
    (hΘ : MDifferentiableAt (IB.prod 𝓘(𝕜, F')) I Θ (zeroSection F' N' y))
    (hΨ : MDifferentiableAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F')) Ψ (zeroSection F N y))
    (v : N y) :
    verticalDeriv IB I f (Θ ∘ Ψ) y v = verticalDeriv IB I f Θ y (L v) := by
  have hΨ₀ : Ψ (zeroSection F N y) = zeroSection F' N' y :=
    (hL 0).trans (congrArg (TotalSpace.mk y) (map_zero L))
  have h1 := HasMFDerivAt.comp (zeroSection F N y) (g := Θ)
    (by rw [hΨ₀]; exact hΘ.hasMFDerivAt) hΨ.hasMFDerivAt
  rw [verticalDeriv_apply, verticalDeriv_apply]
  refine (DFunLike.congr_fun h1.mfderiv _).trans ?_
  exact congrArg (mfderiv (IB.prod 𝓘(𝕜, F')) I Θ (zeroSection F' N' y))
    (TauCeti.Bundle.mfderiv_zeroSectionTangentEquiv_symm_inr (I := IB) hL hΨ v)

section Smooth

variable [IsManifold IB ∞ B] [IsManifold I 1 X] [ContMDiffVectorBundle ∞ F N IB]
  {K : Type*} [FunLike K B X] [ContinuousMapClass K B X] {f : K} {Θ : TotalSpace F N → X}
  {k n : ℕ∞ω}

/-- The vertical derivative of a `C^n` map `Θ` which is `f` on the zero section is a `C^k` map
`(y, v) ↦ (y, dΘ v)` from the total space of `N` to that of the pullback of the tangent bundle, for
`k + 1 ≤ n` and `k ≤ ∞`. -/
theorem contMDiff_mk_verticalDeriv (hΘ : ContMDiff (IB.prod 𝓘(𝕜, F)) I n Θ)
    (h0 : ∀ y, Θ (zeroSection F N y) = f y) (hkn : k + 1 ≤ n) (hk : k ≤ ∞) :
    ContMDiff (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, E)) k fun p : TotalSpace F N ↦
      TotalSpace.mk' E (E := (f : B → X) *ᵖ (TangentSpace I)) p.proj
        (verticalDeriv IB I f Θ p.proj p.snd) := by
  -- The map `f` is the restriction of `Θ` to the zero section.
  have hf : ContMDiff IB I k f :=
    (((hΘ.of_le (le_self_add.trans hkn)).comp ((contMDiff_zeroSection 𝕜 N).of_le hk))).congr
      fun y ↦ (h0 y).symm
  refine (Bundle.Pullback.contMDiff_iff f hf).2 ⟨(contMDiff_proj N).of_le hk, ?_⟩
  exact ((hΘ.contMDiff_tangentMap hkn).comp
    (TauCeti.Bundle.contMDiff_zeroSectionTangentEquiv_symm_inr.of_le hk)).congr
      fun p ↦ mk_verticalDeriv (h0 p.proj) p.snd

/-- For `k + 1 ≤ n` and `k ≤ ∞`, the vertical derivative of a `C^n` map `Θ` which is `f` on the zero
section sends `C^k` sections `s` to `C^k` fields `y ↦ dΘ (s y)` along `f`. -/
theorem contMDiff_verticalDeriv (hΘ : ContMDiff (IB.prod 𝓘(𝕜, F)) I n Θ)
    (h0 : ∀ y, Θ (zeroSection F N y) = f y) (hkn : k + 1 ≤ n) (hk : k ≤ ∞) {s : Π y, N y}
    (hs : ContMDiff IB (IB.prod 𝓘(𝕜, F)) k fun y ↦ TotalSpace.mk' F y (s y)) :
    ContMDiff IB (IB.prod 𝓘(𝕜, E)) k fun y ↦
      TotalSpace.mk' E (E := (f : B → X) *ᵖ (TangentSpace I)) y
        (verticalDeriv IB I f Θ y (s y)) :=
  (contMDiff_mk_verticalDeriv hΘ h0 hkn hk).comp hs

end Smooth

end TauCeti
