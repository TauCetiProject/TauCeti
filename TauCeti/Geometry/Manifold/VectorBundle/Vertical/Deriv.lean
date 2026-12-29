/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMap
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
* `TauCeti.contMDiff_mk_verticalDeriv`: the vertical derivative of a smooth map is a smooth map of
  total spaces.
* `TauCeti.contMDiff_verticalDeriv`: for `k ≤ ∞`, it sends `C^k` sections to `C^k` fields along `f`.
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
spaces which preserves the zero section and is the linear map `L` on the fibre over `y`, then the
vertical derivative of `Θ ∘ Ψ` at `y` is that of `Θ` after `L`. -/
theorem verticalDeriv_comp {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {N' : B → Type*} [TopologicalSpace (TotalSpace F' N')] [∀ y, AddCommMonoid (N' y)]
    [∀ y, Module 𝕜 (N' y)] [∀ y, TopologicalSpace (N' y)] [FiberBundle F' N'] [VectorBundle 𝕜 F' N']
    (f : B → X) {Θ : TotalSpace F' N' → X} {Ψ : TotalSpace F N → TotalSpace F' N'}
    (hΨ₀ : ∀ y, Ψ (zeroSection F N y) = zeroSection F' N' y) {y : B} {L : N y →ₗ[𝕜] N' y}
    (hL : ∀ v : N y, Ψ ⟨y, v⟩ = ⟨y, L v⟩)
    (hΘ : MDifferentiableAt (IB.prod 𝓘(𝕜, F')) I Θ (zeroSection F' N' y))
    (hΨ : MDifferentiableAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F')) Ψ (zeroSection F N y))
    (v : N y) :
    verticalDeriv IB I f (Θ ∘ Ψ) y v = verticalDeriv IB I f Θ y (L v) := by
  have h1 := HasMFDerivAt.comp (zeroSection F N y) (g := Θ)
    (by rw [hΨ₀]; exact hΘ.hasMFDerivAt) hΨ.hasMFDerivAt
  have h2 := TauCeti.Bundle.zeroSectionTangentEquiv_mfderiv_zeroSectionTangentEquiv_symm
    (I := IB) hΨ₀ hL hΨ 0 v
  rw [verticalDeriv_apply, verticalDeriv_apply]
  refine (DFunLike.congr_fun h1.mfderiv _).trans ?_
  exact congrArg (mfderiv (IB.prod 𝓘(𝕜, F')) I Θ (zeroSection F' N' y))
    ((ContinuousLinearEquiv.eq_symm_apply _).2 h2)

/-- The vertical derivative of a smooth map `Θ` which is `f` on the zero section is a smooth map
`(y, v) ↦ (y, dΘ v)` from the total space of `N` to that of the pullback of the tangent bundle. -/
theorem contMDiff_mk_verticalDeriv [IsManifold IB ∞ B] [IsManifold I ∞ X]
    [ContMDiffVectorBundle ∞ F N IB] {f : C^∞⟮IB, B; I, X⟯} {Θ : TotalSpace F N → X}
    (hΘ : ContMDiff (IB.prod 𝓘(𝕜, F)) I ∞ Θ) (h0 : ∀ y, Θ (zeroSection F N y) = f y) :
    ContMDiff (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, E)) ∞ fun p : TotalSpace F N ↦
      TotalSpace.mk' E (E := (f : B → X) *ᵖ (TangentSpace I)) p.proj
        (verticalDeriv IB I f Θ p.proj p.snd) := by
  refine (Bundle.Pullback.contMDiff_iff f f.contMDiff).2 ⟨contMDiff_proj N, ?_⟩
  exact ((hΘ.contMDiff_tangentMap (m := ∞) (by simp)).comp
    TauCeti.Bundle.contMDiff_zeroSectionTangentEquiv_symm_inr).congr
      fun p ↦ mk_verticalDeriv (h0 p.proj) p.snd

/-- For `k ≤ ∞`, the vertical derivative of a smooth map `Θ` which is `f` on the zero section sends
`C^k` sections `s` to `C^k` fields `y ↦ dΘ (s y)` along `f`. -/
theorem contMDiff_verticalDeriv [IsManifold IB ∞ B] [IsManifold I ∞ X]
    [ContMDiffVectorBundle ∞ F N IB] {f : C^∞⟮IB, B; I, X⟯} {Θ : TotalSpace F N → X}
    (hΘ : ContMDiff (IB.prod 𝓘(𝕜, F)) I ∞ Θ) (h0 : ∀ y, Θ (zeroSection F N y) = f y)
    {k : ℕ∞ω} (hk : k ≤ ∞) {s : Π y, N y}
    (hs : ContMDiff IB (IB.prod 𝓘(𝕜, F)) k fun y ↦ TotalSpace.mk' F y (s y)) :
    ContMDiff IB (IB.prod 𝓘(𝕜, E)) k fun y ↦
      TotalSpace.mk' E (E := (f : B → X) *ᵖ (TangentSpace I)) y
        (verticalDeriv IB I f Θ y (s y)) :=
  ((contMDiff_mk_verticalDeriv hΘ h0).of_le hk).comp hs

end TauCeti
