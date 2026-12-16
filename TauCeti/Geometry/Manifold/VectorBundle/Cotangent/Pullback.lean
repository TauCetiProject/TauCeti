/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic

/-!
# Pulling back sets of covectors

For a `C^n` map `f : X → Y`, the pullback of a subset of `T*Y` consists of all covectors
`(x, η ∘ D f(x))` with `(f x, η)` in the subset. This is the inverse image under the
cotangent relation of `f`. In particular, a nonzero covector can pull back to zero.

At points where `f` is not differentiable, `mfderiv` is zero. For `n ≠ 0`, the chain rule
gives `ContMDiffMap.covectorPullback_comp`. If every covector of a set `Γ`
over the image of `g ∘ f` pulls back nontrivially, then every covector of `g.covectorPullback Γ`
over the image of `f` pulls back nontrivially along `f`
(`ContMDiffMap.comp_mfderiv_ne_zero_of_comp`). Precomposing with a map whose differential is
surjective preserves nonvanishing of pullbacks
(`ContMDiffMap.comp_mfderiv_comp_ne_zero_of_surjective`).
-/

public section

noncomputable section

open Bundle Function
open scoped Manifold ContDiff

namespace ContMDiffMap

open TauCeti (CotangentBundle)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H X E' H' Y : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace Y] [ChartedSpace H' Y]
  {E'' H'' Z : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  [TopologicalSpace H''] {K : ModelWithCorners 𝕜 E'' H''} [TopologicalSpace Z]
  [ChartedSpace H'' Z]

variable {n : ℕ∞ω} (f : C^n⟮I, X; J, Y⟯)

/-- The **pullback of a set `Γ` of covectors** along `f`: the covectors `η ∘ D f(x)` at the points
`x` of `X`, for the covectors `η ∈ Γ` at `f x`. This set may contain zero covectors. -/
def covectorPullback (Γ : Set (CotangentBundle J Y)) : Set (CotangentBundle I X) :=
  {p | ∃ η : TangentSpace J (f p.proj) →L[𝕜] 𝕜,
    TotalSpace.mk (f p.proj) η ∈ Γ ∧ η ∘L mfderiv I J f p.proj = p.snd}

variable {f}

@[simp]
theorem mem_covectorPullback {Γ : Set (CotangentBundle J Y)} {p : CotangentBundle I X} :
    p ∈ f.covectorPullback Γ ↔ ∃ η : TangentSpace J (f p.proj) →L[𝕜] 𝕜,
      TotalSpace.mk (f p.proj) η ∈ Γ ∧ η ∘L mfderiv I J f p.proj = p.snd :=
  Iff.rfl

/-- Pulling covectors back is monotone. -/
theorem covectorPullback_mono {Γ Γ' : Set (CotangentBundle J Y)} (h : Γ ⊆ Γ') :
    f.covectorPullback Γ ⊆ f.covectorPullback Γ' :=
  fun _ ⟨η, hη, hηp⟩ ↦ ⟨η, h hη, hηp⟩

/-- Pulling covectors back along the identity does not change them. -/
@[simp]
theorem covectorPullback_id (Γ : Set (CotangentBundle J Y)) :
    (ContMDiffMap.id : C^n⟮J, Y; J, Y⟯).covectorPullback Γ = Γ := by
  ext ⟨y, ξ⟩
  have h : mfderiv J J (ContMDiffMap.id : C^n⟮J, Y; J, Y⟯) y = ContinuousLinearMap.id 𝕜 _ := by
    rw [ContMDiffMap.coe_id]
    exact mfderiv_id
  simp only [mem_covectorPullback, h]
  exact ⟨fun ⟨_, hη, hηξ⟩ ↦ hηξ ▸ hη, fun h ↦ ⟨ξ, h, rfl⟩⟩

/-- **Pulling covectors back is functorial**: pulling back along `g ∘ f` is pulling back along `g`
and then along `f`, since `η ∘ D (g ∘ f)(x) = (η ∘ D g(f x)) ∘ D f(x)`. -/
theorem covectorPullback_comp (hn : n ≠ 0) (g : C^n⟮J, Y; K, Z⟯) (f : C^n⟮I, X; J, Y⟯)
    (Γ : Set (CotangentBundle K Z)) :
    (g.comp f).covectorPullback Γ = f.covectorPullback (g.covectorPullback Γ) := by
  ext ⟨x, ξ⟩
  simp only [mem_covectorPullback, g.mfderiv_comp hn f x]
  constructor
  · exact fun ⟨η, hη, hηξ⟩ ↦ ⟨η ∘L mfderiv J K g (f x), ⟨η, hη, rfl⟩, hηξ⟩
  · rintro ⟨ζ, ⟨η, hη, hηζ⟩, hζξ⟩
    rw [← hηζ] at hζξ
    exact ⟨η, hη, hζξ⟩

/-- If every covector in `Γ` over `g (f x)` pulls back nontrivially along `g ∘ f` at `x`,
then every covector in `g.covectorPullback Γ` over `f x` pulls back nontrivially along `f`
at `x`. -/
theorem comp_mfderiv_ne_zero_of_comp (hn : n ≠ 0) (g : C^n⟮J, Y; K, Z⟯) (f : C^n⟮I, X; J, Y⟯)
    {Γ : Set (CotangentBundle K Z)}
    (hgf : ∀ p ∈ Γ, ∀ x, g.comp f x = p.proj → p.snd ∘L mfderiv I K (g.comp f) x ≠ 0) :
    ∀ p ∈ g.covectorPullback Γ, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0 := by
  rintro ⟨y, ζ⟩ hp x rfl h0
  -- `(x, ζ ∘ D f(x))` lies in `f^* (g^* Γ) = (g ∘ f)^* Γ`.
  obtain ⟨η, hη, hηp⟩ : (TotalSpace.mk x (ζ ∘L mfderiv I J f x) : CotangentBundle I X) ∈
      (g.comp f).covectorPullback Γ := by
    rw [covectorPullback_comp hn]
    exact ⟨ζ, hp, rfl⟩
  -- Its witness `η` is a covector of `Γ` with `η ∘ D (g ∘ f)(x) = 0`.
  exact hgf _ hη x rfl (hηp.trans h0)

/-- A nonzero covector stays nonzero when pulled back along a surjective differential. -/
theorem _root_.TauCeti.CotangentBundle.comp_mfderiv_ne_zero_of_surjective
    {f : X → Y} {x : X} {η : TangentSpace J (f x) →L[𝕜] 𝕜}
    (hf : Surjective (mfderiv I J f x)) (hη : η ≠ 0) :
    η ∘L mfderiv I J f x ≠ 0 := by
  intro h
  apply hη
  exact DFunLike.coe_injective (hf.injective_comp_right (congrArg DFunLike.coe h))

/-- If every covector in `Γ` over `g y` pulls back nontrivially along `g` at `y` and `f` has
surjective differential everywhere, then every covector in `Γ` over `g (f x)` pulls back
nontrivially along `g ∘ f` at `x`. This holds even for `n = 0` because the nonzero pullbacks
force differentiability at the points in question. -/
theorem comp_mfderiv_comp_ne_zero_of_surjective (g : C^n⟮J, Y; K, Z⟯) (f : C^n⟮I, X; J, Y⟯)
    (hfsurj : ∀ x, Surjective (mfderiv I J f x)) {Γ : Set (CotangentBundle K Z)}
    (hg : ∀ p ∈ Γ, ∀ y, g y = p.proj → p.snd ∘L mfderiv J K g y ≠ 0) :
    ∀ p ∈ Γ, ∀ x, g.comp f x = p.proj → p.snd ∘L mfderiv I K (g.comp f) x ≠ 0 := by
  rintro ⟨z, η⟩ hp x hx
  change g (f x) = z at hx
  subst z
  have hη := hg _ hp (f x) rfl
  have hηf := CotangentBundle.comp_mfderiv_ne_zero_of_surjective (hfsurj x) hη
  have hdf : MDifferentiableAt I J f x := by
    by_contra h
    exact hηf (by rw [mfderiv_zero_of_not_mdifferentiableAt h, ContinuousLinearMap.comp_zero])
  have hdg : MDifferentiableAt J K g (f x) := by
    by_contra h
    exact hη (by rw [mfderiv_zero_of_not_mdifferentiableAt h, ContinuousLinearMap.comp_zero])
  change η ∘L mfderiv I K (g ∘ f) x ≠ 0
  rw [_root_.mfderiv_comp x hdg hdf]
  exact hηf

end ContMDiffMap
