/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.SubtypeVal
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Opens
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic

/-!
# Pushing forward sets of covectors

For a `C^n` map `f : X → Y` of real manifolds, a set `K ⊆ X` and a set `Γ` of covectors of `X`, the
pushforward of `Γ` over `K` is the set of covectors of `Y`

`f_* (Γ, K) = {(f x, η) | x ∈ K, (x, η ∘ D f(x)) ∈ Γ, or η ≠ 0 and η ∘ D f(x) = 0}`

(`ContMDiffMap.covectorPushforward`). It is the target cone of the pushforward of distribution
densities: Hörmander's bound says that it contains the wave front set of `f_* T` when `T` is
supported in `K` with wave front set in `Γ`. The nonzero covectors `η` with `η ∘ D f(x) = 0`, which
occur at the critical points of `f`, cannot be omitted there.

The pushforward of a cone is a cone (`ContMDiffMap.smul_mem_covectorPushforward`), and the
pushforward of a set of nonzero covectors consists of nonzero covectors
(`ContMDiffMap.ne_zero_of_mem_covectorPushforward`). For `n ≠ 0`, the chain rule gives
`(g ∘ f)_* (Γ, K) = g_* (f_* (Γ, K), f(K))` (`ContMDiffMap.covectorPushforward_comp`).

The pullback of sets of covectors is `ContMDiffMap.covectorPullback`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.13.
-/

public section

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace ContMDiffMap

open Bundle

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Y] [ChartedSpace H' Y]
  {n : ℕ∞ω} {f : C^n⟮I, X; J, Y⟯} {K : Set X} {Γ : Set (TauCeti.CotangentBundle I X)}

variable (f K Γ) in
/-- The **pushforward `f_* (Γ, K)` of a set `Γ` of covectors of `X` over a set `K`** along `f`: the
covectors `η` at points `f x`, `x ∈ K`, whose pullback `η ∘ D f(x)` lies in `Γ`, together with the
nonzero covectors `η` at such points with `η ∘ D f(x) = 0`. For smooth `f`, by Hörmander's bound, it
contains the wave front set of the pushforward `f_* (χ T)` whenever `supp χ ⊆ K` and the wave front
set of `T` lies in `Γ`
(`TauCeti.BundleTest.waveFrontSet_cutoffPushforwardCLM_subset_covectorPushforward`).
This is the manifold version of `TauCeti.covectorPushforward`. -/
def covectorPushforward : Set (TauCeti.CotangentBundle J Y) :=
  {p | ∃ x ∈ K, f x = p.proj ∧ (TotalSpace.mk x (p.snd ∘L mfderiv I J f x) ∈ Γ ∨
    (p.snd ≠ 0 ∧ p.snd ∘L mfderiv I J f x = 0))}

@[simp]
theorem mem_covectorPushforward {p : TauCeti.CotangentBundle J Y} :
    p ∈ f.covectorPushforward K Γ ↔ ∃ x ∈ K, f x = p.proj ∧
      (TotalSpace.mk x (p.snd ∘L mfderiv I J f x) ∈ Γ ∨
        (p.snd ≠ 0 ∧ p.snd ∘L mfderiv I J f x = 0)) :=
  Iff.rfl

/-- `f_* (Γ, K)` is monotone in `K` and in `Γ`. -/
theorem covectorPushforward_mono {K' : Set X} {Γ' : Set (TauCeti.CotangentBundle I X)}
    (hK : K ⊆ K') (hΓ : Γ ⊆ Γ') : f.covectorPushforward K Γ ⊆ f.covectorPushforward K' Γ' :=
  fun _ ⟨x, hx, hxp, h⟩ ↦ ⟨x, hK hx, hxp, h.imp_left fun h ↦ hΓ h⟩

/-- The pushforward of a cone of covectors is a cone. -/
theorem smul_mem_covectorPushforward
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
    {p : TauCeti.CotangentBundle J Y} (hp : p ∈ f.covectorPushforward K Γ) {t : ℝ} (ht : 0 < t) :
    TotalSpace.mk p.proj (t • p.snd) ∈ f.covectorPushforward K Γ := by
  obtain ⟨x, hx, hxp, h⟩ := hp
  refine ⟨x, hx, hxp, h.imp (fun h ↦ ?_) fun h ↦ ⟨smul_ne_zero ht.ne' h.1, ?_⟩⟩
  · exact hcone _ h t ht
  · exact (congrArg (t • ·) h.2).trans (smul_zero t)

/-- If `Γ` contains no zero covector, neither does `f_* (Γ, K)`. -/
theorem ne_zero_of_mem_covectorPushforward (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)
    {p : TauCeti.CotangentBundle J Y} (hp : p ∈ f.covectorPushforward K Γ) : p.snd ≠ 0 := by
  obtain ⟨x, -, -, h | h⟩ := hp
  · intro hp0
    exact hΓ0 _ h ((congrArg (· ∘L mfderiv I J f x) hp0).trans (ContinuousLinearMap.zero_comp _))
  · exact h.1

/-- The covectors of `f_* (Γ, K)` lie over `f(K)`. -/
theorem proj_mem_image_of_mem_covectorPushforward {p : TauCeti.CotangentBundle J Y}
    (hp : p ∈ f.covectorPushforward K Γ) : p.proj ∈ f '' K :=
  let ⟨x, hx, hxp, _⟩ := mem_covectorPushforward.1 hp
  ⟨x, hx, hxp⟩

/-- **Pushing covectors forward is functorial** for `C^n` maps, `n ≠ 0`:
`(g ∘ f)_* (Γ, K) = g_* (f_* (Γ, K), f(K))`, since `ζ ∘ D (g ∘ f)(x) = (ζ ∘ D g(f x)) ∘ D f(x)`. -/
theorem covectorPushforward_comp {E'' H'' Z : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {L : ModelWithCorners ℝ E'' H''} [TopologicalSpace Z]
    [ChartedSpace H'' Z] (hn : n ≠ 0) (g : C^n⟮J, Y; L, Z⟯) (f : C^n⟮I, X; J, Y⟯) (K : Set X)
    (Γ : Set (TauCeti.CotangentBundle I X)) :
    (g.comp f).covectorPushforward K Γ =
      g.covectorPushforward (f '' K) (f.covectorPushforward K Γ) := by
  -- The base point `z` of `ζ` is kept general, so that the chain rule rewrites the conditions.
  have hcomp (x : X) {z : Z} (ζ : TangentSpace L z →L[ℝ] ℝ) :
      ζ ∘L mfderiv I L (g.comp f) x = (ζ ∘L mfderiv J L g (f x)) ∘L mfderiv I J f x := by
    rw [ContMDiffMap.mfderiv_comp hn g f x]
    exact (ContinuousLinearMap.comp_assoc _ _ _).symm
  ext ⟨z, ζ⟩
  simp only [mem_covectorPushforward, hcomp]
  constructor
  · rintro ⟨x, hx, hz, h⟩
    refine ⟨f x, ⟨x, hx, rfl⟩, hz, ?_⟩
    by_cases h0 : ζ ∘L mfderiv J L g (f x) = 0
    · by_cases hζ : ζ = 0
      · exact Or.inl ⟨x, hx, rfl, Or.inl (h.resolve_right fun h ↦ h.1 hζ)⟩
      · exact Or.inr ⟨hζ, h0⟩
    · exact Or.inl ⟨x, hx, rfl, h.imp_right fun h ↦ ⟨h0, h.2⟩⟩
  · rintro ⟨y, hy, hz, ⟨x, hx, rfl, h⟩ | ⟨hζ, h0⟩⟩
    · exact ⟨x, hx, hz, h.imp_right fun h ↦ ⟨fun hζ ↦ h.1 ((congrArg
        (· ∘L mfderiv J L g (f x)) hζ).trans (ContinuousLinearMap.zero_comp _)), h.2⟩⟩
    · obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, hx, hz, Or.inr ⟨hζ, by rw [h0, ContinuousLinearMap.zero_comp]⟩⟩

/-- The covectors of an open subset `U` whose image in `T*X` lies in `Γ`, pushed forward along the
inclusion of `U`, lie in `Γ`. -/
theorem covectorPushforward_subtypeVal_subset (U : Opens X) (C : Set U) :
    covectorPushforward (subtypeVal U : C^n⟮I, U; I, X⟯) C
      (TauCeti.CotangentBundle.openInclusion U ⁻¹' Γ) ⊆ Γ := by
  rintro ⟨y, η⟩ hp
  obtain ⟨x, -, rfl, h⟩ := mem_covectorPushforward.1 hp
  -- `subtypeVal U` coerces to `Subtype.val` by `rfl` (`coe_subtypeVal`); rewriting the coercion
  -- itself would also rewrite the base point of the covector, on which `η`'s type depends.
  rw [show mfderiv I I (subtypeVal U : U → X) x = _ from
    TauCeti.Manifold.mfderiv_subtype_val x] at h
  have hη : TauCeti.CotangentBundle.openInclusion U (TotalSpace.mk x
      (η ∘L (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap)) =
        TotalSpace.mk (x : X) η :=
    TauCeti.CotangentBundle.ext (TauCeti.CotangentBundle.proj_openInclusion U _) fun v ↦
      (TauCeti.CotangentBundle.openInclusion_snd_apply U _ v).trans
        (congrArg η ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).apply_symm_apply v))
  rcases h with h | ⟨h0, h⟩
  · rwa [mem_preimage, hη] at h
  · refine absurd ?_ h0
    have := (TauCeti.CotangentBundle.openInclusion_snd_eq_zero_iff U (z := TotalSpace.mk x
      (η ∘L (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap))).2 h
    rwa [hη] at this

end ContMDiffMap
