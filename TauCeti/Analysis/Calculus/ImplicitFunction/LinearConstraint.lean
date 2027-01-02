/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Transverse zeros under a linear constraint

Let `F (p, e)` be a map of Banach spaces that vanishes at `(p₀, e₀)`, and let `G` be a continuous
linear map. In an equation with symmetries, the zeros `p` of `F (·, e)` are not isolated, and
`G (p - p₀) = 0` is a slice for the symmetries. If `v ↦ (G v, F' (v, 0))` is bijective, where `F'`
is the derivative of `F` at `(p₀, e₀)`, then the implicit function theorem gives exactly one zero of
`F (·, e)` in the slice near `p₀` for `e` near `e₀`.

The parameters `e l` of this file depend on an index `l` and converge to `e₀` along a filter. No
topology on the indices is needed, so the statement applies to sequences and to continuous families.

## Main results

* `HasStrictFDerivAt.exists_tendsto_eq_zero_of_bijective_prodMk`: existence, convergence and local
  uniqueness of the constrained zeros.
-/

public section

open Filter
open scoped Topology

/-- **Persistence of a transverse zero under a linear constraint.** Let `F` have the strict
derivative `F'` at a zero `(p₀, e₀)`, and let `G` be a continuous linear map such that
`v ↦ (G v, F' (v, 0))` is bijective. If `e l → e₀`, then there are `v l → 0` with `G (v l) = 0` and
`F (p₀ + v l, e l) = 0`, and these are the only such points near `0`. -/
theorem HasStrictFDerivAt.exists_tendsto_eq_zero_of_bijective_prodMk {𝕜 E H K K₀ Λ : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup K] [NormedSpace 𝕜 K] [CompleteSpace K] [NormedAddCommGroup K₀]
    [NormedSpace 𝕜 K₀] [CompleteSpace K₀] {F : E × H → K} {F' : E × H →L[𝕜] K}
    {G : E →L[𝕜] K₀} {p₀ : E} {e₀ : H} (hF : HasStrictFDerivAt F F' (p₀, e₀))
    (hb : Function.Bijective fun v ↦ (G v, F' (v, 0))) (h₀ : F (p₀, e₀) = 0)
    {ℓ : Filter Λ} {e : Λ → H} (he : Tendsto e ℓ (𝓝 e₀)) :
    ∃ v : Λ → E, Tendsto v ℓ (𝓝 0) ∧ (∀ᶠ l in ℓ, G (v l) = 0 ∧ F (p₀ + v l, e l) = 0) ∧
      ∀ᶠ x : E × Λ in 𝓝 0 ×ˢ ℓ, G x.1 = 0 → F (p₀ + x.1, e x.2) = 0 → x.1 = v x.2 := by
  -- The implicit function theorem for `Φ (e, v) = (G v, F (p₀ + v, e))` at `(e₀, 0)`.
  rw [← add_zero p₀] at hF
  have hsnd : HasStrictFDerivAt (Prod.snd : H × E → E) (.snd 𝕜 H E) (e₀, 0) :=
    hasStrictFDerivAt_snd
  have hΦ := (G.hasStrictFDerivAt.comp (e₀, (0 : E)) hsnd).prodMk
    (HasStrictFDerivAt.comp (g := F) (f := fun x : H × E ↦ (p₀ + x.2, x.1)) (e₀, (0 : E)) hF
      ((hsnd.const_add p₀).prodMk hasStrictFDerivAt_fst))
  have hinv : ((G ∘L .snd 𝕜 H E).prod (F' ∘L (ContinuousLinearMap.snd 𝕜 H E).prod (.fst 𝕜 H E)) ∘L
      .inr 𝕜 H E).IsInvertible :=
    -- The operator is `v ↦ (G v, F' (v, 0))` by definition of the compositions, `inr` and the
    -- projections, so `hb` is its bijectivity.
    ContinuousLinearMap.isInvertible_iff_bijective.2 hb
  have hval (x : H × E) : (G x.2, F (p₀ + x.2, x.1)) = (G 0, F (p₀ + 0, e₀)) ↔
      G x.2 = 0 ∧ F (p₀ + x.2, x.1) = 0 := by
    rw [Prod.mk.injEq, map_zero, add_zero, h₀]
  refine ⟨fun l ↦ hΦ.implicitFunctionOfProdDomain hinv (e l),
    (hΦ.tendsto_implicitFunctionOfProdDomain hinv).comp he,
    (he.eventually (hΦ.eventually_apply_implicitFunctionOfProdDomain hinv)).mono
      fun l h ↦ (hval (e l, _)).1 h, ?_⟩
  have ht : Tendsto (fun x : E × Λ ↦ (e x.2, x.1)) (𝓝 0 ×ˢ ℓ) (𝓝 (e₀, 0)) :=
    (he.comp tendsto_snd).prodMk_nhds tendsto_fst
  filter_upwards [ht.eventually
    (hΦ.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv)] with x h hG hx
  exact (h.1 ((hval (e x.2, x.1)).2 ⟨hG, hx⟩)).symm
