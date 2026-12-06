/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.YSliceOrientation
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.SourceBroken
import TauCeti.Analysis.Normed.Module.Orientation

/-!
# Orientations of the Y-slices near a Y-flow line broken at the root

Let `f₀`, `f₁` and `f₂` be Morse functions on a compact boundaryless manifold `M`, with
pseudo-gradients `X₀`, `X₁` and `X₂` adapted to them and linear in Morse charts `φp`, `φa` of `f₀`
at critical points `p`, `a`, `φq` of `f₁` at `q` and `φr` of `f₂` at `r`. At a point `w` of the
Y-slice `W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)` the comparison map
`C_{p,qr}(w) : Vp → Vq × Vr` (`TauCeti.IsAdaptedPseudoGradient.morseYComparison`) reads the
unstable frame of `W^u_{X₀}(p)` through the normal coordinates of `W^s_{X₁}(q)` and of
`W^s_{X₂}(r)`. Its kernel is the tangent space of the Y-slice, which
`TauCeti.IsAdaptedPseudoGradient.morseYSliceOrientation` orients.

When `ind p = ind q + ind r + 1` the Y-slice is one-dimensional, and some of its arcs break at
the root: they accumulate on configurations `(y₀, z₀)` of a trajectory of `X₀` from `p` to a
critical point `a` with `ind a = ind q + ind r` through `y₀`, and a point `z₀` of the rigid
Y-slice `W^u_{X₀}(a) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`, the Y-flow lines broken at the root of
`TauCeti.morseRootBrokenDiagonalSet`. Such a configuration carries the product `ε(y₀) ε(z₀)` of the
sign of the trajectory (`TauCeti.IsAdaptedPseudoGradient.trajectorySign`) and of the sign of the
Y-flow line (`TauCeti.IsAdaptedPseudoGradient.morseYSign`), which is the sign
`TauCeti.IsAdaptedPseudoGradient.morseRootBrokenDiagonalSign` counted by `Δ ∘ ∂` in the chain-map
identity of the integral Morse diagonal. This file compares the orientation of the arcs near such a
configuration with that sign, as `TauCeti.Geometry.Manifold.Morse.Boundary.Pair.SourceBroken` does
for the intersections of a pair.

* **The comparison maps converge.** Let `wₙ` be points of the Y-slice tending to `z₀`, with times
  `Tₙ → ∞` such that `Φ_{-Tₙ} wₙ → y₀` for the flow `Φ` of `X₀`. Then

  `C_{p,qr}(wₙ) → C_{a,qr}(z₀) ∘ snd ∘ C_{pa}(y₀)`

  (`TauCeti.IsAdaptedPseudoGradient.tendsto_morseYComparison_of_rootBroken`), where `C_{pa}(y₀)`
  is the comparison map of the trajectory
  (`TauCeti.IsAdaptedPseudoGradient.trajectoryComparison`). The two components of `C_{p,qr}` are
  the comparison maps of the pairs `(X₀, X₁)` and `(X₀, X₂)`, and each converges by the λ-lemma on
  frames, `TauCeti.IsAdaptedPseudoGradient.tendsto_pairComparison_of_sourceBroken`.
* **The orientation of the limiting kernel.** Under the Morse–Smale conditions, both
  `A = C_{pa}(y₀) : Vp → ℝ × Va` and `B = C_{a,qr}(z₀) : Va → Vq × Vr` are isomorphisms
  (`TauCeti.IsAdaptedPseudoGradient.bijective_trajectoryComparison`,
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.bijective_morseYComparison`), so the limit
  `B ∘ snd ∘ A` is onto with kernel the line `A⁻¹ (ℝ × 0)`, spanned by the vector `g` with
  `A g = (1, 0)`, which the unstable frame `F_p` of `W^u_{X₀}(p)` at `y₀` sends to a positive
  multiple of `-X₀ y₀`. Orient it as the Y-slices are oriented, from the orientation `o₀` of `Vp`
  and the ordered product orientation `o₁ × o₂` of `Vq × Vr`, subspace first. Then a vector `v` of
  the kernel is positive exactly when `ε(y₀) ε(z₀) df₀ (F_p v) > 0`
  (`TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_shortExactLeft_ker_iff_of_rootBroken`).
  The linear algebra is `Orientation.basis_orientation_eq_shortExactLeft_ker_comp_snd_iff`, with
  the oriented space `Vq × Vr` in place of the unstable space of a single critical point.
* **The orientation of the arcs.** The orientations of the kernels of convergent surjections, read
  on vectors converging to a basis of the limiting kernel, are eventually that of the limit
  (`Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto`). So at the points `wₙ`,
  a vector of `Vp` close to `v` spanning the tangent line of the Y-slice, read through the unstable
  frame, is positive for its orientation exactly when `ε(y₀) ε(z₀) df₀ (F_p v) > 0`
  (`TauCeti.IsAdaptedPseudoGradient.eventually_morseYSliceOrientation_eq_iff_of_rootBroken`).

These are the ends broken at the root of the compactified one-dimensional Y-slices, oriented
against their signs. The vanishing of the signed count of all the oriented ends is the geometric
half of the chain-map identity of the integral Morse diagonal
(`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalMap_comp_signedMorseBoundary_eq_iff`), and so
of the Leibniz rule of the integral Morse cup product. The ends broken at the two leaves are treated
in `TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.LeafBroken`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `tendsto_morseYComparison_of_rootBroken`: the comparison maps near a Y-flow line broken at the
  root tend to `C_{a,qr}(z₀) ∘ snd ∘ C_{pa}(y₀)`.
* `IsMorseSmaleTriple.surjective_morseYComparison_comp_snd_trajectoryComparison`: for
  `ind p = ind a + 1` this limit is onto; when `ind a = ind q + ind r` its kernel is a line
  (`TauCeti.IsAdaptedPseudoGradient.finrank_ker_of_surjective_prod`).
* `basis_orientation_eq_shortExactLeft_ker_iff_of_rootBroken`: the orientation of that kernel is
  given by the product of the signs of the trajectory and of the Y-flow line.
* `eventually_morseYSliceOrientation_eq_iff_of_rootBroken`: so is the orientation of the
  one-dimensional Y-slice near the broken Y-flow line.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 and Appendix A (Y-flow lines, the
  boundary of their one-dimensional moduli spaces and its orientation).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the spaces of trajectories and of their
  broken ends).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ : M → ℝ} {X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {p a q r : M}
  {φp : MorseChart E f₀ p} {φa : MorseChart E f₀ a} {φq : MorseChart E f₁ q}
  {φr : MorseChart E f₂ r}

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφa : ∀ y ∈ φa.toChart.source,
    φa.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φa.toChart y (X₀ y)) =
      fun i ↦ -(φa.weight i * φa.coord (φa.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₂ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
include hφp hφa hφq hφr

/-! ### The limit of the comparison maps -/

/-- **Comparison maps of a Y-slice near a Y-flow line broken at the root.** Let `y₀` be a point of
`W^u_{X₀}(p) ∩ W^s_{X₀}(a)`, on a trajectory of `X₀` from `p` to `a`, and `z₀` a point of the
Y-slice `W^u_{X₀}(a) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`. Let `wₙ` be points of the Y-slice
`W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)` tending to `z₀`, and `Tₙ → ∞` with `Φ_{-Tₙ} wₙ → y₀` for
the flow `Φ` of `X₀`. Then the comparison maps `C_{p,qr}(wₙ)` tend to

`C_{a,qr}(z₀) ∘ snd ∘ C_{pa}(y₀)`,

the comparison map of `z₀` after the normal coordinates of `W^s_{X₀}(a)` along the unstable frame
of `W^u_{X₀}(p)` at `y₀`. -/
theorem tendsto_morseYComparison_of_rootBroken (hf₀ : IsMorse 𝓘(ℝ, E) f₀) {y₀ z₀ : M}
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.morseYSlice hX₁ hX₂ a q r)
    {ι : Type*} {l : Filter ι} {w : ι → M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 z₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.morseYSlice hX₁ hX₂ p q r) (hT : Tendsto T l atTop)
    (hy : Tendsto (fun n ↦ hX₀.flow (-T n) (w n)) l (𝓝 y₀)) :
    Tendsto (fun n ↦ hX₀.morseYComparison hX₁ hX₂ φp φq φr (w n)) l
      (𝓝 ((hX₀.morseYComparison hX₁ hX₂ φa φq φr z₀).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀)))) := by
  -- The two components are the comparison maps of the pairs `(X₀, X₁)` and `(X₀, X₂)`, which
  -- converge near a configuration broken at the source.
  obtain ⟨hza, hzq, hzr⟩ := (hX₀.mem_morseYSlice hX₁ hX₂).1 hz₀
  have hwl' := hwl.mono fun _ hn ↦ (hX₀.mem_morseYSlice hX₁ hX₂).1 hn
  have h₁ := tendsto_pairComparison_of_sourceBroken hφp hφa hφq hf₀ hy₀ ⟨hza, hzq⟩ hw
    (hwl'.mono fun _ hn ↦ ⟨hn.1, hn.2.1⟩) hT hy
  have h₂ := tendsto_pairComparison_of_sourceBroken hφp hφa hφr hf₀ hy₀ ⟨hza, hzr⟩ hw
    (hwl'.mono fun _ hn ↦ ⟨hn.1, hn.2.2⟩) hT hy
  -- Pairing continuous linear maps is continuous.
  have hprod : Tendsto (fun n ↦ (hX₀.pairComparison hX₁ φp φq (w n)).prod
      (hX₀.pairComparison hX₂ φp φr (w n))) l
      (𝓝 (((hX₀.pairComparison hX₁ φa φq z₀).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
        (hX₀.trajectoryComparison φp φa y₀))).prod ((hX₀.pairComparison hX₂ φa φr z₀).comp
          ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))))) :=
    ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.tendsto _).comp (h₁.prodMk_nhds h₂)
  convert hprod using 2 <;> ext v : 1 <;> simp

/-! ### The orientation of the limiting kernel -/

section Orientation

variable {y₀ z₀ : M}

/-- **The limit at a Y-flow line broken at the root is onto.** For a Morse–Smale `X₀` forming a
Morse–Smale triple with `X₁` and `X₂`, and `ind p = ind a + 1`, at points `y₀` of a trajectory of
`X₀` from `p` to `a` and `z₀` of the Y-slice `W^u_{X₀}(a) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`, the map
`C_{a,qr}(z₀) ∘ snd ∘ C_{pa}(y₀)` is onto. -/
theorem IsMorseSmaleTriple.surjective_morseYComparison_comp_snd_trajectoryComparison
    (h₀ : hX₀.IsMorseSmale) (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.morseYSlice hX₁ hX₂ a q r) :
    Surjective ((hX₀.morseYComparison hX₁ hX₂ φa φq φr z₀).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))) :=
  (h.surjective_morseYComparison hφa hφq hφr hf₀ hz₀).comp
    (Prod.snd_surjective.comp (bijective_trajectoryComparison hφp hφa h₀ hf₀ hpa hy₀).2)

/-- **The orientation at a Y-flow line broken at the root.** Let `X₀` be Morse–Smale, forming a
Morse–Smale triple with `X₁` and `X₂`, and `p`, `a` critical points of `f₀`, `q` of `f₁` and `r` of
`f₂` with `ind p = ind a + 1` and `ind a = ind q + ind r`, with orientations `o₀`, `oa`, `o₁`, `o₂`
of their unstable manifolds. Let `y₀` be a point of a trajectory of `X₀` from `p` to `a` and `z₀` a
point of the Y-slice `W^u_{X₀}(a) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`. Orient the kernel of the limit
`G = C_{a,qr}(z₀) ∘ snd ∘ C_{pa}(y₀)` of the comparison maps
(`TauCeti.IsAdaptedPseudoGradient.tendsto_morseYComparison_of_rootBroken`) from `o₀` and
`o₁ × o₂`, subspace first, as `TauCeti.IsAdaptedPseudoGradient.morseYSliceOrientation` orients the
Y-slices. Then a vector `v` spanning this kernel is positive exactly when
`ε(y₀) ε(z₀) df₀ (F_p v) > 0`, where `ε(y₀)` is the sign of the trajectory, `ε(z₀)` the sign of the
Y-flow line, and `F_p` the unstable frame of `W^u_{X₀}(p)` at `y₀`. -/
theorem basis_orientation_eq_shortExactLeft_ker_iff_of_rootBroken (h₀ : hX₀.IsMorseSmale)
    (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (hpqr : manifoldMorseIndex 𝓘(ℝ, E) f₀ a =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r)
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.morseYSlice hX₁ hX₂ a q r)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oa : Orientation ℝ ({i // φa.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ a)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (b : Basis (Fin 1) ℝ (LinearMap.ker ((hX₀.morseYComparison hX₁ hX₂ φa φq φr z₀).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))).toLinearMap)) :
    b.orientation = Orientation.shortExactLeft (Submodule.injective_subtype _)
        (LinearMap.exact_subtype_ker_map _)
        (h.surjective_morseYComparison_comp_snd_trajectoryComparison hφp hφa hφq hφr h₀ hf₀ hpa
          hy₀ hz₀)
        (finrank_ker_of_surjective_prod
          (h.surjective_morseYComparison_comp_snd_trajectoryComparison hφp hφa hφq hφr h₀ hf₀ hpa
            hy₀ hz₀) (by omega))
        (φq.finrank_negativeWeight_fun_prod φr) (Orientation.reindex ℝ _ (finCongr (by omega)) o₀)
        (o₁.prod o₂ φq.finrank_negativeWeight_fun φr.finrank_negativeWeight_fun) ↔
      0 < (hX₀.trajectorySign φp φa o₀ oa hpa y₀ *
          hX₀.morseYSign hX₁ hX₂ φa φq φr oa o₁ o₂ hpqr z₀ : ℝ) *
        mvfderiv 𝓘(ℝ, E) f₀ y₀ (hX₀.unstableFrame φp y₀ (b 0)) := by
  have hA := bijective_trajectoryComparison hφp hφa h₀ hf₀ hpa hy₀
  have hB := h.bijective_morseYComparison hφa hφq hφr hf₀ hpqr hz₀
  obtain ⟨u₁, hu₁, h₁⟩ := exists_trajectorySign_eq_and_map_eq (op := o₀) (oq := oa) (hpq := hpa) hA
  obtain ⟨u₂, hu₂, h₂⟩ :=
    exists_morseYSign_eq_and_map_eq (o₀ := oa) (o₁ := o₁) (o₂ := o₂) (hpqr := hpqr) hB
  -- Read the two signs as the units by which the comparison maps of the trajectory and of the
  -- Y-flow line carry the orientations, with the indices recast to `ind q + ind r`.
  have h₁' : Orientation.map _ (LinearEquiv.ofBijective _ hA)
      (Orientation.reindex ℝ _ (finCongr (by omega)) o₀) =
      Units.map (Int.castRingHom ℝ).toMonoidHom u₁ •
        (Basis.singleton (Fin 1) ℝ).orientation.prod
          (Orientation.reindex ℝ _ (finCongr hpqr) oa) (finrank_self ℝ)
          (φa.finrank_negativeWeight_fun.trans hpqr) := by
    rw [Orientation.map_reindex, h₁]
    simp [MorseChart.trajectoryTargetOrientation_def, Orientation.prod_reindex_finCongr_right]
  have h₂' : Orientation.map _ (LinearEquiv.ofBijective _ hB)
      (Orientation.reindex ℝ _ (finCongr hpqr) oa) =
      Units.map (Int.castRingHom ℝ).toMonoidHom u₂ •
        o₁.prod o₂ φq.finrank_negativeWeight_fun φr.finrank_negativeWeight_fun := by
    rw [Orientation.map_reindex, h₂]
    simp
  rw [Orientation.basis_orientation_eq_shortExactLeft_ker_comp_snd_iff _ _
    (fun _ ↦ by simp [LinearEquiv.ofBijective_apply]) _ _ _ _ _ _ h₁' h₂', hu₁, hu₂]
  simp

/-- **The orientation of the Y-slice near a Y-flow line broken at the root.** Let `X₀` be
Morse–Smale, forming a Morse–Smale triple with `X₁` and `X₂`, and `p`, `a` critical points of `f₀`,
`q` of `f₁` and `r` of `f₂` with `ind p = ind a + 1` and `ind a = ind q + ind r`, so that the
Y-slice `W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)` is one-dimensional, oriented by
`TauCeti.IsAdaptedPseudoGradient.morseYSliceOrientation`. Let `y₀` be a point of a trajectory of
`X₀` from `p` to `a`, `z₀` a point of the Y-slice `W^u_{X₀}(a) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`, and
`wₙ` points of the one-dimensional Y-slice tending to `z₀` with `Φ_{-Tₙ} wₙ → y₀` for times
`Tₙ → ∞`. Let `vₙ ∈ Vp` tend to a vector `v₀` spanning the kernel of the limit
`C_{a,qr}(z₀) ∘ snd ∘ C_{pa}(y₀)`. Then eventually, whenever `vₙ` spans the tangent line of the
Y-slice at `wₙ`, read through the unstable frame, it is positive for the orientation of the Y-slice
exactly when `ε(y₀) ε(z₀) df₀ (F_p v₀) > 0`, where `ε(y₀)` is the sign of the trajectory, `ε(z₀)`
that of the Y-flow line and `F_p` the unstable frame of `W^u_{X₀}(p)` at `y₀`. -/
theorem eventually_morseYSliceOrientation_eq_iff_of_rootBroken (h₀ : hX₀.IsMorseSmale)
    (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (hpqr : manifoldMorseIndex 𝓘(ℝ, E) f₀ a =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r)
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.morseYSlice hX₁ hX₂ a q r)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oa : Orientation ℝ ({i // φa.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ a)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (b₀ : Basis (Fin 1) ℝ (LinearMap.ker ((hX₀.morseYComparison hX₁ hX₂ φa φq φr z₀).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))).toLinearMap))
    {ι : Type*} {l : Filter ι} {w : ι → M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 z₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.morseYSlice hX₁ hX₂ p q r) (hT : Tendsto T l atTop)
    (hy : Tendsto (fun n ↦ hX₀.flow (-T n) (w n)) l (𝓝 y₀))
    {v : ι → Fin 1 → {i // φp.weight i < 0} → ℝ}
    (hv : Tendsto v l (𝓝 fun i ↦ (b₀ i : {i // φp.weight i < 0} → ℝ))) :
    ∀ᶠ n in l, ∀ (hC : Surjective (hX₀.morseYComparison hX₁ hX₂ φp φq φr (w n)))
      (b : Basis (Fin 1) ℝ
        (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr (w n)).toLinearMap)),
      (∀ i, (b i : {i // φp.weight i < 0} → ℝ) = v n i) →
      (hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ (by omega) (w n) hC = b.orientation ↔
        0 < (hX₀.trajectorySign φp φa o₀ oa hpa y₀ *
            hX₀.morseYSign hX₁ hX₂ φa φq φr oa o₁ o₂ hpqr z₀ : ℝ) *
          mvfderiv 𝓘(ℝ, E) f₀ y₀ (hX₀.unstableFrame φp y₀ (b₀ 0))) := by
  -- The kernel orientations along the convergent comparison maps are read off the limit, which
  -- `basis_orientation_eq_shortExactLeft_ker_iff_of_rootBroken` computes.
  filter_upwards [Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto
    (tendsto_morseYComparison_of_rootBroken hφp hφa hφq hφr hf₀ hy₀ hz₀ hw hwl hT hy)
    (h.surjective_morseYComparison_comp_snd_trajectoryComparison hφp hφa hφq hφr h₀ hf₀ hpa hy₀
      hz₀) b₀ hv (φq.finrank_negativeWeight_fun_prod φr)
    (Orientation.reindex ℝ _ (finCongr (by omega)) o₀)
    (o₁.prod o₂ φq.finrank_negativeWeight_fun φr.finrank_negativeWeight_fun)]
    with n hn hC b hb
  rw [eq_comm, morseYSliceOrientation_def]
  exact (hn hC (finrank_ker_morseYComparison hC (by omega)) b hb).trans
    (basis_orientation_eq_shortExactLeft_ker_iff_of_rootBroken hφp hφa hφq hφr h₀ h hf₀ hpa hpqr
      hy₀ hz₀ o₀ oa o₁ o₂ b₀)

end Orientation

end IsAdaptedPseudoGradient

end TauCeti
