/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Orientation
import TauCeti.Analysis.Normed.Module.Orientation.KernelLine
import TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.SourceBroken
import TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.TargetBroken
import TauCeti.LinearAlgebra.Orientation.SplitLine

/-!
# The orientation of a tree slice near trees broken at the root or at a leaf

Let `X₀`, `X₁`, `X₂`, `X₃`, `Y` and `Y'` be pseudo-gradients adapted to Morse functions `f₀`, `f₁`,
`f₂`, `f₃`, `g` and `g'` on a compact manifold, Morse–Smale for trees, and `p`, `q`, `r` and `s`
critical points of `f₀`, `f₁`, `f₂` and `f₃` with `ind p = ind q + ind r + ind s`. The metric flow
trees from `p` to `q`, `r` and `s` form a one-dimensional tree slice, oriented by
`TauCeti.IsAdaptedPseudoGradient.morseTreeSliceOrientation`. At bounded length its arcs end at
trees broken once, at the root or at one of the three leaves:

* at the root, a trajectory of `X₀` from `p` to a critical point `a` with `ind p = ind a + 1`,
  through a point `y₀`, followed by a rigid tree `x₀` from `a` to `q`, `r` and `s`;
* at a leaf, say the first, a rigid tree `x₀` from `p` to `b`, `r` and `s`, for a critical point `b`
  of `f₁` with `ind b = ind q + 1`, followed by a trajectory of `X₁` from `b` to `q`, through a
  point `z₀`.

This file computes the direction of the orientation near these ends. Trees `x` near a tree broken at
the root have `Ψ_{-T} v` near `y₀`, for the root vertex `v` of `x`, the flow `Ψ` of `X₀` and a large
time `T`; along a positively oriented tangent vector of the tree slice, the derivative of
`f₀ ∘ Ψ_{-T}` at the root vertex has the sign

`-ε(y₀) ε(x₀)`,

for the signs `TauCeti.IsAdaptedPseudoGradient.trajectorySign` of the trajectory and
`TauCeti.IsAdaptedPseudoGradient.morseTreeSign` of the rigid tree. Trees `x` near a tree broken at a
leaf have `Ψ_T (S x)` near `z₀`, for the vertex `S x` at which that leaf starts, the flow `Ψ` of the
pseudo-gradient `Xⱼ` of the leaf and a large time `T`; along a positively oriented tangent vector,
the derivative of `fⱼ ∘ Ψ_T ∘ S` has the sign

`κ ε(x₀) ε(z₀)`, with `κ = 1`, `(-1) ^ ind q` and `(-1) ^ (ind q + ind r)`

at the first, second and third leaf. The products `ε(y₀) ε(x₀)` and `κ ε(x₀) ε(z₀)` are the summands
of the terms of `TauCeti.IsAdaptedPseudoGradient.signedMorseTreeDefect` counting the trees broken at
the root and at the leaves, in the associativity homotopy formula for the signed counts of rigid
trees; `κ` is the Koszul sign of moving the boundary past the preceding leaves, and the remaining
sign `-1` at the root is that of exchanging the line of lengths with the direction of the
trajectory.

## The argument

A rigid tree `x₀` has nonzero length, so the trees near it have one shape. Each of their leaves
starts at the image of the root vertex under a smooth family `Φⱼ` of maps depending on the length,
and the comparison map `C : ℝ × Vp → Vq × Vr × Vs` of a tree consists of the comparison maps of the
parametrized pairs `(X₀, Xⱼ)` along these three families
(`TauCeti.IsAdaptedPseudoGradient.exists_eventually_morseTreeComparison_eq_prod`). Hence the limits
of the comparison maps follow from those of parametrized pairs broken at the source or at the
target, which rest on the λ-lemma:

* at the root, `C(wₙ) → C(x₀) ∘ (id × (snd ∘ C_{pa}(y₀)))`;
* at a leaf, `C(wₙ) → P ∘ C(x₀)`, where `P` applies `snd ∘ C(z₀)` to the component of the broken
  leaf and the identity to the other two.

The derivatives above, rescaled by `e^{T}` at the root and by `e^{-T}` at a leaf, converge to the
missing first component of the comparison map of the trajectory. So next to them the comparison maps
converge to an isomorphism `ℝ × Vp ≃ ℝ × (Vq × Vr × Vs)`, whose sign is the product of the signs of
the tree and of the trajectory and of the sign of moving the direction of the trajectory to the
front (`TauCeti.LinearAlgebra.Orientation.SplitLine`). This sign times the derivative reads the
orientations of the kernels near the limit
(`Orientation.eventually_basis_orientation_eq_shortExactLeft_iff_of_tendsto_smul`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_eventually_morseTreeComparison_eq_prod`: near a tree of nonzero length the comparison map
  consists of the comparison maps of three parametrized pairs.
* `tendsto_morseTreeComparison_of_rootBroken`, `tendsto_morseTreeComparison_of_firstLeafBroken`,
  `tendsto_morseTreeComparison_of_secondLeafBroken`,
  `tendsto_morseTreeComparison_of_thirdLeafBroken`: the limits of the comparison maps near broken
  trees.
* `eventually_basis_orientation_eq_morseTreeSliceOrientation_iff_of_rootBroken`,
  `eventually_basis_orientation_eq_morseTreeSliceOrientation_iff_of_firstLeafBroken`,
  `eventually_basis_orientation_eq_morseTreeSliceOrientation_iff_of_secondLeafBroken`,
  `eventually_basis_orientation_eq_morseTreeSliceOrientation_iff_of_thirdLeafBroken`: the direction
  of the orientation of the tree slice near broken trees.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 and Appendix A (the ends of the
  one-dimensional moduli spaces of metric trees with three leaves, and their orientations).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the spaces of trajectories and of their
  broken ends).
* J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*, Springer, 1982, Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

/-- Continuous linear maps to a product converge when their components do. -/
private theorem tendsto_clm_prod {V W W' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
    {ι : Type*} {l : Filter ι} {A : ι → V →L[ℝ] W} {B : ι → V →L[ℝ] W'} {A₀ : V →L[ℝ] W}
    {B₀ : V →L[ℝ] W'} (hA : Tendsto A l (𝓝 A₀)) (hB : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun n ↦ (A n).prod (B n)) l (𝓝 (A₀.prod B₀)) :=
  ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.tendsto (A₀, B₀)).comp (hA.prodMk_nhds hB)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-! ### The comparison map through the leaves of the tree -/

section Families

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (hX₃ : IsAdaptedPseudoGradient f₃ X₃)
  (hY : IsAdaptedPseudoGradient g Y) (hY' : IsAdaptedPseudoGradient g' Y')

/-- The comparison map of a pair of pseudo-gradients, on the unstable directions of `ℝ × Vp`, is the
comparison map of the constant family `(t, v) ↦ v`. -/
private theorem pairComparison_comp_snd_eq {p q : M} (φp : MorseChart E f₀ p)
    (φq : MorseChart E f₁ q) (x : ℝ × M) :
    (hX₀.pairComparison hX₁ φp φq x.2).comp
        (ContinuousLinearMap.snd ℝ ℝ ({i // φp.weight i < 0} → ℝ)) =
      hX₀.parametrizedPairComparison hX₁ φp φq (fun _ v ↦ v) x := by
  refine ContinuousLinearMap.ext fun z ↦ ?_
  -- The constant family is uncurried to `Prod.snd` by definition.
  have h : mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry fun (_ : ℝ) (v : M) ↦ v) x =
      ContinuousLinearMap.snd ℝ (TangentSpace 𝓘(ℝ) x.1) (TangentSpace 𝓘(ℝ, E) x.2) := mfderiv_snd
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', pairComparison_apply,
    parametrizedPairComparison_apply, h]
  rfl

/-- **The comparison map of a tree through its leaves.** Near a tree `x₀` of nonzero length the
three leaves of a tree `x` start at the images `Φⱼ x.1 x.2` of its root vertex under three `C¹`
families of maps, depending on the length, and the comparison map of `x` consists of the comparison
maps of the parametrized pairs `(X₀, X₁)`, `(X₀, X₂)` and `(X₀, X₃)` along these families. -/
theorem exists_eventually_morseTreeComparison_eq_prod {x₀ : ℝ × M} (ht : x₀.1 ≠ 0) :
    ∃ Φ₁ Φ₂ Φ₃ : ℝ → M → M, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ₁) ∧
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ₂) ∧
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ₃) ∧
      (∀ᶠ x in 𝓝 x₀, Φ₁ x.1 x.2 = morseTreeFirstLeafStart hY x ∧
        Φ₂ x.1 x.2 = morseTreeSecondLeafStart hY hY' x ∧
        Φ₃ x.1 x.2 = morseTreeThirdLeafStart hY' x) ∧
      ∀ᶠ x in 𝓝 x₀, ∀ {p q r s : M} (φp : MorseChart E f₀ p) (φq : MorseChart E f₁ q)
        (φr : MorseChart E f₂ r) (φs : MorseChart E f₃ s),
        hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x =
          (hX₀.parametrizedPairComparison hX₁ φp φq Φ₁ x).prod
            ((hX₀.parametrizedPairComparison hX₂ φp φr Φ₂ x).prod
              (hX₀.parametrizedPairComparison hX₃ φp φs Φ₃ x)) := by
  have hc : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry fun (_ : ℝ) (v : M) ↦ v) :=
    contMDiff_snd
  -- The trees near `x₀` have the sign of length of `x₀`, hence its shape.
  rcases ht.lt_or_gt with ht | ht
  · have hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry fun t v ↦ hY.flow (-t) v) :=
      hY.contMDiff_flow_neg_fst.of_le (by simp)
    have hlt : ∀ᶠ x : ℝ × M in 𝓝 x₀, x.1 < 0 :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds ht
    refine ⟨_, _, _, hΦ, hΦ, hc, hlt.mono fun x hx ↦ ?_, hlt.mono fun x hx _ _ _ _ _ _ _ _ ↦ ?_⟩
    · rw [morseTreeFirstLeafStart_of_nonpos hY hx.le,
        morseTreeSecondLeafStart_of_nonpos hY hY' hx.le,
        morseTreeThirdLeafStart_of_nonpos hY' hx.le]
      exact ⟨rfl, rfl, rfl⟩
    · rw [morseTreeComparison_eq_prod_of_neg hx, pairComparison_comp_snd_eq]
  · have hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry fun t v ↦ hY'.flow t v) :=
      hY'.contMDiff_flow_uncurry.of_le (by simp)
    have hlt : ∀ᶠ x : ℝ × M in 𝓝 x₀, 0 < x.1 :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds ht
    refine ⟨_, _, _, hc, hΦ, hΦ, hlt.mono fun x hx ↦ ?_, hlt.mono fun x hx _ _ _ _ _ _ _ _ ↦ ?_⟩
    · rw [morseTreeFirstLeafStart_of_nonneg hY hx.le,
        morseTreeSecondLeafStart_of_nonneg hY hY' hx.le,
        morseTreeThirdLeafStart_of_nonneg hY' hx.le]
      exact ⟨rfl, rfl, rfl⟩
    · rw [morseTreeComparison_eq_prod_of_nonneg hx.le, pairComparison_comp_snd_eq]

end Families

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'} {p q r s : M}
  {φp : MorseChart E f₀ p} {φq : MorseChart E f₁ q} {φr : MorseChart E f₂ r}
  {φs : MorseChart E f₃ s}

/-- The root vertex of a tree lies on the unstable manifold of the root, and the starting vertices
of its leaves, read through the families of
`TauCeti.IsAdaptedPseudoGradient.exists_eventually_morseTreeComparison_eq_prod`, on the stable
manifolds of the leaves. -/
private theorem mem_of_mem_morseTreeSlice {Φ₁ Φ₂ Φ₃ : ℝ → M → M} {x : ℝ × M}
    (hS : Φ₁ x.1 x.2 = morseTreeFirstLeafStart hY x ∧
      Φ₂ x.1 x.2 = morseTreeSecondLeafStart hY hY' x ∧
      Φ₃ x.1 x.2 = morseTreeThirdLeafStart hY' x)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) :
    x.2 ∈ hX₀.flow.unstableSet p ∧ Φ₁ x.1 x.2 ∈ hX₁.flow.stableSet q ∧
      Φ₂ x.1 x.2 ∈ hX₂.flow.stableSet r ∧ Φ₃ x.1 x.2 ∈ hX₃.flow.stableSet s := by
  rw [hS.1, hS.2.1, hS.2.2]
  exact mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hx

/-- **Reading the orientation of the tree slice near a limit of comparison maps.** If the comparison
maps `C(wₙ)`, next to linear forms `Lₙ` rescaled by positive factors, converge to `(L₀, G₀)`, whose
sign `ε` is not zero, then eventually `ε Lₙ` reads the orientation of the tree slice at `wₙ`. -/
private theorem eventually_basis_orientation_eq_iff_of_tendsto {ι : Type*} {l : Filter ι}
    {w : ι → ℝ × M} {a : ι → ℝ} (ha : ∀ n, 0 < a n)
    {L : ι → ℝ × ({i // φp.weight i < 0} → ℝ) →L[ℝ] ℝ}
    {L₀ : ℝ × ({i // φp.weight i < 0} → ℝ) →L[ℝ] ℝ}
    {G₀ : ℝ × ({i // φp.weight i < 0} → ℝ) →L[ℝ]
      ({i // φq.weight i < 0} → ℝ) × ({i // φr.weight i < 0} → ℝ) × ({i // φs.weight i < 0} → ℝ)}
    (hL : Tendsto (fun n ↦ a n • L n) l (𝓝 L₀))
    (hG : Tendsto (fun n ↦ hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs (w n)) l (𝓝 G₀))
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s))) {ε : ℤ} (hε : ε ≠ 0)
    (hsign : (Orientation.reindex ℝ _ (finCongr hk)
        ((Basis.singleton (Fin 1) ℝ).orientation.prod o₀ (finrank_self ℝ)
          φp.finrank_negativeWeight_fun)).linearMapSign
        ((Basis.singleton (Fin 1) ℝ).orientation.prod
          (o₁.prod (o₂.prod o₃ φr.finrank_negativeWeight_fun φs.finrank_negativeWeight_fun)
            φq.finrank_negativeWeight_fun (φr.finrank_negativeWeight_fun_prod φs))
          (finrank_self ℝ) (φq.finrank_negativeWeight_fun_prod_prod φr φs))
        (L₀.prod G₀).toLinearMap = ε) :
    ∀ᶠ n in l, ∀ (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs (w n)))
      (e : Basis (Fin 1) ℝ (LinearMap.ker
        (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs (w n)).toLinearMap)),
      (e.orientation = hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃
          hk (w n) hC ↔ 0 < (ε : ℝ) * L n (e 0)) := by
  have hD : Bijective (L₀.prod G₀) :=
    not_imp_comm.1 Orientation.linearMapSign_of_not_bijective (hsign.trans_ne hε)
  filter_upwards [Orientation.eventually_basis_orientation_eq_shortExactLeft_iff_of_tendsto_smul hD
    ha (tendsto_clm_prod hL hG) (φq.finrank_negativeWeight_fun_prod_prod φr φs) _ _]
    with n hn hC e
  rw [morseTreeSliceOrientation_def, hn hC (finrank_ker_prod_of_surjective_prod_prod hC hk) e,
    hsign]

/-- **Reading the orientation of the tree slice near a limit through an intermediate space.** If the
comparison maps `C(wₙ)`, next to linear forms `Lₙ` rescaled by positive factors, converge to
`(Δ₁, Δ₂) ∘ C₀` for a linear map `C₀ : ℝ × Vp → W` of sign `ε` and a linear map
`(Δ₁, Δ₂) : W → ℝ × (Vq × Vr × Vs)` of sign `δ`, and these signs are not zero, then eventually the
orientation of the tree slice at `wₙ` is read by `ε δ Lₙ`. -/
private theorem eventually_basis_orientation_eq_iff_of_tendsto_comp {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {d : ℕ} (o : Orientation ℝ W (Fin d))
    (hW : finrank ℝ W = d) {ι : Type*} {l : Filter ι} {w : ι → ℝ × M} {a : ι → ℝ}
    (ha : ∀ n, 0 < a n) {L : ι → ℝ × ({i // φp.weight i < 0} → ℝ) →L[ℝ] ℝ}
    {C₀ : ℝ × ({i // φp.weight i < 0} → ℝ) →L[ℝ] W} {Δ₁ : W →L[ℝ] ℝ}
    {Δ₂ : W →L[ℝ]
      ({i // φq.weight i < 0} → ℝ) × ({i // φr.weight i < 0} → ℝ) × ({i // φs.weight i < 0} → ℝ)}
    (hL : Tendsto (fun n ↦ a n • L n) l (𝓝 (Δ₁.comp C₀)))
    (hG : Tendsto (fun n ↦ hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs (w n)) l
      (𝓝 (Δ₂.comp C₀)))
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hd : d = 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p) {ε δ : ℤ} (hε₀ : ε ≠ 0) (hδ₀ : δ ≠ 0)
    (hε : ((Basis.singleton (Fin 1) ℝ).orientation.prod o₀ (finrank_self ℝ)
      φp.finrank_negativeWeight_fun).linearMapSign (Orientation.reindex ℝ _ (finCongr hd) o)
        C₀.toLinearMap = ε)
    (hδ : o.linearMapSign (Orientation.reindex ℝ _ (finCongr (hd.trans hk).symm)
        ((Basis.singleton (Fin 1) ℝ).orientation.prod
          (o₁.prod (o₂.prod o₃ φr.finrank_negativeWeight_fun φs.finrank_negativeWeight_fun)
            φq.finrank_negativeWeight_fun (φr.finrank_negativeWeight_fun_prod φs))
          (finrank_self ℝ) (φq.finrank_negativeWeight_fun_prod_prod φr φs)))
        (Δ₁.prod Δ₂).toLinearMap = δ) :
    ∀ᶠ n in l, ∀ (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs (w n)))
      (e : Basis (Fin 1) ℝ (LinearMap.ker
        (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs (w n)).toLinearMap)),
      (e.orientation = hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃
          hk (w n) hC ↔ 0 < ((ε * δ : ℤ) : ℝ) * L n (e 0)) := by
  have hΔ := not_imp_comm.1 Orientation.linearMapSign_of_not_bijective (hδ.trans_ne hδ₀)
  refine eventually_basis_orientation_eq_iff_of_tendsto ha hL hG o₀ o₁ o₂ o₃ hk
    (mul_ne_zero hε₀ hδ₀) ?_
  rw [← hε, ← hδ]
  exact Orientation.linearMapSign_reindex_finCongr_comp _ o _ hW hk hd (hd.trans hk).symm
    (L := C₀.toLinearMap) hΔ

/-- Comparison maps of a parametrized pair converge at a point of the parametrized intersection. -/
private theorem tendsto_parametrizedPairComparison_of_mem {Φ : ℝ → M → M}
    (hφp : ∀ y ∈ φp.toChart.source,
      φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
        fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
        fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    {x₀ : ℝ × M} (hp : x₀.2 ∈ hX₀.flow.unstableSet p) (hq : Φ x₀.1 x₀.2 ∈ hX₁.flow.stableSet q)
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × M} (hw : Tendsto w l (𝓝 x₀))
    (hwp : ∀ᶠ n in l, (w n).2 ∈ hX₀.flow.unstableSet p)
    (hwq : ∀ᶠ n in l, Φ (w n).1 (w n).2 ∈ hX₁.flow.stableSet q) :
    Tendsto (fun n ↦ hX₀.parametrizedPairComparison hX₁ φp φq Φ (w n)) l
      (𝓝 (hX₀.parametrizedPairComparison hX₁ φp φq Φ x₀)) :=
  (continuousWithinAt_parametrizedPairComparison hφp hφq hf₀ hΦ
    ⟨⟨mem_univ _, hp⟩, hq⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hw, hwp.mp (hwq.mono fun _ h h' ↦ ⟨⟨mem_univ _, h'⟩, h⟩)⟩)

/-- **The derivatives at a broken leaf.** Let the vertex `S x` at which a leaf of a tree `x` starts
be `Φ x.1 x.2` near `x₀`, on the stable manifold of `b` at `x₀`. For `wₙ → x₀` with root vertices on
`W^u_{X₀}(p)` and `Ψ_{Tₙ} (S wₙ) → z₀ ∈ W^u_{X₁}(b)` with `Tₙ → ∞`, the derivatives of `f₁ ∘ Ψ_{Tₙ}
∘ S` along the direction of the length and the unstable frame, rescaled by `e^{-Tₙ}`, converge to
the first component of the comparison map of a trajectory through `z₀` after that of the leaf at
`x₀`. -/
private theorem tendsto_exp_smul_mvfderiv_comp_flow_comp_of_leafBroken {b : M}
    {φb : MorseChart E f₁ b} {Φ : ℝ → M → M} {S : ℝ × M → M}
    (hφp : ∀ y ∈ φp.toChart.source,
      φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
        fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hφb : ∀ y ∈ φb.toChart.source,
      φb.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φb.toChart y (X₁ y)) =
        fun i ↦ -(φb.weight i * φb.coord (φb.toChart y) i))
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ)) {x₀ : ℝ × M} {z₀ : M}
    (hS : ∀ᶠ x in 𝓝 x₀, Φ x.1 x.2 = S x) (hp : x₀.2 ∈ hX₀.flow.unstableSet p)
    (hb : Φ x₀.1 x₀.2 ∈ hX₁.flow.stableSet b) (hz₀ : z₀ ∈ hX₁.flow.unstableSet b)
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 x₀))
    (hwp : ∀ᶠ n in l, (w n).2 ∈ hX₀.flow.unstableSet p) (hT : Tendsto T l atTop)
    (hz : Tendsto (fun n ↦ hX₁.flow (T n) (S (w n))) l (𝓝 z₀)) :
    Tendsto (fun n ↦ Real.exp (-T n) •
        (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (f₁ ∘ hX₁.flow (T n) ∘ S) (w n)).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp (w n).2))) l
      (𝓝 ((ContinuousLinearMap.fst ℝ ℝ _).comp ((hX₁.trajectoryComparison φb φq z₀).comp
        (hX₀.parametrizedPairComparison hX₁ φp φb Φ x₀)))) := by
  have hz' : Tendsto (fun n ↦ hX₁.flow (T n) (Φ (w n).1 (w n).2)) l (𝓝 z₀) :=
    hz.congr' ((hw.eventually hS).mono fun n hn ↦ congrArg (hX₁.flow (T n)) hn.symm)
  have h := tendsto_exp_smul_mvfderiv_comp_flow_comp_prodMap_unstableFrame_of_targetBroken hφp hφb
    hf₀ hf₁ hΦ ⟨⟨mem_univ _, hp⟩, hb⟩ hz₀ (hf₁.contMDiff.contMDiffAt.of_le (by simp)) hw hwp hT hz'
  have hlim : (ContinuousLinearMap.fst ℝ ℝ _).comp ((hX₁.trajectoryComparison φb φq z₀).comp
      (hX₀.parametrizedPairComparison hX₁ φp φb Φ x₀)) = (mvfderiv 𝓘(ℝ, E) f₁ z₀).comp
        ((hX₁.unstableFrame φb z₀).comp (hX₀.parametrizedPairComparison hX₁ φp φb Φ x₀)) :=
    ContinuousLinearMap.ext fun v ↦ congrArg Prod.fst (hX₁.trajectoryComparison_apply φb φq z₀ _)
  rw [hlim]
  -- `S` and `Φ` agree near `x₀`, hence near `wₙ`.
  refine h.congr' ((hw.eventually hS.eventually_nhds).mono fun n hn ↦ ?_)
  have heq : f₁ ∘ hX₁.flow (T n) ∘ uncurry Φ =ᶠ[𝓝 (w n)] f₁ ∘ hX₁.flow (T n) ∘ S :=
    hn.mono fun x hx ↦ congrArg (f₁ ∘ hX₁.flow (T n)) hx
  dsimp only
  rw [heq.mvfderiv_eq]

/-! ### Breaking at the root -/

section Root

variable {a : M} {φa : MorseChart E f₀ a}
  (hφp : ∀ y ∈ φp.toChart.source,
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
  (hφs : ∀ y ∈ φs.toChart.source,
    φs.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φs.toChart y (X₃ y)) =
      fun i ↦ -(φs.weight i * φs.coord (φs.toChart y) i))
include hφp hφa hφq hφr hφs

/-- **Comparison maps of trees near a tree broken at the root.** Let `y₀` be a point of a trajectory
of `X₀` from `p` to `a`, and `x₀` a tree of nonzero length from `a` to `q`, `r` and `s`. Let `wₙ` be
trees from `p` to `q`, `r` and `s` tending to `x₀`, and `Tₙ → ∞` with `Ψ_{-Tₙ} wₙ.2 → y₀` for the
flow `Ψ` of `X₀`. Then the comparison maps `C(wₙ)` tend to `C(x₀) ∘ (id × (snd ∘ C_{pa}(y₀)))`. -/
theorem tendsto_morseTreeComparison_of_rootBroken (hf₀ : IsMorse 𝓘(ℝ, E) f₀) {x₀ : ℝ × M} {y₀ : M}
    (ht : x₀.1 ≠ 0) (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hx₀ : x₀ ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a q r s)
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 x₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (hT : Tendsto T l atTop)
    (hy : Tendsto (fun n ↦ hX₀.flow (-T n) (w n).2) l (𝓝 y₀)) :
    Tendsto (fun n ↦ hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs (w n)) l
      (𝓝 ((hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φa φq φr φs x₀).comp
        ((ContinuousLinearMap.id ℝ ℝ).prodMap
          ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))))) := by
  obtain ⟨Φ₁, Φ₂, Φ₃, hΦ₁, hΦ₂, hΦ₃, hS, hC⟩ :=
    exists_eventually_morseTreeComparison_eq_prod hX₀ hX₁ hX₂ hX₃ hY hY' ht
  obtain ⟨ha, hq, hr, hs⟩ := mem_of_mem_morseTreeSlice hS.self_of_nhds hx₀
  have hmem := ((hw.eventually hS).and hwl).mono fun _ hn ↦ mem_of_mem_morseTreeSlice hn.1 hn.2
  rw [hC.self_of_nhds]
  -- The three components converge as comparison maps of parametrized pairs broken at the source.
  refine Tendsto.congr' ((hw.eventually hC).mono fun _ hn ↦ (hn _ _ _ _).symm) ?_
  exact tendsto_clm_prod
    (tendsto_parametrizedPairComparison_of_sourceBroken hφp hφa hφq hf₀ hΦ₁ hy₀
      ⟨⟨mem_univ _, ha⟩, hq⟩ hw (hmem.mono fun _ hn ↦ ⟨⟨mem_univ _, hn.1⟩, hn.2.1⟩) hT hy)
    (tendsto_clm_prod
      (tendsto_parametrizedPairComparison_of_sourceBroken hφp hφa hφr hf₀ hΦ₂ hy₀
        ⟨⟨mem_univ _, ha⟩, hr⟩ hw (hmem.mono fun _ hn ↦ ⟨⟨mem_univ _, hn.1⟩, hn.2.2.1⟩) hT hy)
      (tendsto_parametrizedPairComparison_of_sourceBroken hφp hφa hφs hf₀ hΦ₃ hy₀
        ⟨⟨mem_univ _, ha⟩, hs⟩ hw (hmem.mono fun _ hn ↦ ⟨⟨mem_univ _, hn.1⟩, hn.2.2.2⟩) hT hy))

/-- **The orientation of the tree slice near a tree broken at the root.** Let `X₀` be Morse–Smale
and the data Morse–Smale for trees, and `p`, `a`, `q`, `r` and `s` critical points with `ind p = ind
a + 1` and `ind p = ind q + ind r + ind s`, so that the tree slice from `p` to `q`, `r` and `s` is
one-dimensional. Let `y₀` be a point of a trajectory of `X₀` from `p` to `a` and `x₀` a rigid tree
from `a` to `q`, `r` and `s`. Let `wₙ` be trees from `p` to `q`, `r` and `s` tending to `x₀`, and
`Tₙ → ∞` with `Ψ_{-Tₙ} wₙ.2 → y₀` for the flow `Ψ` of `X₀`. Then eventually a vector `(τ, v)`
spanning the tangent line of the tree slice at `wₙ`, read through the unstable frame `F_p`, is
positive for its orientation exactly when

`-ε(y₀) ε(x₀) d(f₀ ∘ Ψ_{-Tₙ}) (F_p v) > 0`,

where `ε(y₀)` is the sign of the trajectory and `ε(x₀)` that of the tree. The sign `-1` is that of
exchanging the line of lengths with the direction of the trajectory. -/
theorem eventually_basis_orientation_eq_morseTreeSliceOrientation_iff_of_rootBroken
    (h₀ : hX₀.IsMorseSmale) (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    {x₀ : ℝ × M} {y₀ : M} (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hx₀ : x₀ ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a q r s)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oa : Orientation ℝ ({i // φa.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ a)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 x₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (hT : Tendsto T l atTop)
    (hy : Tendsto (fun n ↦ hX₀.flow (-T n) (w n).2) l (𝓝 y₀)) :
    ∀ᶠ n in l, ∀ (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs (w n)))
      (e : Basis (Fin 1) ℝ (LinearMap.ker
        (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs (w n)).toLinearMap)),
      (e.orientation = hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃
          (by omega) (w n) hC ↔
        0 < -(hX₀.trajectorySign φp φa o₀ oa hpa y₀ *
            hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φa φq φr φs oa o₁ o₂ o₃ hind x₀ : ℝ) *
          mvfderiv 𝓘(ℝ, E) (f₀ ∘ hX₀.flow (-T n)) (w n).2
            (hX₀.unstableFrame φp (w n).2 (e 0 : ℝ × ({i // φp.weight i < 0} → ℝ)).2)) := by
  have ht := h.fst_ne_zero_of_mem_morseTreeSlice hf₀ hind.le hx₀
  have hB := h.bijective_morseTreeComparison hφa hφq hφr hφs hf₀ hind hx₀
  have hwp := hwl.mono fun _ hn ↦
    (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hn).1
  -- The derivatives of `f₀ ∘ Ψ_{-Tₙ}`, rescaled, converge to the first component of `C_{pa}(y₀)`.
  have hL : Tendsto (fun n ↦ Real.exp (T n) •
      ((mvfderiv 𝓘(ℝ, E) (f₀ ∘ hX₀.flow (-T n)) (w n).2).comp (hX₀.unstableFrame φp (w n).2)).comp
        (ContinuousLinearMap.snd ℝ ℝ _)) l
      (𝓝 ((ContinuousLinearMap.fst ℝ ℝ _).comp ((hX₀.trajectoryComparison φp φa y₀).comp
        (ContinuousLinearMap.snd ℝ ℝ _)))) := by
    have hA : (ContinuousLinearMap.fst ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀) =
        (mvfderiv 𝓘(ℝ, E) f₀ y₀).comp (hX₀.unstableFrame φp y₀) :=
      ContinuousLinearMap.ext fun v ↦ congrArg Prod.fst (hX₀.trajectoryComparison_apply φp φa y₀ v)
    rw [← ContinuousLinearMap.comp_assoc, hA]
    exact ((continuous_id.clm_comp continuous_const).tendsto _).comp
      (hX₀.tendsto_exp_smul_mvfderiv_comp_flow_neg_comp_unstableFrame hφp hf₀
        (hf₀.contMDiff.contMDiffAt.of_le (by simp)) hy₀.1 hwp hy)
  refine (eventually_basis_orientation_eq_iff_of_tendsto (fun n ↦ Real.exp_pos (T n)) hL
    (tendsto_morseTreeComparison_of_rootBroken hφp hφa hφq hφr hφs hf₀ ht hy₀ hx₀ hw hwl hT hy)
    o₀ o₁ o₂ o₃ (by omega) (ε := -(hX₀.trajectorySign φp φa o₀ oa hpa y₀ *
      hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φa φq φr φs oa o₁ o₂ o₃ hind x₀)) ?_ ?_).mono
    fun n hn hC e ↦ by simpa using hn hC e
  · rcases trajectorySign_eq_one_or_eq_neg_one hφp hφa h₀ hf₀ (op := o₀) (oq := oa) (hpq := hpa) hy₀
      with h1 | h1 <;>
    rcases morseTreeSign_eq_one_or_eq_neg_one_of_bijective (o₀ := oa) (o₁ := o₁) (o₂ := o₂)
      (o₃ := o₃) (hind := hind) hB with h2 | h2 <;> simp [h1, h2]
  · rw [trajectorySign_def, morseTreeSign_def, MorseChart.trajectoryTargetOrientation_def]
    exact Orientation.linearMapSign_fst_comp_prod_comp_prodMap_snd_comp o₀ oa _
      φp.finrank_negativeWeight_fun φa.finrank_negativeWeight_fun
      (φq.finrank_negativeWeight_fun_prod_prod φr φs) (by omega) (by omega)
      (hX₀.trajectoryComparison φp φa y₀).toLinearMap hB

end Root

/-! ### Breaking at the first leaf -/

section FirstLeaf

variable {b : M} {φb : MorseChart E f₁ b}
  (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφb : ∀ y ∈ φb.toChart.source,
    φb.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φb.toChart y (X₁ y)) =
      fun i ↦ -(φb.weight i * φb.coord (φb.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₂ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
  (hφs : ∀ y ∈ φs.toChart.source,
    φs.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φs.toChart y (X₃ y)) =
      fun i ↦ -(φs.weight i * φs.coord (φs.toChart y) i))
include hφp hφb hφq hφr hφs

/-- **Comparison maps of trees near a tree broken at the first leaf.** Let `x₀` be a tree of nonzero
length from `p` to `b`, `r` and `s`, and `z₀` a point of a trajectory of `X₁` from `b` to `q`. Let
`wₙ` be trees from `p` to `q`, `r` and `s` tending to `x₀`, and `Tₙ → ∞` such that the flow of `X₁`
carries the starting vertices of their first leaves in times `Tₙ` to points tending to `z₀`. Then
the comparison maps `C(wₙ)` tend to `((snd ∘ C_{bq}(z₀)) × id × id) ∘ C(x₀)`. -/
theorem tendsto_morseTreeComparison_of_firstLeafBroken (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {x₀ : ℝ × M} {z₀ : M} (ht : x₀.1 ≠ 0)
    (hx₀ : x₀ ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p b r s)
    (hz₀ : z₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet q)
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 x₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (hT : Tendsto T l atTop)
    (hz : Tendsto (fun n ↦ hX₁.flow (T n) (morseTreeFirstLeafStart hY (w n))) l (𝓝 z₀)) :
    Tendsto (fun n ↦ hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs (w n)) l
      (𝓝 ((((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₁.trajectoryComparison φb φq z₀)).prodMap
        (ContinuousLinearMap.id ℝ _)).comp
        (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φb φr φs x₀))) := by
  obtain ⟨Φ₁, Φ₂, Φ₃, hΦ₁, hΦ₂, hΦ₃, hS, hC⟩ :=
    exists_eventually_morseTreeComparison_eq_prod hX₀ hX₁ hX₂ hX₃ hY hY' ht
  obtain ⟨hp, hx1, hx2, hx3⟩ := mem_of_mem_morseTreeSlice hS.self_of_nhds hx₀
  have hmem := ((hw.eventually hS).and hwl).mono fun _ hn ↦ mem_of_mem_morseTreeSlice hn.1 hn.2
  have hwp := hmem.mono fun _ hn ↦ hn.1
  have hz' : Tendsto (fun n ↦ hX₁.flow (T n) (Φ₁ (w n).1 (w n).2)) l (𝓝 z₀) :=
    hz.congr' ((hw.eventually hS).mono fun n hn ↦ congrArg (hX₁.flow (T n)) hn.1.symm)
  rw [hC.self_of_nhds]
  -- The broken leaf converges by the dual λ-lemma, the other two by continuity.
  refine Tendsto.congr' ((hw.eventually hC).mono fun _ hn ↦ (hn _ _ _ _).symm) ?_
  exact tendsto_clm_prod
    (tendsto_parametrizedPairComparison_of_targetBroken hφp hφb hφq hf₀ hf₁ hΦ₁
      ⟨⟨mem_univ _, hp⟩, hx1⟩ hz₀ hw (hmem.mono fun _ hn ↦ ⟨⟨mem_univ _, hn.1⟩, hn.2.1⟩) hT hz')
    (tendsto_clm_prod
      (tendsto_parametrizedPairComparison_of_mem hφp hφr hf₀ hΦ₂ hp hx2 hw hwp
        (hmem.mono fun _ hn ↦ hn.2.2.1))
      (tendsto_parametrizedPairComparison_of_mem hφp hφs hf₀ hΦ₃ hp hx3 hw hwp
        (hmem.mono fun _ hn ↦ hn.2.2.2)))

/-- **The orientation of the tree slice near a tree broken at the first leaf.** Let `X₁` be
Morse–Smale and the data Morse–Smale for trees, and `p`, `q`, `r`, `s` and `b` critical points with
`ind b = ind q + 1` and `ind p = ind q + ind r + ind s`, so that the tree slice from `p` to `q`, `r`
and `s` is one-dimensional. Let `x₀` be a rigid tree from `p` to `b`, `r` and `s`, and `z₀` a point
of a trajectory of `X₁` from `b` to `q`. Let `wₙ` be trees from `p` to `q`, `r` and `s` tending to
`x₀`, and `Tₙ → ∞` such that the flow `Ψ` of `X₁` carries the starting vertices `S(wₙ)` of their
first leaves in times `Tₙ` to points tending to `z₀`. Then eventually a vector `(τ, v)` spanning the
tangent line of the tree slice at `wₙ`, read through the unstable frame `F_p`, is positive for its
orientation exactly when

`ε(x₀) ε(z₀) d(f₁ ∘ Ψ_{Tₙ} ∘ S) (τ, F_p v) > 0`,

where `ε(x₀)` is the sign of the tree and `ε(z₀)` that of the trajectory. -/
theorem eventually_basis_orientation_eq_morseTreeSliceOrientation_iff_of_firstLeafBroken
    (h₁ : hX₁.IsMorseSmale) (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ b +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hb : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ q + 1)
    {x₀ : ℝ × M} {z₀ : M} (hx₀ : x₀ ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p b r s)
    (hz₀ : z₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet q)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (ob : Orientation ℝ ({i // φb.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ b)))
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 x₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (hT : Tendsto T l atTop)
    (hz : Tendsto (fun n ↦ hX₁.flow (T n) (morseTreeFirstLeafStart hY (w n))) l (𝓝 z₀)) :
    ∀ᶠ n in l, ∀ (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs (w n)))
      (e : Basis (Fin 1) ℝ (LinearMap.ker
        (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs (w n)).toLinearMap)),
      (e.orientation = hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃
          (by omega) (w n) hC ↔
        0 < (hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φb φr φs o₀ ob o₂ o₃ hind x₀ *
            hX₁.trajectorySign φb φq ob o₁ hb z₀ : ℝ) *
          mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (f₁ ∘ hX₁.flow (T n) ∘ morseTreeFirstLeafStart hY) (w n)
            ((e 0 : ℝ × ({i // φp.weight i < 0} → ℝ)).1,
              hX₀.unstableFrame φp (w n).2 (e 0 : ℝ × ({i // φp.weight i < 0} → ℝ)).2)) := by
  have ht := h.fst_ne_zero_of_mem_morseTreeSlice hf₀ hind.le hx₀
  have hA := h.bijective_morseTreeComparison hφp hφb hφr hφs hf₀ hind hx₀
  have hB := bijective_trajectoryComparison hφb hφq h₁ hf₁ hb hz₀
  obtain ⟨Φ₁, Φ₂, Φ₃, hΦ₁, -, -, hS, hC⟩ :=
    exists_eventually_morseTreeComparison_eq_prod hX₀ hX₁ hX₂ hX₃ hY hY' ht
  obtain ⟨hp, hx1, -, -⟩ := mem_of_mem_morseTreeSlice hS.self_of_nhds hx₀
  -- The rescaled derivatives converge to the first component of `C(z₀)` on the broken leaf.
  have hL := tendsto_exp_smul_mvfderiv_comp_flow_comp_of_leafBroken (φq := φq) hφp hφb hf₀ hf₁ hΦ₁
    (hS.mono fun _ hx ↦ hx.1) hp hx1 hz₀.1 hw (hwl.mono fun _ hn ↦
      (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hn).1) hT hz
  have hcomp : hX₀.parametrizedPairComparison hX₁ φp φb Φ₁ x₀ = (ContinuousLinearMap.fst ℝ _ _).comp
      (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φb φr φs x₀) := by
    rw [hC.self_of_nhds]
    rfl
  rw [hcomp] at hL
  have hε : hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φb φr φs o₀ ob o₂ o₃ hind x₀ ≠ 0 := by
    rcases morseTreeSign_eq_one_or_eq_neg_one_of_bijective (hind := hind) (o₀ := o₀)
      (o₁ := ob) (o₂ := o₂) (o₃ := o₃) hA with h | h <;> simp [h]
  have hs : hX₁.trajectorySign φb φq ob o₁ hb z₀ ≠ 0 := by
    rcases trajectorySign_eq_one_or_eq_neg_one_of_bijective (op := ob) (oq := o₁) (hpq := hb) hB
      with h | h <;> simp [h]
  have hdef := hX₁.trajectorySign_def φb φq ob o₁ hb z₀
  rw [MorseChart.trajectoryTargetOrientation_def] at hdef
  -- The limit is `C(x₀)` followed by a map splitting off the direction of the trajectory.
  have key := eventually_basis_orientation_eq_iff_of_tendsto_comp
    (ob.prod (o₂.prod o₃ _ φs.finrank_negativeWeight_fun) _ (φr.finrank_negativeWeight_fun_prod φs))
    (φb.finrank_negativeWeight_fun_prod_prod φr φs) (fun n ↦ Real.exp_pos (-T n)) hL
    (tendsto_morseTreeComparison_of_firstLeafBroken hφp hφb hφq hφr hφs hf₀ hf₁ ht hx₀ hz₀ hw
      hwl hT hz) o₀ o₁ o₂ o₃ (by omega) (by omega)
    (Δ₁ := (ContinuousLinearMap.fst ℝ ℝ _).comp ((hX₁.trajectoryComparison φb φq z₀).comp
      (ContinuousLinearMap.fst ℝ _ _)))
    (δ := hX₁.trajectorySign φb φq ob o₁ hb z₀)
    hε hs
    (morseTreeSign_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ hind x₀).symm
    ((Orientation.linearMapSign_fst_comp_prod_prodMap_id ob o₁ _ _ _ _ (by omega)
      (hX₁.trajectoryComparison φb φq z₀).toLinearMap).trans hdef.symm)
  exact key.mono fun n hn hC e ↦ (hn hC e).trans (Iff.of_eq
    (congrArg (0 < · * _) (Int.cast_mul _ _)))

end FirstLeaf

/-! ### Breaking at the second leaf -/

section SecondLeaf

variable {b : M} {φb : MorseChart E f₂ b}
  (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
  (hφb : ∀ y ∈ φb.toChart.source,
    φb.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φb.toChart y (X₂ y)) =
      fun i ↦ -(φb.weight i * φb.coord (φb.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₂ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
  (hφs : ∀ y ∈ φs.toChart.source,
    φs.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φs.toChart y (X₃ y)) =
      fun i ↦ -(φs.weight i * φs.coord (φs.toChart y) i))
include hφp hφq hφb hφr hφs

/-- **Comparison maps of trees near a tree broken at the second leaf.** Let `x₀` be a tree of
nonzero length from `p` to `q`, `b` and `s`, and `z₀` a point of a trajectory of `X₂` from `b` to
`r`. Let `wₙ` be trees from `p` to `q`, `r` and `s` tending to `x₀`, and `Tₙ → ∞` such that the flow
of `X₂` carries the starting vertices of their second leaves in times `Tₙ` to points tending to
`z₀`. Then the comparison maps `C(wₙ)` tend to `(id × (snd ∘ C_{br}(z₀)) × id) ∘ C(x₀)`. -/
theorem tendsto_morseTreeComparison_of_secondLeafBroken (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₂ : IsMorse 𝓘(ℝ, E) f₂) {x₀ : ℝ × M} {z₀ : M} (ht : x₀.1 ≠ 0)
    (hx₀ : x₀ ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q b s)
    (hz₀ : z₀ ∈ hX₂.flow.unstableSet b ∩ hX₂.flow.stableSet r)
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 x₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (hT : Tendsto T l atTop)
    (hz : Tendsto (fun n ↦ hX₂.flow (T n) (morseTreeSecondLeafStart hY hY' (w n))) l (𝓝 z₀)) :
    Tendsto (fun n ↦ hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs (w n)) l
      (𝓝 (((ContinuousLinearMap.id ℝ _).prodMap
        (((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₂.trajectoryComparison φb φr z₀)).prodMap
          (ContinuousLinearMap.id ℝ _))).comp
        (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φb φs x₀))) := by
  obtain ⟨Φ₁, Φ₂, Φ₃, hΦ₁, hΦ₂, hΦ₃, hS, hC⟩ :=
    exists_eventually_morseTreeComparison_eq_prod hX₀ hX₁ hX₂ hX₃ hY hY' ht
  obtain ⟨hp, hx1, hx2, hx3⟩ := mem_of_mem_morseTreeSlice hS.self_of_nhds hx₀
  have hmem := ((hw.eventually hS).and hwl).mono fun _ hn ↦ mem_of_mem_morseTreeSlice hn.1 hn.2
  have hwp := hmem.mono fun _ hn ↦ hn.1
  have hz' : Tendsto (fun n ↦ hX₂.flow (T n) (Φ₂ (w n).1 (w n).2)) l (𝓝 z₀) :=
    hz.congr' ((hw.eventually hS).mono fun n hn ↦ congrArg (hX₂.flow (T n)) hn.2.1.symm)
  rw [hC.self_of_nhds]
  -- The broken leaf converges by the dual λ-lemma, the other two by continuity.
  refine Tendsto.congr' ((hw.eventually hC).mono fun _ hn ↦ (hn _ _ _ _).symm) ?_
  exact tendsto_clm_prod
    (tendsto_parametrizedPairComparison_of_mem hφp hφq hf₀ hΦ₁ hp hx1 hw hwp
      (hmem.mono fun _ hn ↦ hn.2.1))
    (tendsto_clm_prod
      (tendsto_parametrizedPairComparison_of_targetBroken hφp hφb hφr hf₀ hf₂ hΦ₂
        ⟨⟨mem_univ _, hp⟩, hx2⟩ hz₀ hw (hmem.mono fun _ hn ↦ ⟨⟨mem_univ _, hn.1⟩, hn.2.2.1⟩) hT hz')
      (tendsto_parametrizedPairComparison_of_mem hφp hφs hf₀ hΦ₃ hp hx3 hw hwp
        (hmem.mono fun _ hn ↦ hn.2.2.2)))

/-- **The orientation of the tree slice near a tree broken at the second leaf.** Let `X₂` be
Morse–Smale and the data Morse–Smale for trees, and `p`, `q`, `r`, `s` and `b` critical points with
`ind b = ind r + 1` and `ind p = ind q + ind r + ind s`, so that the tree slice from `p` to `q`, `r`
and `s` is one-dimensional. Let `x₀` be a rigid tree from `p` to `q`, `b` and `s`, and `z₀` a point
of a trajectory of `X₂` from `b` to `r`. Let `wₙ` be trees from `p` to `q`, `r` and `s` tending to
`x₀`, and `Tₙ → ∞` such that the flow `Ψ` of `X₂` carries the starting vertices `S(wₙ)` of their
second leaves in times `Tₙ` to points tending to `z₀`. Then eventually a vector `(τ, v)` spanning
the tangent line of the tree slice at `wₙ`, read through the unstable frame `F_p`, is positive for
its orientation exactly when

`(-1) ^ ind q ε(x₀) ε(z₀) d(f₂ ∘ Ψ_{Tₙ} ∘ S) (τ, F_p v) > 0`,

where `ε(x₀)` is the sign of the tree and `ε(z₀)` that of the trajectory. The Koszul sign `(-1) ^
ind q` comes from moving the direction of the trajectory past `Vq`. -/
theorem eventually_basis_orientation_eq_morseTreeSliceOrientation_iff_of_secondLeafBroken
    (h₂ : hX₂.IsMorseSmale) (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ b + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hb : manifoldMorseIndex 𝓘(ℝ, E) f₂ b = manifoldMorseIndex 𝓘(ℝ, E) f₂ r + 1)
    {x₀ : ℝ × M} {z₀ : M} (hx₀ : x₀ ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q b s)
    (hz₀ : z₀ ∈ hX₂.flow.unstableSet b ∩ hX₂.flow.stableSet r)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (ob : Orientation ℝ ({i // φb.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ b)))
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 x₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (hT : Tendsto T l atTop)
    (hz : Tendsto (fun n ↦ hX₂.flow (T n) (morseTreeSecondLeafStart hY hY' (w n))) l (𝓝 z₀)) :
    ∀ᶠ n in l, ∀ (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs (w n)))
      (e : Basis (Fin 1) ℝ (LinearMap.ker
        (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs (w n)).toLinearMap)),
      (e.orientation = hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃
          (by omega) (w n) hC ↔
        0 < ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
            hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φb φs o₀ o₁ ob o₃ hind x₀ *
            hX₂.trajectorySign φb φr ob o₂ hb z₀ : ℝ) *
          mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (f₂ ∘ hX₂.flow (T n) ∘ morseTreeSecondLeafStart hY hY') (w n)
            ((e 0 : ℝ × ({i // φp.weight i < 0} → ℝ)).1,
              hX₀.unstableFrame φp (w n).2 (e 0 : ℝ × ({i // φp.weight i < 0} → ℝ)).2)) := by
  have ht := h.fst_ne_zero_of_mem_morseTreeSlice hf₀ hind.le hx₀
  have hA := h.bijective_morseTreeComparison hφp hφq hφb hφs hf₀ hind hx₀
  have hB := bijective_trajectoryComparison hφb hφr h₂ hf₂ hb hz₀
  obtain ⟨Φ₁, Φ₂, Φ₃, -, hΦ₂, -, hS, hC⟩ :=
    exists_eventually_morseTreeComparison_eq_prod hX₀ hX₁ hX₂ hX₃ hY hY' ht
  obtain ⟨hp, -, hx2, -⟩ := mem_of_mem_morseTreeSlice hS.self_of_nhds hx₀
  -- The rescaled derivatives converge to the first component of `C(z₀)` on the broken leaf.
  have hL := tendsto_exp_smul_mvfderiv_comp_flow_comp_of_leafBroken (φq := φr) hφp hφb hf₀ hf₂ hΦ₂
    (hS.mono fun _ hx ↦ hx.2.1) hp hx2 hz₀.1 hw (hwl.mono fun _ hn ↦
      (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hn).1) hT hz
  have hcomp : hX₀.parametrizedPairComparison hX₂ φp φb Φ₂ x₀ =
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp
        (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φb φs x₀) := by
    rw [hC.self_of_nhds]
    rfl
  rw [hcomp] at hL
  have hε : hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φb φs o₀ o₁ ob o₃ hind x₀ ≠ 0 := by
    rcases morseTreeSign_eq_one_or_eq_neg_one_of_bijective (hind := hind) (o₀ := o₀)
      (o₁ := o₁) (o₂ := ob) (o₃ := o₃) hA with h | h <;> simp [h]
  have hs : hX₂.trajectorySign φb φr ob o₂ hb z₀ ≠ 0 := by
    rcases trajectorySign_eq_one_or_eq_neg_one_of_bijective (op := ob) (oq := o₂) (hpq := hb) hB
      with h | h <;> simp [h]
  have hdef := hX₂.trajectorySign_def φb φr ob o₂ hb z₀
  rw [MorseChart.trajectoryTargetOrientation_def] at hdef
  -- The limit is `C(x₀)` followed by a map splitting off the direction of the trajectory.
  have key := eventually_basis_orientation_eq_iff_of_tendsto_comp
    (o₁.prod (ob.prod o₃ _ φs.finrank_negativeWeight_fun) _ (φb.finrank_negativeWeight_fun_prod φs))
    (φq.finrank_negativeWeight_fun_prod_prod φb φs) (fun n ↦ Real.exp_pos (-T n)) hL
    (tendsto_morseTreeComparison_of_secondLeafBroken hφp hφq hφb hφr hφs hf₀ hf₂ ht hx₀ hz₀ hw
      hwl hT hz) o₀ o₁ o₂ o₃ (by omega) (by omega)
    (Δ₁ := (ContinuousLinearMap.fst ℝ ℝ _).comp ((hX₂.trajectoryComparison φb φr z₀).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
    (δ := (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
      hX₂.trajectorySign φb φr ob o₂ hb z₀)
    hε (mul_ne_zero (pow_ne_zero _ (by decide)) hs)
    (morseTreeSign_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ hind x₀).symm
    ((Orientation.linearMapSign_snd_comp_prod_id_prodMap _ _ o₁ _ _ _ (by omega) _).trans
      (congrArg _ ((Orientation.linearMapSign_fst_comp_prod_prodMap_id ob o₂ o₃ _ _ _ (by omega)
        (hX₂.trajectoryComparison φb φr z₀).toLinearMap).trans hdef.symm)))
  exact key.mono fun n hn hC e ↦ (hn hC e).trans (Iff.of_eq
    (congrArg (0 < · * _) (by push_cast; ring)))

end SecondLeaf

/-! ### Breaking at the third leaf -/

section ThirdLeaf

variable {b : M} {φb : MorseChart E f₃ b}
  (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₂ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
  (hφb : ∀ y ∈ φb.toChart.source,
    φb.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φb.toChart y (X₃ y)) =
      fun i ↦ -(φb.weight i * φb.coord (φb.toChart y) i))
  (hφs : ∀ y ∈ φs.toChart.source,
    φs.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φs.toChart y (X₃ y)) =
      fun i ↦ -(φs.weight i * φs.coord (φs.toChart y) i))
include hφp hφq hφr hφb hφs

/-- **Comparison maps of trees near a tree broken at the third leaf.** Let `x₀` be a tree of nonzero
length from `p` to `q`, `r` and `b`, and `z₀` a point of a trajectory of `X₃` from `b` to `s`. Let
`wₙ` be trees from `p` to `q`, `r` and `s` tending to `x₀`, and `Tₙ → ∞` such that the flow of `X₃`
carries the starting vertices of their third leaves in times `Tₙ` to points tending to `z₀`. Then
the comparison maps `C(wₙ)` tend to `(id × id × (snd ∘ C_{bs}(z₀))) ∘ C(x₀)`. -/
theorem tendsto_morseTreeComparison_of_thirdLeafBroken (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) {x₀ : ℝ × M} {z₀ : M} (ht : x₀.1 ≠ 0)
    (hx₀ : x₀ ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r b)
    (hz₀ : z₀ ∈ hX₃.flow.unstableSet b ∩ hX₃.flow.stableSet s)
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 x₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (hT : Tendsto T l atTop)
    (hz : Tendsto (fun n ↦ hX₃.flow (T n) (morseTreeThirdLeafStart hY' (w n))) l (𝓝 z₀)) :
    Tendsto (fun n ↦ hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs (w n)) l
      (𝓝 (((ContinuousLinearMap.id ℝ _).prodMap
        ((ContinuousLinearMap.id ℝ _).prodMap ((ContinuousLinearMap.snd ℝ ℝ _).comp
          (hX₃.trajectoryComparison φb φs z₀)))).comp
        (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φb x₀))) := by
  obtain ⟨Φ₁, Φ₂, Φ₃, hΦ₁, hΦ₂, hΦ₃, hS, hC⟩ :=
    exists_eventually_morseTreeComparison_eq_prod hX₀ hX₁ hX₂ hX₃ hY hY' ht
  obtain ⟨hp, hx1, hx2, hx3⟩ := mem_of_mem_morseTreeSlice hS.self_of_nhds hx₀
  have hmem := ((hw.eventually hS).and hwl).mono fun _ hn ↦ mem_of_mem_morseTreeSlice hn.1 hn.2
  have hwp := hmem.mono fun _ hn ↦ hn.1
  have hz' : Tendsto (fun n ↦ hX₃.flow (T n) (Φ₃ (w n).1 (w n).2)) l (𝓝 z₀) :=
    hz.congr' ((hw.eventually hS).mono fun n hn ↦ congrArg (hX₃.flow (T n)) hn.2.2.symm)
  rw [hC.self_of_nhds]
  -- The broken leaf converges by the dual λ-lemma, the other two by continuity.
  refine Tendsto.congr' ((hw.eventually hC).mono fun _ hn ↦ (hn _ _ _ _).symm) ?_
  exact tendsto_clm_prod
    (tendsto_parametrizedPairComparison_of_mem hφp hφq hf₀ hΦ₁ hp hx1 hw hwp
      (hmem.mono fun _ hn ↦ hn.2.1))
    (tendsto_clm_prod
      (tendsto_parametrizedPairComparison_of_mem hφp hφr hf₀ hΦ₂ hp hx2 hw hwp
        (hmem.mono fun _ hn ↦ hn.2.2.1))
      (tendsto_parametrizedPairComparison_of_targetBroken hφp hφb hφs hf₀ hf₃ hΦ₃
        ⟨⟨mem_univ _, hp⟩, hx3⟩ hz₀ hw (hmem.mono fun _ hn ↦ ⟨⟨mem_univ _, hn.1⟩, hn.2.2.2⟩) hT
        hz'))

/-- **The orientation of the tree slice near a tree broken at the third leaf.** Let `X₃` be
Morse–Smale and the data Morse–Smale for trees, and `p`, `q`, `r`, `s` and `b` critical points with
`ind b = ind s + 1` and `ind p = ind q + ind r + ind s`, so that the tree slice from `p` to `q`, `r`
and `s` is one-dimensional. Let `x₀` be a rigid tree from `p` to `q`, `r` and `b`, and `z₀` a point
of a trajectory of `X₃` from `b` to `s`. Let `wₙ` be trees from `p` to `q`, `r` and `s` tending to
`x₀`, and `Tₙ → ∞` such that the flow `Ψ` of `X₃` carries the starting vertices `S(wₙ)` of their
third leaves in times `Tₙ` to points tending to `z₀`. Then eventually a vector `(τ, v)` spanning the
tangent line of the tree slice at `wₙ`, read through the unstable frame `F_p`, is positive for its
orientation exactly when

`(-1) ^ (ind q + ind r) ε(x₀) ε(z₀) d(f₃ ∘ Ψ_{Tₙ} ∘ S) (τ, F_p v) > 0`,

where `ε(x₀)` is the sign of the tree and `ε(z₀)` that of the trajectory. The Koszul sign comes from
moving the direction of the trajectory past `Vq × Vr`. -/
theorem eventually_basis_orientation_eq_morseTreeSliceOrientation_iff_of_thirdLeafBroken
    (h₃ : hX₃.IsMorseSmale) (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ b)
    (hb : manifoldMorseIndex 𝓘(ℝ, E) f₃ b = manifoldMorseIndex 𝓘(ℝ, E) f₃ s + 1)
    {x₀ : ℝ × M} {z₀ : M} (hx₀ : x₀ ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r b)
    (hz₀ : z₀ ∈ hX₃.flow.unstableSet b ∩ hX₃.flow.stableSet s)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (ob : Orientation ℝ ({i // φb.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ b)))
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 x₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (hT : Tendsto T l atTop)
    (hz : Tendsto (fun n ↦ hX₃.flow (T n) (morseTreeThirdLeafStart hY' (w n))) l (𝓝 z₀)) :
    ∀ᶠ n in l, ∀ (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs (w n)))
      (e : Basis (Fin 1) ℝ (LinearMap.ker
        (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs (w n)).toLinearMap)),
      (e.orientation = hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃
          (by omega) (w n) hC ↔
        0 < ((-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r) *
            hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φr φb o₀ o₁ o₂ ob hind x₀ *
            hX₃.trajectorySign φb φs ob o₃ hb z₀ : ℝ) *
          mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (f₃ ∘ hX₃.flow (T n) ∘ morseTreeThirdLeafStart hY') (w n)
            ((e 0 : ℝ × ({i // φp.weight i < 0} → ℝ)).1,
              hX₀.unstableFrame φp (w n).2 (e 0 : ℝ × ({i // φp.weight i < 0} → ℝ)).2)) := by
  have ht := h.fst_ne_zero_of_mem_morseTreeSlice hf₀ hind.le hx₀
  have hA := h.bijective_morseTreeComparison hφp hφq hφr hφb hf₀ hind hx₀
  have hB := bijective_trajectoryComparison hφb hφs h₃ hf₃ hb hz₀
  obtain ⟨Φ₁, Φ₂, Φ₃, -, -, hΦ₃, hS, hC⟩ :=
    exists_eventually_morseTreeComparison_eq_prod hX₀ hX₁ hX₂ hX₃ hY hY' ht
  obtain ⟨hp, -, -, hx3⟩ := mem_of_mem_morseTreeSlice hS.self_of_nhds hx₀
  -- The rescaled derivatives converge to the first component of `C(z₀)` on the broken leaf.
  have hL := tendsto_exp_smul_mvfderiv_comp_flow_comp_of_leafBroken (φq := φs) hφp hφb hf₀ hf₃ hΦ₃
    (hS.mono fun _ hx ↦ hx.2.2) hp hx3 hz₀.1 hw (hwl.mono fun _ hn ↦
      (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hn).1) hT hz
  have hcomp : hX₀.parametrizedPairComparison hX₃ φp φb Φ₃ x₀ =
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp
        (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φb x₀) := by
    rw [hC.self_of_nhds]
    rfl
  rw [hcomp] at hL
  have hε : hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φr φb o₀ o₁ o₂ ob hind x₀ ≠ 0 := by
    rcases morseTreeSign_eq_one_or_eq_neg_one_of_bijective (hind := hind) (o₀ := o₀)
      (o₁ := o₁) (o₂ := o₂) (o₃ := ob) hA with h | h <;> simp [h]
  have hs : hX₃.trajectorySign φb φs ob o₃ hb z₀ ≠ 0 := by
    rcases trajectorySign_eq_one_or_eq_neg_one_of_bijective (op := ob) (oq := o₃) (hpq := hb) hB
      with h | h <;> simp [h]
  have hdef := hX₃.trajectorySign_def φb φs ob o₃ hb z₀
  rw [MorseChart.trajectoryTargetOrientation_def] at hdef
  -- The limit is `C(x₀)` followed by a map splitting off the direction of the trajectory.
  have key := eventually_basis_orientation_eq_iff_of_tendsto_comp
    (o₁.prod (o₂.prod ob _ φb.finrank_negativeWeight_fun) _ (φr.finrank_negativeWeight_fun_prod φb))
    (φq.finrank_negativeWeight_fun_prod_prod φr φb) (fun n ↦ Real.exp_pos (-T n)) hL
    (tendsto_morseTreeComparison_of_thirdLeafBroken hφp hφq hφr hφb hφs hf₀ hf₃ ht hx₀ hz₀ hw
      hwl hT hz) o₀ o₁ o₂ o₃ (by omega) (by omega)
    (Δ₁ := (ContinuousLinearMap.fst ℝ ℝ _).comp ((hX₃.trajectoryComparison φb φs z₀).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
    (δ := (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
      ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₂ r * hX₃.trajectorySign φb φs ob o₃ hb z₀))
    hε (mul_ne_zero (pow_ne_zero _ (by decide))
      (mul_ne_zero (pow_ne_zero _ (by decide)) hs))
    (morseTreeSign_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ hind x₀).symm
    ((Orientation.linearMapSign_snd_comp_prod_id_prodMap _ _ o₁ _ _ _ (by omega) _).trans
      (congrArg _ ((Orientation.linearMapSign_snd_comp_prod_id_prodMap ob o₃ o₂ _ _ _ (by omega)
        (hX₃.trajectoryComparison φb φs z₀).toLinearMap).trans (congrArg _ hdef.symm))))
  exact key.mono fun n hn hC e ↦ (hn hC e).trans (Iff.of_eq
    (congrArg (0 < · * _) (by push_cast; ring)))

end ThirdLeaf

end IsAdaptedPseudoGradient

end TauCeti
