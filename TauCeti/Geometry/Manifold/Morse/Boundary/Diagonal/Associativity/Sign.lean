/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Transverse
public import TauCeti.Geometry.Manifold.Morse.Boundary.Integral
public import TauCeti.Geometry.Manifold.Morse.Stable.Frame
public import TauCeti.LinearAlgebra.Orientation.LinearMapSign
public import TauCeti.LinearAlgebra.Orientation.Prod
import TauCeti.Data.Set.Card

/-!
# Signs of rigid metric flow trees

Let `f₀`, `f₁`, `f₂`, `f₃`, `g` and `g'` be Morse functions on a compact boundaryless manifold
`M`, with pseudo-gradients `X₀`, `X₁`, `X₂`, `X₃`, `Y` and `Y'` adapted to them. The associativity
homotopy of the Morse cup product counts the metric flow trees with one root and three leaves from
a critical point `p` of `f₀` to critical points `q`, `r` and `s` of `f₁`, `f₂` and `f₃`, recorded
by their signed internal length `t` and their root vertex `v`: the points `(t, v)` of the tree
slice `TauCeti.IsAdaptedPseudoGradient.morseTreeSlice`. For `t < 0` the internal edge is a
trajectory of `Y` carrying the leaves to `q` and `r`, and for `t > 0` a trajectory of `Y'` carrying
the leaves to `r` and `s`. The mod-two associativity homotopy (`TauCeti.morseTreeHomotopy`) counts
the rigid trees, those with `ind p + 1 = ind q + ind r + ind s`, modulo two. This file counts them
with signs, which is what the associativity homotopy over `ℤ`
(`TauCeti.signedMorseTreeHomotopy`) needs.

The signs come from orientations of the unstable manifolds at the four critical points, as for the
Y-flow lines of the integral Morse diagonal (`TauCeti.IsAdaptedPseudoGradient.morseYSign`) and the
rigid points of a one-parameter family of pairs
(`TauCeti.IsAdaptedPseudoGradient.parametrizedPairSign`). Fix Morse charts `φp`, `φq`, `φr` and
`φs` at `p`, `q`, `r` and `s`, in which the pseudo-gradients are linear, and orientations `o₀`,
`o₁`, `o₂` and `o₃` of their spaces `Vp`, `Vq`, `Vr` and `Vs` of coordinates of negative weight.
Write `Fp = hX₀.unstableFrame φp v` for the unstable frame of `W^u_{X₀}(p)` at the root vertex, and
`Nq`, `Nr`, `Ns` for the normal coordinates of the stable manifolds of the leaves, each taken at the
vertex at which its leaf starts. The tree map `Φ` carries the root vertex to the inner vertex:
`Φ (t, v) = Φ_Y^{-t}(v)` for the first shape and `Φ (t, v) = Φ_{Y'}^t(v)` for the second. The
**comparison map** (`TauCeti.IsAdaptedPseudoGradient.morseTreeComparison`)

`ℝ × Vp → Vq × Vr × Vs`

sends a velocity `τ` of the signed length and a vector `w` of `Vp` to the normal coordinates of the
three leaves of the variation `(τ, Fp w)` of the tree:

* for `t < 0`, `(Nq (dΦ (τ, Fp w)), Nr (dΦ (τ, Fp w)), Ns (Fp w))`, with `Nq` and `Nr` at the inner
  vertex `Φ_Y^{-t}(v)` and `Ns` at the root vertex `v`;
* for `t ≥ 0`, `(Nq (Fp w), Nr (dΦ (τ, Fp w)), Ns (dΦ (τ, Fp w)))`, with `Nq` at the root vertex
  `v` and `Nr` and `Ns` at the inner vertex `Φ_{Y'}^t(v)`.

The signed length is the coordinate of the tree slice along both shapes, so the parameter direction
has the same meaning on both sides of `t = 0`. When the data are Morse–Smale for trees
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree`), the comparison map is onto at every tree
(`IsMorseSmaleTree.surjective_morseTreeComparison`), and so an isomorphism at every rigid tree
(`IsMorseSmaleTree.bijective_morseTreeComparison`).

The **sign** of a tree (`TauCeti.IsAdaptedPseudoGradient.morseTreeSign`) is the sign
`Orientation.linearMapSign` of the comparison map, from the standard orientation of the line of
signed lengths followed by `o₀`, to the ordered product orientation `o₁ × o₂ × o₃`: the parameter
direction comes first, as for `TauCeti.IsAdaptedPseudoGradient.parametrizedPairSign`, and the
leaves follow their order. The **signed count**
(`TauCeti.IsAdaptedPseudoGradient.signedMorseTreeCount`) sums the signs over the tree slice. With
this convention:

* every rigid tree of Morse–Smale data has sign `±1`
  (`IsMorseSmaleTree.morseTreeSign_eq_one_or_eq_neg_one`);
* reversing any one of the four orientations reverses every sign
  (`TauCeti.IsAdaptedPseudoGradient.morseTreeSign_neg_root` and its analogues for the three
  leaves);
* on a finite rigid tree slice, the signed count is the number of trees modulo two
  (`IsMorseSmaleTree.intCast_signedMorseTreeCount`).

**The integral associativity homotopy.** Given orientation data `𝔬₀`, `𝔬₁`, `𝔬₂` and `𝔬₃`
(`TauCeti.MorseOrientation`), the signed counts of the rigid tree slices
(`TauCeti.IsAdaptedPseudoGradient.signedMorseTreeSliceCount`) are the tree counts `τ` of the
associativity homotopy `TauCeti.signedMorseTreeHomotopy` over a commutative ring. With coefficients
in `ZMod 2` it is the mod-two associativity homotopy of the tree slices, whatever the orientations,
when the data are Morse–Smale for trees and the rigid tree slices are finite
(`IsMorseSmaleTree.signedMorseTreeHomotopy_zmod_two`). Reversing the orientations at sets of
critical points multiplies its coefficients by the corresponding signs
(`TauCeti.IsAdaptedPseudoGradient.signedMorseTreeSliceCount_reverse`).

That these signed counts satisfy the associativity homotopy formula,
`TauCeti.IsAdaptedPseudoGradient.signedMorseTreeDefect = 0`, is the oriented count of the ends of
the one-dimensional tree slices, proved in
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.SignedEnds`
(`IsMorseSmaleTree.signedMorseTreeDefect_eq_zero`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`). The finiteness of the rigid tree slices is a
hypothesis here; when, in addition to the tree transversality
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree` assumed here, the functions are Morse, the
pseudo-gradients are Morse–Smale and the triples of both bracketings are Morse–Smale
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple`), it holds by
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.finite_morseTreeSlice`.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseTreeComparison`: the comparison map of a tree.
* `morseTreeSign`: the sign of a tree.
* `signedMorseTreeCount`: the number of trees counted with their signs.
* `signedMorseTreeSliceCount`: the signed counts of the rigid tree slices for orientation data.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmaleTree.bijective_morseTreeComparison`: the comparison map is an isomorphism at every
  rigid tree of Morse–Smale data.
* `exists_morseTreeSign_eq_and_map_eq`, `morseTreeSign_eq_of_map_eq`: where the comparison map is
  an isomorphism, the sign is the unit by which it carries one orientation to the other.
* `IsMorseSmaleTree.morseTreeSign_eq_one_or_eq_neg_one`: rigid trees have sign `±1`.
* `IsMorseSmaleTree.intCast_signedMorseTreeCount`: the signed count of a finite rigid tree slice
  reduces modulo two to its number of points.
* `IsMorseSmaleTree.signedMorseTreeHomotopy_zmod_two`: the integral associativity homotopy reduces
  modulo two to the mod-two one.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  arXiv:1611.07916, §§1–5 and Appendix A (moduli spaces of metric trees with three leaves, their
  orientations and the associativity homotopy of the cup product).
* K. Fukaya, *Morse homotopy, A∞-category, and Floer homologies*, Proceedings of GARC Workshop on
  Geometry and Topology '93, Seoul National University, 1993 (products and their associativity by
  counting flow trees for several Morse functions).
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-! ### Transverse tree maps have onto comparison maps -/

/-- **The comparison map of a transverse tree map is onto.** Let the tree map
`(t, v) ↦ (v, v, Φ (t, v), Φ (t, v))` be transverse at `x` to `A × B × C × C'`, with a moving
length. Let `F` be a linear map onto a space containing the tangent space of `A` at `x.2`, and let
`N₁`, `N₂` and `N₃` be linear maps onto three spaces, vanishing on the tangent spaces of `B` at
`x.2` and of `C` and `C'` at `Φ x`. Then `(τ, w) ↦ (N₁ (F w), N₂ (dΦ (τ, F w)), N₃ (dΦ (τ, F w)))`
is onto. -/
private theorem surjective_of_isTreeTransverseAt {Φ : ℝ × M → M} {A B C C' : Set M}
    {x : ℝ × M} (htr : IsTreeTransverseAt E Φ ⊤ A B C C' x) {V W₁ W₂ W₃ : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
    [AddCommGroup W₃] [Module ℝ W₃] (F : V →ₗ[ℝ] E)
    (hF : ∀ u ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2), ∃ w, F w = u)
    (N₁ : E →ₗ[ℝ] W₁) (N₂ : E →ₗ[ℝ] W₂) (N₃ : E →ₗ[ℝ] W₃)
    (hN₁ : ∀ u ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2), N₁ u = 0)
    (hN₂ : ∀ u ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (Φ x)), N₂ u = 0)
    (hN₃ : ∀ u ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' (Φ x)), N₃ u = 0)
    (h₁ : Surjective N₁) (h₂ : Surjective N₂) (h₃ : Surjective N₃) :
    Surjective fun z : ℝ × V ↦
      (N₁ (F z.2), N₂ (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x (z.1, F z.2)),
        N₃ (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x (z.1, F z.2))) := by
  rintro ⟨w₁, w₂, w₃⟩
  obtain ⟨u₁, rfl⟩ := h₁ w₁
  obtain ⟨u₂, rfl⟩ := h₂ w₂
  obtain ⟨u₃, rfl⟩ := h₃ w₃
  -- Split `(0, u₁, u₂, u₃)` as the image `(e, e, dΦ (τ, e), dΦ (τ, e))` of a variation `(τ, e)`
  -- of the tree, plus tangent vectors `(α, β, γ, γ')` of `A`, `B`, `C` and `C'`.
  have hmem := (isTreeTransverseAt_iff.1 htr).ge (Submodule.mem_top (x := ((0 : E), u₁, u₂, u₃)))
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨⟨τ, e⟩, -, rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨hα, hβ, hγ, hγ'⟩ : z.1 ∈ _ ∧ z.2.1 ∈ _ ∧ z.2.2.1 ∈ _ ∧ z.2.2.2 ∈ _ := by
    simpa only [Submodule.mem_prod] using hz
  -- Read off the four components of the splitting, with the variation `d = dΦ (τ, e)` at the
  -- inner vertex read as a vector of the model space `E`.
  obtain ⟨d, hd⟩ : ∃ d : E, mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x (τ, e) = d := ⟨_, rfl⟩
  have he : e + z.1 = 0 := congrArg Prod.fst hyz
  have hu₁ : e + z.2.1 = u₁ := congrArg (fun w ↦ w.2.1) hyz
  have hu₂ : d + z.2.2.1 = u₂ := by
    rw [← hd]
    exact congrArg (fun w ↦ w.2.2.1) hyz
  have hu₃ : d + z.2.2.2 = u₃ := by
    rw [← hd]
    exact congrArg (fun w ↦ w.2.2.2) hyz
  -- The root component `e = -α` is tangent to `A`, so it is `F w` for some `w`.
  obtain ⟨w, hw⟩ := hF e (by
    rw [eq_neg_of_add_eq_zero_left he]
    exact neg_mem hα)
  refine ⟨(τ, w), ?_⟩
  simp only [hw]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [← hu₁, map_add, hN₁ _ hβ, add_zero]
  · rw [← hu₂, map_add, hN₂ _ hγ, add_zero, hd]
  · rw [← hu₃, map_add, hN₃ _ hγ', add_zero, hd]

namespace IsAdaptedPseudoGradient

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-! ### The comparison map and the sign of a tree -/

section Sign

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (hX₃ : IsAdaptedPseudoGradient f₃ X₃)
  (hY : IsAdaptedPseudoGradient g Y) (hY' : IsAdaptedPseudoGradient g' Y') {p q r s : M}
  (φp : MorseChart E f₀ p) (φq : MorseChart E f₁ q) (φr : MorseChart E f₂ r)
  (φs : MorseChart E f₃ s)

/-- The **comparison map** of a metric flow tree `x = (t, v)`: it sends a velocity `τ` of the signed
length and a vector `w` of coordinates of negative weight of the Morse chart `φp` of `f₀` to the
normal coordinates of the stable manifolds of the three leaves, read in the Morse charts `φq`, `φr`
and `φs`, of the variation `(τ, Fp w)` of the tree, where `Fp` is the unstable frame of
`W^u_{X₀}(p)` at the root vertex `v`. Each leaf reads the variation at the vertex where it starts:
for `t < 0` the first two leaves start at the inner vertex `Φ_Y^{-t}(v)`, where the variation is
the derivative of `(t, v) ↦ Φ_Y^{-t}(v)` on `(τ, Fp w)`, and the third at `v`; for `t ≥ 0` the first
leaf starts at `v` and the last two at the inner vertex `Φ_{Y'}^t(v)`. -/
noncomputable def morseTreeComparison (x : ℝ × M) :
    ℝ × ({i // φp.weight i < 0} → ℝ) →L[ℝ]
      ({i // φq.weight i < 0} → ℝ) × ({i // φr.weight i < 0} → ℝ) ×
        ({i // φs.weight i < 0} → ℝ) :=
  if x.1 < 0 then
    ((hX₁.stableNormal φq (hY.flow (-x.1) x.2)).comp
        ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun y : ℝ × M ↦ hY.flow (-y.1) y.2) x).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp x.2)))).prod
      (((hX₂.stableNormal φr (hY.flow (-x.1) x.2)).comp
          ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun y : ℝ × M ↦ hY.flow (-y.1) y.2) x).comp
            ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp x.2)))).prod
        ((hX₃.stableNormal φs x.2).comp
          ((hX₀.unstableFrame φp x.2).comp (ContinuousLinearMap.snd ℝ ℝ _))))
  else
    ((hX₁.stableNormal φq x.2).comp
        ((hX₀.unstableFrame φp x.2).comp (ContinuousLinearMap.snd ℝ ℝ _))).prod
      (((hX₂.stableNormal φr (hY'.flow x.1 x.2)).comp
          ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun y : ℝ × M ↦ hY'.flow y.1 y.2) x).comp
            ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp x.2)))).prod
        ((hX₃.stableNormal φs (hY'.flow x.1 x.2)).comp
          ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun y : ℝ × M ↦ hY'.flow y.1 y.2) x).comp
            ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp x.2)))))

/-- **The comparison map of a tree of the first shape.** For `t < 0`, the first two leaves read the
derivative of `(t, v) ↦ Φ_Y^{-t}(v)` on `(τ, Fp w)` at the inner vertex, and the third leaf reads
`Fp w` at the root vertex. -/
theorem morseTreeComparison_apply_of_neg {x : ℝ × M} (hx : x.1 < 0)
    (z : ℝ × ({i // φp.weight i < 0} → ℝ)) :
    hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x z =
      (hX₁.stableNormal φq (hY.flow (-x.1) x.2)
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun y : ℝ × M ↦ hY.flow (-y.1) y.2) x
            (z.1, hX₀.unstableFrame φp x.2 z.2)),
        hX₂.stableNormal φr (hY.flow (-x.1) x.2)
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun y : ℝ × M ↦ hY.flow (-y.1) y.2) x
            (z.1, hX₀.unstableFrame φp x.2 z.2)),
        hX₃.stableNormal φs x.2 (hX₀.unstableFrame φp x.2 z.2)) := by
  simp only [morseTreeComparison, hx, ↓reduceIte]
  -- The composites and products of continuous linear maps evaluate by definition; `simp` does not
  -- rewrite the composites through the tangent spaces, which are the model spaces by definition.
  rfl

/-- **The comparison map of a tree of the second shape.** For `t ≥ 0`, the first leaf reads `Fp w`
at the root vertex, and the last two leaves read the derivative of `(t, v) ↦ Φ_{Y'}^t(v)` on
`(τ, Fp w)` at the inner vertex. -/
theorem morseTreeComparison_apply_of_nonneg {x : ℝ × M} (hx : 0 ≤ x.1)
    (z : ℝ × ({i // φp.weight i < 0} → ℝ)) :
    hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x z =
      (hX₁.stableNormal φq x.2 (hX₀.unstableFrame φp x.2 z.2),
        hX₂.stableNormal φr (hY'.flow x.1 x.2)
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun y : ℝ × M ↦ hY'.flow y.1 y.2) x
            (z.1, hX₀.unstableFrame φp x.2 z.2)),
        hX₃.stableNormal φs (hY'.flow x.1 x.2)
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun y : ℝ × M ↦ hY'.flow y.1 y.2) x
            (z.1, hX₀.unstableFrame φp x.2 z.2))) := by
  simp only [morseTreeComparison, hx.not_gt, ↓reduceIte]
  -- The composites and products of continuous linear maps evaluate by definition; `simp` does not
  -- rewrite the composites through the tangent spaces, which are the model spaces by definition.
  rfl

/-- The **sign of a tree** `x` from `p` to `q`, `r` and `s`, where `ind p + 1 = ind q + ind r +
ind s`, for orientations `o₀`, `o₁`, `o₂` and `o₃` of the unstable manifolds of `X₀` at `p`, of
`X₁` at `q`, of `X₂` at `r` and of `X₃` at `s`: the sign `Orientation.linearMapSign` of the
comparison map, from the orientation of `ℝ × Vp` given by the standard orientation of the line of
signed lengths followed by `o₀`, to the ordered product orientation `o₁ × o₂ × o₃`, reindexed. It
is `1` when the comparison map is an isomorphism carrying the first orientation to the second, `-1`
when it is an isomorphism reversing them, and `0` when it is not an isomorphism. The last case does
not happen on the rigid tree slices of data that are Morse–Smale for trees
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.bijective_morseTreeComparison`). -/
noncomputable def morseTreeSign
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) (x : ℝ × M) : ℤ :=
  ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod o₀ (Module.finrank_self ℝ)
      φp.finrank_negativeWeight_fun).linearMapSign
    (Orientation.reindex ℝ _ (finCongr (by omega))
      (o₁.prod (o₂.prod o₃ φr.finrank_negativeWeight_fun φs.finrank_negativeWeight_fun)
        φq.finrank_negativeWeight_fun (φr.finrank_negativeWeight_fun_prod φs)))
    (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap

/-- The sign of a tree is the sign of the comparison map, from the line of signed lengths followed
by the orientation of the root, to the ordered product of the orientations of the leaves,
reindexed. -/
theorem morseTreeSign_def
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) (x : ℝ × M) :
    hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hind x =
      ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod o₀ (Module.finrank_self ℝ)
          φp.finrank_negativeWeight_fun).linearMapSign
        (Orientation.reindex ℝ _ (finCongr (by omega))
          (o₁.prod (o₂.prod o₃ φr.finrank_negativeWeight_fun φs.finrank_negativeWeight_fun)
            φq.finrank_negativeWeight_fun (φr.finrank_negativeWeight_fun_prod φs)))
        (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap :=
  (rfl)

/-- The number of trees from `p` to `q`, `r` and `s` counted with their signs. When infinitely many
trees have nonzero sign, this is the junk value `0`. -/
noncomputable def signedMorseTreeCount
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) : ℤ :=
  ∑ᶠ x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s,
    hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hind x

/-- The defining formula of the signed count. -/
theorem signedMorseTreeCount_def
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :
    hX₀.signedMorseTreeCount hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hind =
      ∑ᶠ x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s,
        hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hind x :=
  (rfl)

variable {hX₀ hX₁ hX₂ hX₃ hY hY' φp φq φr φs}
  {o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p))}
  {o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q))}
  {o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r))}
  {o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s))}
  {hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
    manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s} {x : ℝ × M}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The index `1 + ind p` of the orientations of `ℝ × Vp` is the dimension of `Vq × Vr × Vs`. -/
private theorem card_fin_eq_finrank_prod (φq : MorseChart E f₁ q) (φr : MorseChart E f₂ r)
    (φs : MorseChart E f₃ s)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :
    Fintype.card (Fin (1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p)) =
      Module.finrank ℝ (({i // φq.weight i < 0} → ℝ) × ({i // φr.weight i < 0} → ℝ) ×
        ({i // φs.weight i < 0} → ℝ)) := by
  rw [Fintype.card_fin, Module.finrank_prod, φq.finrank_negativeWeight_fun,
    φr.finrank_negativeWeight_fun_prod φs]
  omega

/-- **The sign of a tree is `±1`** wherever the comparison map is an isomorphism. -/
theorem morseTreeSign_eq_one_or_eq_neg_one_of_bijective
    (h : Bijective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x)) :
    hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hind x = 1 ∨
      hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hind x = -1 :=
  Orientation.linearMapSign_eq_one_or_eq_neg_one_of_bijective h

/-- **The sign of a tree is not `0`** wherever the comparison map is an isomorphism. -/
theorem morseTreeSign_ne_zero_of_bijective
    (h : Bijective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x)) :
    hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hind x ≠ 0 := by
  rcases morseTreeSign_eq_one_or_eq_neg_one_of_bijective (o₀ := o₀) (o₁ := o₁) (o₂ := o₂)
    (o₃ := o₃) (hind := hind) h with h | h <;> simp [h]

/-- Where the comparison map is not an isomorphism, the sign is `0`. -/
theorem morseTreeSign_of_not_bijective
    (h : ¬Bijective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x)) :
    hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hind x = 0 :=
  Orientation.linearMapSign_of_not_bijective h

open scoped Classical in
/-- Where the comparison map is an isomorphism, the sign compares the orientation it carries the
standard orientation of the line of signed lengths followed by `o₀` to with the ordered product
orientation `o₁ × o₂ × o₃`, reindexed. -/
theorem morseTreeSign_of_bijective
    (h : Bijective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x)) :
    hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hind x =
      if Orientation.map _
          (LinearEquiv.ofBijective
            (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap h)
          ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod o₀ (Module.finrank_self ℝ)
            φp.finrank_negativeWeight_fun) =
          Orientation.reindex ℝ _ (finCongr (by omega))
            (o₁.prod (o₂.prod o₃ φr.finrank_negativeWeight_fun φs.finrank_negativeWeight_fun)
              φq.finrank_negativeWeight_fun (φr.finrank_negativeWeight_fun_prod φs)) then 1
      else -1 :=
  Orientation.linearMapSign_of_bijective h

/-- **The sign as a unit.** Where the comparison map is an isomorphism, it carries the standard
orientation of the line of signed lengths followed by `o₀` to the ordered product orientation
`o₁ × o₂ × o₃`, reindexed, scaled by a unit sign `u`, and the sign of the tree is `u`. -/
theorem exists_morseTreeSign_eq_and_map_eq
    (h : Bijective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x)) :
    ∃ u : ℤˣ, hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hind x = u ∧
      Orientation.map _
          (LinearEquiv.ofBijective
            (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap h)
          ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod o₀ (Module.finrank_self ℝ)
            φp.finrank_negativeWeight_fun) =
        Units.map (Int.castRingHom ℝ).toMonoidHom u •
          Orientation.reindex ℝ _ (finCongr (by omega))
            (o₁.prod (o₂.prod o₃ φr.finrank_negativeWeight_fun φs.finrank_negativeWeight_fun)
              φq.finrank_negativeWeight_fun (φr.finrank_negativeWeight_fun_prod φs)) :=
  Orientation.exists_linearMapSign_eq_and_map_eq (card_fin_eq_finrank_prod φq φr φs hind) h

/-- **Reading off the sign.** If a linear equivalence `L` agrees with the comparison map and
carries the standard orientation of the line of signed lengths followed by `o₀` to the ordered
product orientation `o₁ × o₂ × o₃`, reindexed, scaled by a unit sign `u`, the sign of the tree is
`u`. -/
theorem morseTreeSign_eq_of_map_eq
    (L : (ℝ × ({i // φp.weight i < 0} → ℝ)) ≃ₗ[ℝ]
      ({i // φq.weight i < 0} → ℝ) × ({i // φr.weight i < 0} → ℝ) ×
        ({i // φs.weight i < 0} → ℝ))
    (hL : ∀ w, L w = hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x w) {u : ℤˣ}
    (hu : Orientation.map _ L
        ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod o₀ (Module.finrank_self ℝ)
          φp.finrank_negativeWeight_fun) =
      Units.map (Int.castRingHom ℝ).toMonoidHom u •
        Orientation.reindex ℝ _ (finCongr (by omega))
          (o₁.prod (o₂.prod o₃ φr.finrank_negativeWeight_fun φs.finrank_negativeWeight_fun)
            φq.finrank_negativeWeight_fun (φr.finrank_negativeWeight_fun_prod φs))) :
    hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hind x = u :=
  Orientation.linearMapSign_eq_of_map_eq L hL hu

/-- **Reversing the orientation of the root reverses the sign.** -/
@[simp]
theorem morseTreeSign_neg_root (x : ℝ × M) :
    hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs (-o₀) o₁ o₂ o₃ hind x =
      -hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hind x := by
  rw [morseTreeSign_def, morseTreeSign_def, Orientation.prod_neg_right]
  exact Orientation.linearMapSign_neg_left (card_fin_eq_finrank_prod φq φr φs hind)

/-- **Reversing the orientation of the first leaf reverses the sign.** -/
@[simp]
theorem morseTreeSign_neg_firstLeaf (x : ℝ × M) :
    hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ (-o₁) o₂ o₃ hind x =
      -hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hind x := by
  rw [morseTreeSign_def, morseTreeSign_def, Orientation.prod_neg_left, Orientation.reindex_neg]
  exact Orientation.linearMapSign_neg_right (card_fin_eq_finrank_prod φq φr φs hind)

/-- **Reversing the orientation of the second leaf reverses the sign.** -/
@[simp]
theorem morseTreeSign_neg_secondLeaf (x : ℝ × M) :
    hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ (-o₂) o₃ hind x =
      -hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hind x := by
  rw [morseTreeSign_def, morseTreeSign_def, Orientation.prod_neg_left, Orientation.prod_neg_right,
    Orientation.reindex_neg]
  exact Orientation.linearMapSign_neg_right (card_fin_eq_finrank_prod φq φr φs hind)

/-- **Reversing the orientation of the third leaf reverses the sign.** -/
@[simp]
theorem morseTreeSign_neg_thirdLeaf (x : ℝ × M) :
    hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ (-o₃) hind x =
      -hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hind x := by
  rw [morseTreeSign_def, morseTreeSign_def, Orientation.prod_neg_right, Orientation.prod_neg_right,
    Orientation.reindex_neg]
  exact Orientation.linearMapSign_neg_right (card_fin_eq_finrank_prod φq φr φs hind)

/-- Reversing the orientation of the root reverses the signed count. -/
@[simp]
theorem signedMorseTreeCount_neg_root :
    hX₀.signedMorseTreeCount hX₁ hX₂ hX₃ hY hY' φp φq φr φs (-o₀) o₁ o₂ o₃ hind =
      -hX₀.signedMorseTreeCount hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hind := by
  simp only [signedMorseTreeCount_def, morseTreeSign_neg_root, finsum_neg_distrib]

/-- Reversing the orientation of the first leaf reverses the signed count. -/
@[simp]
theorem signedMorseTreeCount_neg_firstLeaf :
    hX₀.signedMorseTreeCount hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ (-o₁) o₂ o₃ hind =
      -hX₀.signedMorseTreeCount hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hind := by
  simp only [signedMorseTreeCount_def, morseTreeSign_neg_firstLeaf, finsum_neg_distrib]

/-- Reversing the orientation of the second leaf reverses the signed count. -/
@[simp]
theorem signedMorseTreeCount_neg_secondLeaf :
    hX₀.signedMorseTreeCount hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ (-o₂) o₃ hind =
      -hX₀.signedMorseTreeCount hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hind := by
  simp only [signedMorseTreeCount_def, morseTreeSign_neg_secondLeaf, finsum_neg_distrib]

/-- Reversing the orientation of the third leaf reverses the signed count. -/
@[simp]
theorem signedMorseTreeCount_neg_thirdLeaf :
    hX₀.signedMorseTreeCount hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ (-o₃) hind =
      -hX₀.signedMorseTreeCount hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hind := by
  simp only [signedMorseTreeCount_def, morseTreeSign_neg_thirdLeaf, finsum_neg_distrib]

/-- **The signed count reduces to the number of trees modulo two** on a finite tree slice at each
of whose trees the comparison map is an isomorphism. -/
theorem intCast_signedMorseTreeCount_of_bijective
    (hfin : (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s).Finite)
    (hbij : ∀ x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s,
      Bijective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x)) :
    (hX₀.signedMorseTreeCount hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hind : ZMod 2) =
      ((hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s).ncard : ZMod 2) := by
  rw [signedMorseTreeCount_def]
  exact intCast_finsum_mem_eq_ncard_of_eq_one_or_eq_neg_one hfin fun x hx ↦
    morseTreeSign_eq_one_or_eq_neg_one_of_bijective (hbij x hx)

end Sign

/-! ### Rigid trees of Morse–Smale data -/

namespace IsMorseSmaleTree

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'} {p q r s : M}
  {φp : MorseChart E f₀ p} {φq : MorseChart E f₁ q} {φr : MorseChart E f₂ r}
  {φs : MorseChart E f₃ s} {x : ℝ × M}

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₂ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
  (hφs : ∀ y ∈ φs.toChart.source,
    φs.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φs.toChart y (X₃ y)) =
      fun i ↦ -(φs.weight i * φs.coord (φs.toChart y) i))
include hφp hφq hφr hφs

/-- **The comparison map of a tree is onto.** For data that are Morse–Smale for trees, with `f₀`
Morse and the pseudo-gradients linear in the Morse charts, at every tree `x` from `p` to `q`, `r`
and `s`, the comparison map `ℝ × Vp → Vq × Vr × Vs` is surjective. -/
theorem surjective_morseTreeComparison (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) :
    Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x) := by
  rcases lt_or_ge x.1 0 with ht | ht
  · -- A tree of the first shape: the normal coordinates of the stable manifold of the third leaf
    -- are read at the root vertex, those of the first two leaves at the inner vertex.
    obtain ⟨hp, hs, hq, hr⟩ :=
      (hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' (t := x.1) (v := x.2)
        ht.le).1 hx
    have hsurj := surjective_of_isTreeTransverseAt (h.isTreeTransverseAt_of_fst_neg hx ht)
      (hX₀.unstableFrame φp x.2).toLinearMap
      (fun u hu ↦ (Set.ext_iff.1 (hX₀.range_unstableFrame hφp hf₀ hp) u).2 hu)
      (hX₃.stableNormal φs x.2).toLinearMap (hX₁.stableNormal φq (hY.flow (-x.1) x.2)).toLinearMap
      (hX₂.stableNormal φr (hY.flow (-x.1) x.2)).toLinearMap
      (fun u hu ↦ (stableNormal_eq_zero_iff hφs hs u).2 hu)
      (fun u hu ↦ (stableNormal_eq_zero_iff hφq hq u).2 hu)
      (fun u hu ↦ (stableNormal_eq_zero_iff hφr hr u).2 hu)
      (hX₃.surjective_stableNormal_of_mem hφs hs) (hX₁.surjective_stableNormal_of_mem hφq hq)
      (hX₂.surjective_stableNormal_of_mem hφr hr)
    -- Reorder the leaves from `(s, q, r)` to `(q, r, s)`.
    rintro ⟨w₁, w₂, w₃⟩
    obtain ⟨z, hz⟩ := hsurj (w₃, w₁, w₂)
    obtain ⟨h₃, h₁₂⟩ := Prod.ext_iff.1 hz
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h₁₂
    exact ⟨z, (morseTreeComparison_apply_of_neg _ _ _ _ _ _ _ _ _ _ ht z).trans
      (Prod.ext h₁ (Prod.ext h₂ h₃))⟩
  · -- A tree of the second shape: the normal coordinates of the stable manifold of the first leaf
    -- are read at the root vertex, those of the last two leaves at the inner vertex.
    obtain ⟨hp, hq, hr, hs⟩ :=
      (hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' (t := x.1) (v := x.2)
        ht).1 hx
    have hsurj := surjective_of_isTreeTransverseAt (h.isTreeTransverseAt_of_fst_nonneg hx ht)
      (hX₀.unstableFrame φp x.2).toLinearMap
      (fun u hu ↦ (Set.ext_iff.1 (hX₀.range_unstableFrame hφp hf₀ hp) u).2 hu)
      (hX₁.stableNormal φq x.2).toLinearMap (hX₂.stableNormal φr (hY'.flow x.1 x.2)).toLinearMap
      (hX₃.stableNormal φs (hY'.flow x.1 x.2)).toLinearMap
      (fun u hu ↦ (stableNormal_eq_zero_iff hφq hq u).2 hu)
      (fun u hu ↦ (stableNormal_eq_zero_iff hφr hr u).2 hu)
      (fun u hu ↦ (stableNormal_eq_zero_iff hφs hs u).2 hu)
      (hX₁.surjective_stableNormal_of_mem hφq hq) (hX₂.surjective_stableNormal_of_mem hφr hr)
      (hX₃.surjective_stableNormal_of_mem hφs hs)
    intro w
    obtain ⟨z, hz⟩ := hsurj w
    exact ⟨z, (morseTreeComparison_apply_of_nonneg _ _ _ _ _ _ _ _ _ _ ht z).trans hz⟩

/-- **The comparison map is an isomorphism at a rigid tree.** For data that are Morse–Smale for
trees, with `f₀` Morse and the pseudo-gradients linear in the Morse charts, if
`ind p + 1 = ind q + ind r + ind s`, then at every tree from `p` to `q`, `r` and `s` the comparison
map `ℝ × Vp → Vq × Vr × Vs` is bijective: it is onto between spaces of the same dimension
`1 + ind p`. -/
theorem bijective_morseTreeComparison (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) :
    Bijective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x) := by
  have hs := surjective_morseTreeComparison hφp hφq hφr hφs h hf₀ hx
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs, hs⟩
  rw [φp.finrank_prod_negativeWeight_fun, Module.finrank_prod, φq.finrank_negativeWeight_fun,
    φr.finrank_negativeWeight_fun_prod φs]
  omega

/-- **The sign of a rigid tree is `±1`**, for data that are Morse–Smale for trees and a Morse
function `f₀`. -/
theorem morseTreeSign_eq_one_or_eq_neg_one (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    {o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p))}
    {o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q))}
    {o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r))}
    {o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s))}
    {hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s}
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) :
    hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hind x = 1 ∨
      hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hind x = -1 :=
  morseTreeSign_eq_one_or_eq_neg_one_of_bijective
    (bijective_morseTreeComparison hφp hφq hφr hφs h hf₀ hind hx)

/-- **The signed count of a finite rigid tree slice reduces to its number of trees modulo two**,
for data that are Morse–Smale for trees and a Morse function `f₀`, whatever the orientations. -/
theorem intCast_signedMorseTreeCount (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hfin : (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s).Finite) :
    (hX₀.signedMorseTreeCount hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hind : ZMod 2) =
      ((hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s).ncard : ZMod 2) :=
  intCast_signedMorseTreeCount_of_bijective hfin fun _ hx ↦
    bijective_morseTreeComparison hφp hφq hφr hφs h hf₀ hind hx

end IsMorseSmaleTree

/-! ### The integral associativity homotopy -/

section Homotopy

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (hX₃ : IsAdaptedPseudoGradient f₃ X₃)
  (hY : IsAdaptedPseudoGradient g Y) (hY' : IsAdaptedPseudoGradient g' Y')
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁) (𝔬₂ : MorseOrientation f₂ X₂)
  (𝔬₃ : MorseOrientation f₃ X₃)

/-- The **signed count of the rigid trees** from a critical point `p` of `f₀` to critical points
`q`, `r` and `s` of `f₁`, `f₂` and `f₃`, for orientation data `𝔬₀`, `𝔬₁`, `𝔬₂` and `𝔬₃`:
`TauCeti.IsAdaptedPseudoGradient.signedMorseTreeCount` in their Morse charts and orientations when
`ind p + 1 = ind q + ind r + ind s`, and `0` otherwise. These are the tree counts of the integral
associativity homotopy `TauCeti.signedMorseTreeHomotopy`. -/
noncomputable def signedMorseTreeSliceCount (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
    (s : criticalPoints 𝓘(ℝ, E) f₃) : ℤ :=
  if hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s then
    hX₀.signedMorseTreeCount hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart r)
      (𝔬₃.chart s) (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r) (𝔬₃.orientation s)
      hind
  else 0

variable {hX₀ hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃}

/-- When `ind p + 1 = ind q + ind r + ind s`, the count is the signed count of the tree slice in the
Morse charts and orientations of the orientation data. -/
theorem signedMorseTreeSliceCount_eq_signedMorseTreeCount {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) f₁} {r : criticalPoints 𝓘(ℝ, E) f₂}
    {s : criticalPoints 𝓘(ℝ, E) f₃}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :
    hX₀.signedMorseTreeSliceCount hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ p q r s =
      hX₀.signedMorseTreeCount hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart r)
        (𝔬₃.chart s) (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r)
        (𝔬₃.orientation s) hind :=
  dite_eq_left hind

/-- The count vanishes unless `ind p + 1 = ind q + ind r + ind s`. -/
@[simp]
theorem signedMorseTreeSliceCount_eq_zero_of_manifoldMorseIndex_ne
    {p : criticalPoints 𝓘(ℝ, E) f₀} {q : criticalPoints 𝓘(ℝ, E) f₁}
    {r : criticalPoints 𝓘(ℝ, E) f₂} {s : criticalPoints 𝓘(ℝ, E) f₃}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 ≠ manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :
    hX₀.signedMorseTreeSliceCount hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ p q r s = 0 :=
  dite_eq_right hind

/-- **Reversing orientations changes the signs of the counts.** Reversing the orientations of `𝔬₀`,
`𝔬₁`, `𝔬₂` and `𝔬₃` at the critical points of `S₀`, `S₁`, `S₂` and `S₃` multiplies the count of
the trees from `p` to `q`, `r` and `s` by `-1` for each of `p ∈ S₀`, `q ∈ S₁`, `r ∈ S₂` and
`s ∈ S₃`. -/
theorem signedMorseTreeSliceCount_reverse (S₀ : Set (criticalPoints 𝓘(ℝ, E) f₀))
    [DecidablePred (· ∈ S₀)] (S₁ : Set (criticalPoints 𝓘(ℝ, E) f₁)) [DecidablePred (· ∈ S₁)]
    (S₂ : Set (criticalPoints 𝓘(ℝ, E) f₂)) [DecidablePred (· ∈ S₂)]
    (S₃ : Set (criticalPoints 𝓘(ℝ, E) f₃)) [DecidablePred (· ∈ S₃)]
    (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
    (r : criticalPoints 𝓘(ℝ, E) f₂) (s : criticalPoints 𝓘(ℝ, E) f₃) :
    hX₀.signedMorseTreeSliceCount hX₁ hX₂ hX₃ hY hY' (𝔬₀.reverse S₀) (𝔬₁.reverse S₁)
        (𝔬₂.reverse S₂) (𝔬₃.reverse S₃) p q r s =
      (if p ∈ S₀ then -1 else 1) * (if q ∈ S₁ then -1 else 1) * (if r ∈ S₂ then -1 else 1) *
        (if s ∈ S₃ then -1 else 1) *
        hX₀.signedMorseTreeSliceCount hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ p q r s := by
  by_cases hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s
  · rw [signedMorseTreeSliceCount_eq_signedMorseTreeCount hind,
      signedMorseTreeSliceCount_eq_signedMorseTreeCount hind, MorseOrientation.reverse_orientation,
      MorseOrientation.reverse_orientation, MorseOrientation.reverse_orientation,
      MorseOrientation.reverse_orientation]
    by_cases hp : p ∈ S₀ <;> by_cases hq : q ∈ S₁ <;> by_cases hr : r ∈ S₂ <;>
      by_cases hs : s ∈ S₃ <;> simp [hp, hq, hr, hs, MorseOrientation.reverse_chart]
  · simp [hind]

variable (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)

/-- **The integral associativity homotopy modulo two is the mod-two associativity homotopy of the
tree slices.** For data that are Morse–Smale for trees and Morse functions, if every rigid tree
slice, from `p` to `q`, `r` and `s` with `ind p + 1 = ind q + ind r + ind s`, is finite, then the
associativity homotopy of the signed counts of the rigid trees with coefficients in `ZMod 2` is the
mod-two associativity homotopy `TauCeti.morseTreeHomotopy` of the tree slices, whatever the
orientations. -/
theorem IsMorseSmaleTree.signedMorseTreeHomotopy_zmod_two
    (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY') (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hfin : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
      (r : criticalPoints 𝓘(ℝ, E) f₂) (s : criticalPoints 𝓘(ℝ, E) f₃),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
        manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s →
      (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s).Finite) :
    signedMorseTreeHomotopy hf₁ hf₂ hf₃
        (hX₀.signedMorseTreeSliceCount hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃) (ZMod 2) =
      morseTreeHomotopy f₀ hf₁ hf₂ hf₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') := by
  rw [morseTreeHomotopy_def]
  refine signedMorseTreeHomotopy_congr fun p q r s hind ↦ ?_
  rw [signedMorseTreeSliceCount_eq_signedMorseTreeCount hind, Int.cast_natCast]
  exact h.intCast_signedMorseTreeCount (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart q)
    (𝔬₂.coord_mfderiv_chart r) (𝔬₃.coord_mfderiv_chart s) hf₀ _ _ _ _ hind (hfin p q r s hind)

end Homotopy

end IsAdaptedPseudoGradient

end TauCeti
