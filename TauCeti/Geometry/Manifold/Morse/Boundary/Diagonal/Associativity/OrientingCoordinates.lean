/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.OrientingCoordinates
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Orientation
import TauCeti.Analysis.Normed.Module.Orientation.LinearMapSign
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.ZeroLength
import TauCeti.Geometry.Manifold.TangentCone.Curve
import TauCeti.LinearAlgebra.Orientation.ParameterKernel

/-!
# Orienting coordinates on the one-dimensional tree slices

Let `f₀`, `f₁`, `f₂`, `f₃`, `g` and `g'` be Morse functions on a compact boundaryless manifold
`M`, with pseudo-gradients `X₀`, `X₁`, `X₂`, `X₃`, `Y` and `Y'` adapted to them that are Morse–Smale
for trees (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree`), and let `p`, `q`, `r` and `s` be
critical points of `f₀`, `f₁`, `f₂` and `f₃` with `ind p = ind q + ind r + ind s`. The tree slice
(`TauCeti.IsAdaptedPseudoGradient.morseTreeSlice`) from `p` to `q`, `r` and `s` is then
one-dimensional, and orientations `o₀`, `o₁`, `o₂` and `o₃` of the unstable manifolds of the four
critical points orient the kernel line of the comparison map `C : ℝ × Vp → Vq × Vr × Vs` at each of
its trees (`TauCeti.IsAdaptedPseudoGradient.morseTreeSliceOrientation`). The signed count of the
broken trees at the ends of the tree slice, which the associativity of the integral Morse cup
product needs, takes an orientation of the slice by local coordinates
(`TauCeti.IsOrientingCoordinates`,
`TauCeti.ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico`). This
file turns the pointwise orientations into one, for the whole tree slice, trees of length zero
included.

**Across length zero.** At a tree `x = (0, v)` of length zero the trees of the two shapes, with
internal edge a trajectory of `Y` for `t < 0` and of `Y'` for `t > 0`, meet at a four-valent vertex.
The tree slice is an arc there, with the length `t` as a coordinate
(`IsMorseSmaleTree.exists_morseTreeSlice_inter_eq_image_of_fst_eq_zero`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`), but in general it has a corner at `x`, and the comparison maps,
hence their kernel lines, jump. What does not jump is the restriction `w ↦ C (0, w)` of the
comparison map to a fixed length
(`TauCeti.IsAdaptedPseudoGradient.continuousWithinAt_morseTreeComparison_comp_inr`), whose value at
`x` consists of the normal coordinates of the three leaves at `v`. By transversality it is an
isomorphism (`IsMorseSmaleTree.bijective_morseTreeComparison_comp_inr`), so its sign `ε = ±1` from
`o₀` to `o₁ × o₂ × o₃` (`morseTreeFixedLengthSign`) is the same at all trees near `x`, on both sides
of length zero (`eventually_bijective_and_morseTreeFixedLengthSign_eq`). With the convention `ℝ ⊕ T
W^u_{X₀}(p) = T (tree slice) ⊕ T W^u_{X₁}(q) ⊕ T W^u_{X₂}(r) ⊕ T W^u_{X₃}(s)` of
`morseTreeSliceOrientation`, a vector of the kernel line is positive exactly when `ε` times its
length component is (`basis_orientation_eq_morseTreeSliceOrientation_iff`). So `ε t` increases along
the orientation of the trees of both shapes near `x`
(`eventually_morseTreeSliceOrientation_eq_iff_mul_fst_pos`): the orientations of the two halves of
the arc agree.

**At nonzero length.** Near a tree of nonzero length the tree slice is a `C¹` curve and the
comparison maps vary continuously, and the argument for the one-dimensional Y-slices
(`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.OrientingCoordinates`) and parametrized
intersections (`TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.OrientingCoordinates`)
applies: a function whose derivative is positive on a positive vector of the kernel at one tree has
this property at the trees near it (`eventually_morseTreeSliceOrientation_eq_iff_mvfderiv_pos`), and
two such functions order the tree slice alike
(`IsMorseSmaleTree.eventually_lt_iff_lt_of_mvfderiv_pos`). Linear forms read in charts flattening
the tree slice give the coordinates.

The signs of the broken trees at the ends of the tree slice are compared with these coordinates in
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.CrossingTime`.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.morseTreeFixedLengthSign`: the sign of a tree at fixed length,
  `0` where the restricted comparison map is not an isomorphism
  (`morseTreeFixedLengthSign_of_not_bijective`), read off an isomorphism carrying `o₀` to
  `o₁ × o₂ × o₃` (`morseTreeFixedLengthSign_of_bijective`,
  `morseTreeFixedLengthSign_eq_of_map_eq`), and reversed by reversing any one of the four
  orientations (`morseTreeFixedLengthSign_neg_root`, `morseTreeFixedLengthSign_neg_firstLeaf`,
  `morseTreeFixedLengthSign_neg_secondLeaf`, `morseTreeFixedLengthSign_neg_thirdLeaf`).
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.IsIncreasingAlongOrientation`: functions
  `G z`, one for each tree `z`, with positive derivatives at `z` along the positive vectors of the
  tree slice.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmaleTree.bijective_morseTreeComparison_comp_inr`: at a tree of length zero, the
  comparison map restricts to an isomorphism on `0 × Vp`.
* `eventually_bijective_and_morseTreeFixedLengthSign_eq`: the sign at fixed length is locally
  constant, across length zero.
* `basis_orientation_eq_morseTreeSliceOrientation_iff`,
  `eventually_morseTreeSliceOrientation_eq_iff_mul_fst_pos`: near a tree of length zero the
  orientation of the tree slice is read by the length, times the sign at fixed length.
* `eventually_morseTreeSliceOrientation_eq_iff_mvfderiv_pos`: near a tree of nonzero length where
  the derivative of a function is positive along the orientation, the positive vectors of the tree
  slice are those on which this derivative is positive.
* `IsMorseSmaleTree.exists_isOrientingCoordinates`: the orientations of a one-dimensional tree slice
  orient it by local coordinates, across trees of length zero.
* `IsMorseSmaleTree.eventually_mul_lt_iff_and_of_mvfderiv_pos`: the order of the tree slice near a
  tree of nonzero length read off a function `κ`, up to a sign.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 and Appendix A (moduli spaces of
  metric trees with three leaves, their orientations, and the boundary of their one-dimensional
  components).
* K. Fukaya, *Morse homotopy, A∞-category, and Floer homologies*, Proceedings of GARC Workshop on
  Geometry and Topology '93, Seoul National University, 1993 (flow trees for several Morse
  functions, with the two shapes of trees with three leaves meeting at a four-valent vertex).
* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5 (oriented one-manifolds and the signed count of their boundary points).
-/

public section

open Filter Function Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'} {p q r s : M}
  {φp : MorseChart E f₀ p} {φq : MorseChart E f₁ q} {φr : MorseChart E f₂ r}
  {φs : MorseChart E f₃ s} {x : ℝ × M}

/-! ### The sign of a tree at fixed length -/

variable (hX₀ hX₁ hX₂ hX₃ hY hY' φp φq φr φs) in
/-- The **sign of a tree at fixed length** `x` from `p` to `q`, `r` and `s`, where
`ind p = ind q + ind r + ind s`, for orientations `o₀`, `o₁`, `o₂` and `o₃` of the unstable
manifolds of `X₀` at `p`, of `X₁` at `q`, of `X₂` at `r` and of `X₃` at `s`: the sign
`Orientation.linearMapSign` of the restriction `w ↦ C (0, w)` to `Vp` of the comparison map `C` at
`x`, from `o₀` to the ordered product orientation `o₁ × o₂ × o₃`, reindexed. It is `±1` at the trees
transverse to the levels of the length, where this restriction is an isomorphism, as at the trees of
length zero of Morse–Smale data
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.bijective_morseTreeComparison_comp_inr`), and `0`
at the others. The equation `hk` between the indices is stated as in
`TauCeti.IsAdaptedPseudoGradient.morseTreeSliceOrientation`. -/
noncomputable def morseTreeFixedLengthSign
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s))) (x : ℝ × M) : ℤ :=
  o₀.linearMapSign
    (Orientation.reindex ℝ _ (finCongr (Nat.add_left_cancel hk).symm)
      (o₁.prod (o₂.prod o₃ φr.finrank_negativeWeight_fun φs.finrank_negativeWeight_fun)
        φq.finrank_negativeWeight_fun (φr.finrank_negativeWeight_fun_prod φs)))
    ((hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap ∘ₗ
      LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ))

variable (hX₀ hX₁ hX₂ hX₃ hY hY' φp φq φr φs) in
/-- The defining formula of the sign of a tree at fixed length,
`TauCeti.IsAdaptedPseudoGradient.morseTreeFixedLengthSign`. -/
theorem morseTreeFixedLengthSign_def
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s))) (x : ℝ × M) :
    hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x =
      o₀.linearMapSign
        (Orientation.reindex ℝ _ (finCongr (Nat.add_left_cancel hk).symm)
          (o₁.prod (o₂.prod o₃ φr.finrank_negativeWeight_fun φs.finrank_negativeWeight_fun)
            φq.finrank_negativeWeight_fun (φr.finrank_negativeWeight_fun_prod φs)))
        ((hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap ∘ₗ
          LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ)) :=
  (rfl)

section FixedLength

variable
  {o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p))}
  {o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q))}
  {o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r))}
  {o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s))}
  {hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
    (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s))}

/-- **The sign of a tree at fixed length is `0`** at a tree where the comparison map does not
restrict to an isomorphism on `0 × Vp`. -/
theorem morseTreeFixedLengthSign_of_not_bijective
    (hL : ¬Bijective ((hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap ∘ₗ
      LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ))) :
    hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x = 0 :=
  Orientation.linearMapSign_of_not_bijective hL

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The index of the orientations is the dimension of the target `Vq × Vr × Vs` of the restricted
comparison map. -/
private theorem card_eq_finrank_prod_prod
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s))) :
    Fintype.card (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)) =
      finrank ℝ (({i // φq.weight i < 0} → ℝ) × ({i // φr.weight i < 0} → ℝ) ×
        ({i // φs.weight i < 0} → ℝ)) := by
  rw [Fintype.card_fin, φq.finrank_negativeWeight_fun_prod_prod φr φs]
  omega

/-- Reversing the orientation `o₀` of the root reverses the sign of a tree at fixed length. -/
@[simp]
theorem morseTreeFixedLengthSign_neg_root :
    hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs (-o₀) o₁ o₂ o₃ hk x =
      -hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x := by
  simp only [morseTreeFixedLengthSign_def]
  exact Orientation.linearMapSign_neg_left (card_eq_finrank_prod_prod hk)

/-- Reversing the orientation `o₁` of the first leaf reverses the sign of a tree at fixed length. -/
@[simp]
theorem morseTreeFixedLengthSign_neg_firstLeaf :
    hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ (-o₁) o₂ o₃ hk x =
      -hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x := by
  simp only [morseTreeFixedLengthSign_def, Orientation.prod_neg_left, Orientation.reindex_neg]
  exact Orientation.linearMapSign_neg_right (card_eq_finrank_prod_prod hk)

/-- Reversing the orientation `o₂` of the second leaf reverses the sign of a tree at fixed
length. -/
@[simp]
theorem morseTreeFixedLengthSign_neg_secondLeaf :
    hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ (-o₂) o₃ hk x =
      -hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x := by
  simp only [morseTreeFixedLengthSign_def, Orientation.prod_neg_left, Orientation.prod_neg_right,
    Orientation.reindex_neg]
  exact Orientation.linearMapSign_neg_right (card_eq_finrank_prod_prod hk)

/-- Reversing the orientation `o₃` of the third leaf reverses the sign of a tree at fixed length. -/
@[simp]
theorem morseTreeFixedLengthSign_neg_thirdLeaf :
    hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ (-o₃) hk x =
      -hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x := by
  simp only [morseTreeFixedLengthSign_def, Orientation.prod_neg_right, Orientation.reindex_neg]
  exact Orientation.linearMapSign_neg_right (card_eq_finrank_prod_prod hk)

/-- **The sign of a tree at fixed length is `±1`** at a tree transverse to the levels of the length,
where the comparison map restricts to an isomorphism on `0 × Vp`. -/
theorem morseTreeFixedLengthSign_eq_one_or_eq_neg_one_of_bijective
    (hL : Bijective ((hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap ∘ₗ
      LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ))) :
    hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x = 1 ∨
      hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x = -1 :=
  Orientation.linearMapSign_eq_one_or_eq_neg_one_of_bijective hL

open scoped Classical in
/-- **The sign of a tree at fixed length at an isomorphism.** Where the comparison map restricts to
an isomorphism on `0 × Vp`, the sign is `1` or `-1` according to whether this restriction carries
`o₀` to the ordered product orientation `o₁ × o₂ × o₃`, reindexed. -/
theorem morseTreeFixedLengthSign_of_bijective
    (hL : Bijective ((hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap ∘ₗ
      LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ))) :
    hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x =
      if Orientation.map _ (LinearEquiv.ofBijective _ hL) o₀ =
          Orientation.reindex ℝ _ (finCongr (Nat.add_left_cancel hk).symm)
            (o₁.prod (o₂.prod o₃ φr.finrank_negativeWeight_fun φs.finrank_negativeWeight_fun)
              φq.finrank_negativeWeight_fun (φr.finrank_negativeWeight_fun_prod φs)) then 1
      else -1 :=
  Orientation.linearMapSign_of_bijective hL

/-- **The sign of a tree at fixed length as a unit.** Where the comparison map restricts to an
isomorphism on `0 × Vp`, this restriction carries `o₀` to the ordered product orientation
`o₁ × o₂ × o₃`, reindexed, scaled by a unit sign `u`, and the sign of the tree at fixed length
is `u`. -/
theorem exists_morseTreeFixedLengthSign_eq_and_map_eq
    (hL : Bijective ((hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap ∘ₗ
      LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ))) :
    ∃ u : ℤˣ, hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x = u ∧
      Orientation.map _ (LinearEquiv.ofBijective _ hL) o₀ =
        Units.map (Int.castRingHom ℝ).toMonoidHom u •
          Orientation.reindex ℝ _ (finCongr (Nat.add_left_cancel hk).symm)
            (o₁.prod (o₂.prod o₃ φr.finrank_negativeWeight_fun φs.finrank_negativeWeight_fun)
              φq.finrank_negativeWeight_fun (φr.finrank_negativeWeight_fun_prod φs)) :=
  Orientation.exists_linearMapSign_eq_and_map_eq (card_eq_finrank_prod_prod hk) hL

/-- **Reading off the sign of a tree at fixed length.** If a linear equivalence `L` agrees with the
restriction `w ↦ C (0, w)` of the comparison map `C` to `Vp` and carries `o₀` to the ordered product
orientation `o₁ × o₂ × o₃`, reindexed, scaled by a unit sign `u`, the sign of the tree at fixed
length is `u`. -/
theorem morseTreeFixedLengthSign_eq_of_map_eq
    (L : ({i // φp.weight i < 0} → ℝ) ≃ₗ[ℝ]
      ({i // φq.weight i < 0} → ℝ) × ({i // φr.weight i < 0} → ℝ) × ({i // φs.weight i < 0} → ℝ))
    (hL : ∀ w, L w = hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x (0, w)) {u : ℤˣ}
    (hu : Orientation.map _ L o₀ =
      Units.map (Int.castRingHom ℝ).toMonoidHom u •
        Orientation.reindex ℝ _ (finCongr (Nat.add_left_cancel hk).symm)
          (o₁.prod (o₂.prod o₃ φr.finrank_negativeWeight_fun φs.finrank_negativeWeight_fun)
            φq.finrank_negativeWeight_fun (φr.finrank_negativeWeight_fun_prod φs))) :
    hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x = u :=
  Orientation.linearMapSign_eq_of_map_eq L hL hu

/-- **The orientation at a tree transverse to the levels of the length, read by the length.** Where
the restriction `w ↦ C (0, w)` of the comparison map `C` to `Vp` is an isomorphism, a basis `b` of
the kernel line of `C` is positive for the orientation of the tree slice exactly when the length
component of its vector has the sign of the tree at fixed length. -/
theorem basis_orientation_eq_morseTreeSliceOrientation_iff
    (hL : Bijective ((hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap ∘ₗ
      LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ)))
    (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x))
    (b : Basis (Fin 1) ℝ
      (LinearMap.ker (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap)) :
    b.orientation =
        hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x hC ↔
      0 < (hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x : ℝ) *
        (b 0 : ℝ × ({i // φp.weight i < 0} → ℝ)).1 := by
  rw [morseTreeSliceOrientation_def, morseTreeFixedLengthSign_def]
  exact Orientation.basis_orientation_eq_shortExactLeft_ker_prod_iff hL
    (finrank_ker_prod_of_surjective_prod_prod hC hk) φp.finrank_negativeWeight_fun
    (φq.finrank_negativeWeight_fun_prod_prod φr φs) hk o₀ _ b

end FixedLength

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

/-- **The comparison map at a four-valent vertex is an isomorphism at fixed length.** For data that
are Morse–Smale for trees, with `f₀` Morse and `ind p = ind q + ind r + ind s`, at a tree of length
zero the restriction `w ↦ C (0, w)` of the comparison map to `Vp` is bijective: the tangent spaces
of `W^u_{X₀}(p)`, `W^s_{X₁}(q)`, `W^s_{X₂}(r)` and `W^s_{X₃}(s)` at the vertex meet in `0`, and `Vp`
and `Vq × Vr × Vs` have the same dimension. -/
theorem IsMorseSmaleTree.bijective_morseTreeComparison_comp_inr
    (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY') (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (hx0 : x.1 = 0) :
    Bijective ((hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap ∘ₗ
      LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ)) := by
  have hinj : Injective ((hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap ∘ₗ
      LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ)) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
    have hmem := (mem_ker_morseTreeComparison_iff_of_nonneg hφp hφq hφr hφs hf₀ hx hx0.ge
      (0, w)).1 (LinearMap.mem_ker.2 hw)
    obtain ⟨t, v⟩ := x
    obtain rfl : t = 0 := hx0
    obtain ⟨hp, hq, hr, hs⟩ := (hX₀.mk_zero_mem_morseTreeSlice_iff hX₁ hX₂ hX₃ hY hY').1 hx
    have hcodim := finrank_quotient_add_finrank_quotient_add_finrank_quotient_add hX₀ hX₁ hX₂ hX₃
      hf₀ hp hq hr hs
    have hd := (hY'.contMDiff_flow_uncurry.mdifferentiable (by simp)) ((0 : ℝ), v)
    have hFw := (h.isTreeTransverseAt_of_fst_eq_zero hx rfl).eq_zero_of_zero_mk_mem_treeTangent
      (by dsimp only at hcodim ⊢; omega) (by simp) (hd.mfderiv_apply_zero_mk_of_forall_eq (by simp))
      hmem
    exact injective_unstableFrame_of_mem hφp hf₀ hp (hFw.trans (map_zero _).symm)
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  rw [φp.finrank_negativeWeight_fun, φq.finrank_negativeWeight_fun_prod_prod φr φs, hind, add_assoc]

/-- **The sign at fixed length is locally constant.** Let `x₀` be a tree at which the comparison map
restricts to an isomorphism on `0 × Vp`, as at the trees of length zero of Morse–Smale data. Then it
does so at the trees near `x₀`, of both shapes when `x₀` has length zero, with the same sign at
fixed length. -/
theorem eventually_bijective_and_morseTreeFixedLengthSign_eq (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s))) {x₀ : ℝ × M}
    (hx₀ : x₀ ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s)
    (hL : Bijective ((hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x₀).toLinearMap ∘ₗ
      LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ))) :
    ∀ᶠ x in 𝓝[hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s] x₀,
      Bijective ((hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap ∘ₗ
        LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ)) ∧
      hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x =
        hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x₀ := by
  simp only [morseTreeFixedLengthSign_def]
  exact (continuousWithinAt_morseTreeComparison_comp_inr hφp hφq hφr hφs hf₀ hx₀).eventually
    (Orientation.eventually_bijective_and_linearMapSign_eq
      (by rw [Fintype.card_fin, φp.finrank_negativeWeight_fun]) o₀ _ hL)

/-- **The orientation of the tree slice is read by the length, across length zero.** Let `x₀` be a
tree at which the comparison map restricts to an isomorphism on `0 × Vp`, as at the trees of length
zero of Morse–Smale data, and `ε` its sign at fixed length. Then at the trees `x` near `x₀`, of both
shapes when `x₀` has length zero, a vector of the kernel of the comparison map at `x` is positive
for the orientation of the tree slice exactly when `ε` times its length component is positive. -/
theorem eventually_morseTreeSliceOrientation_eq_iff_mul_fst_pos (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s))) {x₀ : ℝ × M}
    (hx₀ : x₀ ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s)
    (hL : Bijective ((hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x₀).toLinearMap ∘ₗ
      LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ))) :
    ∀ᶠ x in 𝓝[hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s] x₀,
      ∀ (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x))
        (b : Basis (Fin 1) ℝ
          (LinearMap.ker (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap)),
        (b.orientation =
            hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x hC ↔
          0 < (hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x₀ : ℝ) *
            (b 0 : ℝ × ({i // φp.weight i < 0} → ℝ)).1) := by
  filter_upwards [eventually_bijective_and_morseTreeFixedLengthSign_eq hφp hφq hφr hφs hf₀ o₀ o₁ o₂
    o₃ hk hx₀ hL] with x ⟨hx, hε⟩ hC b
  rw [← hε]
  exact basis_orientation_eq_morseTreeSliceOrientation_iff hx hC b

/-! ### The derivative of a function along the orientation -/

/-- **The derivative of a function along the orientation of a one-dimensional tree slice.** Let `x₀`
be a tree of nonzero length from `p` to `q`, `r` and `s`, with `ind p = ind q + ind r + ind s`, at
which the comparison map is onto, and `G` a function on `ℝ × M` which is `C¹` at `x₀`. If the
derivative of `G` on the direction of the length and the unstable frame is positive on a positive
vector `b₀ 0` of the kernel of the comparison map at `x₀`, then at the trees `x` near `x₀`, a vector
of the kernel at `x` is positive for the orientation of the tree slice exactly when this derivative
of `G` is positive on it. -/
theorem eventually_morseTreeSliceOrientation_eq_iff_mvfderiv_pos (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s))) {x₀ : ℝ × M}
    (hx₀ : x₀ ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (ht : x₀.1 ≠ 0)
    (hC₀ : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x₀)) {G : ℝ × M → ℝ}
    (hG : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) 1 G x₀)
    (b₀ : Basis (Fin 1) ℝ
      (LinearMap.ker (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x₀).toLinearMap))
    (hb₀ : b₀.orientation =
      hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x₀ hC₀)
    (hpos : 0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) G x₀).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp x₀.2)) (b₀ 0)) :
    ∀ᶠ x in 𝓝[hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s] x₀,
      ∀ (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x))
        (b : Basis (Fin 1) ℝ
          (LinearMap.ker (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap)),
        (b.orientation =
            hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x hC ↔
          0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) G x).comp
            ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp x.2)) (b 0)) := by
  have hSp : hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ⊆
      Prod.snd ⁻¹' hX₀.flow.unstableSet p := fun y hy ↦
    ((hX₀.mem_morseTreeSlice hX₁ hX₂ hX₃ hY hY').1 hy).elim (·.2.1) (·.2.1)
  rw [morseTreeSliceOrientation_def] at hb₀
  filter_upwards [eventually_basis_orientation_eq_shortExactLeft_iff_mvfderiv_pos hφp hf₀ hSp hx₀
    (continuousWithinAt_morseTreeComparison hφp hφq hφr hφs hf₀ hx₀ ht) hC₀ _
    (φq.finrank_negativeWeight_fun_prod_prod φr φs) _ _ hG b₀ hb₀ hpos] with x hx hC b
  rw [morseTreeSliceOrientation_def]
  exact hx hC _ b

/-! ### Orienting coordinates -/

namespace IsMorseSmaleTree

omit hφp hφq hφr hφs in
/-- Near a tree of nonzero length a one-dimensional tree slice is flattened onto a line: the trees
of nonzero length are, and they are the trees near it. -/
private theorem exists_isSliceChart_line (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (ht : x.1 ≠ 0) :
    ∃ (Q : OpenPartialHomeomorph (ℝ × M) (ℝ × E)) (L : Submodule ℝ (ℝ × E)), x ∈ Q.source ∧
      Q ∈ IsManifold.maximalAtlas (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M) ∧
      IsSliceChart Q (L : Set (ℝ × E))
        (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {y : ℝ × M | y.1 ≠ 0}) ∧
      finrank ℝ L = 1 := by
  obtain ⟨Q, L, hxQ, hQ, hs, hL⟩ := h.exists_isSliceChart_morseTreeSlice_fst_ne_zero hf₀ hx ht
  exact ⟨Q, L, hxQ, hQ, hs, by omega⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  hφp hφq hφr hφs in
/-- The trees of nonzero length form a neighbourhood of each of them. -/
private theorem setOf_fst_ne_zero_mem_nhds (ht : x.1 ≠ 0) : {y : ℝ × M | y.1 ≠ 0} ∈ 𝓝 x :=
  (isOpen_ne_fun continuous_fst continuous_const).mem_nhds ht

/-- At a tree of nonzero length, the unstable frame carries the kernel of the comparison map into
the tangent space of the trees of nonzero length. -/
private theorem mem_span_mtangentConeAt_of_mem_ker (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s)
    (ht : x.1 ≠ 0) {v : ℝ × ({i // φp.weight i < 0} → ℝ)}
    (hv : v ∈
      LinearMap.ker (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap) :
    ((v.1, (hX₀.unstableFrame φp x.2 v.2 : E)) : ℝ × E) ∈
      Submodule.span ℝ (mtangentConeAt (𝓘(ℝ).prod 𝓘(ℝ, E))
        (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {y : ℝ × M | y.1 ≠ 0}) x) := by
  rw [mtangentConeAt_inter_nhds (setOf_fst_ne_zero_mem_nhds ht)]
  exact (mem_ker_morseTreeComparison_iff hφp hφq hφr hφs h hf₀ hx ht v).1 hv

/-- **Functions increasing along the same tangent vector order the tree slice alike.** Let `z` be a
tree of nonzero length from `p` to `q`, `r` and `s`, with `ind p = ind q + ind r + ind s`, and `v` a
vector of the kernel of the comparison map at `z`, so that `(v.1, F v.2)`, with `F` the unstable
frame, is tangent to the tree slice. If two functions `G` and `G'` on `ℝ × M`, differentiable at
`z`, have positive derivatives along it, then near `z` a tree lies above `z` for `G` exactly when it
lies above `z` for `G'`. -/
theorem eventually_lt_iff_lt_of_mvfderiv_pos (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s))) {z : ℝ × M}
    (hz : z ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (ht : z.1 ≠ 0) {G G' : ℝ × M → ℝ}
    (hG : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) G z)
    (hG' : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) G' z)
    {v : ℝ × ({i // φp.weight i < 0} → ℝ)}
    (hv : v ∈ LinearMap.ker (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs z).toLinearMap)
    (hGv : 0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) G z).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)) v)
    (hG'v : 0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) G' z).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)) v) :
    ∀ᶠ w in 𝓝[hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s] z, (G z < G w ↔ G' z < G' w) := by
  obtain ⟨Q, L, hzQ, hQ, hs, hL⟩ := h.exists_isSliceChart_line hf₀ hk hz ht
  have hτ := mem_span_mtangentConeAt_of_mem_ker hφp hφq hφr hφs h hf₀ hz ht hv
  rw [mvfderiv_comp_prodMap_apply] at hGv hG'v
  rw [← nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (setOf_fst_ne_zero_mem_nhds ht))]
  exact hs.eventually_lt_iff_lt_of_mvfderiv_pos_prod one_ne_zero hQ hL hzQ ⟨hz, ht⟩ hG hG' hτ hGv
    hG'v

/-- **Signed orders on the tree slice.** Let `z` be a tree of nonzero length from `p` to `q`, `r`
and `s`, with `ind p = ind q + ind r + ind s`, and `v` a vector of the kernel of the comparison map
at `z`, tangent to the tree slice, along which `G'` and `ε G` have positive derivatives, `ε = ±1`.
If near `z` the function `κ` orders the tree slice as `G` does, then near `z`, `ε κ` orders it as
`G'` does, on both sides of `z`. -/
theorem eventually_mul_lt_iff_and_of_mvfderiv_pos (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s))) {z : ℝ × M}
    (hz : z ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (ht : z.1 ≠ 0) {G G' κ : ℝ × M → ℝ}
    (hG : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) G z)
    (hG' : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) G' z)
    {v : ℝ × ({i // φp.weight i < 0} → ℝ)}
    (hv : v ∈ LinearMap.ker (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs z).toLinearMap)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hGv : 0 < (ε : ℝ) * (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) G z).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)) v)
    (hG'v : 0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) G' z).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)) v)
    (hκ : ∀ᶠ w in 𝓝[hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s] z,
      (κ z < κ w ↔ G z < G w) ∧ (κ w < κ z ↔ G w < G z)) :
    ∀ᶠ w in 𝓝[hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s] z,
      ((ε : ℝ) * κ z < ε * κ w ↔ G' z < G' w) ∧ ((ε : ℝ) * κ w < ε * κ z ↔ G' w < G' z) := by
  obtain ⟨Q, L, hzQ, hQ, hs, hL⟩ := h.exists_isSliceChart_line hf₀ hk hz ht
  have hτ := mem_span_mtangentConeAt_of_mem_ker hφp hφq hφr hφs h hf₀ hz ht hv
  rw [mvfderiv_comp_prodMap_apply] at hGv hG'v
  rw [← nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (setOf_fst_ne_zero_mem_nhds ht))]
    at hκ ⊢
  exact hs.eventually_mul_lt_iff_and_of_mvfderiv_pos_prod one_ne_zero hQ hL hzQ ⟨hz, ht⟩ hG hG' hτ
    hε hGv hG'v hκ

omit hφp hφq hφr hφs in
/-- Where the comparison map is onto, its kernel line has a basis positive for the orientation of
the tree slice. -/
theorem exists_basis_orientation_eq_morseTreeSliceOrientation
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x)) :
    ∃ b : Basis (Fin 1) ℝ
        (LinearMap.ker (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap),
      b.orientation =
        hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x hC :=
  ⟨_, Orientation.someBasis_orientation _
    (by rw [Fintype.card_fin, finrank_ker_prod_of_surjective_prod_prod hC hk])⟩

/-- **An orienting coordinate at a tree of nonzero length.** Near such a tree `x` some function `G`,
`C¹` on an open neighbourhood `V` of `x` made of points of nonzero length, is injective along the
tree slice, and its derivative on the direction of the length and the unstable frame is positive
exactly on the positive vectors of the kernel of the comparison map. -/
private theorem exists_orientingCoordinate_of_fst_ne_zero
    (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY') (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (ht : x.1 ≠ 0) :
    ∃ (G : ℝ × M → ℝ) (V : Set (ℝ × M)), IsOpen V ∧ x ∈ V ∧ (∀ z ∈ V, z.1 ≠ 0) ∧
      (∀ z ∈ V, ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) 1 G z) ∧
      InjOn G (V ∩ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) ∧
      ∀ z ∈ V ∩ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s,
        ∀ (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs z))
          (b : Basis (Fin 1) ℝ (LinearMap.ker
            (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs z).toLinearMap)),
          b.orientation =
              hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk z hC →
            0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) G z).comp
              ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)) (b 0) := by
  obtain ⟨Q, L, hxQ, hQ, hs, hL⟩ := h.exists_isSliceChart_line hf₀ hk hx ht
  have hC₀ := surjective_morseTreeComparison hφp hφq hφr hφs h hf₀ hx
  -- A positive vector `b₀ 0` of the kernel at `x`, and its image `τ` tangent to the tree slice.
  obtain ⟨b₀, hb₀⟩ := exists_basis_orientation_eq_morseTreeSliceOrientation o₀ o₁ o₂ o₃ hk hC₀
  have hτ := mem_span_mtangentConeAt_of_mem_ker hφp hφq hφr hφs h hf₀ hx ht (b₀ 0).property
  have hτ0 := prodMk_unstableFrame_ne_zero_of_mem hφp hf₀
    (((hX₀.mem_morseTreeSlice hX₁ hX₂ hX₃ hY hY').1 hx).elim (·.2.1) (·.2.1))
    fun h0 ↦ b₀.ne_zero 0 (Submodule.coe_eq_zero.1 h0)
  obtain ⟨ℓ, hinj, hpos, hG⟩ :=
    hs.exists_injOn_comp_mvfderiv_pos_prod one_ne_zero hQ hL hxQ ⟨hx, ht⟩ hτ hτ0
  obtain ⟨V, hV, hxV, hVS⟩ := mem_nhdsWithin.1
    (eventually_morseTreeSliceOrientation_eq_iff_mvfderiv_pos hφp hφq hφr hφs hf₀ o₀ o₁ o₂ o₃ hk hx
      ht hC₀ (hG x hxQ) b₀ hb₀ (by rw [mvfderiv_comp_prodMap_apply]; exact hpos))
  exact ⟨ℓ ∘ Q, V ∩ (Q.source ∩ {y | y.1 ≠ 0}),
    hV.inter (Q.open_source.inter (isOpen_ne_fun continuous_fst continuous_const)),
    ⟨hxV, hxQ, ht⟩, fun z hz ↦ hz.2.2, fun z hz ↦ hG z hz.2.1,
    fun y hy z hz ↦ hinj ⟨hy.1.2.1, hy.2, hy.1.2.2⟩ ⟨hz.1.2.1, hz.2, hz.1.2.2⟩,
    fun z hz hC b ↦ (hVS ⟨hz.1.1, hz.2⟩ hC b).1⟩

/-- **The signed length is an orienting coordinate at a tree of length zero.** Near such a tree `x`,
with `ε` its sign at fixed length, the function `(t, v) ↦ ε t` is injective along the tree slice,
and its derivative on the direction of the length and the unstable frame is positive on the positive
vectors of the kernel of the comparison map. -/
private theorem exists_mul_fst_orientingCoordinate_of_fst_eq_zero
    (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY') (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (ht : x.1 = 0) {G : ℝ × M → ℝ}
    (hG : G = fun y ↦
      (hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x : ℝ) * y.1) :
    ∃ V : Set (ℝ × M), IsOpen V ∧ x ∈ V ∧
      (∀ z ∈ V, ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) 1 G z) ∧
      InjOn G (V ∩ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) ∧
      ∀ z ∈ V ∩ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s,
        ∀ (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs z))
          (b : Basis (Fin 1) ℝ (LinearMap.ker
            (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs z).toLinearMap)),
          b.orientation =
              hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk z hC →
            0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) G z).comp
              ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)) (b 0) := by
  have hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s := by omega
  have hL := bijective_morseTreeComparison_comp_inr hφp hφq hφr hφs h hf₀ hind hx ht
  -- Near `x` the tree slice is an arc parametrized by the length.
  obtain ⟨U, hU, hxU, ε, -, γ, -, -, hγ⟩ :=
    h.exists_morseTreeSlice_inter_eq_image_of_fst_eq_zero hf₀ hind hx ht
  obtain ⟨V, hV, hxV, hVS⟩ := mem_nhdsWithin.1
    (eventually_morseTreeSliceOrientation_eq_iff_mul_fst_pos hφp hφq hφr hφs hf₀ o₀ o₁ o₂ o₃ hk hx
      hL)
  have hσ : (hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x : ℝ) ≠
      0 := by
    rcases morseTreeFixedLengthSign_eq_one_or_eq_neg_one_of_bijective (o₀ := o₀) (o₁ := o₁)
      (o₂ := o₂) (o₃ := o₃) (hk := hk) hL with h1 | h1 <;> simp [h1]
  set σ : ℝ := (hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x : ℝ)
  subst hG
  refine ⟨V ∩ U, hV.inter hU, ⟨hxV, hxU⟩, fun z _ ↦
    (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt.comp z contMDiffAt_fst, ?_,
    fun z hz hC b hb ↦ ?_⟩
  · intro y hy z hz hyz
    obtain ⟨t, -, rfl⟩ := hγ.subset ⟨hy.2, hy.1.2⟩
    obtain ⟨t', -, rfl⟩ := hγ.subset ⟨hz.2, hz.1.2⟩
    obtain rfl : t = t' := mul_left_cancel₀ hσ hyz
    rfl
  · rw [(mvfderiv_comp_prodMap_apply _ _ _ _).trans (mvfderiv_const_mul_fst_apply _ _ _)]
    exact (hVS ⟨hz.1.1, hz.2⟩ hC b).1 hb

/-- **Orienting coordinates on a one-dimensional tree slice, across trees of length zero.** For data
that are Morse–Smale for trees, with `f₀` Morse and `ind p = ind q + ind r + ind s`, orient the tree
slice from `p` to `q`, `r` and `s` at each of its trees by orientations `o₀`, `o₁`, `o₂` and `o₃` of
the unstable manifolds of `p`, `q`, `r` and `s`
(`TauCeti.IsAdaptedPseudoGradient.morseTreeSliceOrientation`). Then the whole tree slice is oriented
by local coordinates (`TauCeti.IsOrientingCoordinates`): the coordinate `G x` at a tree `x` is
defined on an open neighbourhood `U x` of `x`, `C¹` there, and increasing along the orientation, its
derivative on the direction of the length and the unstable frame being positive on the positive
vectors of the kernel of the comparison map. At a tree `x` of length zero, where trees of the two
shapes meet, the coordinate is `(t, v) ↦ ε t`, with `ε = ±1` the sign of `x` at fixed length
(`TauCeti.IsAdaptedPseudoGradient.morseTreeFixedLengthSign`). -/
theorem exists_isOrientingCoordinates (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s))) :
    ∃ (U : ↥(hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) →
        Set ↥(hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s))
      (G : ↥(hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) → ℝ × M → ℝ),
      IsOrientingCoordinates U (fun x z ↦ G x z) ∧
      (∀ x : ↥(hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s), (x : ℝ × M).1 = 0 → G x = fun y ↦
        (hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x : ℝ) * y.1) ∧
      ∀ x, ∀ z ∈ U x, ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) 1 (G x) z ∧
        ∀ b : Basis (Fin 1) ℝ (LinearMap.ker
            (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs z).toLinearMap),
          b.orientation = hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃
            hk z (surjective_morseTreeComparison hφp hφq hφr hφs h hf₀ z.property) →
          0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (G x) z).comp
            ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp (z : ℝ × M).2)) (b 0) := by
  set S := hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s
  set σ : ℝ × M → ℝ := fun x ↦
    (hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x : ℝ)
  -- The coordinate at each tree: `σ x • t` at length zero, and a linear form in a chart elsewhere.
  have hcoord (x : S) : ∃ (G : ℝ × M → ℝ) (V : Set (ℝ × M)), IsOpen V ∧ (x : ℝ × M) ∈ V ∧
      ((x : ℝ × M).1 ≠ 0 → ∀ z ∈ V, z.1 ≠ 0) ∧ ((x : ℝ × M).1 = 0 → G = fun y ↦ σ x * y.1) ∧
      (∀ z ∈ V, ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) 1 G z) ∧ InjOn G (V ∩ S) ∧
      ∀ z ∈ V ∩ S, ∀ (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs z))
        (b : Basis (Fin 1) ℝ (LinearMap.ker
          (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs z).toLinearMap)),
        b.orientation =
            hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk z hC →
          0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) G z).comp
            ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)) (b 0) := by
    by_cases ht : (x : ℝ × M).1 = 0
    · obtain ⟨V, hV, hxV, hd, hi, hp⟩ := exists_mul_fst_orientingCoordinate_of_fst_eq_zero
        hφp hφq hφr hφs h hf₀ o₀ o₁ o₂ o₃ hk x.property ht rfl
      exact ⟨_, V, hV, hxV, fun h0 ↦ absurd ht h0, fun _ ↦ rfl, hd, hi, hp⟩
    · obtain ⟨G, V, hV, hxV, h0, hd, hi, hp⟩ := exists_orientingCoordinate_of_fst_ne_zero
        hφp hφq hφr hφs h hf₀ o₀ o₁ o₂ o₃ hk x.property ht
      exact ⟨G, V, hV, hxV, fun _ ↦ h0, fun h1 ↦ absurd h1 ht, hd, hi, hp⟩
  choose G V hV hxV hV0 hG0 hd hi hp using hcoord
  refine ⟨fun x ↦ Subtype.val ⁻¹' V x, G, ⟨fun x ↦ (hV x).preimage continuous_subtypeVal, hxV,
    fun x z hz ↦ ((hd x z hz).continuousAt.comp continuous_subtypeVal.continuousAt)
      |>.continuousWithinAt,
    fun x y hy z hz hyz ↦ Subtype.ext (hi x ⟨hy, y.property⟩ ⟨hz, z.property⟩ hyz),
    fun x y z hz ↦ ?_⟩, hG0, fun x z hz ↦ ⟨hd x z hz, fun b hb ↦ hp x z ⟨hz, z.property⟩ _ b hb⟩⟩
  have hC := surjective_morseTreeComparison hφp hφq hφr hφs h hf₀ z.property
  obtain ⟨b, hb⟩ := exists_basis_orientation_eq_morseTreeSliceOrientation o₀ o₁ o₂ o₃ hk hC
  have hx := hp x z ⟨hz.1, z.property⟩ hC b hb
  have hy := hp y z ⟨hz.2, z.property⟩ hC b hb
  by_cases ht : (z : ℝ × M).1 = 0
  · -- Both coordinates are multiples of the length by nonzero reals of the same sign.
    have hGx := hG0 x (not_imp_comm.1 (fun h0 ↦ hV0 x h0 z hz.1) (not_not.2 ht))
    have hGy := hG0 y (not_imp_comm.1 (fun h0 ↦ hV0 y h0 z hz.2) (not_not.2 ht))
    rw [hGx, (mvfderiv_comp_prodMap_apply _ _ _ _).trans (mvfderiv_const_mul_fst_apply _ _ _)] at hx
    rw [hGy, (mvfderiv_comp_prodMap_apply _ _ _ _).trans (mvfderiv_const_mul_fst_apply _ _ _)] at hy
    -- Reals with positive products with a third one have products of the same sign with any real.
    have key {a b c : ℝ} (ha : 0 < a * c) (hb : 0 < b * c) (w : ℝ) : 0 < a * w ↔ 0 < b * w := by
      rcases mul_pos_iff.1 ha with ⟨ha, hc⟩ | ⟨ha, hc⟩
      · rw [mul_pos_iff_of_pos_left ha, mul_pos_iff_of_pos_left (pos_of_mul_pos_left hb hc.le)]
      · have hb := neg_of_mul_pos_left hb hc.le
        simp only [mul_pos_iff, ha, hb, ha.not_gt, hb.not_gt, true_and, false_and, false_or]
    exact Eventually.of_forall fun w ↦ by simpa only [hGx, hGy, ht, mul_zero] using key hx hy _
  · exact (eventually_nhds_subtype_iff S z (fun w ↦ G x z < G x w ↔ G y z < G y w)).2
      (eventually_lt_iff_lt_of_mvfderiv_pos hφp hφq hφr hφs h hf₀ hk z.property ht
        ((hd x z hz.1).mdifferentiableAt one_ne_zero) ((hd y z hz.2).mdifferentiableAt one_ne_zero)
        (b 0).property hx hy)

/-! ### Functions increasing along the orientation -/

/-- Functions `G z` on `ℝ × M`, one for each tree `z` of the one-dimensional tree slice from `p` to
`q`, `r` and `s`, are *increasing along its orientation* given by `o₀`, `o₁`, `o₂` and `o₃`
(`TauCeti.IsAdaptedPseudoGradient.morseTreeSliceOrientation`) when each `G z` is differentiable at
`z`, with a positive derivative there, on the direction of the length and the unstable frame, along
every positively oriented vector of the kernel of the comparison map. The orienting coordinates of
`IsMorseSmaleTree.exists_isOrientingCoordinates` are such functions
(`IsMorseSmaleTree.isIncreasingAlongOrientation_of_forall_mem`). -/
def IsIncreasingAlongOrientation (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (G : ℝ × M → ℝ × M → ℝ) : Prop :=
  ∀ z (hz : z ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s),
    MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) (G z) z ∧
      ∀ b : Basis (Fin 1) ℝ
          (LinearMap.ker (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs z).toLinearMap),
        b.orientation = hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃
          hk z (surjective_morseTreeComparison hφp hφq hφr hφs h hf₀ hz) →
        0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (G z) z).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)) (b 0)

section IsIncreasingAlongOrientation

variable {hφp hφq hφr hφs} {h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY'}
  {hf₀ : IsMorse 𝓘(ℝ, E) f₀}
  {o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p))}
  {o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q))}
  {o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r))}
  {o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s))}
  {hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
    (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s))}
  {G : ℝ × M → ℝ × M → ℝ}

/-- Functions are increasing along the orientation of the tree slice when they are differentiable
at each tree `z`, with a positive derivative there along the positive vectors of the kernel of the
comparison map. -/
theorem isIncreasingAlongOrientation_iff :
    h.IsIncreasingAlongOrientation hφp hφq hφr hφs hf₀ o₀ o₁ o₂ o₃ hk G ↔
      ∀ z (hz : z ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s),
        MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) (G z) z ∧
          ∀ b : Basis (Fin 1) ℝ (LinearMap.ker
              (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs z).toLinearMap),
            b.orientation = hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃
              hk z (surjective_morseTreeComparison hφp hφq hφr hφs h hf₀ hz) →
            0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (G z) z).comp
              ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)) (b 0) :=
  Iff.rfl

/-- Functions increasing along the orientation of the tree slice are differentiable at their base
points. -/
theorem IsIncreasingAlongOrientation.mdifferentiableAt
    (hG : h.IsIncreasingAlongOrientation hφp hφq hφr hφs hf₀ o₀ o₁ o₂ o₃ hk G) {z : ℝ × M}
    (hz : z ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) :
    MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) (G z) z :=
  (hG z hz).1

/-- A function increasing along the orientation of the tree slice has a positive derivative along
the positive vectors of the kernel of the comparison map. -/
theorem IsIncreasingAlongOrientation.mvfderiv_pos
    (hG : h.IsIncreasingAlongOrientation hφp hφq hφr hφs hf₀ o₀ o₁ o₂ o₃ hk G) {z : ℝ × M}
    (hz : z ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s)
    (b : Basis (Fin 1) ℝ
      (LinearMap.ker (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs z).toLinearMap))
    (hb : b.orientation =
      hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk z
        (surjective_morseTreeComparison hφp hφq hφr hφs h hf₀ hz)) :
    0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (G z) z).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)) (b 0) :=
  (hG z hz).2 b hb

/-- **Orienting coordinates increase along the orientation.** Let coordinates `g x`, one for each
tree `x` of the tree slice from `p` to `q`, `r` and `s`, be `C¹` on sets `U x ∋ x`, with positive
derivatives there along the positive vectors, as those of
`IsMorseSmaleTree.exists_isOrientingCoordinates` are. Then any functions `G z`, for trees `z`, equal
to the coordinate `g z` at `z`, are increasing along the orientation of the tree slice. -/
theorem isIncreasingAlongOrientation_of_forall_mem
    {U : ↥(hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) →
      Set ↥(hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s)}
    {g : ↥(hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) → ℝ × M → ℝ} (hU : ∀ x, x ∈ U x)
    (hg : ∀ x, ∀ z ∈ U x, ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) 1 (g x) z ∧
      ∀ b : Basis (Fin 1) ℝ (LinearMap.ker
          (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs z).toLinearMap),
        b.orientation = hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃
          hk z (surjective_morseTreeComparison hφp hφq hφr hφs h hf₀ z.property) →
        0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (g x) z).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp (z : ℝ × M).2)) (b 0))
    (hG : ∀ z (hz : z ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s), G z = g ⟨z, hz⟩) :
    h.IsIncreasingAlongOrientation hφp hφq hφr hφs hf₀ o₀ o₁ o₂ o₃ hk G := fun z hz ↦ by
  obtain ⟨hd, hpos⟩ := hg ⟨z, hz⟩ ⟨z, hz⟩ (hU _)
  rw [hG z hz]
  exact ⟨hd.mdifferentiableAt one_ne_zero, hpos⟩

end IsIncreasingAlongOrientation

end IsMorseSmaleTree

end IsAdaptedPseudoGradient

end TauCeti
