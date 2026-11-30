/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedAugmentation
import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.LeafExchange
import TauCeti.LinearAlgebra.DirectSum.Finsupp

/-!
# The augmentation is a unit for the Morse diagonal

Let `f₀`, `f₁` and `f₂` be Morse functions on a compact boundaryless manifold `M`, with
pseudo-gradients `X₀`, `X₁` and `X₂` adapted to them and orientation data `𝔬₀`, `𝔬₁` and `𝔬₂`
(`TauCeti.MorseOrientation`). The integral Morse diagonal
`Δ = TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalMap` counts, with signs, the points of the
Y-slices `W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`, the vertices of the Y-shaped flow lines. The
augmentation `ε = TauCeti.MorseOrientation.signedMorseAugmentation` adds up the coefficients of the
critical points of index `0`, each weighted by the sign `±1` of the orientation chosen there; for
the orientations of the empty basis it is the sum of the dual cochains of the minima. This file
shows that `ε` is a unit for `Δ` on each side, up to the signed pair map
`TauCeti.IsAdaptedPseudoGradient.signedPairMap`, which counts with signs the points of the
intersections `W^u_{X₀}(p) ∩ W^s_{X₂}(r)` between critical points of the same index.

**Signs.** At a critical point `q` of index `0`, the stable manifold of `q` is open and has no
normal directions. So at a point `y` of the Y-slice, the comparison map of the Y-flow line, which
sends the unstable directions at `p` to the normal directions of `W^s_{X₁}(q)` and of `W^s_{X₂}(r)`,
is the comparison map of the pair `(X₀, X₂)` followed by `w ↦ (0, w)`. The product orientation of
the two leaves is then the orientation at `r`, multiplied by the sign of the orientation at `q`
(`Orientation.reindex_prod_of_left_eq_zero`). Hence the sign of `y` as a Y-flow line is the
augmentation sign of `q` times its sign for the pair `(X₀, X₂)`
(`TauCeti.IsAdaptedPseudoGradient.morseYSign_of_morseIndex_eq_zero_left`), and symmetrically for a
second leaf of index `0` (`TauCeti.IsAdaptedPseudoGradient.morseYSign_of_morseIndex_eq_zero_right`).

**Counts.** Every point of `M` flows along `X₁` to a critical point of `f₁`, and the stable
manifolds of distinct critical points are disjoint. So if no point of the intersection
`W^u_{X₀}(p) ∩ W^s_{X₂}(r)`, for `ind p = ind r`, flows to a critical point of `f₁` of positive
index, that intersection is the disjoint union of the Y-slices `W^u_{X₀}(p) ∩ W^s_{X₁}(m) ∩
W^s_{X₂}(r)` over the critical points `m` of `f₁` of index `0`. If the triple `(X₀, X₁, X₂)` is
transverse, the dimension count `ind p - ind c - ind r < 0` makes the Y-slices at a critical point
`c` of positive index empty; this is not derived here.
Counting with signs,

`∑ₘ ε(m) Δ(p)_{m, r} = #_± (W^u_{X₀}(p) ∩ W^s_{X₂}(r))`

(`finsum_augmentationSign_mul_signedMorseDiagonalCoeff`), that is, `(ε ⊗ 1) ∘ Δ` is the signed pair
map of `(X₀, X₂)` (`lid_comp_rTensor_signedMorseAugmentation_comp_signedMorseDiagonalMap`), and
symmetrically `(1 ⊗ ε) ∘ Δ` is the signed pair map of `(X₀, X₁)`
(`rid_comp_lTensor_signedMorseAugmentation_comp_signedMorseDiagonalMap`), both in the namespace
`TauCeti.IsAdaptedPseudoGradient`.
When the root and the other leaf follow the same Morse–Smale pseudo-gradient with the same
orientation data, the signed pair map is the identity, so `ε` is a unit on the nose
(`IsMorseSmale.lid_comp_rTensor_signedMorseAugmentation_comp_signedMorseDiagonalMap_self` and
`IsMorseSmale.rid_comp_lTensor_signedMorseAugmentation_comp_signedMorseDiagonalMap_self`, in the
namespace `TauCeti.IsAdaptedPseudoGradient`).

**Modulo two.** Counting the points of the Y-slices instead of their signs, with no orientations,
shows that the mod-two augmentation `ε = TauCeti.morseAugmentation`, the sum of the coefficients
of the critical points of index `0`, is a unit for the mod-two Morse diagonal
`TauCeti.morseDiagonalMap` of the Y-slices when the root and the other leaf follow the same
Morse–Smale pseudo-gradient. Between critical points of the same index,
`W^u_{X₀}(p) ∩ W^s_{X₀}(r)` has an odd number of points exactly when `p = r`: modulo two, this
number is the signed count `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedPairCoeff_self`
for any choice of orientations. So `(ε ⊗ 1) ∘ Δ` and `(1 ⊗ ε) ∘ Δ` are the identity
(`IsMorseSmale.lid_comp_rTensor_morseAugmentation_comp_morseDiagonalMap_self` and
`IsMorseSmale.rid_comp_lTensor_morseAugmentation_comp_morseDiagonalMap_self`), and `ε` is a
two-sided unit for the mod-two Morse cup product `TauCeti.morseCupProduct`
(`IsMorseSmale.morseCupProduct_morseAugmentation_left_self` and
`IsMorseSmale.morseCupProduct_morseAugmentation_right_self`, all in the namespace
`TauCeti.IsAdaptedPseudoGradient`). This is the cochain-level input of the unit class of mod-two
Morse cohomology (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseCohomologyUnit`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseYSign_of_morseIndex_eq_zero_left`, `morseYSign_of_morseIndex_eq_zero_right`: the sign of a
  Y-flow line with a leaf at a critical point of index `0`.
* `finsum_augmentationSign_mul_signedMorseDiagonalCoeff`,
  `finsum_augmentationSign_mul_signedMorseDiagonalCoeff_right`: the augmentation of the diagonal
  coefficients is the signed pair count.
* `lid_comp_rTensor_signedMorseAugmentation_comp_signedMorseDiagonalMap`,
  `rid_comp_lTensor_signedMorseAugmentation_comp_signedMorseDiagonalMap`: the unit laws up to the
  signed pair maps.
* `IsMorseSmale.lid_comp_rTensor_signedMorseAugmentation_comp_signedMorseDiagonalMap_self`,
  `IsMorseSmale.rid_comp_lTensor_signedMorseAugmentation_comp_signedMorseDiagonalMap_self`: the
  unit laws on the nose.
* `IsMorseSmale.finsum_morseAugmentation_mul_morseDiagonalCoeff_self`,
  `IsMorseSmale.finsum_morseAugmentation_mul_morseDiagonalCoeff_self_right`: the augmentation of
  the mod-two diagonal coefficients when the root and the other leaf agree.
* `IsMorseSmale.lid_comp_rTensor_morseAugmentation_comp_morseDiagonalMap_self`,
  `IsMorseSmale.rid_comp_lTensor_morseAugmentation_comp_morseDiagonalMap_self`: the mod-two unit
  laws for the diagonal.
* `IsMorseSmale.morseCupProduct_morseAugmentation_left_self`,
  `IsMorseSmale.morseCupProduct_morseAugmentation_right_self`: the mod-two unit laws for the cup
  product.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  arXiv:1611.07916, §§1–5 (Y-flow lines and the Morse cup product, whose unit is the sum of the
  dual cochains of the minima).
* K. Fukaya, *Morse homotopy, A∞-category, and Floer homologies*, Proceedings of GARC Workshop on
  Geometry and Topology '93, Seoul National University, 1993 (products by counting flow trees for
  three Morse functions).
-/

public section

open Function Set
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ : M → ℝ} {X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-! ### The sign of a Y-flow line with a leaf of index `0` -/

section Sign

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {p q r : M}
  {φp : MorseChart E f₀ p} {φq : MorseChart E f₁ q} {φr : MorseChart E f₂ r}
  {o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p))}
  {o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q))}
  {o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r))}
  {hpqr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
    manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r}

/-- **The sign of a Y-flow line whose first leaf ends at a critical point of index `0`.** If
`ind q = 0`, the sign of a point `y` of the Y-slice from `p` to `q` and `r` is the sign of the
orientation `o₁` at `q`, relative to the empty basis, times the sign of `y` as a point of
`W^u_{X₀}(p) ∩ W^s_{X₂}(r)`. -/
theorem morseYSign_of_morseIndex_eq_zero_left (hq : manifoldMorseIndex 𝓘(ℝ, E) f₁ q = 0)
    (y : M) :
    hX₀.morseYSign hX₁ hX₂ φp φq φr o₀ o₁ o₂ hpqr y =
      (o₁.signBasis (Module.finBasisOfFinrankEq ℝ _ φq.finrank_negativeWeight_fun) : ℤ) *
        hX₀.pairSign hX₂ φp φr o₀ o₂ (by rw [hpqr, hq, zero_add]) y := by
  have hpr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₂ r := by
    rw [hpqr, hq, zero_add]
  have := Module.finrank_zero_iff.1 (φq.finrank_negativeWeight_fun.trans hq)
  have : Unique ({i // φq.weight i < 0} → ℝ) := uniqueOfSubsingleton 0
  -- With no normal directions at `q`, the leaf at `r` alone receives the unstable directions.
  let e : ({i // φr.weight i < 0} → ℝ) ≃ₗ[ℝ]
      ({i // φq.weight i < 0} → ℝ) × ({i // φr.weight i < 0} → ℝ) :=
    LinearEquiv.uniqueProd.symm
  have he : ∀ w, e w = (0, w) := fun _ ↦ Prod.ext (Subsingleton.elim _ _) (by simp [e])
  have h := Orientation.linearMapSign_map_map (o := o₀)
    (o' := Orientation.reindex ℝ _ (finCongr hpr.symm) o₂)
    (L := (hX₀.pairComparison hX₂ φp φr y).toLinearMap)
    (L' := (hX₀.morseYComparison hX₁ hX₂ φp φq φr y).toLinearMap) (LinearEquiv.refl ℝ _) e
    fun v ↦ Prod.ext (Subsingleton.elim _ _) (by simp [e])
  rw [Orientation.map_refl, Equiv.refl_apply] at h
  rw [morseYSign_def, Orientation.reindex_prod_of_left_eq_zero o₁ o₂
      φq.finrank_negativeWeight_fun φr.finrank_negativeWeight_fun hpqr.symm hpr.symm e he,
    Orientation.linearMapSign_units_smul_right (by
      rw [Fintype.card_fin, Module.finrank_prod, φq.finrank_negativeWeight_fun,
        φr.finrank_negativeWeight_fun, hpqr]), h, pairSign_def]

/-- **The sign of a Y-flow line whose second leaf ends at a critical point of index `0`.** If
`ind r = 0`, the sign of a point `y` of the Y-slice from `p` to `q` and `r` is the sign of the
orientation `o₂` at `r`, relative to the empty basis, times the sign of `y` as a point of
`W^u_{X₀}(p) ∩ W^s_{X₁}(q)`. -/
theorem morseYSign_of_morseIndex_eq_zero_right (hr : manifoldMorseIndex 𝓘(ℝ, E) f₂ r = 0)
    (y : M) :
    hX₀.morseYSign hX₁ hX₂ φp φq φr o₀ o₁ o₂ hpqr y =
      (o₂.signBasis (Module.finBasisOfFinrankEq ℝ _ φr.finrank_negativeWeight_fun) : ℤ) *
        hX₀.pairSign hX₁ φp φq o₀ o₁ (by rw [hpqr, hr, add_zero]) y := by
  have hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q := by
    rw [hpqr, hr, add_zero]
  have := Module.finrank_zero_iff.1 (φr.finrank_negativeWeight_fun.trans hr)
  have : Unique ({i // φr.weight i < 0} → ℝ) := uniqueOfSubsingleton 0
  -- With no normal directions at `r`, the leaf at `q` alone receives the unstable directions.
  let e : ({i // φq.weight i < 0} → ℝ) ≃ₗ[ℝ]
      ({i // φq.weight i < 0} → ℝ) × ({i // φr.weight i < 0} → ℝ) :=
    LinearEquiv.prodUnique.symm
  have he : ∀ v, e v = (v, 0) := fun _ ↦ Prod.ext (by simp [e]) (Subsingleton.elim _ _)
  have h := Orientation.linearMapSign_map_map (o := o₀)
    (o' := Orientation.reindex ℝ _ (finCongr hpq.symm) o₁)
    (L := (hX₀.pairComparison hX₁ φp φq y).toLinearMap)
    (L' := (hX₀.morseYComparison hX₁ hX₂ φp φq φr y).toLinearMap) (LinearEquiv.refl ℝ _) e
    fun v ↦ Prod.ext (by simp [e]) (Subsingleton.elim _ _)
  rw [Orientation.map_refl, Equiv.refl_apply] at h
  rw [morseYSign_def, Orientation.reindex_prod_of_right_eq_zero o₁ o₂
      φq.finrank_negativeWeight_fun φr.finrank_negativeWeight_fun hpqr.symm hpq.symm e he,
    Orientation.linearMapSign_units_smul_right (by
      rw [Fintype.card_fin, Module.finrank_prod, φq.finrank_negativeWeight_fun,
        φr.finrank_negativeWeight_fun, hpqr]), h, pairSign_def]

end Sign

/-! ### Splitting along the stable manifolds of the minima -/

/-- A finite set meeting no stable manifold of a critical point of positive index is the disjoint
union of its intersections with the stable manifolds of the critical points of index `0`, so a sum
over it splits along them. -/
private theorem finsum_mem_eq_finsum_mem_inter_stableSet {f : M → ℝ}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : IsAdaptedPseudoGradient f X)
    (hf : IsMorse 𝓘(ℝ, E) f) {P : Set M} (hP : P.Finite)
    (hempty : ∀ c : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f c ≠ 0 →
      P ∩ hX.flow.stableSet c = ∅) (F : M → ℤ) :
    ∑ᶠ y ∈ P, F y = ∑ᶠ m ∈ {m : criticalPoints 𝓘(ℝ, E) f | manifoldMorseIndex 𝓘(ℝ, E) f m = 0},
      ∑ᶠ y ∈ P ∩ hX.flow.stableSet m, F y := by
  have := hf.finite_criticalPoints.to_subtype
  have hP' : P = ⋃ m ∈ {m : criticalPoints 𝓘(ℝ, E) f | manifoldMorseIndex 𝓘(ℝ, E) f m = 0},
      P ∩ hX.flow.stableSet m := by
    refine Subset.antisymm (fun y hy ↦ ?_) (iUnion₂_subset fun _ _ ↦ inter_subset_left)
    -- The point `y` flows to a critical point, which must have index `0`.
    obtain ⟨c, hc, hyc⟩ := hX.exists_mem_stableSet y
    let c' : criticalPoints 𝓘(ℝ, E) f := ⟨c, mem_criticalPoints_iff_mfderiv_eq_zero.2 hc⟩
    by_cases h0 : manifoldMorseIndex 𝓘(ℝ, E) f c' = 0
    · exact mem_biUnion h0 ⟨hy, hyc⟩
    · exact absurd (hempty c' h0) (nonempty_of_mem (show y ∈ P ∩ hX.flow.stableSet c' from
        ⟨hy, hyc⟩)).ne_empty
  conv_lhs => rw [hP']
  exact finsum_mem_biUnion
    (fun m _ m' _ hmm' ↦ (Flow.disjoint_stableSet (Subtype.coe_injective.ne hmm')).mono
      inter_subset_right inter_subset_right)
    (toFinite _) fun _ _ ↦ hP.subset inter_subset_left

/-! ### The unit laws -/

section Unit

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {𝔬₀ : MorseOrientation f₀ X₀}
  {𝔬₁ : MorseOrientation f₁ X₁} {𝔬₂ : MorseOrientation f₂ X₂}

/-- **The augmentation of the diagonal coefficients at the first leaf is the signed pair count.**
Let `p` and `r` be critical points of `f₀` and `f₂`. Suppose that, when `ind p = ind r`, the
intersection `W^u_{X₀}(p) ∩ W^s_{X₂}(r)` is finite and the Y-slices from `p` to `c` and `r` are
empty at the critical points `c` of `f₁` of positive index. Then the coefficients of `m ⊗ r` in the
integral Morse diagonal of `p`, weighted by the augmentation signs of the critical points `m` of
`f₁`, add up to the signed count of `W^u_{X₀}(p) ∩ W^s_{X₂}(r)`. -/
theorem finsum_augmentationSign_mul_signedMorseDiagonalCoeff (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (p : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₂)
    (hfin : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₂ r →
      (hX₀.flow.unstableSet p ∩ hX₂.flow.stableSet r).Finite)
    (hempty : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₂ r →
      ∀ c : criticalPoints 𝓘(ℝ, E) f₁, manifoldMorseIndex 𝓘(ℝ, E) f₁ c ≠ 0 →
        hX₀.morseYSlice hX₁ hX₂ p c r = ∅) :
    ∑ᶠ m, 𝔬₁.augmentationSign m * hX₀.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p m r =
      hX₀.signedPairCoeff hX₂ 𝔬₀ 𝔬₂ p r := by
  -- Only the critical points of index `0` have a nonzero augmentation sign.
  have hsupp : support (fun m ↦ 𝔬₁.augmentationSign m *
      hX₀.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p m r) ⊆
      {m | manifoldMorseIndex 𝓘(ℝ, E) f₁ m = 0} := fun m hm ↦ by_contra fun h ↦
    hm (by simp only [𝔬₁.augmentationSign_of_morseIndex_ne_zero h, zero_mul])
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ _ _ fun m hm ↦
    iff_of_true (mem_univ m) (hsupp hm)]
  -- The Y-slice at `c` is the part of `W^u_{X₀}(p) ∩ W^s_{X₂}(r)` flowing along `X₁` to `c`.
  have hslice : ∀ c : M, hX₀.morseYSlice hX₁ hX₂ p c r =
      hX₀.flow.unstableSet p ∩ hX₂.flow.stableSet r ∩ hX₁.flow.stableSet c := fun c ↦
    Set.ext fun y ↦ by simp only [mem_morseYSlice, mem_inter_iff]; tauto
  by_cases hpr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₂ r
  · rw [signedPairCoeff_of_morseIndex_eq hpr, signedPairCount_def,
      finsum_mem_eq_finsum_mem_inter_stableSet hX₁ hf₁ (hfin hpr)
        (fun c hc ↦ by rw [← hempty hpr c hc, hslice])]
    refine finsum_mem_congr rfl fun m (hm : manifoldMorseIndex 𝓘(ℝ, E) f₁ m = 0) ↦ ?_
    have hpmr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
        manifoldMorseIndex 𝓘(ℝ, E) f₁ m + manifoldMorseIndex 𝓘(ℝ, E) f₂ r := by
      rw [hm, zero_add, hpr]
    -- Each Y-flow line with first leaf at `m` counts with the augmentation sign of `m` times its
    -- sign for the pair `(X₀, X₂)`, and the two augmentation signs cancel.
    rw [signedMorseDiagonalCoeff_eq_signedMorseYCount hpmr, signedMorseYCount_def,
      finsum_mem_congr rfl fun y _ ↦ morseYSign_of_morseIndex_eq_zero_left hm y,
      ← mul_finsum_mem, 𝔬₁.augmentationSign_of_morseIndex_eq_zero hm, hslice]
    simp [← mul_assoc]
  · rw [signedPairCoeff_eq_zero_of_morseIndex_ne hpr]
    refine finsum_mem_eq_zero_of_forall_eq_zero fun m (hm : _ = 0) ↦ ?_
    rw [signedMorseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne (by omega), mul_zero]

/-- **The augmentation of the diagonal coefficients at the second leaf is the signed pair count.**
Let `p` and `q` be critical points of `f₀` and `f₁`. Suppose that, when `ind p = ind q`, the
intersection `W^u_{X₀}(p) ∩ W^s_{X₁}(q)` is finite and the Y-slices from `p` to `q` and `c` are
empty at the critical points `c` of `f₂` of positive index. Then the coefficients of `q ⊗ m` in the
integral Morse diagonal of `p`, weighted by the augmentation signs of the critical points `m` of
`f₂`, add up to the signed count of `W^u_{X₀}(p) ∩ W^s_{X₁}(q)`. -/
theorem finsum_augmentationSign_mul_signedMorseDiagonalCoeff_right (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
    (hfin : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q →
      (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q).Finite)
    (hempty : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q →
      ∀ c : criticalPoints 𝓘(ℝ, E) f₂, manifoldMorseIndex 𝓘(ℝ, E) f₂ c ≠ 0 →
        hX₀.morseYSlice hX₁ hX₂ p q c = ∅) :
    ∑ᶠ m, 𝔬₂.augmentationSign m * hX₀.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q m =
      hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ p q := by
  -- Only the critical points of index `0` have a nonzero augmentation sign.
  have hsupp : support (fun m ↦ 𝔬₂.augmentationSign m *
      hX₀.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q m) ⊆
      {m | manifoldMorseIndex 𝓘(ℝ, E) f₂ m = 0} := fun m hm ↦ by_contra fun h ↦
    hm (by simp only [𝔬₂.augmentationSign_of_morseIndex_ne_zero h, zero_mul])
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ _ _ fun m hm ↦
    iff_of_true (mem_univ m) (hsupp hm)]
  -- The Y-slice at `c` is the part of `W^u_{X₀}(p) ∩ W^s_{X₁}(q)` flowing along `X₂` to `c`.
  have hslice : ∀ c : M, hX₀.morseYSlice hX₁ hX₂ p q c =
      hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q ∩ hX₂.flow.stableSet c := fun c ↦
    Set.ext fun y ↦ by simp only [mem_morseYSlice, mem_inter_iff]; tauto
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q
  · rw [signedPairCoeff_of_morseIndex_eq hpq, signedPairCount_def,
      finsum_mem_eq_finsum_mem_inter_stableSet hX₂ hf₂ (hfin hpq)
        (fun c hc ↦ by rw [← hempty hpq c hc, hslice])]
    refine finsum_mem_congr rfl fun m (hm : manifoldMorseIndex 𝓘(ℝ, E) f₂ m = 0) ↦ ?_
    have hpqm : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
        manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ m := by
      rw [hm, add_zero, hpq]
    -- Each Y-flow line with second leaf at `m` counts with the augmentation sign of `m` times its
    -- sign for the pair `(X₀, X₁)`, and the two augmentation signs cancel.
    rw [signedMorseDiagonalCoeff_eq_signedMorseYCount hpqm, signedMorseYCount_def,
      finsum_mem_congr rfl fun y _ ↦ morseYSign_of_morseIndex_eq_zero_right hm y,
      ← mul_finsum_mem, 𝔬₂.augmentationSign_of_morseIndex_eq_zero hm, hslice]
    simp [← mul_assoc]
  · rw [signedPairCoeff_eq_zero_of_morseIndex_ne hpq]
    refine finsum_mem_eq_zero_of_forall_eq_zero fun m (hm : _ = 0) ↦ ?_
    rw [signedMorseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne (by omega), mul_zero]

variable {R : Type*} [CommRing R]

/-- **The augmentation is a left unit for the integral Morse diagonal, up to the signed pair map.**
Suppose that, between critical points `p` of `f₀` and `r` of `f₂` with `ind p = ind r`, the
intersections `W^u_{X₀}(p) ∩ W^s_{X₂}(r)` are finite and the Y-slices from `p` to `c` and `r` are
empty at the critical points `c` of `f₁` of positive index. Then `(ε₁ ⊗ 1) ∘ Δ`, read in the
chains of `f₂`, is the signed pair map of `(X₀, X₂)`, with coefficients in any commutative ring. -/
theorem lid_comp_rTensor_signedMorseAugmentation_comp_signedMorseDiagonalMap
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hfin : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₂),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₂ r →
        (hX₀.flow.unstableSet p ∩ hX₂.flow.stableSet r).Finite)
    (hempty : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₂),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₂ r →
        ∀ c : criticalPoints 𝓘(ℝ, E) f₁, manifoldMorseIndex 𝓘(ℝ, E) f₁ c ≠ 0 →
          hX₀.morseYSlice hX₁ hX₂ p c r = ∅) :
    (TensorProduct.lid R (criticalPoints 𝓘(ℝ, E) f₂ →₀ R)).toLinearMap ∘ₗ
        (𝔬₁.signedMorseAugmentation R).rTensor _ ∘ₗ
          hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R =
      hX₀.signedPairMap hX₂ 𝔬₀ 𝔬₂ hf₂ R := by
  have := hf₁.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₁)
  refine Finsupp.lhom_ext fun p a ↦ Finsupp.ext fun r ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    finsuppTensorFinsupp'_lid_rTensor_apply,
    signedPairMap_single_apply,
    ← finsum_augmentationSign_mul_signedMorseDiagonalCoeff (𝔬₁ := 𝔬₁) hf₁ p r (hfin p r)
      (hempty p r),
    finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [finsuppTensorFinsupp'_signedMorseDiagonalMap_single_apply,
    MorseOrientation.signedMorseAugmentation_single, one_mul, Int.cast_mul]
  ring

/-- **The augmentation is a right unit for the integral Morse diagonal, up to the signed pair
map.** Suppose that, between critical points `p` of `f₀` and `q` of `f₁` with `ind p = ind q`, the
intersections `W^u_{X₀}(p) ∩ W^s_{X₁}(q)` are finite and the Y-slices from `p` to `q` and `c` are
empty at the critical points `c` of `f₂` of positive index. Then `(1 ⊗ ε₂) ∘ Δ`, read in the
chains of `f₁`, is the signed pair map of `(X₀, X₁)`, with coefficients in any commutative ring. -/
theorem rid_comp_lTensor_signedMorseAugmentation_comp_signedMorseDiagonalMap
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hfin : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q →
        (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q).Finite)
    (hempty : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q →
        ∀ c : criticalPoints 𝓘(ℝ, E) f₂, manifoldMorseIndex 𝓘(ℝ, E) f₂ c ≠ 0 →
          hX₀.morseYSlice hX₁ hX₂ p q c = ∅) :
    (TensorProduct.rid R (criticalPoints 𝓘(ℝ, E) f₁ →₀ R)).toLinearMap ∘ₗ
        (𝔬₂.signedMorseAugmentation R).lTensor _ ∘ₗ
          hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R =
      hX₀.signedPairMap hX₁ 𝔬₀ 𝔬₁ hf₁ R := by
  have := hf₂.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₂)
  refine Finsupp.lhom_ext fun p a ↦ Finsupp.ext fun q ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    finsuppTensorFinsupp'_rid_lTensor_apply,
    signedPairMap_single_apply,
    ← finsum_augmentationSign_mul_signedMorseDiagonalCoeff_right (𝔬₂ := 𝔬₂) hf₂ p q
      (hfin p q) (hempty p q),
    finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [finsuppTensorFinsupp'_signedMorseDiagonalMap_single_apply,
    MorseOrientation.signedMorseAugmentation_single, one_mul, Int.cast_mul]
  ring

/-- **The augmentation is a left unit on the nose** when the root and the second leaf follow the
same Morse–Smale pseudo-gradient `X₀` with the same orientation data: if the Y-slices from `p` to
`c` and `r`, for `ind p = ind r`, are empty at the critical points `c` of `f₁` of positive index,
then `(ε₁ ⊗ 1) ∘ Δ` is the identity of the chains of `f₀`. -/
theorem IsMorseSmale.lid_comp_rTensor_signedMorseAugmentation_comp_signedMorseDiagonalMap_self
    (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hempty : ∀ p r : criticalPoints 𝓘(ℝ, E) f₀,
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ r →
        ∀ c : criticalPoints 𝓘(ℝ, E) f₁, manifoldMorseIndex 𝓘(ℝ, E) f₁ c ≠ 0 →
          hX₀.morseYSlice hX₁ hX₀ p c r = ∅) :
    (TensorProduct.lid R (criticalPoints 𝓘(ℝ, E) f₀ →₀ R)).toLinearMap ∘ₗ
        (𝔬₁.signedMorseAugmentation R).rTensor _ ∘ₗ
          hX₀.signedMorseDiagonalMap hX₁ hX₀ 𝔬₀ 𝔬₁ 𝔬₀ hf₁ hf₀ R =
      LinearMap.id := by
  rw [lid_comp_rTensor_signedMorseAugmentation_comp_signedMorseDiagonalMap hf₁ hf₀
      (fun _ _ hpr ↦ ((isMorseSmalePair_self_iff hX₀).2 h₀).finite_unstableSet_inter_stableSet
        h₀ h₀ hf₀ hf₀ hpr.le) hempty,
    h₀.signedPairMap_self hf₀]

/-- **The augmentation is a right unit on the nose** when the root and the first leaf follow the
same Morse–Smale pseudo-gradient `X₀` with the same orientation data: if the Y-slices from `p` to
`q` and `c`, for `ind p = ind q`, are empty at the critical points `c` of `f₂` of positive index,
then `(1 ⊗ ε₂) ∘ Δ` is the identity of the chains of `f₀`. -/
theorem IsMorseSmale.rid_comp_lTensor_signedMorseAugmentation_comp_signedMorseDiagonalMap_self
    (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hempty : ∀ p q : criticalPoints 𝓘(ℝ, E) f₀,
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ q →
        ∀ c : criticalPoints 𝓘(ℝ, E) f₂, manifoldMorseIndex 𝓘(ℝ, E) f₂ c ≠ 0 →
          hX₀.morseYSlice hX₀ hX₂ p q c = ∅) :
    (TensorProduct.rid R (criticalPoints 𝓘(ℝ, E) f₀ →₀ R)).toLinearMap ∘ₗ
        (𝔬₂.signedMorseAugmentation R).lTensor _ ∘ₗ
          hX₀.signedMorseDiagonalMap hX₀ hX₂ 𝔬₀ 𝔬₀ 𝔬₂ hf₀ hf₂ R =
      LinearMap.id := by
  rw [rid_comp_lTensor_signedMorseAugmentation_comp_signedMorseDiagonalMap hf₀ hf₂
      (fun _ _ hpq ↦ ((isMorseSmalePair_self_iff hX₀).2 h₀).finite_unstableSet_inter_stableSet
        h₀ h₀ hf₀ hf₀ hpq.le) hempty,
    h₀.signedPairMap_self hf₀]

end Unit

/-! ### The mod-two unit laws -/

section ModTwo

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂}

open scoped Classical in
/-- **The augmentation of the mod-two diagonal coefficients at the first leaf**, when the root and
the second leaf follow the same Morse–Smale pseudo-gradient `X₀`. Let `p` and `r` be critical
points of `f₀`, and suppose that, when `ind p = ind r`, the Y-slices from `p` to `c` and `r` are
empty at the critical points `c` of `f₁` of positive index. Then the coefficients of `m ⊗ r` in the
mod-two Morse diagonal of `p`, over the critical points `m` of `f₁` of index `0`, add up to `1`
when `p = r` and to `0` otherwise. -/
theorem IsMorseSmale.finsum_morseAugmentation_mul_morseDiagonalCoeff_self
    (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (p r : criticalPoints 𝓘(ℝ, E) f₀)
    (hempty : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ r →
      ∀ c : criticalPoints 𝓘(ℝ, E) f₁, manifoldMorseIndex 𝓘(ℝ, E) f₁ c ≠ 0 →
        hX₀.morseYSlice hX₁ hX₀ p c r = ∅) :
    ∑ᶠ m, morseAugmentation f₁ (Finsupp.single m 1) *
        morseDiagonalCoeff f₀ f₁ f₀ (hX₀.morseYSlice hX₁ hX₀) p m r =
      if p = r then 1 else 0 := by
  have := hf₁.finite_criticalPoints.to_subtype
  by_cases hpr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ r
  swap
  · -- A term at a critical point `m` of index `0` would need `ind p = 0 + ind r`.
    have hne : p ≠ r := fun h ↦ hpr (by rw [h])
    simp only [hne, ↓reduceIte]
    refine finsum_eq_zero_of_forall_eq_zero fun m ↦ ?_
    rw [morseAugmentation_single]
    split_ifs with hm
    · rw [morseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne (by rwa [hm, zero_add]), mul_zero]
    · rw [zero_mul]
  -- The terms are the numbers of points of the pieces of `P = W^u(p) ∩ W^s(r)` on the stable
  -- manifolds of `X₁`; at a critical point of positive index the piece is an empty Y-slice.
  set P := hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet r with hP
  have hslice (m : criticalPoints 𝓘(ℝ, E) f₁) :
      hX₀.morseYSlice hX₁ hX₀ p m r = P ∩ hX₁.flow.stableSet m := by
    rw [morseYSlice_def, inter_right_comm]
  have hterm (m : criticalPoints 𝓘(ℝ, E) f₁) : morseAugmentation f₁ (Finsupp.single m 1) *
      morseDiagonalCoeff f₀ f₁ f₀ (hX₀.morseYSlice hX₁ hX₀) p m r =
        ((P ∩ hX₁.flow.stableSet m).ncard : ZMod 2) := by
    rw [morseAugmentation_single]
    split_ifs with hm
    · rw [one_mul, morseDiagonalCoeff_eq_ncard (by rw [hm, zero_add, hpr]), hslice]
    · rw [zero_mul, ← hslice, hempty hpr m hm, ncard_empty, Nat.cast_zero]
  -- Every point flows along `X₁` to a critical point, so these pieces cover `P`.
  have hcover : ⋃ m : criticalPoints 𝓘(ℝ, E) f₁, P ∩ hX₁.flow.stableSet m = P := by
    refine Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_left) fun y hy ↦ ?_
    obtain ⟨c, hc, hyc⟩ := hX₁.exists_mem_stableSet y
    exact mem_iUnion.2 ⟨⟨c, mem_criticalPoints_iff_mfderiv_eq_zero.2 hc⟩, hy, hyc⟩
  have hpair := (isMorseSmalePair_self_iff hX₀).2 h₀
  have hfin : P.Finite := hpair.finite_unstableSet_inter_stableSet h₀ h₀ hf₀ hf₀ hpr.le
  -- Modulo two, the number of points of `P` is its signed count for any orientations.
  obtain ⟨𝔬⟩ := hX₀.nonempty_morseOrientation
  rw [finsum_congr hterm, ← Nat.cast_finsum, ← ncard_iUnion_of_finite
      (fun _ ↦ hfin.subset inter_subset_left) fun m m' hmm' ↦
        (Flow.disjoint_stableSet (Subtype.coe_injective.ne hmm')).mono inter_subset_right
          inter_subset_right,
    hcover, hP, ← hpair.intCast_signedPairCoeff (𝔬₀ := 𝔬) (𝔬₁ := 𝔬) h₀ h₀ hf₀ hf₀ hpr,
    h₀.signedPairCoeff_self hf₀]
  split_ifs <;> simp

open scoped Classical in
/-- **The augmentation of the mod-two diagonal coefficients at the second leaf**, when the root and
the first leaf follow the same Morse–Smale pseudo-gradient `X₀`. Let `p` and `q` be critical
points of `f₀`, and suppose that, when `ind p = ind q`, the Y-slices from `p` to `q` and `c` are
empty at the critical points `c` of `f₂` of positive index. Then the coefficients of `q ⊗ m` in the
mod-two Morse diagonal of `p`, over the critical points `m` of `f₂` of index `0`, add up to `1`
when `p = q` and to `0` otherwise. -/
theorem IsMorseSmale.finsum_morseAugmentation_mul_morseDiagonalCoeff_self_right
    (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (p q : criticalPoints 𝓘(ℝ, E) f₀)
    (hempty : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ q →
      ∀ c : criticalPoints 𝓘(ℝ, E) f₂, manifoldMorseIndex 𝓘(ℝ, E) f₂ c ≠ 0 →
        hX₀.morseYSlice hX₀ hX₂ p q c = ∅) :
    ∑ᶠ m, morseAugmentation f₂ (Finsupp.single m 1) *
        morseDiagonalCoeff f₀ f₀ f₂ (hX₀.morseYSlice hX₀ hX₂) p q m =
      if p = q then 1 else 0 := by
  -- Exchanging the leaves reduces this to the first leaf.
  have hS : (fun p r q ↦ hX₀.morseYSlice hX₀ hX₂ p q r) = hX₀.morseYSlice hX₂ hX₀ :=
    funext₃ fun p r q ↦ (hX₀.morseYSlice_comm hX₀ hX₂ p q r).symm
  simp_rw [← morseDiagonalCoeff_swap (hX₀.morseYSlice hX₀ hX₂) p q, hS]
  exact h₀.finsum_morseAugmentation_mul_morseDiagonalCoeff_self hf₀ hf₂ p q fun hpq c hc ↦ by
    rw [morseYSlice_comm, hempty hpq c hc]

/-- **The augmentation is a left unit for the mod-two Morse diagonal** when the root and the second
leaf follow the same Morse–Smale pseudo-gradient `X₀`: if the Y-slices from `p` to `c` and `r`, for
`ind p = ind r`, are empty at the critical points `c` of `f₁` of positive index, then
`(ε₁ ⊗ 1) ∘ Δ` is the identity of the mod-two Morse chains of `f₀`. -/
theorem IsMorseSmale.lid_comp_rTensor_morseAugmentation_comp_morseDiagonalMap_self
    (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hempty : ∀ p r : criticalPoints 𝓘(ℝ, E) f₀,
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ r →
        ∀ c : criticalPoints 𝓘(ℝ, E) f₁, manifoldMorseIndex 𝓘(ℝ, E) f₁ c ≠ 0 →
          hX₀.morseYSlice hX₁ hX₀ p c r = ∅) :
    (TensorProduct.lid (ZMod 2) (criticalPoints 𝓘(ℝ, E) f₀ →₀ ZMod 2)).toLinearMap ∘ₗ
        (morseAugmentation f₁).rTensor _ ∘ₗ
          morseDiagonalMap f₀ hf₁ hf₀ (hX₀.morseYSlice hX₁ hX₀) =
      LinearMap.id := by
  classical
  have := hf₁.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₁)
  refine Finsupp.lhom_ext fun p a ↦ Finsupp.ext fun r ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    finsuppTensorFinsupp'_lid_rTensor_apply, LinearMap.id_apply]
  calc ∑ m, finsuppTensorFinsupp' (ZMod 2) _ _
          (morseDiagonalMap f₀ hf₁ hf₀ (hX₀.morseYSlice hX₁ hX₀) (Finsupp.single p a)) (m, r) *
        morseAugmentation f₁ (Finsupp.single m 1)
      _ = a * ∑ᶠ m, morseAugmentation f₁ (Finsupp.single m 1) *
          morseDiagonalCoeff f₀ f₁ f₀ (hX₀.morseYSlice hX₁ hX₀) p m r := by
        rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [finsuppTensorFinsupp'_morseDiagonalMap_single_apply]
        ring
      _ = Finsupp.single p a r := by
        rw [h₀.finsum_morseAugmentation_mul_morseDiagonalCoeff_self hf₀ hf₁ p r (hempty p r),
          Finsupp.single_apply]
        split_ifs <;> simp

/-- **The augmentation is a right unit for the mod-two Morse diagonal** when the root and the first
leaf follow the same Morse–Smale pseudo-gradient `X₀`: if the Y-slices from `p` to `q` and `c`, for
`ind p = ind q`, are empty at the critical points `c` of `f₂` of positive index, then
`(1 ⊗ ε₂) ∘ Δ` is the identity of the mod-two Morse chains of `f₀`. -/
theorem IsMorseSmale.rid_comp_lTensor_morseAugmentation_comp_morseDiagonalMap_self
    (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hempty : ∀ p q : criticalPoints 𝓘(ℝ, E) f₀,
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ q →
        ∀ c : criticalPoints 𝓘(ℝ, E) f₂, manifoldMorseIndex 𝓘(ℝ, E) f₂ c ≠ 0 →
          hX₀.morseYSlice hX₀ hX₂ p q c = ∅) :
    (TensorProduct.rid (ZMod 2) (criticalPoints 𝓘(ℝ, E) f₀ →₀ ZMod 2)).toLinearMap ∘ₗ
        (morseAugmentation f₂).lTensor _ ∘ₗ
          morseDiagonalMap f₀ hf₀ hf₂ (hX₀.morseYSlice hX₀ hX₂) =
      LinearMap.id := by
  classical
  have := hf₂.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₂)
  refine Finsupp.lhom_ext fun p a ↦ Finsupp.ext fun q ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    finsuppTensorFinsupp'_rid_lTensor_apply, LinearMap.id_apply]
  calc ∑ m, finsuppTensorFinsupp' (ZMod 2) _ _
          (morseDiagonalMap f₀ hf₀ hf₂ (hX₀.morseYSlice hX₀ hX₂) (Finsupp.single p a)) (q, m) *
        morseAugmentation f₂ (Finsupp.single m 1)
      _ = a * ∑ᶠ m, morseAugmentation f₂ (Finsupp.single m 1) *
          morseDiagonalCoeff f₀ f₀ f₂ (hX₀.morseYSlice hX₀ hX₂) p q m := by
        rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [finsuppTensorFinsupp'_morseDiagonalMap_single_apply]
        ring
      _ = Finsupp.single p a q := by
        rw [h₀.finsum_morseAugmentation_mul_morseDiagonalCoeff_self_right hf₀ hf₂ p q
            (hempty p q), Finsupp.single_apply]
        split_ifs <;> simp

/-- **The augmentation is a left unit for the mod-two Morse cup product** when the root and the
second leaf follow the same Morse–Smale pseudo-gradient `X₀`: under the hypothesis of
`IsMorseSmale.lid_comp_rTensor_morseAugmentation_comp_morseDiagonalMap_self`, `ε₁ ∪ b = b` for
every linear form `b` on the mod-two Morse chains of `f₀`. -/
theorem IsMorseSmale.morseCupProduct_morseAugmentation_left_self
    (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hempty : ∀ p r : criticalPoints 𝓘(ℝ, E) f₀,
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ r →
        ∀ c : criticalPoints 𝓘(ℝ, E) f₁, manifoldMorseIndex 𝓘(ℝ, E) f₁ c ≠ 0 →
          hX₀.morseYSlice hX₁ hX₀ p c r = ∅)
    (b : (criticalPoints 𝓘(ℝ, E) f₀ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    morseCupProduct f₀ hf₁ hf₀ (hX₀.morseYSlice hX₁ hX₀) (morseAugmentation f₁) b = b := by
  rw [morseCupProduct_apply, ← LinearMap.cupProduct_apply,
    LinearMap.cupProduct_apply_eq_comp_lid_comp_rTensor_comp,
    h₀.lid_comp_rTensor_morseAugmentation_comp_morseDiagonalMap_self hf₀ hf₁ hempty,
    LinearMap.comp_id]

/-- **The augmentation is a right unit for the mod-two Morse cup product** when the root and the
first leaf follow the same Morse–Smale pseudo-gradient `X₀`: under the hypothesis of
`IsMorseSmale.rid_comp_lTensor_morseAugmentation_comp_morseDiagonalMap_self`, `a ∪ ε₂ = a` for
every linear form `a` on the mod-two Morse chains of `f₀`. -/
theorem IsMorseSmale.morseCupProduct_morseAugmentation_right_self
    (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hempty : ∀ p q : criticalPoints 𝓘(ℝ, E) f₀,
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ q →
        ∀ c : criticalPoints 𝓘(ℝ, E) f₂, manifoldMorseIndex 𝓘(ℝ, E) f₂ c ≠ 0 →
          hX₀.morseYSlice hX₀ hX₂ p q c = ∅)
    (a : (criticalPoints 𝓘(ℝ, E) f₀ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    morseCupProduct f₀ hf₀ hf₂ (hX₀.morseYSlice hX₀ hX₂) a (morseAugmentation f₂) = a := by
  rw [morseCupProduct_apply, ← LinearMap.cupProduct_apply,
    LinearMap.cupProduct_apply_eq_comp_rid_comp_lTensor_comp,
    h₀.rid_comp_lTensor_morseAugmentation_comp_morseDiagonalMap_self hf₀ hf₂ hempty,
    LinearMap.comp_id]

end ModTwo

end IsAdaptedPseudoGradient

end TauCeti
