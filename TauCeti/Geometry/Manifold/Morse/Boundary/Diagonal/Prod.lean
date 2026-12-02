/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.SignedBroken
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Unit
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.ExtremeIndex
public import TauCeti.Geometry.Manifold.Morse.Boundary.Prod.Integral
import TauCeti.Algebra.BigOperators.Finprod

/-!
# The integral Morse diagonal of a product manifold

Let `M` and `N` be compact boundaryless manifolds. On `M`, let `f₀`, `f₁` and `f₂` be Morse
functions with pseudo-gradients `X₀`, `X₁` and `X₂` adapted to them and orientation data `𝔬₀`,
`𝔬₁` and `𝔬₂`; on `N`, likewise `g₀`, `g₁`, `g₂`, `Y₀`, `Y₁`, `Y₂` and `𝔬₀'`, `𝔬₁'`, `𝔬₂'`. On
`M × N` the separated sums `fᵢ ∘ Prod.fst + gᵢ ∘ Prod.snd` carry the product fields `(Xᵢ, Yᵢ)`
(`TauCeti.IsAdaptedPseudoGradient.prod`) and the product orientation data
(`TauCeti.MorseOrientation.prod`), which orient the unstable manifold of `(p₁, p₂)` by that of
`p₁` followed by that of `p₂`. This file computes the integral Morse diagonal of these data, which
counts with signs the Y-shaped flow lines of `M × N`, from those of `M` and of `N`.

**Y-slices.** The stable and unstable manifolds of a product field are the products of those of
the factors (`TauCeti.IsAdaptedPseudoGradient.stableSet_prod`), so the Y-slices of the product
are the products of the Y-slices
(`TauCeti.IsAdaptedPseudoGradient.morseYSlice_prod`):

`W^u(p₁, p₂) ∩ W^s(q₁, q₂) ∩ W^s(r₁, r₂)`
`  = (W^u(p₁) ∩ W^s(q₁) ∩ W^s(r₁)) × (W^u(p₂) ∩ W^s(q₂) ∩ W^s(r₂))`.

**Signs.** The unstable frames and the normal coordinates of the product are the products of
those of the factors (`TauCeti.Geometry.Manifold.Morse.Stable.Prod`), so at a point `(y₁, y₂)` of
a product Y-slice the comparison map of the product is the product of the comparison maps
`C₁ : V(p₁) → V(q₁) × V(r₁)` and `C₂ : V(p₂) → V(q₂) × V(r₂)` of the factors, followed by the
exchange of the middle factors `V(r₁) × V(q₂) → V(q₂) × V(r₁)` that brings the leaf coordinates of
the two factors together (`TauCeti.IsAdaptedPseudoGradient.morseYComparison_prod`). It is an
isomorphism exactly when `C₁` and `C₂` are
(`TauCeti.IsAdaptedPseudoGradient.bijective_morseYComparison_prod_iff`), and the exchange
multiplies the product orientation by `(-1) ^ (ind r₁ * ind q₂)`. So the sign of `(y₁, y₂)` is

`ε(y₁, y₂) = (-1) ^ (ind r₁ * ind q₂) ε(y₁) ε(y₂)`

(`TauCeti.IsAdaptedPseudoGradient.morseYSign_prod`), and the signed counts of the Y-slices and the
coefficients of the integral Morse diagonals satisfy the same formula
(`TauCeti.IsAdaptedPseudoGradient.signedMorseYCount_prod`,
`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalCoeff_prod`). When the indices of the factors
do not add up, `ind p₁ ≠ ind q₁ + ind r₁` while `ind (p₁, p₂) = ind (q₁, q₂) + ind (r₁, r₂)`, the
comparison map of one factor cannot be an isomorphism for reasons of dimension
(`TauCeti.IsAdaptedPseudoGradient.manifoldMorseIndex_eq_add_of_bijective_morseYComparison`), so the
coefficient of the product vanishes, as the formula says. No transversality is assumed: the
formulas hold for the counts of `TauCeti.IsAdaptedPseudoGradient.signedMorseYCount` as defined.

**The cup product of cross products.** The cross product `a × b` of linear forms on the Morse
chains of `f` and of `g` (`TauCeti.morseCrossProduct`) is the linear form `(p, q) ↦ a p * b q` on
the Morse chains of the separated sum, the cup product along the identification of these chains
with the tensor product of the chains of the factors (`TauCeti.morseChainProdEquiv`). The diagonal
formula says that the integral Morse cup product is multiplicative for cross products, with the
Koszul sign: if `b` has degree `l` and `c` has degree `k`, then

`(a × b) ∪ (c × d) = (-1) ^ (k * l) (a ∪ c) × (b ∪ d)`

(`TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_morseCrossProduct`). This reduces the
integral Morse cup products of cross products on a product manifold, such as the torus `S¹ × S¹`,
to the cup products of the factors. In particular, cup products of classes of one factor vanish
above its dimension
(`signedMorseCupProduct_morseCrossProduct_eq_zero_of_finrank_left_lt_add`).
The value of `a × b` on the cross product of chains `c ⊗ d` is `a c * b d`
(`TauCeti.morseCrossProduct_apply_symm_tmul`).

**The Leibniz rule.** The integral Morse cup product satisfies the graded Leibniz rule exactly
when the integral Morse diagonal is a chain map for the Koszul differential
`Δ ∘ ∂₀ = (∂₁ ⊗ 1 + ε₁ ⊗ ∂₂) ∘ Δ`
(`signedMorseCupProduct_comp_signedMorseBoundary_eq_iff_signedMorseDiagonalMap_comp_eq`). For
Morse–Smale pseudo-gradients, the boundaries of the product are the Koszul differentials of the
factors (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBoundaryCoeff_prod`), and with
the formula for the coefficients of the diagonal the defects of the chain-map identity of the
product (`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalDefect`) are

`D((p₁, p₂), (q₁, q₂), (r₁, r₂)) = (-1) ^ (ind r₁ * ind q₂) (D₁ Δ₂ + (-1) ^ ind p₁ Δ₁ D₂)`

(`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalDefect_prod`), for the coefficients `Δᵢ` and
the defects `Dᵢ` of the factors at the same critical points. Moving the boundary of one factor past
a leaf of the other produces the signs `(-1) ^ ind r₁` and `(-1) ^ ind q₂`, which recombine through
`ind p₁ = ind q₁ + ind r₁` on the support of `Δ₁`. So if the diagonals of the factors are chain maps
over a commutative ring, so is the diagonal of the product
(`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalMap_comp_signedMorseBoundary_prod`), and the
integral Morse cup product of the product data satisfies the Leibniz rule and descends to Morse
cohomology. On the two-torus this reduces the Leibniz rule to that of the circle.

**Classes pulled back from the factors.** A linear form `a` on the Morse chains of a function on
`M` pulls back to `M × N` as `a × ε`, with the augmentation `ε` of the other factor, and a linear
form `b` on `N` as `ε × b`. By the formula above and the unit laws of the augmentation up to the
signed pair maps `P` of each factor
(`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Unit`),

`(a × ε) ∪ (ε × b) = (a ∘ P) × (b ∘ P')` and `(ε × b) ∪ (a × ε) = (-1) ^ (k * l) (a ∘ P) × (b ∘ P')`

for `a` of degree `k` and `b` of degree `l`, each time with the signed pair maps from the root to
the leaf carrying the class
(`signedMorseCupProduct_morseCrossProduct_signedMorseAugmentation_fst_snd`,
`signedMorseCupProduct_morseCrossProduct_signedMorseAugmentation_snd_fst`). For Morse–Smale pairs
the signed pair maps preserve the fundamental chains of oriented `M` and `N`, so on the cross
product `[M] × [N]` of the fundamental chains of the factors, taken for the root, the first cup
product takes the value `a [M] * b [N]` and the second `(-1) ^ (k * l) a [M] * b [N]`: the two
orders differ by the Koszul sign `(-1) ^ (k * l)`. These are identities of cochains evaluated on
the chain `[M] × [N]`; on the two-torus they are evaluated in
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Torus`.

## Main definitions

* `TauCeti.morseCrossProduct`: the cross product of linear forms on Morse chains, with its value
  `TauCeti.morseCrossProduct_apply_symm_tmul` on cross products of chains.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseYSlice_prod`: the Y-slices of a product.
* `morseYComparison_prod`, `bijective_morseYComparison_prod_iff`: the comparison maps of a
  product.
* `morseYSign_prod`, `signedMorseYCount_prod`: the signs and signed counts of a product.
* `signedMorseDiagonalCoeff_prod`: the coefficients of the integral Morse diagonal of a product.
* `signedMorseDiagonalDefect_prod`: the defects of the chain-map identity of the diagonal of a
  product.
* `signedMorseDiagonalMap_comp_signedMorseBoundary_prod`: the diagonal of a product is a chain map
  when those of the factors are.
* `signedMorseCupProduct_morseCrossProduct`: the cup product of cross products.
* `signedMorseCupProduct_morseCrossProduct_eq_zero_of_finrank_left_lt_add`,
  `signedMorseCupProduct_morseCrossProduct_eq_zero_of_finrank_right_lt_add`: cup products of
  classes of one factor vanish above its dimension.
* `signedMorseCupProduct_morseCrossProduct_signedMorseAugmentation_fst_snd`,
  `signedMorseCupProduct_morseCrossProduct_signedMorseAugmentation_snd_fst`: the cup products of
  classes pulled back from the two factors, in either order.
* `signedMorseCupProduct_signedMorseAugmentation_fst_snd_signedMorseFundamentalChain`,
  `signedMorseCupProduct_signedMorseAugmentation_snd_fst_signedMorseFundamentalChain`: their
  values on the cross product of the fundamental chains.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3, Exercise 2 (the Morse complex of a product).
* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  arXiv:1611.07916, §§1–5 and Appendix A (Y-flow lines and their orientations).
-/

public section

open Function Set
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N]
  [ChartedSpace E' N]

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

/-! ### The cross product of Morse cochains -/

section CrossProduct

variable (f : M → ℝ) (g : N → ℝ) (R : Type*) [CommSemiring R]
  (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f) (hg : MDifferentiable 𝓘(ℝ, E') 𝓘(ℝ) g)

/-- **The cross product of Morse cochains.** The cross product `a × b` of a linear form `a` on the
Morse chains of `f` and a linear form `b` on those of `g` is the linear form on the Morse chains of
the separated sum `f ∘ Prod.fst + g ∘ Prod.snd` whose value at the critical point `(p, q)` is
`a p * b q` (`TauCeti.morseCrossProduct_apply_single`). It is the cup product
`LinearMap.cupProduct` along the identification `TauCeti.morseChainProdEquiv` of these chains with
the tensor product of the chains of `f` and of `g`. -/
noncomputable def morseCrossProduct :
    ((criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R) →ₗ[R]
      ((criticalPoints 𝓘(ℝ, E') g →₀ R) →ₗ[R] R) →ₗ[R]
        ((criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) →₀ R) →ₗ[R] R) :=
  (morseChainProdEquiv f g R hf hg).toLinearMap.cupProduct

variable {f g R hf hg}

/-- **The cross product on a critical point.** The value of `a × b` at the critical point `(p, q)`
of the separated sum is `a p * b q`. -/
@[simp]
theorem morseCrossProduct_apply_single (a : (criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R)
    (b : (criticalPoints 𝓘(ℝ, E') g →₀ R) →ₗ[R] R) (p : criticalPoints 𝓘(ℝ, E) f)
    (q : criticalPoints 𝓘(ℝ, E') g) :
    morseCrossProduct f g R hf hg a b
        (Finsupp.single ((criticalPointsCompFstAddCompSndEquiv f g hf hg).symm (p, q)) 1) =
      a (Finsupp.single p 1) * b (Finsupp.single q 1) := by
  rw [morseCrossProduct, LinearMap.cupProduct_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, morseChainProdEquiv_single, TensorProduct.map_tmul,
    LinearMap.mul'_apply]

/-- **The cross product on a cross product of chains.** The value of `a × b` on the chain of the
separated sum corresponding to `c ⊗ d` under `TauCeti.morseChainProdEquiv` is `a c * b d`. -/
@[simp]
theorem morseCrossProduct_apply_symm_tmul (a : (criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R)
    (b : (criticalPoints 𝓘(ℝ, E') g →₀ R) →ₗ[R] R) (c : criticalPoints 𝓘(ℝ, E) f →₀ R)
    (d : criticalPoints 𝓘(ℝ, E') g →₀ R) :
    morseCrossProduct f g R hf hg a b ((morseChainProdEquiv f g R hf hg).symm (c ⊗ₜ d)) =
      a c * b d := by
  simp [morseCrossProduct, LinearMap.cupProduct_apply]

end CrossProduct

namespace IsAdaptedPseudoGradient

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ E'] [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]
  {f₀ f₁ f₂ : M → ℝ} {g₀ g₁ g₂ : N → ℝ} {X₀ X₁ X₂ : (z : M) → TangentSpace 𝓘(ℝ, E) z}
  {Y₀ Y₁ Y₂ : (z : N) → TangentSpace 𝓘(ℝ, E') z} {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {hX₂ : IsAdaptedPseudoGradient f₂ X₂}
  {hY₀ : IsAdaptedPseudoGradient g₀ Y₀} {hY₁ : IsAdaptedPseudoGradient g₁ Y₁}
  {hY₂ : IsAdaptedPseudoGradient g₂ Y₂}

/-! ### Y-slices -/

/-- **The Y-slices of a product are the products of the Y-slices.** -/
@[simp]
theorem morseYSlice_prod (a b c : M × N) :
    (hX₀.prod hY₀).morseYSlice (hX₁.prod hY₁) (hX₂.prod hY₂) a b c =
      hX₀.morseYSlice hX₁ hX₂ a.1 b.1 c.1 ×ˢ hY₀.morseYSlice hY₁ hY₂ a.2 b.2 c.2 := by
  ext ⟨y₁, y₂⟩
  -- The product fields have their tangent spaces for the product model, so `rw` cannot rewrite
  -- the Y-slice of the product itself; its membership is unfolded first.
  refine ((hX₀.prod hY₀).mem_morseYSlice (hX₁.prod hY₁) (hX₂.prod hY₂)).trans ?_
  rw [hX₀.unstableSet_prod hY₀, hX₁.stableSet_prod hY₁, hX₂.stableSet_prod hY₂]
  simp only [mem_prod, mem_morseYSlice]
  tauto

/-! ### Orientations of products of comparison maps -/

section Orientation

variable {p₁ q₁ r₁ : M} {p₂ q₂ r₂ : N} {φp : MorseChart E f₀ p₁} {φq : MorseChart E f₁ q₁}
  {φr : MorseChart E f₂ r₁} {ψp : MorseChart E' g₀ p₂} {ψq : MorseChart E' g₁ q₂}
  {ψr : MorseChart E' g₂ r₂}
  {op₁ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p₁))}
  {oq₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q₁))}
  {or₁ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁))}
  {op₂ : Orientation ℝ ({i // ψp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E') g₀ p₂))}
  {oq₂ : Orientation ℝ ({i // ψq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂))}
  {or₂ : Orientation ℝ ({i // ψr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E') g₂ r₂))}

omit [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N] in
/-- If `L₁ : V(p₁) ≃ V(q₁) × V(r₁)` carries `op₁` to `u₁` times the product orientation
`oq₁ × or₁`, and `L₂ : V(p₂) ≃ V(q₂) × V(r₂)` carries `op₂` to `u₂` times `oq₂ × or₂`, then the
product of `L₁` and `L₂`, followed by the exchange of the middle factors `V(r₁)` and `V(q₂)` and
read in the coordinates of negative weight of the product charts, carries the product orientation
of `op₁` and `op₂` to `(-1) ^ (ind r₁ * ind q₂) u₁ u₂` times the product of the product
orientations at the leaves. -/
private theorem map_prodOrientation_of_map_eq
    (L₁ : ({i // φp.weight i < 0} → ℝ) ≃ₗ[ℝ]
      ({i // φq.weight i < 0} → ℝ) × ({i // φr.weight i < 0} → ℝ))
    (L₂ : ({i // ψp.weight i < 0} → ℝ) ≃ₗ[ℝ]
      ({i // ψq.weight i < 0} → ℝ) × ({i // ψr.weight i < 0} → ℝ)) {u₁ u₂ : ℤˣ}
    (h₁ : manifoldMorseIndex 𝓘(ℝ, E) f₀ p₁ =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q₁ + manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁)
    (h₂ : manifoldMorseIndex 𝓘(ℝ, E') g₀ p₂ =
      manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂ + manifoldMorseIndex 𝓘(ℝ, E') g₂ r₂)
    (hPQR : manifoldMorseIndex 𝓘(ℝ, E × E') (f₀ ∘ Prod.fst + g₀ ∘ Prod.snd) (p₁, p₂) =
      manifoldMorseIndex 𝓘(ℝ, E × E') (f₁ ∘ Prod.fst + g₁ ∘ Prod.snd) (q₁, q₂) +
        manifoldMorseIndex 𝓘(ℝ, E × E') (f₂ ∘ Prod.fst + g₂ ∘ Prod.snd) (r₁, r₂))
    (hmap₁ : Orientation.map _ L₁ op₁ = Units.map (Int.castRingHom ℝ).toMonoidHom u₁ •
      Orientation.reindex ℝ _ (finCongr h₁.symm)
        (oq₁.prod or₁ φq.finrank_negativeWeight_fun φr.finrank_negativeWeight_fun))
    (hmap₂ : Orientation.map _ L₂ op₂ = Units.map (Int.castRingHom ℝ).toMonoidHom u₂ •
      Orientation.reindex ℝ _ (finCongr h₂.symm)
        (oq₂.prod or₂ ψq.finrank_negativeWeight_fun ψr.finrank_negativeWeight_fun)) :
    Orientation.map _ ((φp.prodNegativeEquiv ψp).trans ((L₁.prodCongr L₂).trans
      ((LinearEquiv.prodProdProdComm ℝ _ _ _ _).trans
        ((φq.prodNegativeEquiv ψq).symm.prodCongr (φr.prodNegativeEquiv ψr).symm))))
        (φp.prodOrientation ψp op₁ op₂) =
      Units.map (Int.castRingHom ℝ).toMonoidHom
          ((-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁ * manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂) * u₁ *
            u₂) •
        Orientation.reindex ℝ _ (finCongr hPQR.symm)
          ((φq.prodOrientation ψq oq₁ oq₂).prod (φr.prodOrientation ψr or₁ or₂)
            (φq.prod ψq).finrank_negativeWeight_fun (φr.prod ψr).finrank_negativeWeight_fun) := by
  -- Along the factors `L₁` and `L₂` of `LP`, the comparison maps scale the orientations by `u₁`
  -- and `u₂`.
  simp only [Orientation.map_trans, MorseChart.map_prodNegativeEquiv_prodOrientation,
    Orientation.map_reindex, Orientation.map_prod, hmap₁, hmap₂,
    Orientation.prod_units_smul_left, Orientation.prod_units_smul_right,
    Orientation.reindex_units_smul, Orientation.map_units_smul]
  have hu : Units.map (Int.castRingHom ℝ).toMonoidHom
      ((-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁ * manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂) * u₁ * u₂) =
      Units.map (Int.castRingHom ℝ).toMonoidHom u₂ * (Units.map (Int.castRingHom ℝ).toMonoidHom u₁ *
        Units.map (Int.castRingHom ℝ).toMonoidHom
          ((-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁ * manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂))) := by
    rw [map_mul, map_mul]
    ac_rfl
  rw [hu, mul_smul, mul_smul]
  congr 2
  -- The Koszul sign: exchanging the `ind r₁` directions at `r₁` with the `ind q₂` directions at
  -- `q₂` multiplies the orientation by `(-1) ^ (ind r₁ * ind q₂)`
  -- (`Orientation.map_prodProdProdComm_prod`).
  have hk : Units.map (Int.castRingHom ℝ).toMonoidHom
      ((-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁ * manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂)) =
      (-1 : ℝˣ) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁ * manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂) := by
    ext
    simp
  -- The product orientations at the leaves, read back through the coordinates of the factors.
  rw [← (Orientation.map _ (φq.prodNegativeEquiv ψq)).symm_apply_apply
      (φq.prodOrientation ψq oq₁ oq₂),
    ← (Orientation.map _ (φr.prodNegativeEquiv ψr)).symm_apply_apply
      (φr.prodOrientation ψr or₁ or₂)]
  simp only [hk, Orientation.map_symm, MorseChart.map_prodNegativeEquiv_prodOrientation,
    Orientation.map_prodProdProdComm_prod,
    Orientation.map_prod, Orientation.map_reindex, Orientation.prod_reindex_finCongr_left,
    Orientation.prod_reindex_finCongr_right, Orientation.reindex_finCongr_reindex_finCongr,
    Orientation.map_units_smul, Orientation.reindex_units_smul]

end Orientation

/-! ### Comparison maps -/

section Comparison

variable {p₁ q₁ r₁ : M} {p₂ q₂ r₂ : N} {φp : MorseChart E f₀ p₁} {φq : MorseChart E f₁ q₁}
  {φr : MorseChart E f₂ r₁} {ψp : MorseChart E' g₀ p₂} {ψq : MorseChart E' g₁ q₂}
  {ψr : MorseChart E' g₂ r₂}
  (hφp : ∀ z ∈ φp.toChart.source, φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart z (X₀ z)) =
    fun i ↦ -(φp.weight i * φp.coord (φp.toChart z) i))
  (hφq : ∀ z ∈ φq.toChart.source, φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart z (X₁ z)) =
    fun i ↦ -(φq.weight i * φq.coord (φq.toChart z) i))
  (hφr : ∀ z ∈ φr.toChart.source, φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart z (X₂ z)) =
    fun i ↦ -(φr.weight i * φr.coord (φr.toChart z) i))
  (hψp : ∀ z ∈ ψp.toChart.source, ψp.coord (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') ψp.toChart z (Y₀ z)) =
    fun i ↦ -(ψp.weight i * ψp.coord (ψp.toChart z) i))
  (hψq : ∀ z ∈ ψq.toChart.source, ψq.coord (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') ψq.toChart z (Y₁ z)) =
    fun i ↦ -(ψq.weight i * ψq.coord (ψq.toChart z) i))
  (hψr : ∀ z ∈ ψr.toChart.source, ψr.coord (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') ψr.toChart z (Y₂ z)) =
    fun i ↦ -(ψr.weight i * ψr.coord (ψr.toChart z) i))
include hφp hφq hφr hψp hψq hψr

/-- **The comparison map of a product.** At a point `(y₁, y₂)` of a product of Y-slices, the
comparison map of the product charts sends the pair `(a, b)` of coordinates of negative weight to
the pair of leaf coordinates whose first component gathers the first leaf components of the
comparisons of `a` along `M` and of `b` along `N`, and whose second component gathers their
second leaf components. -/
theorem morseYComparison_prod (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hg₀ : IsMorse 𝓘(ℝ, E') g₀) {y₁ : M}
    {y₂ : N} (hy₁ : y₁ ∈ hX₀.morseYSlice hX₁ hX₂ p₁ q₁ r₁)
    (hy₂ : y₂ ∈ hY₀.morseYSlice hY₁ hY₂ p₂ q₂ r₂) (a : {i // φp.weight i < 0} → ℝ)
    (b : {j // ψp.weight j < 0} → ℝ) :
    (hX₀.prod hY₀).morseYComparison (hX₁.prod hY₁) (hX₂.prod hY₂) (φp.prod ψp) (φq.prod ψq)
        (φr.prod ψr) (y₁, y₂) ((φp.prodNegativeEquiv ψp).symm (a, b)) =
      ((φq.prodNegativeEquiv ψq).symm ((hX₀.morseYComparison hX₁ hX₂ φp φq φr y₁ a).1,
          (hY₀.morseYComparison hY₁ hY₂ ψp ψq ψr y₂ b).1),
        (φr.prodNegativeEquiv ψr).symm ((hX₀.morseYComparison hX₁ hX₂ φp φq φr y₁ a).2,
          (hY₀.morseYComparison hY₁ hY₂ ψp ψq ψr y₂ b).2)) := by
  obtain ⟨hp₁, hq₁, hr₁⟩ := (hX₀.mem_morseYSlice hX₁ hX₂).1 hy₁
  obtain ⟨hp₂, hq₂, hr₂⟩ := (hY₀.mem_morseYSlice hY₁ hY₂).1 hy₂
  have hF := unstableFrame_prod_prodNegativeEquiv_symm (hX := hX₀) (hY := hY₀) hφp hψp hf₀ hg₀
    hp₁ hp₂ a b
  have hC := (hX₀.prod hY₀).morseYComparison_apply (hX₁.prod hY₁) (hX₂.prod hY₂) (φp.prod ψp)
    (φq.prod ψq) (φr.prod ψr) (y₁, y₂) ((φp.prodNegativeEquiv ψp).symm (a, b))
  -- The product fields have their tangent spaces for the product model, so `rw` cannot rewrite
  -- inside terms involving them; `congrArg` and `Eq.trans` transport the formulas.
  refine hC.trans (Prod.ext ?_ ?_)
  · refine (φq.prodNegativeEquiv ψq).injective ?_
    refine (congrArg (fun v ↦ φq.prodNegativeEquiv ψq
      ((hX₁.prod hY₁).stableNormal (φq.prod ψq) (y₁, y₂) v)) hF).trans ?_
    rw [prodNegativeEquiv_stableNormal_prod hφq hψq hq₁ hq₂, LinearEquiv.apply_symm_apply,
      morseYComparison_apply, morseYComparison_apply]
  · refine (φr.prodNegativeEquiv ψr).injective ?_
    refine (congrArg (fun v ↦ φr.prodNegativeEquiv ψr
      ((hX₂.prod hY₂).stableNormal (φr.prod ψr) (y₁, y₂) v)) hF).trans ?_
    rw [prodNegativeEquiv_stableNormal_prod hφr hψr hr₁ hr₂, LinearEquiv.apply_symm_apply,
      morseYComparison_apply, morseYComparison_apply]

/-- **The comparison map of a product is an isomorphism exactly when those of the factors are.** -/
theorem bijective_morseYComparison_prod_iff (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hg₀ : IsMorse 𝓘(ℝ, E') g₀) {y₁ : M} {y₂ : N} (hy₁ : y₁ ∈ hX₀.morseYSlice hX₁ hX₂ p₁ q₁ r₁)
    (hy₂ : y₂ ∈ hY₀.morseYSlice hY₁ hY₂ p₂ q₂ r₂) :
    Bijective ((hX₀.prod hY₀).morseYComparison (hX₁.prod hY₁) (hX₂.prod hY₂) (φp.prod ψp)
        (φq.prod ψq) (φr.prod ψr) (y₁, y₂)) ↔
      Bijective (hX₀.morseYComparison hX₁ hX₂ φp φq φr y₁) ∧
        Bijective (hY₀.morseYComparison hY₁ hY₂ ψp ψq ψr y₂) := by
  set e := (LinearEquiv.prodProdProdComm ℝ _ _ _ _).trans
    ((φq.prodNegativeEquiv ψq).symm.prodCongr (φr.prodNegativeEquiv ψr).symm)
  have h : ⇑((hX₀.prod hY₀).morseYComparison (hX₁.prod hY₁) (hX₂.prod hY₂) (φp.prod ψp)
      (φq.prod ψq) (φr.prod ψr) (y₁, y₂)) =
      e ∘ Prod.map (hX₀.morseYComparison hX₁ hX₂ φp φq φr y₁)
        (hY₀.morseYComparison hY₁ hY₂ ψp ψq ψr y₂) ∘ φp.prodNegativeEquiv ψp := by
    funext v
    obtain ⟨⟨a, b⟩, rfl⟩ := (φp.prodNegativeEquiv ψp).symm.surjective v
    rw [morseYComparison_prod hφp hφq hφr hψp hψq hψr hf₀ hg₀ hy₁ hy₂ a b]
    simp [e]
  rw [h, e.bijective.of_comp_iff', Bijective.of_comp_iff _ (φp.prodNegativeEquiv ψp).bijective,
    Prod.map_bijective]

/-- **The signs of a product.** At a point `(y₁, y₂)` of a product of Y-slices, for the product
orientations at the root and at the two leaves, the sign is the product of the signs of `y₁` and of
`y₂` with the Koszul sign `(-1) ^ (ind r₁ * ind q₂)`: the comparison map of the product is the
product of the comparison maps of the factors, followed by the exchange of the coordinates of
negative weight at `r₁` with those at `q₂`. -/
theorem morseYSign_prod (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hg₀ : IsMorse 𝓘(ℝ, E') g₀) {y₁ : M}
    {y₂ : N} (hy₁ : y₁ ∈ hX₀.morseYSlice hX₁ hX₂ p₁ q₁ r₁)
    (hy₂ : y₂ ∈ hY₀.morseYSlice hY₁ hY₂ p₂ q₂ r₂)
    {op₁ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p₁))}
    {oq₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q₁))}
    {or₁ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁))}
    {op₂ : Orientation ℝ ({i // ψp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E') g₀ p₂))}
    {oq₂ : Orientation ℝ ({i // ψq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂))}
    {or₂ : Orientation ℝ ({i // ψr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E') g₂ r₂))}
    (h₁ : manifoldMorseIndex 𝓘(ℝ, E) f₀ p₁ =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q₁ + manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁)
    (h₂ : manifoldMorseIndex 𝓘(ℝ, E') g₀ p₂ =
      manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂ + manifoldMorseIndex 𝓘(ℝ, E') g₂ r₂)
    (hPQR : manifoldMorseIndex 𝓘(ℝ, E × E') (f₀ ∘ Prod.fst + g₀ ∘ Prod.snd) (p₁, p₂) =
      manifoldMorseIndex 𝓘(ℝ, E × E') (f₁ ∘ Prod.fst + g₁ ∘ Prod.snd) (q₁, q₂) +
        manifoldMorseIndex 𝓘(ℝ, E × E') (f₂ ∘ Prod.fst + g₂ ∘ Prod.snd) (r₁, r₂)) :
    (hX₀.prod hY₀).morseYSign (hX₁.prod hY₁) (hX₂.prod hY₂) (φp.prod ψp) (φq.prod ψq)
        (φr.prod ψr) (φp.prodOrientation ψp op₁ op₂) (φq.prodOrientation ψq oq₁ oq₂)
        (φr.prodOrientation ψr or₁ or₂) hPQR (y₁, y₂) =
      (-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁ * manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂) *
        hX₀.morseYSign hX₁ hX₂ φp φq φr op₁ oq₁ or₁ h₁ y₁ *
          hY₀.morseYSign hY₁ hY₂ ψp ψq ψr op₂ oq₂ or₂ h₂ y₂ := by
  by_cases hC : Bijective (hX₀.morseYComparison hX₁ hX₂ φp φq φr y₁) ∧
    Bijective (hY₀.morseYComparison hY₁ hY₂ ψp ψq ψr y₂)
  swap
  · -- Where a factor is not an isomorphism, neither is the product, and both sides vanish.
    rw [morseYSign_of_not_bijective
      ((bijective_morseYComparison_prod_iff hφp hφq hφr hψp hψq hψr hf₀ hg₀ hy₁ hy₂).not.2 hC)]
    rcases not_and_or.1 hC with hC₁ | hC₂
    · rw [morseYSign_of_not_bijective hC₁, mul_zero, zero_mul]
    · rw [morseYSign_of_not_bijective hC₂, mul_zero]
  obtain ⟨hC₁, hC₂⟩ := hC
  obtain ⟨u₁, hu₁, hmap₁⟩ :=
    exists_morseYSign_eq_and_map_eq (o₀ := op₁) (o₁ := oq₁) (o₂ := or₁) (hpqr := h₁) hC₁
  obtain ⟨u₂, hu₂, hmap₂⟩ :=
    exists_morseYSign_eq_and_map_eq (o₀ := op₂) (o₁ := oq₂) (o₂ := or₂) (hpqr := h₂) hC₂
  set L₁ := LinearEquiv.ofBijective _ hC₁
  set L₂ := LinearEquiv.ofBijective _ hC₂
  -- The comparison map of the product, as a composite of linear equivalences: the comparison maps
  -- of the factors, then the exchange of the middle factors `V(r₁)` and `V(q₂)`.
  set LP := (φp.prodNegativeEquiv ψp).trans ((L₁.prodCongr L₂).trans
    ((LinearEquiv.prodProdProdComm ℝ _ _ _ _).trans
      ((φq.prodNegativeEquiv ψq).symm.prodCongr (φr.prodNegativeEquiv ψr).symm)))
  have hLP (v) : LP v = (hX₀.prod hY₀).morseYComparison (hX₁.prod hY₁) (hX₂.prod hY₂)
      (φp.prod ψp) (φq.prod ψq) (φr.prod ψr) (y₁, y₂) v := by
    obtain ⟨⟨a, b⟩, rfl⟩ := (φp.prodNegativeEquiv ψp).symm.surjective v
    rw [morseYComparison_prod hφp hφq hφr hψp hψq hψr hf₀ hg₀ hy₁ hy₂ a b]
    simp [LP, L₁, L₂]
  have hunit : (-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁ * manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂) *
      hX₀.morseYSign hX₁ hX₂ φp φq φr op₁ oq₁ or₁ h₁ y₁ *
        hY₀.morseYSign hY₁ hY₂ ψp ψq ψr op₂ oq₂ or₂ h₂ y₂ =
      (((-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁ * manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂) * u₁ * u₂ :
        ℤˣ) : ℤ) := by
    rw [hu₁, hu₂, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one]
  rw [hunit]
  exact morseYSign_eq_of_map_eq LP hLP (map_prodOrientation_of_map_eq L₁ L₂ h₁ h₂ hPQR hmap₁ hmap₂)

/-- **The signed counts of a product.** For the product orientations at the root and at the two
leaves, the signed count of a product of Y-slices is the product of the signed counts of the factors
with the Koszul sign `(-1) ^ (ind r₁ * ind q₂)`. No finiteness is assumed: when a factor has
infinitely many points of nonzero sign, both sides are `0`. -/
theorem signedMorseYCount_prod (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hg₀ : IsMorse 𝓘(ℝ, E') g₀)
    (op₁ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p₁)))
    (oq₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q₁)))
    (or₁ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁)))
    (op₂ : Orientation ℝ ({i // ψp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E') g₀ p₂)))
    (oq₂ : Orientation ℝ ({i // ψq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂)))
    (or₂ : Orientation ℝ ({i // ψr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E') g₂ r₂)))
    (h₁ : manifoldMorseIndex 𝓘(ℝ, E) f₀ p₁ =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q₁ + manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁)
    (h₂ : manifoldMorseIndex 𝓘(ℝ, E') g₀ p₂ =
      manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂ + manifoldMorseIndex 𝓘(ℝ, E') g₂ r₂)
    (hPQR : manifoldMorseIndex 𝓘(ℝ, E × E') (f₀ ∘ Prod.fst + g₀ ∘ Prod.snd) (p₁, p₂) =
      manifoldMorseIndex 𝓘(ℝ, E × E') (f₁ ∘ Prod.fst + g₁ ∘ Prod.snd) (q₁, q₂) +
        manifoldMorseIndex 𝓘(ℝ, E × E') (f₂ ∘ Prod.fst + g₂ ∘ Prod.snd) (r₁, r₂)) :
    (hX₀.prod hY₀).signedMorseYCount (hX₁.prod hY₁) (hX₂.prod hY₂) (φp.prod ψp) (φq.prod ψq)
        (φr.prod ψr) (φp.prodOrientation ψp op₁ op₂) (φq.prodOrientation ψq oq₁ oq₂)
        (φr.prodOrientation ψr or₁ or₂) hPQR =
      (-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁ * manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂) *
        hX₀.signedMorseYCount hX₁ hX₂ φp φq φr op₁ oq₁ or₁ h₁ *
          hY₀.signedMorseYCount hY₁ hY₂ ψp ψq ψr op₂ oq₂ or₂ h₂ := by
  have hsign : ∀ y ∈ hX₀.morseYSlice hX₁ hX₂ p₁ q₁ r₁ ×ˢ hY₀.morseYSlice hY₁ hY₂ p₂ q₂ r₂,
      (hX₀.prod hY₀).morseYSign (hX₁.prod hY₁) (hX₂.prod hY₂) (φp.prod ψp) (φq.prod ψq)
          (φr.prod ψr) (φp.prodOrientation ψp op₁ op₂) (φq.prodOrientation ψq oq₁ oq₂)
          (φr.prodOrientation ψr or₁ or₂) hPQR y =
        (-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁ * manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂) *
          (hX₀.morseYSign hX₁ hX₂ φp φq φr op₁ oq₁ or₁ h₁ y.1 *
            hY₀.morseYSign hY₁ hY₂ ψp ψq ψr op₂ oq₂ or₂ h₂ y.2) := by
    rintro ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
    exact (morseYSign_prod hφp hφq hφr hψp hψq hψr hf₀ hg₀ hy₁ hy₂ h₁ h₂ hPQR).trans
      (mul_assoc ..)
  -- As for the comparison maps, `Eq.trans` chains the formulas for the product fields.
  refine (signedMorseYCount_def ..).trans <|
    (finsum_mem_congr (morseYSlice_prod _ _ _) hsign).trans ?_
  rw [← mul_finsum_mem, signedMorseYCount_def, signedMorseYCount_def, mul_assoc, finsum_mem_def,
    finsum_mem_def, finsum_mem_def, TauCeti.finsum_mul_finsum]
  congr 1
  refine finsum_congr fun y ↦ ?_
  by_cases hy₁ : y.1 ∈ hX₀.morseYSlice hX₁ hX₂ p₁ q₁ r₁ <;>
    by_cases hy₂ : y.2 ∈ hY₀.morseYSlice hY₁ hY₂ p₂ q₂ r₂ <;>
    simp [indicator, hy₁, hy₂]

end Comparison

/-! ### The integral Morse diagonal of a product -/

section Coefficients

variable (hX₀ hX₁ hX₂ hY₀ hY₁ hY₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hg₀ : IsMorse 𝓘(ℝ, E') g₀)
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁) (𝔬₂ : MorseOrientation f₂ X₂)
  (𝔬₀' : MorseOrientation g₀ Y₀) (𝔬₁' : MorseOrientation g₁ Y₁) (𝔬₂' : MorseOrientation g₂ Y₂)

include hf₀ hg₀

/-- When the indices of one of the factors do not add up, the coefficient of the product vanishes:
at every point of the product Y-slice, the comparison map of that factor is not an isomorphism, for
reasons of dimension. -/
private theorem signedMorseDiagonalCoeff_prod_eq_zero (p₁ : criticalPoints 𝓘(ℝ, E) f₀)
    (q₁ : criticalPoints 𝓘(ℝ, E) f₁) (r₁ : criticalPoints 𝓘(ℝ, E) f₂)
    (p₂ : criticalPoints 𝓘(ℝ, E') g₀) (q₂ : criticalPoints 𝓘(ℝ, E') g₁)
    (r₂ : criticalPoints 𝓘(ℝ, E') g₂)
    (h : ¬(manifoldMorseIndex 𝓘(ℝ, E) f₀ p₁ =
        manifoldMorseIndex 𝓘(ℝ, E) f₁ q₁ + manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁ ∧
      manifoldMorseIndex 𝓘(ℝ, E') g₀ p₂ =
        manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂ + manifoldMorseIndex 𝓘(ℝ, E') g₂ r₂)) :
    (hX₀.prod hY₀).signedMorseDiagonalCoeff (hX₁.prod hY₁) (hX₂.prod hY₂)
        (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
        (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable)
        (𝔬₂.prod 𝔬₂' hX₂.mdifferentiable hY₂.mdifferentiable)
        ((criticalPointsCompFstAddCompSndEquiv f₀ g₀ hX₀.mdifferentiable hY₀.mdifferentiable).symm
          (p₁, p₂))
        ((criticalPointsCompFstAddCompSndEquiv f₁ g₁ hX₁.mdifferentiable hY₁.mdifferentiable).symm
          (q₁, q₂))
        ((criticalPointsCompFstAddCompSndEquiv f₂ g₂ hX₂.mdifferentiable hY₂.mdifferentiable).symm
          (r₁, r₂)) = 0 := by
  by_cases hPQR : manifoldMorseIndex 𝓘(ℝ, E × E') (f₀ ∘ Prod.fst + g₀ ∘ Prod.snd)
      ((criticalPointsCompFstAddCompSndEquiv f₀ g₀ hX₀.mdifferentiable hY₀.mdifferentiable).symm
        (p₁, p₂) : M × N) =
      manifoldMorseIndex 𝓘(ℝ, E × E') (f₁ ∘ Prod.fst + g₁ ∘ Prod.snd)
        ((criticalPointsCompFstAddCompSndEquiv f₁ g₁ hX₁.mdifferentiable hY₁.mdifferentiable).symm
          (q₁, q₂) : M × N) +
      manifoldMorseIndex 𝓘(ℝ, E × E') (f₂ ∘ Prod.fst + g₂ ∘ Prod.snd)
        ((criticalPointsCompFstAddCompSndEquiv f₂ g₂ hX₂.mdifferentiable hY₂.mdifferentiable).symm
          (r₁, r₂) : M × N)
  swap
  · exact signedMorseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne (hX₀ := hX₀.prod hY₀) hPQR
  refine (signedMorseDiagonalCoeff_eq_signedMorseYCount (hX₀ := hX₀.prod hY₀) hPQR).trans <|
    (signedMorseYCount_def ..).trans <| finsum_mem_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
  have hy' := (Set.ext_iff.1 (morseYSlice_prod (hX₀ := hX₀) (hY₀ := hY₀) (hX₁ := hX₁)
    (hY₁ := hY₁) (hX₂ := hX₂) (hY₂ := hY₂) ((p₁ : M), (p₂ : N)) ((q₁ : M), (q₂ : N))
      ((r₁ : M), (r₂ : N))) y).1 hy
  refine morseYSign_of_not_bijective fun hb ↦ h ?_
  obtain ⟨hb₁, hb₂⟩ := (bijective_morseYComparison_prod_iff (𝔬₀.coord_mfderiv_chart p₁)
    (𝔬₁.coord_mfderiv_chart q₁) (𝔬₂.coord_mfderiv_chart r₁) (𝔬₀'.coord_mfderiv_chart p₂)
    (𝔬₁'.coord_mfderiv_chart q₂) (𝔬₂'.coord_mfderiv_chart r₂) hf₀ hg₀ hy'.1 hy'.2).1 hb
  exact ⟨manifoldMorseIndex_eq_add_of_bijective_morseYComparison hb₁,
    manifoldMorseIndex_eq_add_of_bijective_morseYComparison hb₂⟩

/-- **The coefficients of the integral Morse diagonal of a product.** For the product orientation
data, the coefficient of `(q₁, q₂) ⊗ (r₁, r₂)` in the integral Morse diagonal of `(p₁, p₂)` is the
product of the coefficients of `q₁ ⊗ r₁` in the diagonal of `p₁` and of `q₂ ⊗ r₂` in the diagonal of
`p₂`, with the Koszul sign `(-1) ^ (ind r₁ * ind q₂)` of the exchange of the middle factors. -/
theorem signedMorseDiagonalCoeff_prod (p₁ : criticalPoints 𝓘(ℝ, E) f₀)
    (q₁ : criticalPoints 𝓘(ℝ, E) f₁) (r₁ : criticalPoints 𝓘(ℝ, E) f₂)
    (p₂ : criticalPoints 𝓘(ℝ, E') g₀) (q₂ : criticalPoints 𝓘(ℝ, E') g₁)
    (r₂ : criticalPoints 𝓘(ℝ, E') g₂) :
    (hX₀.prod hY₀).signedMorseDiagonalCoeff (hX₁.prod hY₁) (hX₂.prod hY₂)
        (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
        (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable)
        (𝔬₂.prod 𝔬₂' hX₂.mdifferentiable hY₂.mdifferentiable)
        ((criticalPointsCompFstAddCompSndEquiv f₀ g₀ hX₀.mdifferentiable hY₀.mdifferentiable).symm
          (p₁, p₂))
        ((criticalPointsCompFstAddCompSndEquiv f₁ g₁ hX₁.mdifferentiable hY₁.mdifferentiable).symm
          (q₁, q₂))
        ((criticalPointsCompFstAddCompSndEquiv f₂ g₂ hX₂.mdifferentiable hY₂.mdifferentiable).symm
          (r₁, r₂)) =
      (-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁ * manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂) *
        hX₀.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p₁ q₁ r₁ *
          hY₀.signedMorseDiagonalCoeff hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' p₂ q₂ r₂ := by
  by_cases h₁ : manifoldMorseIndex 𝓘(ℝ, E) f₀ p₁ =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q₁ + manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁
  swap
  · rw [signedMorseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne h₁, mul_zero, zero_mul]
    exact signedMorseDiagonalCoeff_prod_eq_zero hX₀ hX₁ hX₂ hY₀ hY₁ hY₂ hf₀ hg₀ 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₀' 𝔬₁' 𝔬₂'
      p₁ q₁ r₁ p₂ q₂ r₂ fun h ↦ h₁ h.1
  by_cases h₂ : manifoldMorseIndex 𝓘(ℝ, E') g₀ p₂ =
      manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂ + manifoldMorseIndex 𝓘(ℝ, E') g₂ r₂
  swap
  · rw [signedMorseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne h₂, mul_zero]
    exact signedMorseDiagonalCoeff_prod_eq_zero hX₀ hX₁ hX₂ hY₀ hY₁ hY₂ hf₀ hg₀ 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₀' 𝔬₁' 𝔬₂'
      p₁ q₁ r₁ p₂ q₂ r₂ fun h ↦ h₂ h.2
  -- The Morse index of a separated sum is the sum of the indices, read off the Morse charts.
  have hind {f : M → ℝ} {g : N → ℝ} {x : M} {y : N} (φ : MorseChart E f x)
      (ψ : MorseChart E' g y) := manifoldMorseIndex_comp_fst_add_comp_snd_chartedSpaceProd
    (p := (x, y)) ((φ.contMDiffAt φ.mem_source).of_le (by simp))
    ((ψ.contMDiffAt ψ.mem_source).of_le (by simp))
  have hPQR : manifoldMorseIndex 𝓘(ℝ, E × E') (f₀ ∘ Prod.fst + g₀ ∘ Prod.snd) ((p₁ : M), (p₂ : N)) =
      manifoldMorseIndex 𝓘(ℝ, E × E') (f₁ ∘ Prod.fst + g₁ ∘ Prod.snd) ((q₁ : M), (q₂ : N)) +
        manifoldMorseIndex 𝓘(ℝ, E × E') (f₂ ∘ Prod.fst + g₂ ∘ Prod.snd) ((r₁ : M), (r₂ : N)) := by
    rw [hind (𝔬₀.chart p₁) (𝔬₀'.chart p₂), hind (𝔬₁.chart q₁) (𝔬₁'.chart q₂),
      hind (𝔬₂.chart r₁) (𝔬₂'.chart r₂), h₁, h₂]
    ring
  rw [signedMorseDiagonalCoeff_eq_signedMorseYCount h₁,
    signedMorseDiagonalCoeff_eq_signedMorseYCount h₂]
  -- The charts and orientations of the product orientation data at `(p₁, p₂)` are the products of
  -- those of the factors (`TauCeti.MorseOrientation.prod_chart`,
  -- `TauCeti.MorseOrientation.prod_orientation`, both by `rfl`).
  exact (signedMorseDiagonalCoeff_eq_signedMorseYCount (hX₀ := hX₀.prod hY₀) hPQR).trans <|
    signedMorseYCount_prod (𝔬₀.coord_mfderiv_chart p₁) (𝔬₁.coord_mfderiv_chart q₁)
      (𝔬₂.coord_mfderiv_chart r₁) (𝔬₀'.coord_mfderiv_chart p₂) (𝔬₁'.coord_mfderiv_chart q₂)
      (𝔬₂'.coord_mfderiv_chart r₂) hf₀ hg₀ _ _ _ _ _ _ h₁ h₂ hPQR

end Coefficients

/-! ### The cup product of cross products -/

section CupProduct

variable (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
  (hg₀ : IsMorse 𝓘(ℝ, E') g₀) (hg₁ : IsMorse 𝓘(ℝ, E') g₁) (hg₂ : IsMorse 𝓘(ℝ, E') g₂)
  {𝔬₀ : MorseOrientation f₀ X₀} {𝔬₁ : MorseOrientation f₁ X₁} {𝔬₂ : MorseOrientation f₂ X₂}
  {𝔬₀' : MorseOrientation g₀ Y₀} {𝔬₁' : MorseOrientation g₁ Y₁} {𝔬₂' : MorseOrientation g₂ Y₂}
  {R : Type*} [CommRing R]

include hf₀ hg₀

/-- **The integral Morse cup product of cross products.** For the product pseudo-gradients and the
product orientation data on `M × N`, linear forms `a` and `c` on the Morse chains of `f₁` and of
`f₂`, and `b` and `d` on those of `g₁` and of `g₂`, with `b` of degree `l` and `c` of degree `k`,

`(a × b) ∪ (c × d) = (-1) ^ (k * l) (a ∪ c) × (b ∪ d)`.

The Koszul sign comes from moving `c` past `b`: it is the sign `(-1) ^ (ind r₁ * ind q₂)` of
`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalCoeff_prod`. -/
theorem signedMorseCupProduct_morseCrossProduct {k l : ℕ}
    (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R) (b : (criticalPoints 𝓘(ℝ, E') g₁ →₀ R) →ₗ[R] R)
    (c : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R) (d : (criticalPoints 𝓘(ℝ, E') g₂ →₀ R) →ₗ[R] R)
    (hb : ∀ q : criticalPoints 𝓘(ℝ, E') g₁, manifoldMorseIndex 𝓘(ℝ, E') g₁ q ≠ l →
      b (Finsupp.single q 1) = 0)
    (hc : ∀ r : criticalPoints 𝓘(ℝ, E) f₂, manifoldMorseIndex 𝓘(ℝ, E) f₂ r ≠ k →
      c (Finsupp.single r 1) = 0) :
    (hX₀.prod hY₀).signedMorseCupProduct (hX₁.prod hY₁) (hX₂.prod hY₂)
        (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
        (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable)
        (𝔬₂.prod 𝔬₂' hX₂.mdifferentiable hY₂.mdifferentiable)
        (hf₁.comp_fst_add_comp_snd_chartedSpaceProd hg₁)
        (hf₂.comp_fst_add_comp_snd_chartedSpaceProd hg₂) R
        (morseCrossProduct f₁ g₁ R hX₁.mdifferentiable hY₁.mdifferentiable a b)
        (morseCrossProduct f₂ g₂ R hX₂.mdifferentiable hY₂.mdifferentiable c d) =
      (-1 : ℤ) ^ (k * l) • morseCrossProduct f₀ g₀ R hX₀.mdifferentiable hY₀.mdifferentiable
        (hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R a c)
        (hY₀.signedMorseCupProduct hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' hg₁ hg₂ R b d) := by
  set e₀ := criticalPointsCompFstAddCompSndEquiv f₀ g₀ hX₀.mdifferentiable hY₀.mdifferentiable
  set e₁ := criticalPointsCompFstAddCompSndEquiv f₁ g₁ hX₁.mdifferentiable hY₁.mdifferentiable
  set e₂ := criticalPointsCompFstAddCompSndEquiv f₂ g₂ hX₂.mdifferentiable hY₂.mdifferentiable
  have := hf₁.finite_criticalPoints.to_subtype
  have := hf₂.finite_criticalPoints.to_subtype
  have := hg₁.finite_criticalPoints.to_subtype
  have := hg₂.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₁)
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₂)
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E') g₁)
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E') g₂)
  have := Fintype.ofEquiv _ e₁.symm
  have := Fintype.ofEquiv _ e₂.symm
  refine Finsupp.lhom_ext' fun P ↦ LinearMap.ext_ring ?_
  obtain ⟨⟨p₁, p₂⟩, rfl⟩ := e₀.symm.surjective P
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Finsupp.lsingle_apply]
  -- The product fields have their tangent spaces for the product model, so `rw` cannot rewrite
  -- their cup product; `Eq.trans` expands it.
  refine (signedMorseCupProduct_apply_single (hX₀ := hX₀.prod hY₀) ..).trans ?_
  rw [morseCrossProduct_apply_single, signedMorseCupProduct_apply_single,
    signedMorseCupProduct_apply_single, ← (e₁.symm.prodCongr e₂.symm).sum_comp,
    Finset.sum_mul_sum, ← Fintype.sum_prod_type', Finset.smul_sum,
    ← (Equiv.prodProdProdComm (criticalPoints 𝓘(ℝ, E) f₁) (criticalPoints 𝓘(ℝ, E') g₁)
      (criticalPoints 𝓘(ℝ, E) f₂) (criticalPoints 𝓘(ℝ, E') g₂)).sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  obtain ⟨⟨q₁, q₂⟩, r₁, r₂⟩ := x
  simp only [Equiv.prodCongr_apply, Prod.map, Equiv.prodProdProdComm_apply]
  rw [signedMorseDiagonalCoeff_prod hX₀ hX₁ hX₂ hY₀ hY₁ hY₂ hf₀ hg₀,
    morseCrossProduct_apply_single, morseCrossProduct_apply_single, zsmul_eq_mul]
  -- A term survives only if `ind q₂ = l` and `ind r₁ = k`, where the two signs agree.
  by_cases hq : manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂ = l
  · by_cases hr : manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁ = k
    · rw [hq, hr, mul_comm k l]
      push_cast
      ring
    · simp [hc r₁ hr]
  · simp [hb q₂ hq]

/-- **Cup products of classes of one factor vanish above its dimension.** If `a` and `c`, linear
forms on the Morse chains of `f₁` and of `f₂`, have degrees `k` and `k'` with `k + k'` greater
than the dimension of `M`, then `(a × b) ∪ (c × d) = 0` for every `b` of degree `l` and every
`d`. -/
theorem signedMorseCupProduct_morseCrossProduct_eq_zero_of_finrank_left_lt_add {k k' l : ℕ}
    (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R) (b : (criticalPoints 𝓘(ℝ, E') g₁ →₀ R) →ₗ[R] R)
    (c : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R) (d : (criticalPoints 𝓘(ℝ, E') g₂ →₀ R) →ₗ[R] R)
    (ha : ∀ q : criticalPoints 𝓘(ℝ, E) f₁, manifoldMorseIndex 𝓘(ℝ, E) f₁ q ≠ k →
      a (Finsupp.single q 1) = 0)
    (hb : ∀ q : criticalPoints 𝓘(ℝ, E') g₁, manifoldMorseIndex 𝓘(ℝ, E') g₁ q ≠ l →
      b (Finsupp.single q 1) = 0)
    (hc : ∀ r : criticalPoints 𝓘(ℝ, E) f₂, manifoldMorseIndex 𝓘(ℝ, E) f₂ r ≠ k' →
      c (Finsupp.single r 1) = 0)
    (hkk' : Module.finrank ℝ E < k + k') :
    (hX₀.prod hY₀).signedMorseCupProduct (hX₁.prod hY₁) (hX₂.prod hY₂)
        (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
        (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable)
        (𝔬₂.prod 𝔬₂' hX₂.mdifferentiable hY₂.mdifferentiable)
        (hf₁.comp_fst_add_comp_snd_chartedSpaceProd hg₁)
        (hf₂.comp_fst_add_comp_snd_chartedSpaceProd hg₂) R
        (morseCrossProduct f₁ g₁ R hX₁.mdifferentiable hY₁.mdifferentiable a b)
        (morseCrossProduct f₂ g₂ R hX₂.mdifferentiable hY₂.mdifferentiable c d) = 0 := by
  rw [signedMorseCupProduct_morseCrossProduct (hX₀ := hX₀) (hX₁ := hX₁) (hX₂ := hX₂)
      (hY₀ := hY₀) (hY₁ := hY₁) (hY₂ := hY₂) hf₀ hf₁ hf₂ hg₀ hg₁ hg₂ a b c d hb hc,
    signedMorseCupProduct_eq_zero_of_finrank_lt_add (hX₀ := hX₀) (hX₁ := hX₁) (hX₂ := hX₂) hf₁ hf₂
      ha hc hkk', map_zero, LinearMap.zero_apply, smul_zero]

/-- **Cup products of classes of the other factor vanish above its dimension.** If `b` and `d`,
linear forms on the Morse chains of `g₁` and of `g₂`, have degrees `l` and `l'` with `l + l'`
greater than the dimension of `N`, then `(a × b) ∪ (c × d) = 0` for every `a` and every `c` of
degree `k`. -/
theorem signedMorseCupProduct_morseCrossProduct_eq_zero_of_finrank_right_lt_add {k l l' : ℕ}
    (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R) (b : (criticalPoints 𝓘(ℝ, E') g₁ →₀ R) →ₗ[R] R)
    (c : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R) (d : (criticalPoints 𝓘(ℝ, E') g₂ →₀ R) →ₗ[R] R)
    (hb : ∀ q : criticalPoints 𝓘(ℝ, E') g₁, manifoldMorseIndex 𝓘(ℝ, E') g₁ q ≠ l →
      b (Finsupp.single q 1) = 0)
    (hc : ∀ r : criticalPoints 𝓘(ℝ, E) f₂, manifoldMorseIndex 𝓘(ℝ, E) f₂ r ≠ k →
      c (Finsupp.single r 1) = 0)
    (hd : ∀ r : criticalPoints 𝓘(ℝ, E') g₂, manifoldMorseIndex 𝓘(ℝ, E') g₂ r ≠ l' →
      d (Finsupp.single r 1) = 0)
    (hll' : Module.finrank ℝ E' < l + l') :
    (hX₀.prod hY₀).signedMorseCupProduct (hX₁.prod hY₁) (hX₂.prod hY₂)
        (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
        (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable)
        (𝔬₂.prod 𝔬₂' hX₂.mdifferentiable hY₂.mdifferentiable)
        (hf₁.comp_fst_add_comp_snd_chartedSpaceProd hg₁)
        (hf₂.comp_fst_add_comp_snd_chartedSpaceProd hg₂) R
        (morseCrossProduct f₁ g₁ R hX₁.mdifferentiable hY₁.mdifferentiable a b)
        (morseCrossProduct f₂ g₂ R hX₂.mdifferentiable hY₂.mdifferentiable c d) = 0 := by
  rw [signedMorseCupProduct_morseCrossProduct (hX₀ := hX₀) (hX₁ := hX₁) (hX₂ := hX₂)
      (hY₀ := hY₀) (hY₁ := hY₁) (hY₂ := hY₂) hf₀ hf₁ hf₂ hg₀ hg₁ hg₂ a b c d hb hc,
    signedMorseCupProduct_eq_zero_of_finrank_lt_add (hX₀ := hY₀) (hX₁ := hY₁) (hX₂ := hY₂) hg₁ hg₂
      hb hd hll', map_zero, smul_zero]

end CupProduct

/-! ### Products of classes pulled back from the factors -/

section Augmentation

variable (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
  (hg₀ : IsMorse 𝓘(ℝ, E') g₀) (hg₁ : IsMorse 𝓘(ℝ, E') g₁) (hg₂ : IsMorse 𝓘(ℝ, E') g₂)
  {𝔬₀ : MorseOrientation f₀ X₀} {𝔬₁ : MorseOrientation f₁ X₁} {𝔬₂ : MorseOrientation f₂ X₂}
  {𝔬₀' : MorseOrientation g₀ Y₀} {𝔬₁' : MorseOrientation g₁ Y₁} {𝔬₂' : MorseOrientation g₂ Y₂}
  {R : Type*} [CommRing R]

include hf₀ hg₀

/-- **The cup product of a class of `M` and a class of `N`.** For a linear form `a` on the Morse
chains of `f₁` and a linear form `b` on those of `g₂`, the cup product on `M × N` of `a × ε` and
`ε × b`, the classes pulled back from the two factors by the augmentations `ε`, is
`(a ∘ P) × (b ∘ P')`, where `P` is the signed pair map of `(X₀, X₁)` and `P'` that of `(Y₀, Y₂)`.
The hypotheses are those of the right unit law on `M` and of the left unit law on `N`
(`signedMorseCupProduct_signedMorseAugmentation_right_eq_comp_signedPairMap`,
`signedMorseCupProduct_signedMorseAugmentation_left_eq_comp_signedPairMap`). -/
theorem signedMorseCupProduct_morseCrossProduct_signedMorseAugmentation_fst_snd
    (hfinM : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q →
        (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q).Finite)
    (hemptyM : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q →
        ∀ c : criticalPoints 𝓘(ℝ, E) f₂, manifoldMorseIndex 𝓘(ℝ, E) f₂ c ≠ 0 →
          hX₀.morseYSlice hX₁ hX₂ p q c = ∅)
    (hfinN : ∀ (p : criticalPoints 𝓘(ℝ, E') g₀) (r : criticalPoints 𝓘(ℝ, E') g₂),
      manifoldMorseIndex 𝓘(ℝ, E') g₀ p = manifoldMorseIndex 𝓘(ℝ, E') g₂ r →
        (hY₀.flow.unstableSet p ∩ hY₂.flow.stableSet r).Finite)
    (hemptyN : ∀ (p : criticalPoints 𝓘(ℝ, E') g₀) (r : criticalPoints 𝓘(ℝ, E') g₂),
      manifoldMorseIndex 𝓘(ℝ, E') g₀ p = manifoldMorseIndex 𝓘(ℝ, E') g₂ r →
        ∀ c : criticalPoints 𝓘(ℝ, E') g₁, manifoldMorseIndex 𝓘(ℝ, E') g₁ c ≠ 0 →
          hY₀.morseYSlice hY₁ hY₂ p c r = ∅)
    (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R)
    (b : (criticalPoints 𝓘(ℝ, E') g₂ →₀ R) →ₗ[R] R) :
    (hX₀.prod hY₀).signedMorseCupProduct (hX₁.prod hY₁) (hX₂.prod hY₂)
        (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
        (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable)
        (𝔬₂.prod 𝔬₂' hX₂.mdifferentiable hY₂.mdifferentiable)
        (hf₁.comp_fst_add_comp_snd_chartedSpaceProd hg₁)
        (hf₂.comp_fst_add_comp_snd_chartedSpaceProd hg₂) R
        (morseCrossProduct f₁ g₁ R hX₁.mdifferentiable hY₁.mdifferentiable a
          (𝔬₁'.signedMorseAugmentation R))
        (morseCrossProduct f₂ g₂ R hX₂.mdifferentiable hY₂.mdifferentiable
          (𝔬₂.signedMorseAugmentation R) b) =
      morseCrossProduct f₀ g₀ R hX₀.mdifferentiable hY₀.mdifferentiable
        (a ∘ₗ hX₀.signedPairMap hX₁ 𝔬₀ 𝔬₁ hf₁ R) (b ∘ₗ hY₀.signedPairMap hY₂ 𝔬₀' 𝔬₂' hg₂ R) := by
  rw [signedMorseCupProduct_morseCrossProduct (hX₀ := hX₀) (hX₁ := hX₁) (hX₂ := hX₂)
      (hY₀ := hY₀) (hY₁ := hY₁) (hY₂ := hY₂) hf₀ hf₁ hf₂ hg₀ hg₁ hg₂ (k := 0) (l := 0) _ _ _ _
      (fun q hq ↦ by simp [𝔬₁'.augmentationSign_of_morseIndex_ne_zero hq])
      (fun r hr ↦ by simp [𝔬₂.augmentationSign_of_morseIndex_ne_zero hr]),
    signedMorseCupProduct_signedMorseAugmentation_right_eq_comp_signedPairMap (hX₀ := hX₀)
      (hX₁ := hX₁) (hX₂ := hX₂) hf₁ hf₂ hfinM hemptyM,
    signedMorseCupProduct_signedMorseAugmentation_left_eq_comp_signedPairMap (hX₀ := hY₀)
      (hX₁ := hY₁) (hX₂ := hY₂) hg₁ hg₂ hfinN hemptyN,
    mul_zero, pow_zero, one_smul]

/-- **The cup product of a class of `N` and a class of `M`.** For a linear form `b` of degree `l`
on the Morse chains of `g₁` and a linear form `a` of degree `k` on those of `f₂`, the cup product on
`M × N` of `ε × b` and `a × ε`, the classes pulled back from the two factors by the augmentations
`ε`, is `(-1) ^ (k * l) (a ∘ P) × (b ∘ P')`, where `P` is the signed pair map of `(X₀, X₂)` and
`P'` that of `(Y₀, Y₁)`. The hypotheses are those of the left unit law on `M` and of the right unit
law on `N`. Compared with
`signedMorseCupProduct_morseCrossProduct_signedMorseAugmentation_fst_snd`, exchanging the two
factors costs the Koszul sign `(-1) ^ (k * l)`. -/
theorem signedMorseCupProduct_morseCrossProduct_signedMorseAugmentation_snd_fst {k l : ℕ}
    (hfinM : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₂),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₂ r →
        (hX₀.flow.unstableSet p ∩ hX₂.flow.stableSet r).Finite)
    (hemptyM : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₂),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₂ r →
        ∀ c : criticalPoints 𝓘(ℝ, E) f₁, manifoldMorseIndex 𝓘(ℝ, E) f₁ c ≠ 0 →
          hX₀.morseYSlice hX₁ hX₂ p c r = ∅)
    (hfinN : ∀ (p : criticalPoints 𝓘(ℝ, E') g₀) (q : criticalPoints 𝓘(ℝ, E') g₁),
      manifoldMorseIndex 𝓘(ℝ, E') g₀ p = manifoldMorseIndex 𝓘(ℝ, E') g₁ q →
        (hY₀.flow.unstableSet p ∩ hY₁.flow.stableSet q).Finite)
    (hemptyN : ∀ (p : criticalPoints 𝓘(ℝ, E') g₀) (q : criticalPoints 𝓘(ℝ, E') g₁),
      manifoldMorseIndex 𝓘(ℝ, E') g₀ p = manifoldMorseIndex 𝓘(ℝ, E') g₁ q →
        ∀ c : criticalPoints 𝓘(ℝ, E') g₂, manifoldMorseIndex 𝓘(ℝ, E') g₂ c ≠ 0 →
          hY₀.morseYSlice hY₁ hY₂ p q c = ∅)
    (b : (criticalPoints 𝓘(ℝ, E') g₁ →₀ R) →ₗ[R] R)
    (a : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R)
    (hb : ∀ q : criticalPoints 𝓘(ℝ, E') g₁, manifoldMorseIndex 𝓘(ℝ, E') g₁ q ≠ l →
      b (Finsupp.single q 1) = 0)
    (ha : ∀ r : criticalPoints 𝓘(ℝ, E) f₂, manifoldMorseIndex 𝓘(ℝ, E) f₂ r ≠ k →
      a (Finsupp.single r 1) = 0) :
    (hX₀.prod hY₀).signedMorseCupProduct (hX₁.prod hY₁) (hX₂.prod hY₂)
        (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
        (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable)
        (𝔬₂.prod 𝔬₂' hX₂.mdifferentiable hY₂.mdifferentiable)
        (hf₁.comp_fst_add_comp_snd_chartedSpaceProd hg₁)
        (hf₂.comp_fst_add_comp_snd_chartedSpaceProd hg₂) R
        (morseCrossProduct f₁ g₁ R hX₁.mdifferentiable hY₁.mdifferentiable
          (𝔬₁.signedMorseAugmentation R) b)
        (morseCrossProduct f₂ g₂ R hX₂.mdifferentiable hY₂.mdifferentiable a
          (𝔬₂'.signedMorseAugmentation R)) =
      (-1 : ℤ) ^ (k * l) • morseCrossProduct f₀ g₀ R hX₀.mdifferentiable hY₀.mdifferentiable
        (a ∘ₗ hX₀.signedPairMap hX₂ 𝔬₀ 𝔬₂ hf₂ R) (b ∘ₗ hY₀.signedPairMap hY₁ 𝔬₀' 𝔬₁' hg₁ R) := by
  rw [signedMorseCupProduct_morseCrossProduct (hX₀ := hX₀) (hX₁ := hX₁) (hX₂ := hX₂)
      (hY₀ := hY₀) (hY₁ := hY₁) (hY₂ := hY₂) hf₀ hf₁ hf₂ hg₀ hg₁ hg₂ _ _ _ _ hb ha,
    signedMorseCupProduct_signedMorseAugmentation_left_eq_comp_signedPairMap (hX₀ := hX₀)
      (hX₁ := hX₁) (hX₂ := hX₂) hf₁ hf₂ hfinM hemptyM,
    signedMorseCupProduct_signedMorseAugmentation_right_eq_comp_signedPairMap (hX₀ := hY₀)
      (hX₁ := hY₁) (hX₂ := hY₂) hg₁ hg₂ hfinN hemptyN]

variable (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (Module.finrank ℝ E)))
  (oN : Manifold.Orientation 𝓘(ℝ, E') N (Fin (Module.finrank ℝ E')))

/-- **The cup product of a class of `M` and a class of `N` on the fundamental chains.** For
orientations `oM` of `M` and `oN` of `N`, the cup product of `a × ε` and `ε × b` takes on the cross
product `[M] × [N]` of the fundamental chains of `f₀` and of `g₀` the value `a [M] * b [N]`, for
the fundamental chains of `f₁` and of `g₂`. Here `(X₀, X₁)` and `(Y₀, Y₂)` are Morse–Smale pairs of
Morse–Smale pseudo-gradients, and the Y-slices are empty at the critical points of positive index
of the leaves carrying `ε`, as in
`signedMorseCupProduct_morseCrossProduct_signedMorseAugmentation_fst_snd`. -/
theorem signedMorseCupProduct_signedMorseAugmentation_fst_snd_signedMorseFundamentalChain
    (hM : IsMorseSmalePair hX₀ hX₁) (hX₀s : hX₀.IsMorseSmale) (hX₁s : hX₁.IsMorseSmale)
    (hemptyM : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q →
        ∀ c : criticalPoints 𝓘(ℝ, E) f₂, manifoldMorseIndex 𝓘(ℝ, E) f₂ c ≠ 0 →
          hX₀.morseYSlice hX₁ hX₂ p q c = ∅)
    (hN : IsMorseSmalePair hY₀ hY₂) (hY₀s : hY₀.IsMorseSmale) (hY₂s : hY₂.IsMorseSmale)
    (hemptyN : ∀ (p : criticalPoints 𝓘(ℝ, E') g₀) (r : criticalPoints 𝓘(ℝ, E') g₂),
      manifoldMorseIndex 𝓘(ℝ, E') g₀ p = manifoldMorseIndex 𝓘(ℝ, E') g₂ r →
        ∀ c : criticalPoints 𝓘(ℝ, E') g₁, manifoldMorseIndex 𝓘(ℝ, E') g₁ c ≠ 0 →
          hY₀.morseYSlice hY₁ hY₂ p c r = ∅)
    (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R)
    (b : (criticalPoints 𝓘(ℝ, E') g₂ →₀ R) →ₗ[R] R) :
    (hX₀.prod hY₀).signedMorseCupProduct (hX₁.prod hY₁) (hX₂.prod hY₂)
        (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
        (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable)
        (𝔬₂.prod 𝔬₂' hX₂.mdifferentiable hY₂.mdifferentiable)
        (hf₁.comp_fst_add_comp_snd_chartedSpaceProd hg₁)
        (hf₂.comp_fst_add_comp_snd_chartedSpaceProd hg₂) R
        (morseCrossProduct f₁ g₁ R hX₁.mdifferentiable hY₁.mdifferentiable a
          (𝔬₁'.signedMorseAugmentation R))
        (morseCrossProduct f₂ g₂ R hX₂.mdifferentiable hY₂.mdifferentiable
          (𝔬₂.signedMorseAugmentation R) b)
        ((morseChainProdEquiv f₀ g₀ R hX₀.mdifferentiable hY₀.mdifferentiable).symm
          (hX₀.signedMorseFundamentalChain 𝔬₀ oM hf₀ R ⊗ₜ
            hY₀.signedMorseFundamentalChain 𝔬₀' oN hg₀ R)) =
      a (hX₁.signedMorseFundamentalChain 𝔬₁ oM hf₁ R) *
        b (hY₂.signedMorseFundamentalChain 𝔬₂' oN hg₂ R) := by
  rw [signedMorseCupProduct_morseCrossProduct_signedMorseAugmentation_fst_snd hf₀ hf₁ hf₂ hg₀ hg₁
      hg₂ (fun _ _ h ↦ hM.finite_unstableSet_inter_stableSet hX₀s hX₁s hf₀ hf₁ h.le) hemptyM
      (fun _ _ h ↦ hN.finite_unstableSet_inter_stableSet hY₀s hY₂s hg₀ hg₂ h.le) hemptyN,
    morseCrossProduct_apply_symm_tmul, LinearMap.comp_apply, LinearMap.comp_apply,
    hM.signedPairMap_signedMorseFundamentalChain 𝔬₀ 𝔬₁ hf₀ hf₁ oM R,
    hN.signedPairMap_signedMorseFundamentalChain 𝔬₀' 𝔬₂' hg₀ hg₂ oN R]

/-- **The cup product of a class of `N` and a class of `M` on the fundamental chains.** For
orientations `oM` of `M` and `oN` of `N`, a linear form `b` of degree `l` on the Morse chains of
`g₁` and a linear form `a` of degree `k` on those of `f₂`, the cup product of `ε × b` and `a × ε`
takes on the cross product `[M] × [N]` of the fundamental chains of `f₀` and of `g₀` the value
`(-1) ^ (k * l) a [M] * b [N]`, for the fundamental chains of `f₂` and of `g₁`. Here `(X₀, X₂)` and
`(Y₀, Y₁)` are Morse–Smale pairs of Morse–Smale pseudo-gradients, and the Y-slices are empty at the
critical points of positive index of the leaves carrying `ε`, as in
`signedMorseCupProduct_morseCrossProduct_signedMorseAugmentation_snd_fst`. The value carries the
factor `(-1) ^ (k * l)`; relative to
`signedMorseCupProduct_signedMorseAugmentation_fst_snd_signedMorseFundamentalChain`, this is the
Koszul sign. -/
theorem signedMorseCupProduct_signedMorseAugmentation_snd_fst_signedMorseFundamentalChain
    {k l : ℕ}
    (hM : IsMorseSmalePair hX₀ hX₂) (hX₀s : hX₀.IsMorseSmale) (hX₂s : hX₂.IsMorseSmale)
    (hemptyM : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₂),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₂ r →
        ∀ c : criticalPoints 𝓘(ℝ, E) f₁, manifoldMorseIndex 𝓘(ℝ, E) f₁ c ≠ 0 →
          hX₀.morseYSlice hX₁ hX₂ p c r = ∅)
    (hN : IsMorseSmalePair hY₀ hY₁) (hY₀s : hY₀.IsMorseSmale) (hY₁s : hY₁.IsMorseSmale)
    (hemptyN : ∀ (p : criticalPoints 𝓘(ℝ, E') g₀) (q : criticalPoints 𝓘(ℝ, E') g₁),
      manifoldMorseIndex 𝓘(ℝ, E') g₀ p = manifoldMorseIndex 𝓘(ℝ, E') g₁ q →
        ∀ c : criticalPoints 𝓘(ℝ, E') g₂, manifoldMorseIndex 𝓘(ℝ, E') g₂ c ≠ 0 →
          hY₀.morseYSlice hY₁ hY₂ p q c = ∅)
    (b : (criticalPoints 𝓘(ℝ, E') g₁ →₀ R) →ₗ[R] R)
    (a : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R)
    (hb : ∀ q : criticalPoints 𝓘(ℝ, E') g₁, manifoldMorseIndex 𝓘(ℝ, E') g₁ q ≠ l →
      b (Finsupp.single q 1) = 0)
    (ha : ∀ r : criticalPoints 𝓘(ℝ, E) f₂, manifoldMorseIndex 𝓘(ℝ, E) f₂ r ≠ k →
      a (Finsupp.single r 1) = 0) :
    (hX₀.prod hY₀).signedMorseCupProduct (hX₁.prod hY₁) (hX₂.prod hY₂)
        (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
        (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable)
        (𝔬₂.prod 𝔬₂' hX₂.mdifferentiable hY₂.mdifferentiable)
        (hf₁.comp_fst_add_comp_snd_chartedSpaceProd hg₁)
        (hf₂.comp_fst_add_comp_snd_chartedSpaceProd hg₂) R
        (morseCrossProduct f₁ g₁ R hX₁.mdifferentiable hY₁.mdifferentiable
          (𝔬₁.signedMorseAugmentation R) b)
        (morseCrossProduct f₂ g₂ R hX₂.mdifferentiable hY₂.mdifferentiable a
          (𝔬₂'.signedMorseAugmentation R))
        ((morseChainProdEquiv f₀ g₀ R hX₀.mdifferentiable hY₀.mdifferentiable).symm
          (hX₀.signedMorseFundamentalChain 𝔬₀ oM hf₀ R ⊗ₜ
            hY₀.signedMorseFundamentalChain 𝔬₀' oN hg₀ R)) =
      (-1) ^ (k * l) * (a (hX₂.signedMorseFundamentalChain 𝔬₂ oM hf₂ R) *
        b (hY₁.signedMorseFundamentalChain 𝔬₁' oN hg₁ R)) := by
  rw [signedMorseCupProduct_morseCrossProduct_signedMorseAugmentation_snd_fst hf₀ hf₁ hf₂ hg₀ hg₁
      hg₂ (fun _ _ h ↦ hM.finite_unstableSet_inter_stableSet hX₀s hX₂s hf₀ hf₂ h.le) hemptyM
      (fun _ _ h ↦ hN.finite_unstableSet_inter_stableSet hY₀s hY₁s hg₀ hg₁ h.le) hemptyN b a hb ha,
    LinearMap.smul_apply, morseCrossProduct_apply_symm_tmul, LinearMap.comp_apply,
    LinearMap.comp_apply, hM.signedPairMap_signedMorseFundamentalChain 𝔬₀ 𝔬₂ hf₀ hf₂ oM R,
    hN.signedPairMap_signedMorseFundamentalChain 𝔬₀' 𝔬₁' hg₀ hg₁ oN R, zsmul_eq_mul]
  push_cast
  ring

end Augmentation

/-! ### The Leibniz rule of a product -/

section Leibniz

/-- Along a boundary coefficient `∂(a, b)`, which vanishes unless `ind a = ind b + 1`, the sign
`(-1) ^ (k * ind a)` is `(-1) ^ (k * ind b) * (-1) ^ k`. -/
private theorem neg_one_pow_mul_morseIndex_mul_signedMorseBoundaryCoeff {f : M → ℝ}
    {X : (z : M) → TangentSpace 𝓘(ℝ, E) z} {hX : IsAdaptedPseudoGradient f X}
    {𝔬 : MorseOrientation f X} (k : ℕ) (a b : criticalPoints 𝓘(ℝ, E) f) :
    (-1 : ℤ) ^ (k * manifoldMorseIndex 𝓘(ℝ, E) f a) * hX.signedMorseBoundaryCoeff 𝔬 a b =
      (-1) ^ (k * manifoldMorseIndex 𝓘(ℝ, E) f b) * (-1) ^ k *
        hX.signedMorseBoundaryCoeff 𝔬 a b := by
  by_cases h : manifoldMorseIndex 𝓘(ℝ, E) f a = manifoldMorseIndex 𝓘(ℝ, E) f b + 1
  · rw [h, mul_add, mul_one, pow_add]
  · rw [signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one h, mul_zero, mul_zero]

/-- Along a boundary coefficient `∂(a, b)`, the sign `(-1) ^ (ind a * k)` is
`(-1) ^ (ind b * k) * (-1) ^ k`. -/
private theorem neg_one_pow_morseIndex_mul_mul_signedMorseBoundaryCoeff {f : M → ℝ}
    {X : (z : M) → TangentSpace 𝓘(ℝ, E) z} {hX : IsAdaptedPseudoGradient f X}
    {𝔬 : MorseOrientation f X} (k : ℕ) (a b : criticalPoints 𝓘(ℝ, E) f) :
    (-1 : ℤ) ^ (manifoldMorseIndex 𝓘(ℝ, E) f a * k) * hX.signedMorseBoundaryCoeff 𝔬 a b =
      (-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f b * k) * (-1) ^ k *
        hX.signedMorseBoundaryCoeff 𝔬 a b := by
  rw [mul_comm _ k, mul_comm _ k, neg_one_pow_mul_morseIndex_mul_signedMorseBoundaryCoeff]

/-- Along a diagonal coefficient `Δ(p, q, r)`, which vanishes unless `ind p = ind q + ind r`, the
sign `(-1) ^ (ind q + ind r)` is `(-1) ^ ind p`. -/
private theorem neg_one_pow_add_mul_signedMorseDiagonalCoeff {f₀ f₁ f₂ : M → ℝ}
    {X₀ X₁ X₂ : (z : M) → TangentSpace 𝓘(ℝ, E) z} {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {hX₂ : IsAdaptedPseudoGradient f₂ X₂}
    {𝔬₀ : MorseOrientation f₀ X₀} {𝔬₁ : MorseOrientation f₁ X₁} {𝔬₂ : MorseOrientation f₂ X₂}
    (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
    (r : criticalPoints 𝓘(ℝ, E) f₂) :
    (-1 : ℤ) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r) *
        hX₀.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r =
      (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₀ p *
        hX₀.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r := by
  by_cases h : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r
  · rw [h]
  · rw [signedMorseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne h, mul_zero, mul_zero]

variable (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
  (hg₀ : IsMorse 𝓘(ℝ, E') g₀) (hg₁ : IsMorse 𝓘(ℝ, E') g₁) (hg₂ : IsMorse 𝓘(ℝ, E') g₂)
  {𝔬₀ : MorseOrientation f₀ X₀} {𝔬₁ : MorseOrientation f₁ X₁} {𝔬₂ : MorseOrientation f₂ X₂}
  {𝔬₀' : MorseOrientation g₀ Y₀} {𝔬₁' : MorseOrientation g₁ Y₁} {𝔬₂' : MorseOrientation g₂ Y₂}
  (hX₀s : hX₀.IsMorseSmale) (hX₁s : hX₁.IsMorseSmale) (hX₂s : hX₂.IsMorseSmale)
  (hY₀s : hY₀.IsMorseSmale) (hY₁s : hY₁.IsMorseSmale) (hY₂s : hY₂.IsMorseSmale)
  (p₁ : criticalPoints 𝓘(ℝ, E) f₀) (q₁ : criticalPoints 𝓘(ℝ, E) f₁)
  (r₁ : criticalPoints 𝓘(ℝ, E) f₂) (p₂ : criticalPoints 𝓘(ℝ, E') g₀)
  (q₂ : criticalPoints 𝓘(ℝ, E') g₁) (r₂ : criticalPoints 𝓘(ℝ, E') g₂)

include hf₀ hg₀ hX₀s hY₀s in
/-- The term of the root in the defect of a product: the boundary of the product splits along the
two factors. -/
private theorem finsum_signedMorseBoundaryCoeff_mul_signedMorseDiagonalCoeff_prod :
    ∑ᶠ P, (hX₀.prod hY₀).signedMorseBoundaryCoeff
        (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
        ((criticalPointsCompFstAddCompSndEquiv f₀ g₀ hX₀.mdifferentiable hY₀.mdifferentiable).symm
          (p₁, p₂)) P *
        (hX₀.prod hY₀).signedMorseDiagonalCoeff (hX₁.prod hY₁) (hX₂.prod hY₂)
          (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
          (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable)
          (𝔬₂.prod 𝔬₂' hX₂.mdifferentiable hY₂.mdifferentiable) P
          ((criticalPointsCompFstAddCompSndEquiv f₁ g₁ hX₁.mdifferentiable hY₁.mdifferentiable).symm
            (q₁, q₂))
          ((criticalPointsCompFstAddCompSndEquiv f₂ g₂ hX₂.mdifferentiable hY₂.mdifferentiable).symm
            (r₁, r₂)) =
      (-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁ * manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂) *
        (hY₀.signedMorseDiagonalCoeff hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' p₂ q₂ r₂ *
            ∑ᶠ a, hX₀.signedMorseBoundaryCoeff 𝔬₀ p₁ a *
              hX₀.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ a q₁ r₁ +
          (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₀ p₁ *
            hX₀.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p₁ q₁ r₁ *
              ∑ᶠ b, hY₀.signedMorseBoundaryCoeff 𝔬₀' p₂ b *
                hY₀.signedMorseDiagonalCoeff hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' b q₂ r₂) := by
  classical
  have := hf₀.finite_criticalPoints.to_subtype
  have := hg₀.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₀)
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E') g₀)
  rw [← finsum_comp_equiv
    (criticalPointsCompFstAddCompSndEquiv f₀ g₀ hX₀.mdifferentiable
      hY₀.mdifferentiable).symm]
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
    hX₀s.signedMorseBoundaryCoeff_prod hf₀ hg₀ 𝔬₀ 𝔬₀' hY₀s,
    signedMorseDiagonalCoeff_prod hX₀ hX₁ hX₂ hY₀ hY₁ hY₂ hf₀ hg₀, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.mul_sum, mul_add]
  rw [add_comm]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

include hf₀ hg₀ hf₁ hg₁ hX₁s hY₁s in
/-- The term of the first leaf in the defect of a product: moving the boundary of the second factor
past the leaf `r₁` costs the sign `(-1) ^ ind r₁`. -/
private theorem finsum_signedMorseDiagonalCoeff_mul_signedMorseBoundaryCoeff_prod_firstLeaf :
    ∑ᶠ Q, (hX₀.prod hY₀).signedMorseDiagonalCoeff (hX₁.prod hY₁) (hX₂.prod hY₂)
          (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
          (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable)
          (𝔬₂.prod 𝔬₂' hX₂.mdifferentiable hY₂.mdifferentiable)
          ((criticalPointsCompFstAddCompSndEquiv f₀ g₀ hX₀.mdifferentiable hY₀.mdifferentiable).symm
            (p₁, p₂)) Q
          ((criticalPointsCompFstAddCompSndEquiv f₂ g₂ hX₂.mdifferentiable hY₂.mdifferentiable).symm
            (r₁, r₂)) *
        (hX₁.prod hY₁).signedMorseBoundaryCoeff
          (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable) Q
          ((criticalPointsCompFstAddCompSndEquiv f₁ g₁ hX₁.mdifferentiable hY₁.mdifferentiable).symm
            (q₁, q₂)) =
      (-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁ * manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂) *
        (hY₀.signedMorseDiagonalCoeff hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' p₂ q₂ r₂ *
            ∑ᶠ a, hX₀.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p₁ a r₁ *
              hX₁.signedMorseBoundaryCoeff 𝔬₁ a q₁ +
          (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₀ p₁ *
            hX₀.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p₁ q₁ r₁ *
              ∑ᶠ b, hY₀.signedMorseDiagonalCoeff hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' p₂ b r₂ *
                hY₁.signedMorseBoundaryCoeff 𝔬₁' b q₂) := by
  classical
  have := hf₁.finite_criticalPoints.to_subtype
  have := hg₁.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₁)
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E') g₁)
  rw [← finsum_comp_equiv
    (criticalPointsCompFstAddCompSndEquiv f₁ g₁ hX₁.mdifferentiable
      hY₁.mdifferentiable).symm]
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
    hX₁s.signedMorseBoundaryCoeff_prod hf₁ hg₁ 𝔬₁ 𝔬₁' hY₁s,
    signedMorseDiagonalCoeff_prod hX₀ hX₁ hX₂ hY₀ hY₁ hY₂ hf₀ hg₀, mul_add, mul_ite, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    linear_combination
      (hX₀.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p₁ q₁ r₁ *
          hY₀.signedMorseDiagonalCoeff hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' p₂ b r₂ *
            (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q₁) *
        neg_one_pow_mul_morseIndex_mul_signedMorseBoundaryCoeff (𝔬 := 𝔬₁')
          (manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁) b q₂ +
      ((-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁ * manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂) *
          hY₀.signedMorseDiagonalCoeff hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' p₂ b r₂ *
            hY₁.signedMorseBoundaryCoeff 𝔬₁' b q₂) *
        neg_one_pow_add_mul_signedMorseDiagonalCoeff (hX₀ := hX₀) (hX₁ := hX₁) (hX₂ := hX₂)
          (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (𝔬₂ := 𝔬₂) p₁ q₁ r₁

include hf₀ hg₀ hf₂ hg₂ hX₂s hY₂s in
/-- The term of the second leaf in the defect of a product: moving the boundary of the first
factor past the leaf `q₂` costs the sign `(-1) ^ ind q₂`. -/
private theorem finsum_signedMorseDiagonalCoeff_mul_signedMorseBoundaryCoeff_prod_secondLeaf :
    ∑ᶠ R', (hX₀.prod hY₀).signedMorseDiagonalCoeff (hX₁.prod hY₁) (hX₂.prod hY₂)
          (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
          (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable)
          (𝔬₂.prod 𝔬₂' hX₂.mdifferentiable hY₂.mdifferentiable)
          ((criticalPointsCompFstAddCompSndEquiv f₀ g₀ hX₀.mdifferentiable hY₀.mdifferentiable).symm
            (p₁, p₂))
          ((criticalPointsCompFstAddCompSndEquiv f₁ g₁ hX₁.mdifferentiable hY₁.mdifferentiable).symm
            (q₁, q₂)) R' *
        (hX₂.prod hY₂).signedMorseBoundaryCoeff
          (𝔬₂.prod 𝔬₂' hX₂.mdifferentiable hY₂.mdifferentiable) R'
          ((criticalPointsCompFstAddCompSndEquiv f₂ g₂ hX₂.mdifferentiable hY₂.mdifferentiable).symm
            (r₁, r₂)) =
      (-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁ * manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂) *
        ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂ *
            hY₀.signedMorseDiagonalCoeff hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' p₂ q₂ r₂ *
            ∑ᶠ a, hX₀.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p₁ q₁ a *
              hX₂.signedMorseBoundaryCoeff 𝔬₂ a r₁ +
          (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁ *
            hX₀.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p₁ q₁ r₁ *
              ∑ᶠ b, hY₀.signedMorseDiagonalCoeff hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' p₂ q₂ b *
                hY₂.signedMorseBoundaryCoeff 𝔬₂' b r₂) := by
  classical
  have := hf₂.finite_criticalPoints.to_subtype
  have := hg₂.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₂)
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E') g₂)
  rw [← finsum_comp_equiv
    (criticalPointsCompFstAddCompSndEquiv f₂ g₂ hX₂.mdifferentiable
      hY₂.mdifferentiable).symm]
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
    hX₂s.signedMorseBoundaryCoeff_prod hf₂ hg₂ 𝔬₂ 𝔬₂' hY₂s,
    signedMorseDiagonalCoeff_prod hX₀ hX₁ hX₂ hY₀ hY₁ hY₂ hf₀ hg₀, mul_add, mul_ite, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    linear_combination
      (hX₀.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p₁ q₁ a *
          hY₀.signedMorseDiagonalCoeff hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' p₂ q₂ r₂) *
        neg_one_pow_morseIndex_mul_mul_signedMorseBoundaryCoeff (𝔬 := 𝔬₂)
          (manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂) a r₁
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring

include hf₀ hf₁ hf₂ hg₀ hg₁ hg₂ hX₀s hX₁s hX₂s hY₀s hY₁s hY₂s in
/-- **The defects of the integral Morse diagonal of a product.** For Morse–Smale pseudo-gradients
and the product orientation data, the defect of the chain-map identity of the integral Morse
diagonal of the product at `(p₁, p₂)`, `(q₁, q₂)` and `(r₁, r₂)` is
`(-1) ^ (ind r₁ * ind q₂) (D₁ Δ₂ + (-1) ^ ind p₁ Δ₁ D₂)`, where `Δ₁ = Δ(p₁, q₁, r₁)` and
`Δ₂ = Δ(p₂, q₂, r₂)` are the coefficients and `D₁` and `D₂` the defects
(`signedMorseDiagonalDefect`) of the diagonals of the factors at the same critical points. This is
the Leibniz rule for the Koszul differentials of the tensor products. -/
theorem signedMorseDiagonalDefect_prod :
    (hX₀.prod hY₀).signedMorseDiagonalDefect (hX₁.prod hY₁) (hX₂.prod hY₂)
        (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
        (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable)
        (𝔬₂.prod 𝔬₂' hX₂.mdifferentiable hY₂.mdifferentiable)
        ((criticalPointsCompFstAddCompSndEquiv f₀ g₀ hX₀.mdifferentiable hY₀.mdifferentiable).symm
          (p₁, p₂))
        ((criticalPointsCompFstAddCompSndEquiv f₁ g₁ hX₁.mdifferentiable hY₁.mdifferentiable).symm
          (q₁, q₂))
        ((criticalPointsCompFstAddCompSndEquiv f₂ g₂ hX₂.mdifferentiable hY₂.mdifferentiable).symm
          (r₁, r₂)) =
      (-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁ * manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂) *
        (hX₀.signedMorseDiagonalDefect hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p₁ q₁ r₁ *
            hY₀.signedMorseDiagonalCoeff hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' p₂ q₂ r₂ +
          (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₀ p₁ *
            hX₀.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p₁ q₁ r₁ *
              hY₀.signedMorseDiagonalDefect hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' p₂ q₂ r₂) := by
  have hA := finsum_signedMorseBoundaryCoeff_mul_signedMorseDiagonalCoeff_prod
    (hX₀ := hX₀) (hX₁ := hX₁) (hX₂ := hX₂) (hY₀ := hY₀) (hY₁ := hY₁)
    (hY₂ := hY₂) (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (𝔬₂ := 𝔬₂) (𝔬₀' := 𝔬₀') (𝔬₁' := 𝔬₁') (𝔬₂' := 𝔬₂')
    hf₀ hg₀ hX₀s hY₀s p₁ q₁ r₁ p₂ q₂ r₂
  have hB := finsum_signedMorseDiagonalCoeff_mul_signedMorseBoundaryCoeff_prod_firstLeaf
    (hX₀ := hX₀) (hX₁ := hX₁) (hX₂ := hX₂) (hY₀ := hY₀) (hY₁ := hY₁)
    (hY₂ := hY₂) (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (𝔬₂ := 𝔬₂) (𝔬₀' := 𝔬₀') (𝔬₁' := 𝔬₁') (𝔬₂' := 𝔬₂')
    hf₀ hf₁ hg₀ hg₁ hX₁s hY₁s p₁ q₁ r₁ p₂ q₂ r₂
  have hC := finsum_signedMorseDiagonalCoeff_mul_signedMorseBoundaryCoeff_prod_secondLeaf
    (hX₀ := hX₀) (hX₁ := hX₁) (hX₂ := hX₂) (hY₀ := hY₀) (hY₁ := hY₁)
    (hY₂ := hY₂) (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (𝔬₂ := 𝔬₂) (𝔬₀' := 𝔬₀') (𝔬₁' := 𝔬₁') (𝔬₂' := 𝔬₂')
    hf₀ hf₂ hg₀ hg₂ hX₂s hY₂s p₁ q₁ r₁ p₂ q₂ r₂
  have hind₁ : manifoldMorseIndex 𝓘(ℝ, E × E') (f₁ ∘ Prod.fst + g₁ ∘ Prod.snd)
      ((criticalPointsCompFstAddCompSndEquiv f₁ g₁ hX₁.mdifferentiable hY₁.mdifferentiable).symm
        (q₁, q₂) : M × N) =
        manifoldMorseIndex 𝓘(ℝ, E) f₁ q₁ + manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂ :=
    manifoldMorseIndex_criticalPointsCompFstAddCompSndEquiv_symm
      (hf₁.contMDiff.of_le (by norm_num)) (hg₁.contMDiff.of_le (by norm_num)) q₁ q₂
  -- As in `signedMorseBoundaryCoeff_prod`, the defect of the product is unfolded through `Eq.trans`
  -- rather than `rw`.
  refine (signedMorseDiagonalDefect_def ..).trans ?_
  rw [hA, hB, hC, hind₁, signedMorseDiagonalDefect_def, signedMorseDiagonalDefect_def]
  set C₁ := ∑ᶠ a, hX₀.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p₁ q₁ a *
    hX₂.signedMorseBoundaryCoeff 𝔬₂ a r₁
  set C₂ := ∑ᶠ b, hY₀.signedMorseDiagonalCoeff hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' p₂ q₂ b *
    hY₂.signedMorseBoundaryCoeff 𝔬₂' b r₂
  set s := (-1 : ℤ) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₂ r₁ * manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂)
  -- Up to the sign of `Δ(p₁, q₁, r₁)` and `((-1) ^ ind q₂) ^ 2 = 1`, both sides agree.
  have hsq : (-1 : ℤ) ^ manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂ *
      (-1) ^ manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂ = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination
    (-s * (-1) ^ manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂ * C₂) *
      neg_one_pow_add_mul_signedMorseDiagonalCoeff (hX₀ := hX₀) (hX₁ := hX₁) (hX₂ := hX₂)
        (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (𝔬₂ := 𝔬₂) p₁ q₁ r₁ +
    (-s * (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q₁ *
      hY₀.signedMorseDiagonalCoeff hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' p₂ q₂ r₂ * C₁) * hsq

include hf₀ hf₁ hf₂ hg₀ hg₁ hg₂ hX₀s hX₁s hX₂s hY₀s hY₁s hY₂s

/-- **The Leibniz rule for the integral Morse diagonal of a product.** For Morse–Smale
pseudo-gradients, the product orientation data and a commutative ring `R`, if the integral Morse
diagonals of `(X₀; X₁, X₂)` on `M` and of `(Y₀; Y₁, Y₂)` on `N` are chain maps for the Koszul
differentials, `Δ ∘ ∂₀ = (∂₁ ⊗ 1 + ε₁ ⊗ ∂₂) ∘ Δ`, then so is the integral Morse diagonal of the
product fields `((X₀, Y₀); (X₁, Y₁), (X₂, Y₂))` on `M × N`. By
`signedMorseCupProduct_comp_signedMorseBoundary_eq_iff_signedMorseDiagonalMap_comp_eq`, the
integral Morse cup product of the product data then satisfies the graded Leibniz rule, and it
descends to Morse cohomology (`signedMorseCohomologyCupProduct`). -/
theorem signedMorseDiagonalMap_comp_signedMorseBoundary_prod (R : Type*) [CommRing R]
    (hΔX : hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R ∘ₗ
        hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
      ((hX₁.signedMorseBoundary 𝔬₁ hf₁ R).rTensor (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) +
          TensorProduct.map
            (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
              (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap
            (hX₂.signedMorseBoundary 𝔬₂ hf₂ R)) ∘ₗ
        hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R)
    (hΔY : hY₀.signedMorseDiagonalMap hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' hg₁ hg₂ R ∘ₗ
        hY₀.signedMorseBoundary 𝔬₀' hg₀ R =
      ((hY₁.signedMorseBoundary 𝔬₁' hg₁ R).rTensor (criticalPoints 𝓘(ℝ, E') g₂ →₀ R) +
          TensorProduct.map
            (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E') g₁ ↦
              (-1) ^ manifoldMorseIndex 𝓘(ℝ, E') g₁ q).toLinearMap
            (hY₂.signedMorseBoundary 𝔬₂' hg₂ R)) ∘ₗ
        hY₀.signedMorseDiagonalMap hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' hg₁ hg₂ R) :
    (hX₀.prod hY₀).signedMorseDiagonalMap (hX₁.prod hY₁) (hX₂.prod hY₂)
        (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
        (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable)
        (𝔬₂.prod 𝔬₂' hX₂.mdifferentiable hY₂.mdifferentiable)
        (hf₁.comp_fst_add_comp_snd_chartedSpaceProd hg₁)
        (hf₂.comp_fst_add_comp_snd_chartedSpaceProd hg₂) R ∘ₗ
        (hX₀.prod hY₀).signedMorseBoundary (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
          (hf₀.comp_fst_add_comp_snd_chartedSpaceProd hg₀) R =
      (((hX₁.prod hY₁).signedMorseBoundary (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable)
            (hf₁.comp_fst_add_comp_snd_chartedSpaceProd hg₁) R).rTensor
            (criticalPoints 𝓘(ℝ, E × E') (f₂ ∘ Prod.fst + g₂ ∘ Prod.snd) →₀ R) +
          TensorProduct.map
            (Finsupp.signEquiv (A := R) R
              fun q : criticalPoints 𝓘(ℝ, E × E') (f₁ ∘ Prod.fst + g₁ ∘ Prod.snd) ↦
                (-1) ^ manifoldMorseIndex 𝓘(ℝ, E × E') (f₁ ∘ Prod.fst + g₁ ∘ Prod.snd)
                  (q : M × N)).toLinearMap
            ((hX₂.prod hY₂).signedMorseBoundary
              (𝔬₂.prod 𝔬₂' hX₂.mdifferentiable hY₂.mdifferentiable)
              (hf₂.comp_fst_add_comp_snd_chartedSpaceProd hg₂) R)) ∘ₗ
        (hX₀.prod hY₀).signedMorseDiagonalMap (hX₁.prod hY₁) (hX₂.prod hY₂)
          (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
          (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable)
          (𝔬₂.prod 𝔬₂' hX₂.mdifferentiable hY₂.mdifferentiable)
          (hf₁.comp_fst_add_comp_snd_chartedSpaceProd hg₁)
          (hf₂.comp_fst_add_comp_snd_chartedSpaceProd hg₂) R := by
  rw [signedMorseDiagonalMap_comp_signedMorseBoundary_eq_iff_signedMorseDiagonalDefect] at hΔX hΔY
  -- As for the defects, the characterization of chain maps is applied to the product data through
  -- `Iff.mpr` rather than `rw`.
  refine (signedMorseDiagonalMap_comp_signedMorseBoundary_eq_iff_signedMorseDiagonalDefect _ _
    _).2 fun P Q R' ↦ ?_
  obtain ⟨⟨p₁, p₂⟩, rfl⟩ := (criticalPointsCompFstAddCompSndEquiv f₀ g₀
    hX₀.mdifferentiable hY₀.mdifferentiable).symm.surjective P
  obtain ⟨⟨q₁, q₂⟩, rfl⟩ := (criticalPointsCompFstAddCompSndEquiv f₁ g₁
    hX₁.mdifferentiable hY₁.mdifferentiable).symm.surjective Q
  obtain ⟨⟨r₁, r₂⟩, rfl⟩ := (criticalPointsCompFstAddCompSndEquiv f₂ g₂
    hX₂.mdifferentiable hY₂.mdifferentiable).symm.surjective R'
  rw [signedMorseDiagonalDefect_prod hf₀ hf₁ hf₂ hg₀ hg₁ hg₂ hX₀s hX₁s hX₂s hY₀s hY₁s hY₂s]
  push_cast
  rw [hΔX, hΔY]
  ring

end Leibniz

end IsAdaptedPseudoGradient

end TauCeti
