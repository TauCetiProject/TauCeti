/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Sign
public import TauCeti.Geometry.Manifold.Morse.Boundary.Prod.Integral
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Geometry.Manifold.TangentCone.Prod

/-!
# Signed pair counts of a product manifold

Let `M` and `N` be compact boundaryless manifolds. On `M`, let `f₀` and `f₁` be Morse functions
with pseudo-gradients `X₀` and `X₁` adapted to them and orientation data `𝔬₀` and `𝔬₁`; on `N`,
likewise `g₀`, `g₁`, `Y₀`, `Y₁`, `𝔬₀'` and `𝔬₁'`. On `M × N` the separated sums
`fᵢ ∘ Prod.fst + gᵢ ∘ Prod.snd` carry the product fields `(Xᵢ, Yᵢ)`
(`TauCeti.IsAdaptedPseudoGradient.prod`) and the product orientation data
(`TauCeti.MorseOrientation.prod`), which orient the unstable manifold of `(p₁, p₂)` by that of
`p₁` followed by that of `p₂`. This file computes the signed pair counts
(`TauCeti.IsAdaptedPseudoGradient.signedPairCoeff`) of the pair of product fields from those of
the two pairs `(X₀, X₁)` and `(Y₀, Y₁)`. The integral continuation maps are signed pair maps
(`TauCeti.IsAdaptedPseudoGradient.signedContinuationMap_eq_comp_signedPairMap`), so this is the
product formula for the chain maps comparing two Morse data on a product.

**Intersections.** The unstable and stable manifolds of a product field are the products of those
of the factors (`TauCeti.IsAdaptedPseudoGradient.unstableSet_prod`), so

`W^u(p₁, p₂) ∩ W^s(q₁, q₂) = (W^u(p₁) ∩ W^s(q₁)) × (W^u(p₂) ∩ W^s(q₂))`

(`TauCeti.IsAdaptedPseudoGradient.unstableSet_inter_stableSet_prod`), and the product of two
Morse–Smale pairs is a Morse–Smale pair
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.prod`).

**Signs.** The unstable frames and the normal coordinates of the product are the products of
those of the factors (`TauCeti.Geometry.Manifold.Morse.Stable.Prod`), so at a point `(y₁, y₂)` of
the intersection the comparison map of the product is the product of the comparison maps
`C₁ : V(p₁) → V(q₁)` and `C₂ : V(p₂) → V(q₂)` of the factors
(`TauCeti.IsAdaptedPseudoGradient.pairComparison_prod`). Unlike the Y-shaped flow lines of the
Morse diagonal (`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Prod`), no coordinates change
places: the product orientation `op₁ × op₂` at the source goes to `oq₁ × oq₂` at the target factor
by factor, and there is no Koszul sign. The sign of `(y₁, y₂)` is

`ε(y₁, y₂) = ε(y₁) ε(y₂)`

(`TauCeti.IsAdaptedPseudoGradient.pairSign_prod`), and the signed counts and the coefficients of
the signed pair maps satisfy the same formula
(`TauCeti.IsAdaptedPseudoGradient.signedPairCount_prod`,
`TauCeti.IsAdaptedPseudoGradient.signedPairCoeff_prod`). When the indices of one factor differ,
`ind p₁ ≠ ind q₁`, while `ind (p₁, p₂) = ind (q₁, q₂)`, the comparison map of that factor is not an
isomorphism for reasons of dimension
(`TauCeti.IsAdaptedPseudoGradient.manifoldMorseIndex_eq_of_bijective_pairComparison`), so the
coefficient of the product vanishes, as the formula says. No transversality is assumed: the
formulas hold for the counts of `TauCeti.IsAdaptedPseudoGradient.signedPairCount` as defined.

**The signed pair map of a product.** Under the identification of the Morse chains of a separated
sum with the tensor product of the chains of the summands (`TauCeti.morseChainProdEquiv`), the
signed pair map of the product is the tensor product of the signed pair maps of the factors, over
every commutative ring
(`TauCeti.IsAdaptedPseudoGradient.morseChainProdEquiv_comp_signedPairMap`): on chains,
`P (c ⊗ d) = P₁ c ⊗ P₂ d`. In particular, when one factor keeps a single Morse–Smale
pseudo-gradient, the signed pair map of the product is the identity on that factor tensored with
the signed pair map of the other
(`IsMorseSmale.morseChainProdEquiv_comp_signedPairMap_prod_self_left` and
`IsMorseSmale.morseChainProdEquiv_comp_signedPairMap_prod_self_right`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`). This compares, for instance, the separated sums
`f ∘ Prod.fst + g₀ ∘ Prod.snd` and `f ∘ Prod.fst + g₁ ∘ Prod.snd` through a comparison of `g₀` with
`g₁` alone.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `unstableSet_inter_stableSet_prod`, `IsMorseSmalePair.prod`: the intersections of a product of
  pairs, and its Morse–Smale condition.
* `pairComparison_prod`, `bijective_pairComparison_prod_iff`: the comparison maps of a product.
* `pairSign_prod`, `signedPairCount_prod`: the signs and signed counts of a product.
* `signedPairCoeff_prod`: the coefficients of the signed pair map of a product.
* `morseChainProdEquiv_comp_signedPairMap`, `signedPairMap_morseChainProdEquiv_symm_tmul`: the
  signed pair map of a product is the tensor product of the signed pair maps of the factors.
* `IsMorseSmale.morseChainProdEquiv_comp_signedPairMap_prod_self_left`,
  `IsMorseSmale.morseChainProdEquiv_comp_signedPairMap_prod_self_right`: a factor with a single
  Morse–Smale pseudo-gradient contributes the identity.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3, Exercise 2 (the Morse complex of a product) and §4.1
  (continuation maps and their coefficients over `ℤ`).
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

namespace IsAdaptedPseudoGradient

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ E'] [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]
  {f₀ f₁ : M → ℝ} {g₀ g₁ : N → ℝ} {X₀ X₁ : (z : M) → TangentSpace 𝓘(ℝ, E) z}
  {Y₀ Y₁ : (z : N) → TangentSpace 𝓘(ℝ, E') z} {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {hY₀ : IsAdaptedPseudoGradient g₀ Y₀}
  {hY₁ : IsAdaptedPseudoGradient g₁ Y₁}

/-! ### Intersections -/

/-- **The intersections of a product of pairs are the products of the intersections**:
`W^u(p₁, p₂) ∩ W^s(q₁, q₂) = (W^u(p₁) ∩ W^s(q₁)) × (W^u(p₂) ∩ W^s(q₂))`. -/
theorem unstableSet_inter_stableSet_prod (a b : M × N) :
    (hX₀.prod hY₀).flow.unstableSet a ∩ (hX₁.prod hY₁).flow.stableSet b =
      (hX₀.flow.unstableSet a.1 ∩ hX₁.flow.stableSet b.1) ×ˢ
        (hY₀.flow.unstableSet a.2 ∩ hY₁.flow.stableSet b.2) := by
  rw [hX₀.unstableSet_prod hY₀, hX₁.stableSet_prod hY₁, prod_inter_prod]

/-- **The product of two Morse–Smale pairs is a Morse–Smale pair.** If the unstable manifolds of
`X₀` meet the stable manifolds of `X₁` transversally, and likewise for `Y₀` and `Y₁`, then so do
those of the product fields `(X₀, Y₀)` and `(X₁, Y₁)`, since they are the products of those of the
factors. -/
theorem IsMorseSmalePair.prod (hX : IsMorseSmalePair hX₀ hX₁) (hY : IsMorseSmalePair hY₀ hY₁) :
    IsMorseSmalePair (hX₀.prod hY₀) (hX₁.prod hY₁) := by
  -- The product fields have their tangent spaces for the product model, so the unfolding is
  -- applied through `Iff.mpr` rather than `rw`.
  refine isMorseSmalePair_iff.2 fun a b y hy ↦ ?_
  obtain ⟨y₁, y₂⟩ := y
  obtain ⟨hy₁, hy₂⟩ := (Set.ext_iff.1 (unstableSet_inter_stableSet_prod (hX₀ := hX₀)
    (hX₁ := hX₁) (hY₀ := hY₀) (hY₁ := hY₁) a b) _).1 hy
  rw [hX₀.unstableSet_prod hY₀, hX₁.stableSet_prod hY₁, eq_top_iff, ← Submodule.prod_top,
    ← hX.span_mtangentConeAt_sup_eq_top hy₁, ← hY.span_mtangentConeAt_sup_eq_top hy₂,
    ← Submodule.prod_sup_prod, modelWithCornersSelf_prod]
  exact sup_le_sup (prod_span_mtangentConeAt_le (subset_closure hy₁.1) (subset_closure hy₂.1))
    (prod_span_mtangentConeAt_le (subset_closure hy₁.2) (subset_closure hy₂.2))

/-! ### Comparison maps -/

section Comparison

variable {p₁ q₁ : M} {p₂ q₂ : N} {φp : MorseChart E f₀ p₁} {φq : MorseChart E f₁ q₁}
  {ψp : MorseChart E' g₀ p₂} {ψq : MorseChart E' g₁ q₂}
  (hφp : ∀ z ∈ φp.toChart.source, φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart z (X₀ z)) =
    fun i ↦ -(φp.weight i * φp.coord (φp.toChart z) i))
  (hφq : ∀ z ∈ φq.toChart.source, φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart z (X₁ z)) =
    fun i ↦ -(φq.weight i * φq.coord (φq.toChart z) i))
  (hψp : ∀ z ∈ ψp.toChart.source, ψp.coord (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') ψp.toChart z (Y₀ z)) =
    fun i ↦ -(ψp.weight i * ψp.coord (ψp.toChart z) i))
  (hψq : ∀ z ∈ ψq.toChart.source, ψq.coord (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') ψq.toChart z (Y₁ z)) =
    fun i ↦ -(ψq.weight i * ψq.coord (ψq.toChart z) i))
include hφp hφq hψp hψq

/-- **The comparison map of a product.** At a point `(y₁, y₂)` of
`(W^u(p₁) ∩ W^s(q₁)) × (W^u(p₂) ∩ W^s(q₂))`, the comparison map of the product charts sends the pair
`(a, b)` of coordinates of negative weight to the pair of the comparisons of `a` along `M` and of
`b` along `N`. -/
theorem pairComparison_prod (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hg₀ : IsMorse 𝓘(ℝ, E') g₀) {y₁ : M}
    {y₂ : N} (hy₁ : y₁ ∈ hX₀.flow.unstableSet p₁ ∩ hX₁.flow.stableSet q₁)
    (hy₂ : y₂ ∈ hY₀.flow.unstableSet p₂ ∩ hY₁.flow.stableSet q₂) (a : {i // φp.weight i < 0} → ℝ)
    (b : {j // ψp.weight j < 0} → ℝ) :
    (hX₀.prod hY₀).pairComparison (hX₁.prod hY₁) (φp.prod ψp) (φq.prod ψq) (y₁, y₂)
        ((φp.prodNegativeEquiv ψp).symm (a, b)) =
      (φq.prodNegativeEquiv ψq).symm
        (hX₀.pairComparison hX₁ φp φq y₁ a, hY₀.pairComparison hY₁ ψp ψq y₂ b) := by
  have hF := unstableFrame_prod_prodNegativeEquiv_symm (hX := hX₀) (hY := hY₀) hφp hψp hf₀ hg₀
    hy₁.1 hy₂.1 a b
  -- The product fields have their tangent spaces for the product model, so `rw` cannot rewrite
  -- inside terms involving them; `congrArg` and `Eq.trans` transport the formulas.
  refine ((hX₀.prod hY₀).pairComparison_apply (hX₁.prod hY₁) (φp.prod ψp) (φq.prod ψq) (y₁, y₂)
    ((φp.prodNegativeEquiv ψp).symm (a, b))).trans ?_
  refine (φq.prodNegativeEquiv ψq).injective ?_
  refine (congrArg (fun v ↦ φq.prodNegativeEquiv ψq
    ((hX₁.prod hY₁).stableNormal (φq.prod ψq) (y₁, y₂) v)) hF).trans ?_
  rw [prodNegativeEquiv_stableNormal_prod hφq hψq hy₁.2 hy₂.2, LinearEquiv.apply_symm_apply,
    pairComparison_apply, pairComparison_apply]

/-- **The comparison map of a product is an isomorphism exactly when those of the factors are.** -/
theorem bijective_pairComparison_prod_iff (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hg₀ : IsMorse 𝓘(ℝ, E') g₀)
    {y₁ : M} {y₂ : N} (hy₁ : y₁ ∈ hX₀.flow.unstableSet p₁ ∩ hX₁.flow.stableSet q₁)
    (hy₂ : y₂ ∈ hY₀.flow.unstableSet p₂ ∩ hY₁.flow.stableSet q₂) :
    Bijective ((hX₀.prod hY₀).pairComparison (hX₁.prod hY₁) (φp.prod ψp) (φq.prod ψq) (y₁, y₂)) ↔
      Bijective (hX₀.pairComparison hX₁ φp φq y₁) ∧
        Bijective (hY₀.pairComparison hY₁ ψp ψq y₂) := by
  have h : ⇑((hX₀.prod hY₀).pairComparison (hX₁.prod hY₁) (φp.prod ψp) (φq.prod ψq) (y₁, y₂)) =
      (φq.prodNegativeEquiv ψq).symm ∘ Prod.map (hX₀.pairComparison hX₁ φp φq y₁)
        (hY₀.pairComparison hY₁ ψp ψq y₂) ∘ φp.prodNegativeEquiv ψp := by
    funext v
    obtain ⟨⟨a, b⟩, rfl⟩ := (φp.prodNegativeEquiv ψp).symm.surjective v
    rw [pairComparison_prod hφp hφq hψp hψq hf₀ hg₀ hy₁ hy₂ a b]
    simp
  rw [h, (φq.prodNegativeEquiv ψq).symm.bijective.of_comp_iff',
    Bijective.of_comp_iff _ (φp.prodNegativeEquiv ψp).bijective, Prod.map_bijective]

/-- **The signs of a product.** At a point `(y₁, y₂)` of
`(W^u(p₁) ∩ W^s(q₁)) × (W^u(p₂) ∩ W^s(q₂))`, for the product orientations at the source and at the
target, the sign is the product of the signs of `y₁` and of `y₂`: the comparison map of the product
is the product of the comparison maps of the factors, which carries a product orientation to the
product of the transported orientations. -/
theorem pairSign_prod (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hg₀ : IsMorse 𝓘(ℝ, E') g₀) {y₁ : M} {y₂ : N}
    (hy₁ : y₁ ∈ hX₀.flow.unstableSet p₁ ∩ hX₁.flow.stableSet q₁)
    (hy₂ : y₂ ∈ hY₀.flow.unstableSet p₂ ∩ hY₁.flow.stableSet q₂)
    {op₁ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p₁))}
    {oq₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q₁))}
    {op₂ : Orientation ℝ ({i // ψp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E') g₀ p₂))}
    {oq₂ : Orientation ℝ ({i // ψq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂))}
    (h₁ : manifoldMorseIndex 𝓘(ℝ, E) f₀ p₁ = manifoldMorseIndex 𝓘(ℝ, E) f₁ q₁)
    (h₂ : manifoldMorseIndex 𝓘(ℝ, E') g₀ p₂ = manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂)
    (hPQ : manifoldMorseIndex 𝓘(ℝ, E × E') (f₀ ∘ Prod.fst + g₀ ∘ Prod.snd) (p₁, p₂) =
      manifoldMorseIndex 𝓘(ℝ, E × E') (f₁ ∘ Prod.fst + g₁ ∘ Prod.snd) (q₁, q₂)) :
    (hX₀.prod hY₀).pairSign (hX₁.prod hY₁) (φp.prod ψp) (φq.prod ψq)
        (φp.prodOrientation ψp op₁ op₂) (φq.prodOrientation ψq oq₁ oq₂) hPQ (y₁, y₂) =
      hX₀.pairSign hX₁ φp φq op₁ oq₁ h₁ y₁ * hY₀.pairSign hY₁ ψp ψq op₂ oq₂ h₂ y₂ := by
  by_cases hC : Bijective (hX₀.pairComparison hX₁ φp φq y₁) ∧
    Bijective (hY₀.pairComparison hY₁ ψp ψq y₂)
  swap
  · -- Where a factor is not an isomorphism, neither is the product, and both sides vanish.
    rw [pairSign_of_not_bijective
      ((bijective_pairComparison_prod_iff hφp hφq hψp hψq hf₀ hg₀ hy₁ hy₂).not.2 hC)]
    rcases not_and_or.1 hC with hC₁ | hC₂
    · rw [pairSign_of_not_bijective hC₁, zero_mul]
    · rw [pairSign_of_not_bijective hC₂, mul_zero]
  obtain ⟨hC₁, hC₂⟩ := hC
  obtain ⟨u₁, hu₁, hmap₁⟩ := exists_pairSign_eq_and_map_eq (op := op₁) (oq := oq₁) (hpq := h₁) hC₁
  obtain ⟨u₂, hu₂, hmap₂⟩ := exists_pairSign_eq_and_map_eq (op := op₂) (oq := oq₂) (hpq := h₂) hC₂
  set L₁ := LinearEquiv.ofBijective _ hC₁
  set L₂ := LinearEquiv.ofBijective _ hC₂
  -- The comparison map of the product, as a composite of linear equivalences: the comparison maps
  -- of the factors, read in the coordinates of negative weight of the product charts.
  set LP := (φp.prodNegativeEquiv ψp).trans ((L₁.prodCongr L₂).trans (φq.prodNegativeEquiv ψq).symm)
  have hLP (v) : LP v = (hX₀.prod hY₀).pairComparison (hX₁.prod hY₁) (φp.prod ψp) (φq.prod ψq)
      (y₁, y₂) v := by
    obtain ⟨⟨a, b⟩, rfl⟩ := (φp.prodNegativeEquiv ψp).symm.surjective v
    rw [pairComparison_prod hφp hφq hψp hψq hf₀ hg₀ hy₁ hy₂ a b]
    simp [LP, L₁, L₂]
  rw [hu₁, hu₂, ← Units.val_mul]
  refine pairSign_eq_of_map_eq LP hLP ?_
  -- Along the factors `L₁` and `L₂` of `LP`, the comparison maps scale the orientations by `u₁`
  -- and `u₂`; the product orientation at the target is read back through the coordinates of the
  -- factors.
  rw [← (Orientation.map _ (φq.prodNegativeEquiv ψq)).symm_apply_apply
    (φq.prodOrientation ψq oq₁ oq₂)]
  simp only [LP, Orientation.map_trans, MorseChart.map_prodNegativeEquiv_prodOrientation,
    Orientation.map_reindex, Orientation.map_prod, hmap₁, hmap₂, Orientation.map_symm,
    Orientation.prod_units_smul_left, Orientation.prod_units_smul_right,
    Orientation.reindex_units_smul, Orientation.map_units_smul, Orientation.prod_reindex_finCongr,
    Orientation.reindex_finCongr_reindex_finCongr, smul_smul, map_mul]
  exact congrArg (· • _) (mul_comm _ _)

/-- **The signed counts of a product.** For the product orientations at the source and at the
target, the signed count of a product of pairs is the product of the signed counts of the factors.
No finiteness is assumed: when a factor has infinitely many points of nonzero sign, both sides are
`0`. -/
theorem signedPairCount_prod (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hg₀ : IsMorse 𝓘(ℝ, E') g₀)
    (op₁ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p₁)))
    (oq₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q₁)))
    (op₂ : Orientation ℝ ({i // ψp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E') g₀ p₂)))
    (oq₂ : Orientation ℝ ({i // ψq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂)))
    (h₁ : manifoldMorseIndex 𝓘(ℝ, E) f₀ p₁ = manifoldMorseIndex 𝓘(ℝ, E) f₁ q₁)
    (h₂ : manifoldMorseIndex 𝓘(ℝ, E') g₀ p₂ = manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂)
    (hPQ : manifoldMorseIndex 𝓘(ℝ, E × E') (f₀ ∘ Prod.fst + g₀ ∘ Prod.snd) (p₁, p₂) =
      manifoldMorseIndex 𝓘(ℝ, E × E') (f₁ ∘ Prod.fst + g₁ ∘ Prod.snd) (q₁, q₂)) :
    (hX₀.prod hY₀).signedPairCount (hX₁.prod hY₁) (φp.prod ψp) (φq.prod ψq)
        (φp.prodOrientation ψp op₁ op₂) (φq.prodOrientation ψq oq₁ oq₂) hPQ =
      hX₀.signedPairCount hX₁ φp φq op₁ oq₁ h₁ * hY₀.signedPairCount hY₁ ψp ψq op₂ oq₂ h₂ := by
  have hsign : ∀ y ∈ (hX₀.flow.unstableSet p₁ ∩ hX₁.flow.stableSet q₁) ×ˢ
      (hY₀.flow.unstableSet p₂ ∩ hY₁.flow.stableSet q₂),
      (hX₀.prod hY₀).pairSign (hX₁.prod hY₁) (φp.prod ψp) (φq.prod ψq)
          (φp.prodOrientation ψp op₁ op₂) (φq.prodOrientation ψq oq₁ oq₂) hPQ y =
        hX₀.pairSign hX₁ φp φq op₁ oq₁ h₁ y.1 * hY₀.pairSign hY₁ ψp ψq op₂ oq₂ h₂ y.2 := by
    rintro ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
    exact pairSign_prod hφp hφq hψp hψq hf₀ hg₀ hy₁ hy₂ h₁ h₂ hPQ
  -- As for the comparison maps, `Eq.trans` chains the formulas for the product fields.
  refine (signedPairCount_def ..).trans <|
    (finsum_mem_congr (unstableSet_inter_stableSet_prod (p₁, p₂) (q₁, q₂)) hsign).trans ?_
  rw [signedPairCount_def, signedPairCount_def, finsum_mem_def, finsum_mem_def, finsum_mem_def,
    TauCeti.finsum_mul_finsum]
  refine finsum_congr fun y ↦ ?_
  by_cases hy₁ : y.1 ∈ hX₀.flow.unstableSet p₁ ∩ hX₁.flow.stableSet q₁ <;>
    by_cases hy₂ : y.2 ∈ hY₀.flow.unstableSet p₂ ∩ hY₁.flow.stableSet q₂ <;>
    simp [indicator, hy₁, hy₂]

end Comparison

/-! ### The signed pair map of a product -/

section Coefficients

variable (hX₀ hX₁ hY₀ hY₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hg₀ : IsMorse 𝓘(ℝ, E') g₀)
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁) (𝔬₀' : MorseOrientation g₀ Y₀)
  (𝔬₁' : MorseOrientation g₁ Y₁)

include hf₀ hg₀

/-- When the indices of one of the factors differ, the coefficient of the product vanishes: either
the indices of the product differ too, or at every point of the intersection the comparison map of
that factor is not an isomorphism, for reasons of dimension. -/
private theorem signedPairCoeff_prod_eq_zero (p₁ : criticalPoints 𝓘(ℝ, E) f₀)
    (q₁ : criticalPoints 𝓘(ℝ, E) f₁) (p₂ : criticalPoints 𝓘(ℝ, E') g₀)
    (q₂ : criticalPoints 𝓘(ℝ, E') g₁)
    (h : ¬(manifoldMorseIndex 𝓘(ℝ, E) f₀ p₁ = manifoldMorseIndex 𝓘(ℝ, E) f₁ q₁ ∧
      manifoldMorseIndex 𝓘(ℝ, E') g₀ p₂ = manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂)) :
    (hX₀.prod hY₀).signedPairCoeff (hX₁.prod hY₁)
        (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
        (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable)
        ((criticalPointsCompFstAddCompSndEquiv f₀ g₀ hX₀.mdifferentiable hY₀.mdifferentiable).symm
          (p₁, p₂))
        ((criticalPointsCompFstAddCompSndEquiv f₁ g₁ hX₁.mdifferentiable hY₁.mdifferentiable).symm
          (q₁, q₂)) = 0 := by
  by_cases hPQ : manifoldMorseIndex 𝓘(ℝ, E × E') (f₀ ∘ Prod.fst + g₀ ∘ Prod.snd)
      ((p₁ : M), (p₂ : N)) =
    manifoldMorseIndex 𝓘(ℝ, E × E') (f₁ ∘ Prod.fst + g₁ ∘ Prod.snd) ((q₁ : M), (q₂ : N))
  swap
  · exact signedPairCoeff_eq_zero_of_morseIndex_ne (hX₀ := hX₀.prod hY₀) (hX₁ := hX₁.prod hY₁)
      (𝔬₀ := 𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
      (𝔬₁ := 𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable)
      (p := (criticalPointsCompFstAddCompSndEquiv f₀ g₀ _ _).symm (p₁, p₂))
      (q := (criticalPointsCompFstAddCompSndEquiv f₁ g₁ _ _).symm (q₁, q₂)) hPQ
  refine (signedPairCoeff_of_morseIndex_eq (hX₀ := hX₀.prod hY₀) hPQ).trans <|
    (signedPairCount_def ..).trans <| finsum_mem_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
  have hy' := (Set.ext_iff.1 (unstableSet_inter_stableSet_prod (hX₀ := hX₀) (hY₀ := hY₀)
    (hX₁ := hX₁) (hY₁ := hY₁) ((p₁ : M), (p₂ : N)) ((q₁ : M), (q₂ : N))) y).1 hy
  refine pairSign_of_not_bijective fun hb ↦ h ?_
  obtain ⟨hb₁, hb₂⟩ := (bijective_pairComparison_prod_iff (𝔬₀.coord_mfderiv_chart p₁)
    (𝔬₁.coord_mfderiv_chart q₁) (𝔬₀'.coord_mfderiv_chart p₂) (𝔬₁'.coord_mfderiv_chart q₂) hf₀ hg₀
    hy'.1 hy'.2).1 hb
  exact ⟨manifoldMorseIndex_eq_of_bijective_pairComparison hb₁,
    manifoldMorseIndex_eq_of_bijective_pairComparison hb₂⟩

/-- **The coefficients of the signed pair map of a product.** For the product orientation data,
the coefficient of `(q₁, q₂)` in the image of `(p₁, p₂)` under the signed pair map of the product
fields is the product of the coefficients of `q₁` in the image of `p₁` and of `q₂` in the image of
`p₂`. -/
theorem signedPairCoeff_prod (p₁ : criticalPoints 𝓘(ℝ, E) f₀) (q₁ : criticalPoints 𝓘(ℝ, E) f₁)
    (p₂ : criticalPoints 𝓘(ℝ, E') g₀) (q₂ : criticalPoints 𝓘(ℝ, E') g₁) :
    (hX₀.prod hY₀).signedPairCoeff (hX₁.prod hY₁)
        (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
        (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable)
        ((criticalPointsCompFstAddCompSndEquiv f₀ g₀ hX₀.mdifferentiable hY₀.mdifferentiable).symm
          (p₁, p₂))
        ((criticalPointsCompFstAddCompSndEquiv f₁ g₁ hX₁.mdifferentiable hY₁.mdifferentiable).symm
          (q₁, q₂)) =
      hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ p₁ q₁ * hY₀.signedPairCoeff hY₁ 𝔬₀' 𝔬₁' p₂ q₂ := by
  by_cases h₁ : manifoldMorseIndex 𝓘(ℝ, E) f₀ p₁ = manifoldMorseIndex 𝓘(ℝ, E) f₁ q₁
  swap
  · rw [signedPairCoeff_eq_zero_of_morseIndex_ne h₁, zero_mul]
    exact signedPairCoeff_prod_eq_zero hX₀ hX₁ hY₀ hY₁ hf₀ hg₀ 𝔬₀ 𝔬₁ 𝔬₀' 𝔬₁' p₁ q₁ p₂ q₂
      fun h ↦ h₁ h.1
  by_cases h₂ : manifoldMorseIndex 𝓘(ℝ, E') g₀ p₂ = manifoldMorseIndex 𝓘(ℝ, E') g₁ q₂
  swap
  · rw [signedPairCoeff_eq_zero_of_morseIndex_ne h₂, mul_zero]
    exact signedPairCoeff_prod_eq_zero hX₀ hX₁ hY₀ hY₁ hf₀ hg₀ 𝔬₀ 𝔬₁ 𝔬₀' 𝔬₁' p₁ q₁ p₂ q₂
      fun h ↦ h₂ h.2
  -- The Morse index of a separated sum is the sum of the indices, read off the Morse charts.
  have hind {f : M → ℝ} {g : N → ℝ} {x : M} {y : N} (φ : MorseChart E f x)
      (ψ : MorseChart E' g y) := manifoldMorseIndex_comp_fst_add_comp_snd_chartedSpaceProd
    (p := (x, y)) ((φ.contMDiffAt φ.mem_source).of_le (by simp))
    ((ψ.contMDiffAt ψ.mem_source).of_le (by simp))
  have hPQ : manifoldMorseIndex 𝓘(ℝ, E × E') (f₀ ∘ Prod.fst + g₀ ∘ Prod.snd) ((p₁ : M), (p₂ : N)) =
      manifoldMorseIndex 𝓘(ℝ, E × E') (f₁ ∘ Prod.fst + g₁ ∘ Prod.snd) ((q₁ : M), (q₂ : N)) := by
    rw [hind (𝔬₀.chart p₁) (𝔬₀'.chart p₂), hind (𝔬₁.chart q₁) (𝔬₁'.chart q₂), h₁, h₂]
  rw [signedPairCoeff_of_morseIndex_eq h₁, signedPairCoeff_of_morseIndex_eq h₂]
  -- The charts and orientations of the product orientation data at `(p₁, p₂)` are the products of
  -- those of the factors (`TauCeti.MorseOrientation.prod_chart`,
  -- `TauCeti.MorseOrientation.prod_orientation`, both by `rfl`).
  exact (signedPairCoeff_of_morseIndex_eq (hX₀ := hX₀.prod hY₀) hPQ).trans <|
    signedPairCount_prod (𝔬₀.coord_mfderiv_chart p₁) (𝔬₁.coord_mfderiv_chart q₁)
      (𝔬₀'.coord_mfderiv_chart p₂) (𝔬₁'.coord_mfderiv_chart q₂) hf₀ hg₀ _ _ _ _ h₁ h₂ hPQ

variable (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hg₁ : IsMorse 𝓘(ℝ, E') g₁) (R : Type*) [CommRing R]

/-- **The signed pair map of a product is the tensor product of the signed pair maps.** For the
product orientation data and any commutative ring `R`, under the identifications of the Morse
chains of the separated sums with the tensor products of the chains of the summands, the signed
pair map of the product fields is `P₁ ⊗ P₂`, the tensor product of the signed pair maps of
`(X₀, X₁)` and of `(Y₀, Y₁)`. -/
theorem morseChainProdEquiv_comp_signedPairMap :
    (morseChainProdEquiv f₁ g₁ R hX₁.mdifferentiable hY₁.mdifferentiable).toLinearMap ∘ₗ
        (hX₀.prod hY₀).signedPairMap (hX₁.prod hY₁)
          (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
          (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable)
          (hf₁.comp_fst_add_comp_snd_chartedSpaceProd hg₁) R =
      TensorProduct.map (hX₀.signedPairMap hX₁ 𝔬₀ 𝔬₁ hf₁ R)
          (hY₀.signedPairMap hY₁ 𝔬₀' 𝔬₁' hg₁ R) ∘ₗ
        (morseChainProdEquiv f₀ g₀ R hX₀.mdifferentiable hY₀.mdifferentiable).toLinearMap := by
  -- Compare both sides on the basis vectors, coefficient by coefficient after returning to the
  -- chains of the separated sum.
  refine Finsupp.lhom_ext' fun P ↦ LinearMap.ext_ring ?_
  obtain ⟨⟨p₁, p₂⟩, rfl⟩ := (criticalPointsCompFstAddCompSndEquiv f₀ g₀ hX₀.mdifferentiable
    hY₀.mdifferentiable).symm.surjective P
  refine (morseChainProdEquiv f₁ g₁ R hX₁.mdifferentiable hY₁.mdifferentiable).symm.injective
    (Finsupp.ext fun Q ↦ ?_)
  obtain ⟨⟨q₁, q₂⟩, rfl⟩ := (criticalPointsCompFstAddCompSndEquiv f₁ g₁ hX₁.mdifferentiable
    hY₁.mdifferentiable).symm.surjective Q
  -- As for the coefficients, the signed pair map of the product is evaluated through `Eq.trans`
  -- rather than `rw`.
  refine (congrArg (fun c ↦ c
      ((criticalPointsCompFstAddCompSndEquiv f₁ g₁ hX₁.mdifferentiable hY₁.mdifferentiable).symm
        (q₁, q₂)))
    ((morseChainProdEquiv f₁ g₁ R _ _).symm_apply_apply _)).trans <|
    (signedPairMap_single_apply (hX₀ := hX₀.prod hY₀)
      (hf₁.comp_fst_add_comp_snd_chartedSpaceProd hg₁) _ _ _).trans ?_
  rw [one_mul, signedPairCoeff_prod hX₀ hX₁ hY₀ hY₁ hf₀ hg₀]
  simp [morseChainProdEquiv_def, finsuppTensorFinsupp'_symm_single_eq_tmul_single_one,
    finsuppTensorFinsupp'_apply_apply]

/-- **The signed pair map of a product on a cross product of chains.** For the product orientation
data and any commutative ring `R`, the signed pair map of the product fields sends the chain
corresponding to `c ⊗ d` to the chain corresponding to `P₁ c ⊗ P₂ d`. -/
theorem signedPairMap_morseChainProdEquiv_symm_tmul (c : criticalPoints 𝓘(ℝ, E) f₀ →₀ R)
    (d : criticalPoints 𝓘(ℝ, E') g₀ →₀ R) :
    (hX₀.prod hY₀).signedPairMap (hX₁.prod hY₁)
        (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
        (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable)
        (hf₁.comp_fst_add_comp_snd_chartedSpaceProd hg₁) R
        ((morseChainProdEquiv f₀ g₀ R hX₀.mdifferentiable hY₀.mdifferentiable).symm (c ⊗ₜ d)) =
      (morseChainProdEquiv f₁ g₁ R hX₁.mdifferentiable hY₁.mdifferentiable).symm
        (hX₀.signedPairMap hX₁ 𝔬₀ 𝔬₁ hf₁ R c ⊗ₜ hY₀.signedPairMap hY₁ 𝔬₀' 𝔬₁' hg₁ R d) := by
  rw [LinearEquiv.eq_symm_apply]
  simpa using LinearMap.congr_fun
    (morseChainProdEquiv_comp_signedPairMap hX₀ hX₁ hY₀ hY₁ hf₀ hg₀ 𝔬₀ 𝔬₁ 𝔬₀' 𝔬₁' hf₁ hg₁ R)
    ((morseChainProdEquiv f₀ g₀ R hX₀.mdifferentiable hY₀.mdifferentiable).symm (c ⊗ₜ d))

end Coefficients

/-! ### A factor with a single pseudo-gradient -/

section Self

variable {f : M → ℝ} {g : N → ℝ} {X : (z : M) → TangentSpace 𝓘(ℝ, E) z}
  {Y : (z : N) → TangentSpace 𝓘(ℝ, E') z} {hX : IsAdaptedPseudoGradient f X}
  {hY : IsAdaptedPseudoGradient g Y} (R : Type*) [CommRing R]

/-- **A first factor with a single Morse–Smale pseudo-gradient contributes the identity.** For a
Morse–Smale pseudo-gradient `X` with orientation data `𝔬`, the signed pair map of the product
fields `(X, Y₀)` and `(X, Y₁)`, for the product orientation data, is `1 ⊗ P` under the
identifications of the Morse chains with tensor products, where `P` is the signed pair map of
`(Y₀, Y₁)`. -/
theorem IsMorseSmale.morseChainProdEquiv_comp_signedPairMap_prod_self_left (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) (hg₀ : IsMorse 𝓘(ℝ, E') g₀) (hg₁ : IsMorse 𝓘(ℝ, E') g₁)
    (𝔬 : MorseOrientation f X) (𝔬₀' : MorseOrientation g₀ Y₀) (𝔬₁' : MorseOrientation g₁ Y₁) :
    (morseChainProdEquiv f g₁ R hX.mdifferentiable hY₁.mdifferentiable).toLinearMap ∘ₗ
        (hX.prod hY₀).signedPairMap (hX.prod hY₁)
          (𝔬.prod 𝔬₀' hX.mdifferentiable hY₀.mdifferentiable)
          (𝔬.prod 𝔬₁' hX.mdifferentiable hY₁.mdifferentiable)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hg₁) R =
      (hY₀.signedPairMap hY₁ 𝔬₀' 𝔬₁' hg₁ R).lTensor _ ∘ₗ
        (morseChainProdEquiv f g₀ R hX.mdifferentiable hY₀.mdifferentiable).toLinearMap := by
  rw [morseChainProdEquiv_comp_signedPairMap hX hX hY₀ hY₁ hf hg₀ 𝔬 𝔬 𝔬₀' 𝔬₁' hf hg₁,
    h.signedPairMap_self hf, LinearMap.lTensor_def]

/-- **A second factor with a single Morse–Smale pseudo-gradient contributes the identity.** For a
Morse–Smale pseudo-gradient `Y` with orientation data `𝔬'`, the signed pair map of the product
fields `(X₀, Y)` and `(X₁, Y)`, for the product orientation data, is `P ⊗ 1` under the
identifications of the Morse chains with tensor products, where `P` is the signed pair map of
`(X₀, X₁)`. -/
theorem IsMorseSmale.morseChainProdEquiv_comp_signedPairMap_prod_self_right (h : hY.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hg : IsMorse 𝓘(ℝ, E') g)
    (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁) (𝔬' : MorseOrientation g Y) :
    (morseChainProdEquiv f₁ g R hX₁.mdifferentiable hY.mdifferentiable).toLinearMap ∘ₗ
        (hX₀.prod hY).signedPairMap (hX₁.prod hY)
          (𝔬₀.prod 𝔬' hX₀.mdifferentiable hY.mdifferentiable)
          (𝔬₁.prod 𝔬' hX₁.mdifferentiable hY.mdifferentiable)
          (hf₁.comp_fst_add_comp_snd_chartedSpaceProd hg) R =
      (hX₀.signedPairMap hX₁ 𝔬₀ 𝔬₁ hf₁ R).rTensor _ ∘ₗ
        (morseChainProdEquiv f₀ g R hX₀.mdifferentiable hY.mdifferentiable).toLinearMap := by
  rw [morseChainProdEquiv_comp_signedPairMap hX₀ hX₁ hY hY hf₀ hg 𝔬₀ 𝔬₁ 𝔬' 𝔬' hf₁ hg,
    h.signedPairMap_self hg, LinearMap.rTensor_def]

end Self

end IsAdaptedPseudoGradient

end TauCeti
