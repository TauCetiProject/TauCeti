/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExternalProductBlock.Equivariant
public import TauCeti.Analysis.Pseudodifferential.ExternalProduct
public import TauCeti.RepresentationTheory.Continuous.Prod

/-!
# Equivariance of the external product of homogeneous symbols

Let a group `G` act on the data of a homogeneous symbol `a : V₀ → V₁` on `X`, through maps
`ρX g` of positions, norm-preserving maps `κE g` of frequencies and unitary representations `σV₀`,
`σV₁` of the fibres, and let a group `H` act likewise on the data of a homogeneous symbol
`b : W₀ → W₁` on `Y`. If `a` and `b` are equivariant,

`a (ρX g x, κE g ξ) ∘ σV₀ g = σV₁ g ∘ a (x, ξ)` and `b (ρY h y, κF h η) ∘ σW₀ h = σW₁ h ∘ b (y, η)`,

then the external products built from them in
`TauCeti.Analysis.Pseudodifferential.ExternalProduct` are equivariant for the product group
`G × H`, acting on the even part `(V₀ ⊗ W₀) ⊕ (V₁ ⊗ W₁)` and the odd part
`(V₁ ⊗ W₀) ⊕ (V₀ ⊗ W₁)` of the graded tensor product by the Hilbert direct sums of the external
tensor products of the fibre representations. This holds for

* the small-cone cut-off external product `A_ε`, and so for `A_χ = A_1`
  (`HomogeneousSymbol.coefficient_smallConeExternalProduct_comp_withLpProdMap_mapL`,
  `HomogeneousSymbol.coefficient_smallConeExternalProduct_comp_withLpProd_externalTensor`);
* every stage of the homotopy from the uncut block `A` to `A_χ`
  (`HomogeneousSymbol.externalProductHomotopy_comp_withLpProdMap_mapL`,
  `HomogeneousSymbol.externalProductHomotopy_comp_withLpProd_externalTensor`);
* every stage of the homotopy from `A_ε` to `A_χ`
  (`HomogeneousSymbol.smallConeExternalProductHomotopy_comp_withLpProdMap_mapL`,
  `HomogeneousSymbol.smallConeExternalProductHomotopy_comp_withLpProd_externalTensor`), which is
  moreover jointly smooth (`HomogeneousSymbol.contDiffOn_smallConeExternalProductHomotopy`) and,
  for elliptic factors and `0 < |ε| ≤ 1`, invertible at nonzero covectors
  (`HomogeneousSymbol.IsElliptic.isInvertible_smallConeExternalProductHomotopy`).

The normalization of the factors is equivariant as well: the polar factor and the normalization
`‖ξ‖ ^ m U` of an elliptic symbol are equivariant when the symbol is
(`TauCeti.Analysis.Pseudodifferential.PolarDecomposition.Equivariant`), and so is every point of
the straight line from the symbol to its normalization
(`HomogeneousSymbol.coefficient_lineMap_normalize_comp_of_mem_unitary`,
`HomogeneousSymbol.coefficient_lineMap_normalize_comp_of_isUnitary`).

So for equivariant factors no averaging over `G × H` is needed at the level of symbols: the
symbols in these homotopies are already invariant. The cutoffs only depend on the norms `‖ξ‖` and
`‖η‖`, which the actions on frequencies preserve, and the block
`[[a ⊗ 1, -(1 ⊗ b†)], [1 ⊗ b, a† ⊗ 1]]` intertwines the two actions of `G × H` by
`ContinuousLinearMap.externalProductBlock_comp_withLpProdMap_mapL_of_mem_unitary`, the adjoint
entries being intertwined because the fibre representations are unitary.

All statements are made pointwise: for any two points `((x, y), (ξ, η))` and
`((x', y'), (ξ', η'))` with `‖ξ'‖ = ‖ξ‖` and `‖η'‖ = ‖η‖`, and unitary operators carrying the
value of `a` at `(x, ξ)` to its value at `(x', ξ')` and that of `b` at `(y, η)` to its value at
`(y', η')`. The forms for representations of `G × H`, with the product actions on positions and
frequencies, are the hypotheses of the equivariant smoothing theorem
`HomogeneousSymbol.exists_contDiffOn_isElliptic_equivariant_homotopy`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §2, p. 490 (the external product of symbol complexes) and §9 (the product of two
  equivariant elliptic operators).
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace HomogeneousSymbol

open ContinuousLinearMap

section ExternalProduct

variable {X Y E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {V₀ V₁ W₀ W₁ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℂ V₀]
  [CompleteSpace V₀] [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [CompleteSpace V₁]
  [NormedAddCommGroup W₀] [InnerProductSpace ℂ W₀] [CompleteSpace W₀] [NormedAddCommGroup W₁]
  [InnerProductSpace ℂ W₁] [CompleteSpace W₁] {m : ℝ}
  {S₀ : V₀ →L[ℂ] V₀} {S₁ : V₁ →L[ℂ] V₁} {T₀ : W₀ →L[ℂ] W₀} {T₁ : W₁ →L[ℂ] W₁}
  {a : HomogeneousSymbol X E V₀ V₁ m} {b : HomogeneousSymbol Y F W₀ W₁ m}
  {x x' : X} {y y' : Y} {ξ ξ' : E} {η η' : F}

/-- Real multiples of intertwined operators, with the same multiple on both sides, are
intertwined, so the external product block of such multiples is intertwined by unitaries. -/
private theorem externalProductBlock_smul_comp_withLpProdMap_mapL
    (hS₀ : S₀ ∈ unitary (V₀ →L[ℂ] V₀)) (hS₁ : S₁ ∈ unitary (V₁ →L[ℂ] V₁))
    (hT₀ : T₀ ∈ unitary (W₀ →L[ℂ] W₀)) (hT₁ : T₁ ∈ unitary (W₁ →L[ℂ] W₁))
    {A A' : V₀ →L[ℂ] V₁} {B B' : W₀ →L[ℂ] W₁} (hA : A' ∘L S₀ = S₁ ∘L A)
    (hB : B' ∘L T₀ = T₁ ∘L B) (c₁ c₂ : ℝ) :
    externalProductBlock (c₁ • A') (c₂ • B') ∘L
        (TensorProduct.mapL S₀ T₀).withLpProdMap 2 (TensorProduct.mapL S₁ T₁) =
      (TensorProduct.mapL S₁ T₀).withLpProdMap 2 (TensorProduct.mapL S₀ T₁) ∘L
        externalProductBlock (c₁ • A) (c₂ • B) :=
  externalProductBlock_comp_withLpProdMap_mapL_of_mem_unitary hS₀ hS₁ hT₀ hT₁
    (by ext v; simpa using congr(c₁ • $hA v)) (by ext v; simpa using congr(c₂ • $hB v))

/-- **The small-cone cut-off external product is equivariant.** Let `‖ξ'‖ = ‖ξ‖` and
`‖η'‖ = ‖η‖`, and let unitaries `S₀`, `S₁` carry `a (x, ξ)` to `a (x', ξ')` and unitaries `T₀`,
`T₁` carry `b (y, η)` to `b (y', η')`. Then `S₀ ⊗ T₀ ⊕ S₁ ⊗ T₁` and `S₁ ⊗ T₀ ⊕ S₀ ⊗ T₁` carry the
value of `A_ε` at `((x, y), (ξ, η))` to its value at `((x', y'), (ξ', η'))`. At `ε = 1` this is the
cut-off external product `A_χ` (`HomogeneousSymbol.smallConeExternalProduct_one`). -/
theorem coefficient_smallConeExternalProduct_comp_withLpProdMap_mapL (χ : ConicCutoff) (ε : ℝ)
    (hS₀ : S₀ ∈ unitary (V₀ →L[ℂ] V₀)) (hS₁ : S₁ ∈ unitary (V₁ →L[ℂ] V₁))
    (hT₀ : T₀ ∈ unitary (W₀ →L[ℂ] W₀)) (hT₁ : T₁ ∈ unitary (W₁ →L[ℂ] W₁))
    (hξ : ‖ξ'‖ = ‖ξ‖) (hη : ‖η'‖ = ‖η‖)
    (ha : a.coefficient (x', ξ') ∘L S₀ = S₁ ∘L a.coefficient (x, ξ))
    (hb : b.coefficient (y', η') ∘L T₀ = T₁ ∘L b.coefficient (y, η)) :
    (a.smallConeExternalProduct χ ε b).coefficient ((x', y'), (ξ', η')) ∘L
        (TensorProduct.mapL S₀ T₀).withLpProdMap 2 (TensorProduct.mapL S₁ T₁) =
      (TensorProduct.mapL S₁ T₀).withLpProdMap 2 (TensorProduct.mapL S₀ T₁) ∘L
        (a.smallConeExternalProduct χ ε b).coefficient ((x, y), (ξ, η)) := by
  simp only [coefficient_smallConeExternalProduct, hξ, hη]
  exact externalProductBlock_smul_comp_withLpProdMap_mapL hS₀ hS₁ hT₀ hT₁ ha hb _ _

/-- **The homotopy from the uncut to the cut-off external product is equivariant** at every time
`t`: under the hypotheses of
`HomogeneousSymbol.coefficient_smallConeExternalProduct_comp_withLpProdMap_mapL`, the unitaries
carry its value at `((x, y), (ξ, η))` to its value at `((x', y'), (ξ', η'))`. At `t = 0` this is
the uncut block of `a` and `b`. -/
theorem externalProductHomotopy_comp_withLpProdMap_mapL (χ : ConicCutoff) (t : ℝ)
    (hS₀ : S₀ ∈ unitary (V₀ →L[ℂ] V₀)) (hS₁ : S₁ ∈ unitary (V₁ →L[ℂ] V₁))
    (hT₀ : T₀ ∈ unitary (W₀ →L[ℂ] W₀)) (hT₁ : T₁ ∈ unitary (W₁ →L[ℂ] W₁))
    (hξ : ‖ξ'‖ = ‖ξ‖) (hη : ‖η'‖ = ‖η‖)
    (ha : a.coefficient (x', ξ') ∘L S₀ = S₁ ∘L a.coefficient (x, ξ))
    (hb : b.coefficient (y', η') ∘L T₀ = T₁ ∘L b.coefficient (y, η)) :
    a.externalProductHomotopy χ b t ((x', y'), (ξ', η')) ∘L
        (TensorProduct.mapL S₀ T₀).withLpProdMap 2 (TensorProduct.mapL S₁ T₁) =
      (TensorProduct.mapL S₁ T₀).withLpProdMap 2 (TensorProduct.mapL S₀ T₁) ∘L
        a.externalProductHomotopy χ b t ((x, y), (ξ, η)) := by
  simp only [externalProductHomotopy_apply, hξ, hη]
  exact externalProductBlock_smul_comp_withLpProdMap_mapL hS₀ hS₁ hT₀ hT₁ ha hb _ _

/-- **The homotopy from the small-cone to the cut-off external product is equivariant** at every
time `t`: under the hypotheses of
`HomogeneousSymbol.coefficient_smallConeExternalProduct_comp_withLpProdMap_mapL`, the unitaries
carry its value at `((x, y), (ξ, η))` to its value at `((x', y'), (ξ', η'))`. -/
theorem smallConeExternalProductHomotopy_comp_withLpProdMap_mapL (χ : ConicCutoff) (ε t : ℝ)
    (hS₀ : S₀ ∈ unitary (V₀ →L[ℂ] V₀)) (hS₁ : S₁ ∈ unitary (V₁ →L[ℂ] V₁))
    (hT₀ : T₀ ∈ unitary (W₀ →L[ℂ] W₀)) (hT₁ : T₁ ∈ unitary (W₁ →L[ℂ] W₁))
    (hξ : ‖ξ'‖ = ‖ξ‖) (hη : ‖η'‖ = ‖η‖)
    (ha : a.coefficient (x', ξ') ∘L S₀ = S₁ ∘L a.coefficient (x, ξ))
    (hb : b.coefficient (y', η') ∘L T₀ = T₁ ∘L b.coefficient (y, η)) :
    a.smallConeExternalProductHomotopy χ ε b t ((x', y'), (ξ', η')) ∘L
        (TensorProduct.mapL S₀ T₀).withLpProdMap 2 (TensorProduct.mapL S₁ T₁) =
      (TensorProduct.mapL S₁ T₀).withLpProdMap 2 (TensorProduct.mapL S₀ T₁) ∘L
        a.smallConeExternalProductHomotopy χ ε b t ((x, y), (ξ, η)) := by
  simp only [smallConeExternalProductHomotopy_apply, hξ, hη]
  exact externalProductBlock_smul_comp_withLpProdMap_mapL hS₀ hS₁ hT₀ hT₁ ha hb _ _

/-! ### Actions of a product group -/

variable {G H : Type*} [Group G] [Group H] {ρX : ContRepresentation ℝ G X}
  {ρY : ContRepresentation ℝ H Y} {κE : ContRepresentation ℝ G E} {κF : ContRepresentation ℝ H F}
  {σV₀ : ContRepresentation ℂ G V₀} {σV₁ : ContRepresentation ℂ G V₁}
  {σW₀ : ContRepresentation ℂ H W₀} {σW₁ : ContRepresentation ℂ H W₁}

/-- A family of maps from the even to the odd fibre that is intertwined, at every pair of points,
by every quadruple of unitaries intertwining `a` and `b` there, is `G × H`-equivariant: `(g, h)`
acts on the fibres by block sums of the operators `σV₀ g ⊗ σW₀ h`, `σV₁ g ⊗ σW₁ h` and their odd
counterparts, and on positions and frequencies componentwise. -/
private theorem comp_withLpProd_externalTensor_of_forall
    (f : (X × Y) × (E × F) → WithLp 2 ((V₀ ⊗[ℂ] W₀) × (V₁ ⊗[ℂ] W₁)) →L[ℂ]
      WithLp 2 ((V₁ ⊗[ℂ] W₀) × (V₀ ⊗[ℂ] W₁)))
    (hf : ∀ {S₀ : V₀ →L[ℂ] V₀} {S₁ : V₁ →L[ℂ] V₁} {T₀ : W₀ →L[ℂ] W₀} {T₁ : W₁ →L[ℂ] W₁}
      {x x' : X} {y y' : Y} {ξ ξ' : E} {η η' : F}, S₀ ∈ unitary (V₀ →L[ℂ] V₀) →
      S₁ ∈ unitary (V₁ →L[ℂ] V₁) → T₀ ∈ unitary (W₀ →L[ℂ] W₀) → T₁ ∈ unitary (W₁ →L[ℂ] W₁) →
      ‖ξ'‖ = ‖ξ‖ → ‖η'‖ = ‖η‖ → a.coefficient (x', ξ') ∘L S₀ = S₁ ∘L a.coefficient (x, ξ) →
      b.coefficient (y', η') ∘L T₀ = T₁ ∘L b.coefficient (y, η) →
      f ((x', y'), (ξ', η')) ∘L
          (TensorProduct.mapL S₀ T₀).withLpProdMap 2 (TensorProduct.mapL S₁ T₁) =
        (TensorProduct.mapL S₁ T₀).withLpProdMap 2 (TensorProduct.mapL S₀ T₁) ∘L
          f ((x, y), (ξ, η)))
    (hκE : ∀ g ξ, ‖κE g ξ‖ = ‖ξ‖) (hκF : ∀ h η, ‖κF h η‖ = ‖η‖) (hσV₀ : σV₀.IsUnitary)
    (hσV₁ : σV₁.IsUnitary) (hσW₀ : σW₀.IsUnitary) (hσW₁ : σW₁.IsUnitary)
    (ha : ∀ g x ξ, a.coefficient (ρX g x, κE g ξ) ∘L σV₀ g = σV₁ g ∘L a.coefficient (x, ξ))
    (hb : ∀ h y η, b.coefficient (ρY h y, κF h η) ∘L σW₀ h = σW₁ h ∘L b.coefficient (y, η))
    (g : G × H) (p : (X × Y) × (E × F)) :
    f (((ρX.restrict (MonoidHom.fst G H)).prod (ρY.restrict (MonoidHom.snd G H))) g p.1,
          ((κE.restrict (MonoidHom.fst G H)).prod (κF.restrict (MonoidHom.snd G H))) g p.2) ∘L
        (σV₀.externalTensor σW₀).withLpProd 2 (σV₁.externalTensor σW₁) g =
      (σV₁.externalTensor σW₀).withLpProd 2 (σV₀.externalTensor σW₁) g ∘L f p := by
  simp only [ContRepresentation.withLpProd_apply_eq_withLpProdMap,
    ContRepresentation.externalTensor_apply, ContRepresentation.prod_apply,
    ContRepresentation.restrict_apply, coe_prodMap', MonoidHom.coe_fst, MonoidHom.coe_snd]
  exact hf (hσV₀.mem_unitary g.1) (hσV₁.mem_unitary g.1) (hσW₀.mem_unitary g.2)
    (hσW₁.mem_unitary g.2) (hκE g.1 p.2.1) (hκF g.2 p.2.2) (ha g.1 p.1.1 p.2.1)
    (hb g.2 p.1.2 p.2.2)

/-- **The small-cone cut-off external product is `G × H`-equivariant**, for the actions of
`HomogeneousSymbol.externalProductHomotopy_comp_withLpProd_externalTensor`. At `ε = 1` this is the
equivariance of the cut-off external product `A_χ`. -/
theorem coefficient_smallConeExternalProduct_comp_withLpProd_externalTensor (χ : ConicCutoff)
    (ε : ℝ) (hκE : ∀ g ξ, ‖κE g ξ‖ = ‖ξ‖) (hκF : ∀ h η, ‖κF h η‖ = ‖η‖)
    (hσV₀ : σV₀.IsUnitary) (hσV₁ : σV₁.IsUnitary) (hσW₀ : σW₀.IsUnitary)
    (hσW₁ : σW₁.IsUnitary)
    (ha : ∀ g x ξ, a.coefficient (ρX g x, κE g ξ) ∘L σV₀ g = σV₁ g ∘L a.coefficient (x, ξ))
    (hb : ∀ h y η, b.coefficient (ρY h y, κF h η) ∘L σW₀ h = σW₁ h ∘L b.coefficient (y, η))
    (g : G × H) (p : (X × Y) × (E × F)) :
    (a.smallConeExternalProduct χ ε b).coefficient
        (((ρX.restrict (MonoidHom.fst G H)).prod (ρY.restrict (MonoidHom.snd G H))) g p.1,
          ((κE.restrict (MonoidHom.fst G H)).prod (κF.restrict (MonoidHom.snd G H))) g p.2) ∘L
        (σV₀.externalTensor σW₀).withLpProd 2 (σV₁.externalTensor σW₁) g =
      (σV₁.externalTensor σW₀).withLpProd 2 (σV₀.externalTensor σW₁) g ∘L
        (a.smallConeExternalProduct χ ε b).coefficient p :=
  comp_withLpProd_externalTensor_of_forall _
    (coefficient_smallConeExternalProduct_comp_withLpProdMap_mapL χ ε)
    hκE hκF hσV₀ hσV₁ hσW₀ hσW₁ ha hb g p

/-- **The homotopy from the uncut to the cut-off external product is `G × H`-equivariant.** Let
`G` act on positions `X` by `ρX`, on frequencies `E` by norm-preserving maps `κE` and on the fibres
by unitary representations `σV₀`, `σV₁`, and `H` likewise on `Y`, `F`, `W₀`, `W₁`. If `a` and `b`
are equivariant, then at every time `t` the homotopy is equivariant for `G × H` acting by
`ρX × ρY` on positions, `κE × κF` on frequencies, `σV₀ ⊠ σW₀ ⊕ σV₁ ⊠ σW₁` on the even fibre and
`σV₁ ⊠ σW₀ ⊕ σV₀ ⊠ σW₁` on the odd fibre. -/
theorem externalProductHomotopy_comp_withLpProd_externalTensor (χ : ConicCutoff)
    (hκE : ∀ g ξ, ‖κE g ξ‖ = ‖ξ‖) (hκF : ∀ h η, ‖κF h η‖ = ‖η‖) (hσV₀ : σV₀.IsUnitary)
    (hσV₁ : σV₁.IsUnitary) (hσW₀ : σW₀.IsUnitary) (hσW₁ : σW₁.IsUnitary)
    (ha : ∀ g x ξ, a.coefficient (ρX g x, κE g ξ) ∘L σV₀ g = σV₁ g ∘L a.coefficient (x, ξ))
    (hb : ∀ h y η, b.coefficient (ρY h y, κF h η) ∘L σW₀ h = σW₁ h ∘L b.coefficient (y, η))
    (t : ℝ) (g : G × H) (p : (X × Y) × (E × F)) :
    a.externalProductHomotopy χ b t
        (((ρX.restrict (MonoidHom.fst G H)).prod (ρY.restrict (MonoidHom.snd G H))) g p.1,
          ((κE.restrict (MonoidHom.fst G H)).prod (κF.restrict (MonoidHom.snd G H))) g p.2) ∘L
        (σV₀.externalTensor σW₀).withLpProd 2 (σV₁.externalTensor σW₁) g =
      (σV₁.externalTensor σW₀).withLpProd 2 (σV₀.externalTensor σW₁) g ∘L
        a.externalProductHomotopy χ b t p :=
  comp_withLpProd_externalTensor_of_forall _
    (externalProductHomotopy_comp_withLpProdMap_mapL χ t)
    hκE hκF hσV₀ hσV₁ hσW₀ hσW₁ ha hb g p

/-- **The homotopy from the small-cone to the cut-off external product is `G × H`-equivariant**
at every time `t`, for the actions of
`HomogeneousSymbol.externalProductHomotopy_comp_withLpProd_externalTensor`. At `t = 0` and
`t = 1` this is the equivariance of `A_ε` and `A_χ`. Together with
`HomogeneousSymbol.contDiffOn_smallConeExternalProductHomotopy` and
`HomogeneousSymbol.IsElliptic.isInvertible_smallConeExternalProductHomotopy` it joins `A_ε` to
`A_χ` through maps that are equivariant, jointly smooth in the time and the point at nonzero
covectors and, for elliptic factors and `0 < |ε| ≤ 1`, invertible there. -/
theorem smallConeExternalProductHomotopy_comp_withLpProd_externalTensor (χ : ConicCutoff)
    (ε : ℝ) (hκE : ∀ g ξ, ‖κE g ξ‖ = ‖ξ‖) (hκF : ∀ h η, ‖κF h η‖ = ‖η‖)
    (hσV₀ : σV₀.IsUnitary) (hσV₁ : σV₁.IsUnitary) (hσW₀ : σW₀.IsUnitary)
    (hσW₁ : σW₁.IsUnitary)
    (ha : ∀ g x ξ, a.coefficient (ρX g x, κE g ξ) ∘L σV₀ g = σV₁ g ∘L a.coefficient (x, ξ))
    (hb : ∀ h y η, b.coefficient (ρY h y, κF h η) ∘L σW₀ h = σW₁ h ∘L b.coefficient (y, η))
    (t : ℝ) (g : G × H) (p : (X × Y) × (E × F)) :
    a.smallConeExternalProductHomotopy χ ε b t
        (((ρX.restrict (MonoidHom.fst G H)).prod (ρY.restrict (MonoidHom.snd G H))) g p.1,
          ((κE.restrict (MonoidHom.fst G H)).prod (κF.restrict (MonoidHom.snd G H))) g p.2) ∘L
        (σV₀.externalTensor σW₀).withLpProd 2 (σV₁.externalTensor σW₁) g =
      (σV₁.externalTensor σW₀).withLpProd 2 (σV₀.externalTensor σW₁) g ∘L
        a.smallConeExternalProductHomotopy χ ε b t p :=
  comp_withLpProd_externalTensor_of_forall _
    (smallConeExternalProductHomotopy_comp_withLpProdMap_mapL χ ε t)
    hκE hκF hσV₀ hσV₁ hσW₀ hσW₁ ha hb g p

end ExternalProduct

end HomogeneousSymbol

end TauCeti
