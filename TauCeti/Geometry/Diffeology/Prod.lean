/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import TauCeti.Geometry.Diffeology.Basic
public import TauCeti.Geometry.Diffeology.Quotient
import Mathlib.Topology.CompactOpen

/-!
# Product diffeologies

This file equips the product `X × Y` of two diffeological spaces with the product diffeology: a
map from a Cartesian space to `X × Y` is a plot exactly when both of its components are plots.
The projections are smooth, and a map into the product is smooth exactly when both of its
components are, so this is the product in the category of diffeological spaces.

A product of two subductions is a subduction. In particular the product of two quotient
diffeologies is the quotient diffeology of the product, which is how products of finite
quotient charts `U / G × V / H` are presented.

The D-topology of a product is finer than the product of the D-topologies and can be strictly
finer. The two topologies agree if either factor has locally compact D-topology. Suppose that
the D-topology of `X × Y` is the product topology. The D-topology of a product of quotients
of `X` and `Y` agrees with the product of the quotient topologies precisely when the product
projection is a quotient map. This holds in particular for orbit spaces of groups acting by
homeomorphisms.

## Main declarations

* `TauCeti.Diffeology.instDiffeologicalSpaceProd`: the product diffeology, characterized by
  `TauCeti.Diffeology.isPlot_prod_iff`.
* `TauCeti.Diffeology.dSmooth_prodMk_iff`: the universal property of the product.
* `TauCeti.Diffeology.IsSubduction.prodMap`: a product of subductions is a subduction.
* `TauCeti.Diffeology.dTopology_prod_le`: the D-topology of a product is finer than the product of
  the D-topologies.
* `TauCeti.Diffeology.dTopology_prod_euclideanSpace_eq`,
  `TauCeti.Diffeology.dTopology_euclideanSpace_prod_eq`: the D-topology of `X × 𝔼ⁿ` and `𝔼ⁿ × X`
  is always the product topology.
* `TauCeti.Diffeology.dTopology_prod_eq_of_locallyCompactSpace_right`,
  `TauCeti.Diffeology.dTopology_prod_eq_of_locallyCompactSpace_left`: the D-topology of `X × Y` is
  the product of the D-topologies when one factor's D-topology is locally compact.
* `TauCeti.Diffeology.instIsDTopologyCompatibleProdOfLocallyCompactSpaceRight`,
  `TauCeti.Diffeology.instIsDTopologyCompatibleProdOfLocallyCompactSpaceLeft`: D-topology
  compatibility for products with a locally compact factor.
* `TauCeti.Diffeology.isDTopologyCompatible_prod_quotient_iff`: the quotient map criterion for
  compatibility of a product of quotients.
* `TauCeti.Diffeology.instIsDTopologyCompatibleProdOrbitRelQuotient`: the D-topology of a product
  of orbit spaces is the product of the quotient topologies, for actions by homeomorphisms on
  spaces whose product has the product topology as its D-topology.

## References

* P. Iglesias-Zemmour, *Diffeology*, Mathematical Surveys and Monographs **185**, American
  Mathematical Society (2013), Article 1.55 for product diffeologies and Chapter 2 for the
  D-topology.
* J. D. Christensen, G. Sinnamon and E. Wu, *The D-topology for diffeological spaces*, Pacific J.
  Math. **272** (2014), 87–110, Lemma 4.1 and Theorem 4.12 for products with locally compact
  factors.
-/

public noncomputable section

open Function Set Topology
open Diffeology (DSmooth IsContDiffCompatible IsDTopologyCompatible IsPlot dSmooth_const
  dSmooth_id dTopology isPlot_const isPlot_iff_contDiff isPlot_reparam)

namespace TauCeti.Diffeology

local macro:max "𝔼" noWs n:superscript(term) : term =>
  `(EuclideanSpace ℝ (Fin $(⟨n.raw[0]⟩)))

variable {X Y : Type*} [DiffeologicalSpace X] [DiffeologicalSpace Y]

/-! ### The product diffeology -/

/-- The product diffeology: a map into a product is a plot exactly when both of its components
are plots. -/
instance instDiffeologicalSpaceProd : DiffeologicalSpace (X × Y) where
  plots _ := {p | IsPlot (Prod.fst ∘ p) ∧ IsPlot (Prod.snd ∘ p)}
  constant_plots _ := ⟨isPlot_const, isPlot_const⟩
  plot_reparam hp hf := ⟨isPlot_reparam hp.1 hf, isPlot_reparam hp.2 hf⟩
  locality hp := by
    constructor
    all_goals
      apply DiffeologicalSpace.locality
      intro x
      obtain ⟨u, hu, hx, h⟩ := hp x
      refine ⟨u, hu, hx, fun hfu hf ↦ ?_⟩
    · exact (h hfu hf).1
    · exact (h hfu hf).2

/-- A map into a product is a plot exactly when both of its components are plots. -/
theorem isPlot_prod_iff {n : ℕ} {p : 𝔼ⁿ → X × Y} :
    IsPlot p ↔ IsPlot (Prod.fst ∘ p) ∧ IsPlot (Prod.snd ∘ p) :=
  Iff.rfl

/-! ### Smooth maps into products -/

/-- The first projection of a product is smooth. -/
@[fun_prop]
theorem dSmooth_fst : DSmooth (Prod.fst : X × Y → X) :=
  fun _ _ hp ↦ (isPlot_prod_iff.mp hp).1

/-- The second projection of a product is smooth. -/
@[fun_prop]
theorem dSmooth_snd : DSmooth (Prod.snd : X × Y → Y) :=
  fun _ _ hp ↦ (isPlot_prod_iff.mp hp).2

/-- A map into a product is a plot on a subset exactly when both of its components are. -/
theorem isPlotOn_prod_iff {n : ℕ} {u : Set (𝔼ⁿ)} {p : 𝔼ⁿ → X × Y} :
    IsPlotOn u p ↔ IsPlotOn u (Prod.fst ∘ p) ∧ IsPlotOn u (Prod.snd ∘ p) :=
  ⟨fun hp ↦ ⟨hp.dSmooth_comp dSmooth_fst, hp.dSmooth_comp dSmooth_snd⟩,
    fun hp ↦ isPlotOn_iff.mpr fun _ hfu hf ↦
      isPlot_prod_iff.mpr ⟨hp.1.isPlot_comp hfu hf, hp.2.isPlot_comp hfu hf⟩⟩

section Pairing

variable {Z : Type*} [DiffeologicalSpace Z] {f : Z → X} {g : Z → Y}

/-- A map into a product is smooth if both of its components are. -/
@[fun_prop]
theorem _root_.Diffeology.DSmooth.prodMk (hf : DSmooth f) (hg : DSmooth g) :
    DSmooth fun z ↦ (f z, g z) :=
  fun n p hp ↦ isPlot_prod_iff.mpr ⟨hf n p hp, hg n p hp⟩

/-- The universal property of the product diffeology: a map into a product is smooth exactly when
both of its components are. -/
@[simp]
theorem dSmooth_prodMk_iff : DSmooth (fun z ↦ (f z, g z)) ↔ DSmooth f ∧ DSmooth g :=
  ⟨fun h ↦ ⟨dSmooth_fst.comp h, dSmooth_snd.comp h⟩, fun h ↦ h.1.prodMk h.2⟩

end Pairing

/-- Swapping the factors of a product is smooth. -/
@[fun_prop]
theorem dSmooth_swap : DSmooth (Prod.swap : X × Y → Y × X) :=
  dSmooth_snd.prodMk dSmooth_fst

section ProdMap

variable {Q R : Type*} [DiffeologicalSpace Q] [DiffeologicalSpace R]

/-- A product of smooth maps is smooth. -/
@[fun_prop]
theorem _root_.Diffeology.DSmooth.prodMap {f : X → Q} {g : Y → R}
    (hf : DSmooth f) (hg : DSmooth g) : DSmooth (Prod.map f g) :=
  (hf.comp dSmooth_fst).prodMk (hg.comp dSmooth_snd)

/-! ### Products of subductions -/

/-- A product of subductions is a subduction. -/
theorem IsSubduction.prodMap {q : X → Q} {r : Y → R}
    (hq : IsSubduction q) (hr : IsSubduction r) : IsSubduction (Prod.map q r) where
  surjective := hq.surjective.prodMap hr.surjective
  dSmooth := hq.dSmooth.prodMap hr.dSmooth
  locallyLifts {_ p} hp := locallyLifts_iff.mpr fun z _ ↦ by
    obtain ⟨hp₁, hp₂⟩ := isPlot_prod_iff.mp hp
    obtain ⟨v, hv, hzv, -, a, ha, hqa⟩ :=
      locallyLifts_iff.mp (hq.locallyLifts hp₁) z (mem_univ z)
    obtain ⟨w, hw, hzw, -, b, hb, hrb⟩ :=
      locallyLifts_iff.mp (hr.locallyLifts hp₂) z (mem_univ z)
    -- Near `z`, the two components lift separately, and the pair of lifts lifts `p`.
    exact ⟨v ∩ w, hv.inter hw, ⟨hzv, hzw⟩, subset_univ _, fun x ↦ (a x, b x),
      isPlotOn_prod_iff.mpr ⟨ha.mono inter_subset_left, hb.mono inter_subset_right⟩,
      fun x hx ↦ Prod.ext (hqa hx.1) (hrb hx.2)⟩

end ProdMap

/-- The product of the projections onto two quotients is a subduction: the product of two
quotient diffeologies is the quotient diffeology of the product. -/
theorem isSubduction_prodMap_quotient_mk (s : Setoid X) (t : Setoid Y) :
    IsSubduction (Prod.map (Quotient.mk s) (Quotient.mk t)) :=
  (isSubduction_quotient_mk s).prodMap (isSubduction_quotient_mk t)

/-! ### D-topologies -/

/-- The D-topology of a product is finer than the product of the D-topologies. -/
theorem dTopology_prod_le :
    (dTopology : TopologicalSpace (X × Y)) ≤
      @instTopologicalSpaceProd X Y dTopology dTopology :=
  le_inf (continuous_iff_le_induced.mp dSmooth_fst.continuous)
    (continuous_iff_le_induced.mp dSmooth_snd.continuous)

section NormedSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DiffeologicalSpace E]
  [IsContDiffCompatible E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [DiffeologicalSpace F] [IsContDiffCompatible F]

/-- The product diffeology on a product of normed spaces carrying the diffeology of smooth maps is
again the diffeology of smooth maps. -/
instance instIsContDiffCompatibleProd : IsContDiffCompatible (E × F) where
  isPlot_iff {_ _} := by
    rw [isPlot_prod_iff, isPlot_iff_contDiff, isPlot_iff_contDiff, contDiff_prod_iff]

/-- For finite-dimensional normed spaces carrying the diffeology of smooth maps, the D-topology of
the product diffeology is the product topology. -/
instance instIsDTopologyCompatibleProd [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    IsDTopologyCompatible (E × F) where
  dTop_eq := by
    rw [NormedSpace.isContDiffCompatible_iff_eq_toDiffeology.mp instIsContDiffCompatibleProd]
    exact IsDTopologyCompatible.dTop_eq _

end NormedSpace

/-! ### Products with a locally compact factor -/

section LocallyCompact

/-- For locally compact `Y`, it suffices to test the reverse topology inequality after replacing
the first factor by each of its plots. -/
private theorem dTopology_prod_eq_of_continuous_prodMap
    (hY : @LocallyCompactSpace Y dTopology)
    (hplot : ∀ (n : ℕ) (p : 𝔼ⁿ → X), IsPlot p →
      Continuous[@instTopologicalSpaceProd (𝔼ⁿ) Y inferInstance dTopology, dTopology]
        (Prod.map p id)) :
    (dTopology : TopologicalSpace (X × Y)) =
      @instTopologicalSpaceProd X Y dTopology dTopology := by
  refine le_antisymm dTopology_prod_le (continuous_id_iff_le.mp ?_)
  let : TopologicalSpace X := dTopology
  let : TopologicalSpace Y := dTopology
  -- The target of the curried identity has the D-topology. Uncurrying uses the product
  -- topology on the source, so continuity gives exactly the missing inequality.
  let : TopologicalSpace (X × Y) := dTopology
  let G : X → C(Y, X × Y) := fun x ↦
    ⟨fun y ↦ (x, y), (dSmooth_const.prodMk dSmooth_id).continuous⟩
  have hG : Continuous G := by
    refine continuous_dTopology_dom_iff.mpr fun n p hp ↦ ?_
    exact ContinuousMap.continuous_of_continuous_uncurry (G ∘ p) (hplot n p hp)
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨G, hG⟩

/-- Transport a product D-topology equality across `Prod.swap`. -/
private theorem dTopology_prod_eq_of_swap
    (h : (dTopology : TopologicalSpace (Y × X)) =
      @instTopologicalSpaceProd Y X dTopology dTopology) :
    (dTopology : TopologicalSpace (X × Y)) =
      @instTopologicalSpaceProd X Y dTopology dTopology := by
  refine le_antisymm dTopology_prod_le ?_
  let : TopologicalSpace X := dTopology
  let : TopologicalSpace Y := dTopology
  have hswap := (dSmooth_swap (X := Y) (Y := X)).continuous
  rw [h, continuous_def] at hswap
  exact TopologicalSpace.le_def.mpr fun s hs ↦ continuous_swap.isOpen_preimage _ (hswap s hs)

/-- For every diffeological space `X` and Cartesian space `𝔼ⁿ`, the D-topology of `X × 𝔼ⁿ` is the
product of the D-topology of `X` and the Euclidean topology. -/
theorem dTopology_prod_euclideanSpace_eq {n : ℕ} :
    (dTopology : TopologicalSpace (X × 𝔼ⁿ)) =
      @instTopologicalSpaceProd X (𝔼ⁿ) dTopology inferInstance :=
  dTopology_prod_eq_of_continuous_prodMap (inferInstance : LocallyCompactSpace (𝔼ⁿ))
    fun m p hp ↦ by
      have hc := (hp.dSmooth.prodMap (dSmooth_id (X := 𝔼ⁿ))).continuous
      rwa [IsDTopologyCompatible.dTop_eq (𝔼ᵐ × 𝔼ⁿ)] at hc

/-- For every Cartesian space `𝔼ⁿ` and diffeological space `X`, the D-topology of `𝔼ⁿ × X` is the
product of the Euclidean topology and the D-topology of `X`. -/
theorem dTopology_euclideanSpace_prod_eq {n : ℕ} :
    (dTopology : TopologicalSpace (𝔼ⁿ × X)) =
      @instTopologicalSpaceProd (𝔼ⁿ) X inferInstance dTopology :=
  dTopology_prod_eq_of_swap dTopology_prod_euclideanSpace_eq

/-- If the D-topology of `Y` is locally compact, then the D-topology of `X × Y` is the product of
the D-topologies of `X` and `Y`. -/
theorem dTopology_prod_eq_of_locallyCompactSpace_right
    (hY : @LocallyCompactSpace Y dTopology) :
    (dTopology : TopologicalSpace (X × Y)) =
      @instTopologicalSpaceProd X Y dTopology dTopology :=
  dTopology_prod_eq_of_continuous_prodMap hY fun _ _ hp ↦ by
    have hc := (hp.dSmooth.prodMap (dSmooth_id (X := Y))).continuous
    rwa [dTopology_euclideanSpace_prod_eq] at hc

/-- If the D-topology of `X` is locally compact, then the D-topology of `X × Y` is the product of
the D-topologies of `X` and `Y`. -/
theorem dTopology_prod_eq_of_locallyCompactSpace_left
    (hX : @LocallyCompactSpace X dTopology) :
    (dTopology : TopologicalSpace (X × Y)) =
      @instTopologicalSpaceProd X Y dTopology dTopology :=
  dTopology_prod_eq_of_swap (dTopology_prod_eq_of_locallyCompactSpace_right hX)

/-- When `Y` carries a locally compact topology compatible with its D-topology, the D-topology of
`X × Y` is the product of the D-topology of `X` with the topology of `Y`, without requiring a
topological structure on `X` beforehand. -/
theorem dTopology_prod_eq_of_isDTopologyCompatible_right [TopologicalSpace Y]
    [IsDTopologyCompatible Y] [LocallyCompactSpace Y] :
    (dTopology : TopologicalSpace (X × Y)) =
      @instTopologicalSpaceProd X Y dTopology ‹TopologicalSpace Y› := by
  have hY : @LocallyCompactSpace Y dTopology := by
    rwa [IsDTopologyCompatible.dTop_eq Y]
  rw [dTopology_prod_eq_of_locallyCompactSpace_right hY,
    IsDTopologyCompatible.dTop_eq Y]

/-- When `X` carries a locally compact topology compatible with its D-topology, the D-topology of
`X × Y` is the product of the topology of `X` with the D-topology of `Y`, without requiring a
topological structure on `Y` beforehand. -/
theorem dTopology_prod_eq_of_isDTopologyCompatible_left [TopologicalSpace X]
    [IsDTopologyCompatible X] [LocallyCompactSpace X] :
    (dTopology : TopologicalSpace (X × Y)) =
      @instTopologicalSpaceProd X Y ‹TopologicalSpace X› dTopology := by
  have hX : @LocallyCompactSpace X dTopology := by
    rwa [IsDTopologyCompatible.dTop_eq X]
  rw [dTopology_prod_eq_of_locallyCompactSpace_left hX,
    IsDTopologyCompatible.dTop_eq X]

variable [TopologicalSpace X] [IsDTopologyCompatible X] [TopologicalSpace Y]
  [IsDTopologyCompatible Y]

/-- If `X` and `Y` carry topologies compatible with their D-topologies and `Y` is locally compact,
then the D-topology of `X × Y` is the product topology. -/
instance instIsDTopologyCompatibleProdOfLocallyCompactSpaceRight [LocallyCompactSpace Y] :
    IsDTopologyCompatible (X × Y) where
  dTop_eq := by
    rw [dTopology_prod_eq_of_isDTopologyCompatible_right,
      IsDTopologyCompatible.dTop_eq X]

/-- If `X` and `Y` carry topologies compatible with their D-topologies and `X` is locally compact,
then the D-topology of `X × Y` is the product topology. -/
instance instIsDTopologyCompatibleProdOfLocallyCompactSpaceLeft [LocallyCompactSpace X] :
    IsDTopologyCompatible (X × Y) where
  dTop_eq := by
    rw [dTopology_prod_eq_of_isDTopologyCompatible_left,
      IsDTopologyCompatible.dTop_eq Y]

end LocallyCompact

/-! ### Products of quotient spaces -/

section Quotients

variable [TopologicalSpace X] [TopologicalSpace Y] [IsDTopologyCompatible (X × Y)]

/-- If the D-topology of `X × Y` is the product topology, the D-topology of a product of
quotients is the product of the quotient topologies exactly when the product projection
is a quotient map. -/
theorem isDTopologyCompatible_prod_quotient_iff {s : Setoid X} {t : Setoid Y} :
    IsDTopologyCompatible (Quotient s × Quotient t) ↔
      IsQuotientMap (Prod.map (Quotient.mk s) (Quotient.mk t)) := by
  have h := isSubduction_prodMap_quotient_mk s t
  refine ⟨fun hQ ↦ ?_, h.isDTopologyCompatible⟩
  have hq := h.isQuotientMap_dTopology
  rwa [IsDTopologyCompatible.dTop_eq (X × Y),
    IsDTopologyCompatible.dTop_eq (Quotient s × Quotient t)] at hq

/-- The D-topology of a product of orbit spaces is the product of the quotient topologies, when
the groups act by homeomorphisms and the D-topology of the product of the spaces is the product
topology. -/
instance instIsDTopologyCompatibleProdOrbitRelQuotient {G H : Type*} [Group G] [Group H]
    [MulAction G X] [MulAction H Y] [ContinuousConstSMul G X] [ContinuousConstSMul H Y] :
    IsDTopologyCompatible (MulAction.orbitRel.Quotient G X × MulAction.orbitRel.Quotient H Y) :=
  isDTopologyCompatible_prod_quotient_iff.mpr
    (MulAction.isOpenQuotientMap_quotientMk.prodMap
      MulAction.isOpenQuotientMap_quotientMk).isQuotientMap

end Quotients

end TauCeti.Diffeology
