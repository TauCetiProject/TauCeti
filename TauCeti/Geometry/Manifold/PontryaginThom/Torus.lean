/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.AlgebraicTopology.Singular.AddCircle
public import TauCeti.Geometry.Manifold.PontryaginThom.FundamentalClass
import TauCeti.Algebra.Module.Equiv.SpanSingleton
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.AlgebraicTopology.Singular.LocalHomology.AddCircle
import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import TauCeti.Geometry.Manifold.PontryaginThom.Shriek

/-!
# The Pontryagin–Thom collapse of a circle in the torus

Let `T² = ℝ/ℤ × ℝ/ℤ` with coordinates `(x, y)`, oriented by `(∂_x, ∂_y)`: its fundamental class
`[T²] = [S¹] × [S¹]` is the cross product of the circuit classes of the two factors
(`TauCeti.addCircleProdFundamentalClass`,
`TauCeti.isFundamentalClass_addCircleProdFundamentalClass`), taken here with coefficients `ℤ ⊗ ℤ`
(`TauCeti.torusFundamentalClass`, `TauCeti.torusFundamentalClass_eq_singularHomologyCross`). The
circle `N = S¹ × {y₀}`, the image of the core `x ↦ (x, y₀)` (`TauCeti.torusCore`), is framed by
`∂_y`: the tube `τ (x, v) = (x, y₀ + arctan v / π)` (`TauCeti.torusTube`) is a framed tube with
fibre `ℝ` (`TauCeti.isFramedTube_torusTube`), whose fibre chart `v ↦ y₀ + arctan v / π`
(`TauCeti.torusFiberChart`) is an increasing open embedding of `ℝ` onto the open arc of length `1`
centred at `y₀`. The orientation `∂_y` of the fibre is the generator `o` of `H₁(ℝ, ℝ ∖ 0; ℤ)` that
the fibre chart carries to the local class of `[S¹]` at `y₀` (`TauCeti.torusFiberClass`,
`TauCeti.span_torusFiberClass_eq_top`). The collapse `c : T² → ℝ⁺ ≅ S¹` is `(x, y) ↦ y` near `N`.

**The sign.** At every point of `N` the local class of `[T²]` is the image under the tube of the
local class of `[S¹]`, oriented by `∂_x`, times `o`, core first
(`TauCeti.singularHomologyToLocalHomology_torusFundamentalClass`): restricting the cross product
`[S¹] × [S¹]` to a point is the cross product of the restrictions of the factors
(`TopCat.singularHomologyCross_comp_singularHomologyπ_union`), and the second one is the image of
`o` under the fibre chart. So `N` oriented by `∂_x` follows the convention of Barraud, Damian,
Humilière and Oancea (Remark 9.2.4), and the Pontryagin–Thom cap formula gives
`[T²] ⌢ c^* u = -⟨u, o⟩ • i_*[S¹]` for every `u`
(`TauCeti.singularCap_pontryaginThomCollapse_torusTube`). For the class `u` with `⟨u, o⟩ = 1`,
the class `β = c^* u` is the one Hatcher calls `β`, dual to `b = [pt × S¹]`, and the formula is his
`[T²] ⌢ β = -a` for `a = [S¹ × pt]` (Example 3.31): the sign `(-1)^(n k)`, with `n = k = 1`, of
the general formula is visible here.

**The Kronecker values.** The class `β = c^* u` is dual to `b`: it vanishes on the image of every
class of the core
(`TauCeti.singularKronecker_pontryaginThomCollapse_torusTube_map_torusCore`), in particular
`β(a) = 0`, and it takes the value `⟨u, o⟩` on `b`
(`TauCeti.singularKronecker_pontryaginThomCollapse_torusTube_map_torusFiberCircle`), so `β(b) = 1`
when `⟨u, o⟩ = 1`. Both are read in `H₁(T², T² ∖ N)`, through which the collapse factors as a map
of pairs: there the core is homotopic to a parallel copy missing it, and the fibre circle is the
image of `o` under the fibre chart, on which the collapse is the inclusion
`(ℝ, ℝ ∖ 0) → (ℝ⁺, ℝ⁺ ∖ 0)`. A homological reading through `c_*[T²]` would see nothing, since
`H₂(ℝ⁺) = 0`.

**The shriek map.** The shriek map `i_!` of `TauCeti.IsFramedTube.shriek` follows the convention
"fibre followed by core", so `i_![T²]` is the class of `N` oriented by `-∂_x`: `i_![T²] = -[S¹]`
(`TauCeti.shriek_torusFundamentalClass`), which is `[N]` for this orientation of `N`. The parallel
copy `x ↦ (x, y₀ + 1/2)` of the core is homotopic to it and misses it, so `i_!` kills the image of
the homology of `N`, and in particular `a = i_*[S¹]` (`TauCeti.shriek_map_torusCore`, an instance of
`TauCeti.IsFramedTube.shriek_map_eq_zero_of_homotopic`). The fibre circle `y ↦ (x₀, y)`
(`TauCeti.torusFiberCircle`) crosses the tube once, in the direction of `o`, so `i_! b = [x₀]` for
its class `b = [pt × S¹]` (`TauCeti.shriek_map_torusFiberCircle`): exchanging the factors of the
torus carries the tube onto the product of the fibre chart with the identity, the
relative cross product of the image of `[S¹]` with the class of a point is the image of their
absolute cross product (`TopCat.singularHomologyCross_comp_singularHomologyπ`), and that is the
image of `[S¹]` under the inclusion of a slice
(`TopCat.singularHomology₀Section_singularHomologyCross`).

The cap product formula of `TauCeti.IsFramedTube` is stated over a commutative ring `k` with the
`k`-linear structure of `ModuleCat k`; for `k = ℤ` that structure is made the preferred instance
here, rather than the `ℤ`-linear structure of a preadditive category.

## Main definitions

* `TauCeti.torusTube`: the framed tube `(x, v) ↦ (x, y₀ + arctan v / π)` around `S¹ × {y₀}`.
* `TauCeti.torusFiberClass`: the orientation `∂_y` of its fibre, in `H₁(ℝ, ℝ ∖ 0; ℤ)`.
* `TauCeti.torusFundamentalClass`: the fundamental class `[S¹] × [S¹]` of the torus, with
  coefficients `ℤ ⊗ ℤ`.
* `TauCeti.torusFiberCircle`: the fibre circle `y ↦ (x₀, y)`.

## Main results

* `TauCeti.isFramedTube_torusTube`: the tube is a framed tube.
* `TauCeti.span_torusFiberClass_eq_top`: the orientation of the fibre generates its local homology.
* `TauCeti.torusFundamentalClass_eq_singularHomologyCross`: `[T²] = [S¹] × [S¹]`.
* `TauCeti.isFundamentalClass_torusFundamentalClass`: `[T²]` is a fundamental class.
* `TauCeti.singularHomologyToLocalHomology_torusFundamentalClass`: `[T²]` is locally `[S¹] × o`.
* `TauCeti.singularCap_pontryaginThomCollapse_torusTube`: `[T²] ⌢ c^* u = -⟨u, o⟩ • i_*[S¹]`.
* `TauCeti.singularKronecker_pontryaginThomCollapse_torusTube_map_torusCore`: `⟨c^* u, i_* x⟩ = 0`,
  so `β(a) = 0`.
* `TauCeti.singularKronecker_pontryaginThomCollapse_torusTube_map_torusFiberCircle`:
  `⟨c^* u, b⟩ = ⟨u, o⟩`, so `β(b) = 1` when `⟨u, o⟩ = 1`.
* `TauCeti.shriek_torusFundamentalClass`: `i_![T²] = -[S¹]`.
* `TauCeti.shriek_map_torusCore`: `i_!` vanishes on the image of `i_*`, so `i_! a = 0`.
* `TauCeti.shriek_map_torusFiberCircle`: `i_! b = [x₀]`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Example 3.31 (the cap product on the torus).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Remarks 9.2.4 and 9.2.5.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicTopology Topology Set Real

namespace TauCeti

/-- The circle of period `1`. -/
local notation "𝕋" => AddCircle (1 : ℝ)

/-! ### The framed tube -/

/-- The fibre chart of the tube around `S¹ × {y₀}`: the increasing open embedding
`v ↦ y₀ + arctan v / π` of `ℝ` onto the open arc of length `1` centred at `y₀`. -/
def torusFiberChart (y₀ : ℝ) (v : ℝ) : 𝕋 :=
  ((y₀ + arctan v / π : ℝ) : 𝕋)

/-- The value of the fibre chart. -/
theorem torusFiberChart_apply (y₀ v : ℝ) :
    torusFiberChart y₀ v = ((y₀ + arctan v / π : ℝ) : 𝕋) :=
  (rfl)

/-- The fibre chart is an open embedding. -/
theorem isOpenEmbedding_torusFiberChart (y₀ : ℝ) : IsOpenEmbedding (torusFiberChart y₀) := by
  have hmem (v : ℝ) : y₀ + arctan v / π ∈ Ico (y₀ - 1 / 2) (y₀ - 1 / 2 + 1) := by
    have h₁ : -(1 / 2) < arctan v / π := by
      rw [lt_div_iff₀ pi_pos]; linarith [neg_pi_div_two_lt_arctan v]
    have h₂ : arctan v / π < 1 / 2 := by
      rw [div_lt_iff₀ pi_pos]; linarith [arctan_lt_pi_div_two v]
    constructor <;> linarith
  refine .of_continuous_injective_isOpenMap (by unfold torusFiberChart; fun_prop)
    (fun v w hvw ↦ arctan_injective ?_) ?_
  · have := AddCircle.injOn_coe_Ico (1 : ℝ) (y₀ - 1 / 2) (hmem v) (hmem w) hvw
    rwa [add_right_inj, div_left_inj₀ pi_ne_zero] at this
  · exact QuotientAddGroup.isOpenMap_coe.comp ((Homeomorph.addLeft y₀).isOpenMap.comp
      ((Homeomorph.mulRight₀ π⁻¹ (by positivity)).isOpenMap.comp isOpenEmbedding_arctan.isOpenMap))

/-- The fibre chart sends `0` to `y₀`. -/
@[simp]
theorem torusFiberChart_zero (y₀ : ℝ) : torusFiberChart y₀ 0 = y₀ := by
  simp [torusFiberChart_apply]

/-- Only `0` is sent to `y₀` by the fibre chart. -/
theorem preimage_torusFiberChart_singleton (y₀ : ℝ) :
    torusFiberChart y₀ ⁻¹' {(y₀ : 𝕋)} = {0} := by
  rw [← torusFiberChart_zero y₀, ← image_singleton,
    (isOpenEmbedding_torusFiberChart y₀).injective.preimage_image]

/-- The core `x ↦ (x, y₀)` of the tube: the circle `S¹ × {y₀}` of the torus. -/
def torusCore (y₀ : ℝ) (x : 𝕋) : 𝕋 × 𝕋 :=
  (x, y₀)

/-- The value of the core. -/
@[simp]
theorem torusCore_apply (y₀ : ℝ) (x : 𝕋) : torusCore y₀ x = (x, (y₀ : 𝕋)) :=
  (rfl)

/-- The tube `(x, v) ↦ (x, y₀ + arctan v / π)` around `S¹ × {y₀}`, framed by `∂_y`. -/
def torusTube (y₀ : ℝ) (p : 𝕋 × ℝ) : 𝕋 × 𝕋 :=
  (p.1, torusFiberChart y₀ p.2)

/-- The value of the tube. -/
@[simp]
theorem torusTube_apply (y₀ : ℝ) (p : 𝕋 × ℝ) : torusTube y₀ p = (p.1, torusFiberChart y₀ p.2) :=
  (rfl)

/-- **The circle `S¹ × {y₀}` is framed in the torus**: `(x, v) ↦ (x, y₀ + arctan v / π)` is a framed
tube around the core `x ↦ (x, y₀)`. -/
theorem isFramedTube_torusTube (y₀ : ℝ) : IsFramedTube (torusCore y₀) (torusTube y₀) where
  isOpenEmbedding := IsOpenEmbedding.id.prodMap (isOpenEmbedding_torusFiberChart y₀)
  apply_zero x := by simp

/-! ### The orientation of the fibre -/

/-- The fibre chart identifies the local homology of `ℝ` at `0` with that of the circle at `y₀`. -/
private def torusFiberLocalIso (y₀ : ℝ) :
    localHomology (𝟙_ (ModuleCat.{0} ℤ)) ({0} : Set ℝ) 1 ≅
      localHomology (𝟙_ (ModuleCat.{0} ℤ)) ({(y₀ : 𝕋)} : Set 𝕋) 1 :=
  have := isIso_localHomologyMap (𝟙_ (ModuleCat.{0} ℤ))
    ⟨torusFiberChart y₀, (isOpenEmbedding_torusFiberChart y₀).continuous⟩
    (isOpenEmbedding_torusFiberChart y₀) (preimage_torusFiberChart_singleton y₀) isClosed_singleton
    (singleton_subset_iff.2 ⟨0, torusFiberChart_zero y₀⟩) 1
  asIso (localHomologyMap (𝟙_ (ModuleCat.{0} ℤ))
    ⟨torusFiberChart y₀, (isOpenEmbedding_torusFiberChart y₀).continuous⟩
    (preimage_torusFiberChart_singleton y₀).subset 1)

/-- **The orientation `∂_y` of the fibre**: the class of `H₁(ℝ, ℝ ∖ 0; ℤ)` that the fibre chart
carries to the local class at `y₀` of the circuit class `[S¹]` of the circle. -/
def torusFiberClass (y₀ : ℝ) :
    (TopPair.ofSubset (X := TopCat.of ℝ) {(0 : ℝ)}ᶜ).singularHomology
      (C := ModuleCat.{0} ℤ) (𝟙_ _) 1 :=
  (torusFiberLocalIso y₀).inv (singularHomologyToLocalHomology (M := 𝕋) (𝟙_ (ModuleCat.{0} ℤ))
    (y₀ : 𝕋) 1 (AddCircle.fundamentalClass 1))

/-- The fibre chart carries the orientation of the fibre to the local class of `[S¹]` at `y₀`. -/
theorem localHomologyMap_torusFiberClass (y₀ : ℝ) :
    localHomologyMap (𝟙_ (ModuleCat.{0} ℤ))
        ⟨torusFiberChart y₀, (isOpenEmbedding_torusFiberChart y₀).continuous⟩
        (preimage_torusFiberChart_singleton y₀).subset 1 (torusFiberClass y₀) =
      singularHomologyToLocalHomology (M := 𝕋) (𝟙_ (ModuleCat.{0} ℤ)) (y₀ : 𝕋) 1
        (AddCircle.fundamentalClass 1) :=
  (torusFiberLocalIso y₀).inv_hom_id_apply _

/-- The orientation of the fibre generates the local homology `H₁(ℝ, ℝ ∖ 0; ℤ)`, since `[S¹]` is a
fundamental class of the circle. -/
theorem span_torusFiberClass_eq_top (y₀ : ℝ) : Submodule.span ℤ {torusFiberClass y₀} = ⊤ := by
  have h := (isFundamentalClass_iff _).1 (AddCircle.isFundamentalClass_fundamentalClass 1) (y₀ : 𝕋)
  rwa [← (torusFiberLocalIso y₀).toLinearEquiv.symm.span_singleton_apply_eq_top_iff] at h

-- The Pontryagin–Thom formulas of `TauCeti.IsFramedTube` are stated over a commutative ring `k`,
-- with the `k`-linear structure of `ModuleCat k`; for `k = ℤ` instance search would otherwise find
-- the `ℤ`-linear structure of a preadditive category, which is not the one of those statements.
attribute [local instance high] ModuleCat.instLinear

/-! ### The local class of the torus along the core -/

/-- The fibre chart sends the complement of `0` into the complement of `y₀`. -/
private lemma mapsTo_torusFiberChart_compl (y₀ : ℝ) :
    MapsTo (torusFiberChart y₀) ({0}ᶜ : Set ℝ) ({(y₀ : 𝕋)}ᶜ : Set 𝕋) := fun _ hv hc ↦
  hv ((preimage_torusFiberChart_singleton y₀).subset hc)

/-- The complement of a point of the torus is the union of the preimages of the complements of
its coordinates. -/
private lemma mapsTo_compl_union (y₀ : ℝ) (s : 𝕋) :
    MapsTo (𝟙 (TopCat.of 𝕋 ⊗ TopCat.of 𝕋) : TopCat.of 𝕋 ⊗ TopCat.of 𝕋 ⟶ TopCat.of (𝕋 × 𝕋))
      (fst (TopCat.of 𝕋) (TopCat.of 𝕋) ⁻¹' ({s}ᶜ : Set (TopCat.of 𝕋)) ∪
        snd (TopCat.of 𝕋) (TopCat.of 𝕋) ⁻¹' ({(y₀ : 𝕋)}ᶜ : Set (TopCat.of 𝕋)))
      ({torusCore y₀ s}ᶜ : Set (TopCat.of (𝕋 × 𝕋))) := by
  rw [TopCat.preimage_fst_compl_union_preimage_snd_compl]
  exact fun _ hp ↦ hp

/-- The local cross product of the torus at `(s, y₀)`: the relative cross product of
`(S¹, S¹ ∖ s)` and `(S¹, S¹ ∖ y₀)` followed by the shuffle map of the product of pairs. -/
private def torusLocalCross (y₀ : ℝ) (s : 𝕋) :
    HomologicalComplex.homology
        ((TopPair.ofSubset ({s}ᶜ : Set (TopCat.of 𝕋))).singularChainComplex
          (𝟙_ (ModuleCat.{0} ℤ))) 1 ⊗
      HomologicalComplex.homology
        ((TopPair.ofSubset ({(y₀ : 𝕋)}ᶜ : Set (TopCat.of 𝕋))).singularChainComplex (𝟙_ _)) 1 ⟶
      (TopPair.ofSubset ({torusCore y₀ s}ᶜ : Set (TopCat.of (𝕋 × 𝕋)))).singularHomology
        (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ _) 2 :=
  HomologicalComplex.homologyCross
      ((TopPair.ofSubset ({s}ᶜ : Set (TopCat.of 𝕋))).singularChainComplex (𝟙_ _))
      ((TopPair.ofSubset ({(y₀ : 𝕋)}ᶜ : Set (TopCat.of 𝕋))).singularChainComplex (𝟙_ _))
      1 1 2 rfl ≫
    HomologicalComplex.homologyMap (TopCat.shufflePair (TopCat.of 𝕋) (TopCat.of 𝕋) {s}ᶜ
      {(y₀ : 𝕋)}ᶜ (𝟙_ _) (𝟙_ _)) 2 ≫
    TopPair.singularHomologyMap (TopPair.ofSubsetMap (X := TopCat.of 𝕋 ⊗ TopCat.of 𝕋)
      (Y := TopCat.of (𝕋 × 𝕋)) (𝟙 _) (mapsTo_compl_union y₀ s)) (𝟙_ _ ⊗ 𝟙_ _) 2

/-- At a point `s` of the core, the local cross product of `TauCeti.IsFramedTube.localCross`, core
first, is the fibre chart on the second factor followed by the local cross product of the torus:
the tube is the product of the identity and the fibre chart, and the coefficient braiding of
`ℤ ⊗ ℤ` is the identity. -/
private lemma localCross_torusTube (y₀ : ℝ) (s : 𝕋) :
    (isFramedTube_torusTube y₀).localCross (𝟙_ (ModuleCat.{0} ℤ)) s 1 1 2 rfl =
      (𝟙 _ ⊗ₘ TopPair.singularHomologyMap (TopPair.ofSubsetMap
          (TopCat.ofHom ⟨torusFiberChart y₀, (isOpenEmbedding_torusFiberChart y₀).continuous⟩)
          (mapsTo_torusFiberChart_compl y₀)) (𝟙_ _) 1) ≫ torusLocalCross y₀ s := by
  have hβ : (β_ (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ _)).hom = 𝟙 _ := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  have hpair : (isFramedTube_torusTube y₀).localPairMap s =
      TopPair.ofSubsetMap (𝟙 (TopCat.of 𝕋) ⊗ₘ
          TopCat.ofHom ⟨torusFiberChart y₀, (isOpenEmbedding_torusFiberChart y₀).continuous⟩)
        (TopCat.mapsTo_tensorHom_preimage_union _ _ (fun _ h ↦ h)
          (mapsTo_torusFiberChart_compl y₀)) ≫
        TopPair.ofSubsetMap (X := TopCat.of 𝕋 ⊗ TopCat.of 𝕋) (Y := TopCat.of (𝕋 × 𝕋)) (𝟙 _)
          (mapsTo_compl_union y₀ s) := by
    refine TopPair.hom_ext_of_fst _ (ConcreteCategory.hom_ext _ _ fun p ↦
      (IsFramedTube.localPairMap_fst_apply _ s p).trans ?_)
    simp only [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
    -- The points lie in `TopCat.of (𝕋 × 𝕋)` and in the categorical product
    -- `TopCat.of 𝕋 ⊗ TopCat.of 𝕋`, which agree only up to unfolding, so `rw` cannot match them.
    erw [TopPair.ofSubsetMap_fst_apply, TopPair.ofSubsetMap_fst_apply]
    rfl
  have hnat := TopCat.shufflePair_naturality (TopCat.of 𝕋) (TopCat.of ℝ) {s}ᶜ {(0 : ℝ)}ᶜ
    (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ _) (𝟙 (TopCat.of 𝕋)) (fun _ h ↦ h)
    (TopCat.ofHom ⟨torusFiberChart y₀, (isOpenEmbedding_torusFiberChart y₀).continuous⟩)
    (mapsTo_torusFiberChart_compl y₀)
  have hid : TopPair.ofSubsetMap (𝟙 (TopCat.of 𝕋)) (fun _ h ↦ h) =
      𝟙 (TopPair.ofSubset ({s}ᶜ : Set (TopCat.of 𝕋))) := TopPair.ofSubsetMap_id _
  rw [hid, TopPair.singularChainComplexMap_id] at hnat
  have hcross := HomologicalComplex.homologyCross_naturality
    (𝟙 ((TopPair.ofSubset ({s}ᶜ : Set (TopCat.of 𝕋))).singularChainComplex
      (𝟙_ (ModuleCat.{0} ℤ))))
    (TopPair.singularChainComplexMap (TopPair.ofSubsetMap
      (TopCat.ofHom ⟨torusFiberChart y₀, (isOpenEmbedding_torusFiberChart y₀).continuous⟩)
      (mapsTo_torusFiberChart_compl y₀)) (𝟙_ _)) 1 1 2 rfl
  rw [HomologicalComplex.homologyMap_id] at hcross
  rw [IsFramedTube.localCross_def, hβ,
    CategoryTheory.Functor.map_id, NatTrans.id_app, HomologicalComplex.homologyMap_id,
    Category.id_comp, hpair, TopPair.singularHomologyMap_comp]
  have h1 := congrArg (HomologicalComplex.homologyMap · 2) hnat
  simp only [HomologicalComplex.homologyMap_comp] at h1
  -- `TopPair.singularHomologyMap` is by definition the map induced on homology by
  -- `TopPair.singularChainComplexMap`, which `rw` does not see through.
  erw [reassoc_of% h1.symm, reassoc_of% hcross.symm]
  rfl

/-- The local class at `(s, y₀)` of a cross product `a × b` is the image under the tube of the local
class of `a` at `s` times any `w` that the fibre chart carries to the local class of `b` at `y₀`. -/
private lemma singularHomologyToLocalHomology_singularHomologyCross (y₀ : ℝ) (s : 𝕋)
    (a b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _)).obj (TopCat.of 𝕋))
    (w : (TopPair.ofSubset (X := TopCat.of ℝ) {(0 : ℝ)}ᶜ).singularHomology
      (C := ModuleCat.{0} ℤ) (𝟙_ _) 1)
    (hw : localHomologyMap (𝟙_ (ModuleCat.{0} ℤ))
        ⟨torusFiberChart y₀, (isOpenEmbedding_torusFiberChart y₀).continuous⟩
        (preimage_torusFiberChart_singleton y₀).subset 1 w =
      singularHomologyToLocalHomology (M := 𝕋) (𝟙_ (ModuleCat.{0} ℤ)) (y₀ : 𝕋) 1 b) :
    singularHomologyToLocalHomology (M := 𝕋 × 𝕋) (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ _) (torusCore y₀ s)
        2 (TopCat.singularHomologyCross (TopCat.of 𝕋) (TopCat.of 𝕋) (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ _)
          1 1 2 rfl (a ⊗ₜ b)) =
      ((isFramedTube_torusTube y₀).localCross (𝟙_ _) s 1 1 2 rfl).hom
        (singularHomologyToLocalHomology (𝟙_ _) s 1 a ⊗ₜ w) := by
  rw [localHomologyMap_def] at hw
  have hA := TopCat.singularHomologyCross_comp_singularHomologyπ_union (TopCat.of 𝕋) (TopCat.of 𝕋)
    {s}ᶜ {(y₀ : 𝕋)}ᶜ (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ _) 1 1 2 rfl
  have hι := TopPair.singularHomologyπ_comp_singularHomologyMap_ofSubsetMap_id
    (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ _) (mapsTo_compl_union y₀ s) 2
  have key : TopCat.singularHomologyCross (TopCat.of 𝕋) (TopCat.of 𝕋) (𝟙_ (ModuleCat.{0} ℤ))
      (𝟙_ _) 1 1 2 rfl ≫ (TopPair.ofSubset ({torusCore y₀ s}ᶜ :
        Set (TopCat.of (𝕋 × 𝕋)))).singularHomologyπ (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ _) 2 =
      ((TopPair.ofSubset ({s}ᶜ : Set (TopCat.of 𝕋))).singularHomologyπ (𝟙_ _) 1 ⊗ₘ
        (TopPair.ofSubset ({(y₀ : 𝕋)}ᶜ : Set (TopCat.of 𝕋))).singularHomologyπ (𝟙_ _) 1) ≫
        torusLocalCross y₀ s :=
    -- As in `TopCat.singularHomologyCross_comp_singularHomologyπ_union`, the composites are
    -- reassociated by unification, since `rw` does not match `Category.assoc` across the two
    -- presentations of the homology objects.
    (_ ≫= hι.symm).trans <| (Category.assoc _ _ _).symm.trans <| (hA =≫ _).trans <|
      (Category.assoc _ _ _).trans (_ ≫= Category.assoc _ _ _)
  have hw' := hw.trans (singularHomologyToLocalHomology_eq_singularHomologyπ _ _ b)
  refine (singularHomologyToLocalHomology_eq_singularHomologyπ _ _ _).trans
    (((congrArg (fun φ ↦ φ.hom (a ⊗ₜ b)) key).trans ?_).trans
      (congrArg (fun φ ↦ φ.hom (singularHomologyToLocalHomology (𝟙_ _) s 1 a ⊗ₜ w))
        (localCross_torusTube y₀ s)).symm)
  exact congrArg (torusLocalCross y₀ s).hom (congrArg₂ (· ⊗ₜ ·)
    (singularHomologyToLocalHomology_eq_singularHomologyπ _ _ a).symm hw'.symm)

/-- **The fundamental class of the torus**, `[T²] = [S¹] × [S¹]` oriented by `(∂_x, ∂_y)`, with
coefficients `ℤ ⊗ ℤ`, the coefficients of the source of the shriek map and of the cap product
formula: the class of the parameter torus `TauCeti.addCircleProdFundamentalClass 1 1` carried
along `ℤ ≅ ℤ ⊗ ℤ`. -/
def torusFundamentalClass :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ _)).obj
      (TopCat.of (𝕋 × 𝕋)) :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv).app _
    (addCircleProdFundamentalClass 1 1)

/-- The fundamental class of the torus is the cross product `[S¹] × [S¹]` of the circuit classes. -/
theorem torusFundamentalClass_eq_singularHomologyCross :
    torusFundamentalClass = TopCat.singularHomologyCross (TopCat.of 𝕋) (TopCat.of 𝕋)
      (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ _) 1 1 2 rfl
      (AddCircle.fundamentalClass 1 ⊗ₜ AddCircle.fundamentalClass 1) := by
  rw [torusFundamentalClass, addCircleProdFundamentalClass_def,
    TopCat.singularHomologyCrossBilinear_apply]
  exact Iso.hom_inv_id_apply
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).mapIso (λ_ _) |>.app _) _

/-- The fundamental class of the torus is a fundamental class: it is the fundamental class
`TauCeti.addCircleProdFundamentalClass 1 1` with its coefficients carried along `ℤ ≅ ℤ ⊗ ℤ`. -/
theorem isFundamentalClass_torusFundamentalClass :
    IsFundamentalClass (M := 𝕋 × 𝕋) torusFundamentalClass :=
  (isFundamentalClass_singularHomologyFunctor_map_app_iff (λ_ (𝟙_ (ModuleCat.{0} ℤ))).symm _).2
    (isFundamentalClass_addCircleProdFundamentalClass 1 1)

/-- **The torus is locally `[S¹] × o`, core first.** At every point `(s, y₀)` of the core, the local
class of `[T²]` is the image under the tube of the local class of `[S¹]` at `s`, oriented by `∂_x`,
times the orientation `o` of the fibre: `S¹ × {y₀}` oriented by `∂_x` follows the convention of
Barraud, Damian, Humilière and Oancea, Remark 9.2.4. -/
theorem singularHomologyToLocalHomology_torusFundamentalClass (y₀ : ℝ) (s : 𝕋) :
    singularHomologyToLocalHomology (M := 𝕋 × 𝕋) (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ _) (torusCore y₀ s)
        2 torusFundamentalClass =
      ((isFramedTube_torusTube y₀).localCross (𝟙_ _) s 1 1 2 rfl).hom
        (singularHomologyToLocalHomology (𝟙_ _) s 1 (AddCircle.fundamentalClass 1) ⊗ₜ
          torusFiberClass y₀) := by
  rw [torusFundamentalClass_eq_singularHomologyCross]
  exact singularHomologyToLocalHomology_singularHomologyCross y₀ s _ _ _
    (localHomologyMap_torusFiberClass y₀)

/-! ### The sign of the cap product formula -/

/-- **The sign on the torus.** For every `u ∈ H¹(ℝ⁺, ℝ⁺ ∖ 0; ℤ)`, the class `c^* u` pulled back by
the Pontryagin–Thom collapse `c : T² → ℝ⁺` of the tube around `S¹ × {y₀}` caps the fundamental class
of the torus to `-⟨u, o⟩` times the image of `[S¹]`: `[T²] ⌢ c^* u = -⟨u, o⟩ • i_*[S¹]`. For
`⟨u, o⟩ = 1` this is Hatcher's `[T²] ⌢ β = -a` (Example 3.31), the sign `(-1)^(n k)` of the
general formula for `n = k = 1`. -/
theorem singularCap_pontryaginThomCollapse_torusTube (y₀ : ℝ)
    (u : (onePointThomPair ℝ).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ _) 1) :
    (TopCat.of (𝕋 × 𝕋)).singularCap ℤ (𝟙 (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ _)) (λ_ (𝟙_ _)).hom 1 1 2
        rfl (TopCat.singularCohomologyMap (TopCat.ofHom
          (pontryaginThomCollapseMap (isFramedTube_torusTube y₀).isOpenEmbedding)) 1
          ((onePointThomPair ℝ).singularCohomologyπ (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ _) 1 u))
        torusFundamentalClass =
      -((TopPair.ofSubset (X := TopCat.of ℝ) {(0 : ℝ)}ᶜ).singularKronecker ℤ 1
          (TopPair.singularCohomologyMap (onePointThomPairIncl ℝ) 1 u) (torusFiberClass y₀) : ℤ) •
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _)).map
          (TopCat.ofHom ⟨torusCore y₀, (isFramedTube_torusTube y₀).continuous⟩)
          (AddCircle.fundamentalClass 1) := by
  have := IsFramedTube.singularCap_pontryaginThomCollapse_of_singularHomologyToLocalHomology_eq
    (𝟙_ _) (E := ℝ) (isFramedTube_torusTube y₀) (p := 0) (q := 1) (Module.finrank_self ℝ)
    (Module.finrank_self ℝ) (span_torusFiberClass_eq_top y₀) u
    (singularHomologyToLocalHomology_torusFundamentalClass y₀)
  rw [show ∀ x : ℤ, (-1) ^ ((0 + 1) * 1) * x = -x from fun x ↦ by ring] at this
  exact this

/-! ### The shriek map -/

/-- **The shriek map on the fundamental class**: `i_![T²] = -[S¹]`. The shriek map orients the core
"fibre followed by core", so `i_![T²]` is the fundamental class of `S¹ × {y₀}` oriented by `-∂_x`,
the orientation for which `(∂_y, -∂_x)` is that of the torus. -/
theorem shriek_torusFundamentalClass (y₀ : ℝ) :
    (isFramedTube_torusTube y₀).shriek (𝟙_ (ModuleCat.{0} ℤ))
        (isFramedTube_torusTube y₀).isClosed_range (Module.finrank_self ℝ)
        (torusFiberClass y₀) (span_torusFiberClass_eq_top y₀) 1 2 rfl torusFundamentalClass =
      -AddCircle.fundamentalClass 1 := by
  have := IsFramedTube.shriek_eq_neg_one_pow_smul_of_singularHomologyToLocalHomology_eq
    (𝟙_ _) (E := ℝ) (isFramedTube_torusTube y₀) (p := 0) (q := 1) (Module.finrank_self ℝ)
    (Module.finrank_self ℝ) (span_torusFiberClass_eq_top y₀)
    (singularHomologyToLocalHomology_torusFundamentalClass y₀)
  rw [this]
  exact neg_one_smul ℤ _

/-- Rotating the second factor by half a turn moves the core off itself. -/
private def torusCoreHomotopy (y₀ : ℝ) :
    ContinuousMap.Homotopy (⟨torusCore y₀, (isFramedTube_torusTube y₀).continuous⟩ : C(𝕋, 𝕋 × 𝕋))
      ⟨torusCore (y₀ + 1 / 2), (isFramedTube_torusTube (y₀ + 1 / 2)).continuous⟩ where
  toFun p := (p.2, ((y₀ + (p.1 : ℝ) / 2 : ℝ) : 𝕋))
  continuous_toFun := by fun_prop
  map_zero_left x := by simp
  map_one_left x := by simp

/-- The parallel copy `x ↦ (x, y₀ + 1/2)` of the core misses the core. -/
private lemma torusCore_add_half_notMem_range (y₀ : ℝ) (x : 𝕋) :
    torusCore (y₀ + 1 / 2) x ∉ range (torusCore y₀) := by
  rintro ⟨y, hy⟩
  have h := AddCircle.injOn_coe_Ico (1 : ℝ) y₀ ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
    (congrArg Prod.snd hy)
  linarith

/-- **The shriek map kills the classes of the core**: for every `x ∈ H_n(S¹; ℤ ⊗ ℤ)`,
`i_!(i_* x) = 0`. The parallel copy `x ↦ (x, y₀ + 1/2)` of the core is homotopic to it and misses
it, so `i_* x` vanishes in the homology of the torus relative to the complement of the core. For `x`
the circuit class `[S¹]` carried to the coefficients `ℤ ⊗ ℤ`, this is `i_! a = 0` for
`a = [S¹ × pt]`. -/
theorem shriek_map_torusCore (y₀ : ℝ) {q n : ℕ} (hn : 1 + q = n)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ _)).obj
      (TopCat.of 𝕋)) :
    (isFramedTube_torusTube y₀).shriek (𝟙_ (ModuleCat.{0} ℤ))
        (isFramedTube_torusTube y₀).isClosed_range (Module.finrank_self ℝ)
        (torusFiberClass y₀) (span_torusFiberClass_eq_top y₀) q n hn
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ _)).map
          (TopCat.ofHom ⟨torusCore y₀, (isFramedTube_torusTube y₀).continuous⟩) x) = 0 :=
  (isFramedTube_torusTube y₀).shriek_map_eq_zero_of_homotopic _ _ _ _ _ ⟨torusCoreHomotopy y₀⟩
    (torusCore_add_half_notMem_range y₀) q n hn x

/-- The exchange of the factors of the torus, as a homeomorphism onto the categorical product. -/
private def torusSwap : TopCat.of (𝕋 × 𝕋) ≃ₜ (TopCat.of 𝕋 ⊗ TopCat.of 𝕋 : TopCat) :=
  Homeomorph.prodComm 𝕋 𝕋

/-- Exchanging the factors of the torus carries the complement of the core `S¹ × {y₀}` onto the
complement of `{y₀} × S¹`. -/
private def torusSwapIso (y₀ : ℝ) :
    TopPair.ofSubset (X := TopCat.of (𝕋 × 𝕋)) (range (torusCore y₀))ᶜ ≅
      TopPair.ofSubset (fst (TopCat.of 𝕋) (TopCat.of 𝕋) ⁻¹' ({(y₀ : 𝕋)}ᶜ : Set (TopCat.of 𝕋))) :=
  TopPair.ofSubsetIso (X := TopCat.of (𝕋 × 𝕋)) (Y := TopCat.of 𝕋 ⊗ TopCat.of 𝕋)
    torusSwap fun p ↦ by
      refine not_congr ⟨fun ⟨x, hx⟩ ↦ ?_, fun hp ↦ ⟨p.1, Prod.ext rfl hp.symm⟩⟩
      exact (congrArg Prod.snd hx).symm

/-- The exchange of the factors of the torus sends `(x, y)` to `(y, x)`. -/
private lemma torusSwapIso_hom_fst_apply (y₀ : ℝ) (p : 𝕋 × 𝕋) :
    TopPair.Hom.fst (torusSwapIso y₀).hom p = (p.2, p.1) := by
  rw [torusSwapIso, TopPair.ofSubsetIso_hom]
  -- As in `localCross_torusTube`, the point is read in `TopCat.of (𝕋 × 𝕋)`.
  erw [TopPair.ofSubsetMap_fst_apply]
  rfl

/-- After exchanging the factors of the torus, the tube is the fibre chart times the identity. -/
private lemma tubePairMap_comp_torusSwapIso_hom (y₀ : ℝ) :
    (isFramedTube_torusTube y₀).tubePairMap ≫ (torusSwapIso y₀).hom =
      TopPair.ofSubsetMap (TopCat.ofHom ⟨torusFiberChart y₀,
          (isOpenEmbedding_torusFiberChart y₀).continuous⟩ ⊗ₘ 𝟙 (TopCat.of 𝕋))
        (TopCat.mapsTo_tensorHom_preimage_fst _ _ (mapsTo_torusFiberChart_compl y₀)) :=
  TopPair.hom_ext_of_fst _ <| ConcreteCategory.hom_ext _ _ fun p ↦ by
    rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
    -- As in `localCross_torusTube`, the points are read in two presentations of the torus.
    erw [torusSwapIso_hom_fst_apply, IsFramedTube.tubePairMap_fst_apply,
      TopPair.ofSubsetMap_fst_apply]
    rfl

/-- The Thom isomorphism of the tube, followed by the exchange of the factors of the torus, is the
fibre chart on the first factor followed by the relative cross product of `(S¹, S¹ ∖ y₀)` with `S¹`.
-/
private lemma singularHomologyCrossRel_comp_torusSwapIso (y₀ : ℝ) :
    TopCat.singularHomologyCrossRel (TopCat.of ℝ) (TopCat.of 𝕋) {(0 : ℝ)}ᶜ
        (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ _) 1 0 1 rfl ≫
      TopPair.singularHomologyMap (isFramedTube_torusTube y₀).tubePairMap (𝟙_ _ ⊗ 𝟙_ _) 1 ≫
        TopPair.singularHomologyMap (torusSwapIso y₀).hom (𝟙_ _ ⊗ 𝟙_ _) 1 =
      (TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom ⟨torusFiberChart y₀,
          (isOpenEmbedding_torusFiberChart y₀).continuous⟩) (mapsTo_torusFiberChart_compl y₀))
          (𝟙_ _) 1 ▷ _) ≫
        TopCat.singularHomologyCrossRel (TopCat.of 𝕋) (TopCat.of 𝕋) {(y₀ : 𝕋)}ᶜ
          (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ _) 1 0 1 rfl := by
  have h := TopCat.singularHomologyCrossRel_naturality (TopCat.of ℝ) (TopCat.of 𝕋) {(0 : ℝ)}ᶜ
    (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ _) 1 0 1 rfl
    (TopCat.ofHom ⟨torusFiberChart y₀, (isOpenEmbedding_torusFiberChart y₀).continuous⟩)
    (mapsTo_torusFiberChart_compl y₀) (𝟙 (TopCat.of 𝕋))
  rw [CategoryTheory.Functor.map_id, tensorHom_id] at h
  rw [h, ← TopPair.singularHomologyMap_comp, tubePairMap_comp_torusSwapIso_hom]

/-- The fibre circle `y ↦ (x₀, y)` of the torus, whose class is `b = [pt × S¹]`. -/
def torusFiberCircle (x₀ : 𝕋) : C(𝕋, 𝕋 × 𝕋) := ⟨fun y ↦ (x₀, y), by fun_prop⟩

@[simp]
theorem torusFiberCircle_apply (x₀ y : 𝕋) : torusFiberCircle x₀ y = (x₀, y) :=
  (rfl)

/-- After exchanging the factors of the torus, the fibre circle is the slice `y ↦ (y, x₀)`. -/
private lemma singularHomologyπ_torusFiberCircle (y₀ : ℝ) (x₀ : 𝕋)
    (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _ ⊗ 𝟙_ _)).obj (TopCat.of 𝕋)) :
    TopPair.singularHomologyMap (torusSwapIso y₀).hom (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ _) 1
        ((TopPair.ofSubset (X := TopCat.of (𝕋 × 𝕋)) (range (torusCore y₀))ᶜ).singularHomologyπ
          (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ _) 1
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _ ⊗ 𝟙_ _)).map
            (TopCat.ofHom (torusFiberCircle x₀)) a)) =
      (TopPair.ofSubset (fst (TopCat.of 𝕋) (TopCat.of 𝕋) ⁻¹'
          ({(y₀ : 𝕋)}ᶜ : Set (TopCat.of 𝕋)))).singularHomologyπ (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ _) 1
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _ ⊗ 𝟙_ _)).map
          (lift (𝟙 (TopCat.of 𝕋)) (TopCat.ofHom (ContinuousMap.const (TopCat.of 𝕋) x₀))) a) := by
  have h := TopPair.singularHomologyπ_naturality (torusSwapIso y₀).hom
    (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ _) 1
  have hj : TopCat.ofHom (torusFiberCircle x₀) ≫ TopPair.Hom.fst (torusSwapIso y₀).hom =
      lift (𝟙 (TopCat.of 𝕋)) (TopCat.ofHom (ContinuousMap.const (TopCat.of 𝕋) x₀)) := by
    refine ConcreteCategory.hom_ext _ _ fun y ↦ ?_
    exact torusSwapIso_hom_fst_apply y₀ _
  refine (congrArg (fun φ ↦ φ.hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (𝟙_ _ ⊗ 𝟙_ _)).map (TopCat.ofHom (torusFiberCircle x₀)) a)) h.symm).trans
      (congrArg ((TopPair.ofSubset (fst (TopCat.of 𝕋) (TopCat.of 𝕋) ⁻¹'
        ({(y₀ : 𝕋)}ᶜ : Set (TopCat.of 𝕋)))).singularHomologyπ (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ _) 1).hom
          ?_)
  rw [← hj]
  have hc := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _ ⊗ 𝟙_ _)).map_comp
    (TopCat.ofHom (torusFiberCircle x₀)) (TopPair.Hom.fst (torusSwapIso y₀).hom)
  exact (congrArg (fun φ ↦ φ.hom a) hc).symm

/-- The image under the Thom isomorphism of the tube of the cross product of `w` with a point class,
after exchanging the factors, is the class of the slice through that point of any `a` whose local
class at `y₀` is the image of `w` under the fibre chart. -/
private lemma singularHomologyMap_tubePairMap_singularHomologyCrossRel (y₀ : ℝ) (x₀ : 𝕋)
    (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _)).obj (TopCat.of 𝕋))
    (w : (TopPair.ofSubset (X := TopCat.of ℝ) {(0 : ℝ)}ᶜ).singularHomology
      (C := ModuleCat.{0} ℤ) (𝟙_ _) 1)
    (hw : localHomologyMap (𝟙_ (ModuleCat.{0} ℤ))
        ⟨torusFiberChart y₀, (isOpenEmbedding_torusFiberChart y₀).continuous⟩
        (preimage_torusFiberChart_singleton y₀).subset 1 w =
      singularHomologyToLocalHomology (M := 𝕋) (𝟙_ (ModuleCat.{0} ℤ)) (y₀ : 𝕋) 1 a) :
    TopPair.singularHomologyMap (torusSwapIso y₀).hom (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ _) 1
        (TopPair.singularHomologyMap (isFramedTube_torusTube y₀).tubePairMap
          (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ _) 1
          (TopCat.singularHomologyCrossRel (TopCat.of ℝ) (TopCat.of 𝕋) {(0 : ℝ)}ᶜ
            (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ _) 1 0 1 rfl
            (w ⊗ₜ (singularHomology₀Section (𝟙_ (ModuleCat.{0} ℤ)) x₀).hom (1 : ℤ)))) =
      (TopPair.ofSubset (fst (TopCat.of 𝕋) (TopCat.of 𝕋) ⁻¹'
          ({(y₀ : 𝕋)}ᶜ : Set (TopCat.of 𝕋)))).singularHomologyπ (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ _) 1
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _ ⊗ 𝟙_ _)).map
          (lift (𝟙 (TopCat.of 𝕋)) (TopCat.ofHom (ContinuousMap.const (TopCat.of 𝕋) x₀)))
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).map
            ((ρ_ (𝟙_ (ModuleCat.{0} ℤ))).inv ≫ 𝟙_ _ ◁ 𝟙 (𝟙_ _))).app _ a)) := by
  have h₁ := singularHomologyCrossRel_comp_torusSwapIso y₀
  have h₂ := TopCat.singularHomologyCross_comp_singularHomologyπ (TopCat.of 𝕋) (TopCat.of 𝕋)
    {(y₀ : 𝕋)}ᶜ (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ _) 1 0 1 rfl
  have h₃ := TopCat.singularHomology₀Section_singularHomologyCross (TopCat.of 𝕋) (TopCat.of 𝕋)
    (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ _) 1 x₀ (𝟙 _)
  rw [localHomologyMap_def] at hw
  have hw' := hw.trans (singularHomologyToLocalHomology_eq_singularHomologyπ _ _ a)
  have e₁ := congrArg (fun φ ↦ φ.hom (w ⊗ₜ (singularHomology₀Section (𝟙_ (ModuleCat.{0} ℤ))
    x₀).hom (1 : ℤ))) h₁
  have e₃ := congrArg (fun φ ↦ φ.hom a) h₃
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply, ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
    ConcreteCategory.id_apply] at e₁ e₃
  have e₂ : (TopCat.singularHomologyCrossRel (TopCat.of 𝕋) (TopCat.of 𝕋) {(y₀ : 𝕋)}ᶜ
      (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ _) 1 0 1 rfl).hom
        ((TopPair.ofSubset ({(y₀ : 𝕋)}ᶜ : Set (TopCat.of 𝕋))).singularHomologyπ
          (𝟙_ (ModuleCat.{0} ℤ)) 1 a ⊗ₜ
          (singularHomology₀Section (𝟙_ (ModuleCat.{0} ℤ)) x₀).hom (1 : ℤ)) =
      (TopPair.ofSubset (fst (TopCat.of 𝕋) (TopCat.of 𝕋) ⁻¹'
          ({(y₀ : 𝕋)}ᶜ : Set (TopCat.of 𝕋)))).singularHomologyπ (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ _) 1
        (TopCat.singularHomologyCross (TopCat.of 𝕋) (TopCat.of 𝕋) (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ _)
          1 0 1 rfl (a ⊗ₜ (singularHomology₀Section (𝟙_ (ModuleCat.{0} ℤ)) x₀).hom (1 : ℤ))) :=
    (congrArg (TopCat.singularHomologyCrossRel (TopCat.of 𝕋) (TopCat.of 𝕋) {(y₀ : 𝕋)}ᶜ
      (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ _) 1 0 1 rfl).hom
        (ModuleCat.MonoidalCategory.whiskerRight_apply _ _ _ _).symm).trans
      (congrArg (fun φ ↦ φ.hom (a ⊗ₜ (singularHomology₀Section (𝟙_ (ModuleCat.{0} ℤ))
        x₀).hom (1 : ℤ))) h₂).symm
  -- `hw'` restated with the exact form of the left side of `e₁`, so that `rw` can use it.
  have hw'' : (TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom ⟨torusFiberChart y₀,
      (isOpenEmbedding_torusFiberChart y₀).continuous⟩) (mapsTo_torusFiberChart_compl y₀))
        (𝟙_ (ModuleCat.{0} ℤ)) 1).hom w =
      (TopPair.ofSubset ({(y₀ : 𝕋)}ᶜ : Set (TopCat.of 𝕋))).singularHomologyπ
          (𝟙_ (ModuleCat.{0} ℤ)) 1 a := hw'
  rw [hw''] at e₁
  refine e₁.trans ?_
  refine e₂.trans ?_
  exact congrArg ((TopPair.ofSubset (fst (TopCat.of 𝕋) (TopCat.of 𝕋) ⁻¹'
      ({(y₀ : 𝕋)}ᶜ : Set (TopCat.of 𝕋)))).singularHomologyπ (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ _) 1).hom
        e₃

/-- **The shriek map on the fibre circle**: `i_! b = [x₀]` for the class `b = [pt × S¹]` of the
fibre circle `y ↦ (x₀, y)`, which crosses the tube once, in the direction of the orientation of the
fibre. -/
theorem shriek_map_torusFiberCircle (y₀ : ℝ) (x₀ : 𝕋) :
    (isFramedTube_torusTube y₀).shriek (𝟙_ (ModuleCat.{0} ℤ))
        (isFramedTube_torusTube y₀).isClosed_range (Module.finrank_self ℝ)
        (torusFiberClass y₀) (span_torusFiberClass_eq_top y₀) 0 1 rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ _)).map
          (TopCat.ofHom (torusFiberCircle x₀))
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv).app
            _ (AddCircle.fundamentalClass 1))) =
      (singularHomology₀Section (𝟙_ (ModuleCat.{0} ℤ)) x₀).hom (1 : ℤ) := by
  have hcoeff : (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv = (ρ_ _).inv ≫ 𝟙_ _ ◁ 𝟙 (𝟙_ _) := by
    rw [whiskerLeft_id, Category.comp_id, unitors_inv_equal]
  rw [IsFramedTube.shriek_eq_iff]
  apply (TopPair.singularHomologyMapIso (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ _) (torusSwapIso y₀)
    1).toLinearEquiv.injective
  refine (singularHomologyπ_torusFiberCircle y₀ x₀ _).trans ?_
  rw [hcoeff]
  exact (singularHomologyMap_tubePairMap_singularHomologyCrossRel y₀ x₀ _ _
    (localHomologyMap_torusFiberClass y₀)).symm

/-! ### The Kronecker values of the pulled-back class -/

/-- The class `β = c^* u` pulled back by the collapse evaluates on a class `z` of the torus as `u`
evaluates on the image of `z` in `H₁(T², T² ∖ N)`, pushed forward by the collapse as a map of pairs
`(T², T² ∖ N) → (ℝ⁺, ℝ⁺ ∖ 0)`. -/
private lemma singularKronecker_pontryaginThomCollapse_torusTube (y₀ : ℝ)
    (u : (onePointThomPair ℝ).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ _) 1)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _)).obj (TopCat.of (𝕋 × 𝕋))) :
    (TopCat.of (𝕋 × 𝕋)).singularKronecker ℤ 1 (TopCat.singularCohomologyMap (TopCat.ofHom
        (pontryaginThomCollapseMap (isFramedTube_torusTube y₀).isOpenEmbedding)) 1
        ((onePointThomPair ℝ).singularCohomologyπ (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ _) 1 u)) z =
      (onePointThomPair ℝ).singularKronecker ℤ 1 u
        (TopPair.singularHomologyMap (isFramedTube_torusTube y₀).pontryaginThomCollapsePairMap
          (𝟙_ (ModuleCat.{0} ℤ)) 1
          ((TopPair.ofSubset (X := TopCat.of (𝕋 × 𝕋)) (range (torusCore y₀))ᶜ).singularHomologyπ
            (𝟙_ (ModuleCat.{0} ℤ)) 1 z)) := by
  have hπ := ConcreteCategory.congr_hom (TopPair.singularHomologyπ_naturality
    (isFramedTube_torusTube y₀).pontryaginThomCollapsePairMap (𝟙_ (ModuleCat.{0} ℤ)) 1) z
  rw [IsFramedTube.pontryaginThomCollapsePairMap_fst] at hπ
  -- The ambient space of `(ℝ⁺, ℝ⁺ ∖ 0)` is `ℝ⁺` only up to unfolding, so the equations are chained
  -- by unification rather than by `rw`.
  refine (ConcreteCategory.congr_hom (TopCat.singularKronecker_naturality _ ℤ 1 _) z).trans
    ((ConcreteCategory.comp_apply _ _ _).trans ?_)
  refine (ConcreteCategory.congr_hom (TopPair.singularKronecker_singularCohomologyπ _ ℤ 1 u)
    _).trans ((ConcreteCategory.comp_apply _ _ _).trans (congrArg _ ?_))
  exact (ConcreteCategory.comp_apply _ _ _).symm.trans
    (hπ.trans (ConcreteCategory.comp_apply _ _ _))

/-- **The pulled-back class vanishes on the core**: `⟨c^* u, i_* x⟩ = 0` for every
`x ∈ H₁(S¹; ℤ)`, in particular `β(a) = 0` for `a = [S¹ × pt]`. The parallel copy
`x ↦ (x, y₀ + 1/2)` of the core is homotopic to it and misses it, so `i_* x` vanishes in the
homology of the torus relative to the complement of the core, through which the collapse factors. -/
theorem singularKronecker_pontryaginThomCollapse_torusTube_map_torusCore (y₀ : ℝ)
    (u : (onePointThomPair ℝ).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ _) 1)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _)).obj (TopCat.of 𝕋)) :
    (TopCat.of (𝕋 × 𝕋)).singularKronecker ℤ 1 (TopCat.singularCohomologyMap (TopCat.ofHom
        (pontryaginThomCollapseMap (isFramedTube_torusTube y₀).isOpenEmbedding)) 1
        ((onePointThomPair ℝ).singularCohomologyπ (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ _) 1 u))
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _)).map
          (TopCat.ofHom ⟨torusCore y₀, (isFramedTube_torusTube y₀).continuous⟩) x) = 0 := by
  let Q := TopPair.ofSubset (X := TopCat.of (𝕋 × 𝕋)) (range (torusCore y₀))ᶜ
  let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ (ModuleCat.{0} ℤ))
  let g : TopCat.of 𝕋 ⟶ Q.snd := TopCat.ofHom ⟨fun s ↦ ⟨torusCore (y₀ + 1 / 2) s,
    torusCore_add_half_notMem_range y₀ s⟩, (isFramedTube_torusTube _).continuous.subtype_mk _⟩
  -- The parallel copy factors through the complement of the core, so its classes vanish there.
  have h₀ : (Q.singularHomologyπ (C := ModuleCat.{0} ℤ) (𝟙_ _) 1).hom ((F.map (g ≫ Q.map)).hom x) =
      0 :=
    (congrArg (fun φ ↦ (Q.singularHomologyπ (C := ModuleCat.{0} ℤ) (𝟙_ _) 1).hom (φ.hom x))
      (F.map_comp g Q.map)).trans <|
      (congrArg (fun φ ↦ φ.hom ((F.map g).hom x))
        (TopPair.homologyMap_comp_singularHomologyπ Q (𝟙_ (ModuleCat.{0} ℤ)) 1)).trans
        (LinearMap.zero_apply _)
  rw [singularKronecker_pontryaginThomCollapse_torusTube,
    ContinuousMap.singularHomologyFunctor_map_eq_of_homotopic _ 1 ⟨torusCoreHomotopy y₀⟩]
  exact (congrArg _ ((congrArg _ h₀).trans (map_zero _))).trans (map_zero _)

/-- The fibre circle as a map of pairs `(S¹, S¹ ∖ y₀) → (T², T² ∖ N)`: it meets the core only at
`y₀`. -/
private def torusFiberCirclePairMap (y₀ : ℝ) (x₀ : 𝕋) :
    TopPair.ofSubset ({(y₀ : 𝕋)}ᶜ : Set (TopCat.of 𝕋)) ⟶
      TopPair.ofSubset (X := TopCat.of (𝕋 × 𝕋)) (range (torusCore y₀))ᶜ :=
  TopPair.ofSubsetMap (TopCat.ofHom (torusFiberCircle x₀)) <| by
    rintro y hy ⟨_, hx⟩
    exact hy (congrArg Prod.snd hx).symm

/-- Along the fibre chart and the fibre circle, the collapse is the inclusion of `(ℝ, ℝ ∖ 0)` into
`(ℝ⁺, ℝ⁺ ∖ 0)`. -/
private lemma ofSubsetMap_torusFiberChart_comp_pontryaginThomCollapsePairMap (y₀ : ℝ) (x₀ : 𝕋) :
    TopPair.ofSubsetMap (TopCat.ofHom ⟨torusFiberChart y₀,
        (isOpenEmbedding_torusFiberChart y₀).continuous⟩) (mapsTo_torusFiberChart_compl y₀) ≫
      torusFiberCirclePairMap y₀ x₀ ≫ (isFramedTube_torusTube y₀).pontryaginThomCollapsePairMap =
      onePointThomPairIncl ℝ :=
  TopPair.hom_ext_of_fst _ <| ConcreteCategory.hom_ext _ _ fun v ↦ by
    have h₁ : TopPair.Hom.fst (torusFiberCirclePairMap y₀ x₀) =
        TopCat.ofHom (torusFiberCircle x₀) :=
      TopPair.ofSubsetMap_fst _ _
    have h₂ : TopPair.Hom.fst (onePointThomPairIncl ℝ) v = (show ℝ from v : OnePoint ℝ) :=
      TopPair.ofSubsetMap_fst_apply _ _ _
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst, h₁,
      IsFramedTube.pontryaginThomCollapsePairMap_fst, h₂]
    -- The point `(x₀, chart v)` is `τ (x₀, v)` by definition of the tube.
    exact (congrFun (coe_pontryaginThomCollapseMap _) _).trans
      (pontryaginThomCollapse_apply (isFramedTube_torusTube y₀).isOpenEmbedding.injective x₀ v)

/-- **The pulled-back class on the fibre circle**: `⟨c^* u, b⟩ = ⟨u, o⟩` for the class
`b = [pt × S¹]` of the fibre circle `y ↦ (x₀, y)`, which crosses the tube once, in the direction of
the orientation `o` of the fibre. For `⟨u, o⟩ = 1` this is `β(b) = 1`, so with
`TauCeti.singularKronecker_pontryaginThomCollapse_torusTube_map_torusCore` the class `β = c^* u` is
Hatcher's `β`, dual to `b` and vanishing on `a = [S¹ × pt]`. -/
theorem singularKronecker_pontryaginThomCollapse_torusTube_map_torusFiberCircle (y₀ : ℝ)
    (x₀ : 𝕋) (u : (onePointThomPair ℝ).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ _) 1) :
    (TopCat.of (𝕋 × 𝕋)).singularKronecker ℤ 1 (TopCat.singularCohomologyMap (TopCat.ofHom
        (pontryaginThomCollapseMap (isFramedTube_torusTube y₀).isOpenEmbedding)) 1
        ((onePointThomPair ℝ).singularCohomologyπ (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ _) 1 u))
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _)).map
          (TopCat.ofHom (torusFiberCircle x₀)) (AddCircle.fundamentalClass 1)) =
      (TopPair.ofSubset (X := TopCat.of ℝ) {(0 : ℝ)}ᶜ).singularKronecker ℤ 1
        (TopPair.singularCohomologyMap (onePointThomPairIncl ℝ) 1 u) (torusFiberClass y₀) := by
  -- The class of the fibre circle relative to the complement of the core is the image of `o`.
  have hπ := ConcreteCategory.congr_hom (TopPair.singularHomologyπ_naturality
    (torusFiberCirclePairMap y₀ x₀) (𝟙_ (ModuleCat.{0} ℤ)) 1) (AddCircle.fundamentalClass 1)
  have hfst : TopPair.Hom.fst (torusFiberCirclePairMap y₀ x₀) =
      TopCat.ofHom (torusFiberCircle x₀) :=
    TopPair.ofSubsetMap_fst _ _
  rw [hfst] at hπ
  have hw := (localHomologyMap_torusFiberClass y₀).trans
    (singularHomologyToLocalHomology_eq_singularHomologyπ _ _ (AddCircle.fundamentalClass 1))
  rw [localHomologyMap_def] at hw
  rw [singularKronecker_pontryaginThomCollapse_torusTube, TopPair.singularKronecker_naturality,
    ConcreteCategory.comp_apply, ← ofSubsetMap_torusFiberChart_comp_pontryaginThomCollapsePairMap
      y₀ x₀, TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp]
  refine congrArg _ ?_
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  exact congrArg _ ((ConcreteCategory.comp_apply _ _ _).symm.trans (hπ.trans
    ((ConcreteCategory.comp_apply _ _ _).trans (congrArg _ hw.symm))))

end TauCeti
