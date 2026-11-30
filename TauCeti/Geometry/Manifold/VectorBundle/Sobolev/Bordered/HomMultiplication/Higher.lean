/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.HalfPlane.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Bordered.Basic
import TauCeti.Analysis.Sobolev.Local.Multiplication.HalfDisc.Higher
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Bilinear
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Bordered.HomMultiplication
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Bordered.Rellich

/-!
# Compact multiplication at higher Sobolev orders on bordered surfaces

Let `k ≥ 2`, `ℓ ≥ k`, `2 < p < ∞` and `1 < q < ∞`. Under the admissibility condition
`k - 2/q ≤ ℓ - 2/p`, a bundle homomorphism of class `W^{ℓ-1,p}` acts compactly from
`W^{k,q}` to `W^{k-1,q}` on a compact surface with boundary.

The multiplication already acts boundedly on inputs of order `k-1`. If `q ≤ p`, this follows
from the same-order local half-plane product at order `k-1 ≥ 1`. If `q > p`, admissibility
implies `ℓ ≥ k+1`. Half-plane Morrey gives a `C^{k-1}` coefficient near the upper half-plane,
so the smooth-coefficient local product applies at exponent `q`. The chart products give a
bounded bilinear map, and the original operator factors through the bordered Rellich inclusion.

## Main declarations

* `TauCeti.BorderedSobolevSection.higherHomMulL`: the bounded bilinear multiplication.
* `TauCeti.BorderedSobolevSection.chartValueL_higherHomMulL_ae`,
  `TauCeti.BorderedSobolevSection.chartValueL_higherHomMulL_ae_halfCoord`: in every chart the
  product is the pointwise application of the chart data, and of section representatives.
* `TauCeti.BorderedSobolevSection.isCompactOperator_higherHomMulL`: compactness for a fixed
  coefficient.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Theorem C.1.10 and Lemma C.2.2.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Manifold ENNReal NNReal

namespace TauCeti

namespace BorderedSobolevSection

open FiniteBundleAtlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ClosedUpperHalfPlane M] {n : ℕ}
  [IsManifold closedUpperHalfPlaneModel n M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)]
  [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)] [FiberBundle F₁ V₁]
  [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle n F₁ V₁ closedUpperHalfPlaneModel]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)] [FiberBundle F₂ V₂]
  [VectorBundle ℝ F₂ V₂] [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  [ContMDiffVectorBundle n F₂ V₂ closedUpperHalfPlaneModel]
  (A : FiniteBundleAtlas ClosedUpperHalfPlane M F₁ V₁)
  (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F₂ V₂ (A.center i)).baseSet)

variable {p q : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))] {r ℓ : ℕ}

private def homMulAtLowerOrderL (hℓn : ℓ - 1 ≤ n) (hrn : r + 1 ≤ n)
    (hp : 2 < p) (hq : 1 < q) (hrℓ : r + 2 ≤ ℓ)
    (had : ((r : ℝ) + 2) - 2 / (q : ℝ) ≤ (ℓ : ℝ) - 2 / (p : ℝ)) :
    BorderedSobolevSection (A.hom (𝕜 := ℝ) h) p (ℓ - 1) →L[ℝ]
      BorderedSobolevSection A q (r + 1) →L[ℝ]
      BorderedSobolevSection (A.ofBaseSet h) q (r + 1) :=
  letI : IsManifold closedUpperHalfPlaneModel 1 M :=
    IsManifold.of_le (n := n) (by exact_mod_cast (show 1 ≤ n by omega))
  SectionChartData.bilinOfAeEq (A.halfImage_ofBaseSet_subset_halfImage_hom h)
    A.halfImage_ofBaseSet_subset
    (hasAeProducts_hom_of_halfPlane A h (by omega) hℓn hrn fun _ _ _ hf hg ↦
      hf.clm_apply_succ_halfPlane_of_admissible hp hq hrℓ had hg)

/-- A `W^{ℓ-1,p}` homomorphism acts boundedly on a `W^{r+2,q}` section with values in
`W^{r+1,q}` in the admissible exponent range. -/
def higherHomMulL (hℓn : ℓ - 1 ≤ n) (hrn : r + 1 ≤ n)
    (hp : 2 < p) (hq : 1 < q) (hrℓ : r + 2 ≤ ℓ)
    (had : ((r : ℝ) + 2) - 2 / (q : ℝ) ≤ (ℓ : ℝ) - 2 / (p : ℝ)) :
    BorderedSobolevSection (A.hom (𝕜 := ℝ) h) p (ℓ - 1) →L[ℝ]
      BorderedSobolevSection A q (r + 2) →L[ℝ]
      BorderedSobolevSection (A.ofBaseSet h) q (r + 1) :=
  (homMulAtLowerOrderL A h hℓn hrn hp hq hrℓ had).bilinearComp
    (ContinuousLinearMap.id ℝ _)
    (A.halfSectionChartData.lowerOrderL volume q (r + 1))

private theorem higherHomMulL_apply (hℓn : ℓ - 1 ≤ n) (hrn : r + 1 ≤ n)
    (hp : 2 < p) (hq : 1 < q) (hrℓ : r + 2 ≤ ℓ)
    (had : ((r : ℝ) + 2) - 2 / (q : ℝ) ≤ (ℓ : ℝ) - 2 / (p : ℝ))
    (α : BorderedSobolevSection (A.hom (𝕜 := ℝ) h) p (ℓ - 1))
    (ξ : BorderedSobolevSection A q (r + 2)) :
    higherHomMulL A h hℓn hrn hp hq hrℓ had α ξ =
      homMulAtLowerOrderL A h hℓn hrn hp hq hrℓ had α
        (A.halfSectionChartData.lowerOrderL volume q (r + 1) ξ) := by
  rw [higherHomMulL, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply]

/-- In every chart, the higher-order product agrees almost everywhere with pointwise application
of the coefficient data to the input data. -/
theorem chartValueL_higherHomMulL_ae (hℓn : ℓ - 1 ≤ n) (hrn : r + 1 ≤ n)
    (hp : 2 < p) (hq : 1 < q) (hrℓ : r + 2 ≤ ℓ)
    (had : ((r : ℝ) + 2) - 2 / (q : ℝ) ≤ (ℓ : ℝ) - 2 / (p : ℝ))
    (α : BorderedSobolevSection (A.hom (𝕜 := ℝ) h) p (ℓ - 1))
    (ξ : BorderedSobolevSection A q (r + 2)) (j : Fin A.n) :
    (A.ofBaseSet h).halfSectionChartData.chartValueL volume q (r + 1) j
        (higherHomMulL A h hℓn hrn hp hq hrℓ had α ξ)
      =ᵐ[volume.restrict (A.halfImage j : Set ℂ)] fun z ↦
        (A.hom (𝕜 := ℝ) h).halfSectionChartData.chartValueL volume p (ℓ - 1) j α z
          (A.halfSectionChartData.chartValueL volume q (r + 2) j ξ z) := by
  let : IsManifold closedUpperHalfPlaneModel 1 M :=
    IsManifold.of_le (n := n) (by exact_mod_cast (show 1 ≤ n by omega))
  let ξ' := A.halfSectionChartData.lowerOrderL volume q (r + 1) ξ
  rw [higherHomMulL_apply]
  refine ae_restrict_of_ae_restrict_of_subset
    (SetLike.coe_subset_coe.2 (A.halfImage_ofBaseSet j).ge)
    ((SectionChartData.chartValueL_bilinOfAeEq_ae (A.halfImage_ofBaseSet_subset_halfImage_hom h)
      A.halfImage_ofBaseSet_subset
      (hasAeProducts_hom_of_halfPlane A h (by omega) hℓn hrn fun _ _ _ hf hg ↦
        hf.clm_apply_succ_halfPlane_of_admissible hp hq hrℓ had hg) α ξ' j).trans ?_)
  filter_upwards [] with z
  rw [chartProduct_hom A h α ξ' j z]
  apply congrArg ((A.hom (𝕜 := ℝ) h).halfSectionChartData.chartValueL volume p (ℓ - 1) j α z)
  have hξ : A.halfSectionChartData.chartValueL volume q (r + 1) j ξ' =
      A.halfSectionChartData.chartValueL volume q (r + 2) j ξ :=
    A.halfSectionChartData.chartValueL_coe_lowerOrderL volume q (r + 1) ξ j
  exact congrArg (fun (f : Lp F₁ q (volume.restrict (A.halfSectionChartData.image j : Set ℂ))) ↦
    f z) hξ

/-- **Sections.** If the chart data of `α` and `ξ` are the readings of sections `φ` and `s`, those
of `higherHomMulL α ξ` are the readings of `x ↦ φ x (s x)`. -/
theorem chartValueL_higherHomMulL_ae_halfCoord (hℓn : ℓ - 1 ≤ n) (hrn : r + 1 ≤ n)
    (hp : 2 < p) (hq : 1 < q) (hrℓ : r + 2 ≤ ℓ)
    (had : ((r : ℝ) + 2) - 2 / (q : ℝ) ≤ (ℓ : ℝ) - 2 / (p : ℝ))
    {α : BorderedSobolevSection (A.hom (𝕜 := ℝ) h) p (ℓ - 1)}
    {ξ : BorderedSobolevSection A q (r + 2)} {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {s : ∀ x, V₁ x}
    {j : Fin A.n}
    (hφ : (A.hom (𝕜 := ℝ) h).halfSectionChartData.chartValueL volume p (ℓ - 1) j α
      =ᵐ[volume.restrict (A.halfImage j : Set ℂ)] (A.hom (𝕜 := ℝ) h).halfCoord j φ)
    (hs : A.halfSectionChartData.chartValueL volume q (r + 2) j ξ
      =ᵐ[volume.restrict (A.halfImage j : Set ℂ)] A.halfCoord j s) :
    (A.ofBaseSet h).halfSectionChartData.chartValueL volume q (r + 1) j
        (higherHomMulL A h hℓn hrn hp hq hrℓ had α ξ)
      =ᵐ[volume.restrict (A.halfImage j : Set ℂ)] (A.ofBaseSet h).halfCoord j
        (fun x ↦ φ x (s x)) := by
  filter_upwards [chartValueL_higherHomMulL_ae A h hℓn hrn hp hq hrℓ had α ξ j, hφ, hs,
    ae_restrict_mem (A.halfImage j).isOpen.measurableSet] with z hz hφz hsz hzj
  rw [hz, hφz, hsz, A.halfCoord_hom_apply h j φ s (A.mem_halfImage.1 hzj).1]

/-- The action of a rough coefficient at higher order is compact, by the bordered Rellich
inclusion from order `r+2` to order `r+1`. -/
theorem isCompactOperator_higherHomMulL [T2Space M] (hℓn : ℓ - 1 ≤ n) (hrn : r + 2 ≤ n)
    (hp : 2 < p) (hq : 1 < q) (hrℓ : r + 2 ≤ ℓ)
    (had : ((r : ℝ) + 2) - 2 / (q : ℝ) ≤ (ℓ : ℝ) - 2 / (p : ℝ))
    (α : BorderedSobolevSection (A.hom (𝕜 := ℝ) h) p (ℓ - 1)) :
    IsCompactOperator (higherHomMulL A h hℓn (by omega) hp hq hrℓ had α) := by
  have hcomp : ⇑(higherHomMulL A h hℓn (by omega) hp hq hrℓ had α) =
      homMulAtLowerOrderL A h hℓn (by omega) hp hq hrℓ had α ∘
        A.halfSectionChartData.lowerOrderL volume q (r + 1) :=
    funext (higherHomMulL_apply A h hℓn _ hp hq hrℓ had α)
  rw [hcomp]
  exact (isCompactOperator_lowerOrderL (p := (q : ℝ≥0∞)) (k := r + 1) hrn A).clm_comp _

end BorderedSobolevSection

end TauCeti
