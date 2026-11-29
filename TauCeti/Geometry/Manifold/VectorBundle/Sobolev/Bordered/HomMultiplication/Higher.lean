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
import TauCeti.Analysis.Sobolev.Local.Morrey.HalfDisc
import TauCeti.Analysis.Sobolev.Local.Multiplication.HalfDisc.Higher
import TauCeti.Analysis.Sobolev.Local.SmoothCoefficients
import TauCeti.Analysis.Sobolev.Local.Wkp.HalfDisc
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Bilinear
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Bordered.Atlas.Transfer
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
* `TauCeti.BorderedSobolevSection.chartValueL_higherHomMulL_ae`: the chartwise value law.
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

omit [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))] in
/-- Same-order multiplication near the real axis, at the order one below the input order. -/
private theorem local_hom_apply {Ω : Opens ℂ} {f : ℂ → F₁ →L[ℝ] F₂} {g : ℂ → F₁}
    (hp : 2 < p) (hq : 1 < q) (hrℓ : r + 2 ≤ ℓ)
    (had : ((r : ℝ) + 2) - 2 / (q : ℝ) ≤ (ℓ : ℝ) - 2 / (p : ℝ))
    (hf : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (ℓ - 1) f)
    (hg : MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (r + 1) g) :
    MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (r + 1) (fun z ↦ f z (g z)) := by
  by_cases hqp : q ≤ p
  · exact (hf.of_le (show r + 1 ≤ ℓ - 1 by omega)).clm_apply_succ_halfPlane hp hq hqp hg
  · have hlt : r + 2 < ℓ := by
      by_contra! hle
      have heq : ℓ = r + 2 := le_antisymm hle hrℓ
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p from zero_lt_two.trans hp)
      have hltpq : (p : ℝ) < q := by exact_mod_cast lt_of_not_ge hqp
      have hdiv : 2 / (q : ℝ) < 2 / (p : ℝ) := div_lt_div_of_pos_left (by norm_num) hp0 hltpq
      rw [heq, Nat.cast_add, Nat.cast_ofNat] at had
      linarith
    obtain ⟨U, hU, -, f', hf', hff'⟩ :=
      (hf.of_le (show r + 2 ≤ ℓ - 1 by omega)).exists_contDiffOn_ae_eq_inter_setOf_im_nonneg
        (by exact_mod_cast hp)
    exact (hg.contDiffOn_clm_apply hf' le_rfl hU).congr_ae
      (hff'.symm.mono fun z hz ↦ congrArg (fun L : F₁ →L[ℝ] F₂ ↦ L (g z)) hz)

/-- Transfer the readings of two sections to a neighbourhood of the closed chart image,
apply their local product rule, and read each component on the open chart image. -/
private theorem exists_wkp_coord_hom_apply (hℓn : ℓ - 1 ≤ n) (hrn : r + 1 ≤ n)
    (hp : 2 < p) (hq : 1 < q) (hrℓ : r + 2 ≤ ℓ)
    (had : ((r : ℝ) + 2) - 2 / (q : ℝ) ≤ (ℓ : ℝ) - 2 / (p : ℝ))
    {α : BorderedSobolevSection (A.hom (𝕜 := ℝ) h) p (ℓ - 1)}
    {ξ : BorderedSobolevSection A q (r + 1)} {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {s : ∀ x, V₁ x}
    (hφ : ∀ i, (A.hom (𝕜 := ℝ) h).halfSectionChartData.chartValueL volume p (ℓ - 1) i α
      =ᵐ[volume.restrict ((A.hom (𝕜 := ℝ) h).halfImage i : Set ℂ)] (A.hom (𝕜 := ℝ) h).halfCoord i φ)
    (hs : ∀ i, A.halfSectionChartData.chartValueL volume q (r + 1) i ξ
      =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] A.halfCoord i s)
    (j : Fin A.n) (m : Fin (finrank ℝ F₂)) :
    ∃ v : Wkp volume ((A.ofBaseSet h).halfImage j) q (r + 1),
      (Wkp.value (r + 1) v : ℂ → ℝ) =ᵐ[volume.restrict ((A.ofBaseSet h).halfImage j : Set ℂ)]
        fun z ↦ (finBasis ℝ F₂).coord m
          ((A.ofBaseSet h).halfSectionChartData.coord j (fun x ↦ φ x (s x)) z) := by
  rw [A.halfImage_ofBaseSet]
  have hn : 1 ≤ n := by omega
  -- Both readings are in the local classes over the base sets of both bundle charts.
  set e := extChartAt closedUpperHalfPlaneModel (A.center j)
  obtain ⟨Ω, hΩ, hΩe⟩ := exists_isOpen_extChartAt_target_inter_preimage (A.center j)
    ((A.triv j).open_baseSet.inter (trivializationAt F₂ V₂ (A.center j)).open_baseSet)
  have hα := ((A.hom (𝕜 := ℝ) h).memWkpLoc_halfCoord_extChartAt_target (A.hom (𝕜 := ℝ) h) hn hℓn
    (memWkpLoc_halfCoord α hφ) j).congr_mono (fun _ _ ↦ rfl) (hΩe.symm.trans (by
      rw [triv, hom_trivializationAt_baseSet, hom_center])).le
  have hξ := (A.memWkpLoc_halfCoord_extChartAt_target A hn hrn (memWkpLoc_halfCoord ξ hs)
    j).congr_mono (fun _ _ ↦ rfl) (hΩe.ge.trans
      (inter_subset_inter_right _ (preimage_mono inter_subset_left)))
  -- The closure of the chart image is a compact subset of `Ω`.
  have hcl : closure (A.halfImage j : Set ℂ) ⊆ Ω := fun z hz ↦
    (hΩe.subset ⟨A.closure_halfImage_subset_extChartAt_target j hz, by
      simp only [mem_preimage, extChartAt_coe_symm, Function.comp_apply]
      exact ⟨A.chart_symm_mem_baseSet_of_mem_closure_halfImage hz,
        (A.ofBaseSet h).chart_symm_mem_baseSet_of_mem_closure_halfImage
          (by rwa [A.halfImage_ofBaseSet])⟩⟩ :
      z ∈ Ω ∩ {z | 0 ≤ z.im}).1
  have hle : A.halfImage j ≤ (A.halfImage j).upperHalf :=
    fun z hz ↦ Opens.mem_upperHalf.2 ⟨hz, (A.mem_halfImage.1 hz).2⟩
  obtain ⟨v, hv⟩ := ((local_hom_apply (Ω := ⟨Ω, hΩ⟩) hp hq hrℓ had hα hξ).clm_comp
    (LinearMap.toContinuousLinearMap ((finBasis ℝ F₂).coord m))).exists_wkp_upperHalf
      (A.isCompact_closure_halfImage j) hcl
  refine ⟨Wkp.restrictL hle (r + 1) v, (Wkp.value_restrictL_ae hle (r + 1) v).trans ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hle hv,
    ae_restrict_mem (A.halfImage j).isOpen.measurableSet] with z hz hzj
  rw [hz, (A.ofBaseSet h).halfSectionChartData_coord_of_mem _ ((A.halfImage_ofBaseSet j).ge hzj),
    ← A.halfCoord_hom_apply h j φ s (A.mem_halfImage.1 hzj).1,
    LinearMap.coe_toContinuousLinearMap']

omit [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] [IsManifold closedUpperHalfPlaneModel n M]
  [ContMDiffVectorBundle n F₁ V₁ closedUpperHalfPlaneModel]
  [ContMDiffVectorBundle n F₂ V₂ closedUpperHalfPlaneModel] in
private theorem subset_hom (i : Fin A.n) :
    ((A.ofBaseSet h).halfImage i : Set ℂ) ⊆ (A.hom (𝕜 := ℝ) h).halfImage i :=
  SetLike.coe_subset_coe.2 ((A.halfImage_ofBaseSet i).trans (A.halfImage_hom h i).symm).le

omit [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁] [∀ x, AddCommGroup (V₁ x)]
  [∀ x, Module ℝ (V₁ x)] [VectorBundle ℝ F₁ V₁] [NormedSpace ℝ F₂] [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℝ (V₂ x)] [FiniteDimensional ℝ F₂] [VectorBundle ℝ F₂ V₂]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  [IsManifold closedUpperHalfPlaneModel n M]
  [ContMDiffVectorBundle n F₁ V₁ closedUpperHalfPlaneModel]
  [ContMDiffVectorBundle n F₂ V₂ closedUpperHalfPlaneModel] in
private theorem subset_self (i : Fin A.n) :
    ((A.ofBaseSet h).halfImage i : Set ℂ) ⊆ A.halfImage i :=
  SetLike.coe_subset_coe.2 (A.halfImage_ofBaseSet i).le

omit [IsManifold closedUpperHalfPlaneModel n M]
  [ContMDiffVectorBundle n F₁ V₁ closedUpperHalfPlaneModel]
  [ContMDiffVectorBundle n F₂ V₂ closedUpperHalfPlaneModel] in
/-- The chart product of the hom action is the application of the chart data. -/
private theorem chartProduct_hom (α : BorderedSobolevSection (A.hom (𝕜 := ℝ) h) p (ℓ - 1))
    (ξ : BorderedSobolevSection A q (r + 1)) (i : Fin A.n) (z : ℂ) :
    (A.ofBaseSet h).halfSectionChartData.chartProduct (A.hom (𝕜 := ℝ) h).halfSectionChartData
      A.halfSectionChartData (ContinuousLinearMap.id ℝ (F₁ →L[ℝ] F₂)) (fun i ↦ i) (fun i ↦ i)
      α ξ i z = (A.hom (𝕜 := ℝ) h).halfSectionChartData.chartValueL volume p (ℓ - 1) i α z
        (A.halfSectionChartData.chartValueL volume q (r + 1) i ξ z) := by
  -- The chart indices of the three chart data agree only after unfolding the hom atlas, so
  -- `chartProduct_apply` is instantiated explicitly rather than found by `rw` or `simp`.
  refine (SectionChartData.chartProduct_apply (C₃ := (A.ofBaseSet h).halfSectionChartData)
    (C₁ := (A.hom (𝕜 := ℝ) h).halfSectionChartData) (C₂ := A.halfSectionChartData)
    (b := ContinuousLinearMap.id ℝ (F₁ →L[ℝ] F₂)) (e₁ := fun i ↦ i) (e₂ := fun i ↦ i)
    α ξ i z).trans ?_
  rw [ContinuousLinearMap.id_apply]

/-- A local product rule in the half-plane induces compatible atlas products. -/
private theorem hasAeProducts_hom (hℓn : ℓ - 1 ≤ n) (hrn : r + 1 ≤ n)
    (hp : 2 < p) (hq : 1 < q) (hrℓ : r + 2 ≤ ℓ)
    (had : ((r : ℝ) + 2) - 2 / (q : ℝ) ≤ (ℓ : ℝ) - 2 / (p : ℝ)) :
    (A.ofBaseSet h).halfSectionChartData.HasAeProducts (A.hom (𝕜 := ℝ) h).halfSectionChartData
      A.halfSectionChartData (ContinuousLinearMap.id ℝ (F₁ →L[ℝ] F₂)) (fun i ↦ i) (fun i ↦ i)
      volume p q q (ℓ - 1) (r + 1) (r + 1) := by
  refine SectionChartData.hasAeProducts_iff.2 fun α ξ ↦ ?_
  obtain ⟨φ, hφ⟩ := (A.hom (𝕜 := ℝ) h).halfSectionChartData.exists_section volume p (ℓ - 1) α
  obtain ⟨s, hs⟩ := A.halfSectionChartData.exists_section volume q (r + 1) ξ
  have hφ' (i : Fin A.n) := (hφ i).trans ((A.hom (𝕜 := ℝ) h).halfSectionChartData_coord_ae_eq i φ)
  have hs' (i : Fin A.n) := (hs i).trans (A.halfSectionChartData_coord_ae_eq i s)
  obtain ⟨w, hw⟩ := exists_chartValueL_ae_eq_halfCoord_of_forall_exists_wkp
    (A := A.ofBaseSet h) (s := fun x ↦ φ x (s x))
    (exists_wkp_coord_hom_apply A h hℓn hrn hp hq hrℓ had hφ' hs')
  refine ⟨w, fun i ↦ (hw i).trans ?_⟩
  have h₁ := subset_hom A h i
  have h₂ := subset_self A h i
  filter_upwards [ae_restrict_of_ae_restrict_of_subset h₁ (hφ' i),
    ae_restrict_of_ae_restrict_of_subset h₂ (hs' i),
    ae_restrict_of_ae_restrict_of_subset h₂
      (ae_restrict_mem (A.halfImage i).isOpen.measurableSet)]
    with z hφz hsz hz
  -- `ContinuousLinearMap.id` applies as the identity, so the product is `φ z (s z)`.
  exact ((congrArg₂ (fun (f : F₁ →L[ℝ] F₂) (v : F₁) ↦ f v) hφz hsz).trans
    (A.halfCoord_hom_apply h i φ s (A.mem_halfImage.1 hz).1)).symm.trans
      (chartProduct_hom A h α ξ i z).symm

private theorem isManifold_one (hrn : r + 2 ≤ n) : IsManifold closedUpperHalfPlaneModel 1 M :=
  IsManifold.of_le (n := n) (by exact_mod_cast (show 1 ≤ n by omega))

private def homMulAtLowerOrderL (hℓn : ℓ - 1 ≤ n) (hrn : r + 2 ≤ n)
    (hp : 2 < p) (hq : 1 < q) (hrℓ : r + 2 ≤ ℓ)
    (had : ((r : ℝ) + 2) - 2 / (q : ℝ) ≤ (ℓ : ℝ) - 2 / (p : ℝ)) :
    BorderedSobolevSection (A.hom (𝕜 := ℝ) h) p (ℓ - 1) →L[ℝ]
      BorderedSobolevSection A q (r + 1) →L[ℝ]
      BorderedSobolevSection (A.ofBaseSet h) q (r + 1) :=
  letI := isManifold_one (M := M) hrn
  SectionChartData.bilinOfAeEq (subset_hom A h) (subset_self A h)
    (hasAeProducts_hom A h hℓn (by omega) hp hq hrℓ had)

/-- A `W^{ℓ-1,p}` homomorphism acts boundedly on a `W^{r+2,q}` section with values in
`W^{r+1,q}` in the admissible exponent range. -/
def higherHomMulL (hℓn : ℓ - 1 ≤ n) (hrn : r + 2 ≤ n)
    (hp : 2 < p) (hq : 1 < q) (hrℓ : r + 2 ≤ ℓ)
    (had : ((r : ℝ) + 2) - 2 / (q : ℝ) ≤ (ℓ : ℝ) - 2 / (p : ℝ)) :
    BorderedSobolevSection (A.hom (𝕜 := ℝ) h) p (ℓ - 1) →L[ℝ]
      BorderedSobolevSection A q (r + 2) →L[ℝ]
      BorderedSobolevSection (A.ofBaseSet h) q (r + 1) :=
  let _ : NormedAddCommGroup (BorderedSobolevSection A q (r + 2)) := inferInstance
  let _ : NormedSpace ℝ (BorderedSobolevSection A q (r + 2)) := inferInstance
  let _ : NormedAddCommGroup (BorderedSobolevSection A q (r + 1)) := inferInstance
  let _ : NormedSpace ℝ (BorderedSobolevSection A q (r + 1)) := inferInstance
  let _ : NormedAddCommGroup (BorderedSobolevSection (A.ofBaseSet h) q (r + 1)) := inferInstance
  let _ : NormedSpace ℝ (BorderedSobolevSection (A.ofBaseSet h) q (r + 1)) := inferInstance
  let compose :
      (BorderedSobolevSection A q (r + 1) →L[ℝ]
        BorderedSobolevSection (A.ofBaseSet h) q (r + 1)) →L[ℝ]
      BorderedSobolevSection A q (r + 2) →L[ℝ]
        BorderedSobolevSection (A.ofBaseSet h) q (r + 1) :=
    (ContinuousLinearMap.compL ℝ (BorderedSobolevSection A q (r + 2))
      (BorderedSobolevSection A q (r + 1)) (BorderedSobolevSection (A.ofBaseSet h) q (r + 1))).flip
      (A.halfSectionChartData.lowerOrderL volume q (r + 1))
  compose.comp (homMulAtLowerOrderL A h hℓn hrn hp hq hrℓ had)

/-- In every chart, the higher-order product agrees almost everywhere with pointwise application
of the coefficient data to the input data. -/
theorem chartValueL_higherHomMulL_ae (hℓn : ℓ - 1 ≤ n) (hrn : r + 2 ≤ n)
    (hp : 2 < p) (hq : 1 < q) (hrℓ : r + 2 ≤ ℓ)
    (had : ((r : ℝ) + 2) - 2 / (q : ℝ) ≤ (ℓ : ℝ) - 2 / (p : ℝ))
    (α : BorderedSobolevSection (A.hom (𝕜 := ℝ) h) p (ℓ - 1))
    (ξ : BorderedSobolevSection A q (r + 2)) (j : Fin A.n) :
    (A.ofBaseSet h).halfSectionChartData.chartValueL volume q (r + 1) j
        (higherHomMulL A h hℓn hrn hp hq hrℓ had α ξ)
      =ᵐ[volume.restrict (A.halfImage j : Set ℂ)] fun z ↦
        (A.hom (𝕜 := ℝ) h).halfSectionChartData.chartValueL volume p (ℓ - 1) j α z
          (A.halfSectionChartData.chartValueL volume q (r + 2) j ξ z) := by
  let := isManifold_one (M := M) hrn
  let ξ' := A.halfSectionChartData.lowerOrderL volume q (r + 1) ξ
  change (A.ofBaseSet h).halfSectionChartData.chartValueL volume q (r + 1) j
    (homMulAtLowerOrderL A h hℓn hrn hp hq hrℓ had α ξ')
      =ᵐ[volume.restrict (A.halfImage j : Set ℂ)] _
  refine ae_restrict_of_ae_restrict_of_subset
    (SetLike.coe_subset_coe.2 (A.halfImage_ofBaseSet j).ge)
    ((SectionChartData.chartValueL_bilinOfAeEq_ae (subset_hom A h) (subset_self A h)
      (hasAeProducts_hom A h hℓn (by omega) hp hq hrℓ had) α ξ' j).trans ?_)
  filter_upwards [] with z
  rw [chartProduct_hom A h α ξ' j z]
  apply congrArg ((A.hom (𝕜 := ℝ) h).halfSectionChartData.chartValueL volume p (ℓ - 1) j α z)
  have hξ : A.halfSectionChartData.chartValueL volume q (r + 1) j ξ' =
      A.halfSectionChartData.chartValueL volume q (r + 2) j ξ :=
    A.halfSectionChartData.chartValueL_coe_lowerOrderL volume q (r + 1) ξ j
  exact congrArg (fun (f : Lp F₁ q (volume.restrict (A.halfSectionChartData.image j : Set ℂ))) ↦
    f z) hξ

/-- The action of a rough coefficient at higher order is compact, by the bordered Rellich
inclusion from order `r+2` to order `r+1`. -/
theorem isCompactOperator_higherHomMulL [T2Space M] (hℓn : ℓ - 1 ≤ n) (hrn : r + 2 ≤ n)
    (hp : 2 < p) (hq : 1 < q) (hrℓ : r + 2 ≤ ℓ)
    (had : ((r : ℝ) + 2) - 2 / (q : ℝ) ≤ (ℓ : ℝ) - 2 / (p : ℝ))
    (α : BorderedSobolevSection (A.hom (𝕜 := ℝ) h) p (ℓ - 1)) :
    IsCompactOperator (higherHomMulL A h hℓn hrn hp hq hrℓ had α) := by
  let lower := A.halfSectionChartData.lowerOrderL volume q (r + 1)
  let m := homMulAtLowerOrderL A h hℓn hrn hp hq hrℓ had α
  change IsCompactOperator (m ∘ lower)
  exact (isCompactOperator_lowerOrderL (p := (q : ℝ≥0∞)) (k := r + 1) hrn A).clm_comp m

end BorderedSobolevSection

end TauCeti
