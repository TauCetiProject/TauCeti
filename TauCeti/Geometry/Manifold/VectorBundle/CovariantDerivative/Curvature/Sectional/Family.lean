/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Sectional
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.FourTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family.Basic
import TauCeti.Analysis.Calculus.ContDiff.TimeReparametrization
import TauCeti.Analysis.InnerProductSpace.Gram.Pair
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Compact
import TauCeti.LinearAlgebra.LinearIndependent.Fin
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Analysis.Normed.Module.Multilinear.Basis
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.FourTensor.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet.Family
import TauCeti.LinearAlgebra.Multilinear.Basis
import Mathlib.Data.Fin.Tuple.Reflection

/-!
# Joint continuity of the sectional extrema in a metric family

Joint metric regularity gives continuity of the Gram matrix and of all curvature
coefficients in a fixed chart. Taking the extrema on a compact space of orthonormal frames
then gives the joint continuity of the sectional minimum and maximum.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 4.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Module Set TauCeti.FourTensor TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

namespace TauCeti.IsSmoothMetricFamilyOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- In a fixed chart, the sectional curvature of two model directions is the quotient
of the basis expansion of the curvature tensor by the chart metric Gram determinant. -/
private theorem sectionalCurvature_chart_frame_eq_div
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E) (B : Basis ι ℝ V)
    (m : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {a y : M} (hy : y ∈ (extChartAt I a).source) (w : Fin 2 → V) (hw : Orthonormal ℝ w) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨m.toRiemannianMetric⟩
    let e := trivializationAt E (TangentSpace I) a
    let L := B.equiv b (Equiv.refl ι)
    let hy' : y ∈ e.baseSet := by simpa [e] using hy
    let A := L.trans (e.linearEquivAt ℝ y hy').symm
    let z := extChartAt I a y
    let G := m.toNondegenerateMetric.chartMetric a
    let w₄ : Fin 4 → V := ![w 0, w 1, w 0, w 1]
    let num := ∑ j : Fin 4 → ι, (∏ i, B.repr (w₄ i) (j i)) *
      riemannLoweredOfJet (LinearMap.toMatrix₂ b b (G z).toBilinForm)
        (fun k i j ↦ fderiv ℝ (fun x ↦ G x (b i) (b j)) z (b k))
        (fun l k i j ↦ fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ G y (b i) (b j)) x (b k))
          z (b l)) (j 0) (j 1) (j 3) (j 2)
    let den := G z (L (w 0)) (L (w 0)) * G z (L (w 1)) (L (w 1)) - G z (L (w 0)) (L (w 1)) ^ 2
    (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
      y (A (w 0)) (A (w 1)) = num / den ∧ den ≠ 0 := by
  classical
  intro _ e L hy' A z G w₄ num den
  let c := leviCivitaConnection I M
  let D := e.basisAt b hy'
  have hD : B.map A = D := by
    ext i
    simp only [Basis.map_apply, A, LinearEquiv.trans_apply, L, Basis.equiv_apply, Equiv.refl_apply,
      D, basisAt_apply, Trivialization.linearEquivAt_symm_apply]
    rw [e.symmL_apply hy']
  have hG (u v : E) : G z u v = ⟪(e.linearEquivAt ℝ y hy').symm u,
      (e.linearEquivAt ℝ y hy').symm v⟫_ℝ := by
    dsimp only [G, z, e]
    rw [m.toNondegenerateMetric.chartMetric_extChartAt_apply hy,
      Trivialization.linearEquivAt_symm_apply, Trivialization.linearEquivAt_symm_apply,
      ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
      ContMDiffRiemannianMetric.inner_riemannianBundle]
  have hdet : (Matrix.gram ℝ ![A (w 0), A (w 1)]).det = den := by
    rw [Matrix.real_det_gram_fin_two]
    simp only [den, hG, A, LinearEquiv.trans_apply]
  have hwi := A.linearIndependent_pair_iff.mpr (hw.pair zero_ne_one).linearIndependent
  refine ⟨?_, hdet ▸ Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hwi⟩
  rw [c.sectionalCurvature_eq_curvatureFourTensor_div _, hdet]
  congr 1
  have hvec : ![A (w 0), A (w 1), A (w 0), A (w 1)] = (fun i ↦ A (w₄ i)) :=
    FinVec.map_eq A ![w 0, w 1, w 0, w 1]
  rw [hvec]
  have hsum : c.curvatureFourTensor y (fun i ↦ A (w₄ i)) = ∑ j : Fin 4 → ι,
      (∏ i, D.repr (A (w₄ i)) (j i)) * c.curvatureFourTensor y (fun i ↦ D (j i)) :=
    (c.curvatureFourTensor y).toMultilinearMap.apply_eq_sum_prod_repr_smul
      (fun _ ↦ D) (fun i ↦ A (w₄ i))
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg₂ (· * ·) ?_ ?_
  · rw [← hD]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  · rw [show (fun i ↦ D (j i)) = ![D (j 0), D (j 1), D (j 2), D (j 3)] from
      (FinVec.etaExpand_eq _).symm, c.curvatureFourTensor_eq_riemannCurvatureTensor]
    have hz : z ∈ interior (range I) := by simp [ModelWithCorners.Boundaryless.range_eq_univ]
    exact m.riemannCurvatureTensor_basisAt_eq_riemannLoweredOfJet b hy hz (j 0) (j 1) (j 3) (j 2)

private theorem continuous_sectionalCurvature_chart_frame
    {r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    (hr : IsSmoothMetricFamilyOn r univ) (a : M)
    {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Finite ι] (b : Basis ι ℝ E) (B : Basis ι ℝ V) :
    let U : Set (ℝ × M) := univ ×ˢ (extChartAt I a).source
    let K : Set (Fin 2 → V) := {w | Orthonormal ℝ w}
    let e := trivializationAt E (TangentSpace I) a
    let L := B.equiv b (Equiv.refl ι)
    Continuous (fun x : U × K ↦
      let p := x.1
      let w := x.2
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r p.val.1).toRiemannianMetric⟩
      let A := L.trans (e.linearEquivAt ℝ p.val.2 (by simpa [e] using p.property.2)).symm
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) p.val.2 (A (w.val 0)) (A (w.val 1))) := by
  classical
  intro U K e L
  let : Fintype ι := Fintype.ofFinite ι
  let z (p : U) := extChartAt I a p.val.2
  have hz : Continuous z := by
    have := (continuousOn_extChartAt a).comp (continuous_snd.continuousOn (s := U))
      (fun _ hp ↦ hp.2)
    exact this.domRestrict
  have ht : Continuous (fun p : U ↦ p.val.1) := continuous_fst.comp continuous_subtypeVal
  let G (p : U) := (r p.val.1).toNondegenerateMetric.chartMetric a (z p)
  let C (p : U) (i j k l : ι) :=
    let m (s : ℝ) := (r s).toNondegenerateMetric.chartMetric a
    riemannLoweredOfJet (LinearMap.toMatrix₂ b b (m p.val.1 (z p)).toBilinForm)
      (fun k i j ↦ fderiv ℝ (fun x ↦ m p.val.1 x (b i) (b j)) (z p) (b k))
      (fun l k i j ↦ fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ m p.val.1 y (b i) (b j)) x (b k))
        (z p) (b l)) i j k l
  have hmem (p : U) : z p ∈ (extChartAt I a).target := (extChartAt I a).map_source p.property.2
  have hC (i j k l : ι) : Continuous (fun p ↦ C p i j k l) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (continuousAt_riemannLoweredOfJet_chartMetric hr b a (t := p.val.1)
      (hmem p) i j k l).comp (f := fun x : U ↦ (x.val.1, z x)) (ht.prodMk hz).continuousAt
  have hG : Continuous G := continuous_iff_continuousAt.mpr fun p ↦
    ((hr.contDiffOn_chartMetric a).contDiffAt
      ((isOpen_univ.prod (isOpen_extChartAt_target a)).mem_nhds ⟨mem_univ _, hmem p⟩)).continuousAt
      |>.comp (f := fun x : U ↦ (x.val.1, z x)) (ht.prodMk hz).continuousAt
  let w₄ (w : K) : Fin 4 → V := ![w.val 0, w.val 1, w.val 0, w.val 1]
  let num (p : U) (w : K) : ℝ := ∑ j : Fin 4 → ι,
    (∏ i, B.repr (w₄ w i) (j i)) * C p (j 0) (j 1) (j 3) (j 2)
  let den (p : U) (w : K) : ℝ :=
    G p (L (w.val 0)) (L (w.val 0)) * G p (L (w.val 1)) (L (w.val 1)) -
      G p (L (w.val 0)) (L (w.val 1)) ^ 2
  have hvec (i : Fin 2) : Continuous (fun x : U × K ↦ x.2.val i) :=
    (continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd)
  have hw (i : Fin 4) : Continuous (fun x : U × K ↦ w₄ x.2 i) := by
    fin_cases i <;> exact hvec _
  have hnum : Continuous (fun x : U × K ↦ num x.1 x.2) := by
    simpa only [num, Function.comp_def, smul_eq_mul] using
      Module.Basis.continuous_sum_prod_repr_smul (fun _ : Fin 4 ↦ B) hw
        (fun j ↦ (hC (j 0) (j 1) (j 3) (j 2)).comp continuous_fst)
  have hL := L.toLinearMap.continuous_of_finiteDimensional
  have hform := hG.comp (continuous_fst : Continuous (Prod.fst : U × K → U))
  have hu := hform.clm_apply (hL.comp (hvec 0))
  have hv := hform.clm_apply (hL.comp (hvec 1))
  have hden : Continuous (Function.uncurry den) :=
    ((hu.clm_apply (hL.comp (hvec 0))).mul (hv.clm_apply (hL.comp (hvec 1)))).sub
      ((hu.clm_apply (hL.comp (hvec 1))).pow 2)
  have hquot (x : U × K) :=
    sectionalCurvature_chart_frame_eq_div b B (r x.1.val.1) x.1.property.2 x.2.val x.2.property
  exact (hnum.div hden fun x ↦ (hquot x).2).congr fun x ↦ (hquot x).1.symm

private theorem continuousOn_sectionalExtrema_in_chart
    {r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    (hr : IsSmoothMetricFamilyOn r univ) (hE : 2 ≤ finrank ℝ E) (a : M) :
    ContinuousOn (fun p : ℝ × M ↦
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r p.1).toRiemannianMetric⟩
      let R := (leviCivitaConnection I M).curvatureFourTensor p.2
      (sectionalMin R, sectionalMax R)) (univ ×ˢ (extChartAt I a).source) := by
  classical
  let U : Set (ℝ × M) := univ ×ˢ (extChartAt I a).source
  let J := Fin (finrank ℝ E)
  let V := EuclideanSpace ℝ J
  let b := Module.finBasis ℝ E
  let B := (EuclideanSpace.basisFun J ℝ).toBasis
  let L := B.equiv b (Equiv.refl J)
  let K : Set (Fin 2 → V) := {w | Orthonormal ℝ w}
  let e := trivializationAt E (TangentSpace I) a
  have hbase (p : U) : p.val.2 ∈ e.baseSet := by simpa [e] using p.property.2
  let A (p : U) : V ≃ₗ[ℝ] TangentSpace I p.val.2 := L.trans (e.linearEquivAt ℝ _ (hbase p)).symm
  let Q (p : U) (w : K) : ℝ :=
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r p.val.1).toRiemannianMetric⟩
    (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) p.val.2 (A p (w.val 0)) (A p (w.val 1))
  have hQ : Continuous (Function.uncurry Q) := continuous_sectionalCurvature_chart_frame hr a b B
  have hK : IsCompact K := TauCeti.isCompact_setOfPred_orthonormal
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  apply continuousOn_iff_continuous_domRestrict.mpr
  refine ((isCompact_univ.continuous_sInf (f := Q) (K := (univ : Set K)) hQ).prodMk
    (isCompact_univ.continuous_sSup (f := Q) (K := (univ : Set K)) hQ)).congr fun p ↦ ?_
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r p.val.1).toRiemannianMetric⟩
  let c := leviCivitaConnection I M
  let hc := isMetricCompatible_leviCivitaConnection (M := M) I
  have ht := torsion_leviCivitaConnection_eq_zero (M := M) I
  have hQp : Q p '' univ =
      (fun w : Fin 2 → V ↦ c.sectionalCurvature hc p.val.2 (A p (w 0)) (A p (w 1))) '' K := by
    rw [Set.image_univ]
    exact Set.range_domRestrict
      (fun w : Fin 2 → V ↦ c.sectionalCurvature hc p.val.2 (A p (w 0)) (A p (w 1))) K
  -- Identify the infimum and supremum on the compact frame subtype with the geometric extrema.
  change (sInf (Q p '' univ), sSup (Q p '' univ)) =
    (sectionalMin (c.curvatureFourTensor p.val.2), sectionalMax (c.curvatureFourTensor p.val.2))
  rw [hQp, (c.isLeast_sectionalCurvature_image hc ht hE p.val.2 (A p)).csInf_eq,
    (c.isGreatest_sectionalCurvature_image hc ht hE p.val.2 (A p)).csSup_eq]

private theorem continuous_sectionalExtrema
    {r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    (hr : IsSmoothMetricFamilyOn r univ) :
    Continuous (fun p : ℝ × M ↦
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r p.1).toRiemannianMetric⟩
      let R := (leviCivitaConnection I M).curvatureFourTensor p.2
      (sectionalMin R, sectionalMax R)) := by
  by_cases hE : 2 ≤ finrank ℝ E
  · apply continuous_iff_continuousAt.mpr
    intro p
    refine (continuousOn_sectionalExtrema_in_chart hr hE p.2).continuousAt ?_
    exact (isOpen_univ.prod (isOpen_extChartAt_source p.2)).mem_nhds
      ⟨mem_univ _, mem_extChartAt_source p.2⟩
  refine (continuous_const (y := ((0 : ℝ), (0 : ℝ)))).congr fun p ↦ ?_
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r p.1).toRiemannianMetric⟩
  have hempty : {u : Fin 2 → TangentSpace I p.2 | Orthonormal ℝ u} = ∅ := by
    refine Set.not_nonempty_iff_eq_empty.mp fun h ↦ hE ?_
    simpa only [Fintype.card_fin, TauCeti.finrank_tangentSpace] using
      TauCeti.nonempty_setOfPred_orthonormal_iff.mp h
  simp only [sectionalMin_def, sectionalMax_def, hempty, Set.image_empty, Real.sInf_empty,
    Real.sSup_empty]

/-- The sectional minimum varies continuously in a smooth family. Below dimension two
the orthonormal frame set is empty, so its infimum is constant. -/
theorem continuous_sectionalMin
    {r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    (hr : IsSmoothMetricFamilyOn r univ) :
    Continuous (fun p : ℝ × M ↦
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r p.1).toRiemannianMetric⟩
      sectionalMin ((leviCivitaConnection I M).curvatureFourTensor p.2)) :=
  (continuous_sectionalExtrema hr).fst

/-- The sectional maximum varies continuously in a smooth family. Below dimension two
its defining supremum over the empty frame set is constant. -/
theorem continuous_sectionalMax
    {r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    (hr : IsSmoothMetricFamilyOn r univ) :
    Continuous (fun p : ℝ × M ↦
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r p.1).toRiemannianMetric⟩
      sectionalMax ((leviCivitaConnection I M).curvatureFourTensor p.2)) :=
  (continuous_sectionalExtrema hr).snd

private theorem continuousOn_sectionalExtrema_Icc
    {r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    {a b : ℝ} (hr : IsSmoothMetricFamilyOn r (Icc a b)) :
    ContinuousOn (fun p : ℝ × M ↦
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r p.1).toRiemannianMetric⟩
      let R := (leviCivitaConnection I M).curvatureFourTensor p.2
      (sectionalMin R, sectionalMax R)) (Icc a b ×ˢ univ) := by
  by_cases hab : a ≤ b
  · obtain ⟨f, k, hfc, hmem, hk, hright⟩ := exists_contDiff_surjOn_Icc_of_le hab
    have hr' : IsSmoothMetricFamilyOn (r ∘ f) univ :=
      hr.comp hfc.contDiffOn (fun t _ ↦ hmem t)
    exact continuousOn_prod_of_comp_time hk.continuousOn (fun s hs ↦ hright s hs) Subset.rfl
      (continuous_sectionalExtrema hr').continuousOn
  · rw [Icc_eq_empty hab, empty_prod]
    exact continuousOn_empty _

/-- The sectional minimum is jointly continuous on a closed time interval for a smooth
metric family on that interval. The interval may be empty or a singleton. -/
theorem continuousOn_sectionalMin_Icc
    {r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    {a b : ℝ} (hr : IsSmoothMetricFamilyOn r (Icc a b)) :
    ContinuousOn (fun p : ℝ × M ↦
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r p.1).toRiemannianMetric⟩
      sectionalMin ((leviCivitaConnection I M).curvatureFourTensor p.2)) (Icc a b ×ˢ univ) :=
  (continuousOn_sectionalExtrema_Icc hr).fst

/-- The sectional maximum is jointly continuous on a closed time interval for a smooth
metric family on that interval. The interval may be empty or a singleton. -/
theorem continuousOn_sectionalMax_Icc
    {r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    {a b : ℝ} (hr : IsSmoothMetricFamilyOn r (Icc a b)) :
    ContinuousOn (fun p : ℝ × M ↦
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r p.1).toRiemannianMetric⟩
      sectionalMax ((leviCivitaConnection I M).curvatureFourTensor p.2)) (Icc a b ×ˢ univ) :=
  (continuousOn_sectionalExtrema_Icc hr).snd

end TauCeti.IsSmoothMetricFamilyOn
