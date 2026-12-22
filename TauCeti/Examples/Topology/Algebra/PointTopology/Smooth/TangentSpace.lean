/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Topology.Algebra.PointTopology.Localization
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.RingTheory.Etale.Basic
public import TauCeti.Topology.Algebra.PointTopology.Smooth.Group.TangentSpace

/-!
# Examples of analytic charts and tangent spaces of points

Checks of the analytic charts on `A →ₐ[K] K` and of their tangent spaces:

* on the affine line, the space of the additive group, the coordinate is a global analytic chart and
  has derivative `1`;
* on the multiplicative group, evaluation at `T` is a global analytic chart onto `K ∖ {0}`; its
  derivative at the identity is dual to the class of `T - 1`, and inversion has derivative `-1`
  there, in every characteristic;
* the trivial group has the chart `K ^ 0`.
-/

public section

open Polynomial LaurentPolynomial Topology
open scoped TauCeti.PointTopology

namespace TauCeti.PointTopology

variable {K : Type*} [NontriviallyNormedField K]

/-- The coordinate of the affine line. -/
noncomputable def lineChart : OpenPartialHomeomorph (K[X] →ₐ[K] K) K :=
  (polynomialHomeomorph K K).toOpenPartialHomeomorph

/-- The coordinate of the affine line is an analytic chart. -/
theorem isAnalyticChart_lineChart : IsAnalyticChart (lineChart (K := K)) where
  analyticAt_symm_apply {w} _ p := by
    simpa [lineChart] using AnalyticAt.aeval_polynomial (analyticAt_id (𝕜 := K) (z := w)) p
  exists_eventually_eq _ := ⟨Unit, inferInstance, fun _ ↦ X, fun z ↦ z (),
    (ContinuousLinearMap.proj (R := K) (φ := fun _ : Unit ↦ K) ()).analyticAt _,
    .of_forall fun y ↦ polynomialHomeomorph_apply y⟩

/-- The affine line is smooth. -/
instance smooth_polynomial : Algebra.Smooth K K[X] := ⟨inferInstance, inferInstance⟩

/-- The coordinate of the affine line has derivative `1` at every point. -/
example [CompleteSpace K] (x : K[X] →ₐ[K] K) (hx : x ∈ (lineChart (K := K)).source) (v : K)
    (hX : X - Polynomial.C (x X) ∈ RingHom.ker (x : K[X] →+* K)) :
    isAnalyticChart_lineChart.tangentEquiv hx v
      ((RingHom.ker (x : K[X] →+* K)).toCotangent ⟨X - Polynomial.C (x X), hX⟩) = v := by
  rw [IsAnalyticChart.tangentEquiv_toCotangent]
  have h : (fun w : K ↦ lineChart.symm w (X - Polynomial.C (x X))) = fun w ↦ w - x X := by
    ext w
    simp [lineChart]
  rw [h, fderiv_sub_const]
  simp

/-- The constants of `K[T;T⁻¹]` are those of `K[X]`. -/
instance isScalarTower_laurent : IsScalarTower K K[X] K[T;T⁻¹] :=
  .of_algebraMap_eq fun r ↦ by
    rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.algebraMap_apply,
      Polynomial.toLaurent_C]
    rfl

/-- The multiplicative group is smooth. -/
instance smooth_laurent : Algebra.Smooth K K[T;T⁻¹] :=
  have : Algebra.Etale K[X] K[T;T⁻¹] := .of_isLocalizationAway (X : K[X])
  .comp K K[X] K[T;T⁻¹]

private theorem isOpenEmbedding_val_units : IsOpenEmbedding (Units.val : Kˣ → K) :=
  ⟨Units.isEmbedding_val₀, by
    convert isOpen_ne (x := (0 : K)) using 1
    exact Set.ext fun _ ↦ isUnit_iff_ne_zero⟩

/-- Evaluation at `T` on the points of the multiplicative group. -/
noncomputable def unitsChart : OpenPartialHomeomorph (K[T;T⁻¹] →ₐ[K] K) K :=
  (localizationAwayXHomeomorph K K[T;T⁻¹] K).toOpenPartialHomeomorph.trans
    (isOpenEmbedding_val_units.toOpenPartialHomeomorph _)

/-- The chart of the multiplicative group is evaluation at `T`. -/
theorem unitsChart_apply (x : K[T;T⁻¹] →ₐ[K] K) : unitsChart x = x (T 1) := by
  simp [unitsChart]

/-- The chart of the multiplicative group is global. -/
theorem unitsChart_source : (unitsChart (K := K)).source = Set.univ := by
  simp [unitsChart]

/-- The chart of the multiplicative group is onto `K ∖ {0}`. -/
theorem unitsChart_target : (unitsChart (K := K)).target = {0}ᶜ := by
  ext w
  simp only [Set.mem_compl_singleton_iff]
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · rw [← unitsChart.right_inv hw, unitsChart_apply]
    exact ((isUnit_T (R := K) 1).map _).ne_zero
  · have h := unitsChart.map_source (x := (localizationAwayXHomeomorph K K[T;T⁻¹] K).symm
      (Units.mk0 w hw)) (by simp [unitsChart_source])
    simpa [unitsChart, -OpenPartialHomeomorph.map_source] using h

/-- The point with coordinate `w` takes the value `w` at `T`. -/
theorem unitsChart_symm_T {w : K} (hw : w ∈ (unitsChart (K := K)).target) :
    unitsChart.symm w (T 1) = w := by
  rw [← unitsChart_apply, unitsChart.right_inv hw]

/-- Evaluation at `T` is an analytic chart. -/
theorem isAnalyticChart_unitsChart : IsAnalyticChart (unitsChart (K := K)) where
  analyticAt_symm_apply {w} hw a := by
    obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (X : K[X]) a
    -- the point with coordinate `w` takes at `a = p / T ^ n` the value `p(w) / w ^ n`
    have hT (w : K) (hw : w ∈ (unitsChart (K := K)).target) (q : K[X]) :
        unitsChart.symm w (algebraMap K[X] K[T;T⁻¹] q) = aeval w q := by
      have h := Polynomial.aeval_algHom_apply
        ((unitsChart.symm w).comp (IsScalarTower.toAlgHom K K[X] K[T;T⁻¹])) X q
      simpa [unitsChart_symm_T hw] using h.symm
    have h0 (w : K) (hw : w ∈ (unitsChart (K := K)).target) : w ≠ 0 := by
      have h := ((isUnit_T (R := K) 1).map (unitsChart.symm w)).ne_zero
      rwa [unitsChart_symm_T hw] at h
    refine ((AnalyticAt.aeval_polynomial analyticAt_id p).div (analyticAt_id.pow n)
      (pow_ne_zero n (h0 w hw))).congr ?_
    filter_upwards [unitsChart.open_target.mem_nhds hw] with z hz
    have h := congrArg (unitsChart.symm z) hp
    rw [map_mul, map_pow, hT z hz, hT z hz, aeval_X] at h
    exact (eq_div_of_mul_eq (pow_ne_zero n (h0 z hz)) h).symm
  exists_eventually_eq _ := ⟨Unit, inferInstance, fun _ ↦ T 1, fun z ↦ z (),
    (ContinuousLinearMap.proj (R := K) (φ := fun _ : Unit ↦ K) ()).analyticAt _,
    .of_forall fun y ↦ unitsChart_apply y⟩

section MultiplicativeGroup

/-- The identity lies in the global chart. -/
theorem counitAlgHom_mem_unitsChart_source :
    _root_.Bialgebra.counitAlgHom K K[T;T⁻¹] ∈ (unitsChart (K := K)).source := by
  simp [unitsChart_source]

/-- The identity has coordinate `1`. -/
theorem one_mem_unitsChart_target : (1 : K) ∈ (unitsChart (K := K)).target := by
  simp [unitsChart_target]

variable [CompleteSpace K]

/-- The coordinate `T` of the multiplicative group has derivative `1` at the identity: it is dual to
the class of `T - 1`. -/
example (v : K) :
    isAnalyticChart_unitsChart.tangentEquivOne counitAlgHom_mem_unitsChart_source v
      (Bialgebra.cotangentMap K _ (T 1)) = v := by
  have h : (fun w : K ↦ unitsChart.symm w (T 1)) =ᶠ[𝓝 1] id := by
    filter_upwards [unitsChart.open_target.mem_nhds one_mem_unitsChart_target] with w hw
    exact unitsChart_symm_T hw
  rw [IsAnalyticChart.tangentEquivOne_cotangentMap, unitsChart_apply]
  simp [h.fderiv_eq]

/-- Inversion of the multiplicative group, which pulls `T` back to `T⁻¹`, has derivative `-1` at the
identity. In characteristic two this is `1`. -/
example (v : K) :
    isAnalyticChart_unitsChart.tangentEquivOne counitAlgHom_mem_unitsChart_source v
      (Bialgebra.cotangentMap K _ (HopfAlgebraStruct.antipode K (T 1 : K[T;T⁻¹]))) = -v := by
  have h : (fun w : K ↦ unitsChart.symm w (T (-1))) =ᶠ[𝓝 1] fun w ↦ w⁻¹ := by
    filter_upwards [unitsChart.open_target.mem_nhds one_mem_unitsChart_target] with w hw
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← congrArg (_ * ·) (unitsChart_symm_T hw), ← map_mul, ← T_add]
    simp
  rw [IsAnalyticChart.tangentEquivOne_cotangentMap, unitsChart_apply]
  simp [h.fderiv_eq]

end MultiplicativeGroup

/-- The single point of the trivial group has the chart `K ^ 0`. -/
example : ∃ e : OpenPartialHomeomorph (K →ₐ[K] K) (Fin 0 → K),
    e.source = Set.univ ∧ IsAnalyticChart e := by
  let : Unique (K →ₐ[K] K) := uniqueOfSubsingleton (AlgHom.id K K)
  let e := (Homeomorph.homeomorphOfUnique (K →ₐ[K] K) (Fin 0 → K)).toOpenPartialHomeomorph
  refine ⟨e, rfl, ⟨fun {w} _ a ↦ ?_, fun _ ↦ ⟨Empty, inferInstance, Empty.elim, fun _ ↦ 0,
    analyticAt_const, .of_forall fun _ ↦ Subsingleton.elim _ _⟩⟩⟩
  exact (analyticAt_const (v := a)).congr
    (.of_forall fun w ↦ (congrArg (· a) (Subsingleton.elim (e.symm w) (AlgHom.id K K))).symm)

end TauCeti.PointTopology
