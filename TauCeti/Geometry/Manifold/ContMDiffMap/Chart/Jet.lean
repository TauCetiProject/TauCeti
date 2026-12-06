/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.WeakWhitney.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic

/-!
# Derivatives on manifold chart domains

For a vector-valued smooth map on a manifold, differentiate its coordinate representative within
the target of each extended source chart. These derivatives are continuous on that target, even
when the manifold has boundary or corners: the model with corners supplies unique derivatives
within the chart target.

This construction allows a source covered by many charts, rather than requiring one global
chart. It supplies the vector-valued coordinate derivatives needed when treating maps between
manifolds locally in the target.

The construction follows M. Hirsch, *Differential Topology*, GTM 33, Chapter 2, §1, and extends
the global-chart construction in `ContMDiffMap.WeakWhitney` using Mathlib's extended charts and
iterated derivatives within sets. No boundaryless or compactness assumption is needed here.
On an open set where the model range lies in the chart target, the chart jet is the derivative
within the model range intersected with that set
(`ContMDiffMap.chartIteratedFDeriv_eq_iteratedFDerivWithin_inter_open`).
-/

public section

open Set Filter Topology
open scoped Manifold

namespace ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : WithTop ℕ∞} [IsManifold I n M]

omit [IsManifold I n M] in
/-- A map of a chart of the maximal atlas is smooth on the target of its extended chart, read
through the inverse chart. -/
theorem contDiffOn_comp_extend_symm (f : C^n⟮I, M; 𝓘(𝕜, F), F⟯)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I n M) :
    ContDiffOn 𝕜 n (f ∘ (e.extend I).symm) (e.extend I).target := by
  rw [e.extend_target']
  exact (f.contMDiff.comp_contMDiffOn (contMDiffOn_extend_symm he)).contDiffOn

/-- The derivative of order `m` of a vector-valued map in the source chart at `x`, as a
continuous map on the extended chart target. Derivatives are taken within that target. -/
noncomputable def chartIteratedFDeriv
    (f : C^n⟮I, M; modelWithCornersSelf 𝕜 F, F⟯) (x : M) (m : ℕ) (hm : m ≤ n) :
    C((extChartAt I x).target, E [×m]→L[𝕜] F) := by
  refine ⟨fun y ↦ iteratedFDerivWithin 𝕜 m
    (writtenInExtChartAt I (modelWithCornersSelf 𝕜 F) x f)
    (extChartAt I x).target y, ?_⟩
  have hf : ContDiffOn 𝕜 n (writtenInExtChartAt I (modelWithCornersSelf 𝕜 F) x f)
      (extChartAt I x).target :=
    (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
  exact (hf.continuousOn_iteratedFDerivWithin hm
    (uniqueDiffOn_extChartAt_target x)).domRestrict

-- Spell out the chart target in the coercion type so these simp lemmas are in normal form.
@[simp]
theorem chartIteratedFDeriv_apply
    (f : C^n⟮I, M; modelWithCornersSelf 𝕜 F, F⟯) (x : M) (m : ℕ) (hm : m ≤ n)
    (y : (extChartAt I x).target) :
    DFunLike.coe (F := C(↥(I.target ∩ I.symm ⁻¹' (chartAt H x).target), E [×m]→L[𝕜] F))
      (chartIteratedFDeriv f x m hm) y = iteratedFDerivWithin 𝕜 m
      (writtenInExtChartAt I (modelWithCornersSelf 𝕜 F) x f) (extChartAt I x).target y := by
  rfl

/-- In a self-model target chart, the chart jet is the ordinary coordinate derivative. -/
theorem chartIteratedFDeriv_self_target_apply
    (f : C^n⟮I, M; modelWithCornersSelf 𝕜 F, F⟯) (x : M) (m : ℕ) (hm : m ≤ n)
    (y : (extChartAt I x).target) :
    chartIteratedFDeriv f x m hm y =
      iteratedFDerivWithin 𝕜 m (f ∘ (extChartAt I x).symm)
        (extChartAt I x).target y := by
  change DFunLike.coe (F := C(↥(I.target ∩ I.symm ⁻¹' (chartAt H x).target), E [×m]→L[𝕜] F))
      (chartIteratedFDeriv f x m hm) y = _
  rw [chartIteratedFDeriv_apply]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, Function.id_comp]

/-- At a point of an open set `u` on which the model range lies in the chart target, the chart jet
is the derivative within `range I ∩ u`. -/
theorem chartIteratedFDeriv_eq_iteratedFDerivWithin_inter_open
    (f : C^n⟮I, M; 𝓘(𝕜, F), F⟯) (x : M) (m : ℕ) (hm : m ≤ n) {u : Set E} (hu : IsOpen u)
    (hsub : range I ∩ u ⊆ (extChartAt I x).target) {y : (extChartAt I x).target}
    (hy : (y : E) ∈ u) :
    chartIteratedFDeriv f x m hm y =
      iteratedFDerivWithin 𝕜 m (writtenInExtChartAt I 𝓘(𝕜, F) x f) (range I ∩ u) y := by
  rw [TauCeti.iteratedFDerivWithin_inter_open_of_subset (extChartAt_target_subset_range x) hsub
    hu hy]
  exact chartIteratedFDeriv_apply f x m hm y

/-- Order zero of the chart jet recovers the map in source coordinates. -/
@[simp]
theorem chartIteratedFDeriv_zero_apply
    (f : C^n⟮I, M; modelWithCornersSelf 𝕜 F, F⟯) (x : M)
    (y : (extChartAt I x).target) (v : Fin 0 → E) :
    DFunLike.coe (F := C(↥(I.target ∩ I.symm ⁻¹' (chartAt H x).target), E [×0]→L[𝕜] F))
      (chartIteratedFDeriv f x 0 (by simp)) y v =
        f ((extChartAt I x).symm y) := by
  simp only [chartIteratedFDeriv_apply, iteratedFDerivWithin_zero_apply]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe]
  rfl

/-- The norm of the order-zero chart jet is that of the map in source coordinates. -/
theorem norm_chartIteratedFDeriv_zero (f : C^n⟮I, M; 𝓘(𝕜, F), F⟯) (x : M)
    (hn : ((0 : ℕ) : WithTop ℕ∞) ≤ n) (z : (extChartAt I x).target) :
    ‖chartIteratedFDeriv f x 0 hn z‖ = ‖f ((extChartAt I x).symm z)‖ := by
  rw [← ContinuousMultilinearMap.fin0_apply_norm (x := Fin.elim0)]
  exact congrArg norm (chartIteratedFDeriv_zero_apply f x z _)

/-- The oscillation of the order-zero chart jet is that of the map in source coordinates. -/
theorem norm_chartIteratedFDeriv_zero_sub (f : C^n⟮I, M; 𝓘(𝕜, F), F⟯) (x : M)
    (hn : ((0 : ℕ) : WithTop ℕ∞) ≤ n) (z w : (extChartAt I x).target) :
    ‖chartIteratedFDeriv f x 0 hn z - chartIteratedFDeriv f x 0 hn w‖ =
      ‖f ((extChartAt I x).symm z) - f ((extChartAt I x).symm w)‖ := by
  rw [← ContinuousMultilinearMap.fin0_apply_norm (x := Fin.elim0), sub_apply]
  exact congrArg norm (congrArg₂ _ (chartIteratedFDeriv_zero_apply f x z _)
    (chartIteratedFDeriv_zero_apply f x w _))

omit [IsManifold I n M] in
/-- For the identity chart of a normed space, the chart derivative is the ordinary iterated
derivative, evaluated on the subtype representing the whole chart target.

The coercion type is spelled `Set.univ ∩ Set.univ`, the `simp`-normal form of the extended target
of the identity chart: the chart target rewrites to `Set.univ` by `chartAt_self_eq`, while the
intersection itself is not simplified inside a type. -/
@[simp]
theorem chartIteratedFDeriv_self_apply
    (f : C^n⟮modelWithCornersSelf 𝕜 E, E; modelWithCornersSelf 𝕜 F, F⟯)
    (x : E) (m : ℕ) (hm : m ≤ n)
    (y : (extChartAt (modelWithCornersSelf 𝕜 E) x).target) :
    DFunLike.coe (F := C(↥(Set.univ ∩ Set.univ : Set E), E [×m]→L[𝕜] F))
      (chartIteratedFDeriv f x m hm) y =
        f.iteratedFDerivContinuousMap m hm y := by
  refine (chartIteratedFDeriv_apply f x m hm y).trans ?_
  simp only [extChartAt_model_space_eq_id,
    PartialEquiv.refl_target, iteratedFDerivWithin_univ,
    ContMDiffMap.iteratedFDerivContinuousMap_apply]
  rw [writtenInExtChartAt_model_space]

/-- Coordinate differentiation of vector-valued maps, as a linear map into continuous maps
on the extended chart target. -/
noncomputable def chartIteratedFDerivLinearMap (x : M) (m : ℕ) (hm : m ≤ n) :
    C^n⟮I, M; 𝓘(𝕜, F), F⟯ →ₗ[𝕜] C((extChartAt I x).target, E [×m]→L[𝕜] F) where
  toFun f := chartIteratedFDeriv f x m hm
  map_add' f g := by
    apply ContinuousMap.ext
    intro z
    simp only [ContinuousMap.add_apply, chartIteratedFDeriv_self_target_apply]
    simpa only [ContMDiffMap.coe_add, Function.comp_def, Pi.add_def] using
      iteratedFDerivWithin_add_apply
      (((f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn).of_le hm z
          z.property)
      (((g.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn).of_le hm z
          z.property)
      (uniqueDiffOn_extChartAt_target x) z.property
  map_smul' c f := by
    apply ContinuousMap.ext
    intro z
    simp only [ContinuousMap.smul_apply, chartIteratedFDeriv_self_target_apply]
    simpa only [ContMDiffMap.coe_smul, Function.comp_def, Pi.smul_def, RingHom.id_apply] using
      (iteratedFDerivWithin_const_smul_apply (a := c)
      (((f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn).of_le hm z
          z.property)
      (uniqueDiffOn_extChartAt_target x) z.property)

/-- The linear coordinate-derivative map agrees with the existing chart jet. -/
-- Spell out the chart target in the coercion type, as for `chartIteratedFDeriv_apply`.
@[simp]
theorem chartIteratedFDerivLinearMap_apply (x : M) (m : ℕ) (hm : m ≤ n)
    (f : C^n⟮I, M; 𝓘(𝕜, F), F⟯) :
    DFunLike.coe (F := C^n⟮I, M; 𝓘(𝕜, F), F⟯ →ₗ[𝕜]
      C(↥(I.target ∩ I.symm ⁻¹' (chartAt H x).target), E [×m]→L[𝕜] F))
      (chartIteratedFDerivLinearMap x m hm) f = chartIteratedFDeriv f x m hm :=
  (rfl)

/-- Coordinate differentiation commutes with addition of vector-valued maps. -/
@[simp]
theorem chartIteratedFDeriv_add
    (f g : C^n⟮I, M; 𝓘(𝕜, F), F⟯) (x : M) (m : ℕ) (hm : m ≤ n) :
    chartIteratedFDeriv (f + g) x m hm =
      chartIteratedFDeriv f x m hm + chartIteratedFDeriv g x m hm := by
  exact (chartIteratedFDerivLinearMap_apply x m hm (f + g)).symm.trans
    ((map_add (chartIteratedFDerivLinearMap (F := F) x m hm) f g).trans
      (congrArg₂ (· + ·) (chartIteratedFDerivLinearMap_apply x m hm f)
        (chartIteratedFDerivLinearMap_apply x m hm g)))

/-- Coordinate differentiation commutes with scalar multiplication of vector-valued maps. -/
@[simp]
theorem chartIteratedFDeriv_smul
    (c : 𝕜) (f : C^n⟮I, M; 𝓘(𝕜, F), F⟯) (x : M) (m : ℕ) (hm : m ≤ n) :
    chartIteratedFDeriv (c • f) x m hm = c • chartIteratedFDeriv f x m hm := by
  exact (chartIteratedFDerivLinearMap_apply x m hm (c • f)).symm.trans
    ((map_smul (chartIteratedFDerivLinearMap (F := F) x m hm) c f).trans
      (congrArg (c • ·) (chartIteratedFDerivLinearMap_apply x m hm f)))

/-- The coordinate derivatives of the zero map vanish. -/
@[simp]
theorem chartIteratedFDeriv_zero (x : M) (m : ℕ) (hm : m ≤ n) :
    chartIteratedFDeriv (0 : C^n⟮I, M; 𝓘(𝕜, F), F⟯) x m hm = 0 := by
  exact (chartIteratedFDerivLinearMap_apply x m hm 0).symm.trans
    (map_zero (chartIteratedFDerivLinearMap (F := F) x m hm))

/-- Coordinate differentiation commutes with subtraction of vector-valued maps. -/
@[simp]
theorem chartIteratedFDeriv_sub
    (f g : C^n⟮I, M; 𝓘(𝕜, F), F⟯) (x : M) (m : ℕ) (hm : m ≤ n) :
    chartIteratedFDeriv (f - g) x m hm =
      chartIteratedFDeriv f x m hm - chartIteratedFDeriv g x m hm := by
  exact (chartIteratedFDerivLinearMap_apply x m hm (f - g)).symm.trans
    ((map_sub (chartIteratedFDerivLinearMap (F := F) x m hm) f g).trans
      (congrArg₂ (· - ·) (chartIteratedFDerivLinearMap_apply x m hm f)
        (chartIteratedFDerivLinearMap_apply x m hm g)))

/-- Coordinate differentiation commutes with negation of vector-valued maps. -/
@[simp]
theorem chartIteratedFDeriv_neg (f : C^n⟮I, M; 𝓘(𝕜, F), F⟯) (x : M) (m : ℕ) (hm : m ≤ n) :
    chartIteratedFDeriv (-f) x m hm = -chartIteratedFDeriv f x m hm := by
  exact (chartIteratedFDerivLinearMap_apply x m hm (-f)).symm.trans
    ((map_neg (chartIteratedFDerivLinearMap (F := F) x m hm) f).trans
      (congrArg (- ·) (chartIteratedFDerivLinearMap_apply x m hm f)))

/-- The coordinate derivatives of positive order of a constant map vanish. -/
@[simp]
theorem chartIteratedFDeriv_const_of_ne_zero (v : F) (x : M) {m : ℕ} (hm : m ≤ n) (hm0 : m ≠ 0) :
    chartIteratedFDeriv (const v : C^n⟮I, M; 𝓘(𝕜, F), F⟯) x m hm = 0 := by
  ext z : 1
  rw [chartIteratedFDeriv_self_target_apply, ContinuousMap.zero_apply,
    show (const v : C^n⟮I, M; 𝓘(𝕜, F), F⟯) ∘ (extChartAt I x).symm = fun _ ↦ v from
      funext fun _ ↦ const_apply v _,
    iteratedFDerivWithin_const_of_ne hm0, Pi.zero_apply]

/-- Each coordinate derivative of order `m ≤ n` of a constant map does not depend on the point. -/
theorem chartIteratedFDeriv_const_eq (v : F) (x : M) {m : ℕ} (hm : m ≤ n)
    (z w : (extChartAt I x).target) :
    chartIteratedFDeriv (const v : C^n⟮I, M; 𝓘(𝕜, F), F⟯) x m hm z =
      chartIteratedFDeriv (const v : C^n⟮I, M; 𝓘(𝕜, F), F⟯) x m hm w := by
  rcases eq_or_ne m 0 with rfl | hm0
  · ext u
    simp only [chartIteratedFDeriv_self_target_apply, iteratedFDerivWithin_zero_apply,
      Function.comp_apply, const_apply]
  · rw [chartIteratedFDeriv_const_of_ne_zero v x hm hm0, ContinuousMap.zero_apply,
      ContinuousMap.zero_apply]

section Restrict

variable {x : M} {K : Set (extChartAt I x).target} {m : ℕ} {hm : m ≤ n}

/-- The coordinate derivative restricted to a coordinate set is additive. -/
theorem coe_restrict_chartIteratedFDeriv_add (f g : C^n⟮I, M; 𝓘(𝕜, F), F⟯) :
    ⇑((chartIteratedFDeriv (f + g) x m hm).restrict K) =
      ⇑((chartIteratedFDeriv f x m hm).restrict K) +
        ⇑((chartIteratedFDeriv g x m hm).restrict K) := by
  ext z
  simp only [chartIteratedFDeriv_add, ContinuousMap.restrict_apply, ContinuousMap.add_apply,
    Pi.add_apply]

/-- The coordinate derivative restricted to a coordinate set commutes with scalar
multiplication. -/
theorem coe_restrict_chartIteratedFDeriv_smul (c : 𝕜) (f : C^n⟮I, M; 𝓘(𝕜, F), F⟯) :
    ⇑((chartIteratedFDeriv (c • f) x m hm).restrict K) =
      c • ⇑((chartIteratedFDeriv f x m hm).restrict K) := by
  ext z
  simp only [chartIteratedFDeriv_smul, ContinuousMap.restrict_apply, ContinuousMap.smul_apply,
    Pi.smul_apply]

/-- The coordinate derivative of the zero map restricted to a coordinate set is zero. -/
theorem coe_restrict_chartIteratedFDeriv_zero :
    ⇑((chartIteratedFDeriv (0 : C^n⟮I, M; 𝓘(𝕜, F), F⟯) x m hm).restrict K) = 0 := by
  ext z
  simp only [chartIteratedFDeriv_zero, ContinuousMap.restrict_apply, ContinuousMap.zero_apply,
    Pi.zero_apply]

end Restrict

end ContMDiffMap
