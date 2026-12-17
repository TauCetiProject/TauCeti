/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.ContMDiffMap.ExtChartAt
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Coordinate frames of manifold charts

The canonical trivialization of the tangent bundle at `x₀` is read off the chart at `x₀`, so the
local frame it induces from a basis `b` of the model space is the classical coordinate frame of
that chart.  This file identifies that frame with the pullback of constant model-space vector
fields, shows that the chart derivative reads it back as the basis, computes directional derivatives
along it in coordinates, and proves that its vector fields commute.

## Main results

* `TauCeti.Manifold.eqOn_symm_trivializationAt_mpullbackWithin` and
  `TauCeti.Manifold.eqOn_localFrame_trivializationAt_mpullbackWithin`: over the chart source, a
  vector field with constant coordinates in the canonical trivialization at `x₀`, in particular a
  member of its local frame, is the pullback along the extended chart of a constant model-space
  vector field.
* `TauCeti.Manifold.mfderiv_extChartAt_localFrame_trivializationAt`: the derivative of the chart
  sends the coordinate frame to the basis of the model space it is built from.
* `Module.Basis.mvfderiv_localFrame_trivializationAt_eq_fderivWithin`: differentiating a
  normed-space-valued map along a coordinate-frame vector equals taking the directional Fréchet
  derivative within `range I` of its coordinate expression.
* `TauCeti.Manifold.mlieBracket_symm_trivializationAt`,
  `TauCeti.Manifold.mlieBracket_extend_extend_self` and
  `TauCeti.Manifold.mlieBracket_localFrame_trivializationAt`: vector fields with constant
  coordinates commute, in particular the extensions of two tangent vectors at their base point,
  and so does the coordinate frame.
* `TauCeti.Manifold.exists_eventually_sum_smul_mvfderiv_eq`: near every point of a real manifold,
  globally smooth cut-offs of the coordinate frame and of the coordinate functions of a chart are
  dual to each other, so every covector `ξ` is `∑ j, ξ (X j) du_j`.
-/

public section

open Bundle Filter Manifold Module Set VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {x : M}

section Frame

variable [IsManifold I 1 M]

/-- **Vector fields with constant coordinates are coordinate vector fields.**  Over the source of
the chart at `x₀`, the vector field whose coordinates in the canonical trivialization at `x₀` are
the constant `v` is the pullback, along the extended chart, of the constant model-space vector
field with value `v`. -/
theorem eqOn_symm_trivializationAt_mpullbackWithin (x₀ : M) (v : E) :
    EqOn (fun y ↦ (trivializationAt E (TangentSpace I) x₀).symm y v)
      (mpullbackWithin I 𝓘(𝕜, E) (extChartAt I x₀)
        (fun _ ↦ v : Π z : E, TangentSpace 𝓘(𝕜, E) z) (extChartAt I x₀).source)
      (extChartAt I x₀).source := by
  intro y hy
  -- No rewrite reaches the pullback here: `TangentSpace 𝓘(𝕜, E) z` is only definitionally the
  -- model space, so the constant field makes the goal ill-typed at `implicit` transparency.
  have hpull : mpullbackWithin I 𝓘(𝕜, E) (extChartAt I x₀)
      (fun _ ↦ v : Π z : E, TangentSpace 𝓘(𝕜, E) z) (extChartAt I x₀).source y =
      (mfderiv[(extChartAt I x₀).source] (extChartAt I x₀) y).inverse v := rfl
  rw [hpull, mfderivWithin_of_isOpen (isOpen_extChartAt_source x₀) hy,
    inverse_mfderiv_extChartAt x₀ hy]
  exact (Bundle.Trivialization.symmL_apply _ (by simpa using hy) v).symm

/-- **The local frame of the canonical trivialization is the coordinate frame of the chart.**  Over
the source of the chart at `x₀`, the `i`-th section of the local frame induced by a basis `b` is
the pullback, along the extended chart, of the constant model-space vector field with value
`b i`. -/
theorem eqOn_localFrame_trivializationAt_mpullbackWithin (b : Basis ι 𝕜 E) (x₀ : M) (i : ι) :
    EqOn ((trivializationAt E (TangentSpace I) x₀).localFrame b i)
      (mpullbackWithin I 𝓘(𝕜, E) (extChartAt I x₀)
        (fun _ ↦ b i : Π z : E, TangentSpace 𝓘(𝕜, E) z) (extChartAt I x₀).source)
      (extChartAt I x₀).source := fun y hy ↦ by
  rw [← eqOn_symm_trivializationAt_mpullbackWithin x₀ (b i) hy,
    ← symmL_basis_eq_localFrame b i,
    Bundle.Trivialization.symmL_apply _ (by simpa using hy)]

/-- **The chart reads the coordinate frame as the basis.**  At a point of the source of the chart
at `x₀`, the derivative of the extended chart sends the `i`-th vector of the local frame induced by
a basis `b` to `b i`. -/
theorem mfderiv_extChartAt_localFrame_trivializationAt (b : Basis ι 𝕜 E) (x₀ : M)
    (hx : x ∈ (extChartAt I x₀).source) (i : ι) :
    mfderiv I 𝓘(𝕜, E) (extChartAt I x₀) x
        ((trivializationAt E (TangentSpace I) x₀).localFrame b i x) = b i := by
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt (by simpa using hx)]
  exact continuousLinearMapAt_localFrame b (by simpa using hx) i

/-- **Differentiating along the coordinate frame.** At a point of the source of the preferred chart
at `x₀`, the vector-valued manifold derivative of a map `g : M → F` along the `i`-th vector of the
canonical tangent local frame induced by a basis `b` equals the Fréchet derivative within
`range I` of the coordinate expression `g ∘ (extChartAt I x₀).symm` along `b i`. -/
theorem _root_.Module.Basis.mvfderiv_localFrame_trivializationAt_eq_fderivWithin (b : Basis ι 𝕜 E)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] (x₀ : M)
    (hx : x ∈ (chartAt H x₀).source) (g : M → F) (i : ι) :
    mvfderiv I g x ((trivializationAt E (TangentSpace I) x₀).localFrame b i x) =
      fderivWithin 𝕜 (g ∘ (extChartAt I x₀).symm) (range I) (extChartAt I x₀ x) (b i) := by
  have hx' : x ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
  have hcomp := congrArg (fun L ↦ L (b i))
    (fderivWithin_comp_extChartAt_symm (I := I) (f := g) x₀ hx')
  rw [← symmL_basis_eq_localFrame b i,
    TangentBundle.symmL_trivializationAt_eq_core hx, tangentBundleCore_coordChange_achart,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  exact hcomp.symm

/-- At a point in the chart target, the derivative in a basis direction within the model range
equals the manifold derivative along the local frame at the corresponding source point. -/
theorem _root_.Module.Basis.fderivWithin_comp_extChartAt_symm_apply (b : Basis ι 𝕜 E)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] (x₀ : M)
    {z : E} (hz : z ∈ (extChartAt I x₀).target) (g : M → F) (i : ι) :
    fderivWithin 𝕜 (g ∘ (extChartAt I x₀).symm) (range I) z (b i) =
      mvfderiv I g ((extChartAt I x₀).symm z)
        ((trivializationAt E (TangentSpace I) x₀).localFrame b i ((extChartAt I x₀).symm z)) := by
  have hx := extChartAt_symm_mem_chart_source hz
  rw [b.mvfderiv_localFrame_trivializationAt_eq_fderivWithin x₀ hx g i,
    (extChartAt I x₀).right_inv hz]

end Frame

variable [CompleteSpace E] [IsManifold I (minSmoothness 𝕜 2) M]

/-- Two vector fields which agree on the chart source at `x₀` with the pullbacks of constant
model-space vector fields commute on that source. -/
private theorem mlieBracket_eq_zero_of_eqOn_mpullbackWithin (x₀ : M)
    (hx : x ∈ (extChartAt I x₀).source) {X Y : Π y : M, TangentSpace I y} (v w : E)
    (hX : EqOn X (mpullbackWithin I 𝓘(𝕜, E) (extChartAt I x₀)
      (fun _ ↦ v : Π z : E, TangentSpace 𝓘(𝕜, E) z) (extChartAt I x₀).source)
      (extChartAt I x₀).source)
    (hY : EqOn Y (mpullbackWithin I 𝓘(𝕜, E) (extChartAt I x₀)
      (fun _ ↦ w : Π z : E, TangentSpace 𝓘(𝕜, E) z) (extChartAt I x₀).source)
      (extChartAt I x₀).source) :
    mlieBracket I X Y x = 0 := by
  have hsopen : IsOpen (extChartAt I x₀).source := isOpen_extChartAt_source x₀
  -- Naturality of the manifold Lie bracket under the pullback along the chart at `x₀`.
  have key := mpullbackWithin_mlieBracketWithin (I := I) (I' := 𝓘(𝕜, E))
    (f := (extChartAt I x₀ : M → E))
    (V := (fun _ ↦ v : Π z : E, TangentSpace 𝓘(𝕜, E) z))
    (W := (fun _ ↦ w : Π z : E, TangentSpace 𝓘(𝕜, E) z))
    (s := (extChartAt I x₀).source) (t := univ) (x₀ := x) (n := minSmoothness 𝕜 2)
    (hV := ((contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt (n := 1)).2
      contDiffWithinAt_const).mdifferentiableWithinAt one_ne_zero)
    (hW := ((contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt (n := 1)).2
      contDiffWithinAt_const).mdifferentiableWithinAt one_ne_zero)
    (hu := hsopen.uniqueMDiffOn)
    (hf := (contMDiffAt_extChartAt' (by simpa using hx)).contMDiffWithinAt)
    (hx₀ := hx) (hn := le_rfl) (hst := by simp)
    (h'x₀ := by rw [hsopen.interior_eq]; exact subset_closure hx)
  -- Constant vector fields on the model space commute.
  have hconst : mlieBracketWithin 𝓘(𝕜, E)
      (fun _ ↦ v : Π z : E, TangentSpace 𝓘(𝕜, E) z)
      (fun _ ↦ w : Π z : E, TangentSpace 𝓘(𝕜, E) z) univ =
      (0 : Π z : E, TangentSpace 𝓘(𝕜, E) z) := by
    refine (mlieBracketWithin_univ (I := 𝓘(𝕜, E))
      (V := (fun _ ↦ v : Π z : E, TangentSpace 𝓘(𝕜, E) z))
      (W := (fun _ ↦ w : Π z : E, TangentSpace 𝓘(𝕜, E) z))).trans ?_
    funext z
    exact mlieBracket_const_model_space (𝕜 := 𝕜) (F := E) v w z
  rw [hconst] at key
  -- As above, the pullback of the zero field is reached definitionally rather than by rewriting.
  have hpull : mpullbackWithin I 𝓘(𝕜, E) (extChartAt I x₀)
      (0 : Π z : E, TangentSpace 𝓘(𝕜, E) z) (extChartAt I x₀).source x =
      (mfderiv[(extChartAt I x₀).source] (extChartAt I x₀) x).inverse 0 := rfl
  rw [hpull, map_zero] at key
  rw [← mlieBracketWithin_of_isOpen (I := I) hsopen hx, mlieBracketWithin_congr' hX hY hx]
  exact key.symm

/-- **Vector fields with constant coordinates commute.**  Two vector fields whose coordinates in
the canonical tangent-bundle trivialization at `x₀` are constant have vanishing Lie bracket on the
source of the chart at `x₀`. -/
theorem mlieBracket_symm_trivializationAt (x₀ : M) (hx : x ∈ (extChartAt I x₀).source)
    (v w : E) :
    mlieBracket I (fun y ↦ (trivializationAt E (TangentSpace I) x₀).symm y v)
      (fun y ↦ (trivializationAt E (TangentSpace I) x₀).symm y w) x = 0 :=
  mlieBracket_eq_zero_of_eqOn_mpullbackWithin x₀ hx v w
    (eqOn_symm_trivializationAt_mpullbackWithin x₀ v)
    (eqOn_symm_trivializationAt_mpullbackWithin x₀ w)

/-- **Extensions of tangent vectors commute at their base point.** The extensions
`FiberBundle.extend E v` and `FiberBundle.extend E w` of two tangent vectors at `x`, the vector
fields with constant coordinates `v` and `w` in the chart at `x`, have vanishing Lie bracket at
`x`. -/
theorem mlieBracket_extend_extend_self (v w : TangentSpace I x) :
    mlieBracket I (FiberBundle.extend E v : Π y : M, TangentSpace I y)
      (FiberBundle.extend E w : Π y : M, TangentSpace I y) x = 0 := by
  rw [extend_eq_trivializationAt_symm v, extend_eq_trivializationAt_symm w]
  exact mlieBracket_symm_trivializationAt (I := I) x (mem_extChartAt_source x) v w

/-- **The coordinate frame of a chart commutes.**  The local frame that a basis of the model space
induces through the canonical tangent-bundle trivialization at `x₀` has vanishing Lie brackets on
the source of the chart at `x₀`. -/
theorem mlieBracket_localFrame_trivializationAt (b : Basis ι 𝕜 E) (x₀ : M)
    (hx : x ∈ (extChartAt I x₀).source) (i j : ι) :
    mlieBracket I ((trivializationAt E (TangentSpace I) x₀).localFrame b i)
      ((trivializationAt E (TangentSpace I) x₀).localFrame b j) x = 0 :=
  mlieBracket_eq_zero_of_eqOn_mpullbackWithin x₀ hx (b i) (b j)
    (eqOn_localFrame_trivializationAt_mpullbackWithin b x₀ i)
    (eqOn_localFrame_trivializationAt_mpullbackWithin b x₀ j)

/-! ### Global coordinate frames near a point -/

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **A frame and its dual coframe near a point.** Near every point `x` there are globally smooth
functions `u j` and vector fields `X j`, indexed by a basis of the model space, whose
differentials and values at every nearby point `y` are dual bases of `T_y*M` and `T_yM`: every
covector `ξ` at `y` is `∑ j, ξ (X j y) du_j(y)`. They are the coordinate functions and the
coordinate frame of the chart at `x`, cut off away from `x`. -/
theorem exists_eventually_sum_smul_mvfderiv_eq (x : M) :
    ∃ (u : Fin (Module.finrank ℝ E) → C^∞⟮I, M; ℝ⟯)
      (X : Fin (Module.finrank ℝ E) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
      ∀ᶠ y in 𝓝 x, ∀ ξ : TangentSpace I y →L[ℝ] ℝ, ∑ j, ξ (X j y) • mvfderiv I (u j) y = ξ := by
  obtain ⟨F, hF⟩ := exists_contMDiffMap_eventuallyEq_extChartAt (I := I) x
  let b := Module.finBasis ℝ E
  let φ (j : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord j)
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  have he : e.baseSet = (extChartAt I x).source := by
    rw [extChartAt_source, TangentBundle.trivializationAt_baseSet]
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  obtain ⟨X, hXs, hXe⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b le_rfl hx
  refine ⟨fun j ↦ ⟨fun y ↦ φ j (F y), (φ j).contMDiff.comp F.contMDiff⟩,
    fun j ↦ ⟨X j, hXs j⟩, ?_⟩
  filter_upwards [hF.eventuallyEq_nhds, e.open_baseSet.mem_nhds hx, hXe]
    with y hFy hy hXy ξ
  set B := e.basisAt b hy
  have hX (l : Fin (Module.finrank ℝ E)) : X l y = B l := by
    rw [hXy l, e.localFrame_apply_of_mem_baseSet b hy]
  have hFd : MDiffAt F y := F.contMDiff.mdifferentiable (by simp) y
  -- The cut-off coordinate functions and coordinate frame are dual near `x`.
  have hdual (j l : Fin (Module.finrank ℝ E)) :
      mvfderiv I (fun z ↦ φ j (F z)) y (B l) = if l = j then 1 else 0 := by
    rw [show (fun z ↦ φ j (F z)) = φ j ∘ F from rfl, (φ j).mvfderiv_comp_apply hFd,
      hFy.mvfderiv_eq, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      NormedSpace.fromTangentSpace_apply, ← e.localFrame_apply_of_mem_baseSet b hy,
      mfderiv_extChartAt_localFrame_trivializationAt b x (he ▸ hy) l]
    simp [φ, b.coord_apply, Finsupp.single_apply, eq_comm]
  refine ContinuousLinearMap.coe_injective (B.ext fun l ↦ ?_)
  simp only [ContinuousLinearMap.toLinearMap_sum, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, ContMDiffMap.coeFn_mk,
    ContMDiffSection.coeFn_mk, hX, hdual, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

end Real

end TauCeti.Manifold
