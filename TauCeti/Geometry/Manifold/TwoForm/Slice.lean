/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TwoForm.Basic
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# A two-form on the slices of a family of maps

Let `F : S × T → X` be a `C^n` map, `n ≥ 1`, read as the family of its slices `F(·, w) : S → X`
indexed by `w ∈ T`. For a smooth two-form `Ω` on `X` and two fixed tangent vectors `ξ, ξ'` at a
point `z` of `S`, the value of `Ω` on the images of `ξ` and `ξ'` under the differentials of the
slices at `z` is a continuous function of `w`
(`TauCeti.SmoothTwoForm.continuous_eval₂_mfderiv_slice`): the tangent maps of the slices form a
continuous family, and evaluating a smooth two-form on two continuous tangent fields is continuous.

## Main results

* `TauCeti.SmoothTwoForm.continuous_eval₂_mfderiv_slice`: the value of a two-form on the images of
  two fixed vectors under the differentials of the slices of a `C¹` map is continuous in the slice
  parameter.
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {ES HS S : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {KS : ModelWithCorners ℝ ES HS} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold KS 1 S]
  {ET HT T : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
  {KT : ModelWithCorners ℝ ET HT} [TopologicalSpace T] [ChartedSpace HT T]

/-- **A two-form on the slices of a family.** For a `C^n` map `F : S × T → X` with `n ≥ 1`, the
value of `Ω` on the images of two fixed vectors `ξ, ξ' ∈ T_z S` under the differentials of the
slices `F (·, w)` is continuous in `w`. -/
theorem continuous_eval₂_mfderiv_slice (Ω : SmoothTwoForm I X) {n : WithTop ℕ∞}
    [IsManifold KT n T] {F : S × T → X} (hF : ContMDiff (KS.prod KT) I n F) (hn : 1 ≤ n) (z : S)
    (ξ ξ' : TangentSpace KS z) :
    Continuous fun w ↦ Ω.eval₂ (F (z, w)) (mfderiv KS I (fun z ↦ F (z, w)) z ξ)
      (mfderiv KS I (fun z ↦ F (z, w)) z ξ') := by
  have hfam : ContMDiff (KT.prod KS) I n (Function.uncurry fun w z ↦ F (z, w)) :=
    hF.comp (contMDiff_snd.prodMk contMDiff_fst)
  -- The tangent vectors `d(F(·, w)) ζ` form a continuous tangent field along `w ↦ F (z, w)`.
  have ht (ζ : TangentSpace KS z) : ContMDiff KT I.tangent 0 fun w ↦
      TotalSpace.mk' E (F (z, w)) (mfderiv KS I (fun z ↦ F (z, w)) z ζ) :=
    (hfam.contMDiff_tangentMap_family (n := 0) (by simpa using hn)).comp
      (contMDiff_id.prodMk (contMDiff_const (c := (⟨z, ζ⟩ : TangentBundle KS S))))
  exact continuous_iff_continuousAt.2 fun w ↦
    (Bundle.Trivial.contMDiffAt_mk_iff.1
      (SmoothBundleForm.contMDiffAt_eval₂ Ω (ht ξ w) (ht ξ' w))).2.continuousAt

end TauCeti.SmoothTwoForm
