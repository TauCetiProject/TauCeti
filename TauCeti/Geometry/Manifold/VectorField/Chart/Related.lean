/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Related vector fields in charts

Let `f : N → M` be a `C¹` map between boundaryless manifolds, and let `V` and `V'` be vector fields
on `N` and `M` which are *`f`-related* near a point `z`: `df_w (V w) = V' (f w)` for `w` near `z`.
Read in the charts at `z` and at `f z`, the two fields are then related by the coordinate
expression `g` of `f`: `V' (g u) = Dg(u) (V u)` for `u` near the chart image of `z`.
If `V` vanishes at `z`, then `df_z` intertwines the linearizations of the two fields:

`DV' (f z) ∘ df_z = df_z ∘ DV (z)`.

The linearization is `TauCeti.vectorFieldChartDerivative`, the derivative of the field read in the
preferred chart. The derivative of `f` is not assumed to be invertible, and `f` is only `C¹`: at a
zero of `V` the term with the second derivative of `f` disappears. For a local diffeomorphism the
two linearizations are conjugate, so that their eigenvalues agree.

## Main results

* `TauCeti.eventually_mpullback_extChartAt_symm_eq_fderiv`: in charts, `f`-related vector fields are
  related by the coordinate expression of `f`.
* `TauCeti.vectorFieldChartDerivative_mfderiv_apply_of_eventually_related`: the derivative of `f`
  intertwines the linearizations of `f`-related vector fields at a zero.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 8
  (`F`-related vector fields).
-/

public section

open Filter Set VectorField
open scoped Manifold Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

/-- **Related vector fields in charts.** Let `f : N → M` be `C¹` at `z`, and let `V` and `V'` be
vector fields which are `f`-related near `z`. Then the coordinate fields of `V` and `V'`, in the
charts at `z` and at `f z`, are related near the chart image of `z` by the coordinate expression
`g` of `f`: `V' (g u) = Dg(u) (V u)`. -/
theorem eventually_mpullback_extChartAt_symm_eq_fderiv {f : N → M}
    {V : (z : N) → TangentSpace J z} {V' : (x : M) → TangentSpace I x} {z : N}
    (hf : ContMDiffAt J I 1 f z) (hVV' : ∀ᶠ w in 𝓝 z, mfderiv J I f w (V w) = V' (f w)) :
    ∀ᶠ u in 𝓝 (extChartAt J z z), mpullback 𝓘(𝕜, E) I (extChartAt I (f z)).symm V'
        ((extChartAt I (f z) ∘ f ∘ (extChartAt J z).symm) u) =
      fderiv 𝕜 (extChartAt I (f z) ∘ f ∘ (extChartAt J z).symm) u
        (mpullback 𝓘(𝕜, E') J (extChartAt J z).symm V u) := by
  have hg : ContDiffAt 𝕜 1 (extChartAt I (f z) ∘ f ∘ (extChartAt J z).symm) (extChartAt J z z) :=
    hf.contDiffAt_writtenInExtChartAt
  set φ := extChartAt J z with hφ
  set χ := extChartAt I (f z)
  have hsymm : Tendsto φ.symm (𝓝 (φ z)) (𝓝 z) := by
    have := (continuousAt_extChartAt_symm (I := J) z).tendsto
    rwa [← hφ, extChartAt_to_inv z] at this
  filter_upwards [extChartAt_target_mem_nhds (I := J) z, hsymm.eventually hVV',
    hsymm.eventually (extChartAt_source_mem_nhds (I := J) z),
    hsymm.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf),
    hsymm.eventually (hf.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := I) (f z))),
    hg.eventually (by simp)] with u hut hrel hus hfu hfus hgu
  have huw : φ (φ.symm u) = u := φ.right_inv hut
  have hχd : MDifferentiableAt I 𝓘(𝕜, E) χ (f (φ.symm u)) :=
    mdifferentiableAt_extChartAt (by simpa [χ] using hfus)
  have hcomp := mfderiv_comp_apply (φ.symm u) hχd (hfu.mdifferentiableAt one_ne_zero)
    (V (φ.symm u))
  have hcomp' := mfderiv_eq_fderiv_comp_mfderiv_extChartAt (I := J) (f := χ ∘ f) hus
    (by rw [← hφ, huw, Function.comp_assoc]; exact hgu.differentiableAt one_ne_zero)
  have h₁ : mpullback 𝓘(𝕜, E) I χ.symm V' ((χ ∘ f ∘ φ.symm) u) =
      mfderiv I 𝓘(𝕜, E) χ (f (φ.symm u)) (V' (f (φ.symm u))) :=
    mpullback_extChartAt_symm_apply_eq_mfderiv V' hfus (by simp [I.range_eq_univ])
  have h₂ : mpullback 𝓘(𝕜, E') J φ.symm V u = mfderiv J 𝓘(𝕜, E') φ (φ.symm u) (V (φ.symm u)) := by
    conv_lhs => rw [← huw]
    exact mpullback_extChartAt_symm_apply_eq_mfderiv V hus (by simp [J.range_eq_univ])
  rw [← hφ, huw] at hcomp'
  rw [h₁, h₂, ← hrel, ← hcomp, hcomp']
  -- The left side is the composite `Dg(u) ∘ dφ` evaluated at `V (φ⁻¹ u)`. Here `dφ` takes values in
  -- the tangent space of `E'` at `φ (φ⁻¹ u)`, which is `E'` only by definition, so
  -- `ContinuousLinearMap.comp_apply` does not rewrite; evaluating the composite is definitional.
  rfl

/-- **The linearizations of related vector fields at a zero are intertwined.** Let `f : N → M` be
`C¹` at `z`, let `V` and `V'` be vector fields, differentiable at `z` and at `f z`, which are
`f`-related near `z`, and let `V z = 0`. Then the derivative of `f` at `z` intertwines the
linearization of `V` at `z` with that of `V'` at `f z`. -/
theorem vectorFieldChartDerivative_mfderiv_apply_of_eventually_related {f : N → M}
    {V : (z : N) → TangentSpace J z} {V' : (x : M) → TangentSpace I x} {z : N}
    (hf : ContMDiffAt J I 1 f z)
    (hV : MDifferentiableAt J J.tangent (fun w ↦ (V w : TangentBundle J N)) z)
    (hV' : MDifferentiableAt I I.tangent (fun x ↦ (V' x : TangentBundle I M)) (f z))
    (hV₀ : V z = 0) (hVV' : ∀ᶠ w in 𝓝 z, mfderiv J I f w (V w) = V' (f w)) (v : E') :
    vectorFieldChartDerivative I V' (f z) (mfderiv J I f z v) =
      mfderiv J I f z (vectorFieldChartDerivative J V z v) := by
  -- Read `f` and the two fields in the charts at `z` and `f z`.
  set φ := extChartAt J z
  set χ := extChartAt I (f z)
  set g : E' → E := χ ∘ f ∘ φ.symm with hg
  set U : E' → E' := mpullback 𝓘(𝕜, E') J φ.symm V
  set U' : E → E := mpullback 𝓘(𝕜, E) I χ.symm V'
  have hφz : φ.symm (φ z) = z := extChartAt_to_inv z
  have hgz : g (φ z) = χ (f z) := by simp only [hg, Function.comp_apply, hφz]
  have hgC : ContDiffAt 𝕜 1 g (φ z) := hf.contDiffAt_writtenInExtChartAt
  have hDf : mfderiv J I f z = fderiv 𝕜 g (φ z) :=
    (hf.mdifferentiableAt one_ne_zero).mfderiv_eq_fderiv_extChartAt_conj rfl
  have hU : HasFDerivAt U (fderiv 𝕜 U (φ z)) (φ z) :=
    hasFDerivAt_mpullback_extChartAt_symm_of_coe_eq hV (vectorFieldChartDerivative_def V z).symm
  have hU' : HasFDerivAt U' (fderiv 𝕜 U' (χ (f z))) (g (φ z)) := hgz ▸
    hasFDerivAt_mpullback_extChartAt_symm_of_coe_eq hV'
      (vectorFieldChartDerivative_def V' (f z)).symm
  have hU₀ : U (φ z) = 0 :=
    mpullback_extChartAt_symm_apply_eq_zero (mem_extChartAt_source z) hV₀
  -- In these charts the fields are related by `g`.
  have hrel : ∀ᶠ u in 𝓝 (φ z), U' (g u) = fderiv 𝕜 g u (U u) :=
    eventually_mpullback_extChartAt_symm_eq_fderiv hf hVV'
  -- Differentiate this relation at a zero of `U`.
  have h₁ := (HasFDerivWithinAt.clm_apply_of_eq_zero
    (hgC.fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
    hU.hasFDerivWithinAt hU₀).hasFDerivAt univ_mem
  have h₂ := (hU'.comp (φ z) (hgC.differentiableAt one_ne_zero).hasFDerivAt).congr_of_eventuallyEq
    (hrel.mono fun _ h ↦ h.symm)
  have key := DFunLike.congr_fun (h₂.unique h₁) v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at key
  rw [vectorFieldChartDerivative_def, vectorFieldChartDerivative_def, hDf]
  -- The goal is `key` with `U` and `U'` unfolded. Its vectors are typed in the tangent spaces at
  -- `z` and `f z`, which are `E'` and `E` only by definition, so `simpa` does not identify the two.
  exact key

end TauCeti
