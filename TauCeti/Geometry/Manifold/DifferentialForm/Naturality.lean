/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Chart
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart

/-!
# Naturality of the manifold exterior derivative

Pullback by a twice continuously differentiable map commutes with the exterior derivative of a
continuously differentiable fixed-coefficient form. The pointwise and on-set forms expose the
local hypotheses needed by later constructions, while the global theorem is the cochain-map law
used by de Rham cohomology; in particular pullback preserves closed forms
(`TauCeti.IsSmoothForm.mextDeriv_mpullback_eq_zero`).
If a map pulls a one-form `θ` back to the differential `dp` of a function, it pulls `-θ` back to
`d(-p)` (`TauCeti.mpullback_neg_eq_mextDeriv_ofFunction_neg`), as when the primitive of a
symplectic form `σ = -dθ` is taken to be `-θ`.

For a map from a subset `s` of a normed space, such as a cylinder `s ×ˢ Icc 0 1` or a simplex,
the within-set pullback commutes with the flat exterior derivative within `s`
(`TauCeti.extDerivWithin_mpullbackWithin`). This is how flat constructions on non-open parameter
domains are compared with the manifold exterior derivative.

Pullback along a continuously differentiable map keeps a zero first jet zero: if a form vanishes
at the image of a point, with zero chart first jet there, then so does its pullback
(`TauCeti.hasFDerivWithinAt_inChartAt_mpullback_of_apply_eq_zero`). This is how primitives
vanishing to first order along a submanifold, such as the tube primitives used by the relative
Moser theorem, are transported along diffeomorphisms.

On an open subset `U`, if the differential of `f` at `y ∈ U` carries the exterior derivative of
a one-form `β` on vectors of `ker α_y` to `c` times that of `α`, then so does the pullback of `β`
along the restriction of `f` to `U`, compared with the restriction of `α`
(`TauCeti.SmoothForm.mextDeriv_mpullback_comp_subtypeVal_apply_two_eq_mul`).

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Proposition 14.26.
* Mathlib's `extDerivWithin_pullback`.
-/

public section

noncomputable section

open Set Filter Bundle
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M E' H' M' F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- At a point where `f` and `g` are differentiable, pullback by `f` of the exterior derivative
of `g` is the exterior derivative of the composite. -/
theorem mpullback_mextDeriv_ofFunction_apply {f : M → M'} {x : M} (hf : MDifferentiableAt I I' f x)
    {g : M' → F} (hg : MDifferentiableAt I' 𝓘(ℝ, F) g (f x)) :
    mpullback I I' f (mextDeriv (RoughForm.ofFunction I' g)) x =
      mextDeriv (RoughForm.ofFunction I (g ∘ f)) x := by
  ext v
  simp only [mpullback_apply, mextDeriv_ofFunction,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]
  rw [mfderiv_comp x hg hf]
  -- `NormedSpace.fromTangentSpace` is the identity of `F`
  rfl

/-- Pullback by a differentiable map of the exterior derivative of a differentiable function is
the exterior derivative of the composite. -/
theorem mpullback_mextDeriv_ofFunction {f : M → M'} (hf : MDifferentiable I I' f) {g : M' → F}
    (hg : MDifferentiable I' 𝓘(ℝ, F) g) :
    mpullback I I' f (mextDeriv (RoughForm.ofFunction I' g)) =
      mextDeriv (RoughForm.ofFunction I (g ∘ f)) := by
  ext x : 1
  exact mpullback_mextDeriv_ofFunction_apply (hf x) (hg _)

/-- If a map pulls a one-form `θ` back to the differential `dp` of a function, it pulls `-θ` back
to `d(-p)`: pullback is linear, and `d(-p) = -dp`. -/
theorem mpullback_neg_eq_mextDeriv_ofFunction_neg {θ : RoughForm I' M' F 1} {f : M → M'}
    {p : M → F} (h : mpullback I I' f θ = mextDeriv (RoughForm.ofFunction I p)) :
    mpullback I I' f (-θ) = mextDeriv (RoughForm.ofFunction I fun x ↦ -p x) := by
  rw [map_neg, h, ← mextDeriv_neg, ← RoughForm.ofFunction_neg, Pi.neg_def]

/-- The pullback of the coordinate one-form `dz` of the real line along a real function `h` is
the differential `dh`. -/
theorem SmoothForm.mpullback_realLineCoordForm (h : M → ℝ) :
    TauCeti.mpullback I 𝓘(ℝ) h realLineCoordForm.val = mextDeriv (RoughForm.ofFunction I h) := by
  ext x v
  rw [TauCeti.mpullback_apply, realLineCoordForm_apply, mextDeriv_ofFunction,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]

variable [IsManifold I 2 M] [IsManifold I' 2 M']

private theorem inChartAt_mpullback_eventuallyEq {f : M → M'} (x : M)
    (hf : ContMDiffAt I I' 1 f x) (φ : RoughForm I' M' F k) :
    (mpullback I I' f φ).inChartAt x =ᶠ[𝓝[range I] extChartAt I x x]
      fun z ↦ (φ.inChartAt (f x) (writtenInExtChartAt I I' x f z)).compContinuousLinearMap
        (fderivWithin ℝ (writtenInExtChartAt I I' x f) (range I) z) := by
  have hsrc : ∀ᶠ y in 𝓝 x, f y ∈ (extChartAt I' (f x)).source :=
    hf.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I') (f x))
  have h := hsrc.and ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hf)
  rw [← map_extChartAt_symm_nhdsWithin_range (I := I) x] at h
  filter_upwards [extChartAt_target_mem_nhdsWithin x, h] with z hz hz'
  exact RoughForm.inChartAt_mpullback_eq_compContinuousLinearMap φ x (f x) hz
    (hz'.2.mdifferentiableAt (by norm_num)) hz'.1

/-- **Pullback preserves zero first jets.** Let `f` be `C¹` at `x`, and let `φ` vanish at `f x`
with coordinate expression in the chart at `f x` of zero derivative, within the model range, at
the chart point of `f x`. Then the coordinate expression of `f^* φ` in the chart at `x` has zero
derivative within the model range at the chart point of `x`. Vanishing of `φ` at `f x` is needed:
for a `C²` map `f`, the derivative of the coordinate expression of `f^* φ` also involves `φ (f x)`
composed with the second derivative of `f` in charts. -/
theorem hasFDerivWithinAt_inChartAt_mpullback_of_apply_eq_zero {f : M → M'} {x : M}
    (hf : ContMDiffAt I I' 1 f x) {φ : RoughForm I' M' F k} (hφx : φ (f x) = 0)
    (hφ : HasFDerivWithinAt (φ.inChartAt (f x)) (0 : E' →L[ℝ] E' [⋀^Fin k]→L[ℝ] F) (range I')
      (extChartAt I' (f x) (f x))) :
    HasFDerivWithinAt ((mpullback I I' f φ).inChartAt x) (0 : E →L[ℝ] E [⋀^Fin k]→L[ℝ] F)
      (range I) (extChartAt I x x) := by
  set z₀ := extChartAt I x x
  set g := writtenInExtChartAt I I' x f
  set A := φ.inChartAt (f x)
  have hz₀ : z₀ ∈ range I := extChartAt_target_subset_range x (mem_extChartAt_target x)
  have hgz₀ : g z₀ = extChartAt I' (f x) (f x) := by
    simp only [g, z₀, writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv]
  have hA₀ : A (g z₀) = 0 := by
    rw [hgz₀]
    exact (RoughForm.inChartAt_extChartAt_self φ (f x)).trans hφx
  have hg : ContDiffWithinAt ℝ 1 g (range I) z₀ := (contMDiffAt_iff.mp hf).2
  -- `g` maps the model range near `z₀` into the model range, continuously.
  have htend : Tendsto g (𝓝[range I] z₀) (𝓝[range I'] (g z₀)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hg.continuousWithinAt, ?_⟩
    have hfc : ContinuousAt f ((extChartAt I x).symm z₀) := by
      simpa only [z₀, extChartAt_to_inv] using hf.continuousAt
    filter_upwards [(hfc.comp_continuousWithinAt (mdifferentiableWithinAt_extChartAt_symm
      (mem_extChartAt_target x)).continuousWithinAt).preimage_mem_nhdsWithin
      (by simpa only [z₀, Function.comp_apply, extChartAt_to_inv] using
        extChartAt_source_mem_nhds (I := I') (f x))] with z hz
    exact extChartAt_target_subset_range (I := I') (f x) ((extChartAt I' (f x)).map_source hz)
  -- `A ∘ g = o(z - z₀)`, since `A` vanishes to first order at `g z₀` and `g` is Lipschitz there.
  have hAo : (fun z ↦ A (g z)) =o[𝓝[range I] z₀] (fun z ↦ z - z₀) := by
    have h := hφ.isLittleO
    rw [← hgz₀] at h
    simp only [hA₀, sub_zero, zero_apply] at h
    exact (h.comp_tendsto htend).trans_isBigO
      (hg.differentiableWithinAt (by norm_num)).isBigO_sub
  -- The derivatives `Dg(z)` stay bounded near `z₀`.
  have hDg : ContinuousWithinAt (fderivWithin ℝ g (range I)) (range I) z₀ :=
    (hg.fderivWithin_right (m := 0) I.uniqueDiffOn (by norm_num) hz₀).continuousWithinAt
  have hbig : (fun z ↦ (A (g z)).compContinuousLinearMap (fderivWithin ℝ g (range I) z))
      =O[𝓝[range I] z₀] (fun z ↦ A (g z)) := by
    refine Asymptotics.IsBigO.of_bound ((‖fderivWithin ℝ g (range I) z₀‖ + 1) ^ k) ?_
    filter_upwards [hDg.norm.eventually (gt_mem_nhds (lt_add_one _))] with z hz
    calc ‖(A (g z)).compContinuousLinearMap (fderivWithin ℝ g (range I) z)‖
        ≤ ‖A (g z)‖ * ‖fderivWithin ℝ g (range I) z‖ ^ Fintype.card (Fin k) :=
          ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _
      _ ≤ ‖A (g z)‖ * (‖fderivWithin ℝ g (range I) z₀‖ + 1) ^ k := by
          rw [Fintype.card_fin]
          gcongr
      _ = _ := mul_comm _ _
  have hpull := inChartAt_mpullback_eventuallyEq x hf φ
  have hval : (mpullback I I' f φ).inChartAt x z₀ = 0 :=
    (RoughForm.inChartAt_extChartAt_self _ x).trans (mpullback_apply_eq_zero hφx)
  refine HasFDerivWithinAt.of_isLittleO ?_
  simp only [hval, sub_zero, zero_apply]
  exact (hpull.trans_isBigO hbig).trans_isLittleO hAo

/-- At a point, pullback commutes with the exterior derivative. -/
theorem mpullback_mextDeriv_at {f : M → M'} (hf : ContMDiffAt I I' 2 f x)
    {φ : RoughForm I' M' F k}
    (hφ : ContMDiffAt I' (I'.prod 𝓘(ℝ, E' [⋀^Fin k]→L[ℝ] F)) 1
      (fun y ↦ TotalSpace.mk' (E' [⋀^Fin k]→L[ℝ] F) y (φ y)) (f x)) :
    mpullback I I' f (mextDeriv φ) x = mextDeriv (mpullback I I' f φ) x := by
  let e := extChartAt I x
  let e' := extChartAt I' (f x)
  let z := e x
  let g := writtenInExtChartAt I I' x f
  have hex : e.symm z = x := by
    simpa only [e, z] using extChartAt_to_inv (I := I) x
  have hz : z ∈ e.target := by
    simpa only [e, z] using mem_extChartAt_target (I := I) x
  have hzrange : z ∈ range I := extChartAt_target_subset_range x hz
  have hgz : g z = e' (f x) := by
    simp only [g, z, e, e', writtenInExtChartAt, Function.comp_apply,
      extChartAt_to_inv]
  have hφcoord : DifferentiableWithinAt ℝ (φ.inChartAt (f x)) (range I') (e' (f x)) := by
    have h := φ.contDiffWithinAt_range_inChartAt_of_contMDiffAt hφ
    simpa only [e'] using h.differentiableWithinAt (by norm_num)
  have hg : ContDiffWithinAt ℝ 2 g (range I) z := by
    simpa only [g, z, e, writtenInExtChartAt] using (contMDiffAt_iff.mp hf).2
  have htarget : (f ∘ e.symm) ⁻¹' e'.source ∈ 𝓝[range I] z := by
    have hfc : ContinuousAt f (e.symm z) := by
      simpa only [hex] using hf.continuousAt
    apply (hfc.comp_continuousWithinAt
      (mdifferentiableWithinAt_extChartAt_symm hz).continuousWithinAt).preimage_mem_nhdsWithin
    simpa only [Function.comp_apply, hex] using
      extChartAt_source_mem_nhds (I := I') (f x)
  have hmaps : g ⁻¹' range I' ∈ 𝓝[range I] z := by
    apply mem_of_superset htarget
    intro w hw
    exact extChartAt_target_subset_range (I := I') (f x) (e'.map_source hw)
  have hflat := extDerivWithin_pullback_of_preimage_mem_nhdsWithin
    (f := g) (s := range I) (t := range I') (x := z)
    (hgz.symm ▸ hφcoord) hg (by norm_num) I.uniqueDiffOn
    (I.range_subset_closure_interior hzrange) hzrange hmaps
  rw [hgz] at hflat
  have hpull := inChartAt_mpullback_eventuallyEq x (hf.of_le one_le_two) φ
  have hpullderiv := hpull.extDerivWithin_eq (hpull.self_of_nhdsWithin hzrange)
  apply ContinuousAlternatingMap.ext
  intro v
  rw [mpullback_apply, mextDeriv_def, mextDeriv_def]
  rw [(hf.mdifferentiableAt (by norm_num)).mfderiv_abuse]
  rw [hpullderiv, hflat]
  rfl

/-- On a set, pullback commutes pointwise with the exterior derivative. -/
theorem mpullback_mextDeriv_on {f : M → M'} {s : Set M}
    (hf : ∀ x ∈ s, ContMDiffAt I I' 2 f x) {φ : RoughForm I' M' F k}
    (hφ : ∀ x ∈ s, ContMDiffAt I' (I'.prod 𝓘(ℝ, E' [⋀^Fin k]→L[ℝ] F)) 1
      (fun y ↦ TotalSpace.mk' (E' [⋀^Fin k]→L[ℝ] F) y (φ y)) (f x)) :
    ∀ x ∈ s, mpullback I I' f (mextDeriv φ) x =
      mextDeriv (mpullback I I' f φ) x := by
  intro x hx
  exact mpullback_mextDeriv_at (hf x hx) (hφ x hx)

/-- Pullback by a `C²` map commutes with the exterior derivative of a `C¹` form. -/
theorem mpullback_mextDeriv {f : M → M'} (hf : ContMDiff I I' 2 f)
    {φ : RoughForm I' M' F k}
    (hφ : IsSmoothBundleForm (I := I') (F := F) (V := Trivial M' F) 1 φ) :
    mpullback I I' f (mextDeriv φ) = mextDeriv (mpullback I I' f φ) := by
  funext x
  exact mpullback_mextDeriv_at hf.contMDiffAt
    ((isSmoothBundleForm_def 1 φ).mp hφ).contMDiffAt

/-- The pullback of a closed `C¹` form along a `C²` map is closed. -/
theorem IsSmoothForm.mextDeriv_mpullback_eq_zero {θ : RoughForm I' M' F k}
    (hθ : IsSmoothForm I' 1 θ) (hclosed : mextDeriv θ = 0) {f : M → M'} (hf : ContMDiff I I' 2 f) :
    mextDeriv (TauCeti.mpullback I I' f θ) = 0 := by
  rw [← mpullback_mextDeriv hf ((isSmoothBundleForm_def 1 θ).mpr hθ.contMDiff), hclosed,
    map_zero]

section ModelSource

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']

/-- Pullback within a subset `s` of a normed space, along a map that is `C²` within `s`, commutes
with exterior differentiation: the flat exterior derivative within `s` of the pulled-back form is
the pullback of the manifold exterior derivative. The set `s` has unique derivatives and the point
lies in the closure of its interior, as for `extDerivWithin_pullback`; it need not be open. -/
theorem extDerivWithin_mpullbackWithin {f : E'' → M} {s : Set E''} {z : E''}
    (hf : ContMDiffWithinAt 𝓘(ℝ, E'') I 2 f s z) (hs : UniqueDiffOn ℝ s)
    (hzc : z ∈ closure (interior s)) (hz : z ∈ s) {φ : RoughForm I M F k}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) (f z)) :
    extDerivWithin (mpullbackWithin 𝓘(ℝ, E'') I f s φ) s z =
      mpullbackWithin 𝓘(ℝ, E'') I f s (mextDeriv φ) z := by
  set e := extChartAt I (f z)
  have hfz : f z ∈ e.source := mem_extChartAt_source (f z)
  have hpre : f ⁻¹' e.source ∈ 𝓝[s] z :=
    hf.continuousWithinAt.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds' hfz)
  have hfs : ∀ᶠ w in 𝓝[s] z, ContMDiffWithinAt 𝓘(ℝ, E'') I 2 f s w :=
    nhdsWithin_mono _ (subset_insert z s)
      ((contMDiffWithinAt_iff_contMDiffWithinAt_nhdsWithin (by simp)).1 hf)
  -- Near `z`, the pullback is the flat pullback of the chart expression of `φ` at `f z`.
  have hloc : mpullbackWithin 𝓘(ℝ, E'') I f s φ =ᶠ[𝓝[s] z] fun w ↦
      (φ.inChartAt (f z) ((e ∘ f) w)).compContinuousLinearMap (fderivWithin ℝ (e ∘ f) s w) := by
    filter_upwards [hpre, hfs, self_mem_nhdsWithin] with w hw hfw hws
    exact RoughForm.mpullbackWithin_eq_compContinuousLinearMap φ (f z) hw
      (hfw.mdifferentiableWithinAt (by norm_num)) (hs w hws)
  have hg : ContDiffWithinAt ℝ 2 (e ∘ f) s z :=
    ((contMDiffAt_extChartAt (I := I) (n := 2) (x := f z)).comp_contMDiffWithinAt z hf)
      |>.contDiffWithinAt
  have hrange : (e ∘ f) ⁻¹' range I ∈ 𝓝[s] z := by
    filter_upwards [hpre] with a ha
    exact extChartAt_target_subset_range (f z) (e.map_source ha)
  have hφc : DifferentiableWithinAt ℝ (φ.inChartAt (f z)) (range I) ((e ∘ f) z) := by
    simpa only [Function.comp_apply, e] using
      φ.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt hφ
  rw [hloc.extDerivWithin_eq (hloc.self_of_nhdsWithin hz),
    extDerivWithin_pullback_of_preimage_mem_nhdsWithin hφc hg (by simp) hs hzc hz hrange,
    RoughForm.mpullbackWithin_eq_compContinuousLinearMap (mextDeriv φ) (f z) hfz
      (hf.mdifferentiableWithinAt (by norm_num)) (hs z hz)]
  simp only [Function.comp_apply, e, RoughForm.inChartAt_extChartAt_self, mextDeriv_def]

end ModelSource

namespace SmoothForm

/-- The bundled exterior derivative commutes with smooth pullback. -/
theorem mextDerivₗ_mpullback (f : M → M') (hf : ContMDiff I I' ∞ f) (k : ℕ)
    (φ : SmoothForm I' M' F k) :
    mextDerivₗ I k (mpullback f hf φ) =
      mpullback f hf (mextDerivₗ I' k φ) := by
  apply Subtype.ext
  rw [coe_mpullback, mextDerivₗ_apply, mextDerivₗ_apply]
  rw [coe_mpullback]
  have hφ : IsSmoothBundleForm (I := I') (F := F) (V := Trivial M' F) 1 φ.val :=
    (isSmoothBundleForm_def 1 φ.val).mpr (φ.contMDiff.of_le (by simp))
  exact (TauCeti.mpullback_mextDeriv (hf.of_le (by simp)) hφ).symm

/-- The exterior derivative of the smooth pullback of a one-form, evaluated on tangent vectors
`v` and `w`, is the exterior derivative of the form evaluated on their images under the
differential. -/
theorem mextDeriv_mpullback_apply_two (f : M → M') (hf : ContMDiff I I' ∞ f)
    (φ : SmoothForm I' M' F 1) (x : M) (v w : TangentSpace I x) :
    mextDeriv (mpullback f hf φ).val x ![v, w] =
      mextDeriv φ.val (f x) ![mfderiv I I' f x v, mfderiv I I' f x w] := by
  rw [coe_mpullback, ← mpullback_mextDeriv_at ((hf x).of_le (by simp))
    ((φ.contMDiff (f x)).of_le (by simp)), TauCeti.mpullback_apply]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- The exterior derivative of the pullback of a smooth form along a map `f` restricted to an open
subset `U` evaluates tangent vectors at `x ∈ U` through the differential of `f` itself. -/
theorem mextDeriv_mpullback_comp_subtypeVal_apply {U : TopologicalSpace.Opens M} {f : M → M'}
    (hf : ContMDiff I I' ∞ (f ∘ (Subtype.val : U → M))) (φ : SmoothForm I' M' F k) (x : U)
    (v : Fin (k + 1) → TangentSpace I x) :
    mextDeriv (mpullback _ hf φ).val x v =
      mextDeriv φ.val (f x) (fun i ↦ mfderiv I I' f x (v i)) := by
  rw [coe_mpullback, ← mpullback_mextDeriv_at ((hf x).of_le (by simp))
    ((φ.contMDiff (f x)).of_le (by simp)), TauCeti.mpullback_apply]
  exact congrArg (mextDeriv φ.val (f x))
    (funext fun i ↦ Manifold.mfderiv_comp_subtype_val_apply (v i))

/-- The exterior derivative of the pullback of a smooth one-form along a map `f` restricted to an
open subset `U` evaluates two tangent vectors at `x ∈ U` through the differential of `f` itself. -/
theorem mextDeriv_mpullback_comp_subtypeVal_apply_two {U : TopologicalSpace.Opens M} {f : M → M'}
    (hf : ContMDiff I I' ∞ (f ∘ (Subtype.val : U → M))) (φ : SmoothForm I' M' F 1) (x : U)
    (v w : TangentSpace I x) :
    mextDeriv (mpullback _ hf φ).val x ![v, w] =
      mextDeriv φ.val (f x) ![mfderiv I I' f x v, mfderiv I I' f x w] := by
  rw [mextDeriv_mpullback_apply_two, Manifold.mfderiv_comp_subtype_val_apply,
    Manifold.mfderiv_comp_subtype_val_apply, Function.comp_apply]

/-- **First-order data on an open subset: the exterior derivatives.** Let `f : M → M'` be smooth on
an open subset `U` of `M`, and let `y ∈ U` with `dβ(df_y v, df_y w) = c dα(v, w)` for `v` and `w`
in `ker α_y`. Then the same holds at `y` for the pullback of `β` along the restriction of `f` to
`U` and the restriction of `α`. -/
theorem mextDeriv_mpullback_comp_subtypeVal_apply_two_eq_mul {U : TopologicalSpace.Opens M}
    {f : M → M'} (hf : ContMDiff I I' ∞ (f ∘ (Subtype.val : U → M))) {α : SmoothForm I M ℝ 1}
    {β : SmoothForm I' M' ℝ 1} {y : U} {c : ℝ}
    (h : ∀ v ∈ RoughForm.ker α.val y, ∀ w ∈ RoughForm.ker α.val y,
      mextDeriv β.val (f y) ![mfderiv I I' f y v, mfderiv I I' f y w] =
        c * mextDeriv α.val y ![v, w])
    {v w : TangentSpace I y}
    (hv : v ∈ RoughForm.ker (mpullback (Subtype.val : U → M) contMDiff_subtypeVal α).val y)
    (hw : w ∈ RoughForm.ker (mpullback (Subtype.val : U → M) contMDiff_subtypeVal α).val y) :
    mextDeriv (mpullback _ hf β).val y ![v, w] =
      c * mextDeriv (mpullback (Subtype.val : U → M) contMDiff_subtypeVal α).val y ![v, w] := by
  rw [RoughForm.mem_ker, coe_mpullback_subtype_val_apply] at hv hw
  rw [mextDeriv_mpullback_comp_subtypeVal_apply_two, mextDeriv_mpullback_apply_two]
  simpa only [Manifold.mfderiv_subtype_val_apply, Function.comp_apply] using
    h v (RoughForm.mem_ker.2 hv) w (RoughForm.mem_ker.2 hw)

end SmoothForm

end TauCeti

end
