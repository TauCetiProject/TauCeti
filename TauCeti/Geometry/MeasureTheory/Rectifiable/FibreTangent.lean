/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Plane.Field
public import TauCeti.Geometry.MeasureTheory.Rectifiable.TangentialCoarea
import TauCeti.Analysis.Calculus.FDeriv.Antilipschitz
import TauCeti.Geometry.MeasureTheory.Rectifiable.Bilipschitz
import TauCeti.Geometry.MeasureTheory.Rectifiable.Rademacher
import TauCeti.MeasureTheory.Function.Coarea.Eilenberg

/-!
# Tangent planes of the fibres of a map on a rectifiable set

Let `E` be a `μHE[k]`-null-measurable, countably `k`-rectifiable subset of a Euclidean space `V`
whose `k`-dimensional Hausdorff measure is locally finite, and let `g : V → W` be locally Lipschitz
on `E`, with values in a Euclidean space of dimension `r`. For almost every `y`, the fibre
`E ∩ g ⁻¹' {y}` is countably `(k - r)`-rectifiable
(`LocallyLipschitzOn.ae_countablyRectifiable_inter_preimage_of_countablyRectifiable`). This file
identifies its approximate tangent planes:

`Tan_(k - r)(E ∩ g ⁻¹' {y}, x) = Tan_k(E, x) ∩ ker D^E g(x)`

for almost every `y` and almost every `x` of the fibre, where `D^E g` is the approximate tangential
derivative of `g` along `E` (`TauCeti.tangentialFDeriv`). The fibre need not have locally finite
`(k - r)`-dimensional measure, so the identity is stated with `TauCeti.IsTangentPlaneField`: the
right-hand side is the approximate tangent plane, at almost every point, of every null-measurable
piece of the fibre of finite measure. When the fibre has locally finite measure this is its field of
approximate tangent planes, almost everywhere (`TauCeti.IsTangentPlaneField.ae_eq` and
`TauCeti.isTangentPlaneField_approximateTangentPlane`). This is the tangent-plane input to slicing
integer-rectifiable currents, whose slices are oriented by these planes.

## The argument

Cover `E`, up to a null set, by bi-Lipschitz patches `f '' B` with `B ⊆ ℝᵏ`, on which `g` agrees
with a Lipschitz map `gExt`. At almost every parameter `u`, the map `f` has an injective derivative
`A`, the plane `Tan_k(E, f u)` is the range of `A`, and `D^E g(f u) = D(gExt ∘ f)(u) ∘ A⁺` for the
left inverse `A⁺` of `A`. Since `f` is antilipschitz on `B`, the identity map and `g` have the
derivatives `A ∘ A⁺` and `D(gExt ∘ f)(u) ∘ A⁺` within the patch at `f u`
(`HasFDerivWithinAt.hasFDerivWithinAt_image_of_comp`). On a piece of the fibre inside the patch,
`g` is constant, so its approximate tangent plane lies in the range of `A ∘ A⁺` and in the kernel of
`D^E g(f u)` (`TauCeti.approximateTangentPlane_le_range_of_hasFDerivWithinAt_id` and
`TauCeti.approximateTangentPlane_le_ker_of_eqOn_const`). Both planes have dimension `k - r` where
`D^E g(f u)` is onto, which holds at almost every point of almost every fibre
(`LocallyLipschitzOn.ae_ae_tangentialFDeriv_surjective_fiber`). The exceptional parameters and the
part of `E` outside the patches are `μHE[k]`-null, so they are `μHE[k - r]`-null in almost every
fibre (`LocallyLipschitzOn.ae_ae_mem_inter_preimage_of_ae`).

## Main declarations

* `LocallyLipschitzOn.ae_isTangentPlaneField_inter_preimage`: for almost every `y`, the planes
  `Tan_k(E, x) ∩ ker D^E g(x)` form a tangent plane field of the fibre `E ∩ g ⁻¹' {y}`.

## References

* H. Federer, *Geometric Measure Theory*, 3.2.22 (the coarea formula on rectifiable sets and the
  tangent planes of its fibres).
-/

public section

open Filter Function Metric MeasureTheory Measure Module Set
open scoped ENNReal NNReal Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] {k : ℕ}
  {E : Set V} {g : V → W}

/-- On one bi-Lipschitz patch `f '' B ⊆ E`, at a regular parameter `u` with `f u` in a set `A`
contained in a fibre of `g` in the patch, the approximate tangent `(k - dim W)`-plane of `A` at
`f u`, when unique, is `Tan_k(E, f u) ∩ ker D^E g(f u)`, provided `D^E g(f u)` is onto. -/
private lemma isApproximateTangentPlane_of_subset_patch {B : Set (Euc[k])} {f : Euc[k] → V}
    {gExt : V → W} {L_f : ℝ≥0} (hf_anti : AntilipschitzWith L_f (B.domRestrict f))
    (hsub : f '' B ⊆ E) {A : Set V} {y : W} (hA : A ⊆ f '' B ∩ g ⁻¹' {y}) {u : Euc[k]}
    (huB : u ∈ B) (huA : f u ∈ A) (hinj : Injective (fderiv ℝ f u))
    (hf_w : HasFDerivWithinAt f (fderiv ℝ f u) B u)
    (hgf_w : HasFDerivWithinAt (g ∘ f) (fderiv ℝ (gExt ∘ f) u) B u)
    (htan : HasTangentialFDerivAt k E g
      (fderiv ℝ (gExt ∘ f) u ∘L (fderiv ℝ f u).gramLeftInverse) (f u))
    (hdens : Tendsto (fun r => volume (B ∩ closedBall u r) / volume (closedBall (0 : Euc[k]) r))
      (𝓝[>] 0) (𝓝 1))
    (hdiff : Tendsto (fun r => μHE[finrank ℝ (Euc[k])] ((E \ f '' B) ∩ closedBall (f u) r) /
      volume (closedBall (0 : Euc[finrank ℝ (Euc[k])]) r)) (𝓝[>] 0) (𝓝 0))
    (hsurj : Surjective (tangentialFDeriv k E g (f u)))
    (hu : ∃! P : Submodule ℝ V, IsApproximateTangentPlane (k - finrank ℝ W) A (f u) P) :
    IsApproximateTangentPlane (k - finrank ℝ W) A (f u) (approximateTangentPlane k E (f u) ⊓
      LinearMap.ker (tangentialFDeriv k E g (f u)).toLinearMap) := by
  set a := fderiv ℝ f u
  set b := fderiv ℝ (gExt ∘ f) u
  have hleft : a.gramLeftInverse ∘L a = ContinuousLinearMap.id ℝ (Euc[k]) :=
    a.gramLeftInverse_comp_self ((ContinuousLinearMap.isUnit_adjoint_comp_self_iff a).2 hinj)
  have hD : tangentialFDeriv k E g (f u) = b ∘L a.gramLeftInverse := htan.tangentialFDeriv_eq
  have hTE : approximateTangentPlane k E (f u) = LinearMap.range a.toLinearMap := by
    simpa only [finrank_euclideanSpace_fin] using
      hf_w.approximateTangentPlane_eq_range hinj hf_anti huB hsub hdens hdiff
  -- The identity and `g` are differentiable within the patch at `f u`.
  have hA' : A ⊆ f '' B := hA.trans inter_subset_left
  have hg_img : HasFDerivWithinAt g (b ∘L a.gramLeftInverse) A (f u) :=
    (hf_w.hasFDerivWithinAt_image_of_comp hf_anti huB hgf_w (by
      rw [ContinuousLinearMap.comp_assoc, hleft, ContinuousLinearMap.comp_id])).mono hA'
  have hid_img : HasFDerivWithinAt id (a ∘L a.gramLeftInverse) A (f u) :=
    (hf_w.hasFDerivWithinAt_image_of_comp (g := id) hf_anti huB hf_w (by
      rw [ContinuousLinearMap.comp_assoc, hleft, ContinuousLinearMap.comp_id])).mono hA'
  -- So the tangent plane of `A` lies in `Tan_k(E, f u) ∩ ker D^E g(f u)`; the dimensions agree.
  have hle : approximateTangentPlane (k - finrank ℝ W) A (f u) ≤
      approximateTangentPlane k E (f u) ⊓
        LinearMap.ker (tangentialFDeriv k E g (f u)).toLinearMap := by
    refine le_inf ((approximateTangentPlane_le_range_of_hasFDerivWithinAt_id hid_img hu).trans ?_)
      (hD ▸ approximateTangentPlane_le_ker_of_eqOn_const
        (fun z hz ↦ ((hA hz).2 : g z = y).trans ((hA huA).2 : g (f u) = y).symm) hg_img hu)
    rw [hTE]
    rintro _ ⟨v, rfl⟩
    exact ⟨a.gramLeftInverse v, rfl⟩
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [(isApproximateTangentPlane_approximateTangentPlane hu.exists).finrank_eq,
      (hasTangentialFDerivAt_tangentialFDeriv ⟨_, htan⟩).finrank_approximateTangentPlane_inf_ker
        hsurj])
  exact heq ▸ isApproximateTangentPlane_approximateTangentPlane hu.exists

end TauCeti

open TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] {k : ℕ} {E : Set V} {g : V → W}

/-- **Tangent planes of the fibres of a map on a rectifiable set.** Let `g : V → W` be locally
Lipschitz on a `μHE[k]`-null-measurable, countably `k`-rectifiable set `E` of locally finite
`k`-dimensional measure. For almost every `y`, the planes `Tan_k(E, x) ∩ ker D^E g(x)` form a
tangent plane field of the fibre `E ∩ g ⁻¹' {y}`, in dimension `k - dim W`: they are, at almost
every point, the approximate tangent planes of every null-measurable piece of the fibre of finite
measure. -/
theorem LocallyLipschitzOn.ae_isTangentPlaneField_inter_preimage (hg : LocallyLipschitzOn E g)
    (hE : CountablyRectifiable k E) (hEm : NullMeasurableSet E μHE[k])
    [IsLocallyFiniteMeasure (μHE[k].restrict E)] :
    ∀ᵐ y : W, IsTangentPlaneField (k - finrank ℝ W) (E ∩ g ⁻¹' {y}) fun x ↦
      approximateTangentPlane k E x ⊓ LinearMap.ker (tangentialFDeriv k E g x).toLinearMap := by
  obtain ⟨B, f, gExt, _, _, _, hBm, hTm, hbi, hgExt, -, hsubE, hcover_ae⟩ :=
    hg.exists_disjoint_measurable_bilipschitz_extension_cover hE hEm
  -- Almost every point of `E` lies in a patch, at a regular parameter of every patch it lies in.
  have hgood := ae_all_iff.2 fun n ↦ ae_exists_hasTangentialFDerivAt_on_patch hEm (hgExt n).1
    (hgExt n).2 (hBm n) (hbi n).1 (hbi n).2 (hsubE n)
  have hcov : ∀ᵐ x ∂μHE[k], x ∈ E → x ∈ ⋃ n, f n '' B n := hcover_ae.symm.subset
  filter_upwards [hg.ae_ae_mem_inter_preimage_of_ae volume le_add_tsub hcov,
    hg.ae_ae_mem_inter_preimage_of_ae volume le_add_tsub (hgood.mono fun _ h _ ↦ h),
    hg.ae_countablyRectifiable_inter_preimage_of_countablyRectifiable volume hE,
    hg.ae_ae_tangentialFDeriv_surjective_fiber hE hEm] with y hcov_y hgood_y hrect hsurj
  -- The fibres of `g` in the patches are measurable, rectifiable, and cover the fibre of `g`.
  have hPm (n : ℕ) : MeasurableSet (f n '' B n ∩ g ⁻¹' {y}) := by
    have : f n '' B n ∩ g ⁻¹' {y} = f n '' B n ∩ gExt n ⁻¹' {y} := Set.ext fun x ↦
      and_congr_right fun hx ↦ by simp only [mem_preimage, (hgExt n).2 hx]
    rw [this]
    exact (hTm n).inter ((hgExt n).1.continuous.measurable (measurableSet_singleton y))
  have hPr (n : ℕ) : CountablyRectifiable (k - finrank ℝ W) (f n '' B n ∩ g ⁻¹' {y}) :=
    hrect.mono (inter_subset_inter_left _ (hsubE n))
  refine IsTangentPlaneField.mono_ae ((isTangentPlaneField_iUnion_iff hPr
    fun n ↦ (hPm n).nullMeasurableSet).2 fun n ↦ isTangentPlaneField_iff.2
      fun A hA hAm hAfin ↦ ?_) ?_
  · -- On a piece `A` of the fibre in a patch, apply the patch computation.
    have : IsFiniteMeasure (μHE[k - finrank ℝ W].restrict A) := isFiniteMeasure_restrict.2 hAfin
    filter_upwards [((hPr n).mono hA).ae_existsUnique_isApproximateTangentPlane hAm, hgood_y,
      hsurj] with x hxu hxg hxs hxA
    have hxF : x ∈ E ∩ g ⁻¹' {y} := ⟨hsubE n (hA hxA).1, (hA hxA).2⟩
    obtain ⟨u, huB, rfl, hinj, hf_w, hgf_w, htan, hdens, hdiff⟩ := hxg hxF n (hA hxA).1
    exact isApproximateTangentPlane_of_subset_patch (hbi n).2 (hsubE n) hA huB hxA hinj hf_w hgf_w
      htan hdens hdiff (hxs hxF) (hxu hxA)
  · filter_upwards [hcov_y] with x hx hxF
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hx hxF)
    exact mem_iUnion.2 ⟨n, hn, hxF.2⟩
