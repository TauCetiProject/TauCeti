/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Reeb
public import TauCeti.Geometry.Manifold.Diffeomorph.Basic
public import TauCeti.Geometry.Manifold.Distribution.Horizontal
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# Pullback of contact forms

Contactness is invariant under a change of coordinates: a smooth map whose differential is
bijective pulls a contact form back to a contact form. Pointwise the converse holds as well;
global reflection only needs surjectivity of the map. It suffices that the map pulls one form back
to the other near the point (`TauCeti.isContactFormAt_iff_of_mpullback_eventuallyEq`). In
particular diffeomorphisms preserve and reflect contactness. The contact hyperplanes are the inverse
images under the differential.

For a contact form, the differential carries the Reeb field of the pulled-back form to the
original Reeb field. This is a pointwise statement: a map with bijective differential at `x`
which pulls `β` back to `α` near `x` carries `R_α(x)` to `R_β(f x)`
(`TauCeti.SmoothForm.mfderiv_reebVectorField_of_mpullback_eventuallyEq`). Thus a strict contact
diffeomorphism intertwines the Reeb fields, rather than merely preserving the contact
hyperplanes. No compactness or completeness is needed for these statements, which concern vector
fields rather than their global flows. Restricting a one-form to an open subset changes neither
where it is contact (`TauCeti.SmoothForm.isContactFormAt_mpullback_subtype_val_iff`) nor its
Reeb vectors (`TauCeti.SmoothForm.reebVectorField_mpullback_subtype_val`).

If a smooth map `f` pulls a one-form `θ` back to a contact form `α`, as for a hypersurface of
contact type, the kernel of the form `f^* dθ = dα` is the line spanned by the Reeb vector of `α`
(`TauCeti.SmoothForm.ker_bilinFormAt_mpullback_mextDerivₗ`): the characteristic line of the
hypersurface.

A smooth map is horizontal for the kernel of a one-form exactly when it pulls the form back to
zero (`TauCeti.SmoothForm.isHorizontalMap_kerDistribution_iff_mpullback_eq_zero`).

Conversely to the invariance under maps with bijective differential, a pulled-back form can only
be contact where the differential of the map is injective
(`TauCeti.injective_mfderiv_of_isContactFormAt_mpullback`): a vector killed by the
differential lies in the kernel of the pullback and in the kernel of its exterior derivative.

The pointwise theorem applies to rough one-forms of class `C¹` at the image point and to
maps of class `C²` there. All exterior derivatives and pullbacks use the
existing differential-form calculus.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008,
  Sections 1.1 and 2.1.
-/

public section

noncomputable section

open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I 2 M] [IsManifold J 2 N]

/-- A map with bijective differential preserves and reflects the pointwise contact condition.
Only `C²` regularity of the map and `C¹` regularity of the one-form at the image are needed. -/
theorem isContactFormAt_mpullback_iff {f : M → N} {x : M} {α : RoughForm J N ℝ 1}
    (hf : ContMDiffAt I J 2 f x)
    (hα : ContMDiffAt J (J.prod 𝓘(ℝ, F [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ Bundle.TotalSpace.mk' (F [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) (f x))
    (hdf : Function.Bijective (mfderiv I J f x)) :
    IsContactFormAt (mpullback I J f α) x ↔ IsContactFormAt α (f x) := by
  have hval (v : TangentSpace I x) :
      mpullback I J f α x ![v] = α (f x) ![mfderiv I J f x v] := by
    rw [mpullback_apply]
    congr 1
    ext i
    fin_cases i
    rfl
  have hker (v : TangentSpace I x) :
      v ∈ (mpullback I J f α).ker x ↔ mfderiv I J f x v ∈ α.ker (f x) := by
    simp only [RoughForm.mem_ker, hval]
  have hd (v w : TangentSpace I x) :
      mextDeriv (mpullback I J f α) x ![v, w] =
        mextDeriv α (f x) ![mfderiv I J f x v, mfderiv I J f x w] := by
    rw [← mpullback_mextDeriv_at hf hα, mpullback_apply]
    congr 1
    ext i
    fin_cases i <;> rfl
  have hzero : mpullback I J f α x = 0 ↔ α (f x) = 0 := by
    simpa only [map_zero, Pi.zero_apply] using
      (mpullback_apply_eq_mpullback_apply_iff («ω» := α) (η := 0) hdf.2)
  constructor
  · intro h
    refine ⟨fun hz ↦ h.ne_zero (hzero.mpr hz), ?_⟩
    intro v hv hvw
    obtain ⟨u, rfl⟩ := hdf.2 v
    have hu : u = 0 := h.nondegenerate u ((hker u).mpr hv) fun w hw ↦ by
      rw [hd]
      exact hvw _ ((hker w).mp hw)
    simp [hu]
  · intro h
    refine ⟨fun hz ↦ h.ne_zero (hzero.mp hz), ?_⟩
    intro v hv hvw
    apply hdf.1
    rw [map_zero]
    refine h.nondegenerate _ ((hker v).mp hv) fun w hw ↦ ?_
    obtain ⟨u, rfl⟩ := hdf.2 w
    rw [← hd]
    exact hvw u ((hker u).mpr hw)

/-- **Contactness is local and invariant under pullback.** Let `f : M → N` be of class `C²` at `x`
with bijective differential there, let the one-form `β` be of class `C¹` at `f x`, and let `f` pull
`β` back to `α` near `x`. Then `α` is a contact form at `x` exactly when `β` is one at `f x`. -/
theorem isContactFormAt_iff_of_mpullback_eventuallyEq {f : M → N} {x : M} {α : RoughForm I M ℝ 1}
    {β : RoughForm J N ℝ 1} (hf : ContMDiffAt I J 2 f x)
    (hβ : ContMDiffAt J (J.prod 𝓘(ℝ, F [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ Bundle.TotalSpace.mk' (F [⋀^Fin 1]→L[ℝ] ℝ) y (β y)) (f x))
    (hdf : Function.Bijective (mfderiv I J f x))
    (hfα : ∀ᶠ y in 𝓝 x, mpullback I J f β y = α y) :
    IsContactFormAt α x ↔ IsContactFormAt β (f x) := by
  rw [← isContactFormAt_mpullback_iff hf hβ hdf]
  exact isContactFormAt_congr hfα.self_of_nhds.symm fun v _ w _ ↦ by
    rw [mextDeriv_congr_of_eventuallyEq hfα]

/-- If the pullback of a one-form `α` along a map `f` is contact at `x`, then the differential of
`f` at `x` is injective. A vector killed by the differential lies in the kernel of `f^* α` and
pairs to zero with every vector under `d(f^* α) = f^* dα`, so it is zero by nondegeneracy. In
particular a form pulled back along a map with nontrivial fibre directions, such as a projection
`M × P → M` with `P` of positive dimension, is contact nowhere. Only `C²` regularity of the map
and `C¹` regularity of the one-form at the image are needed. -/
theorem injective_mfderiv_of_isContactFormAt_mpullback {f : M → N} {x : M}
    {α : RoughForm J N ℝ 1} (hf : ContMDiffAt I J 2 f x)
    (hα : ContMDiffAt J (J.prod 𝓘(ℝ, F [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ Bundle.TotalSpace.mk' (F [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) (f x))
    (h : IsContactFormAt (mpullback I J f α) x) :
    Function.Injective (mfderiv I J f x) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  refine h.nondegenerate w (RoughForm.mem_ker.2 ?_) fun w' _ ↦ ?_
  · rw [mpullback_apply_one, hw]
    exact (α (f x)).map_coord_zero 0 rfl
  · rw [← mpullback_mextDeriv_at hf hα, mpullback_apply_pair, hw]
    exact (mextDeriv α (f x)).map_coord_zero 0 rfl

namespace SmoothForm

/-- The contact hyperplanes of a pulled-back one-form are the inverse images of the original
hyperplanes under the differential. This identity does not require contactness or invertibility. -/
@[simp]
theorem kerDistribution_mpullback (f : M → N) (hf : ContMDiff I J ∞ f)
    (α : SmoothForm J N ℝ 1) (x : M) :
    (mpullback f hf α).kerDistribution x =
      (α.kerDistribution (f x)).comap (mfderiv I J f x).toLinearMap := by
  ext v
  simp only [mem_kerDistribution, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    mpullback_apply]
  have hv : (fun i : Fin 1 ↦ mfderiv I J f x (![v] i)) = ![mfderiv I J f x v] := by
    ext i
    fin_cases i
    rfl
  rw [hv]

/-- **Horizontality is the vanishing of the pullback.** A smooth map is horizontal for the kernel
of a one-form `α` exactly when it pulls `α` back to zero. -/
theorem isHorizontalMap_kerDistribution_iff_mpullback_eq_zero {f : M → N}
    (α : SmoothForm J N ℝ 1) (hf : ContMDiff I J ∞ f) :
    IsHorizontalMap I α.kerDistribution f ↔ mpullback f hf α = 0 := by
  have h (x : M) : (mpullback f hf α).val x = 0 ↔
      LinearMap.range (mfderiv I J f x).toLinearMap ≤ α.kerDistribution (f x) := by
    rw [LinearMap.range_le_iff_comap, ← kerDistribution_mpullback f hf α x, kerDistribution_eq_ker,
      RoughForm.ker_eq_top_iff]
  simp only [isHorizontalMap_iff_range_mfderiv_le, ← h, Subtype.ext_iff, funext_iff,
    ZeroMemClass.coe_zero, Pi.zero_apply]

/-- A smooth map horizontal for the kernel of a one-form `α` also pulls back `dα` to zero. -/
theorem mpullback_mextDerivₗ_eq_zero_of_isHorizontalMap {f : M → N}
    {α : SmoothForm J N ℝ 1} (hf : ContMDiff I J ∞ f)
    (hfα : IsHorizontalMap I α.kerDistribution f) :
    mpullback f hf (mextDerivₗ J 1 α) = 0 := by
  rw [← mextDerivₗ_mpullback, (isHorizontalMap_kerDistribution_iff_mpullback_eq_zero α hf).1 hfα,
    map_zero]

omit [IsManifold I 2 M] in
/-- A map horizontal for the kernel of a one-form `α` sends tangent vectors into the kernel of
`α`. -/
theorem apply_mfderiv_of_isHorizontalMap {f : M → N} {α : SmoothForm J N ℝ 1}
    (hfα : IsHorizontalMap I α.kerDistribution f) (x : M) (v : TangentSpace I x) :
    α.val (f x) ![mfderiv I J f x v] = 0 :=
  mem_kerDistribution.1 (hfα.mfderiv_mem x v)

/-- The tangent images of a smooth map horizontal for the kernel of a one-form `α` are isotropic
for `dα`. -/
theorem mextDeriv_mfderiv_mfderiv_of_isHorizontalMap {f : M → N} {α : SmoothForm J N ℝ 1}
    (hf : ContMDiff I J ∞ f) (hfα : IsHorizontalMap I α.kerDistribution f) (x : M)
    (v w : TangentSpace I x) :
    mextDeriv α.val (f x) ![mfderiv I J f x v, mfderiv I J f x w] = 0 := by
  have h := congrArg (fun φ : SmoothForm I M ℝ 2 ↦ φ.val x ![v, w])
    (mpullback_mextDerivₗ_eq_zero_of_isHorizontalMap hf hfα)
  simp only [coe_mpullback, TauCeti.mpullback_apply_pair, mextDerivₗ_apply] at h
  rw [h]
  simp

/-- Pullback by a smooth map with bijective differentials preserves contactness. -/
theorem IsContactForm.mpullback {α : SmoothForm J N ℝ 1} (hα : α.IsContactForm)
    (f : M → N) (hf : ContMDiff I J ∞ f)
    (hdf : ∀ x, Function.Bijective (mfderiv I J f x)) :
    (mpullback f hf α).IsContactForm := by
  rw [isContactForm_iff_forall_isContactFormAt] at hα ⊢
  intro x
  rw [coe_mpullback, isContactFormAt_mpullback_iff (hf.of_le (by simp) x)
    (α.contMDiff.of_le (by simp) (f x)) (hdf x)]
  exact hα (f x)

/-- A surjective smooth map with bijective differentials preserves and reflects contactness. -/
theorem isContactForm_mpullback_iff {f : M → N} (hf : ContMDiff I J ∞ f)
    (hdf : ∀ x, Function.Bijective (mfderiv I J f x)) (hsurj : Function.Surjective f)
    (α : SmoothForm J N ℝ 1) :
    (mpullback f hf α).IsContactForm ↔ α.IsContactForm := by
  constructor
  · intro h
    rw [isContactForm_iff_forall_isContactFormAt] at h ⊢
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    have hx := h x
    rw [coe_mpullback] at hx
    exact (isContactFormAt_mpullback_iff (hf.of_le (by simp) x)
      (α.contMDiff.of_le (by simp) (f x)) (hdf x)).mp hx
  · exact fun h ↦ h.mpullback f hf hdf

/-- The pullback of the negative of a one-form, which coorients the pulled-back hyperplanes
oppositely, is a contact form exactly when the pullback of the form is. -/
theorem isContactForm_mpullback_neg_iff {f : M → N} (hf : ContMDiff I J ∞ f)
    (α : SmoothForm J N ℝ 1) :
    (mpullback f hf (-α)).IsContactForm ↔ (mpullback f hf α).IsContactForm := by
  rw [map_neg, isContactForm_neg_iff]

/-- Diffeomorphisms preserve and reflect contactness. -/
@[simp]
theorem _root_.Diffeomorph.isContactForm_mpullback_iff (e : M ≃ₘ⟮I, J⟯ N)
    (α : SmoothForm J N ℝ 1) :
    (mpullback e e.contMDiff α).IsContactForm ↔ α.IsContactForm :=
  SmoothForm.isContactForm_mpullback_iff e.contMDiff
    (fun _ ↦ (e.isInvertible_mfderiv (by simp)).bijective) e.surjective α

/-- If the pullback of a one-form along a smooth map `f : M → N` is a contact form and `M` is
nonempty, then the model space of `M` is finite-dimensional whenever that of `N` is. -/
theorem finiteDimensional_of_isContactForm_mpullback [FiniteDimensional ℝ F]
    {α : SmoothForm J N ℝ 1} {f : M → N} (hf : ContMDiff I J ∞ f)
    (hα : (mpullback f hf α).IsContactForm) (x : M) : FiniteDimensional ℝ E :=
  Module.Finite.of_injective (mfderiv I J f x : E →L[ℝ] F).toLinearMap
    (injective_mfderiv_of_isContactFormAt_mpullback ((hf x).of_le (by simp))
      ((α.contMDiff (f x)).of_le (by simp))
      (coe_mpullback f hf α ▸ isContactForm_iff_forall_isContactFormAt.1 hα x))

/-- **Pullbacks carry Reeb vectors to Reeb vectors, pointwise.** Let `f : M → N` be of class `C²`
at `x` with bijective differential there, and let it pull a one-form `β` back to `α` near `x`. If
`β` is a contact form at `f x`, then the differential of `f` at `x` carries the Reeb vector
`R_α(x)` to `R_β(f x)`. -/
theorem mfderiv_reebVectorField_of_mpullback_eventuallyEq [FiniteDimensional ℝ F]
    {α : SmoothForm I M ℝ 1} {β : SmoothForm J N ℝ 1} {f : M → N} {x : M}
    (hf : ContMDiffAt I J 2 f x) (hdf : Function.Bijective (mfderiv I J f x))
    (hfα : ∀ᶠ y in 𝓝 x, TauCeti.mpullback I J f β.val y = α.val y)
    (hβ : IsContactFormAt β.val (f x)) :
    mfderiv I J f x (α.reebVectorField x) = β.reebVectorField (f x) := by
  have hβx : ContMDiffAt J (J.prod 𝓘(ℝ, F [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ Bundle.TotalSpace.mk' (F [⋀^Fin 1]→L[ℝ] ℝ) y (β.val y)) (f x) :=
    (β.contMDiff (f x)).of_le (by simp)
  have : FiniteDimensional ℝ E := LinearEquiv.finiteDimensional
    (LinearEquiv.ofBijective (mfderiv I J f x).toLinearMap hdf :
      TangentSpace I x ≃ₗ[ℝ] TangentSpace J (f x)).symm
  -- Near `x`, `f^* β` and `α` agree, so their exterior derivatives agree at `x`.
  have hd : mextDeriv (TauCeti.mpullback I J f β.val) x = mextDeriv α.val x :=
    mextDeriv_congr_of_eventuallyEq hfα
  have hαx : IsContactFormAt α.val x :=
    (isContactFormAt_iff_of_mpullback_eventuallyEq hf hβx hdf hfα).2 hβ
  refine (eq_reebVectorField_iff_of_isContactFormAt hβ).2 ⟨?_, fun w ↦ ?_⟩
  · rw [← TauCeti.mpullback_apply_one, hfα.self_of_nhds]
    exact apply_reebVectorField_of_isContactFormAt hαx
  · obtain ⟨u, rfl⟩ := hdf.2 w
    rw [← TauCeti.mpullback_apply_pair, mpullback_mextDeriv_at hf hβx, hd]
    exact mextDeriv_reebVectorField_left_of_isContactFormAt hαx u

/-- The differential of a smooth map with bijective differentials carries the Reeb field of
the pulled-back contact form to the original Reeb field. -/
theorem IsContactForm.mfderiv_reebVectorField_mpullback
    [FiniteDimensional ℝ E]
    {α : SmoothForm J N ℝ 1} (hα : α.IsContactForm)
    (f : M → N) (hf : ContMDiff I J ∞ f)
    (hdf : ∀ x, Function.Bijective (mfderiv I J f x)) (x : M) :
    mfderiv I J f x ((SmoothForm.mpullback f hf α).reebVectorField x) =
      α.reebVectorField (f x) := by
  have : FiniteDimensional ℝ F := LinearEquiv.finiteDimensional
    (LinearEquiv.ofBijective (mfderiv I J f x).toLinearMap (hdf x) :
      TangentSpace I x ≃ₗ[ℝ] TangentSpace J (f x))
  exact mfderiv_reebVectorField_of_mpullback_eventuallyEq ((hf x).of_le (by simp)) (hdf x)
    (Filter.Eventually.of_forall fun y ↦ by rw [coe_mpullback])
    (isContactForm_iff_forall_isContactFormAt.1 hα (f x))

/-- **The characteristic line of a hypersurface of contact type.** If a smooth map `f` pulls a
one-form `θ` back to a contact form `α = f^* θ`, then at every point the kernel of the form
`f^* dθ = dα` induced by `dθ` is the line spanned by the Reeb vector of `α`. -/
theorem ker_bilinFormAt_mpullback_mextDerivₗ [FiniteDimensional ℝ E] {f : M → N}
    (hf : ContMDiff I J ∞ f) {θ : SmoothForm J N ℝ 1} (hα : (mpullback f hf θ).IsContactForm)
    (x : M) :
    LinearMap.ker ((mpullback f hf (mextDerivₗ J 1 θ)).bilinFormAt x) =
      ℝ ∙ (mpullback f hf θ).reebVectorField x := by
  rw [← mextDerivₗ_mpullback, ← characteristicVectorField_mextDerivₗ]
  exact ker_bilinFormAt_eq_span_characteristicVectorField (isContactForm_def.1 hα x)

/-- Restricting a one-form to an open subset does not change where it is a contact form. -/
theorem isContactFormAt_mpullback_subtype_val_iff {U : TopologicalSpace.Opens M}
    (α : SmoothForm I M ℝ 1) (x : U) :
    IsContactFormAt (mpullback (Subtype.val : U → M) contMDiff_subtypeVal α).val x ↔
      IsContactFormAt α.val x := by
  rw [coe_mpullback, isContactFormAt_mpullback_iff contMDiff_subtypeVal.contMDiffAt
    (α.contMDiff.of_le (by simp) x)
    (by rw [Manifold.mfderiv_subtype_val]; exact ContinuousLinearEquiv.bijective _)]

/-- Restricting a one-form to an open subset does not change its Reeb vectors. -/
@[simp]
theorem reebVectorField_mpullback_subtype_val {U : TopologicalSpace.Opens M}
    (α : SmoothForm I M ℝ 1) (x : U) :
    (mpullback (Subtype.val : U → M) contMDiff_subtypeVal α).reebVectorField x =
      α.reebVectorField x := by
  rw [← characteristicVectorField_mextDerivₗ, ← characteristicVectorField_mextDerivₗ,
    characteristicVectorField_def, characteristicVectorField_def, mextDerivₗ_mpullback]
  -- The tangent spaces of `U` at `x` and of `M` at `↑x` are both the model space, so both sides
  -- are the Reeb vector of the same covector for the same bilinear form.
  congr 1
  · ext v
    rw [degreeOneEquiv_coe_apply, coe_mpullback_subtype_val_apply]
    exact (degreeOneEquiv_coe_apply α (x : M) v).symm
  · ext v w
    rw [bilinFormAt_apply, SmoothBundleForm.eval₂_apply, coe_mpullback_subtype_val_apply]
    exact ((bilinFormAt_apply _ (x : M) v w).trans
      (SmoothBundleForm.eval₂_apply _ (x : M) v w)).symm

end SmoothForm

end TauCeti
