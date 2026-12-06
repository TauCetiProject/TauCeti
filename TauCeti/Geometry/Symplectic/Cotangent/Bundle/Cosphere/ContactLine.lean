/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Symplectization.Trivialization
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Cosphere.Symplectization

/-!
# The punctured contact line of the unit cosphere bundle and the punctured cotangent bundle

Let `M` be a smooth Riemannian manifold without boundary, with cotangent bundle `T*M`, Liouville
form `λ = p dq` and canonical symplectic form `ω = -dλ`. The unit cosphere bundle `S*M` carries
the contact form `α_b = -λ|S*M` and its negative `α_g = λ|S*M`, which define the same contact
structure `ξ` (`TauCeti.CotangentBundle.isContactDistribution_cosphereContactDistribution`) with
opposite coorientations. The intrinsic symplectization of `ξ` is the punctured annihilator line
`ξ⁰ ∖ 0 ⊂ T*(S*M)` (`TauCeti.IsContactDistribution.annihilatorPunctured`), the punctured dual
contact line, with its tautological one-form `θ` and symplectic form `dθ`; it uses no contact form.
For a contact form `α` with kernel `ξ`, the covectors `r α_z` with `r > 0` form one half of
`ξ⁰ ∖ 0`, and on it `θ = r α`.

This file identifies each half with the punctured cotangent bundle `T*M ∖ 0`
(`TauCeti.CotangentBundle.punctured`) by the radial map `r α_z ↦ r z`.

* On the half of the positive multiples of `α_b`, the radial map
  `TauCeti.CotangentBundle.cosphereContactLineDiffeomorph` pulls `-λ` back to `θ`
  (`TauCeti.CotangentBundle.mpullback_cosphereContactLineDiffeomorph_neg_liouvilleForm`) and
  hence the canonical form `ω` back to `dθ`
  (`TauCeti.CotangentBundle.mpullback_cosphereContactLineDiffeomorph_symplecticForm`). So it is
  an exact symplectomorphism onto `(T*M ∖ 0, ω)`, carrying the primitive `θ` to the primitive
  `-λ` of the convention `ω = -dλ`.
* On the other half, of the positive multiples of `α_g = -α_b`, the radial map
  `TauCeti.CotangentBundle.cosphereContactLineNegDiffeomorph` pulls `λ` back to `θ`
  (`TauCeti.CotangentBundle.mpullback_cosphereContactLineNegDiffeomorph_liouvilleForm`), so it
  pulls `ω` back to `-dθ` and is anti-symplectic
  (`TauCeti.CotangentBundle.mpullback_cosphereContactLineNegDiffeomorph_neg_symplecticForm`).

The punctured contact line keeps both halves, and only the half chosen by the canonical boundary
form `α_b` is symplectomorphic to `(T*M ∖ 0, ω)` by the radial map. Each radial map is the
composite of the inverse of the contact-form trivialization `(t, z) ↦ eᵗ α_z` of `ξ⁰`
(`TauCeti.SmoothForm.symplectizationAnnihilatorDiffeomorph`), which pulls `θ` back to `eᵗ α`,
with the radial diffeomorphism `ℝ × S*M ≃ T*M ∖ 0`, `(t, z) ↦ eᵗ z`
(`TauCeti.CotangentBundle.cosphereSymplectizationDiffeomorph`), which pulls `-λ` back to `eᵗ α_b`
and `λ` back to `eᵗ α_g`. In the fibre coordinate `r = eᵗ`, the radial maps send `r (α_b)_z` and
`r (α_g)_z` to `r z`, and their inverses send a nonzero covector `q` to `‖q‖ (α_b)_(q / ‖q‖)` and
`‖q‖ (α_g)_(q / ‖q‖)`.

All statements assume `S*M` nonempty, as the manifold structure of the annihilator line does.

## Main definitions

* `TauCeti.CotangentBundle.cosphereContactDistribution`: the contact structure `ker α_b` of `S*M`.
* `TauCeti.CotangentBundle.cosphereContactLineDiffeomorph`: the radial diffeomorphism from the
  half of `ξ⁰ ∖ 0` of positive multiples of `α_b` onto `T*M ∖ 0`.
* `TauCeti.CotangentBundle.cosphereContactLineNegDiffeomorph`: the radial diffeomorphism from the
  half of `ξ⁰ ∖ 0` of positive multiples of `α_g` onto `T*M ∖ 0`.

## Main results

* `TauCeti.CotangentBundle.mpullback_cosphereContactLineDiffeomorph_neg_liouvilleForm`,
  `TauCeti.CotangentBundle.mpullback_cosphereContactLineDiffeomorph_symplecticForm`: the radial
  map of the `α_b` half pulls `-λ` back to `θ` and `ω` back to `dθ`.
* `TauCeti.CotangentBundle.mpullback_cosphereContactLineNegDiffeomorph_liouvilleForm`,
  `TauCeti.CotangentBundle.mpullback_cosphereContactLineNegDiffeomorph_neg_symplecticForm`: the
  radial map of the `α_g` half pulls `λ` back to `θ` and `-ω` back to `dθ`.

## References

* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.5 (the symplectization of a contact manifold and the unit cotangent bundle).
* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 1.2 and Appendix B (the symplectization of a contact structure, and the cotangent
  bundle minus its zero section).
-/

public section

noncomputable section

open Bundle Module TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

namespace CotangentBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-! ### The contact structure of the unit cosphere bundle -/

variable (I M) in
/-- The **contact structure of the unit cosphere bundle** `S*M`: the kernel of the contact form
`α_b = -λ|S*M`, equivalently of `α_g = λ|S*M`
(`TauCeti.CotangentBundle.kerDistribution_mpullback_liouvilleForm_cosphereBundle`). -/
def cosphereContactDistribution :
    Π z : cosphereBundle I M,
      Submodule ℝ (TangentSpace 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ) z) :=
  (SmoothForm.mpullback (Subtype.val : cosphereBundle I M → CotangentBundle I M)
    isSmoothEmbedding_coe_cosphereBundle.contMDiff (-liouvilleForm I M)).kerDistribution

variable (I M) in
/-- The contact structure of the unit cosphere bundle is the kernel of `α_b = -λ|S*M`. -/
theorem kerDistribution_mpullback_neg_liouvilleForm_cosphereBundle :
    (SmoothForm.mpullback (Subtype.val : cosphereBundle I M → CotangentBundle I M)
        isSmoothEmbedding_coe_cosphereBundle.contMDiff (-liouvilleForm I M)).kerDistribution =
      cosphereContactDistribution I M :=
  (rfl)

variable (I M) in
/-- The contact form `α_g = λ|S*M` has the same kernel as `α_b = -λ|S*M`. -/
theorem kerDistribution_mpullback_liouvilleForm_cosphereBundle :
    (SmoothForm.mpullback (Subtype.val : cosphereBundle I M → CotangentBundle I M)
        isSmoothEmbedding_coe_cosphereBundle.contMDiff (liouvilleForm I M)).kerDistribution =
      cosphereContactDistribution I M := by
  rw [cosphereContactDistribution, map_neg, SmoothForm.kerDistribution_neg]

variable (I M) in
/-- The kernel of `α_b = -λ|S*M` is a contact structure on the unit cosphere bundle. -/
theorem isContactDistribution_cosphereContactDistribution :
    IsContactDistribution 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ) ∞
      (cosphereContactDistribution I M) :=
  SmoothForm.isContactForm_iff_isContactDistribution_kerDistribution.1
    isContactForm_mpullback_neg_liouvilleForm_cosphereBundle

/-! ### The annihilator line of the unit cosphere bundle -/

variable [Nonempty (cosphereBundle I M)]

/-- `C^(∞ + 1)` charts on `S*M`, needed by the annihilator bundle construction of
`TauCeti.IsContMDiffDistribution.annihilatorContMDiffVectorBundle` at smoothness `∞`. -/
local instance : IsManifold 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ)
    ((∞ : WithTop ℕ∞) + 1) (cosphereBundle I M) :=
  IsManifold.of_le (n := ∞) (by simp)

/-- The annihilator line `ξ⁰` of the contact structure of `S*M`, as a fibre bundle of rank one
(`TauCeti.IsContMDiffDistribution.annihilatorFiberBundle`). -/
local instance instFiberBundleAnnihilatorSpaceCosphereContactDistribution :
    FiberBundle (Fin 1 → ℝ) fun z : cosphereBundle I M ↦
      annihilatorSpace 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ)
        (cosphereContactDistribution I M) z :=
  (isContactDistribution_cosphereContactDistribution I M).isContMDiffDistribution
    |>.annihilatorFiberBundle
      (isContactDistribution_cosphereContactDistribution I M).finrank_sub_one_add_one

/-- The annihilator line `ξ⁰` of the contact structure of `S*M` is a vector bundle
(`TauCeti.IsContMDiffDistribution.annihilatorVectorBundle`). -/
local instance instVectorBundleAnnihilatorSpaceCosphereContactDistribution :
    VectorBundle ℝ (Fin 1 → ℝ) fun z : cosphereBundle I M ↦
      annihilatorSpace 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ)
        (cosphereContactDistribution I M) z :=
  (isContactDistribution_cosphereContactDistribution I M).isContMDiffDistribution
    |>.annihilatorVectorBundle
      (isContactDistribution_cosphereContactDistribution I M).finrank_sub_one_add_one

/-- The annihilator line `ξ⁰` of the contact structure of `S*M` is a smooth vector bundle
(`TauCeti.IsContMDiffDistribution.annihilatorContMDiffVectorBundle`). -/
local instance instContMDiffVectorBundleAnnihilatorSpaceCosphereContactDistribution :
    ContMDiffVectorBundle ∞ (Fin 1 → ℝ) (fun z : cosphereBundle I M ↦
      annihilatorSpace 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ)
        (cosphereContactDistribution I M) z)
      𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ) :=
  (isContactDistribution_cosphereContactDistribution I M).isContMDiffDistribution
    |>.annihilatorContMDiffVectorBundle
      (isContactDistribution_cosphereContactDistribution I M).finrank_sub_one_add_one

/-- The total space of the annihilator line `ξ⁰` of `S*M` is a smooth manifold. -/
local instance instIsManifoldTotalSpaceAnnihilatorSpaceCosphereContactDistribution :
    IsManifold (𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ).prod 𝓘(ℝ, Fin 1 → ℝ)) ∞
      (TotalSpace (Fin 1 → ℝ) fun z : cosphereBundle I M ↦
        annihilatorSpace 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ)
          (cosphereContactDistribution I M) z) :=
  Bundle.TotalSpace.isManifold _ _

/-- `C¹` charts on the total space of the annihilator line `ξ⁰` of `S*M`. -/
local instance :
    IsManifold (𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ).prod 𝓘(ℝ, Fin 1 → ℝ)) 1
      (TotalSpace (Fin 1 → ℝ) fun z : cosphereBundle I M ↦
        annihilatorSpace 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ)
          (cosphereContactDistribution I M) z) :=
  IsManifold.of_le (n := ∞) (by simp)

/-- `C¹` charts on the half of `ξ⁰ ∖ 0` of positive multiples of `α_b`, stated directly so that
instance search does not descend through the smoothness levels of `S*M`. -/
local instance :
    IsManifold (𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ).prod 𝓘(ℝ, Fin 1 → ℝ)) 1
      (SmoothForm.isLocalDiffeomorph_symplectizationToAnnihilator
        (kerDistribution_mpullback_neg_liouvilleForm_cosphereBundle I M)
        (isContactDistribution_cosphereContactDistribution I M)).image :=
  TopologicalSpace.Opens.instIsManifoldSubtypeMem _

/-- `C¹` charts on the half of `ξ⁰ ∖ 0` of positive multiples of `α_g`, stated directly for the
same reason. -/
local instance :
    IsManifold (𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ).prod 𝓘(ℝ, Fin 1 → ℝ)) 1
      (SmoothForm.isLocalDiffeomorph_symplectizationToAnnihilator
        (kerDistribution_mpullback_liouvilleForm_cosphereBundle I M)
        (isContactDistribution_cosphereContactDistribution I M)).image :=
  TopologicalSpace.Opens.instIsManifoldSubtypeMem _

/-! ### The half of the boundary form `α_b` -/

variable (I M) in
/-- **The radial symplectomorphism of the punctured contact line of `S*M`.** The half of the
punctured annihilator line `ξ⁰ ∖ 0` of the contact structure of the unit cosphere bundle consisting
of the positive multiples `r (α_b)_z` of `α_b = -λ|S*M` is diffeomorphic to the punctured cotangent
bundle `T*M ∖ 0` by the radial map `r (α_b)_z ↦ r z`. It pulls `-λ` back to the tautological
one-form `θ` and `ω` back to `dθ`
(`TauCeti.CotangentBundle.mpullback_cosphereContactLineDiffeomorph_symplecticForm`). -/
def cosphereContactLineDiffeomorph :
    (SmoothForm.isLocalDiffeomorph_symplectizationToAnnihilator
        (kerDistribution_mpullback_neg_liouvilleForm_cosphereBundle I M)
        (isContactDistribution_cosphereContactDistribution I M)).image ≃ₘ⟮
      𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ).prod 𝓘(ℝ, Fin 1 → ℝ),
      I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ punctured I M :=
  (SmoothForm.symplectizationAnnihilatorDiffeomorph
    (kerDistribution_mpullback_neg_liouvilleForm_cosphereBundle I M)
    (isContactDistribution_cosphereContactDistribution I M)).symm.trans
    (cosphereSymplectizationDiffeomorph I M)

/-- The radial map sends `eᵗ (α_b)_z` to the covector `eᵗ z`. -/
@[simp]
theorem cosphereContactLineDiffeomorph_symplectizationAnnihilatorDiffeomorph
    (p : ℝ × cosphereBundle I M) :
    cosphereContactLineDiffeomorph I M
        (SmoothForm.symplectizationAnnihilatorDiffeomorph
          (kerDistribution_mpullback_neg_liouvilleForm_cosphereBundle I M)
          (isContactDistribution_cosphereContactDistribution I M) p) =
      cosphereSymplectizationDiffeomorph I M p := by
  simp [cosphereContactLineDiffeomorph]

/-- The inverse of the radial map sends a nonzero covector `q` to `‖q‖ (α_b)_(q / ‖q‖)`. -/
theorem coe_cosphereContactLineDiffeomorph_symm_apply (q : punctured I M) :
    ((cosphereContactLineDiffeomorph I M).symm q :
        TotalSpace (Fin 1 → ℝ) fun z ↦ annihilatorSpace _ (cosphereContactDistribution I M) z) =
      SmoothForm.symplectizationToAnnihilator _
        (kerDistribution_mpullback_neg_liouvilleForm_cosphereBundle I M)
        (Real.log ‖q.val.snd‖,
          ⟨normalize q.val, normalize_mem_cosphereBundle (mem_punctured.1 q.property)⟩) := by
  simp [cosphereContactLineDiffeomorph]

/-- **The radial map is exact.** The radial diffeomorphism from the `α_b` half of the punctured
contact line of `S*M` onto `T*M ∖ 0` pulls the primitive `-λ` of `ω` back to the tautological
one-form `θ`. -/
theorem mpullback_cosphereContactLineDiffeomorph_neg_liouvilleForm :
    SmoothForm.mpullback (cosphereContactLineDiffeomorph I M)
        (cosphereContactLineDiffeomorph I M).contMDiff
        (SmoothForm.mpullback (Subtype.val : punctured I M → CotangentBundle I M)
          contMDiff_subtypeVal (-liouvilleForm I M)) =
      SmoothForm.mpullback
        (Subtype.val : (SmoothForm.isLocalDiffeomorph_symplectizationToAnnihilator
          (kerDistribution_mpullback_neg_liouvilleForm_cosphereBundle I M)
          (isContactDistribution_cosphereContactDistribution I M)).image →
          TotalSpace (Fin 1 → ℝ) fun z ↦ annihilatorSpace _ (cosphereContactDistribution I M) z)
        contMDiff_subtypeVal
        (isContactDistribution_cosphereContactDistribution I M).annihilatorLiouvilleForm := by
  rw [cosphereContactLineDiffeomorph, SmoothForm.mpullback_trans,
    mpullback_cosphereSymplectizationDiffeomorph_neg_liouvilleForm,
    ← SmoothForm.mpullback_symplectizationAnnihilatorDiffeomorph_annihilatorLiouvilleForm
      (kerDistribution_mpullback_neg_liouvilleForm_cosphereBundle I M)
      (isContactDistribution_cosphereContactDistribution I M),
    SmoothForm.mpullback_symm_mpullback]

/-- **The radial map is symplectic.** The radial diffeomorphism from the `α_b` half of the
punctured contact line of `S*M` onto `T*M ∖ 0` pulls the canonical symplectic form `ω = -dλ` back
to the symplectic form `dθ` of the punctured contact line. -/
theorem mpullback_cosphereContactLineDiffeomorph_symplecticForm :
    SmoothForm.mpullback (cosphereContactLineDiffeomorph I M)
        (cosphereContactLineDiffeomorph I M).contMDiff
        (SmoothForm.mpullback (Subtype.val : punctured I M → CotangentBundle I M)
          contMDiff_subtypeVal (symplecticForm I M)) =
      SmoothForm.mpullback
        (Subtype.val : (SmoothForm.isLocalDiffeomorph_symplectizationToAnnihilator
          (kerDistribution_mpullback_neg_liouvilleForm_cosphereBundle I M)
          (isContactDistribution_cosphereContactDistribution I M)).image →
          TotalSpace (Fin 1 → ℝ) fun z ↦ annihilatorSpace _ (cosphereContactDistribution I M) z)
        contMDiff_subtypeVal
        (mextDerivₗ (𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ).prod 𝓘(ℝ, Fin 1 → ℝ)) 1
          (isContactDistribution_cosphereContactDistribution I M).annihilatorLiouvilleForm) := by
  rw [symplecticForm_eq_neg_mextDerivₗ, ← map_neg, ← SmoothForm.mextDerivₗ_mpullback,
    ← SmoothForm.mextDerivₗ_mpullback, mpullback_cosphereContactLineDiffeomorph_neg_liouvilleForm,
    SmoothForm.mextDerivₗ_mpullback]

/-! ### The half of the opposite form `α_g` -/

variable (I M) in
/-- **The radial anti-symplectomorphism of the punctured contact line of `S*M`.** The half of the
punctured annihilator line `ξ⁰ ∖ 0` of the contact structure of the unit cosphere bundle consisting
of the positive multiples `r (α_g)_z` of `α_g = λ|S*M` is diffeomorphic to the punctured cotangent
bundle `T*M ∖ 0` by the radial map `r (α_g)_z ↦ r z`. It pulls `λ` back to the tautological one-form
`θ` and `-ω` back to `dθ`
(`TauCeti.CotangentBundle.mpullback_cosphereContactLineNegDiffeomorph_neg_symplecticForm`). -/
def cosphereContactLineNegDiffeomorph :
    (SmoothForm.isLocalDiffeomorph_symplectizationToAnnihilator
        (kerDistribution_mpullback_liouvilleForm_cosphereBundle I M)
        (isContactDistribution_cosphereContactDistribution I M)).image ≃ₘ⟮
      𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ).prod 𝓘(ℝ, Fin 1 → ℝ),
      I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ punctured I M :=
  (SmoothForm.symplectizationAnnihilatorDiffeomorph
    (kerDistribution_mpullback_liouvilleForm_cosphereBundle I M)
    (isContactDistribution_cosphereContactDistribution I M)).symm.trans
    (cosphereSymplectizationDiffeomorph I M)

/-- The radial map sends `eᵗ (α_g)_z` to the covector `eᵗ z`. -/
@[simp]
theorem cosphereContactLineNegDiffeomorph_symplectizationAnnihilatorDiffeomorph
    (p : ℝ × cosphereBundle I M) :
    cosphereContactLineNegDiffeomorph I M
        (SmoothForm.symplectizationAnnihilatorDiffeomorph
          (kerDistribution_mpullback_liouvilleForm_cosphereBundle I M)
          (isContactDistribution_cosphereContactDistribution I M) p) =
      cosphereSymplectizationDiffeomorph I M p := by
  simp [cosphereContactLineNegDiffeomorph]

/-- The inverse of the radial map sends a nonzero covector `q` to `‖q‖ (α_g)_(q / ‖q‖)`. -/
theorem coe_cosphereContactLineNegDiffeomorph_symm_apply (q : punctured I M) :
    ((cosphereContactLineNegDiffeomorph I M).symm q :
        TotalSpace (Fin 1 → ℝ) fun z ↦ annihilatorSpace _ (cosphereContactDistribution I M) z) =
      SmoothForm.symplectizationToAnnihilator _
        (kerDistribution_mpullback_liouvilleForm_cosphereBundle I M)
        (Real.log ‖q.val.snd‖,
          ⟨normalize q.val, normalize_mem_cosphereBundle (mem_punctured.1 q.property)⟩) := by
  simp [cosphereContactLineNegDiffeomorph]

/-- **The opposite radial map is exact for `λ`.** The radial diffeomorphism from the `α_g` half of
the punctured contact line of `S*M` onto `T*M ∖ 0` pulls the Liouville form `λ` back to the
tautological one-form `θ`. -/
theorem mpullback_cosphereContactLineNegDiffeomorph_liouvilleForm :
    SmoothForm.mpullback (cosphereContactLineNegDiffeomorph I M)
        (cosphereContactLineNegDiffeomorph I M).contMDiff
        (SmoothForm.mpullback (Subtype.val : punctured I M → CotangentBundle I M)
          contMDiff_subtypeVal (liouvilleForm I M)) =
      SmoothForm.mpullback
        (Subtype.val : (SmoothForm.isLocalDiffeomorph_symplectizationToAnnihilator
          (kerDistribution_mpullback_liouvilleForm_cosphereBundle I M)
          (isContactDistribution_cosphereContactDistribution I M)).image →
          TotalSpace (Fin 1 → ℝ) fun z ↦ annihilatorSpace _ (cosphereContactDistribution I M) z)
        contMDiff_subtypeVal
        (isContactDistribution_cosphereContactDistribution I M).annihilatorLiouvilleForm := by
  rw [cosphereContactLineNegDiffeomorph, SmoothForm.mpullback_trans,
    mpullback_cosphereSymplectizationDiffeomorph_liouvilleForm,
    ← SmoothForm.mpullback_symplectizationAnnihilatorDiffeomorph_annihilatorLiouvilleForm
      (kerDistribution_mpullback_liouvilleForm_cosphereBundle I M)
      (isContactDistribution_cosphereContactDistribution I M),
    SmoothForm.mpullback_symm_mpullback]

/-- **The opposite radial map is anti-symplectic.** The radial diffeomorphism from the `α_g` half
of the punctured contact line of `S*M` onto `T*M ∖ 0` pulls `-ω = dλ` back to the symplectic form
`dθ` of the punctured contact line, so it pulls `ω` back to `-dθ`. -/
theorem mpullback_cosphereContactLineNegDiffeomorph_neg_symplecticForm :
    SmoothForm.mpullback (cosphereContactLineNegDiffeomorph I M)
        (cosphereContactLineNegDiffeomorph I M).contMDiff
        (SmoothForm.mpullback (Subtype.val : punctured I M → CotangentBundle I M)
          contMDiff_subtypeVal (-symplecticForm I M)) =
      SmoothForm.mpullback
        (Subtype.val : (SmoothForm.isLocalDiffeomorph_symplectizationToAnnihilator
          (kerDistribution_mpullback_liouvilleForm_cosphereBundle I M)
          (isContactDistribution_cosphereContactDistribution I M)).image →
          TotalSpace (Fin 1 → ℝ) fun z ↦ annihilatorSpace _ (cosphereContactDistribution I M) z)
        contMDiff_subtypeVal
        (mextDerivₗ (𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ).prod 𝓘(ℝ, Fin 1 → ℝ)) 1
          (isContactDistribution_cosphereContactDistribution I M).annihilatorLiouvilleForm) := by
  rw [symplecticForm_eq_neg_mextDerivₗ, neg_neg, ← SmoothForm.mextDerivₗ_mpullback,
    ← SmoothForm.mextDerivₗ_mpullback, mpullback_cosphereContactLineNegDiffeomorph_liouvilleForm,
    SmoothForm.mextDerivₗ_mpullback]

end CotangentBundle

end TauCeti
