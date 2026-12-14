/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.Translate
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Lift
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville

/-!
# Fibrewise translation and dilation of a cotangent bundle

This file records how two families of fibre-preserving diffeomorphisms of the cotangent bundle
`T*M = TauCeti.CotangentBundle I M` act on its Liouville form `λ` and on its canonical symplectic
form `ω = -dλ`. Both cover the identity of `M`, and both are instances of general vector-bundle
constructions.

* The **fibre translation** by a smooth one-form `α` on `M`, `τ_α(p) = p + α_x` for a covector `p`
  over `x`: this is `TauCeti.vectorBundleTranslateDiffeomorph` for the section of `T*M` defined by
  `α`. It satisfies `τ_α^*λ = λ + π^*α` and `τ_α^*ω = ω - π^*dα`, where `π : T*M → M` is the
  bundle projection. Hence `τ_α` preserves `ω` exactly when `α` is closed
  (`TauCeti.CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_symplecticForm_eq_self_iff`),
  and preserves `λ` exactly when `α = 0`
  (`TauCeti.CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_liouvilleForm_eq_self_iff`).
  Pointwise, `τ_α` preserves `ω` at every covector over a point where `dα` vanishes:
  `TauCeti.CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_symplecticForm_apply_eq_self`
* The **fibre dilation** by a nonzero real number `c`, `p ↦ c • p`
  (`TauCeti.CotangentBundle.fiberDilation`): this is `TauCeti.vectorBundleScalarDiffeomorph` for
  the constant function `c`. It satisfies
  `(c •)^*λ = c • λ` and `(c •)^*ω = c • ω`. For `c = -1` this is the fibre negation
  `TauCeti.CotangentBundle.fiberNeg`, which reverses both `λ` and `ω`; for `c = e^t` it is the
  time-`t` map of the radial Liouville flow.

Composing a fibre translation with a cotangent lift gives the affine symplectomorphisms of
cotangent bundles. For a diffeomorphism `h : M → N` and a one-form `α` on `N`, the cotangent lift of
`h` followed by `τ_α` pulls `λ_N` back to `λ_M + π^*(h^*α)`
(`Diffeomorph.mpullback_cotangent_trans_vectorBundleTranslateDiffeomorph_liouvilleForm`),
hence pulls `ω_N` back to `ω_M` when `α` is closed
(`Diffeomorph.mpullback_cotangent_trans_vectorBundleTranslateDiffeomorph_symplecticForm`).
A fibre translation alone is never a cotangent lift unless it is the identity: cotangent lifts of
diffeomorphisms, and cotangent maps of local diffeomorphisms, preserve `λ`, while `τ_α` does not
for `α ≠ 0` (`Diffeomorph.cotangent_ne_vectorBundleTranslateDiffeomorph`,
`IsLocalDiffeomorph.cotangent_ne_vectorBundleTranslateDiffeomorph`). So a fibre translation by a
closed nonzero one-form is a symplectomorphism that is not a cotangent lift.

The cotangent projection pulls forms back injectively, because it has the zero section as a
smooth right inverse (`TauCeti.SmoothForm.mpullback_proj_injective`); this turns the identity
`τ_α^*ω = ω - π^*dα` into the closedness criterion.
These maps are the global versions of the linear-model maps `TauCeti.cotangentFiberNeg` and
`TauCeti.cotangentFiberTranslate`; the latter translates by `-σ`, following the magnetic
convention, whereas `τ_α` translates by `+α`.

## Main declarations

* `TauCeti.CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_liouvilleForm` and
  `TauCeti.CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_symplecticForm`.
* `TauCeti.CotangentBundle.mpullback_vectorBundleScalarDiffeomorph_liouvilleForm` and
  `TauCeti.CotangentBundle.mpullback_vectorBundleScalarDiffeomorph_symplecticForm`.
* `TauCeti.CotangentBundle.fiberDilation`: the fibre dilation `p ↦ c • p` by a constant `c ≠ 0`,
  and `TauCeti.CotangentBundle.mpullback_fiberDilation_symplecticForm`: it rescales `ω` by `c`.
* `TauCeti.CotangentBundle.fiberNeg`: the fibre negation `ν(q, p) = (q, -p)`, and
  `TauCeti.CotangentBundle.mpullback_fiberNeg_symplecticForm`: it is anti-symplectic.
* `Diffeomorph.mpullback_cotangent_trans_vectorBundleTranslateDiffeomorph_liouvilleForm` and
  `Diffeomorph.mpullback_cotangent_trans_vectorBundleTranslateDiffeomorph_symplecticForm`: a
  cotangent lift followed by a fibre translation.
* `Diffeomorph.cotangent_ne_vectorBundleTranslateDiffeomorph` and
  `IsLocalDiffeomorph.cotangent_ne_vectorBundleTranslateDiffeomorph`: a fibre translation by a
  nonzero one-form is not a cotangent lift.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 2.
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.2.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

namespace CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Action on the Liouville form -/

section Liouville

variable [IsManifold I 2 M]

/-- **Fibre translation shifts the Liouville form.** Translating the fibres of the cotangent bundle
by a one-form `α` pulls the Liouville form back to `λ + π^*α`. -/
theorem mpullback_vectorBundleTranslateDiffeomorph_liouvilleForm (α : SmoothForm I M ℝ 1) :
    SmoothForm.mpullback _
        (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α)
          (SmoothForm.degreeOneEquiv α).contMDiff).contMDiff (liouvilleForm I M) =
      liouvilleForm I M +
        SmoothForm.mpullback (TotalSpace.proj : CotangentBundle I M → M) (contMDiff_proj _) α := by
  apply Subtype.ext
  funext z
  ext v
  rw [mpullback_liouvilleForm_apply_of_proj_eq (vectorBundleTranslateDiffeomorph _ _).contMDiff
      (fun _ ↦ by simp), vectorBundleTranslateDiffeomorph_apply]
  simp [Fin.fin_one_eq_zero, Matrix.vec_single_eq_const]

/-- **Fibre dilation rescales the Liouville form.** Multiplying the fibres of the cotangent bundle
by a nonzero real number `c` pulls the Liouville form back to `c • λ`. -/
theorem mpullback_vectorBundleScalarDiffeomorph_liouvilleForm {c : ℝ} (hc : c ≠ 0) :
    SmoothForm.mpullback _
        (vectorBundleScalarDiffeomorph (I := I) (F := E →L[ℝ] ℝ)
          (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
          (fun _ ↦ c) (contMDiff_const (n := ∞)) fun _ ↦ hc).contMDiff (liouvilleForm I M) =
      c • liouvilleForm I M := by
  apply Subtype.ext
  funext z
  ext v
  rw [mpullback_liouvilleForm_apply_of_proj_eq (vectorBundleScalarDiffeomorph _ _ _).contMDiff
      (fun _ ↦ by simp), vectorBundleScalarDiffeomorph_apply]
  simp

/-- **Fibre translation preserves the Liouville form only when trivial.** Translating the fibres of
the cotangent bundle by a one-form `α` preserves the Liouville form exactly when `α = 0`. -/
theorem mpullback_vectorBundleTranslateDiffeomorph_liouvilleForm_eq_self_iff
    (α : SmoothForm I M ℝ 1) :
    SmoothForm.mpullback _
        (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α)
          (SmoothForm.degreeOneEquiv α).contMDiff).contMDiff (liouvilleForm I M) =
      liouvilleForm I M ↔ α = 0 := by
  rw [mpullback_vectorBundleTranslateDiffeomorph_liouvilleForm, add_eq_left,
    map_eq_zero_iff _ SmoothForm.mpullback_proj_injective]

end Liouville

/-! ### Action on the canonical symplectic form -/

section Symplectic

variable [IsManifold I ∞ M]

/-- **Fibre translation shifts the canonical symplectic form.** Translating the fibres of the
cotangent bundle by a one-form `α` pulls the canonical symplectic form back to `ω - π^*dα`. -/
theorem mpullback_vectorBundleTranslateDiffeomorph_symplecticForm (α : SmoothForm I M ℝ 1) :
    SmoothForm.mpullback _
        (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α)
          (SmoothForm.degreeOneEquiv α).contMDiff).contMDiff (symplecticForm I M) =
      symplecticForm I M -
        SmoothForm.mpullback (TotalSpace.proj : CotangentBundle I M → M) (contMDiff_proj _)
          (mextDerivₗ I 1 α) := by
  rw [symplecticForm_eq_neg_mextDerivₗ, map_neg, ← SmoothForm.mextDerivₗ_mpullback,
    mpullback_vectorBundleTranslateDiffeomorph_liouvilleForm, map_add,
    SmoothForm.mextDerivₗ_mpullback, neg_add, sub_eq_add_neg]

/-- **Fibre dilation rescales the canonical symplectic form.** Multiplying the fibres of the
cotangent bundle by a nonzero real number `c` pulls the canonical symplectic form back to `c • ω`.
In particular the fibre negation reverses `ω`. -/
theorem mpullback_vectorBundleScalarDiffeomorph_symplecticForm {c : ℝ} (hc : c ≠ 0) :
    SmoothForm.mpullback _
        (vectorBundleScalarDiffeomorph (I := I) (F := E →L[ℝ] ℝ)
          (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
          (fun _ ↦ c) (contMDiff_const (n := ∞)) fun _ ↦ hc).contMDiff (symplecticForm I M) =
      c • symplecticForm I M := by
  rw [symplecticForm_eq_neg_mextDerivₗ, map_neg, ← SmoothForm.mextDerivₗ_mpullback,
    mpullback_vectorBundleScalarDiffeomorph_liouvilleForm hc, map_smul, smul_neg]

variable (I M) in
/-- The fibre dilation `(q, p) ↦ (q, c • p)` of the cotangent bundle by a nonzero real number `c`:
the fibre rescaling `TauCeti.vectorBundleScalarDiffeomorph` by the constant `c`. -/
def fiberDilation {c : ℝ} (hc : c ≠ 0) :
    CotangentBundle I M ≃ₘ⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ CotangentBundle I M :=
  vectorBundleScalarDiffeomorph (I := I) (F := E →L[ℝ] ℝ)
    (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (fun _ ↦ c) (contMDiff_const (n := ∞))
    fun _ ↦ hc

@[simp]
theorem fiberDilation_apply {c : ℝ} (hc : c ≠ 0) (p : CotangentBundle I M) :
    fiberDilation I M hc p = ⟨p.proj, c • p.snd⟩ := by
  simp [fiberDilation]

/-- The inverse of the fibre dilation by `c` is the fibre dilation by `c⁻¹`. -/
@[simp]
theorem fiberDilation_symm {c : ℝ} (hc : c ≠ 0) :
    (fiberDilation I M hc).symm = fiberDilation I M (inv_ne_zero hc) :=
  Diffeomorph.ext fun _ ↦ by simp [fiberDilation, vectorBundleScalarDiffeomorph_symm]

/-- **Fibre dilation rescales the canonical symplectic form**, `(c •)^* ω = c • ω`
(`TauCeti.CotangentBundle.mpullback_vectorBundleScalarDiffeomorph_symplecticForm`). -/
theorem mpullback_fiberDilation_symplecticForm {c : ℝ} (hc : c ≠ 0) :
    SmoothForm.mpullback _ (fiberDilation I M hc).contMDiff (symplecticForm I M) =
      c • symplecticForm I M :=
  mpullback_vectorBundleScalarDiffeomorph_symplecticForm hc

variable (I M) in
/-- The fibre negation `(q, p) ↦ (q, -p)` of the cotangent bundle, the fibre dilation by `-1`. -/
def fiberNeg : CotangentBundle I M ≃ₘ⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯
    CotangentBundle I M :=
  vectorBundleScalarDiffeomorph (I := I) (F := E →L[ℝ] ℝ)
    (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (fun _ ↦ (-1 : ℝ)) (contMDiff_const (n := ∞))
    fun _ ↦ neg_ne_zero.2 one_ne_zero

variable (I M) in
/-- The fibre negation is the fibre rescaling by the constant `-1`. -/
theorem fiberNeg_def :
    fiberNeg I M = vectorBundleScalarDiffeomorph (I := I) (F := E →L[ℝ] ℝ)
      (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (fun _ ↦ (-1 : ℝ)) (contMDiff_const (n := ∞))
      fun _ ↦ neg_ne_zero.2 one_ne_zero :=
  (rfl)

@[simp]
theorem fiberNeg_apply (p : CotangentBundle I M) : fiberNeg I M p = ⟨p.proj, -p.snd⟩ := by
  simp [fiberNeg]

/-- The fibre negation is an involution. -/
@[simp]
theorem fiberNeg_symm : (fiberNeg I M).symm = fiberNeg I M :=
  Diffeomorph.ext fun p ↦ by simp [fiberNeg, vectorBundleScalarDiffeomorph_symm]

/-- **The fibre negation is anti-symplectic**: it pulls the canonical symplectic form back to its
negative, `ν^* ω = -ω`. -/
theorem mpullback_fiberNeg_symplecticForm :
    SmoothForm.mpullback _ (fiberNeg I M).contMDiff (symplecticForm I M) = -symplecticForm I M := by
  rw [fiberNeg, mpullback_vectorBundleScalarDiffeomorph_symplecticForm (neg_ne_zero.2 one_ne_zero)]
  ext x v
  simp

/-- **Fibre translation by a closed one-form is symplectic.** Translating the fibres of the
cotangent bundle by a one-form `α` preserves the canonical symplectic form exactly when `α` is
closed. -/
theorem mpullback_vectorBundleTranslateDiffeomorph_symplecticForm_eq_self_iff
    (α : SmoothForm I M ℝ 1) :
    SmoothForm.mpullback _
        (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α)
          (SmoothForm.degreeOneEquiv α).contMDiff).contMDiff (symplecticForm I M) =
      symplecticForm I M ↔ α.IsClosed := by
  rw [mpullback_vectorBundleTranslateDiffeomorph_symplecticForm, sub_eq_self,
    map_eq_zero_iff _ SmoothForm.mpullback_proj_injective, SmoothForm.isClosed_def,
    ← mextDerivₗ_apply I 1 α, ZeroMemClass.coe_eq_zero]

/-- **Fibre translation preserves the canonical symplectic form where the one-form is closed.** At
a covector over a point where the exterior derivative of `α` vanishes, translating the fibres of
the cotangent bundle by `α` pulls the canonical symplectic form back to itself. -/
theorem mpullback_vectorBundleTranslateDiffeomorph_symplecticForm_apply_eq_self
    (α : SmoothForm I M ℝ 1) {z : CotangentBundle I M} (hz : (mextDerivₗ I 1 α).val z.proj = 0) :
    (SmoothForm.mpullback _
        (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α)
          (SmoothForm.degreeOneEquiv α).contMDiff).contMDiff (symplecticForm I M)).val z =
      (symplecticForm I M).val z := by
  have hd : mextDeriv α.val z.proj = 0 := by simpa using hz
  rw [mpullback_vectorBundleTranslateDiffeomorph_symplecticForm]
  ext v
  simp [SmoothForm.coe_mpullback, mpullback_apply, hd]

end Symplectic

end CotangentBundle

end TauCeti

/-! ### Cotangent lifts followed by fibre translations -/

namespace Diffeomorph

open TauCeti TauCeti.CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- **A cotangent lift followed by a fibre translation shifts the Liouville form.** For a smooth
diffeomorphism `h : M → N` and a one-form `α` on `N`, the cotangent lift of `h` followed by the
translation of the fibres of `T*N` by `α` pulls the Liouville form of `T*N` back to
`λ_M + π^*(h^*α)`. -/
theorem mpullback_cotangent_trans_vectorBundleTranslateDiffeomorph_liouvilleForm
    [IsManifold I 2 M] [IsManifold J 2 N] (h : M ≃ₘ⟮I, J⟯ N) (α : SmoothForm J N ℝ 1) :
    SmoothForm.mpullback _ (h.cotangent.trans (vectorBundleTranslateDiffeomorph
        (SmoothForm.degreeOneEquiv α) (SmoothForm.degreeOneEquiv α).contMDiff)).contMDiff
        (liouvilleForm J N) =
      liouvilleForm I M +
        SmoothForm.mpullback (TotalSpace.proj : CotangentBundle I M → M) (contMDiff_proj _)
          (SmoothForm.mpullback h h.contMDiff α) := by
  simp only [coe_trans]
  rw [← SmoothForm.mpullback_mpullback _ _ h.cotangent.contMDiff
      (vectorBundleTranslateDiffeomorph _ (SmoothForm.degreeOneEquiv α).contMDiff).contMDiff,
    mpullback_vectorBundleTranslateDiffeomorph_liouvilleForm, map_add,
    mpullback_cotangent_liouvilleForm, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback]
  -- The cotangent lift covers `h`, so pulling back along `π_N ∘ T*h` is pulling back along
  -- `h ∘ π_M`.
  have hcomm : (TotalSpace.proj ∘ h.cotangent) = h ∘ TotalSpace.proj :=
    funext (proj_cotangent h)
  simp only [hcomm]

/-- **A cotangent lift followed by a closed fibre translation is symplectic.** For a smooth
diffeomorphism `h : M → N` and a closed one-form `α` on `N`, the cotangent lift of `h` followed by
the translation of the fibres of `T*N` by `α` pulls the canonical symplectic form of `T*N` back to
that of `T*M`. -/
theorem mpullback_cotangent_trans_vectorBundleTranslateDiffeomorph_symplecticForm
    [IsManifold I ∞ M] [IsManifold J ∞ N] (h : M ≃ₘ⟮I, J⟯ N) {α : SmoothForm J N ℝ 1}
    (hα : α.IsClosed) :
    SmoothForm.mpullback _ (h.cotangent.trans (vectorBundleTranslateDiffeomorph
        (SmoothForm.degreeOneEquiv α) (SmoothForm.degreeOneEquiv α).contMDiff)).contMDiff
        (symplecticForm J N) = symplecticForm I M := by
  simp only [coe_trans]
  -- The translation by the closed form `α` preserves `ω`, and so does the cotangent lift.
  rw [← SmoothForm.mpullback_mpullback _ _ h.cotangent.contMDiff
      (vectorBundleTranslateDiffeomorph _ (SmoothForm.degreeOneEquiv α).contMDiff).contMDiff,
    (mpullback_vectorBundleTranslateDiffeomorph_symplecticForm_eq_self_iff α).2 hα,
    mpullback_cotangent_symplecticForm h]

end Diffeomorph

/-! ### Fibre translations are not cotangent lifts -/

namespace IsLocalDiffeomorph

open TauCeti TauCeti.CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- **A nonzero fibre translation is not a cotangent map.** Translating the fibres of the cotangent
bundle by a nonzero one-form `α` is not the cotangent map of any smooth local diffeomorphism of `M`:
cotangent maps preserve the Liouville form, and the translation by `α` does not. -/
theorem cotangent_ne_vectorBundleTranslateDiffeomorph {f : M → M}
    (hf : IsLocalDiffeomorph I I ∞ f) {α : SmoothForm I M ℝ 1} (hα : α ≠ 0) :
    hf.cotangent ≠ vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α)
      (SmoothForm.degreeOneEquiv α).contMDiff := by
  intro heq
  refine hα ((mpullback_vectorBundleTranslateDiffeomorph_liouvilleForm_eq_self_iff α).1 ?_)
  refine Eq.trans ?_ hf.mpullback_cotangent_liouvilleForm
  congr 2
  exact heq.symm

end IsLocalDiffeomorph

namespace Diffeomorph

open TauCeti TauCeti.CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- **A nonzero fibre translation is not a cotangent lift.** Translating the fibres of the
cotangent bundle by a nonzero one-form `α` is not the cotangent lift of any smooth diffeomorphism
of `M`: cotangent lifts preserve the Liouville form, and the translation by `α` does not. -/
theorem cotangent_ne_vectorBundleTranslateDiffeomorph (h : M ≃ₘ⟮I, I⟯ M)
    {α : SmoothForm I M ℝ 1} (hα : α ≠ 0) :
    h.cotangent ≠ vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α)
      (SmoothForm.degreeOneEquiv α).contMDiff := fun heq ↦
  h.isLocalDiffeomorph.cotangent_ne_vectorBundleTranslateDiffeomorph hα <| by
    rw [← coe_cotangent, heq]

end Diffeomorph
