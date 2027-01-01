/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.RepresentationFinite
public import TauCeti.Examples.RepresentationTheory.Species.QuaternionPlane
public import TauCeti.LinearAlgebra.Matrix.Triangular.Column
import TauCeti.CategoryTheory.Preadditive.Indecomposable

/-!
# Infinite representation type of the real–quaternion triangular ring

Each real slope `t` gives a column module for the ring of matrices `[[ℝ, 0], [ℍ, ℍ]]`.
The first coordinate ranges over the plane spanned by `1` and `i + t j`, the second
over all quaternions. The dimension vector is `(2, 1)`. The endomorphism ring is
complex and there are no nonzero maps between modules of different slopes.
Thus these finitely generated indecomposable left modules witness infinite
representation type directly.

## Reference

V. Dlab and C. M. Ringel, *Real subspaces of a quaternion vector space*, §1 and
Lemma 3, p. 1239. We use left modules, so right multipliers describe morphisms.
-/

public noncomputable section

open CategoryTheory
open scoped Matrix.Module Quaternion

namespace TauCeti

open TauCeti.Quaternion

/-- The lower triangular quaternion matrices with real upper left entry. -/
abbrev RealQuaternionRing := ↥(lowerTriangularScalarCornerSubalgebra ℝ ℍ[ℝ])

/-- The column module with first coordinate in the complex plane of slope `t`. -/
abbrev realQuaternionModule (t : ℝ) : ModuleCat RealQuaternionRing :=
  ModuleCat.of RealQuaternionRing (complexPlaneEmbedding t).range.toSubmodule.triangularColumn

/-- The spans of the two coordinate images of `realQuaternionModule t` have dimensions
`2` over the reals and `1` over the quaternions, respectively. -/
theorem realQuaternionModule_dimensionVector (t : ℝ) :
    (Module.finrank ℝ (Submodule.span ℝ (Set.range (fun v : realQuaternionModule t ↦ v.val 0))),
      Module.finrank ℍ[ℝ]
        (Submodule.span ℍ[ℝ] (Set.range (fun v : realQuaternionModule t ↦ v.val 1)))) = (2, 1) := by
  let U := (complexPlaneEmbedding t).range.toSubmodule
  rw [U.range_triangularColumn_fst, U.range_triangularColumn_snd,
    Submodule.span_eq, Submodule.span_univ]
  simp [U]

/-- Every column module in the family is finitely generated over the triangular ring. -/
theorem finite_realQuaternionModule (t : ℝ) :
    Module.Finite RealQuaternionRing (realQuaternionModule t) := by
  let : Module.Finite ℝ (complexPlaneEmbedding t).range.toSubmodule :=
    Module.finite_of_finrank_pos (by simp)
  exact Submodule.finite_triangularColumn _

/-- The complex plane acts by right multiplication on both coordinates. -/
def realQuaternionEndEquiv (t : ℝ) : End (realQuaternionModule t) ≃+* ℂ :=
  let S := (complexPlaneEmbedding t).range
  let e := (Subalgebra.equivOfEq _ S S.rightOrder_toSubmodule).trans
    (AlgEquiv.ofInjective (complexPlaneEmbedding t) (complexPlaneEmbedding t).injective).symm
  (ModuleCat.endRingEquiv _).trans <| S.toSubmodule.triangularColumnEndEquiv.trans <|
    (RingEquiv.op e.toRingEquiv).trans (RingEquiv.toOpposite ℂ).symm

-- Compute the coordinate before simplification reduces the bundled morphism.
@[simp↓]
theorem realQuaternionEndEquiv_symm_apply (t : ℝ) (z : ℂ) (v : realQuaternionModule t)
    (i : Fin 2) :
    (((realQuaternionEndEquiv t).symm z).asHom.hom v).val i =
      v.val i * complexPlaneEmbedding t z := by
  -- Cancel the first equivalence before computing the right multiplier.
  unfold realQuaternionEndEquiv
  rw [← ModuleCat.endRingEquiv_apply, RingEquiv.symm_trans_apply, RingEquiv.apply_symm_apply]
  rw [RingEquiv.symm_trans_apply, Submodule.triangularColumnEndEquiv_symm_apply]
  simp

@[simp]
theorem realQuaternionEndEquiv_apply (t : ℝ) (f : End (realQuaternionModule t)) :
    complexPlaneEmbedding t (realQuaternionEndEquiv t f) =
      (f.asHom.hom (complexPlaneEmbedding t).range.toSubmodule.triangularColumnUnit).val 1 := by
  obtain ⟨z, rfl⟩ := (realQuaternionEndEquiv t).symm.surjective f
  rw [RingEquiv.apply_symm_apply, realQuaternionEndEquiv_symm_apply]
  simp

/-- The endomorphism ring is a field, so the module is indecomposable. -/
theorem indecomposable_realQuaternionModule (t : ℝ) : Indecomposable (realQuaternionModule t) :=
  let := (realQuaternionEndEquiv t).symm.isLocalRing
  indecomposable_of_isLocalRing_end

/-- Even a nonzero morphism between two members forces the slopes to agree. -/
theorem eq_of_realQuaternionModule_hom_ne_zero {t s : ℝ}
    {f : realQuaternionModule t ⟶ realQuaternionModule s} (hf : f ≠ 0) : t = s :=
  complexPlaneEmbedding_range_le_iff.mp <|
    (complexPlaneEmbedding s).le_range_of_triangularColumn_hom_ne_zero
      (U := (complexPlaneEmbedding t).range.toSubmodule) (complexPlaneEmbedding t).range.one_mem
      (f := f.hom) (fun h ↦ hf (ModuleCat.hom_ext h))

/-- The parameter classifies the family up to isomorphism. -/
@[simp]
theorem nonempty_iso_realQuaternionModule_iff {t s : ℝ} :
    Nonempty (realQuaternionModule t ≅ realQuaternionModule s) ↔ t = s := by
  constructor
  · rintro ⟨e⟩
    apply eq_of_realQuaternionModule_hom_ne_zero (f := e.hom)
    intro he
    apply (indecomposable_realQuaternionModule t).1
    rw [Limits.IsZero.iff_id_eq_zero, ← e.hom_inv_id, he, Limits.zero_comp]
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- There are infinitely many isomorphism classes of finitely generated
indecomposable left modules over the real–quaternion triangular ring. -/
theorem realQuaternion_infiniteType :
    ¬ IsRepresentationFinite.{0} RealQuaternionRing := by
  rw [isRepresentationFinite_iff]
  intro h
  let P : ObjectProperty (ModuleCat.{0} RealQuaternionRing) :=
    fun M ↦ Module.Finite RealQuaternionRing M ∧ Indecomposable M
  let F : ℝ → P.FullSubcategory := fun t ↦ ⟨realQuaternionModule t,
    finite_realQuaternionModule t, indecomposable_realQuaternionModule t⟩
  have hi : Function.Injective (fun t ↦ toSkeleton (F t)) := fun _ _ he ↦
    nonempty_iso_realQuaternionModule_iff.mp ⟨P.ι.mapIso (Skeleton.isoOfEq he)⟩
  have : Finite ℝ := Finite.of_injective _ hi
  exact not_finite ℝ

end TauCeti
