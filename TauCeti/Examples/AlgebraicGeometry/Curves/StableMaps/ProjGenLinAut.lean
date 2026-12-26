/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.GeneralLinear
public import TauCeti.Examples.AlgebraicGeometry.Curves.StableMaps.ProjectiveLine
-- Non-public: `Matrix.ProjGenLinGroup.mk_transvection_injective` is used in a proof only.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Transvection.Basic

/-!
# `PGL₂` acting on a constant map from the projective line

Over a commutative ring `k`, the automorphisms of a constant map from `ℙ¹_k` with no markings are
those of the source curve (`TauCeti.AlgebraicGeometry.PrestableMap.autConstMulEquiv`), and
`PGL₂(k)` acts faithfully on `ℙ¹_k` over `Spec k`
(`Matrix.ProjGenLinGroup.symmetricAlgebraAut_fin_two_injective`). So `PGL₂(k)` embeds in the
automorphism group of the constant map. Over an infinite commutative ring this group is infinite:
the transvections `[[1, a], [0, 1]]` give pairwise distinct classes in `PGL₂(k)`
(`Matrix.ProjGenLinGroup.mk_transvection_injective`).
-/

public section

namespace TauCeti.Examples.StableMapsProjectiveLine

open _root_.CategoryTheory _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.projectiveLine

universe u

noncomputable section

variable (k : Type u) [CommRing k]

/-- `PGL₂(k)` acting on the projective line with no markings, as automorphisms of the pointed
prestable family. -/
def projGenLinAutFamily :
    Matrix.ProjGenLinGroup (Fin 2) k →* Aut (projectiveLinePointedPrestableFamily k) where
  toFun g := .of <| PointedPrestableFamily.isoMk
    (projectiveLineFamilyTotalIso k ≪≫
      (Matrix.ProjGenLinGroup.symmetricAlgebraAut k (Fin 2) g).asIso ≪≫
      (projectiveLineFamilyTotalIso k).symm)
    (by
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
      rw [← projectiveLineFamilyTotalIso_hom_over, Iso.inv_hom_id_assoc,
        SymmetricAlgebra.over_eq_projToSpec,
        Matrix.ProjGenLinGroup.symmetricAlgebraAut_hom_projToSpec])
    fun i ↦ i.elim0
  map_one' := Aut.ext (Iso.ext (PointedPrestableFamily.hom_ext (by simp)))
  map_mul' g h := Aut.ext (Iso.ext (PointedPrestableFamily.hom_ext (by simp)))

/-- The automorphism of the total space given by `projGenLinAutFamily` is the projective scheme
action, read through the identification of the total space with `ℙ¹_k`. -/
@[simp]
theorem projGenLinAutFamily_hom_hom (g : Matrix.ProjGenLinGroup (Fin 2) k) :
    (projGenLinAutFamily k g).asIso.hom.hom = (projectiveLineFamilyTotalIso k).hom ≫
      (Matrix.ProjGenLinGroup.symmetricAlgebraAut k (Fin 2) g).asIso.hom ≫
        (projectiveLineFamilyTotalIso k).inv := by
  simp only [projGenLinAutFamily, MonoidHom.coe_mk, OneHom.coe_mk,
    PointedPrestableFamily.isoMk_hom_hom, Iso.trans_hom, Iso.symm_hom]

/-- The action of `PGL₂(k)` on the pointed projective line is faithful. -/
theorem projGenLinAutFamily_injective : Function.Injective (projGenLinAutFamily k) := by
  refine (injective_iff_map_eq_one _).2 fun g hg ↦
    Matrix.ProjGenLinGroup.symmetricAlgebraAut_fin_two_injective k ?_
  refine Aut.ext (Iso.ext ?_)
  have h := congr(($hg).asIso.hom.hom)
  rw [projGenLinAutFamily_hom_hom] at h
  simpa using congr((projectiveLineFamilyTotalIso k).inv ≫ $h ≫
    (projectiveLineFamilyTotalIso k).hom)

/-- **`PGL₂(k)` embeds in the automorphism group of a constant map from `ℙ¹_k` with no
markings**, over any commutative ring `k` and for any target. -/
example {V : Scheme.{u}} {q : V ⟶ Spec (.of k)} (σ : Spec (.of k) ⟶ V) (hσ : σ ≫ q = 𝟙 _) :
    ∃ φ : Matrix.ProjGenLinGroup (Fin 2) k →*
        Aut (PrestableMap.const (projectiveLinePointedPrestableFamily k) σ hσ),
      Function.Injective φ :=
  let e := (PrestableMap.autConstMulEquiv _ σ (PrestableMap.const_map _ σ hσ)).symm
  ⟨e.toMonoidHom.comp (projGenLinAutFamily k), e.injective.comp (projGenLinAutFamily_injective k)⟩

/-- **Over an infinite ring the automorphism group of a constant map from `ℙ¹_k` with no markings
is infinite.** -/
example [Infinite k] {V : Scheme.{u}} {q : V ⟶ Spec (.of k)} (σ : Spec (.of k) ⟶ V)
    (hσ : σ ≫ q = 𝟙 _) :
    Infinite (Aut (PrestableMap.const (projectiveLinePointedPrestableFamily k) σ hσ)) :=
  let e := (PrestableMap.autConstMulEquiv _ σ (PrestableMap.const_map _ σ hσ)).symm
  .of_injective _ ((e.injective.comp (projGenLinAutFamily_injective k)).comp
    (Matrix.ProjGenLinGroup.mk_transvection_injective k (zero_ne_one : (0 : Fin 2) ≠ 1)))

end

end TauCeti.Examples.StableMapsProjectiveLine
