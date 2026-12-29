/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import TauCeti.CategoryTheory.Abelian.FunctorialResolution

/-!
# Functorial resolutions and functors that preserve cokernels

A natural transformation `ι : 𝟭 C ⟶ G` gives the complex `ι.resolution`, which is
`G X ⟶ G (Z¹ X) ⟶ G (Z² X) ⟶ ⋯` with `Zⁿ⁺¹ X = coker (Zⁿ X ⟶ G (Zⁿ X))`. This file compares these
complexes along a functor `L : C ⥤ D`. Let `κ : 𝟭 D ⟶ H` be a second natural transformation, and let
`e : G ⋙ L ≅ L ⋙ H` be an isomorphism that carries `L (ι_X)` to `κ_{L X}`. If `L` preserves the
cokernels of the `ι_X`, then `L` carries the resolution of `X` by `ι` to the resolution of `L X`
by `κ`.

The case in mind is the restriction of sheaves to an open subset, with `ι` and `κ` the embeddings
of a sheaf into its Godement sheaf.

## Main definitions

* `CategoryTheory.NatTrans.cokernelFunctorCompIso`: `L (coker ι_X) ≅ coker κ_{L X}`.
* `CategoryTheory.NatTrans.cosyzygyFunctorCompIso`: `L (Zⁿ X) ≅ Zⁿ (L X)`.
* `CategoryTheory.NatTrans.resolutionCompIso`: the isomorphism of resolutions, natural in `X`.

## Main results

* `CategoryTheory.NatTrans.map_app_comp_resolutionCompIso_hom_app_f_zero`: the isomorphism of
  resolutions is compatible with the augmentations.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.NatTrans

section Map

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  [HasCokernels C] [HasCokernels D] {G : C ⥤ C} {ι : 𝟭 C ⟶ G} {H : D ⥤ D} {κ : 𝟭 D ⟶ H}
  {L : C ⥤ D} [L.PreservesZeroMorphisms] [∀ X, PreservesColimit (parallelPair (ι.app X) 0) L]
  (e : G ⋙ L ≅ L ⋙ H) (he : ∀ X, L.map (ι.app X) ≫ e.hom.app X = κ.app (L.obj X))

/-- If `L` preserves the cokernels of `ι` and identifies `ι` with `κ`, then `L` identifies
`coker (ι_X)` with `coker (κ_{L X})`. -/
noncomputable def cokernelFunctorCompIso : ι.cokernelFunctor ⋙ L ≅ L ⋙ κ.cokernelFunctor :=
  NatIso.ofComponents (fun X ↦ PreservesCokernel.iso L (ι.app X) ≪≫
    cokernel.mapIso _ _ (Iso.refl _) (e.app X) (by simpa using he X)) fun {X Y} f ↦ by
      simp only [Functor.comp_map, Iso.trans_hom, cokernelFunctor_map]
      rw [← preservesCokernelIso_comp_cokernelMap_assoc]
      simp only [Category.assoc]
      congr 1
      have h := e.hom.naturality f
      simp only [Functor.comp_map] at h
      ext
      simp [reassoc_of% h]

/-- `cokernelFunctorCompIso` is compatible with the cokernel projections. -/
@[reassoc (attr := simp)]
theorem map_cokernel_π_comp_cokernelFunctorCompIso_hom_app (X : C) :
    L.map (cokernel.π (ι.app X)) ≫ (cokernelFunctorCompIso e he).hom.app X =
      e.hom.app X ≫ cokernel.π (κ.app (L.obj X)) := by
  simp [cokernelFunctorCompIso]

/-- The cosyzygies of `ι` are carried by `L` to those of `κ`. -/
noncomputable def cosyzygyFunctorCompIso :
    (n : ℕ) → (ι.cosyzygyFunctor n ⋙ L ≅ L ⋙ κ.cosyzygyFunctor n)
  | 0 => L.leftUnitor ≪≫ L.rightUnitor.symm
  | n + 1 => Functor.isoWhiskerLeft (ι.cosyzygyFunctor n) (cokernelFunctorCompIso e he) ≪≫
      Functor.isoWhiskerRight (cosyzygyFunctorCompIso n) κ.cokernelFunctor

@[simp]
theorem cosyzygyFunctorCompIso_zero_hom_app (X : C) :
    (cosyzygyFunctorCompIso e he 0).hom.app X = 𝟙 (L.obj X) := by
  simp [cosyzygyFunctorCompIso]

theorem cosyzygyFunctorCompIso_succ_hom_app (n : ℕ) (X : C) :
    (cosyzygyFunctorCompIso e he (n + 1)).hom.app X =
      (cokernelFunctorCompIso e he).hom.app ((ι.cosyzygyFunctor n).obj X) ≫
        κ.cokernelFunctor.map ((cosyzygyFunctorCompIso e he n).hom.app X) :=
  (rfl)

/- `resolutionCompIso` commutes with the differentials. -/
private theorem comp_resolutionD_app (n : ℕ) (X : C) :
    (e.hom.app _ ≫ H.map ((cosyzygyFunctorCompIso e he n).hom.app X)) ≫
        (κ.resolutionD n).app (L.obj X) =
      L.map ((ι.resolutionD n).app X) ≫
        e.hom.app _ ≫ H.map ((cosyzygyFunctorCompIso e he (n + 1)).hom.app X) := by
  have h₁ := κ.naturality ((cosyzygyFunctorCompIso e he (n + 1)).hom.app X)
  simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj] at h₁
  have h₂ := he ((ι.cosyzygyFunctor (n + 1)).obj X)
  have hnat := κ.toCokernelFunctor.naturality ((cosyzygyFunctorCompIso e he n).hom.app X)
  simp only [Functor.comp_obj, toCokernelFunctor_app] at hnat
  have h₃ : L.map (cokernel.π (ι.app ((ι.cosyzygyFunctor n).obj X))) ≫
      (cosyzygyFunctorCompIso e he (n + 1)).hom.app X =
        e.hom.app _ ≫ H.map ((cosyzygyFunctorCompIso e he n).hom.app X) ≫
          cokernel.π (κ.app ((κ.cosyzygyFunctor n).obj (L.obj X))) := by
    rw [cosyzygyFunctorCompIso_succ_hom_app]
    -- `(ι.cosyzygyFunctor n ⋙ L).obj X` is `L.obj ((ι.cosyzygyFunctor n).obj X)` by definition.
    exact (map_cokernel_π_comp_cokernelFunctorCompIso_hom_app_assoc e he _ _).trans
      (by simp only [Functor.id_obj, ← hnat])
  simp only [resolutionD_app, Functor.map_comp, Category.assoc, reassoc_of% h₂]
  rw [← h₁, ← reassoc_of% h₃]

/-- **The functorial resolution commutes with functors that preserve cokernels.** In degree `n` it
is `L (G (Zⁿ X)) ≅ H (L (Zⁿ X)) ≅ H (Zⁿ (L X))`. -/
noncomputable def resolutionCompIso :
    ι.resolution ⋙ L.mapHomologicalComplex (ComplexShape.up ℕ) ≅ L ⋙ κ.resolution :=
  let degIso (n : ℕ) :=
    Functor.isoWhiskerLeft (ι.cosyzygyFunctor n) e ≪≫
      Functor.isoWhiskerRight (cosyzygyFunctorCompIso e he n) H
  NatIso.ofComponents (fun X ↦ HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (degIso n).app X)
    (by
      rintro n _ rfl
      simpa [degIso] using comp_resolutionD_app e he n X)) fun f ↦ by
        ext n
        simpa [degIso] using (degIso n).hom.naturality f

/-- The component of `resolutionCompIso` in degree `n`. -/
theorem resolutionCompIso_hom_app_f (X : C) (n : ℕ) :
    ((resolutionCompIso e he).hom.app X).f n =
      e.hom.app _ ≫ H.map ((cosyzygyFunctorCompIso e he n).hom.app X) :=
  (rfl)

/-- `resolutionCompIso` is compatible with the augmentations. -/
@[reassoc (attr := simp)]
theorem map_app_comp_resolutionCompIso_hom_app_f_zero (X : C) :
    L.map (ι.app X) ≫ ((resolutionCompIso e he).hom.app X).f 0 = κ.app (L.obj X) := by
  rw [resolutionCompIso_hom_app_f, cosyzygyFunctorCompIso_zero_hom_app]
  -- `(ι.cosyzygyFunctor 0).obj X` is `X` by definition.
  change L.map (ι.app X) ≫ e.hom.app X ≫ H.map (𝟙 (L.obj X)) = κ.app (L.obj X)
  simp [he X]

end Map

end CategoryTheory.NatTrans
