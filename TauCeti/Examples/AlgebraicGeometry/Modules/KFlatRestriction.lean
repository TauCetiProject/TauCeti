/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.KFlat

/-!
# Checks for restriction of K-flat complexes to open subschemes

On the empty open every complex becomes K-flat, and on the full open K-flatness is neither lost
nor gained. On the distinguished open `D(2)` of `Spec ℤ`, which is neither, the projection formula
for complexes is computed on structure sheaves placed in nonzero degrees.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Scheme.Modules HomologicalComplex

universe u

/-- Every complex, K-flat or not, restricts to a K-flat complex on the empty open. -/
example (X : Scheme.{u}) (K : CochainComplex X.Modules ℤ) : CochainComplex.IsKFlat
    (((restrictFunctor (⊥ : X.Opens).ι).mapHomologicalComplex (.up ℤ)).obj K) := by
  have hz (M : (⊥ : X.Opens).toScheme.Modules) : IsZero M :=
    (isZero_iff_of_iSup_eq_top (fun i : Empty ↦ i.elim) (by ext x; exact x.property.elim) M).2
      fun i ↦ i.elim
  exact (CochainComplex.isKFlat_iff _).2 fun A _ n ↦ ShortComplex.exact_of_isZero_X₂ _ (hz _)

/-- A complex is K-flat if and only if its restriction to the full open is. -/
example (X : Scheme.{u}) (K : CochainComplex X.Modules ℤ) : CochainComplex.IsKFlat
    (((restrictFunctor (⊤ : X.Opens).ι).mapHomologicalComplex (.up ℤ)).obj K) ↔ K.IsKFlat := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  let i : restrictFunctor (⊤ : X.Opens).ι ⋙ restrictFunctor X.topIso.inv ≅ 𝟭 X.Modules :=
    (restrictFunctorComp X.topIso.inv (⊤ : X.Opens).ι).symm ≪≫
      restrictFunctorCongr (by rw [← Scheme.topIso_hom, Iso.inv_hom_id]) ≪≫ restrictFunctorId
  exact CochainComplex.isKFlat_of_iso
    (K := ((restrictFunctor X.topIso.inv).mapHomologicalComplex _).obj
      (((restrictFunctor (⊤ : X.Opens).ι).mapHomologicalComplex _).obj K))
    ((Functor.mapHomologicalComplexCompIso i (.up ℤ) ≪≫
      Functor.mapHomologicalComplexIdIso _ _).app K)

namespace TauCeti.Examples.KFlatRestriction

/-- For module sheaves placed in two arbitrary degrees, the projection formula for complexes is, on
the occupied summand, the projection formula for the two module sheaves. -/
theorem single_extendByZeroProjectionComplexIso_hom_f {X : Scheme.{u}} (U : X.Opens)
    (M : X.Modules) (N : U.toScheme.Modules) (p q : ℤ) :
    let K := (single X.Modules (.up ℤ) p).obj M
    let E := (single U.toScheme.Modules (.up ℤ) q).obj N
    (extendByZero U).map ((restrictFunctor U.ι).map (singleObjXSelf (.up ℤ) p M).inv ⊗ₘ
          (singleObjXSelf (.up ℤ) q N).inv) ≫
        (extendByZero U).map (ιTensorObj
          (((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).obj K) E p q (p + q) rfl) ≫
        (extendByZeroProjectionComplexIso U K E).hom.f (p + q) =
      (extendByZeroProjectionIso U M).hom.app N ≫
        ((singleObjXSelf (.up ℤ) p M).inv ⊗ₘ
          (extendByZero U).map (singleObjXSelf (.up ℤ) q N).inv) ≫
        ιTensorObj K (((extendByZero U).mapHomologicalComplex (.up ℤ)).obj E) p q (p + q) rfl := by
  intro K E
  have h := (extendByZeroProjectionBifunctorIso U).hom.naturality (X := (M, N))
    (Y := (K.X p, E.X q)) ((singleObjXSelf (.up ℤ) p M).inv, (singleObjXSelf (.up ℤ) q N).inv)
  rw [map_ι_extendByZeroProjectionComplexIso_hom_f]
  simpa using h =≫
    ιTensorObj K (((extendByZero U).mapHomologicalComplex (.up ℤ)).obj E) p q (p + q) rfl

/-- The distinguished open `D(2)` of `Spec ℤ` is neither full nor empty. -/
example :
    let U : (Spec (.of ℤ)).Opens := PrimeSpectrum.basicOpen (2 : ℤ)
    U ≠ ⊤ ∧ U ≠ ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := (PrimeSpectrum.iSup_basicOpen_eq_top_iff (f := fun _ : Unit ↦ (2 : ℤ))).1
      ((iSup_const (ι := Unit)).trans h)
    simp [Ideal.span_singleton_eq_top, Int.isUnit_iff] at this
  · have := (PrimeSpectrum.basicOpen_eq_bot_iff _).1 h
    simp at this

/-- The structure sheaf of `Spec ℤ` in degree `-3` restricts to a K-flat complex on `D(2)`. -/
example :
    let U : (Spec (.of ℤ)).Opens := PrimeSpectrum.basicOpen (2 : ℤ)
    CochainComplex.IsKFlat (((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).obj
      ((tensorUnit (Spec (.of ℤ)).Modules (.up ℤ) : CochainComplex _ ℤ)⟦(3 : ℤ)⟧)) :=
  inferInstance

/-- The projection formula on `D(2)` for the structure sheaf of `Spec ℤ` in degree `-3` and the
structure sheaf of `D(2)` in degree `2`, on the occupied summand. -/
example :
    let U : (Spec (.of ℤ)).Opens := PrimeSpectrum.basicOpen (2 : ℤ)
    let K := (single (Spec (.of ℤ)).Modules (.up ℤ) (-3)).obj (𝟙_ _)
    let E := (single U.toScheme.Modules (.up ℤ) 2).obj (𝟙_ _)
    (extendByZero U).map
          ((restrictFunctor U.ι).map (singleObjXSelf (.up ℤ) (-3) (𝟙_ _)).inv ⊗ₘ
            (singleObjXSelf (.up ℤ) 2 (𝟙_ _)).inv) ≫
        (extendByZero U).map (ιTensorObj
          (((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).obj K) E (-3) 2 (-1) rfl) ≫
        (extendByZeroProjectionComplexIso U K E).hom.f (-1) =
      (extendByZeroProjectionIso U (𝟙_ _)).hom.app (𝟙_ _) ≫
        ((singleObjXSelf (.up ℤ) (-3) (𝟙_ _)).inv ⊗ₘ
          (extendByZero U).map (singleObjXSelf (.up ℤ) 2 (𝟙_ _)).inv) ≫
        ιTensorObj K (((extendByZero U).mapHomologicalComplex (.up ℤ)).obj E) (-3) 2 (-1) rfl :=
  single_extendByZeroProjectionComplexIso_hom_f _ _ _ (-3) 2

end TauCeti.Examples.KFlatRestriction
