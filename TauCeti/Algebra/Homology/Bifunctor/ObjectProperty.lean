/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Bifunctor
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.Algebra.Homology.HomologicalComplex.ObjectProperty
public import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import TauCeti.Algebra.Homology.TotalComplex.ObjectProperty
public import TauCeti.CategoryTheory.ObjectProperty.Kernels

/-!
# Terms and homology of bifunctor totalizations

Let `F : C₁ ⥤ C₂ ⥤ D` be a bifunctor, `K₁` a bounded cochain complex in `C₁` and `K₂` any cochain
complex in `C₂`. The totalization `mapBifunctor K₁ K₂ F (.up ℤ)`, for instance the tensor product of
two complexes, is the total complex of the double complex `F(K₁ᵖ, K₂^q)`, whose columns are the
complexes `F(K₁ᵖ, K₂)` and which has only finitely many nonzero columns. This file shows that
properties of these columns pass to the totalization
(`CochainComplex.prop_mapBifunctor`), in particular:

* if a class `P` of objects of `D` is closed under binary products and contains every
  `F(K₁ᵖ, K₂^q)`, then every term of the totalization is in `P`
  (`CochainComplex.termsIn_mapBifunctor`);
* if `P` is closed under kernels, cokernels and extensions, for instance a Serre class, the
  functors `F(K₁ᵖ, -)` are exact, and they carry the homology objects of `K₂` into `P`, then the
  homology objects of the totalization are in `P` (`CochainComplex.homologyIn_mapBifunctor`).

For the tensor product of complexes of modules, the second statement says that if `K₁` is a
bounded complex of flat modules and the homology of `K₂` is killed by a power of an ideal, then so
is the homology of `K₁ ⊗ K₂`. All of this follows from `CategoryTheory.ObjectProperty.prop_total`:
a property of cochain complexes closed under shifts and degreewise split extensions, and holding
for the zero complex, holds for the total complex of a double complex with finitely many nonzero
columns once it holds for those columns. Here the zero complex is a column of the double
complex, as `K₁` is bounded.
-/

public section

open CategoryTheory Limits HomologicalComplex

namespace CategoryTheory.Functor

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [HasZeroMorphisms D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms] [∀ X₁, (F.obj X₁).PreservesZeroMorphisms]
  {I₁ I₂ : Type*} {c₁ : ComplexShape I₁} (c₂ : ComplexShape I₂) {K₁ : HomologicalComplex C₁ c₁}
  (K₂ : HomologicalComplex C₂ c₂)

/-- The column of index `i₁` of the double complex `F(K₁^{i₁}, K₂^{i₂})` is the complex
`F(K₁^{i₁}, K₂)`. -/
theorem mapBifunctorHomologicalComplex_obj_obj_X (i₁ : I₁) :
    (((F.mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂).X i₁ =
      ((F.obj (K₁.X i₁)).mapHomologicalComplex c₂).obj K₂ :=
  rfl

/-- The column of index `i₁` of the double complex `F(K₁^{i₁}, K₂^{i₂})`, which is the complex
`F(K₁^{i₁}, K₂)`, vanishes when `K₁^{i₁}` does. -/
theorem isZero_mapBifunctorHomologicalComplex_obj_obj_X {i₁ : I₁} (h : IsZero (K₁.X i₁)) :
    IsZero ((((F.mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂).X i₁) := by
  rw [IsZero.iff_id_eq_zero]
  ext i₂
  -- `F(K₁^{i₁}, -)` is zero, as `F` sends the zero endomorphism `𝟙 (K₁.X i₁)` to its identity.
  dsimp
  rw [← NatTrans.id_app, ← F.map_id, h.eq_of_src (𝟙 _) 0, F.map_zero, zero_app]

end CategoryTheory.Functor

namespace CochainComplex

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Abelian D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms] [∀ X₁, (F.obj X₁).PreservesZeroMorphisms]
  {K₁ : CochainComplex C₁ ℤ} (K₂ : CochainComplex C₂ ℤ) [HasMapBifunctor K₁ K₂ F (.up ℤ)]

/-- Let `K₁` be bounded and `P` a property of cochain complexes in `D` which is closed under shifts
and extensions split in each degree. If `P` holds for each complex `F(K₁ᵖ, K₂)`, then it holds for
the totalization `mapBifunctor K₁ K₂ F`. -/
theorem prop_mapBifunctor (P : ObjectProperty (CochainComplex D ℤ)) [P.IsStableUnderShift ℤ]
    (he : ∀ {S : ShortComplex (CochainComplex D ℤ)}, S.ShortExact →
      (∀ n, IsSplitMono (S.f.f n)) → P S.X₁ → P S.X₃ → P S.X₂)
    (hK₁ : CochainComplex.bounded C₁ K₁)
    (h : ∀ p, P (((F.obj (K₁.X p)).mapHomologicalComplex (.up ℤ)).obj K₂)) :
    P (mapBifunctor K₁ K₂ F (.up ℤ)) := by
  -- The totalization is the total complex of the double complex with columns the `F(K₁ᵖ, K₂)`.
  rw [HomologicalComplex.mapBifunctor]
  simp only [← F.mapBifunctorHomologicalComplex_obj_obj_X] at h
  obtain ⟨a, b, _, _⟩ := (CochainComplex.bounded_iff _ K₁).mp hK₁
  have hz (p : ℤ) (hp : p < a ∨ b < p) := F.isZero_mapBifunctorHomologicalComplex_obj_obj_X _ K₂
    (hp.elim (K₁.isZero_of_isStrictlyGE a p ·) (K₁.isZero_of_isStrictlyLE b p ·))
  -- The columns beyond `b` vanish, so `P` holds for the zero complex.
  have : P.ContainsZero := ⟨_, hz (b + 1) (.inr (by omega)), h (b + 1)⟩
  exact P.prop_total he _ a b hz fun p _ _ ↦ h p

/-- Let `K₁` be bounded and `P` a property of objects of `D` closed under binary products. If `P`
holds for every `F(K₁ᵖ, K₂^q)`, then it holds for every term of the totalization
`mapBifunctor K₁ K₂ F`. -/
theorem termsIn_mapBifunctor (P : ObjectProperty D) [P.IsClosedUnderBinaryProducts]
    (hK₁ : CochainComplex.bounded C₁ K₁)
    (h : ∀ p q, P ((F.obj (K₁.X p)).obj (K₂.X q))) :
    termsIn P (.up ℤ) (mapBifunctor K₁ K₂ F (.up ℤ)) :=
  prop_mapBifunctor F K₂ _ (fun {S} hS hs h₁ h₃ ↦ termsIn_X₂_of_splitting (fun n ↦
      have hSn := hS.map_of_exact (eval D (.up ℤ) n)
      have := hs n
      .ofExactOfRetraction _ hSn.exact (retraction (S.f.f n)) (IsSplitMono.id (S.f.f n))
        hSn.epi_g) h₁ h₃)
    hK₁ fun p ↦ termsIn_iff.mpr (h p)

/-- Let `K₁` be bounded, `P` a class of objects of `D` closed under kernels, cokernels and
extensions, for instance a Serre class, and suppose that each functor `F(K₁ᵖ, -)` is exact. If
`F(K₁ᵖ, Hⁿ(K₂))` is in `P` for all `p` and `n`, then every homology object of the totalization
`mapBifunctor K₁ K₂ F` is in `P`. -/
theorem homologyIn_mapBifunctor [CategoryWithHomology C₂] (P : ObjectProperty D)
    [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels] [P.IsClosedUnderExtensions]
    [∀ p, (F.obj (K₁.X p)).PreservesHomology] (hK₁ : CochainComplex.bounded C₁ K₁)
    (h : ∀ p n, P ((F.obj (K₁.X p)).obj (K₂.homology n))) :
    homologyIn P (.up ℤ) (mapBifunctor K₁ K₂ F (.up ℤ)) :=
  prop_mapBifunctor F K₂ _ (fun hS _ h₁ h₃ ↦ (homologyIn P _).prop_X₂_of_shortExact hS h₁ h₃) hK₁
    -- The complex `F(K₁ᵖ, K₂)` has homology `F(K₁ᵖ, H(K₂))`, as `F(K₁ᵖ, -)` is exact.
    fun p ↦ homologyIn_iff.mpr fun n ↦ P.prop_of_iso
      (((F.obj (K₁.X p)).mapHomologicalComplexCompHomologyFunctorIso (.up ℤ) n).app K₂).symm (h p n)

end CochainComplex
