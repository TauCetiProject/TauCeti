/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine

import Mathlib.Data.ZMod.Basic
import TauCeti.AlgebraicGeometry.Fibers
import TauCeti.AlgebraicGeometry.Modules.Restriction.ExtensionByZero.Basic
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.CategoryTheory.Thin

/-!
# Tests for the derived category of complexes with quasi-coherent cohomology

For any model of the derived category of `𝒪_X`-modules, the structure sheaf placed in degree zero
lies in `D_QCoh(𝒪_X)`, and so do its shifts and the coproducts of copies of it.
Every complex on an empty scheme lies in `D_QCoh`. For a discrete valuation ring `R` with fraction
field `K`, extension by zero of the structure sheaf from `Spec K`, placed in degree zero, lies
outside `D_QCoh`: its global sections vanish, whereas its restriction to `Spec K` is nonzero.

Under the equivalence `D(ℤ) ≌ D_QCoh(𝒪_{Spec ℤ})`, `ℤ[0]` goes to `𝒪[0]` and `(ℤ/2)[0]` to
`(ℤ/2)~[0]`, whose derived global sections are `(ℤ/2)[0]` again: `(ℤ/2)~` has no higher
cohomology. Its support is the closed point `(2)`: its derived restriction to `D(2)` vanishes, as
the examples for derived restriction check.

The equivalence is compatible with the standard `t`-structures: `M ↦ M~` preserves and reflects
complexes with cohomology in degrees `≤ n`, and derived global sections of `(ℤ/2)~[0]` are
concentrated in degree `0`, as `(ℤ/2)~[0]` is.
-/

open CategoryTheory Limits DerivedCategory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Coherent

universe w w' u

variable (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules]

/-- `𝒪_X[0] ∈ D_QCoh(𝒪_X)`. -/
example : DQCoh X ((singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf)) :=
  (DQCoh.singleFunctor_obj_mem_iff _ 0).2 inferInstance

/-- The shifts `𝒪_X[n]` lie in `D_QCoh(𝒪_X)`. -/
example (n : ℤ) :
    DQCoh X (((singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf))⟦n⟧) :=
  (DQCoh X).le_shift n _ ((DQCoh.singleFunctor_obj_mem_iff _ 0).2 inferInstance)

/-- A coproduct of copies of `𝒪_X[0]`, indexed by a `u`-small type, lies in `D_QCoh(𝒪_X)`. -/
example (J : Type u) :
    DQCoh X (∐ fun _ : J ↦ (singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf)) :=
  (DQCoh X).prop_of_isColimit (colimit.isColimit _)
    (fun _ ↦ (DQCoh.singleFunctor_obj_mem_iff _ 0).2 inferInstance)

/-- Every complex on an empty scheme has quasi-coherent cohomology. -/
example [IsEmpty X] (K : DerivedCategory X.Modules) : DQCoh X K := by
  refine DQCoh.mem_iff.2 fun n ↦ ?_
  exact (((homologyFunctor X.Modules n).obj K).isQuasicoherent_iff_of_iSup_eq_top
    (fun i : PEmpty.{1} ↦ i.elim) (by ext x; exact isEmptyElim x)).2 fun i ↦ i.elim

/-- For a DVR `R` with fraction field `K`, extend the structure sheaf of `Spec K` by zero
along its open immersion into `Spec R`. In degree zero this is outside `D_QCoh`.
Extension by zero is expressed on the open image, which is canonically isomorphic to `Spec K`. -/
example (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing K] [Algebra R K] [IsFractionRing R K]
    [HasDerivedCategory.{w} (Spec (.of R)).Modules] :
    let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
    letI : IsOpenImmersion j := isOpenImmersion_Spec_map_fractionRing R K
    let U := j.opensRange
    ¬ DQCoh (Spec (.of R)) ((singleFunctor _ 0).obj
      ((Scheme.Modules.extendByZero U).obj (SheafOfModules.unit U.toScheme.ringCatSheaf))) := by
  classical
  dsimp only
  let : Field K := IsFractionRing.toField R
  let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let : IsOpenImmersion j := isOpenImmersion_Spec_map_fractionRing R K
  let U := j.opensRange
  let F := (Scheme.Modules.extendByZero U).obj (SheafOfModules.unit U.toScheme.ringCatSheaf)
  have hx : IsLocalRing.closedPoint R ∉ U := by
    intro hxU
    obtain ⟨q, hq⟩ : ∃ q : PrimeSpectrum K, j q = IsLocalRing.closedPoint R := hxU
    have h : q.asIdeal.comap (algebraMap R K) = IsLocalRing.maximalIdeal R :=
      congrArg PrimeSpectrum.asIdeal hq
    rw [Ideal.eq_bot_of_prime (I := q.asIdeal), ← RingHom.ker_eq_comap_bot,
      (RingHom.injective_iff_ker_eq_bot _).1 (IsFractionRing.injective R K)] at h
    exact IsDiscreteValuationRing.not_isField R
      (IsLocalRing.isField_iff_maximalIdeal_eq.2 h.symm)
  have : Subsingleton (F.presheaf.stalk (IsLocalRing.closedPoint R)) :=
    Scheme.Modules.subsingleton_stalk_extendByZero U _ hx
  have : Subsingleton Γ(F, ⊤) := by
    refine ⟨fun s t ↦ ?_⟩
    obtain ⟨V, hxV, i, i', h⟩ := TopCat.Presheaf.germ_eq F.presheaf
      (IsLocalRing.closedPoint R) trivial trivial s t (Subsingleton.elim
        (F.presheaf.germ ⊤ (IsLocalRing.closedPoint R) trivial s)
        (F.presheaf.germ ⊤ (IsLocalRing.closedPoint R) trivial t))
    have hV := (IsLocalRing.closedPoint_mem_iff V).1 hxV
    subst V
    exact (Functor.map_apply_eq_self F.presheaf i.op s).symm.trans
      (h.trans (Functor.map_apply_eq_self F.presheaf i'.op t))
  intro hF
  have : F.IsQuasicoherent := (DQCoh.singleFunctor_obj_mem_iff F 0).1 hF
  have hz := (Scheme.Modules.restrictFunctor U.ι).map_isZero
    (Scheme.Modules.isZero_of_subsingleton_sections_top F)
  have hunit := hz.of_iso ((Scheme.Modules.extendByZeroCompRestrictIso U).app _).symm
  have : Subsingleton Γ(U.toScheme, ⊤) :=
    (Scheme.Modules.isZero_iff_subsingleton_sections _).1 hunit ⊤
  obtain ⟨q⟩ := (inferInstance : Nonempty (Spec (.of K)))
  have : Nonempty U := ⟨⟨j q, ⟨q, rfl⟩⟩⟩
  have : Nontrivial Γ(U.toScheme, ⊤) := inferInstance
  exact false_of_nontrivial_of_subsingleton Γ(U.toScheme, ⊤)

section SpecInt

variable [HasDerivedCategory.{w} (Spec (.of ℤ)).Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{0} (CommRingCat.of ℤ))]

/-- Under `D(ℤ) ≌ D_QCoh(𝒪_{Spec ℤ})`, `ℤ[0]` goes to `𝒪_{Spec ℤ}[0]`. -/
example : Nonempty (((DQCoh.affineEquiv (.of ℤ)).functor.obj
      ((singleFunctor _ 0).obj (ModuleCat.of (CommRingCat.of ℤ) ℤ))).obj ≅
    (singleFunctor _ 0).obj (SheafOfModules.unit (Spec (.of ℤ)).ringCatSheaf)) :=
  ⟨eqToIso (DQCoh.affineEquiv_functor_obj_obj ..) ≪≫
    ((tilde.functor _).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (singleFunctor _ 0).mapIso tildeSelf⟩

/-- Under `D(ℤ) ≌ D_QCoh(𝒪_{Spec ℤ})`, `(ℤ/2)[0]` goes to `(ℤ/2)~[0]`. -/
example : Nonempty (((DQCoh.affineEquiv (.of ℤ)).functor.obj
      ((singleFunctor _ 0).obj (ModuleCat.of (CommRingCat.of ℤ) (ZMod 2)))).obj ≅
    (singleFunctor _ 0).obj ((tilde.functor (.of ℤ)).obj (.of _ (ZMod 2)))) :=
  ⟨eqToIso (DQCoh.affineEquiv_functor_obj_obj ..) ≪≫
    ((tilde.functor _).mapDerivedCategorySingleFunctor 0).app _⟩

/-- The derived global sections of `(ℤ/2)~[0]` are `(ℤ/2)[0]`: `(ℤ/2)~` has no higher
cohomology on `Spec ℤ`. -/
example : Nonempty ((derivedModuleSpecΓFunctor (.of ℤ)).obj
      ((singleFunctor _ 0).obj ((tilde.functor (.of ℤ)).obj (.of _ (ZMod 2)))) ≅
    (singleFunctor _ 0).obj (ModuleCat.of (CommRingCat.of ℤ) (ZMod 2))) :=
  ⟨(derivedModuleSpecΓFunctor _).mapIso
      (((tilde.functor _).mapDerivedCategorySingleFunctor 0).app _).symm ≪≫
    (asIso ((tildeDerivedAdjunction _).unit.app _)).symm⟩

/-- The equivalence `D(ℤ) ≌ D_QCoh(𝒪_{Spec ℤ})` sends the non-zero object `(ℤ/2)[0]` to a non-zero
object. -/
example : ¬ IsZero ((DQCoh.affineEquiv (.of ℤ)).functor.obj
    ((singleFunctor _ 0).obj (ModuleCat.of (CommRingCat.of ℤ) (ZMod 2)))) := fun h ↦ by
  have := ModuleCat.subsingleton_of_isZero (IsZero.of_full_of_faithful_of_isZero
    (singleFunctor _ 0) _ (IsZero.of_full_of_faithful_of_isZero (DQCoh.affineEquiv (.of ℤ)).functor
      _ h))
  exact zero_ne_one (Subsingleton.elim (0 : ZMod 2) 1)

/-- Derived global sections of `(ℤ/2)~[0]` are concentrated in degree `0`. -/
example : ((derivedModuleSpecΓFunctor (.of ℤ)).obj
      ((singleFunctor _ 0).obj ((tilde.functor (.of ℤ)).obj (.of _ (ZMod 2))))).IsLE 0 ∧
    ((derivedModuleSpecΓFunctor (.of ℤ)).obj
      ((singleFunctor _ 0).obj ((tilde.functor (.of ℤ)).obj (.of _ (ZMod 2))))).IsGE 0 := by
  have hK := (DQCoh.singleFunctor_obj_mem_iff ((tilde.functor (.of ℤ)).obj (.of _ (ZMod 2))) 0).2
    inferInstance
  exact ⟨(DQCoh.isLE_derivedModuleSpecΓFunctor_obj_iff hK 0).2 inferInstance,
    (DQCoh.isGE_derivedModuleSpecΓFunctor_obj_iff hK 0).2 inferInstance⟩

end SpecInt

/-- The equivalence `D(A) ≌ D_QCoh(𝒪_{Spec A})` preserves and reflects complexes with cohomology
in degrees `≤ n`. -/
example (A : CommRingCat.{u}) [HasDerivedCategory.{w} (Spec A).Modules]
    [HasDerivedCategory.{w'} (ModuleCat.{u} A)] (M : DerivedCategory (ModuleCat.{u} A)) (n : ℤ) :
    ((DQCoh.affineEquiv A).functor.obj M).obj.IsLE n ↔ M.IsLE n := by
  simp

end TauCeti.AlgebraicGeometry.Coherent
