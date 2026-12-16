/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
public import TauCeti.AlgebraicGeometry.Modules.Unit
public import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Local lifting out of a finite locally free sheaf

In an exact sequence of module sheaves, a map from a finite locally free sheaf to the middle
term whose composite is zero lifts locally to the first term. This lets one solve the homotopy
equation one degree at a time, even when the target sheaves are not quasi-coherent.

The finite free argument uses the coproduct universal property of
`SheafOfModules.isColimitFreeCofan` after restriction. Compare the section argument of
Christian Merten in [Tau Ceti #43025](https://github.com/TauCetiProject/TauCeti/pull/43025).
-/

public section

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X : Scheme.{u}}

/-- Restriction of a map out of the structure sheaf corresponds to restriction of its
section under the canonical identifications over an open subscheme. -/
theorem restrictAppTopIso_hom_unitHomEquivTop {N : X.Modules} (f : unit X ⟶ N) (U : X.Opens) :
    (N.restrictAppTopIso U).hom ((N.restrict U.ι).unitHomEquivTop
      ((restrictUnitIso U.ι).inv ≫ (restrictFunctor U.ι).map f)) =
      N.presheaf.map U.leTop.op (N.unitHomEquivTop f) := by
  -- On the image open, restrictAppIso is the identity and the unit comparison
  -- acts by the ring isomorphism U.ι.appIso.
  have h1 : (restrictUnitIso U.ι).inv.app ⊤ (1 : Γ(U.toScheme, ⊤)) =
      (1 : Γ(X, U.ι ''ᵁ ⊤)) := by
    have h : (restrictUnitIso U.ι).hom.app ⊤ (1 : Γ(X, U.ι ''ᵁ ⊤)) =
        (1 : Γ(U.toScheme, ⊤)) := map_one (U.ι.appIso ⊤).hom.hom
    rw [← h]
    exact congrArg (fun φ ↦ φ.val.app (op ⊤) (1 : Γ(X, U.ι ''ᵁ ⊤))) (restrictUnitIso U.ι).hom_inv_id
  -- The unit equivalence lives in SheafOfModules, while restriction lives in X.Modules.
  erw [unitHomEquivTop_comp, ← ConcreteCategory.comp_apply,
    restrictFunctor_map_app_restrictAppTopIso_hom, ConcreteCategory.comp_apply,
    restrictAppTopIso_hom, ConcreteCategory.comp_apply]
  have h2 : ((unit X).restrictAppIso U.ι ⊤).hom
      (((unit X).restrict U.ι).unitHomEquivTop (restrictUnitIso U.ι).inv) =
      (1 : Γ(X, U.ι ''ᵁ ⊤)) := by
    erw [unitHomEquivTop_apply]
    exact h1
  erw [h2, presheaf_unit_map_apply, map_one]
  have h := f.naturality_apply U.leTop (1 : Γ(X, ⊤))
  rw [presheaf_unit_map_apply, map_one] at h
  erw [unitHomEquivTop_apply]
  exact h

/-- A finite family of maps from the structure sheaf into the kernel of the second arrow
of an exact sequence lifts through the first arrow on a common neighbourhood. -/
theorem exists_restrict_lift_unit_of_exact {S : ShortComplex X.Modules} (hS : S.Exact)
    {I : Type*} [Finite I] (f : I → (unit X ⟶ S.X₂)) (hf : ∀ i, f i ≫ S.g = 0) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ i, ∃ t : (unit X).restrict U.ι ⟶ S.X₁.restrict U.ι,
      t ≫ (restrictFunctor U.ι).map S.f = (restrictFunctor U.ι).map (f i) := by
  let := Fintype.ofFinite I
  have hz (i : I) : S.g.app ⊤ (S.X₂.unitHomEquivTop (f i)) = 0 := by
    erw [← unitHomEquivTop_comp, hf, unitHomEquivTop_zero]
  choose W j t hx ht using fun i ↦ exists_app_eq_of_exact hS _ (hz i) (x := x) trivial
  let U := Finset.univ.inf W
  have hxU : x ∈ U := by
    rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_finset_inf, Finset.inf_eq_iInf]
    simpa using hx
  refine ⟨U, hxU, fun i ↦ ?_⟩
  let k : U ⟶ W i := homOfLE (Finset.inf_le (Finset.mem_univ i))
  let s := S.X₁.presheaf.map k.op (t i)
  let a : unit U.toScheme ⟶ S.X₁.restrict U.ι :=
    (S.X₁.restrict U.ι).unitHomEquivTop.symm ((S.X₁.restrictAppTopIso U).inv s)
  let e : (unit X).restrict U.ι ≅ unit U.toScheme := restrictUnitIso U.ι
  refine ⟨e.hom ≫ a, ?_⟩
  rw [Category.assoc, ← cancel_epi e.inv, Iso.inv_hom_id_assoc]
  apply (S.X₂.restrict U.ι).unitHomEquivTop.injective
  apply (ConcreteCategory.bijective_of_isIso (S.X₂.restrictAppTopIso U).hom).injective
  erw [restrictAppTopIso_hom_unitHomEquivTop, unitHomEquivTop_comp,
    ← ConcreteCategory.comp_apply, restrictFunctor_map_app_restrictAppTopIso_hom,
    ConcreteCategory.comp_apply]
  simp only [a, Equiv.apply_symm_apply]
  dsimp only [s]
  rw [Iso.inv_hom_id_apply, Hom.naturality_apply, ht, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp]
  -- The composite inclusion into the top open is the unique one.
  exact congrArg (fun l : op (⊤ : X.Opens) ⟶ op U ↦ S.X₂.presheaf.map l
    (S.X₂.unitHomEquivTop (f i))) (Subsingleton.elim _ _)

/-- A map from a finite free module to the middle term of an exact sequence which is
annihilated by the second arrow lifts locally through the first arrow. -/
theorem exists_restrict_lift_free_of_exact {S : ShortComplex X.Modules} (hS : S.Exact)
    {I : Type*} [Finite I] {E : X.Modules} (ι : I → (unit X ⟶ E))
    (c : IsColimit (Cofan.mk E ι)) (f : E ⟶ S.X₂) (hf : f ≫ S.g = 0) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (t : E.restrict U.ι ⟶ S.X₁.restrict U.ι),
      t ≫ (restrictFunctor U.ι).map S.f = (restrictFunctor U.ι).map f := by
  obtain ⟨U, hx, h⟩ := exists_restrict_lift_unit_of_exact hS (fun i ↦ ι i ≫ f)
    (fun i ↦ by rw [Category.assoc, hf, comp_zero]) x
  choose t ht using h
  let F := restrictFunctor U.ι
  let c' := isColimitCofanMkObjOfIsColimit F _ ι c
  refine ⟨U, hx, Cofan.IsColimit.desc c' t, ?_⟩
  refine Cofan.IsColimit.hom_ext c' _ _ fun i ↦ ?_
  rw [← Category.assoc, Cofan.IsColimit.fac, ht, Functor.map_comp, cofan_mk_inj]

/-- Finite locally free modules are locally projective in the following sense. In any exact
sequence of module sheaves, maps from such a module to the middle term killed by the
second arrow lift through the first on an open neighbourhood of each point. -/
theorem exists_restrict_lift_of_exact {E : X.Modules} (hE : isFiniteLocallyFree X E)
    {S : ShortComplex X.Modules} (hS : S.Exact) (f : E ⟶ S.X₂) (hf : f ≫ S.g = 0) (x : X) :
    ∃ (V : Scheme.{u}) (j : V ⟶ X) (_ : IsOpenImmersion j) (_ : x ∈ j.opensRange)
      (t : E.restrict j ⟶ S.X₁.restrict j),
      t ≫ (restrictFunctor j).map S.f = (restrictFunctor j).map f := by
  obtain ⟨𝒰, h⟩ := (isFiniteLocallyFree_iff_exists_openCover E).mp hE
  obtain ⟨y, hy⟩ := 𝒰.covers x
  obtain ⟨I, hI, ⟨e⟩⟩ := h (𝒰.idx x)
  let j := 𝒰.f (𝒰.idx x)
  let F := restrictFunctor j
  let Y := 𝒰.X (𝒰.idx x)
  let B : Y.Modules := SheafOfModules.free (R := Y.ringCatSheaf) I
  let ι : I → (unit Y ⟶ B) := SheafOfModules.ιFree
  let c : IsColimit (Cofan.mk B ι) := SheafOfModules.isColimitFreeCofan I
  let d : F.obj E ≅ B :=
    (restrictFunctorIsoPullback j).app E ≪≫ e
  have hd : (d.inv ≫ F.map f) ≫ (S.map F).g = 0 := by
    rw [ShortComplex.map_g, Category.assoc, ← F.map_comp, hf, F.map_zero, comp_zero]
  obtain ⟨W, hyW, t, ht⟩ := exists_restrict_lift_free_of_exact (hS.map F) ι c _ hd y
  let G := restrictFunctor W.ι
  let α := restrictFunctorComp W.ι j
  have hx : x ∈ (W.ι ≫ j).opensRange := Scheme.Hom.mem_opensRange.mpr ⟨⟨y, hyW⟩, hy⟩
  refine ⟨_, W.ι ≫ j, inferInstance, hx, α.hom.app E ≫ G.map d.hom ≫ t ≫ α.inv.app S.X₁, ?_⟩
  rw [← cancel_mono (α.hom.app S.X₂)]
  simp only [Category.assoc, α.hom.naturality, Iso.inv_hom_id_app_assoc, Functor.comp_map]
  rw [ShortComplex.map_f] at ht
  rw [ht, ← G.map_comp, Iso.hom_inv_id_assoc]

end AlgebraicGeometry.Scheme.Modules
