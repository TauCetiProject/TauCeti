/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Functor.Flat
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Germ
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Ideal.Stalk
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Submodule
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.CategoryTheory.Sites.ExactImageSieve
import TauCeti.Topology.Sheaves.Stalks.FiniteFamilies

/-!
# The annihilator of a sheaf of modules

Let `R` be a sheaf of commutative rings on a site and `M` a sheaf of `R`-modules. The annihilator
of `M` is the ideal sheaf of the sections `s` of `R` over `U` whose restrictions kill the sections
of `M` over every object above `U`. The annihilator of the module `M(U)` alone would not do: a
section killing `M(U)` need not kill the sections of `M` over smaller objects.

No finiteness or quasi-coherence is assumed. The annihilator is defined on an arbitrary site; the
results on quotients, extensions and tensor products need sheafification of abelian groups, and
those on tensor products also need a small site. For a quasi-coherent module on a scheme, whose
annihilator ideals over the affine opens glue, there is also the ideal sheaf datum
`AlgebraicGeometry.Scheme.Modules.annihilator`; the ideal sheaf here lives in
`SheafOfModules.Submodule`, whose products and powers make sense over ringed spaces that are not
schemes, such as formal schemes.

## Main declarations

* `SheafOfModules.annihilator`: the annihilator ideal sheaf, with
  `SheafOfModules.mem_annihilator_sections_iff` and the universal property
  `SheafOfModules.le_annihilator_iff`;
* `SheafOfModules.torsionBy`: the submodule of the sections of `M` killed by a section of `R`; the
  section kills `M` exactly when this is all of `M`
  (`SheafOfModules.mem_annihilator_sections_iff_torsionBy_eq_top`);
* `SheafOfModules.annihilator_le_of_mono`, `SheafOfModules.annihilator_le_of_epi` and
  `SheafOfModules.annihilator_mul_annihilator_le_of_exact`: submodules and quotients of `M` are
  killed by the annihilator of `M`, and extensions by the product of the annihilators;
* `SheafOfModules.annihilator_unit` and `SheafOfModules.annihilator_cokernel_ι`: the annihilators of
  `R` and `R ⧸ N` are `⊥` and `N`;
* `SheafOfModules.le_annihilator_toSheafOfModules_iff`: an ideal sheaf `N` kills an ideal sheaf `N'`
  exactly when `N * N' = ⊥`;
* `SheafOfModules.ofSections_singleton_le_annihilator_kernel` and
  `SheafOfModules.ofSections_singleton_le_annihilator_cokernel`: a global section `a` kills the
  kernel and the cokernel of multiplication by `a` on `R`, which is the endomorphism
  `unitHomEquiv.symm a` (`TauCeti.SheafOfModules.unitHomEquiv_symm_val_app_eq_smul`);
* `SheafOfModules.annihilator_le_annihilator_tensorObj_left` and its `right` version: a tensor
  product is killed by the annihilators of both factors;
* `SheafOfModules.mem_annihilator_sections_pushforward` and
  `SheafOfModules.app_mem_annihilator_sections_pullback`: direct and inverse images;
* `SheafOfModules.mem_annihilator_sections_iff_forall_germ_smul`: on a topological space, a section
  kills `M` exactly when its germs kill the stalks of `M`, and hence
  `SheafOfModules.le_annihilator_iff_forall_stalkIdeal_le` for ideal sheaves;
* `SheafOfModules.stalkIdeal_annihilator`: on a topological space, the stalks of the annihilator of
  a sheaf of modules of finite type are the annihilators of its stalks;
* `SheafOfModules.mem_annihilator_homology_sections_iff`: on a topological space, a section kills
  the homology of a complex of sheaves of modules exactly when its germs carry the cycles of the
  stalk complexes to boundaries.
-/

public section

universe v v₁ u₁ v₂ u₂ u

open CategoryTheory Limits MonoidalCategory Opposite
open TauCeti.SheafOfModules

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})] {R : Sheaf J CommRingCat.{u}}

/-- A section of a sheaf of modules killed by the restrictions of a section `s` of `R` along a
covering sieve is killed by `s`. -/
private lemma smul_eq_zero_of_mem {M : SheafOfModules.{v} (ringCatSheaf R)} {U : Cᵒᵖ}
    {S : Sieve U.unop} (hS : S ∈ J U.unop) (s : R.obj.obj U) (m : M.val.obj U)
    (h : ∀ ⦃V : C⦄ (f : V ⟶ U.unop), S f → R.obj.map f.op s • M.val.restrictₛₗ f.op m = 0) :
    s • m = 0 :=
  M.isSheaf.isSeparated _ _ hS _ _ fun _ f hf ↦
    (M.val.map_smul f.op s m).trans ((h f hf).trans (map_zero (M.val.restrictₛₗ f.op)).symm)

/-- If the restrictions of a section of `R` and of a section of `M` multiply to zero, so do their
further restrictions. -/
private lemma smul_restrictₛₗ_comp_eq_zero {M : SheafOfModules.{v} (ringCatSheaf R)}
    {U V W X : Cᵒᵖ} {s : R.obj.obj U} {m : M.val.obj V} (f : U ⟶ W) (g : V ⟶ W) (k : W ⟶ X)
    (h : R.obj.map f s • M.val.restrictₛₗ g m = 0) :
    R.obj.map (f ≫ k) s • M.val.restrictₛₗ (g ≫ k) m = 0 := by
  rw [PresheafOfModules.restrictₛₗ_apply, M.val.map_comp_apply, CategoryTheory.Functor.map_comp,
    CommRingCat.comp_apply]
  exact (M.val.map_smul k _ _).symm.trans ((congrArg (M.val.map k) h).trans (map_zero _))

/-- The submodule of a sheaf of modules `M` of the sections killed by a section `s` of `R` over
`U`, wherever both are defined: the sheaf analogue of `Submodule.torsionBy`. -/
noncomputable def torsionBy (M : SheafOfModules.{v} (ringCatSheaf R)) {U : Cᵒᵖ} (s : R.obj.obj U) :
    M.Submodule where
  obj V :=
    { carrier := {m | ∀ ⦃W : Cᵒᵖ⦄ (f : V ⟶ W) (g : U ⟶ W),
        R.obj.map g s • M.val.restrictₛₗ f m = 0}
      add_mem' hm hn W f g := by rw [map_add, smul_add, hm f g, hn f g, add_zero]
      zero_mem' W f g := by rw [map_zero, smul_zero]
      smul_mem' r m hm W f g := by
        have h : M.val.restrictₛₗ f (r • m) = R.obj.map f r • M.val.restrictₛₗ f m :=
          M.val.map_smul f r m
        rw [h, smul_comm, hm f g, smul_zero] }
  map {V V'} i m hm W f g := (congrArg _ (M.val.map_comp_apply i f m)).symm.trans (hm (i ≫ f) g)
  isSheaf V m hm W f g := by
    refine smul_eq_zero_of_mem (J.pullback_stable f.unop hm) _ _ fun X i hi ↦ ?_
    have h : R.obj.map (g ≫ i.op) s •
        M.val.restrictₛₗ (𝟙 (op X)) (M.val.restrictₛₗ (f ≫ i.op) m) = 0 := hi (𝟙 _) (g ≫ i.op)
    rwa [PresheafOfModules.restrictₛₗ_apply, M.val.map_id_apply,
      PresheafOfModules.restrictₛₗ_apply, M.val.map_comp_apply, CategoryTheory.Functor.map_comp,
      CommRingCat.comp_apply] at h

/-- A section `m` of `M` lies in `M.torsionBy s` exactly when the restrictions of `s` and `m` to
every object on which both are defined multiply to zero. -/
lemma mem_torsionBy_iff {M : SheafOfModules.{v} (ringCatSheaf R)} {U V : Cᵒᵖ} {s : R.obj.obj U}
    {m : M.val.obj V} :
    m ∈ (M.torsionBy s).toSubmodule.obj V ↔
      ∀ ⦃W : Cᵒᵖ⦄ (f : V ⟶ W) (g : U ⟶ W), R.obj.map g s • M.val.restrictₛₗ f m = 0 :=
  Iff.rfl

/-- The ideal of the sections of `R` over `U` that kill every section of `M` over every object
above `U`. -/
private def annihilatorIdeal (M : SheafOfModules.{v} (ringCatSheaf R)) (U : Cᵒᵖ) :
    Ideal (R.obj.obj U) :=
  ⨅ (V : Cᵒᵖ) (f : U ⟶ V), (Module.annihilator (R.obj.obj V) (M.val.obj V)).comap (R.obj.map f).hom

private lemma mem_annihilatorIdeal_iff {M : SheafOfModules.{v} (ringCatSheaf R)} {U : Cᵒᵖ}
    {s : R.obj.obj U} : s ∈ annihilatorIdeal M U ↔
      ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (m : M.val.obj V), R.obj.map f s • m = 0 := by
  simp only [annihilatorIdeal, Submodule.mem_iInf, Ideal.mem_comap, Module.mem_annihilator]

private lemma map_mem_annihilatorIdeal {M : SheafOfModules.{v} (ringCatSheaf R)} {U V : Cᵒᵖ}
    (i : U ⟶ V) {s : R.obj.obj U} (hs : s ∈ annihilatorIdeal M U) :
    R.obj.map i s ∈ annihilatorIdeal M V :=
  mem_annihilatorIdeal_iff.mpr fun W f m ↦ by
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    exact mem_annihilatorIdeal_iff.mp hs (i ≫ f) m

private lemma mem_annihilatorIdeal_of_mem {M : SheafOfModules.{v} (ringCatSheaf R)} {U : Cᵒᵖ}
    {S : Sieve U.unop} (hS : S ∈ J U.unop) {s : R.obj.obj U}
    (h : ∀ ⦃V : C⦄ (f : V ⟶ U.unop), S f → R.obj.map f.op s ∈ annihilatorIdeal M (op V)) :
    s ∈ annihilatorIdeal M U :=
  mem_annihilatorIdeal_iff.mpr fun V f m ↦
    smul_eq_zero_of_mem (J.pullback_stable f.unop hS) _ _ fun W i hi ↦ by
      have h' := mem_annihilatorIdeal_iff.mp (h _ hi) (𝟙 _) (M.val.restrictₛₗ i.op m)
      rw [CategoryTheory.Functor.map_id, CommRingCat.id_apply, op_comp, Functor.map_comp,
        CommRingCat.comp_apply] at h'
      exact h'

/-- The annihilator of a sheaf of modules `M` over a sheaf of commutative rings `R`: the ideal
sheaf whose sections over `U` are the sections of `R` that kill every section of `M` over every
object above `U` (`mem_annihilator_sections_iff`). It is the largest ideal sheaf `N` with
`N • M = 0` (`le_annihilator_iff`). -/
noncomputable def annihilator (M : SheafOfModules.{v} (ringCatSheaf R)) :
    (SheafOfModules.unit (ringCatSheaf R)).Submodule where
  obj U := annihilatorIdeal M U
  map i _ hs := map_mem_annihilatorIdeal i hs
  isSheaf _ _ hs := mem_annihilatorIdeal_of_mem hs fun _ _ hf ↦ hf

/-- A section `s` of `R` over `U` lies in the annihilator of `M` exactly when its restrictions
kill every section of `M` over every object above `U`. -/
lemma mem_annihilator_sections_iff {M : SheafOfModules.{v} (ringCatSheaf R)} {U : Cᵒᵖ}
    {s : R.obj.obj U} :
    s ∈ M.annihilator.sections U ↔
      ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (m : M.val.obj V), R.obj.map f s • m = 0 := by
  rw [Submodule.mem_sections]
  exact mem_annihilatorIdeal_iff

/-- The sections of the annihilator of `M` over `U` kill the sections of `M` over `U`. -/
lemma smul_eq_zero_of_mem_annihilator {M : SheafOfModules.{v} (ringCatSheaf R)} {U : Cᵒᵖ}
    {s : R.obj.obj U} (hs : s ∈ M.annihilator.sections U) (m : M.val.obj U) : s • m = 0 := by
  have h := mem_annihilator_sections_iff.mp hs (𝟙 U) m
  rwa [CategoryTheory.Functor.map_id, CommRingCat.id_apply] at h

/-- An ideal sheaf `N` lies in the annihilator of `M` exactly when, over every object, the
sections of `N` kill the sections of `M`. -/
lemma le_annihilator_iff {M : SheafOfModules.{v} (ringCatSheaf R)}
    {N : (SheafOfModules.unit (ringCatSheaf R)).Submodule} :
    N ≤ M.annihilator ↔ ∀ U, ∀ s ∈ N.sections U, ∀ m : M.val.obj U, s • m = 0 := by
  refine ⟨fun h U s hs ↦ smul_eq_zero_of_mem_annihilator (Submodule.le_iff_sections.mp h U hs),
    fun h ↦ Submodule.le_iff_sections.mpr fun U s hs ↦ mem_annihilator_sections_iff.mpr
      fun V f ↦ h V _ (N.map_sections_le f (Ideal.mem_map_of_mem _ hs))⟩

/-- A section of `R` kills `M` exactly when `M` is its own submodule of sections killed by it. -/
lemma mem_annihilator_sections_iff_torsionBy_eq_top {M : SheafOfModules.{v} (ringCatSheaf R)}
    {U : Cᵒᵖ} {s : R.obj.obj U} : s ∈ M.annihilator.sections U ↔ M.torsionBy s = ⊤ := by
  rw [mem_annihilator_sections_iff]
  constructor
  · exact fun h ↦ top_le_iff.mp (Submodule.le_iff.mpr fun V m _ ↦
      mem_torsionBy_iff.mpr fun W f g ↦ h g _)
  · intro h V f m
    have hm : m ∈ (M.torsionBy s).toSubmodule.obj V := by
      rw [h, Submodule.toSubmodule_top]
      exact _root_.Submodule.mem_top
    have := mem_torsionBy_iff.mp hm (𝟙 V) f
    rwa [PresheafOfModules.restrictₛₗ_apply, M.val.map_id_apply] at this

/-! ### Functoriality -/

/-- The annihilator of a sheaf of modules kills its submodules. -/
lemma annihilator_le_of_mono {M N : SheafOfModules.{v} (ringCatSheaf R)} (φ : M ⟶ N) [Mono φ] :
    N.annihilator ≤ M.annihilator :=
  le_annihilator_iff.mpr fun U s hs m ↦
    have : Mono φ.val := inferInstanceAs (Mono ((forget _).map φ))
    PresheafOfModules.injective_of_mono φ.val U <| by
      rw [val_app_smul, smul_eq_zero_of_mem_annihilator hs, map_zero]

/-- If a morphism `P ⟶ M` from a presheaf of modules to a sheaf of modules is locally surjective,
for instance if `M` is the sheafification of `P`, then a section of `R` that kills its image
kills `M`. -/
lemma mem_annihilator_sections_of_isLocallySurjective {M : SheafOfModules.{v} (ringCatSheaf R)}
    {P : PresheafOfModules.{v} (ringCatSheaf R).obj} (φ : P ⟶ M.val)
    [PresheafOfModules.IsLocallySurjective J φ] {U : Cᵒᵖ} {s : (ringCatSheaf R).obj.obj U}
    (hs : ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (p : P.obj V), (ringCatSheaf R).obj.map f s • φ.app V p = 0) :
    s ∈ M.annihilator.sections U :=
  mem_annihilator_sections_iff.mpr fun V f m ↦
    smul_eq_zero_of_mem (Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf _).map φ) m)
      _ _ fun W i hi ↦ by
        -- `toPresheaf` keeps the sections and the maps on them, but `Presheaf.imageSieve_apply`
        -- only rewrites up to unfolding it, so the membership is restated by definition
        obtain ⟨p, hp⟩ : ∃ p : P.obj (op W), φ.app (op W) p = M.val.restrictₛₗ i.op m := hi
        have h := hs (f ≫ i.op) p
        rw [hp, CategoryTheory.Functor.map_comp] at h
        exact h

section Epi

variable [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

/-- The annihilator of a sheaf of modules kills its quotients. -/
lemma annihilator_le_of_epi {M N : SheafOfModules.{v} (ringCatSheaf R)} (φ : M ⟶ N) [Epi φ] :
    M.annihilator ≤ N.annihilator :=
  Submodule.le_iff_sections.mpr fun _ _ hs ↦
    mem_annihilator_sections_of_isLocallySurjective φ.val fun V f m ↦
      (val_app_smul φ _ m).symm.trans <|
        (congrArg (φ.val.app V) (mem_annihilator_sections_iff.mp hs f m)).trans (map_zero _)

end Epi

/-- Isomorphic sheaves of modules have the same annihilator. -/
lemma annihilator_eq_of_iso {M N : SheafOfModules.{v} (ringCatSheaf R)} (e : M ≅ N) :
    M.annihilator = N.annihilator :=
  le_antisymm (annihilator_le_of_mono e.inv) (annihilator_le_of_mono e.hom)

/-- A sheaf of modules is zero exactly when its annihilator is the unit ideal sheaf. -/
@[simp]
lemma annihilator_eq_top_iff {M : SheafOfModules.{v} (ringCatSheaf R)} :
    M.annihilator = ⊤ ↔ IsZero M := by
  rw [← top_le_iff, le_annihilator_iff, IsZero.iff_id_eq_zero]
  refine ⟨fun h ↦ ?_, fun h U s _ m ↦ ?_⟩
  · ext U m
    exact (one_smul _ m).symm.trans (h U 1 (by simp) m)
  · have hm : m = 0 := congr($(congrArg Hom.val h).app U m)
    rw [hm, smul_zero]

/-- The annihilator of the sheaf of rings `R`, as a module over itself, is zero. -/
@[simp]
lemma annihilator_unit : (unit (ringCatSheaf R)).annihilator = ⊥ :=
  le_bot_iff.mp <| Submodule.le_iff_sections.mpr fun U s hs ↦ by
    rw [Submodule.bot_sections, Ideal.mem_bot]
    have h : s * 1 = 0 := smul_eq_zero_of_mem_annihilator hs (1 : R.obj.obj U)
    rwa [mul_one] at h

/-- An ideal sheaf `N` kills the sheaf of modules of an ideal sheaf `N'` exactly when `N * N'` is
zero. -/
@[simp]
lemma le_annihilator_toSheafOfModules_iff {N N' : (unit (ringCatSheaf R)).Submodule} :
    N ≤ N'.toSheafOfModules.annihilator ↔ N * N' = ⊥ := by
  rw [← le_bot_iff, Submodule.mul_le_iff_sections, le_annihilator_iff]
  simp only [Ideal.mul_le, Submodule.bot_sections, Ideal.mem_bot]
  exact forall₃_congr fun U s _ ↦
    ⟨fun h m hm ↦ (N'.val_toSheafOfModules_smul s ⟨m, Submodule.mem_sections.mp hm⟩).symm.trans
      (congrArg _ (h ⟨m, _⟩)),
      fun h m ↦ Subtype.ext <| (N'.val_toSheafOfModules_smul s m).trans
        (h m.val (Submodule.mem_sections.mpr m.property))⟩

section Exact

variable [HasSheafify J AddCommGrpCat.{v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

/-- **Annihilators in exact sequences.** In an exact sequence `M₁ ⟶ M₂ ⟶ M₃` of sheaves of
modules, the product of the annihilators of `M₁` and `M₃` kills `M₂`. -/
theorem annihilator_mul_annihilator_le_of_exact
    {S : ShortComplex (SheafOfModules.{v} (ringCatSheaf R))} (hS : S.Exact) :
    S.X₁.annihilator * S.X₃.annihilator ≤ S.X₂.annihilator := by
  refine (Submodule.mul_le_iff_sections _ _ _).mpr fun U ↦ Ideal.mul_le.mpr fun a ha b hb ↦
    mem_annihilator_sections_iff.mpr fun V f m ↦ ?_
  have hbm : S.g.val.app V (R.obj.map f b • m) = 0 := by
    rw [val_app_smul]
    exact mem_annihilator_sections_iff.mp hb f _
  rw [map_mul, mul_smul]
  refine smul_eq_zero_of_mem ((hS.map (toSheaf _)).imageSieve_mem _ hbm) _ _ fun W i hi ↦ ?_
  -- by definition of the image sieve: `toSheaf` keeps the sections and the maps on them
  obtain ⟨y, hy⟩ : ∃ y : S.X₁.val.obj (op W), S.f.val.app (op W) y =
      S.X₂.val.restrictₛₗ i.op (R.obj.map f b • m) := hi
  have ha' := mem_annihilator_sections_iff.mp ha (f ≫ i.op) y
  rw [CategoryTheory.Functor.map_comp, CommRingCat.comp_apply] at ha'
  rw [← hy, ← val_app_smul, ha', map_zero]

end Exact

/-- The annihilator of the quotient `R ⧸ N` of the sheaf of rings by an ideal sheaf `N` is `N`. -/
@[simp]
theorem annihilator_cokernel_ι [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (N : (unit (ringCatSheaf R)).Submodule) : (cokernel N.ι).annihilator = N := by
  -- the image `π 1` of the unit section, and the exactness of `N ⟶ R ⟶ R ⧸ N`
  have hS : (ShortComplex.mk N.ι (cokernel.π N.ι) (cokernel.condition _)).Exact :=
    ShortComplex.exact_cokernel _
  have hπ (U : Cᵒᵖ) (s t : R.obj.obj U) :
      (cokernel.π N.ι).val.app U (s * t : R.obj.obj U) = s • (cokernel.π N.ι).val.app U t :=
    val_app_smul (cokernel.π N.ι) s (m := t)
  refine le_antisymm (Submodule.le_iff_sections.mpr fun U s hs ↦ ?_)
    (Submodule.le_iff_sections.mpr fun U s hs ↦ ?_)
  · have hs₀ : (cokernel.π N.ι).val.app U s = 0 := by
      rw [← mul_one s, hπ]
      exact smul_eq_zero_of_mem_annihilator hs _
    refine Submodule.mem_sections.mpr (N.isSheaf s (J.superset_covering (fun V f hf ↦ ?_)
      ((hS.map (toSheaf _)).imageSieve_mem s hs₀)))
    -- by definition of the image sieve: `toSheaf` keeps the sections and the maps on them
    obtain ⟨y, hy⟩ : ∃ y : N.toSheafOfModules.val.obj (op V), N.ι.val.app (op V) y =
      (unit (ringCatSheaf R)).val.map f.op s := hf
    refine (N.toSubmodule.toSubfunctor_sieveOfSection_apply s f).mpr ?_
    rw [← hy]
    exact N.toSubmodule.ι_app_mem (op V) y
  · refine mem_annihilator_sections_of_isLocallySurjective (cokernel.π N.ι).val
      fun V f (t : R.obj.obj V) ↦ (hπ V (R.obj.map f s) t).symm.trans ?_
    have hs' : R.obj.map f s * t ∈ N.toSubmodule.obj V := Submodule.mem_sections.mp <|
      (N.sections V).mul_mem_right t (N.map_sections_le f (Ideal.mem_map_of_mem _ hs))
    exact congr($(congrArg Hom.val (cokernel.condition N.ι)).app V ⟨_, hs'⟩)

/-! ### Multiplication by a global section -/

/-- A global section `a` of `R` kills the kernel of multiplication by `a` on `R`. -/
theorem ofSections_singleton_le_annihilator_kernel (a : (unit (ringCatSheaf R)).sections) :
    Submodule.ofSections {a} ≤
      (kernel ((unit (ringCatSheaf R)).unitHomEquiv.symm a)).annihilator := by
  let φ := (unit (ringCatSheaf R)).unitHomEquiv.symm a
  rw [Submodule.ofSections_le_iff, Set.forall_mem_singleton]
  intro U
  refine mem_annihilator_sections_iff.mpr fun V f m ↦ ?_
  -- the forgetful functor to presheaves of modules sends a morphism `ψ` to `ψ.val` by definition
  have : Mono (kernel.ι φ).val := inferInstanceAs (Mono ((forget _).map _))
  refine PresheafOfModules.injective_of_mono (kernel.ι φ).val V ?_
  refine (val_app_smul (kernel.ι φ) _ m).trans (.trans ?_ (map_zero _).symm)
  exact (unitHomEquiv_symm_val_app_eq_smul a f _).symm.trans
    congr($(congrArg Hom.val (kernel.condition φ)).app V m)

/-- A global section `a` of `R` kills the cokernel of multiplication by `a` on `R`. -/
theorem ofSections_singleton_le_annihilator_cokernel [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] (a : (unit (ringCatSheaf R)).sections) :
    Submodule.ofSections {a} ≤
      (cokernel ((unit (ringCatSheaf R)).unitHomEquiv.symm a)).annihilator := by
  let φ := (unit (ringCatSheaf R)).unitHomEquiv.symm a
  rw [Submodule.ofSections_le_iff, Set.forall_mem_singleton]
  intro U
  refine mem_annihilator_sections_of_isLocallySurjective (cokernel.π φ).val fun V f r ↦ ?_
  refine (val_app_smul (cokernel.π φ) _ r).symm.trans
    ((congrArg ((cokernel.π φ).val.app V) (unitHomEquiv_symm_val_app_eq_smul a f r).symm).trans ?_)
  exact congr($(congrArg Hom.val (cokernel.condition φ)).app V r)

section Tensor

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})] {R : Sheaf J CommRingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The annihilator of a sheaf of modules `M` kills every tensor product `M ⊗ N`. -/
theorem annihilator_le_annihilator_tensorObj_left (M N : SheafOfModules.{u} (ringCatSheaf R)) :
    M.annihilator ≤ (M ⊗ N).annihilator := by
  rw [annihilator_eq_of_iso (M.tensorUnderlyingIso N)]
  let P := M.val ⊗ N.val
  let φ : P ⟶ ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj P).val :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app P
  -- The map of abelian presheaves underlying `φ` is `toSheafify`, by definition: this is
  -- `PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app`. It cannot be used to
  -- rewrite, because the target of the unit is the sheafification restricted along `𝟙`.
  have : PresheafOfModules.IsLocallySurjective J φ :=
    inferInstanceAs (Presheaf.IsLocallySurjective J (CategoryTheory.toSheafify J P.presheaf))
  refine Submodule.le_iff_sections.mpr fun U s hs ↦
    mem_annihilator_sections_of_isLocallySurjective φ fun V f p ↦
      ((φ.app V).hom.map_smul _ p).symm.trans <| (congrArg (φ.app V) ?_).trans (map_zero _)
  -- the sections of `M.val ⊗ N.val` over `V` are the tensor product of the modules of sections
  refine TensorProduct.inductionOn (R := R.obj.obj V) (M := M.val.obj V) (N := N.val.obj V)
    (motive := fun p ↦ R.obj.map f s • p = 0) p (fun m n ↦ ?_) fun x y hx hy ↦ ?_
  · rw [TensorProduct.smul_tmul', mem_annihilator_sections_iff.mp hs f m, TensorProduct.zero_tmul]
  · rw [smul_add, hx, hy, add_zero]

/-- The annihilator of a sheaf of modules `N` kills every tensor product `M ⊗ N`. -/
theorem annihilator_le_annihilator_tensorObj_right (M N : SheafOfModules.{u} (ringCatSheaf R)) :
    N.annihilator ≤ (M ⊗ N).annihilator :=
  (annihilator_le_annihilator_tensorObj_left N M).trans_eq (annihilator_eq_of_iso (β_ N M))

end Tensor

/-! ### Direct and inverse images -/

section PushforwardPullback

variable {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D} {F : C ⥤ D}
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})] {S : Sheaf K CommRingCat.{u}}
  [F.IsContinuous J K]
  (φ : ringCatSheaf R ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj (ringCatSheaf S))

/-- A section `s` of the base ring whose image kills `M` kills the direct image of `M`. -/
theorem mem_annihilator_sections_pushforward {M : SheafOfModules.{v} (ringCatSheaf S)} {U : Cᵒᵖ}
    {s : R.obj.obj U}
    (hs : (φ.hom.app U s : S.obj.obj (op (F.obj U.unop))) ∈
      M.annihilator.sections (op (F.obj U.unop))) :
    s ∈ ((pushforward.{v} φ).obj M).annihilator.sections U :=
  mem_annihilator_sections_iff.mpr fun V f (m : M.val.obj (op (F.obj V.unop))) ↦ by
    have h : φ.hom.app V (R.obj.map f s) = S.obj.map (F.map f.unop).op (φ.hom.app U s) :=
      φ.hom.naturality_apply f s
    have h' := mem_annihilator_sections_iff.mp hs (F.map f.unop).op m
    rw [← h] at h'
    exact h'

variable [(pushforward.{v} φ).IsRightAdjoint] [RepresentablyFlat F]

/-- If a section `s` of the base ring kills `M`, then its image kills the inverse image of `M`. The
functor of sites is assumed representably flat, as it is for a morphism of sites. -/
theorem app_mem_annihilator_sections_pullback {M : SheafOfModules.{v} (ringCatSheaf R)} {U : Cᵒᵖ}
    {s : R.obj.obj U} (hs : s ∈ M.annihilator.sections U) :
    (φ.hom.app U s : S.obj.obj (op (F.obj U.unop))) ∈
      ((pullback.{v} φ).obj M).annihilator.sections (op (F.obj U.unop)) := by
  refine mem_annihilator_sections_iff_torsionBy_eq_top.mpr
    (Submodule.eq_top_of_forall_unit_app_mem φ _ fun V m ↦ mem_torsionBy_iff.mpr fun W f g ↦ ?_)
  let G := (pullback φ).obj M
  let η := (pullbackPushforwardAdjunction φ).unit.app M
  -- by flatness both restrictions to `W` factor through the image of an object `X` above `U`, `V`
  let X := IsCofiltered.min (StructuredArrow.mk g.unop) (StructuredArrow.mk f.unop)
  let p : X ⟶ StructuredArrow.mk g.unop := IsCofiltered.minToLeft _ _
  let q : X ⟶ StructuredArrow.mk f.unop := IsCofiltered.minToRight _ _
  let a : U ⟶ op X.right := p.right.op
  let b : V ⟶ op X.right := q.right.op
  have hg : g = (F.map a.unop).op ≫ X.hom.op := congrArg Quiver.Hom.op (StructuredArrow.w p).symm
  have hf : f = (F.map b.unop).op ≫ X.hom.op := congrArg Quiver.Hom.op (StructuredArrow.w q).symm
  have hs' : φ.hom.app _ (R.obj.map a s) = S.obj.map (F.map a.unop).op (φ.hom.app U s) :=
    φ.hom.naturality_apply a s
  have hm : η.val.app _ (M.val.restrictₛₗ b m) =
      G.val.restrictₛₗ (F.map b.unop).op (η.val.app V m) :=
    PresheafOfModules.naturality_apply η.val b m
  -- over `X` the restrictions of `s` and `m` multiply to zero, hence so do their images
  have h : S.obj.map (F.map a.unop).op (φ.hom.app U s) •
      G.val.restrictₛₗ (F.map b.unop).op (η.val.app V m) = 0 := by
    rw [← hs', ← hm]
    exact ((η.val.app _).hom.map_smul _ _).symm.trans <|
      (congrArg (η.val.app _) (mem_annihilator_sections_iff.mp hs a _)).trans (map_zero _)
  rw [hg, hf]
  exact smul_restrictₛₗ_comp_eq_zero _ _ X.hom.op h

end PushforwardPullback

section Stalk

open TopologicalSpace TopCat.Presheaf

/-- On a topological space, a section of `R` over `U` kills `M` exactly when its germs at the points
of `U` kill the stalks of `M`. -/
theorem mem_annihilator_sections_iff_forall_germ_smul {X : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
    {M : SheafOfModules.{u} (ringCatSheaf R)} {U : Opens X} {s : R.obj.obj (op U)} :
    s ∈ (annihilator (R := R) M).sections (op U) ↔ ∀ (x : X) (hx : x ∈ U)
      (m : ↑(stalk M.val.presheaf x)), TopCat.Presheaf.germ R.obj U x hx s • m = 0 := by
  refine (mem_annihilator_sections_iff (R := R)).trans ⟨fun h x hx m ↦ ?_, fun h V f m ↦ ?_⟩
  · obtain ⟨V, hVU, hxV, m, rfl⟩ := exists_le_germ_eq M.val.presheaf m hx
    rw [← germ_res_apply R.obj (homOfLE hVU) x hxV s]
    refine (M.val.germ_smul (R := R.obj) x V hxV _ m).symm.trans ?_
    exact (congrArg _ (h (homOfLE hVU).op m)).trans (map_zero _)
  · refine TopCat.Presheaf.section_ext ⟨M.val.presheaf, M.isSheaf⟩ _ _ _ fun x hx ↦ ?_
    have hs : TopCat.Presheaf.germ R.obj V.unop x hx (R.obj.map f s) =
        TopCat.Presheaf.germ R.obj U x (f.unop.le hx) s :=
      germ_res_apply R.obj f.unop x hx s
    refine (M.val.germ_smul (R := R.obj) x _ hx _ m).trans ?_
    exact (congrArg (· • TopCat.Presheaf.germ M.val.presheaf _ x hx m) hs).trans <|
      (h x (f.unop.le hx) _).trans (map_zero _).symm

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}

/-- On a topological space, an ideal sheaf `N` kills a sheaf of modules `M` exactly when its stalks
kill the stalks of `M`. -/
theorem le_annihilator_iff_forall_stalkIdeal_le {M : SheafOfModules.{u} (ringCatSheaf R)}
    {N : (SheafOfModules.unit (ringCatSheaf R)).Submodule} :
    N ≤ annihilator (R := R) M ↔
      ∀ x : X, N.stalkIdeal x ≤ Module.annihilator ↑(stalk R.obj x) ↑(stalk M.val.presheaf x) := by
  rw [Submodule.le_iff_sections (R := R)]
  refine ⟨fun h x a ha ↦ ?_, fun h U s hs ↦ ?_⟩
  · obtain ⟨U, hx, s, hs, rfl⟩ := Submodule.mem_stalkIdeal_iff.mp ha
    exact Module.mem_annihilator.mpr <|
      mem_annihilator_sections_iff_forall_germ_smul.mp (h _ hs) x hx
  · exact mem_annihilator_sections_iff_forall_germ_smul.mpr fun x hx ↦
      Module.mem_annihilator.mp (h x (Submodule.germ_mem_stalkIdeal hs hx))

/-- **Stalks of the annihilator.** On a topological space, the stalks of the annihilator of a sheaf
of modules of finite type are the annihilators of its stalks. The inclusion `≤` holds for every
sheaf of modules, by `SheafOfModules.le_annihilator_iff_forall_stalkIdeal_le`. -/
@[simp]
theorem stalkIdeal_annihilator (M : SheafOfModules.{u} (ringCatSheaf R))
    [hM : M.IsFiniteType] (x : X) :
    (annihilator (R := R) M).stalkIdeal x =
      Module.annihilator ↑(stalk R.obj x) ↑(stalk M.val.presheaf x) := by
  refine le_antisymm (le_annihilator_iff_forall_stalkIdeal_le.mp le_rfl x) fun a ha ↦ ?_
  obtain ⟨U, hxU, n, m, hm⟩ := (isFiniteType_iff_exists_span_germ_eq_top (M := M)).mp hM x
  obtain ⟨V, hVU, hxV, s, rfl⟩ := exists_le_germ_eq R.obj a hxU
  -- near `x`, the section `s` kills the generators `m i`
  have key (y : X) (hy : y ∈ V) (i : Fin n) : TopCat.Presheaf.germ M.val.presheaf V y hy
      (s • M.val.restrictₛₗ (homOfLE hVU).op (m i)) =
        TopCat.Presheaf.germ R.obj V y hy s •
          TopCat.Presheaf.germ M.val.presheaf U y (hVU hy) (m i) :=
    (M.val.germ_smul (R := R.obj) y V hy s _).trans
      (congrArg _ (germ_res_apply M.val.presheaf (homOfLE hVU) y hy (m i)))
  obtain ⟨W, hWV, _, hxW, hW⟩ := exists_forall_germ_eq_family M.val.presheaf hxV hxV
    (fun i ↦ s • M.val.restrictₛₗ (homOfLE hVU).op (m i)) 0 fun i ↦
      (key x hxV i).trans ((Module.mem_annihilator.mp ha _).trans (map_zero _).symm)
  refine Submodule.mem_stalkIdeal_iff.mpr ⟨W, hxW, R.obj.map (homOfLE hWV).op s,
    mem_annihilator_sections_iff_forall_germ_smul.mpr fun y hy t ↦ ?_,
    germ_res_apply R.obj (homOfLE hWV) x hxW s⟩
  rw [germ_res_apply R.obj (homOfLE hWV) y hy s]
  have ht : t ∈ Submodule.span ↑(stalk R.obj y) _ := (hm y (hVU (hWV hy))).ge trivial
  induction ht using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact (key y (hWV hy) i).symm.trans ((hW y hy i).trans (map_zero _))
  | zero => exact smul_zero _
  | add _ _ _ _ h h' => rw [smul_add, h, h', add_zero]
  | smul a _ _ h => rw [smul_comm, h, smul_zero]

/-- A section `s` of `R` over `U` kills the homology of a short complex `M₁ ⟶ M₂ ⟶ M₃` of sheaves of
modules exactly when, at every point `x` of `U`, the germ of `s` carries the kernel of
`(M₂)_x → (M₃)_x` into the image of `(M₁)_x → (M₂)_x`. -/
theorem _root_.CategoryTheory.ShortComplex.mem_annihilator_homology_sections_iff
    {S : ShortComplex (SheafOfModules.{u} (ringCatSheaf R))} {U : Opens X}
    {s : R.obj.obj (op U)} :
    s ∈ (annihilator (R := R) S.homology).sections (op U) ↔
      ∀ (x : X) (hx : x ∈ U) (z : (stalkFunctor R x).obj S.X₂), (stalkFunctor R x).map S.g z = 0 →
        ∃ w, (stalkFunctor R x).map S.f w = TopCat.Presheaf.germ R.obj U x hx s • z := by
  refine mem_annihilator_sections_iff_forall_germ_smul.trans (forall₂_congr fun x hx ↦ ?_)
  -- on stalks, `M₁ ⟶ Z ⟶ H ⟶ 0` and `0 ⟶ Z ⟶ M₂ ⟶ M₃` are exact, for the cycles `Z` and the
  -- homology `H` of the short complex; on objects `stalkFunctor R x` is by definition the stalk
  let F := stalkFunctor R x
  have hF {M N : SheafOfModules.{u} (ringCatSheaf R)} (φ : M ⟶ N) :
      ⇑(F.map φ) = PresheafOfModules.stalkMapCommRing (S := R.obj) x φ.val :=
    funext (stalkFunctor_map_apply φ)
  have h₁ : Function.Exact (F.map S.toCycles) (F.map S.homologyπ) := by
    rw [hF, hF]
    exact exact_stalkMapCommRing_of_exact (S := .mk _ _ S.toCycles_comp_homologyπ)
      (ShortComplex.exact_of_g_is_cokernel _ S.homologyIsCokernel) x
  have h₂ : Function.Exact (F.map S.iCycles) (F.map S.g) := by
    rw [hF, hF]
    exact exact_stalkMapCommRing_of_exact (S := .mk _ _ S.iCycles_g)
      (ShortComplex.exact_of_f_is_kernel _ S.cyclesIsKernel) x
  have hπ : Function.Surjective (F.map S.homologyπ) := by
    rw [hF]
    exact stalkMapCommRing_surjective_of_epi _ x
  have hi : Function.Injective (F.map S.iCycles) := by
    rw [hF]
    exact (mono_iff_forall_injective_stalkMapCommRing _).mp inferInstance x
  have hf (w) : F.map S.f w = F.map S.iCycles (F.map S.toCycles w) := by
    rw [← ModuleCat.comp_apply, ← F.map_comp, S.toCycles_i]
  constructor
  · intro h z hz
    obtain ⟨ζ, rfl⟩ := (h₂ z).mp hz
    obtain ⟨w, hw⟩ := (h₁ (TopCat.Presheaf.germ R.obj U x hx s • ζ)).mp
      (by rw [map_smul]; exact h _)
    exact ⟨w, (hf w).trans (by rw [hw, map_smul])⟩
  · intro h m
    obtain ⟨ζ, rfl⟩ := hπ m
    obtain ⟨w, hw⟩ := h (F.map S.iCycles ζ) (h₂.apply_apply_eq_zero ζ)
    have hw' := (hf w).symm.trans (hw.trans (map_smul _ _ ζ).symm)
    exact (map_smul _ _ ζ).symm.trans (hi hw' ▸ h₁.apply_apply_eq_zero w)

/-- A section `s` of `R` over `U` kills the homology in degree `i` of a cochain complex `K` of
sheaves of modules exactly when, at every point `x` of `U`, the germ of `s` carries the cycles of
degree `i` of the stalk complex `K_x` to boundaries. -/
theorem mem_annihilator_homology_sections_iff
    {K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ} {i : ℤ} {U : Opens X}
    {s : R.obj.obj (op U)} :
    s ∈ (annihilator (R := R) (K.homology i)).sections (op U) ↔
      ∀ (x : X) (hx : x ∈ U) (z : (stalkFunctor R x).obj (K.X i)),
        (stalkFunctor R x).map (K.d i (i + 1)) z = 0 →
          ∃ w, (stalkFunctor R x).map (K.d (i - 1) i) w =
            TopCat.Presheaf.germ R.obj U x hx s • z := by
  rw [annihilator_eq_of_iso (R := R) (K.homologyIsoSc' (i - 1) i (i + 1) (by simp) (by simp))]
  exact ShortComplex.mem_annihilator_homology_sections_iff

end Stalk

end SheafOfModules
