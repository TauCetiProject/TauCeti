/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Maps of two-term complexes

For a morphism `g : X₀ ⟶ X₁` and adjacent degrees `i₀ ≠ i₁` of a complex shape `c`, Mathlib's
`HomologicalComplex.double g hi₀₁` is the two-term complex `X₀ ⟶ X₁`. This file provides the
inclusion of `X₁` in degree `i₁`, the projection onto `X₀` in degree `i₀`, the degreewise
splitting of the short complex `X₁[i₁] ⟶ (X₀ ⟶ X₁) ⟶ X₀[i₀]` they form, and the map of two-term
complexes induced by a commutative square. It also compares the two-term complex of `F.map g`
with the termwise image under a functor `F` of the two-term complex of `g`, and computes the
homology of the two-term complex: it is a kernel of `g` in degree `i₀`, a cokernel of `g` in
degree `i₁`, and zero in every other degree; so the two-term complex of an isomorphism is
acyclic. It is moreover contractible. Nothing depends on the shape `c`.

The structural maps and `HomologicalComplex.doubleMap` need zero morphisms and a zero object; the
degreewise splitting, and the acyclicity and contractibility of the two-term complex of an
isomorphism, need a preadditive category with a zero object.

## Main definitions

* `HomologicalComplex.doubleι₁` and `HomologicalComplex.doubleπ₀`: the maps
  `X₁[i₁] ⟶ (X₀ ⟶ X₁)` and `(X₀ ⟶ X₁) ⟶ X₀[i₀]`.
* `HomologicalComplex.doubleShortComplex`: the short complex `X₁[i₁] ⟶ (X₀ ⟶ X₁) ⟶ X₀[i₀]`.
* `HomologicalComplex.doubleSplitting`: its degreewise splitting.
* `HomologicalComplex.doubleMap`: the map of two-term complexes induced by a commutative square,
  with its components `doubleMap_f₀` and `doubleMap_f₁`, functoriality `doubleMap_id` and
  `doubleMap_comp`, and naturality of `doubleι₁` and `doubleπ₀`. It is an isomorphism exactly when
  both its components are (`HomologicalComplex.isIso_doubleMap_iff`).
* `HomologicalComplex.doubleToMapHomologicalComplex`: the comparison `(F X₀ ⟶ F X₁) ⟶ F (X₀ ⟶ X₁)`
  for a functor `F`, an isomorphism compatible with `doubleι₁` and Mathlib's
  `singleMapHomologicalComplex` (`HomologicalComplex.doubleι₁_comp_doubleToMapHomologicalComplex`).
* `HomologicalComplex.mapDoubleIso`: the resulting isomorphism of `F (X₀ ⟶ X₁)` with
  `F X₀ ⟶ F X₁`.
* `HomologicalComplex.doubleToSingle`: the map `(X₀ ⟶ X₁) ⟶ Z[i₁]` given by a morphism `X₁ ⟶ Z`
  which vanishes on `X₀`, compatible with `doubleι₁` and `doubleMap`
  (`HomologicalComplex.doubleι₁_doubleToSingle`, `HomologicalComplex.doubleMap_doubleToSingle`).
  It is a quasi-isomorphism if `X₀ ⟶ X₁` is a monomorphism with cokernel `X₁ ⟶ Z`
  (`HomologicalComplex.quasiIso_doubleToSingle`), for instance for a short exact sequence in an
  abelian category (`CategoryTheory.ShortComplex.ShortExact.quasiIso_doubleToSingle`).
* `HomologicalComplex.doubleHomologyIso₀` and `HomologicalComplex.doubleHomologyIso₁`: the
  homology of `X₀ ⟶ X₁` in degree `i₀` is the point of any limit kernel fork of `g`, and in degree
  `i₁` the point of any colimit cokernel cofork of `g`, compatibly with the inclusion into `X₀`
  and the projection from `X₁` (`HomologicalComplex.homologyπ_doubleHomologyIso₀_hom_ι`,
  `HomologicalComplex.π_doubleHomologyIso₁_inv_homologyι` and
  `HomologicalComplex.homologyπ_doubleHomologyIso₁_hom`).
* `HomologicalComplex.isZero_double_homology`: the homology vanishes in every other degree.
* `HomologicalComplex.acyclic_double_of_isIso`: the two-term complex of an isomorphism is acyclic.
* `HomologicalComplex.doubleHomotopy`: the homotopy of two maps of two-term complexes given by a
  morphism `X₁ ⟶ Y₀`.
* `HomologicalComplex.doubleHomotopyToZero`: the null-homotopy of the identity of the two-term
  complex of an isomorphism `g`, with component `g⁻¹` from degree `i₁` to degree `i₀`
  (`HomologicalComplex.doubleHomotopyToZero_hom`) and zero otherwise
  (`HomologicalComplex.doubleHomotopyToZero_hom_eq_zero`).
* `HomologicalComplex.double_zero_d`: the two-term complex of the zero morphism has zero
  differential.
* `HomologicalComplex.double_d_eq_zero_iff`: the differential of the two-term complex of `g`
  between the degrees `i₀ ≠ i₁` vanishes exactly when `g` does.
* `HomologicalComplex.double_smul_d`: in a linear category, the differential of `X₀ --f • g--> X₁`
  is `f` times that of `X₀ --g--> X₁`, the two complexes having the same terms.
-/

public section

open CategoryTheory CategoryTheory.Limits ZeroObject

universe v u

namespace HomologicalComplex

section ZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  {X₀ X₁ : C} {g : X₀ ⟶ X₁} {ι : Type*} {c : ComplexShape ι} {i₀ i₁ : ι}
  (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁)
  {Y₀ Y₁ : C} {g' : Y₀ ⟶ Y₁} (τ₀ : X₀ ⟶ Y₀) (τ₁ : X₁ ⟶ Y₁) (comm : τ₀ ≫ g' = g ≫ τ₁)

/-- The map of two-term complexes `(X₀ ⟶ X₁) ⟶ (Y₀ ⟶ Y₁)` induced by a commutative square. -/
noncomputable def doubleMap : double g hi₀₁ ⟶ double g' hi₀₁ :=
  mkHomFromDouble hi₀₁ h (τ₀ ≫ (doubleXIso₀ g' hi₀₁).inv) (τ₁ ≫ (doubleXIso₁ g' hi₀₁ h).inv)
    (by simp [double_d g' hi₀₁ h, reassoc_of% comm])
    (fun k _ ↦ by rw [double_d_eq_zero₀ g' hi₀₁ _ _ h.symm, comp_zero])

/-- The degree-`i₀` component of `doubleMap` is `τ₀`. -/
@[simp]
theorem doubleMap_f₀ : (doubleMap hi₀₁ h τ₀ τ₁ comm).f i₀ =
    (doubleXIso₀ g hi₀₁).hom ≫ τ₀ ≫ (doubleXIso₀ g' hi₀₁).inv :=
  mkHomFromDouble_f₀ _ _ _ _ _ _

/-- The degree-`i₁` component of `doubleMap` is `τ₁`. -/
@[simp]
theorem doubleMap_f₁ : (doubleMap hi₀₁ h τ₀ τ₁ comm).f i₁ =
    (doubleXIso₁ g hi₀₁ h).hom ≫ τ₁ ≫ (doubleXIso₁ g' hi₀₁ h).inv :=
  mkHomFromDouble_f₁ _ _ _ _ _ _

variable (g) in
@[simp]
theorem doubleMap_id : doubleMap hi₀₁ h (𝟙 X₀) (𝟙 X₁) (by simp) = 𝟙 (double g hi₀₁) := by
  ext <;> simp

theorem doubleMap_comp {Z₀ Z₁ : C} {g'' : Z₀ ⟶ Z₁} (σ₀ : Y₀ ⟶ Z₀) (σ₁ : Y₁ ⟶ Z₁)
    (comm' : σ₀ ≫ g'' = g' ≫ σ₁) :
    doubleMap hi₀₁ h (τ₀ ≫ σ₀) (τ₁ ≫ σ₁) (by simp [comm', reassoc_of% comm]) =
      doubleMap hi₀₁ h τ₀ τ₁ comm ≫ doubleMap hi₀₁ h σ₀ σ₁ comm' := by
  ext <;> simp

/-- A map of two-term complexes with invertible components is an isomorphism. -/
instance isIso_doubleMap [IsIso τ₀] [IsIso τ₁] : IsIso (doubleMap hi₀₁ h τ₀ τ₁ comm) :=
  ⟨doubleMap hi₀₁ h (inv τ₀) (inv τ₁)
    (by simpa only [asIso_inv] using
      (CommSq.horiz_inv (f := asIso τ₀) (i := asIso τ₁) ⟨comm⟩).w),
    by ext <;> simp, by ext <;> simp⟩

/-- A map of two-term complexes is an isomorphism exactly when both its components are. -/
@[simp]
theorem isIso_doubleMap_iff :
    IsIso (doubleMap hi₀₁ h τ₀ τ₁ comm) ↔ IsIso τ₀ ∧ IsIso τ₁ := by
  refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · have : IsIso ((doubleMap hi₀₁ h τ₀ τ₁ comm).f i₀) := inferInstance
    rwa [doubleMap_f₀, isIso_comp_left_iff, isIso_comp_right_iff] at this
  · have : IsIso ((doubleMap hi₀₁ h τ₀ τ₁ comm).f i₁) := inferInstance
    rwa [doubleMap_f₁, isIso_comp_left_iff, isIso_comp_right_iff] at this

/-- The two-term complex of the zero morphism has zero differential. -/
@[simp]
theorem double_zero_d (i j : ι) : (double (0 : X₀ ⟶ X₁) hi₀₁).d i j = 0 := by
  by_cases h : i = i₀ ∧ j = i₁ ∧ i₀ ≠ i₁
  · obtain ⟨rfl, rfl, h⟩ := h
    simp [double_d _ hi₀₁ h]
  · -- The differential of `double` vanishes by definition outside this case.
    exact dite_eq_right h

include h in
/-- The differential of the two-term complex of `g` between the degrees `i₀ ≠ i₁` vanishes exactly
when `g` does. -/
@[simp]
theorem double_d_eq_zero_iff : (double g hi₀₁).d i₀ i₁ = 0 ↔ g = 0 := by
  rw [double_d _ hi₀₁ h]
  refine ⟨fun hg ↦ ?_, fun hg ↦ by rw [hg, zero_comp, comp_zero]⟩
  rwa [← cancel_epi (doubleXIso₀ g hi₀₁).hom, ← cancel_mono (doubleXIso₁ g hi₀₁ h).inv,
    Category.assoc, comp_zero, zero_comp]

variable (g) [DecidableEq ι]

/-- The inclusion of `X₁`, in degree `i₁`, into the two-term complex `X₀ ⟶ X₁`. -/
noncomputable def doubleι₁ : (single C c i₁).obj X₁ ⟶ double g hi₀₁ :=
  mkHomFromSingle (doubleXIso₁ g hi₀₁ h).inv fun k _ ↦ by
    rw [double_d_eq_zero₀ g hi₀₁ _ _ h.symm, comp_zero]

@[simp]
theorem doubleι₁_f₁ : (doubleι₁ g hi₀₁ h).f i₁ =
    (singleObjXSelf c i₁ X₁).hom ≫ (doubleXIso₁ g hi₀₁ h).inv :=
  mkHomFromSingle_f _ _

instance : IsIso ((doubleι₁ g hi₀₁ h).f i₁) := by
  rw [doubleι₁_f₁]
  infer_instance

/-- The projection of the two-term complex `X₀ ⟶ X₁` onto `X₀`, in degree `i₀`. -/
noncomputable def doubleπ₀ : double g hi₀₁ ⟶ (single C c i₀).obj X₀ :=
  mkHomFromDouble hi₀₁ h (singleObjXSelf c i₀ X₀).inv 0 (by simp [single_obj_d]) (by simp)

@[simp]
theorem doubleπ₀_f₀ : (doubleπ₀ g hi₀₁ h).f i₀ =
    (doubleXIso₀ g hi₀₁).hom ≫ (singleObjXSelf c i₀ X₀).inv :=
  mkHomFromDouble_f₀ _ _ _ _ _ _

instance : IsIso ((doubleπ₀ g hi₀₁ h).f i₀) := by
  rw [doubleπ₀_f₀]
  infer_instance

/-- The short complex `X₁[i₁] ⟶ (X₀ ⟶ X₁) ⟶ X₀[i₀]` splitting off the term in degree `i₁`. -/
noncomputable abbrev doubleShortComplex : ShortComplex (HomologicalComplex C c) :=
  ShortComplex.mk (doubleι₁ g hi₀₁ h) (doubleπ₀ g hi₀₁ h)
    (from_single_hom_ext ((isZero_single_obj_X c i₀ X₀ i₁ h.symm).eq_of_tgt _ _))

variable {g}

/-- The projection onto the degree-`i₀` term is natural. -/
@[reassoc (attr := simp)]
theorem doubleMap_doubleπ₀ : doubleMap hi₀₁ h τ₀ τ₁ comm ≫ doubleπ₀ g' hi₀₁ h =
    doubleπ₀ g hi₀₁ h ≫ (single C c i₀).map τ₀ := by
  ext
  · simp [doubleπ₀_f₀, single_map_f_self]
  · exact (isZero_single_obj_X c i₀ Y₀ i₁ h.symm).eq_of_tgt _ _

/-- The inclusion of the degree-`i₁` term is natural. -/
@[reassoc (attr := simp)]
theorem doubleι₁_doubleMap : doubleι₁ g hi₀₁ h ≫ doubleMap hi₀₁ h τ₀ τ₁ comm =
    (single C c i₁).map τ₁ ≫ doubleι₁ g' hi₀₁ h := by
  apply from_single_hom_ext
  simp [doubleι₁_f₁, single_map_f_self]

end ZeroMorphisms

section Homology

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  {X₀ X₁ : C} (g : X₀ ⟶ X₁) {ι : Type*} {c : ComplexShape ι} {i₀ i₁ : ι}
  (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁)

include h

/-- The cycles of the two-term complex `X₀ ⟶ X₁` in degree `i₀`, with their inclusion into `X₀`,
are a kernel of `g`. -/
noncomputable def doubleCyclesIsKernel [(double g hi₀₁).HasHomology i₀] :
    IsLimit (KernelFork.ofι (f := g) ((double g hi₀₁).iCycles i₀ ≫ (doubleXIso₀ g hi₀₁).hom)
      (by simpa [double_d g hi₀₁ h] using
        (double g hi₀₁).iCycles_d i₀ i₁ =≫ (doubleXIso₁ g hi₀₁ h).hom)) :=
  KernelFork.isLimitOfIsLimitOfIff ((double g hi₀₁).cyclesIsKernel i₀ i₁ (c.next_eq' hi₀₁)) g
    (doubleXIso₀ g hi₀₁) fun W φ ↦ by
      rw [double_d g hi₀₁ h]
      refine ⟨fun H ↦ by simpa using H =≫ (doubleXIso₁ g hi₀₁ h).hom, fun H ↦ ?_⟩
      simp [reassoc_of% H]

/-- The opcycles of the two-term complex `X₀ ⟶ X₁` in degree `i₁`, with their projection from
`X₁`, are a cokernel of `g`. -/
noncomputable def doubleOpcyclesIsCokernel [(double g hi₀₁).HasHomology i₁] :
    IsColimit (CokernelCofork.ofπ (f := g)
      ((doubleXIso₁ g hi₀₁ h).inv ≫ (double g hi₀₁).pOpcycles i₁)
      (by simpa [double_d g hi₀₁ h] using
        (doubleXIso₀ g hi₀₁).inv ≫= (double g hi₀₁).d_pOpcycles i₀ i₁)) :=
  -- `HomologicalComplex.opcyclesIsCokernel` also asks for homology in degree `i₀`, so this uses
  -- the cokernel property of the short complex in degree `i₁`, whose source is `c.prev i₁ = i₀`.
  CokernelCofork.isColimitOfIsColimitOfIff ((double g hi₀₁).sc i₁).opcyclesIsCokernel g
    (doubleXIso₁ g hi₀₁ h).symm fun W φ ↦ by
      obtain rfl := c.prev_eq' hi₀₁
      dsimp
      rw [double_d g hi₀₁ h]
      refine ⟨fun H ↦ by simpa using (doubleXIso₀ g hi₀₁).inv ≫= H, fun H ↦ ?_⟩
      rw [Category.assoc, Category.assoc, H, comp_zero]

omit h

variable {g hi₀₁}

/-- The homology in degree `i₀` of the two-term complex `X₀ ⟶ X₁` is the kernel of `g`. -/
noncomputable def doubleHomologyIso₀ [(double g hi₀₁).HasHomology i₀] (h : i₀ ≠ i₁)
    {kf : KernelFork g} (hkf : IsLimit kf) : (double g hi₀₁).homology i₀ ≅ kf.pt :=
  ((double g hi₀₁).isoHomologyπ (c.prev i₀) i₀ rfl (double_d_eq_zero₁ g hi₀₁ _ _ h)).symm ≪≫
    IsLimit.conePointUniqueUpToIso (doubleCyclesIsKernel g hi₀₁ h) hkf

/-- The homology in degree `i₁` of the two-term complex `X₀ ⟶ X₁` is the cokernel of `g`. -/
noncomputable def doubleHomologyIso₁ [(double g hi₀₁).HasHomology i₁] (h : i₀ ≠ i₁)
    {cc : CokernelCofork g} (hcc : IsColimit cc) : (double g hi₀₁).homology i₁ ≅ cc.pt :=
  (double g hi₀₁).isoHomologyι i₁ (c.next i₁) rfl (double_d_eq_zero₀ g hi₀₁ _ _ h.symm) ≪≫
    IsColimit.coconePointUniqueUpToIso (doubleOpcyclesIsCokernel g hi₀₁ h) hcc

/-- Under `doubleHomologyIso₀`, the inclusion of the kernel of `g` into `X₀` is the inclusion of
the cycles in degree `i₀`. -/
@[reassoc (attr := simp)]
theorem homologyπ_doubleHomologyIso₀_hom_ι [(double g hi₀₁).HasHomology i₀] (h : i₀ ≠ i₁)
    {kf : KernelFork g} (hkf : IsLimit kf) :
    (double g hi₀₁).homologyπ i₀ ≫ (doubleHomologyIso₀ h hkf).hom ≫ kf.ι =
      (double g hi₀₁).iCycles i₀ ≫ (doubleXIso₀ g hi₀₁).hom := by
  rw [doubleHomologyIso₀, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    isoHomologyπ_hom_inv_id_assoc]
  exact IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

/-- Under `doubleHomologyIso₁`, the projection of `X₁` onto the cokernel of `g` is the projection
onto the opcycles in degree `i₁`. -/
@[reassoc (attr := simp)]
theorem π_doubleHomologyIso₁_inv_homologyι [(double g hi₀₁).HasHomology i₁] (h : i₀ ≠ i₁)
    {cc : CokernelCofork g} (hcc : IsColimit cc) :
    cc.π ≫ (doubleHomologyIso₁ h hcc).inv ≫ (double g hi₀₁).homologyι i₁ =
      (doubleXIso₁ g hi₀₁ h).inv ≫ (double g hi₀₁).pOpcycles i₁ := by
  rw [doubleHomologyIso₁, Iso.trans_inv, Category.assoc, isoHomologyι_inv_hom_id,
    Category.comp_id]
  exact IsColimit.comp_coconePointUniqueUpToIso_inv _ _ WalkingParallelPair.one

/-- Under `doubleHomologyIso₁`, the projection of the cycles in degree `i₁` onto the homology is
their projection onto the cokernel of `g`. -/
@[reassoc (attr := simp)]
theorem homologyπ_doubleHomologyIso₁_hom [(double g hi₀₁).HasHomology i₁] (h : i₀ ≠ i₁)
    {cc : CokernelCofork g} (hcc : IsColimit cc) :
    (double g hi₀₁).homologyπ i₁ ≫ (doubleHomologyIso₁ h hcc).hom =
      (double g hi₀₁).iCycles i₁ ≫ (doubleXIso₁ g hi₀₁ h).hom ≫ cc.π := by
  rw [← cancel_mono (doubleHomologyIso₁ (hi₀₁ := hi₀₁) h hcc).inv,
    ← cancel_mono ((double g hi₀₁).homologyι i₁)]
  simp

variable (g hi₀₁) in
/-- The homology of the two-term complex `X₀ ⟶ X₁` vanishes outside degrees `i₀` and `i₁`. -/
theorem isZero_double_homology (k : ι) [(double g hi₀₁).HasHomology k] (h₀ : k ≠ i₀)
    (h₁ : k ≠ i₁) : IsZero ((double g hi₀₁).homology k) :=
  ((double g hi₀₁).exactAt_iff_isZero_homology k).mp
    (ExactAt.of_isZero (isZero_double_X g hi₀₁ k h₀ h₁))

end Homology

section Functor

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  {D : Type*} [Category D] [HasZeroMorphisms D] [HasZeroObject D] (F : C ⥤ D)
  [F.PreservesZeroMorphisms] {X₀ X₁ : C} (g : X₀ ⟶ X₁) {ι : Type*} {c : ComplexShape ι}
  {i₀ i₁ : ι} (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁)

/-- The comparison `(F X₀ ⟶ F X₁) ⟶ F (X₀ ⟶ X₁)` from the two-term complex of `F.map g` to the
termwise image under `F` of the two-term complex of `g`. -/
noncomputable def doubleToMapHomologicalComplex :
    double (F.map g) hi₀₁ ⟶ (F.mapHomologicalComplex c).obj (double g hi₀₁) :=
  mkHomFromDouble hi₀₁ h (F.map (doubleXIso₀ g hi₀₁).inv) (F.map (doubleXIso₁ g hi₀₁ h).inv)
    (by
      rw [Functor.mapHomologicalComplex_obj_d, double_d g _ h, ← F.map_comp, ← F.map_comp,
        Iso.inv_hom_id_assoc])
    (fun k _ ↦ by
      rw [Functor.mapHomologicalComplex_obj_d, double_d_eq_zero₀ g _ _ _ h.symm, F.map_zero,
        comp_zero])

@[simp]
theorem doubleToMapHomologicalComplex_f₀ : (doubleToMapHomologicalComplex F g hi₀₁ h).f i₀ =
    (doubleXIso₀ (F.map g) hi₀₁).hom ≫ F.map (doubleXIso₀ g hi₀₁).inv :=
  mkHomFromDouble_f₀ _ _ _ _ _ _

@[simp]
theorem doubleToMapHomologicalComplex_f₁ : (doubleToMapHomologicalComplex F g hi₀₁ h).f i₁ =
    (doubleXIso₁ (F.map g) hi₀₁ h).hom ≫ F.map (doubleXIso₁ g hi₀₁ h).inv :=
  mkHomFromDouble_f₁ _ _ _ _ _ _

/-- The two-term complex of `F.map g` is isomorphic to the termwise image under `F` of the two-term
complex of `g`. -/
instance isIso_doubleToMapHomologicalComplex :
    IsIso (doubleToMapHomologicalComplex F g hi₀₁ h) := by
  have (k : ι) : IsIso ((doubleToMapHomologicalComplex F g hi₀₁ h).f k) := by
    by_cases h₀ : k = i₀
    · subst h₀
      rw [doubleToMapHomologicalComplex_f₀]
      infer_instance
    by_cases h₁ : k = i₁
    · subst h₁
      rw [doubleToMapHomologicalComplex_f₁]
      infer_instance
    exact (isZero_double_X _ _ k h₀ h₁).isIso (F.map_isZero (isZero_double_X _ _ k h₀ h₁)) _
  exact Hom.isIso_of_components _

/-- The termwise image under `F` of the two-term complex `X₀ ⟶ X₁` is the two-term complex
`F X₀ ⟶ F X₁`. -/
noncomputable def mapDoubleIso :
    (F.mapHomologicalComplex c).obj (double g hi₀₁) ≅ double (F.map g) hi₀₁ :=
  (asIso (doubleToMapHomologicalComplex F g hi₀₁ h)).symm

@[simp]
theorem mapDoubleIso_inv :
    (mapDoubleIso F g hi₀₁ h).inv = doubleToMapHomologicalComplex F g hi₀₁ h :=
  (rfl)

/-- The comparison `doubleToMapHomologicalComplex` is compatible with the inclusions of the
degree-`i₁` terms, through Mathlib's comparison `singleMapHomologicalComplex` of single
complexes. -/
@[reassoc]
theorem doubleι₁_comp_doubleToMapHomologicalComplex [DecidableEq ι] :
    doubleι₁ (F.map g) hi₀₁ h ≫ doubleToMapHomologicalComplex F g hi₀₁ h =
      (singleMapHomologicalComplex F c i₁).inv.app X₁ ≫
        (F.mapHomologicalComplex c).map (doubleι₁ g hi₀₁ h) := by
  apply from_single_hom_ext
  rw [comp_f, comp_f, doubleι₁_f₁, doubleToMapHomologicalComplex_f₁,
    singleMapHomologicalComplex_inv_app_self, Functor.mapHomologicalComplex_map_f, doubleι₁_f₁]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp]

end Functor

section Augmentation

variable {ι : Type*} [DecidableEq ι] {c : ComplexShape ι} {i₀ i₁ : ι} (hi₀₁ : c.Rel i₀ i₁)
  (h : i₀ ≠ i₁)

section

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C] {X₀ X₁ Z : C}
  (g : X₀ ⟶ X₁) (π : X₁ ⟶ Z) (w : g ≫ π = 0)

/-- The map from the two-term complex `X₀ ⟶ X₁` to `Z`, in degree `i₁`, given by a morphism
`π : X₁ ⟶ Z` which vanishes on `X₀`. -/
noncomputable def doubleToSingle : double g hi₀₁ ⟶ (single C c i₁).obj Z :=
  mkHomToSingle ((doubleXIso₁ g hi₀₁ h).hom ≫ π) fun k hk ↦ by
    obtain rfl := c.prev_eq hk hi₀₁
    simp [double_d g hi₀₁ h, w]

@[simp]
theorem doubleToSingle_f₁ : (doubleToSingle hi₀₁ h g π w).f i₁ =
    ((doubleXIso₁ g hi₀₁ h).hom ≫ π) ≫ (singleObjXSelf c i₁ Z).inv :=
  mkHomToSingle_f _ _

/-- On the degree-`i₁` term, the map `doubleToSingle` is `π`. -/
@[reassoc (attr := simp)]
theorem doubleι₁_doubleToSingle :
    doubleι₁ g hi₀₁ h ≫ doubleToSingle hi₀₁ h g π w = (single C c i₁).map π := by
  apply from_single_hom_ext
  simp [single_map_f_self]

/-- The map `doubleToSingle` is natural in the two-term complex and in the target. -/
@[reassoc]
theorem doubleMap_doubleToSingle {Y₀ Y₁ Z' : C} {g' : Y₀ ⟶ Y₁} {π' : Y₁ ⟶ Z'} (w' : g' ≫ π' = 0)
    (τ₀ : X₀ ⟶ Y₀) (τ₁ : X₁ ⟶ Y₁) (comm : τ₀ ≫ g' = g ≫ τ₁) (σ : Z ⟶ Z')
    (hσ : τ₁ ≫ π' = π ≫ σ) :
    doubleMap hi₀₁ h τ₀ τ₁ comm ≫ doubleToSingle hi₀₁ h g' π' w' =
      doubleToSingle hi₀₁ h g π w ≫ (single C c i₁).map σ := by
  apply to_single_hom_ext
  simp [single_map_f_self, reassoc_of% hσ]

/-- The termwise image under a functor `F` of the map `doubleToSingle` is the map `doubleToSingle`
of the images under `F`. -/
@[reassoc]
theorem map_doubleToSingle_comp_singleMapHomologicalComplex_hom {D : Type*} [Category* D]
    [HasZeroMorphisms D] [HasZeroObject D] (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    (F.mapHomologicalComplex c).map (doubleToSingle hi₀₁ h g π w) ≫
        (singleMapHomologicalComplex F c i₁).hom.app Z =
      (mapDoubleIso F g hi₀₁ h).hom ≫ doubleToSingle hi₀₁ h (F.map g) (F.map π)
        (by rw [← F.map_comp, w, F.map_zero]) := by
  rw [← Iso.inv_comp_eq, mapDoubleIso_inv]
  apply to_single_hom_ext
  rw [comp_f, comp_f, doubleToMapHomologicalComplex_f₁, singleMapHomologicalComplex_hom_app_self,
    Functor.mapHomologicalComplex_map_f, doubleToSingle_f₁, doubleToSingle_f₁]
  simp only [F.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc]

/-- If `π : X₁ ⟶ Z` is a cokernel of `g`, the map `doubleToSingle` induces on homology in degree
`i₁` the identification of the homology of `X₀ ⟶ X₁` with `Z`. -/
@[reassoc (attr := simp)]
theorem homologyMap_doubleToSingle_comp_singleObjHomologySelfIso_hom
    [(double g hi₀₁).HasHomology i₁] (hπ : IsColimit (CokernelCofork.ofπ π w)) :
    homologyMap (doubleToSingle hi₀₁ h g π w) i₁ ≫ (singleObjHomologySelfIso c i₁ Z).hom =
      (doubleHomologyIso₁ h hπ).hom := by
  rw [← cancel_epi ((double g hi₀₁).homologyπ i₁)]
  refine Eq.trans ?_ (homologyπ_doubleHomologyIso₁_hom h hπ).symm
  simp [singleObjCyclesSelfIso_hom]

/-- **A monomorphism with cokernel `Z` gives a two-term resolution of `Z`**: if `g : X₀ ⟶ X₁` is a
monomorphism and `π : X₁ ⟶ Z` is a cokernel of `g`, the map from the two-term complex `X₀ ⟶ X₁` to
`Z` in degree `i₁` is a quasi-isomorphism. -/
theorem quasiIso_doubleToSingle [∀ k, (double g hi₀₁).HasHomology k] [Mono g]
    (hπ : IsColimit (CokernelCofork.ofπ π w)) : QuasiIso (doubleToSingle hi₀₁ h g π w) where
  quasiIsoAt k := by
    by_cases h₁ : k = i₁
    · subst h₁
      -- in degree `i₁` the homology of `X₀ ⟶ X₁` is its cokernel, which is `Z`
      have : IsIso (homologyMap (doubleToSingle hi₀₁ h g π w) k ≫
          (singleObjHomologySelfIso c k Z).hom) :=
        homologyMap_doubleToSingle_comp_singleObjHomologySelfIso_hom hi₀₁ h g π w hπ ▸ inferInstance
      rw [quasiIsoAt_iff_isIso_homologyMap]
      exact IsIso.of_isIso_comp_right _ (singleObjHomologySelfIso c k Z).hom
    · rw [quasiIsoAt_iff_exactAt' _ _ (exactAt_single_obj _ _ _ _ h₁)]
      by_cases h₀ : k = i₀
      · subst h₀
        exact (exactAt_iff_isZero_homology _ _).mpr <|
          (KernelFork.IsLimit.isZero_of_mono (doubleCyclesIsKernel g hi₀₁ h)).of_iso
            (doubleHomologyIso₀ h (doubleCyclesIsKernel g hi₀₁ h))
      · exact .of_isZero (isZero_double_X _ _ k h₀ h₁)

end

/-- **A short exact sequence `X ⟶ Y ⟶ Z` gives a two-term resolution of `Z`**: the map from the
two-term complex `X ⟶ Y` to `Z` in degree `i₁` is a quasi-isomorphism. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.quasiIso_doubleToSingle {C : Type u}
    [Category.{v} C] [Abelian C] {S : ShortComplex C} (hS : S.ShortExact) (hi₀₁ : c.Rel i₀ i₁)
    (h : i₀ ≠ i₁) : QuasiIso (doubleToSingle hi₀₁ h S.f S.g S.zero) :=
  have := hS.mono_f
  HomologicalComplex.quasiIso_doubleToSingle hi₀₁ h S.f S.g S.zero hS.gIsCokernel

end Augmentation

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {X₀ X₁ : C} (g : X₀ ⟶ X₁) {ι : Type*} [DecidableEq ι] {c : ComplexShape ι} {i₀ i₁ : ι}
  (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁)

/-- The short complex `X₁[i₁] ⟶ (X₀ ⟶ X₁) ⟶ X₀[i₀]` is split in each degree. -/
noncomputable def doubleSplitting (n : ι) :
    ((doubleShortComplex g hi₀₁ h).map (eval C c n)).Splitting :=
  if hn₀ : n = i₀ then
    .ofIsZeroOfIsIso _ (isZero_single_obj_X c i₁ X₁ n (hn₀.trans_ne h))
      (by subst hn₀; exact inferInstanceAs (IsIso ((doubleπ₀ g hi₀₁ h).f n)))
  else if hn₁ : n = i₁ then
    .ofIsIsoOfIsZero _ (by subst hn₁; exact inferInstanceAs (IsIso ((doubleι₁ g hi₀₁ h).f n)))
      (isZero_single_obj_X c i₀ X₀ n hn₀)
  else
    .ofIsZeroOfIsIso _ (isZero_single_obj_X c i₁ X₁ n hn₁)
      (isIso_of_source_target_iso_zero _ (isZero_double_X g hi₀₁ n hn₀ hn₁).isoZero
        (isZero_single_obj_X c i₀ X₀ n hn₀).isoZero)

/-- In degree `i₀`, the section of the splitting inverts the projection onto `X₀`. -/
theorem doubleSplitting_s₀ : (doubleSplitting g hi₀₁ h i₀).s =
    (singleObjXSelf c i₀ X₀).hom ≫ (doubleXIso₀ g hi₀₁).inv := by
  rw [← cancel_mono ((doubleπ₀ g hi₀₁ h).f i₀)]
  simpa [doubleπ₀_f₀] using (doubleSplitting g hi₀₁ h i₀).s_g

/-- In degree `i₁`, the retraction of the splitting inverts the inclusion of `X₁`. -/
theorem doubleSplitting_r₁ : (doubleSplitting g hi₀₁ h i₁).r =
    (doubleXIso₁ g hi₀₁ h).hom ≫ (singleObjXSelf c i₁ X₁).inv := by
  rw [← cancel_epi ((doubleι₁ g hi₀₁ h).f i₁)]
  simpa [doubleι₁_f₁] using (doubleSplitting g hi₀₁ h i₁).f_r

end Preadditive

section Homotopy

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {X₀ X₁ Y₀ Y₁ : C} {g : X₀ ⟶ X₁} {g' : Y₀ ⟶ Y₁} {ι : Type*} {c : ComplexShape ι} {i₀ i₁ : ι}
  (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁) {f f' : double g hi₀₁ ⟶ double g' hi₀₁} (s : X₁ ⟶ Y₀)
  (hf₀ : f.f i₀ =
    (doubleXIso₀ g hi₀₁).hom ≫ g ≫ s ≫ (doubleXIso₀ g' hi₀₁).inv + f'.f i₀)
  (hf₁ : f.f i₁ =
    (doubleXIso₁ g hi₀₁ h).hom ≫ s ≫ g' ≫ (doubleXIso₁ g' hi₀₁ h).inv + f'.f i₁)

open scoped Classical in
/-- Two maps `f`, `f'` of two-term complexes `(X₀ ⟶ X₁) ⟶ (Y₀ ⟶ Y₁)` are homotopic by a morphism
`s : X₁ ⟶ Y₀` if `f - f'` is `g ≫ s` in degree `i₀` and `s ≫ g'` in degree `i₁`. -/
noncomputable def doubleHomotopy : Homotopy f f' where
  hom i j :=
    if hij : i = i₁ ∧ j = i₀ then
      ((double g hi₀₁).XIsoOfEq hij.1).hom ≫ (doubleXIso₁ g hi₀₁ h).hom ≫ s ≫
        (doubleXIso₀ g' hi₀₁).inv ≫ ((double g' hi₀₁).XIsoOfEq hij.2.symm).hom
    else 0
  zero i j hij := dite_eq_right fun ⟨hi, hj⟩ ↦ hij (by rwa [hi, hj])
  comm k := by
    by_cases h₀ : k = i₀
    · subst h₀
      rw [dNext_eq _ hi₀₁, hf₀]
      simp [prevD, h, double_d g hi₀₁ h]
    by_cases h₁ : k = i₁
    · subst h₁
      rw [prevD_eq _ hi₀₁, hf₁]
      simp [dNext, double_d_eq_zero₀ g hi₀₁ _ _ h.symm, double_d g' hi₀₁ h]
    exact (isZero_double_X g hi₀₁ k h₀ h₁).eq_of_src _ _

/-- The component of `doubleHomotopy` from degree `i₁` to degree `i₀` is `s`. -/
@[simp]
theorem doubleHomotopy_hom : (doubleHomotopy hi₀₁ h s hf₀ hf₁).hom i₁ i₀ =
    (doubleXIso₁ g hi₀₁ h).hom ≫ s ≫ (doubleXIso₀ g' hi₀₁).inv := by
  simp [doubleHomotopy]

/-- The other components of `doubleHomotopy` vanish. -/
theorem doubleHomotopy_hom_eq_zero {i j : ι} (hij : ¬ (i = i₁ ∧ j = i₀)) :
    (doubleHomotopy hi₀₁ h s hf₀ hf₁).hom i j = 0 := by
  simp only [doubleHomotopy, dite_eq_right hij]

end Homotopy

section Acyclic

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {X₀ X₁ : C} (g : X₀ ⟶ X₁) [IsIso g] {ι : Type*} {c : ComplexShape ι} {i₀ i₁ : ι}
  (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁)

include h in
/-- The two-term complex `X₀ ⟶ X₁` of an isomorphism `g` is acyclic. -/
theorem acyclic_double_of_isIso : (double g hi₀₁).Acyclic := by
  have : IsIso ((double g hi₀₁).d i₀ i₁) := by
    rw [double_d g hi₀₁ h]
    infer_instance
  intro k
  by_cases h₀ : k = i₀
  · subst h₀
    rw [exactAt_iff' _ (c.prev k) k i₁ rfl (c.next_eq' hi₀₁),
      ShortComplex.exact_iff_mono _ (double_d_eq_zero₁ g hi₀₁ _ _ h)]
    exact inferInstanceAs (Mono ((double g hi₀₁).d k i₁))
  by_cases h₁ : k = i₁
  · subst h₁
    rw [exactAt_iff' _ i₀ k (c.next k) (c.prev_eq' hi₀₁) rfl,
      ShortComplex.exact_iff_epi _ (double_d_eq_zero₀ g hi₀₁ _ _ h.symm)]
    exact inferInstanceAs (Epi ((double g hi₀₁).d i₀ k))
  exact ExactAt.of_isZero (isZero_double_X g hi₀₁ k h₀ h₁)

/-- The two-term complex `X₀ ⟶ X₁` of an isomorphism `g` is contractible, by the inverse
of `g`. -/
noncomputable def doubleHomotopyToZero : Homotopy (𝟙 (double g hi₀₁)) 0 :=
  doubleHomotopy hi₀₁ h (inv g) (by simp) (by simp)

/-- The null-homotopy of the identity of the two-term complex of an isomorphism `g` is `g⁻¹` from
degree `i₁` to degree `i₀`. -/
@[simp]
theorem doubleHomotopyToZero_hom : (doubleHomotopyToZero g hi₀₁ h).hom i₁ i₀ =
    (doubleXIso₁ g hi₀₁ h).hom ≫ inv g ≫ (doubleXIso₀ g hi₀₁).inv :=
  doubleHomotopy_hom _ _ _ _ _

/-- The other components of the null-homotopy of the identity of the two-term complex of an
isomorphism vanish. -/
theorem doubleHomotopyToZero_hom_eq_zero {i j : ι} (hij : ¬ (i = i₁ ∧ j = i₀)) :
    (doubleHomotopyToZero g hi₀₁ h).hom i j = 0 :=
  doubleHomotopy_hom_eq_zero _ _ _ _ _ hij

end Acyclic

section Linear

variable {S : Type*} [Semiring S] {C : Type u} [Category.{v} C] [Preadditive C] [Linear S C]
  [HasZeroObject C] {X₀ X₁ : C} {ι : Type*} {c : ComplexShape ι} {i₀ i₁ : ι}
  (hi₀₁ : c.Rel i₀ i₁) (f : S)

/-- The differential of the two-term complex `X₀ --f • g--> X₁` is `f` times that of
`X₀ --g--> X₁`. Both complexes have the same terms by definition of `double`, so the two sides
have the same type up to unfolding. -/
lemma double_smul_d (g : X₀ ⟶ X₁) (i j : ι) :
    (double (f • g) hi₀₁).d i j = f • (double g hi₀₁).d i j := by
  -- The comparison isomorphisms `doubleXIso₀`, `doubleXIso₁` and the zero maps of the two
  -- complexes agree up to unfolding `double`; each case closes by `rfl` once the differentials
  -- are computed.
  by_cases hne : i₀ = i₁
  · -- When `i₀ = i₁`, both differentials vanish by definition of `double`.
    have hz (φ : X₀ ⟶ X₁) : (double φ hi₀₁).d i j = 0 := dite_eq_right (by tauto)
    rw [hz, hz, smul_zero]
    rfl
  by_cases hi : i = i₀
  · subst hi
    by_cases hj : j = i₁
    · subst hj
      rw [double_d _ hi₀₁ hne, double_d _ hi₀₁ hne]
      simp only [Linear.comp_smul, Linear.smul_comp]
      rfl
    · rw [double_d_eq_zero₁ _ hi₀₁ _ _ hj, double_d_eq_zero₁ _ hi₀₁ _ _ hj, smul_zero]
      rfl
  · rw [double_d_eq_zero₀ _ hi₀₁ _ _ hi, double_d_eq_zero₀ _ hi₀₁ _ _ hi, smul_zero]
    rfl

end Linear

end HomologicalComplex
