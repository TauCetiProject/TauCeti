/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Product
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus.Triviality
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
public import TauCeti.AlgebraicGeometry.Modules.SectionEvaluation

import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
import TauCeti.AlgebraicGeometry.LineBundle.Hom.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence
import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback
import TauCeti.CategoryTheory.Monoidal.InvertibleObject
import TauCeti.Topology.Sets.Closeds

/-!
# Base ideals of sections of a line bundle

A section of a line bundle has a zero scheme whose ideal sheaf is the image of evaluation at
the section on the dual bundle (`InvertibleSheaf.evaluationEquiv`). The zero scheme is unchanged
by transport along a line-bundle isomorphism (`InvertibleSheaf.zeroIdealSheaf_hom_app`) and by
multiplication by a global unit
(`InvertibleSheaf.zeroIdealSheaf_units_smul`). This also holds for a unit of the base ring
(`InvertibleSheaf.zeroIdealSheaf_base_smul`). On an integral scheme, two sections have the
same zero scheme exactly when they differ by a global unit
(`InvertibleSheaf.zeroIdealSheaf_eq_zeroIdealSheaf_iff`). The base ideal of a family of sections
is the sum of their zero ideals. It defines the scheme-theoretic base locus used as the centre
of a blowup resolving a linear system.

More generally, a morphism `ev : F ⟶ L` from a quasicoherent module pairs with the dual line
bundle to a functional `F ⊗ L∨ ⟶ 𝒪_X` (`InvertibleSheaf.dualEvaluation`). The morphism `ev`
factors through `J ⊗ L`, where `J` is the image ideal of this functional, by an epimorphism
(`InvertibleSheaf.toImageIdealSheafTensor`). For the evaluation of a family of sections on the
free module, `J` is the base ideal of the family.
For a map of line bundles, `InvertibleSheaf.comap_imageIdealSheaf_twistedToUnit` computes this
image ideal after pullback. The ideal vanishes precisely when the map pulls back to zero
(`InvertibleSheaf.comap_imageIdealSheaf_twistedToUnit_eq_bot_iff`).

## References

* The pullback vanishing criterion for a map of line bundles is adapted from Richard Eager's
  unpublished Lean formalization of Grassmannians.
* The zero ideal and its comparison up to global units follow the construction and
  `zeroDivisor_eq_iff_exists_smul` in
  `QPainleve/AlgebraicGeometry/CartierDivisor/ZeroDivisor.lean`.
* The pullback comparison is adapted from
  `QPainleve/AlgebraicGeometry/VectorBundle/SectionZeroLocus.lean`, and the factorization through
  the tensor product with the image ideal follows `exists_tensorLift_iff` in
  `QPainleve/AlgebraicGeometry/IdealSheaf/Tensor/Product.lean`, all from
  [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
  TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

universe u v

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X Y : Scheme.{u}} (L : InvertibleSheaf X)

/-- The ideal sheaf of the zero scheme of a section: the image of evaluation at the section on
the dual line bundle. -/
def zeroIdealSheaf (s : Γ(L.obj, ⊤)) : X.IdealSheafData :=
  (L.evaluationEquiv s).imageIdealSheaf

/-- The zero ideal sheaf of a section is the image ideal of evaluation at the section. -/
theorem zeroIdealSheaf_def (s : Γ(L.obj, ⊤)) :
    L.zeroIdealSheaf s = (L.evaluationEquiv s).imageIdealSheaf :=
  (rfl)

/-- A global section of a line bundle evaluates its dual in the structure sheaf. -/
def sectionFunctional (s : Γ(L.obj, ⊤)) : L.dual.obj ⟶ 𝟙_ X.Modules :=
  (eqToIso L.dual_obj : L.dual.obj ≅ (ihom L.obj).obj (𝟙_ X.Modules)).hom ≫ L.evaluationEquiv s

/-- The section functional is evaluation after identifying the dual with the internal Hom. -/
theorem sectionFunctional_def (s : Γ(L.obj, ⊤)) :
    L.sectionFunctional s =
      (eqToIso L.dual_obj : L.dual.obj ≅ (ihom L.obj).obj (𝟙_ X.Modules)).hom ≫
        L.evaluationEquiv s :=
  (rfl)

/-- A nonzero section over an integral scheme embeds the dual line bundle in the structure
sheaf. -/
theorem mono_sectionFunctional [IsIntegral X] {s : Γ(L.obj, ⊤)} (hs : s ≠ 0) :
    Mono (L.sectionFunctional s) := by
  rw [sectionFunctional_def]
  have := L.mono_evaluationEquiv hs
  infer_instance

/-- The image of the section functional is the ideal sheaf of the zero scheme. -/
@[simp]
theorem imageIdealSheaf_sectionFunctional (s : Γ(L.obj, ⊤)) :
    (L.sectionFunctional s).imageIdealSheaf = L.zeroIdealSheaf s := by
  rw [sectionFunctional_def, Hom.imageIdealSheaf_comp_iso, L.zeroIdealSheaf_def]

/-- On an affine open, the zero ideal sheaf consists of functions obtained by evaluating local
functionals at the section. -/
theorem zeroIdealSheaf_ideal (s : Γ(L.obj, ⊤)) (U : X.affineOpens) :
    (L.zeroIdealSheaf s).ideal U = (L.evaluationEquiv s).imageIdeal U :=
  Hom.imageIdealSheaf_ideal _ _

open Opposite in
/-- On a trivializing affine open, the zero ideal of a section is generated by its coordinate. -/
theorem zeroIdealSheaf_ideal_eq_span_trivializationCoordinate (s : Γ(L.obj, ⊤)) (U : X.affineOpens)
    (t : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ L.obj.over U) :
    (L.zeroIdealSheaf s).ideal U = Ideal.span
      {L.obj.trivializationCoordinate t (𝟙 U.val) (L.obj.presheaf.map U.val.leTop.op s)} := by
  let c := L.obj.trivializationCoordinate t (𝟙 U.val)
  let sU := L.obj.presheaf.map U.val.leTop.op s
  let a := c sU
  ext r
  rw [L.zeroIdealSheaf_ideal, Hom.mem_imageIdeal, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨φ, rfl⟩
    let ev : Γ(L.obj, U) →ₗ[Γ(X, U)] Γ(X, U) :=
      ((L.obj.ihomObjEquiv (𝟙_ X.Modules) U.val φ).val.app (op (Over.mk (𝟙 U.val)))).hom
    refine ⟨ev (L.obj.presheaf.map (𝟙 U.val).op (L.obj.trivializationGenerator t)), ?_⟩
    rw [evaluationEquiv_app]
    have hs := L.obj.eq_trivializationCoordinate_smul_map_trivializationGenerator t (𝟙 U.val) sU
    exact ((congrArg ev hs).trans ((ev.map_smul a _).trans
      ((smul_eq_mul _ _).trans (mul_comm _ _)))).symm
  · rintro ⟨b, rfl⟩
    let e := L.obj.trivializationCoordinateIso t
    -- `e.hom` lands in the unit sheaf `SheafOfModules.unit (X.ringCatSheaf.over U)`, which is by
    -- definition the slice `(𝟙_ X.Modules).over U` of the tensor unit, so it is a local functional
    -- on `L` over `U`. The identification is definitional only, so the steps below are term-mode
    -- compositions with the target written as `(𝟙_ X.Modules).over U.val`, not rewrites.
    let φ : Γ((ihom L.obj).obj (𝟙_ X.Modules), U.val) :=
      (L.obj.ihomObjEquiv (𝟙_ X.Modules) U.val).symm e.hom
    refine ⟨b • φ, ?_⟩
    have hφ : (L.evaluationEquiv s).app U.val φ = c sU := by
      refine (evaluationEquiv_app L s U.val φ).trans ?_
      exact (congrArg (fun q : L.obj.over U.val ⟶ (𝟙_ X.Modules).over U.val ↦
        q.val.app (op (Over.mk (𝟙 U.val))) sU)
        ((L.obj.ihomObjEquiv (𝟙_ X.Modules) U.val).apply_symm_apply e.hom)).trans
          (L.obj.trivializationCoordinate_apply t (𝟙 U.val) sU).symm
    exact ((L.evaluationEquiv s).app_smul b φ).trans
      ((congrArg (fun q : Γ(X, U) ↦ b • q) hφ).trans (smul_eq_mul b (c sU)))

/-- Transporting a section along an isomorphism of line bundles does not change its zero
scheme. -/
@[simp]
theorem zeroIdealSheaf_hom_app {K : InvertibleSheaf X} (e : L.obj ≅ K.obj) (s : Γ(L.obj, ⊤)) :
    K.zeroIdealSheaf (e.hom.app ⊤ s) = L.zeroIdealSheaf s := by
  -- Precomposition with `e` identifies the duals of `K` and `L`.
  let d : (ihom K.obj).obj (𝟙_ X.Modules) ≅ (ihom L.obj).obj (𝟙_ X.Modules) :=
    (MonoidalClosed.internalHom.mapIso e.op).app (𝟙_ X.Modules)
  have h : K.evaluationEquiv (e.hom.app ⊤ s) = d.hom ≫ L.evaluationEquiv s := by
    rw [evaluationEquiv_apply, evaluationEquiv_apply, ← unitHomEquivTop_symm_comp]
    exact dualHomUnitEquiv_symm_comp (L.obj.unitHomEquivTop.symm s) e.hom
  rw [zeroIdealSheaf_def, zeroIdealSheaf_def, h, Hom.imageIdealSheaf_comp_iso]

/-- Multiplying a section by a global unit does not change its zero scheme. -/
@[simp]
theorem zeroIdealSheaf_units_smul (u : Γ(X, ⊤)ˣ) (s : Γ(L.obj, ⊤)) :
    L.zeroIdealSheaf ((u : Γ(X, ⊤)) • s) = L.zeroIdealSheaf s := by
  simpa only [unitsGlobalSectionsMulEquivAut_apply_hom, globalSectionsSmul_app_top_apply] using
    L.zeroIdealSheaf_hom_app (unitsGlobalSectionsMulEquivAut L.obj u).asIso s

/-- Multiplying a section by a unit of the base ring does not change its zero scheme. -/
theorem zeroIdealSheaf_base_smul {R : Type u} [CommRing R] [X.Over (Spec (.of R))]
    {a : R} (ha : IsUnit a) (s : Γ(L.obj, ⊤)) :
    L.zeroIdealSheaf (a • s) = L.zeroIdealSheaf s := by
  rw [base_smul_globalSections]
  simpa only [Units.coe_map, RingHom.coe_toMonoidHom, IsUnit.unit_spec] using
    L.zeroIdealSheaf_units_smul (Units.map (baseRingToGlobalSections R X).toMonoidHom ha.unit) s

/-- The base ideal of a family of sections is the sum of their zero ideal sheaves. -/
def baseIdeal {ι : Type v} (s : ι → Γ(L.obj, ⊤)) : X.IdealSheafData :=
  ⨆ i, L.zeroIdealSheaf (s i)

/-- An empty family of sections cuts out the whole scheme. -/
@[simp]
theorem baseIdeal_of_isEmpty {ι : Type v} [IsEmpty ι] (s : ι → Γ(L.obj, ⊤)) :
    L.baseIdeal s = ⊥ := by simp [baseIdeal]

/-- The base ideal is the least ideal containing the zero ideal sheaf of every section. -/
theorem baseIdeal_le_iff {ι : Type v} (s : ι → Γ(L.obj, ⊤)) (J : X.IdealSheafData) :
    L.baseIdeal s ≤ J ↔ ∀ i, L.zeroIdealSheaf (s i) ≤ J :=
  iSup_le_iff

/-- On an affine open the base ideal is the sum of the images of the section functionals. -/
theorem baseIdeal_ideal {ι : Type v} (s : ι → Γ(L.obj, ⊤)) (U : X.affineOpens) :
    (L.baseIdeal s).ideal U = ⨆ i, (L.evaluationEquiv (s i)).imageIdeal U := by
  simp only [baseIdeal, Scheme.IdealSheafData.ideal_iSup, iSup_apply, zeroIdealSheaf_ideal]

/-- Pulling back a section pulls back its zero scheme as a closed subscheme. -/
theorem zeroIdealSheaf_pullbackSections (f : Y ⟶ X) (s : Γ(L.obj, ⊤)) :
    ((InvertibleSheaf.pullback f).obj L).zeroIdealSheaf (f.pullbackSections L.obj ⊤ s) =
      (L.zeroIdealSheaf s).comap f := by
  let M := L.obj
  let P := Scheme.Modules.pullback f
  let u := Scheme.Modules.pullbackObjUnitIso f
  let E : FiniteLocallyFreeSheaf X := ⟨M, ((toFiniteLocallyFree X).obj L).property⟩
  let e := (FiniteLocallyFreeSheaf.pullbackIhomIso E f).app (𝟙_ X.Modules) ≪≫
    (ihom (P.obj M)).mapIso u
  let t : 𝟙_ X.Modules ⟶ M := M.unitHomEquivTop.symm s
  let φ := (dualHomUnitEquiv M).symm t
  -- Evaluation at the pulled-back section is the pullback of evaluation at `s`.
  have he : P.map φ ≫ u.hom = e.hom ≫ (dualHomUnitEquiv (P.obj M)).symm
      ((P.obj M).unitHomEquivTop.symm (f.pullbackSections M ⊤ s)) := by
    rw [unitHomEquivTop_symm_pullbackSections]
    simpa only [φ, t, e, P, u, E, M, dualHomUnitEquiv_symm_apply, Iso.trans_hom, Iso.app_hom,
      FiniteLocallyFreeSheaf.pullbackIhomIso_hom, Functor.mapIso_hom, Category.assoc] using
      f.pullback_map_evaluation_comp_pullbackObjUnitIso_hom M t
  have : (P.obj ((ihom M).obj (𝟙_ X.Modules))).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pullback f _
  have hbase := φ.imageIdealSheaf_pullback f
  rw [he, Hom.imageIdealSheaf_comp_iso] at hbase
  -- The bundled pullback and the module pullback agree after unfolding, as do the inverse
  -- image of the top open and the top open itself.
  erw [zeroIdealSheaf_def, zeroIdealSheaf_def, evaluationEquiv_apply, evaluationEquiv_apply]
  exact hbase

/-- Pulling back the image ideal of the twist gives the image ideal of the pulled-back map. -/
@[simp]
theorem comap_imageIdealSheaf_twistedToUnit (A : InvertibleSheaf Y)
    (j : X ⟶ Y) (B : InvertibleSheaf Y) (a : A.obj ⟶ B.obj) :
    (twistedToUnit A B a).imageIdealSheaf.comap j =
      (twistedToUnit ((pullback j).obj A) ((pullback j).obj B)
        (((pullback j).map (ObjectProperty.homMk a : A ⟶ B)).hom)).imageIdealSheaf := by
  rw [← Scheme.Modules.Hom.imageIdealSheaf_pullback, ← pullback_map_twistedToUnit_eq]
  exact Scheme.Modules.Hom.imageIdealSheaf_comp_iso _ (pullbackTwistedToUnitSourceIso A j B)

/-- The inverse image of the twisted image ideal of a map of line bundles is zero precisely
when the map pulls back to zero. -/
theorem comap_imageIdealSheaf_twistedToUnit_eq_bot_iff (A : InvertibleSheaf Y)
    (j : X ⟶ Y) (B : InvertibleSheaf Y) (a : A.obj ⟶ B.obj) :
    (twistedToUnit A B a).imageIdealSheaf.comap j = ⊥ ↔ (Scheme.Modules.pullback j).map a = 0 := by
  rw [comap_imageIdealSheaf_twistedToUnit, Scheme.Modules.Hom.imageIdealSheaf_eq_bot_iff,
    twistedToUnit_eq_zero_iff]
  rw [InvertibleSheaf.pullback_map, ObjectProperty.homMk_hom,
    Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero]

/-- The base scheme of a pulled-back family is the inverse image of the original base
scheme. The family on the source consists of the specified sections pulled back along the map. -/
theorem baseIdeal_pullbackSections {ι : Type v} (f : Y ⟶ X) (s : ι → Γ(L.obj, ⊤)) :
    ((InvertibleSheaf.pullback f).obj L).baseIdeal (fun i ↦ f.pullbackSections L.obj ⊤ (s i)) =
      (L.baseIdeal s).comap f := by
  simp only [baseIdeal, zeroIdealSheaf_pullbackSections, (Scheme.IdealSheafData.map_gc f).l_iSup]

/-- The zero scheme is defined by the zero ideal exactly when the section is zero. -/
@[simp]
theorem zeroIdealSheaf_eq_bot_iff (s : Γ(L.obj, ⊤)) : L.zeroIdealSheaf s = ⊥ ↔ s = 0 := by
  rw [zeroIdealSheaf_def, Hom.imageIdealSheaf_eq_bot_iff, ← L.evaluationEquiv_zero,
    Equiv.apply_eq_iff_eq]

/-- The zero section cuts out the whole scheme, with ideal sheaf `⊥`. -/
@[simp]
theorem zeroIdealSheaf_zero : L.zeroIdealSheaf 0 = ⊥ :=
  (L.zeroIdealSheaf_eq_bot_iff 0).2 rfl

/-- The base ideal of a family of sections is zero exactly when all the sections are zero. -/
@[simp]
theorem baseIdeal_eq_bot_iff {ι : Type v} (s : ι → Γ(L.obj, ⊤)) :
    L.baseIdeal s = ⊥ ↔ ∀ i, s i = 0 := by
  simp only [baseIdeal, iSup_eq_bot, zeroIdealSheaf_eq_bot_iff]

/-- The pullback of a section functional is mono on an integral scheme if the pulled-back
section is nonzero. -/
theorem mono_pullback_sectionFunctional (f : Y ⟶ X) [IsIntegral Y] {s : Γ(L.obj, ⊤)}
    (hs : f.pullbackSections L.obj ⊤ s ≠ 0) :
    Mono ((Scheme.Modules.pullback f).map (L.sectionFunctional s) ≫
      (Scheme.Modules.pullbackObjUnitIso f).hom) := by
  let φ := (Scheme.Modules.pullback f).map (L.sectionFunctional s) ≫
    (Scheme.Modules.pullbackObjUnitIso f).hom
  apply ((InvertibleSheaf.pullback f).obj L.dual).mono_of_ne_zero_to_unit φ
  intro hφ
  apply hs
  apply (((InvertibleSheaf.pullback f).obj L).zeroIdealSheaf_eq_bot_iff
    (f.pullbackSections L.obj ⊤ s)).mp
  rw [L.zeroIdealSheaf_pullbackSections, ← L.imageIdealSheaf_sectionFunctional s,
    ← Hom.imageIdealSheaf_pullback]
  exact (Hom.imageIdealSheaf_eq_bot_iff φ).mpr hφ

section IsIntegral

variable [IsIntegral X]

/-- On an integral scheme, two sections of a line bundle have the same zero scheme exactly when
they differ by a global unit. -/
theorem zeroIdealSheaf_eq_zeroIdealSheaf_iff {s t : Γ(L.obj, ⊤)} :
    L.zeroIdealSheaf s = L.zeroIdealSheaf t ↔ ∃ u : Γ(X, ⊤)ˣ, (u : Γ(X, ⊤)) • t = s := by
  refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ ↦ hu ▸ L.zeroIdealSheaf_units_smul u t⟩
  by_cases hs : s = 0
  · subst hs
    rw [zeroIdealSheaf_zero, eq_comm, zeroIdealSheaf_eq_bot_iff] at h
    exact ⟨1, by rw [h, smul_zero]⟩
  have ht : t ≠ 0 := by
    rintro rfl
    rw [zeroIdealSheaf_zero, zeroIdealSheaf_eq_bot_iff] at h
    exact hs h
  have := L.mono_evaluationEquiv hs
  have := L.mono_evaluationEquiv ht
  rw [zeroIdealSheaf_def, zeroIdealSheaf_def,
    Scheme.Modules.Hom.imageIdealSheaf_eq_iff_exists_iso_comp_eq] at h
  obtain ⟨α, hα⟩ := h
  -- The automorphism `α` of the dual line bundle is multiplication by a global unit `u`.
  let u := (Scheme.Modules.unitsGlobalSectionsMulEquivAut _).symm (Aut.of α)
  refine ⟨u, L.evaluationEquiv.injective ?_⟩
  rw [L.evaluationEquiv_smul, ← Scheme.Modules.globalSectionsSmul_naturality,
    Scheme.Modules.globalSectionsSmul_unitsGlobalSectionsMulEquivAut_symm]
  exact hα

end IsIntegral

/-- At each point, the support of the zero ideal sheaf detects vanishing in the residue
field. -/
@[simp]
theorem notMem_support_zeroIdealSheaf_iff (s : Γ(L.obj, ⊤)) (x : X) :
    x ∉ (L.zeroIdealSheaf s).support ↔ x ∈ L.obj.nonvanishingLocus s := by
  let f := X.fromSpecResidueField x
  let I := L.zeroIdealSheaf s
  have hf : x ∈ I.support ↔ (I.comap f).support = ⊤ := by
    rw [Scheme.IdealSheafData.support_comap, ← top_le_iff, IsMemLE.le_iff_mem_imp_mem]
    simp only [← SetLike.mem_coe, Closeds.coe_top, Set.mem_univ, true_implies,
      Closeds.coe_preimage, Set.mem_preimage, f, Scheme.fromSpecResidueField_apply]
    exact ⟨fun h _ ↦ h, fun h ↦ @h default⟩
  have hz : x ∈ I.support ↔ f.pullbackSections L.obj ⊤ s = 0 := by
    rw [hf, Scheme.IdealSheafData.support_eq_top_iff]
    exact ((L.zeroIdealSheaf_pullbackSections f s).symm ▸
      (((InvertibleSheaf.pullback f).obj L).zeroIdealSheaf_eq_bot_iff
        (f.pullbackSections L.obj ⊤ s)))
  rw [Scheme.Modules.mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _ (Opens.mem_top x),
    Scheme.Hom.pullbackSectionsLE_top]
  exact not_congr hz

/-- Two sections generate together if and only if the second generates on the
support of the zero scheme of the first. -/
theorem sup_nonvanishingLocus_eq_top_iff (s z : Γ(L.obj, ⊤)) :
    L.obj.nonvanishingLocus s ⊔ L.obj.nonvanishingLocus z = ⊤ ↔
      ((L.zeroIdealSheaf s).support : Set X) ⊆ L.obj.nonvanishingLocus z := by
  have he : (L.obj.nonvanishingLocus s : Set X)ᶜ = (L.zeroIdealSheaf s).support := by
    ext x
    simp only [Set.mem_compl_iff, SetLike.mem_coe, ← L.notMem_support_zeroIdealSheaf_iff, not_not]
  rw [← he, Set.compl_subset_iff_union, ← SetLike.coe_set_eq,
    TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_top]

/-- A section can be completed to a base-point-free pair precisely when the bundle
restricts trivially to its zero scheme, assuming surjective restriction. -/
theorem mk_pullback_zeroIdealSheaf_eq_one_iff (s : Γ(L.obj, ⊤))
    (hs : Function.Surjective ((L.zeroIdealSheaf s).subschemeι.pullbackSectionsLE L.obj ⊤ ⊤
      (L.zeroIdealSheaf s).subschemeι.preimage_top.ge)) :
    LineBundleClass.mk ((pullback (L.zeroIdealSheaf s).subschemeι).obj L) = 1 ↔
      ∃ z : Γ(L.obj, ⊤), L.obj.nonvanishingLocus s ⊔ L.obj.nonvanishingLocus z = ⊤ := by
  simp only [sup_nonvanishingLocus_eq_top_iff]
  refine ⟨L.exists_support_subset_nonvanishingLocus_of_mk_pullback_eq_one _ hs, ?_⟩
  rintro ⟨z, hz⟩
  apply L.mk_pullback_eq_one_of_range_subset_nonvanishingLocus _ z
  rwa [Scheme.IdealSheafData.range_subschemeι]

/-- The complement of the base scheme is the union of the nonvanishing loci. -/
@[simp]
theorem compl_support_baseIdeal {ι : Type v} (s : ι → Γ(L.obj, ⊤)) :
    (L.baseIdeal s).support.compl = ⨆ i, L.obj.nonvanishingLocus (s i) := by
  rw [baseIdeal, Scheme.IdealSheafData.support_iSup]
  ext x
  simp only [SetLike.mem_coe, Closeds.mem_compl, Closeds.mem_iInf, not_forall, Opens.mem_iSup,
    L.notMem_support_zeroIdealSheaf_iff]

/-- A point lies off the base scheme of a family of sections exactly when some section of the
family does not vanish there. -/
@[simp]
theorem notMem_support_baseIdeal_iff {ι : Type v} (s : ι → Γ(L.obj, ⊤)) (x : X) :
    x ∉ (L.baseIdeal s).support ↔ ∃ i, x ∈ L.obj.nonvanishingLocus (s i) := by
  rw [← Closeds.mem_compl, L.compl_support_baseIdeal, Opens.mem_iSup]

/-- A family has unit base ideal exactly when its nonvanishing loci cover the scheme. -/
theorem baseIdeal_eq_top_iff {ι : Type v} (s : ι → Γ(L.obj, ⊤)) :
    L.baseIdeal s = ⊤ ↔ (⨆ i, L.obj.nonvanishingLocus (s i)) = ⊤ := by
  rw [← L.compl_support_baseIdeal, ← Scheme.IdealSheafData.support_eq_bot_iff,
    ← (Closeds.complOrderIso X).injective.eq_iff, map_bot]
  rfl

section Evaluation

variable {F G : X.Modules}

/-- A morphism `ev : F ⟶ L` paired with the dual line bundle: the functional
`F ⊗ L∨ ⟶ L ⊗ L∨ ⟶ 𝒪_X`. -/
def dualEvaluation (ev : F ⟶ L.obj) :
    F ⊗ (ihom L.obj).obj (𝟙_ X.Modules) ⟶ 𝟙_ X.Modules :=
  ev ▷ (ihom L.obj).obj (𝟙_ X.Modules) ≫ (ihom.ev L.obj).app (𝟙_ X.Modules)

/-- The pairing of `ev : F ⟶ L` with the dual line bundle is `ev ⊗ L∨` followed by evaluation. -/
@[reassoc]
theorem dualEvaluation_def (ev : F ⟶ L.obj) :
    L.dualEvaluation ev =
      ev ▷ (ihom L.obj).obj (𝟙_ X.Modules) ≫ (ihom.ev L.obj).app (𝟙_ X.Modules) :=
  (rfl)

/-- Pairing with the dual is natural in the source. -/
@[reassoc]
theorem dualEvaluation_comp (f : G ⟶ F) (ev : F ⟶ L.obj) :
    L.dualEvaluation (f ≫ ev) = f ▷ (ihom L.obj).obj (𝟙_ X.Modules) ≫ L.dualEvaluation ev := by
  rw [dualEvaluation, dualEvaluation, comp_whiskerRight, Category.assoc]

/-- The zero ideal sheaf of a section is the image ideal of the pairing of the section with the
dual line bundle. -/
theorem zeroIdealSheaf_eq_imageIdealSheaf_dualEvaluation (s : Γ(L.obj, ⊤)) :
    L.zeroIdealSheaf s =
      (L.dualEvaluation (F := 𝟙_ X.Modules) (L.obj.unitHomEquivTop.symm s)).imageIdealSheaf := by
  let t : 𝟙_ X.Modules ⟶ L.obj := L.obj.unitHomEquivTop.symm s
  rw [zeroIdealSheaf_def, evaluationEquiv_apply]
  -- `unitHomEquivTop` gives a morphism out of `SheafOfModules.unit`, but
  -- `dualHomUnitEquiv_symm_apply` is stated for the monoidal unit `𝟙_ X.Modules`; `change`
  -- retypes the section's morphism `t` so that the rewrite applies.
  change ((dualHomUnitEquiv L.obj).symm t).imageIdealSheaf = (L.dualEvaluation t).imageIdealSheaf
  rw [dualHomUnitEquiv_symm_apply]
  exact Hom.imageIdealSheaf_comp_iso (L.dualEvaluation t) (λ_ _).symm

variable [F.IsQuasicoherent]

/-- A morphism to a line bundle is an epimorphism exactly when the image ideal of its pairing
with the dual line bundle is the unit ideal. -/
theorem imageIdealSheaf_dualEvaluation_eq_top_iff (ev : F ⟶ L.obj) :
    (L.dualEvaluation ev).imageIdealSheaf = ⊤ ↔ Epi ev := by
  let D := (ihom L.obj).obj (𝟙_ X.Modules)
  let e : L.obj ⊗ D ≅ 𝟙_ X.Modules := L.evaluationDualIsoSheaf
  -- `tensorRightDualEquivalence` is stated for `L.dual`, whose underlying sheaf is not
  -- definitionally this internal-Hom dual outside its module, so tensor with `D` directly.
  let T := tensorRightEquivalenceOfIso (β_ D L.obj ≪≫ e) e
  rw [Hom.imageIdealSheaf_eq_top_iff, dualEvaluation_def]
  have he : (ihom.ev L.obj).app (𝟙_ X.Modules) = e.hom := L.evaluationDualIsoSheaf_hom.symm
  rw [he, epi_comp_iff_of_isIso _ e.hom]
  exact ⟨fun h ↦ T.functor.epi_of_epi_map h, fun _ ↦ T.functor.map_epi ev⟩

/-- A morphism `ev : F ⟶ L` factors through `J ⊗ L`, where `J` is the image ideal of its pairing
with the dual line bundle (`toImageIdealSheafTensor_comp`). It corresponds to the factorization
of the pairing through `J` under `tensorRightHomEquivOfIso`. -/
def toImageIdealSheafTensor (ev : F ⟶ L.obj) :
    F ⟶ (L.dualEvaluation ev).imageIdealSheaf.sheaf ⊗ L.obj :=
  (tensorRightHomEquivOfIso (β_ _ L.obj ≪≫ L.evaluationDualIsoSheaf) L.evaluationDualIsoSheaf F
    _).symm (L.dualEvaluation ev).toImageIdealSheaf

/-- Pairing the factorization of `ev` through `J ⊗ L` with the dual line bundle gives the
factorization of the pairing of `ev` through its image ideal. -/
private theorem toImageIdealSheafTensor_whiskerRight (ev : F ⟶ L.obj) :
    L.toImageIdealSheafTensor ev ▷ (ihom L.obj).obj (𝟙_ X.Modules) ≫ (α_ _ L.obj _).hom ≫
        _ ◁ L.evaluationDualIsoSheaf.hom ≫ (ρ_ _).hom =
      (L.dualEvaluation ev).toImageIdealSheaf :=
  (tensorRightHomEquivOfIso_apply _ _ _).symm.trans
    ((tensorRightHomEquivOfIso (β_ _ L.obj ≪≫ L.evaluationDualIsoSheaf)
      L.evaluationDualIsoSheaf F _).apply_symm_apply _)

/-- The factorization of `ev` through `J ⊗ L`, followed by the inclusion `J ⊗ L ⟶ L`, is `ev`. -/
@[reassoc (attr := simp)]
theorem toImageIdealSheafTensor_comp (ev : F ⟶ L.obj) :
    L.toImageIdealSheafTensor ev ≫
        (L.dualEvaluation ev).imageIdealSheaf.sheafιUnit ▷ L.obj ≫ (λ_ L.obj).hom = ev := by
  let D := (ihom L.obj).obj (𝟙_ X.Modules)
  let e : L.obj ⊗ D ≅ 𝟙_ X.Modules := L.evaluationDualIsoSheaf
  let J := (L.dualEvaluation ev).imageIdealSheaf
  let q := L.toImageIdealSheafTensor ev
  have hq : q ▷ D ≫ (α_ J.sheaf L.obj D).hom ≫ J.sheaf ◁ e.hom ≫ (ρ_ J.sheaf).hom =
      (L.dualEvaluation ev).toImageIdealSheaf := L.toImageIdealSheafTensor_whiskerRight ev
  -- Both `q ≫ ι ▷ L` and `ev ≫ λ⁻¹` pair with the dual line bundle to the pairing of `ev`.
  have h₁ : (q ≫ J.sheafιUnit ▷ L.obj) ▷ D ≫ (α_ _ L.obj D).hom ≫ _ ◁ e.hom ≫ (ρ_ _).hom =
      L.dualEvaluation ev := by
    rw [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
      ← whisker_exchange_assoc, rightUnitor_naturality]
    have hp : (L.dualEvaluation ev).toImageIdealSheaf ≫ J.sheafιUnit = L.dualEvaluation ev := by
      rw [Scheme.IdealSheafData.sheafιUnit_def, Hom.toImageIdealSheaf_ι]
    refine Eq.trans ?_ hp
    rw [← hq]
    simp only [Category.assoc]
  have h₂ : (ev ≫ (λ_ L.obj).inv) ▷ D ≫ (α_ _ L.obj D).hom ≫ _ ◁ e.hom ≫ (ρ_ _).hom =
      L.dualEvaluation ev := by
    rw [dualEvaluation_def]
    have he : (ihom.ev L.obj).app (𝟙_ X.Modules) = e.hom := L.evaluationDualIsoSheaf_hom.symm
    rw [he, comp_whiskerRight, Category.assoc]
    congr 1
    monoidal
  have h : q ≫ J.sheafιUnit ▷ L.obj = ev ≫ (λ_ L.obj).inv := by
    apply (tensorRightHomEquivOfIso (β_ D L.obj ≪≫ e) e F (𝟙_ X.Modules)).injective
    rw [tensorRightHomEquivOfIso_apply, tensorRightHomEquivOfIso_apply, h₁, h₂]
  rw [← Category.assoc, h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The factorization of `ev` through `J ⊗ L` is an epimorphism. -/
instance epi_toImageIdealSheafTensor (ev : F ⟶ L.obj) : Epi (L.toImageIdealSheafTensor ev) := by
  let D := (ihom L.obj).obj (𝟙_ X.Modules)
  let e : L.obj ⊗ D ≅ 𝟙_ X.Modules := L.evaluationDualIsoSheaf
  let T := tensorRightEquivalenceOfIso (β_ D L.obj ≪≫ e) e
  have hepi : Epi (L.toImageIdealSheafTensor ev ▷ D ≫ (α_ _ L.obj D).hom ≫ _ ◁ e.hom ≫
      (ρ_ _).hom) :=
    (L.toImageIdealSheafTensor_whiskerRight ev).symm ▸ inferInstance
  exact T.functor.epi_of_epi_map ((@epi_comp_iff_of_isIso _ _ _ _ _ _ _
    (α_ _ L.obj D ≪≫ whiskerLeftIso _ e ≪≫ ρ_ _).isIso_hom).mp hepi)

/-- A map to a line bundle is epi if it is epi after pullback to every residue field. -/
theorem epi_of_forall_epi_pullback_fromSpecResidueField {T : Scheme.{u}}
    (N : InvertibleSheaf T) {M : T.Modules} [M.IsQuasicoherent] (a : M ⟶ N.obj)
    (h : ∀ t : T, Epi ((Scheme.Modules.pullback (T.fromSpecResidueField t)).map a)) : Epi a := by
  let φ := N.dualEvaluation a
  apply (N.imageIdealSheaf_dualEvaluation_eq_top_iff a).mp
  apply φ.imageIdealSheaf.eq_top_of_forall_comap_fromSpecResidueField_eq_top
  intro t
  let g := T.fromSpecResidueField t
  let G := Scheme.Modules.pullback g
  have : Epi (G.map a) := h t
  have he : IsIso (g.pullbackInternalDualComparison N.obj) :=
    InvertibleSheaf.isIso_pullbackInternalDualComparison g N
  have : TauCeti.SheafOfModules.IsInvertible
      (R := (Spec (T.residueField t)).ringCatSheaf) (G.obj N.obj) :=
    ((InvertibleSheaf.pullback g).obj N).property
  have : IsIso ((ihom.ev (G.obj N.obj)).app (𝟙_ (Spec (T.residueField t)).Modules)) :=
    SheafOfModules.isIso_evaluation_dual_of_isInvertible
      (R := (Spec (T.residueField t)).sheaf) (G.obj N.obj)
  rw [← Scheme.Modules.Hom.imageIdealSheaf_pullback]
  apply (Scheme.Modules.Hom.imageIdealSheaf_eq_top_iff _).mpr
  -- Expose the dual evaluation as whiskering followed by evaluation to apply base change.
  rw [show φ = a ▷ (ihom N.obj).obj (𝟙_ T.Modules) ≫ (ihom.ev N.obj).app (𝟙_ T.Modules)
    from N.dualEvaluation_def a, Functor.map_comp, Category.assoc,
    ← Scheme.Hom.pullbackInternalDualComparison_evaluation g N.obj,
    ← Functor.OplaxMonoidal.δ_natural_left_assoc]
  infer_instance

/-- A nonzero map of quasi-coherent modules to a line bundle over a field is epi. -/
theorem epi_of_ne_zero_of_isField {R : CommRingCat.{u}} (hR : IsField R)
    {M : (Spec R).Modules} [M.IsQuasicoherent]
    (N : InvertibleSheaf (Spec R)) (a : M ⟶ N.obj) (ha : a ≠ 0) : Epi a := by
  let X := Spec R
  let D := (ihom N.obj).obj (𝟙_ X.Modules)
  let e : N.obj ⊗ D ≅ 𝟙_ X.Modules := N.evaluationDualIsoSheaf
  have : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) N.obj := N.property
  have : IsIso ((ihom.ev N.obj).app (𝟙_ X.Modules)) :=
    SheafOfModules.isIso_evaluation_dual_of_isInvertible (R := X.sheaf) N.obj
  have hφ : N.dualEvaluation a ≠ 0 := by
    intro hz
    rw [N.dualEvaluation_def, comp_eq_zero_iff_of_mono] at hz
    let E := tensorRightEquivalenceOfIso (β_ D N.obj ≪≫ e) e
    have := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
    apply ha (E.functor.map_injective ?_)
    dsimp only [E, tensorRightEquivalenceOfIso_functor]
    -- The functor of the tensor equivalence acts by right whiskering on the sheaf morphism.
    change a ▷ D = (0 : M ⟶ N.obj) ▷ D
    rwa [MonoidalPreadditive.zero_whiskerRight]
  apply (N.imageIdealSheaf_dualEvaluation_eq_top_iff a).mp
  exact (Scheme.Modules.Hom.imageIdealSheaf_eq_top_iff _).mpr
    (Hom.epi_to_unit_of_ne_zero_of_isField hR _ hφ)

end Evaluation

/-- The base ideal of a family of sections is the image ideal of the pairing of their evaluation
on the free module with the dual line bundle. -/
theorem baseIdeal_eq_imageIdealSheaf_dualEvaluation {ι : Type u} (s : ι → Γ(L.obj, ⊤)) :
    L.baseIdeal s = (L.dualEvaluation (L.obj.sectionEvaluation s)).imageIdealSheaf := by
  let D := (ihom L.obj).obj (𝟙_ X.Modules)
  let F : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) ι
  have hfree : IsColimit (Cofan.mk F fun i ↦ SheafOfModules.ιFree i) :=
    SheafOfModules.isColimitFreeCofan ι
  -- `(tensorRight D).obj 𝟙_` is `𝟙_ ⊗ D` by unfolding the abbreviation `tensorRight`, but
  -- instance search does not unfold the functor application.
  have : ((tensorRight D).obj (𝟙_ X.Modules)).IsQuasicoherent :=
    inferInstanceAs ((𝟙_ X.Modules) ⊗ D).IsQuasicoherent
  refine Eq.trans ?_ (Hom.imageIdealSheaf_eq_iSup_of_isColimit
    (F := fun _ : ι ↦ (tensorRight D).obj (𝟙_ X.Modules))
    (L.dualEvaluation (L.obj.sectionEvaluation s))
    (isColimitCofanMkObjOfIsColimit (tensorRight D) _ _ hfree)).symm
  refine iSup_congr fun i ↦ ?_
  rw [L.zeroIdealSheaf_eq_imageIdealSheaf_dualEvaluation, ← ιFree_sectionEvaluation]
  exact congrArg (fun φ : 𝟙_ X.Modules ⊗ D ⟶ 𝟙_ X.Modules ↦ φ.imageIdealSheaf)
    (L.dualEvaluation_comp (SheafOfModules.ιFree i) (L.obj.sectionEvaluation s))

/-- A family of sections has unit base ideal exactly when its evaluation on the free module is
an epimorphism. -/
theorem baseIdeal_eq_top_iff_epi_sectionEvaluation {ι : Type u} (s : ι → Γ(L.obj, ⊤)) :
    L.baseIdeal s = ⊤ ↔ Epi (L.obj.sectionEvaluation s) := by
  rw [baseIdeal_eq_imageIdealSheaf_dualEvaluation]
  exact L.imageIdealSheaf_dualEvaluation_eq_top_iff _

end TauCeti.AlgebraicGeometry.InvertibleSheaf
