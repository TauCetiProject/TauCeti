/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Descent.TwoTermComplex.Basic
public import TauCeti.CategoryTheory.Sites.Whiskering

/-!
# The cohomology sheaves of a two-term complex of abelian sheaves

Let `K` be a presheaf of two-term complexes `d : E⁰ ⟶ E¹` of abelian groups on a site `(C, J)`. This
file defines its cohomology presheaves `H⁰ = ker d` and `H¹ = E¹ ⧸ range d`
(`TauCeti.TwoTermComplex.cohomologyZero`, `TauCeti.TwoTermComplex.cohomologyOne`) and its
cohomology sheaves, all functorial in `K`.

The presheaf `H⁰` is already a sheaf when the quotient groupoids of `K` form a prestack, for
instance when `E⁰` is a sheaf and `E¹` is separated: its sections are the automorphisms of the zero
object (`TauCeti.TwoTermComplex.isSheaf_cohomologyZero`). The cohomology sheaf in degree one is the
sheafification of the presheaf `H¹`. When `K` is given by a morphism `d : A ⟶ B` of abelian sheaves
(`TauCeti.TwoTermComplex.ofHom`), these are the kernel and the cokernel of `d` in the category of
abelian sheaves (`TauCeti.TwoTermComplex.isLimitCohomologySheafZero`,
`TauCeti.TwoTermComplex.isColimitCohomologySheafOne`).

## Main declarations

* `TauCeti.TwoTermComplex.cohomologyZero`, `TauCeti.TwoTermComplex.cohomologyOne`: the cohomology
  presheaves.
* `TauCeti.TwoTermComplex.cohomologySheafZero`, `TauCeti.TwoTermComplex.cohomologySheafOne`: the
  cohomology sheaves, with the maps `cohomologySheafZeroMap` and `cohomologySheafOneMap` induced by
  a morphism of complexes.
* `TauCeti.TwoTermComplex.toCohomologySheafOne`: the map `E¹ ⟶ H¹`, locally surjective, whose
  kernel consists of the sections which are locally in the range of `d`.
* `TauCeti.TwoTermComplex.ofHom`: the two-term complex given by a morphism of abelian presheaves.

## References

* P. Deligne, *La formule de dualité globale*, SGA 4, Exposé XVIII, §1.4.
* K. Behrend and B. Fantechi, *The intrinsic normal cone*, Invent. Math. 128 (1997), §2.
-/

public section

universe w v u

open CategoryTheory Opposite Limits Pseudofunctor
open Pseudofunctor.quotientGroupoid (objEquiv label homMk)

namespace TauCeti.TwoTermComplex

section Functors

/-- The square of a morphism of two-term complexes, as an equation of group homomorphisms. -/
lemma hom_comp_hom {d d' : Arrow AddCommGrpCat.{w}} (φ : d ⟶ d') :
    φ.right.hom.comp d.hom.hom = d'.hom.hom.comp φ.left.hom :=
  (congrArg AddCommGrpCat.Hom.hom φ.w).symm

/-- The cohomology `H⁰ = ker d` of a two-term complex `d` of abelian groups. -/
-- The bodies of `kerFunctor` and `cokerFunctor` are exposed so that their values are subgroups and
-- quotient groups in the statements about sections.
@[expose, simps obj]
def kerFunctor : Arrow AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w} where
  obj d := .of d.hom.hom.ker
  map {d d'} φ := AddCommGrpCat.ofHom ((φ.left.hom.comp d.hom.hom.ker.subtype).codRestrict
    d'.hom.hom.ker fun a ↦ AddMonoidHom.ker_le_comap_ker_of_comp_eq (hom_comp_hom φ) a.property)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A morphism of two-term complexes acts on `H⁰ = ker d` by its component in degree zero. -/
@[simp]
lemma coe_kerFunctor_map_apply {d d' : Arrow AddCommGrpCat.{w}} (φ : d ⟶ d')
    (a : d.hom.hom.ker) :
    ((show d'.hom.hom.ker from (kerFunctor.map φ).hom a) : d'.left) = φ.left.hom a :=
  rfl

/-- The cohomology `H¹ = E¹ ⧸ range d` of a two-term complex `d : E⁰ ⟶ E¹` of abelian groups. -/
@[expose, simps obj]
def cokerFunctor : Arrow AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w} where
  obj d := .of (d.right ⧸ d.hom.hom.range)
  map φ := AddCommGrpCat.ofHom (QuotientAddGroup.map _ _ φ.right.hom
    (AddMonoidHom.range_le_comap_range_of_comp_eq (hom_comp_hom φ)))
  map_id _ := AddCommGrpCat.hom_ext (QuotientAddGroup.addMonoidHom_ext _ rfl)
  map_comp _ _ := AddCommGrpCat.hom_ext (QuotientAddGroup.addMonoidHom_ext _ rfl)

/-- A morphism of two-term complexes acts on `H¹ = E¹ ⧸ range d` by its component in degree one. -/
@[simp]
lemma cokerFunctor_map_mk {d d' : Arrow AddCommGrpCat.{w}} (φ : d ⟶ d') (x : d.right) :
    (cokerFunctor.map φ).hom (x : d.right ⧸ d.hom.hom.range) =
      ((φ.right.hom x : d'.right) : d'.right ⧸ d'.hom.hom.range) :=
  rfl

end Functors

variable {C : Type u} [Category.{v} C]

section Presheaf

/-- The cohomology presheaf `H⁰ = ker d` of a presheaf of two-term complexes. -/
abbrev cohomologyZero (K : Cᵒᵖ ⥤ Arrow AddCommGrpCat.{w}) : Cᵒᵖ ⥤ AddCommGrpCat.{w} :=
  K ⋙ kerFunctor

/-- The cohomology presheaf `H¹ = E¹ ⧸ range d` of a presheaf of two-term complexes. -/
abbrev cohomologyOne (K : Cᵒᵖ ⥤ Arrow AddCommGrpCat.{w}) : Cᵒᵖ ⥤ AddCommGrpCat.{w} :=
  K ⋙ cokerFunctor

/-- The projection `E¹ ⟶ H¹` onto the cohomology presheaf in degree one. -/
@[expose]
def toCohomologyOne (K : Cᵒᵖ ⥤ Arrow AddCommGrpCat.{w}) :
    K ⋙ Arrow.rightFunc ⟶ cohomologyOne K where
  app U := AddCommGrpCat.ofHom (QuotientAddGroup.mk' (K.obj U).hom.hom.range)
  naturality _ _ _ := rfl

/-- The projection `E¹ ⟶ H¹` sends a section to its class. -/
lemma toCohomologyOne_app_hom_apply (K : Cᵒᵖ ⥤ Arrow AddCommGrpCat.{w}) (U : Cᵒᵖ)
    (x : (K.obj U).right) :
    ((toCohomologyOne K).app U).hom x = (x : (K.obj U).right ⧸ (K.obj U).hom.hom.range) :=
  rfl

end Presheaf

section Sheaf

variable (J : GrothendieckTopology C) (K : Cᵒᵖ ⥤ Arrow AddCommGrpCat.{w})

section Zero

variable {K} in
/-- **Sections of `H⁰` glue.** If the quotient groupoids of `K` form a prestack, a compatible family
of sections of `ker d` over the members of a covering sieve comes from a section of `ker d`: such
sections are the automorphisms of the zero object of the quotient groupoids. -/
lemma exists_ker_map_eq [(quotientGroupoid K).IsPrestack J] {U : C} {R : Sieve U} (hR : R ∈ J U)
    (b : ∀ ⦃T : C⦄ (g : T ⟶ U), R g → (K.obj (op T)).left)
    (hd : ∀ ⦃T : C⦄ (g : T ⟶ U) (hg : R g), (K.obj (op T)).hom.hom (b g hg) = 0)
    (hb : ∀ ⦃T : C⦄ (g : T ⟶ U) (hg : R g) ⦃T' : C⦄ (h : T' ⟶ T) (hg' : R (h ≫ g)),
      (K.map h.op).left.hom (b g hg) = b (h ≫ g) hg') :
    ∃ a : (K.obj (op U)).left, (K.obj (op U)).hom.hom a = 0 ∧
      ∀ ⦃T : C⦄ (g : T ⟶ U) (hg : R g), (K.map g.op).left.hom a = b g hg := by
  obtain ⟨ψ, hψ⟩ := IsPrestack.exists_map_eq (F := quotientGroupoid K) hR
    (M := objEquiv (.mk (op U)) 0) (N := objEquiv (.mk (op U)) 0)
    (fun T g hg ↦ homMk (b g hg) (by rw [hd g hg, zero_add]))
    (fun T g hg T' h g' hg' e ↦ quotientGroupoid.hom_ext (by
      subst e
      rw [quotientGroupoid.label_pullHom, quotientGroupoid.label_homMk,
        quotientGroupoid.label_homMk]
      exact hb g hg h hg'))
  refine ⟨label ψ, by simpa using quotientGroupoid.apply_label_add ψ, fun T g hg ↦ ?_⟩
  have := congrArg label (hψ g hg)
  rwa [quotientGroupoid.label_map_map, quotientGroupoid.label_homMk] at this

variable {K} in
/-- **Sections of `H⁰` are determined locally.** If the quotient groupoids of `K` form a prestack,
two sections of `ker d` which agree on a covering sieve are equal. -/
lemma ker_ext_of_map_eq [(quotientGroupoid K).IsPrestack J] {U : C} {R : Sieve U} (hR : R ∈ J U)
    {a a' : (K.obj (op U)).left} (ha : (K.obj (op U)).hom.hom a = 0)
    (ha' : (K.obj (op U)).hom.hom a' = 0)
    (h : ∀ ⦃T : C⦄ (g : T ⟶ U), R g → (K.map g.op).left.hom a = (K.map g.op).left.hom a') :
    a = a' := by
  have key : homMk (X := .mk (op U)) (M := objEquiv _ 0) (N := objEquiv _ 0) a
      (by rw [ha, zero_add]) = homMk a' (by rw [ha', zero_add]) :=
    IsPrestack.hom_ext (F := quotientGroupoid K) hR fun T g hg ↦ quotientGroupoid.hom_ext (by
      rw [quotientGroupoid.label_map_map, quotientGroupoid.label_map_map,
        quotientGroupoid.label_homMk, quotientGroupoid.label_homMk]
      exact h g hg)
  simpa using congrArg label key

/-- If the quotient groupoids of `K` form a prestack, for instance if `E⁰` is a sheaf and `E¹` is
separated, then the cohomology presheaf `H⁰ = ker d` is a sheaf. -/
theorem isSheaf_cohomologyZero [(quotientGroupoid K).IsPrestack J] :
    Presheaf.IsSheaf J (cohomologyZero K) := by
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat)
  rw [isSheaf_iff_isSheaf_of_type]
  intro U R hR x hx
  obtain ⟨a, ha, hax⟩ := exists_ker_map_eq J hR
    (fun T g hg ↦ (show (K.obj (op T)).hom.hom.ker from x g hg).val)
    (fun T g hg ↦ (x g hg).property)
    (fun T g hg T' h hg' ↦
      congrArg Subtype.val ((hx h (𝟙 _) hg hg' (Category.id_comp _).symm).trans (by simp)))
  refine ⟨⟨a, ha⟩, fun T g hg ↦ Subtype.ext (hax g hg), fun y hy ↦ Subtype.ext ?_⟩
  exact ker_ext_of_map_eq J hR y.property ha fun T g hg ↦
    (congrArg Subtype.val (hy g hg)).trans (hax g hg).symm

/-- The cohomology sheaf `H⁰ = ker d` of a presheaf of two-term complexes whose quotient groupoids
form a prestack. -/
@[expose, simps]
def cohomologySheafZero [(quotientGroupoid K).IsPrestack J] : Sheaf J AddCommGrpCat.{w} :=
  ⟨cohomologyZero K, isSheaf_cohomologyZero J K⟩

variable {K} {K' K'' : Cᵒᵖ ⥤ Arrow AddCommGrpCat.{w}} [(quotientGroupoid K).IsPrestack J]
  [(quotientGroupoid K').IsPrestack J] [(quotientGroupoid K'').IsPrestack J]

/-- The map of cohomology sheaves `H⁰` induced by a morphism of complexes. -/
@[expose, simps]
def cohomologySheafZeroMap (φ : K ⟶ K') : cohomologySheafZero J K ⟶ cohomologySheafZero J K' :=
  ⟨Functor.whiskerRight φ kerFunctor⟩

variable (K) in
/-- The identity induces the identity on `H⁰`. -/
@[simp]
lemma cohomologySheafZeroMap_id : cohomologySheafZeroMap J (𝟙 K) = 𝟙 _ :=
  Sheaf.hom_ext_iff.2 (Functor.whiskerRight_id' _)

/-- A composite induces the composite on `H⁰`. -/
@[simp, reassoc]
lemma cohomologySheafZeroMap_comp (φ : K ⟶ K') (ψ : K' ⟶ K'') :
    cohomologySheafZeroMap J (φ ≫ ψ) =
      cohomologySheafZeroMap J φ ≫ cohomologySheafZeroMap J ψ :=
  Sheaf.hom_ext_iff.2 (Functor.whiskerRight_comp φ ψ _)

end Zero

section One

variable [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The cohomology sheaf `H¹` of a presheaf of two-term complexes `d : E⁰ ⟶ E¹`: the sheafification
of the presheaf `E¹ ⧸ range d`. -/
noncomputable abbrev cohomologySheafOne : Sheaf J AddCommGrpCat.{w} :=
  (presheafToSheaf J _).obj (cohomologyOne K)

/-- The map `E¹ ⟶ H¹` to the cohomology sheaf in degree one. -/
noncomputable def toCohomologySheafOne :
    K ⋙ Arrow.rightFunc ⟶ (cohomologySheafOne J K).obj :=
  toCohomologyOne K ≫ toSheafify J _

/-- The map `E¹ ⟶ H¹` is the projection to the presheaf `E¹ ⧸ range d` followed by
sheafification. -/
lemma toCohomologySheafOne_def :
    toCohomologySheafOne J K = toCohomologyOne K ≫ toSheafify J _ :=
  (rfl)

/-- The composite `E⁰ ⟶ E¹ ⟶ H¹` vanishes on sections. -/
lemma toCohomologySheafOne_app_hom_apply_d {U : Cᵒᵖ} (a : (K.obj U).left) :
    ((toCohomologySheafOne J K).app U).hom ((K.obj U).hom.hom a) = 0 := by
  have h : ((toCohomologyOne K).app U).hom ((K.obj U).hom.hom a) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 ⟨a, rfl⟩
  exact (congrArg ((toSheafify J (cohomologyOne K)).app U).hom h).trans (map_zero _)

variable {K} {K' K'' : Cᵒᵖ ⥤ Arrow AddCommGrpCat.{w}}

/-- The map of cohomology sheaves `H¹` induced by a morphism of complexes. -/
noncomputable abbrev cohomologySheafOneMap (φ : K ⟶ K') :
    cohomologySheafOne J K ⟶ cohomologySheafOne J K' :=
  (presheafToSheaf J _).map (Functor.whiskerRight φ cokerFunctor)

/-- The maps `E¹ ⟶ H¹` are natural in the complex. -/
@[reassoc]
lemma toCohomologySheafOne_naturality (φ : K ⟶ K') :
    toCohomologySheafOne J K ≫ (cohomologySheafOneMap J φ).hom =
      Functor.whiskerRight φ Arrow.rightFunc ≫ toCohomologySheafOne J K' := by
  rw [toCohomologySheafOne_def, toCohomologySheafOne_def, Category.assoc]
  exact congrArg (toCohomologyOne K ≫ ·)
    (toSheafify_naturality J (Functor.whiskerRight φ cokerFunctor)).symm

variable (K) [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The map `E¹ ⟶ H¹` is locally surjective. -/
instance isLocallySurjective_toCohomologySheafOne :
    Presheaf.IsLocallySurjective J (toCohomologySheafOne J K) := by
  have : Presheaf.IsLocallySurjective J (toCohomologyOne K) :=
    Presheaf.isLocallySurjective_of_surjective J _ fun U ↦ QuotientAddGroup.mk'_surjective _
  rw [toCohomologySheafOne_def]
  infer_instance

variable {K} in
/-- **The kernel of `E¹ ⟶ H¹`.** Two sections of `E¹` have the same image in `H¹` exactly when they
differ, locally, by a section in the range of `d`. -/
theorem toCohomologySheafOne_app_hom_eq_iff {U : C} (x y : (K.obj (op U)).right) :
    ((toCohomologySheafOne J K).app (op U)).hom x = ((toCohomologySheafOne J K).app (op U)).hom y ↔
      ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f → ∃ a : (K.obj (op V)).left,
        (K.obj (op V)).hom.hom a + (K.map f.op).right.hom x = (K.map f.op).right.hom y := by
  have key {V : C} (f : V ⟶ U) :
      ((cohomologyOne K).map f.op).hom (((toCohomologyOne K).app (op U)).hom x) =
        ((cohomologyOne K).map f.op).hom (((toCohomologyOne K).app (op U)).hom y) ↔
      ∃ a : (K.obj (op V)).left,
        (K.obj (op V)).hom.hom a + (K.map f.op).right.hom x = (K.map f.op).right.hom y := by
    refine QuotientAddGroup.eq.trans ⟨fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩⟩
    · exact (eq_neg_add_iff_add_eq.1 ha) ▸ add_comm _ _
    · exact eq_neg_add_iff_add_eq.2 ((add_comm _ _).trans ha)
  constructor
  · intro h
    refine ⟨_, Presheaf.equalizerSieve_mem J (toSheafify J (cohomologyOne K)) _ _ h,
      fun V f hf ↦ (key f).1 hf⟩
  · rintro ⟨R, hR, h⟩
    refine (((cohomologySheafOne J K).isSheaf_obj_comp (forget AddCommGrpCat)).isSeparated R hR).ext
      fun V f hf ↦ ?_
    have hn (z : (K.obj (op U)).right) :
        ((cohomologySheafOne J K).obj.map f.op).hom (((toCohomologySheafOne J K).app _).hom z) =
          ((toSheafify J (cohomologyOne K)).app _).hom
            (((cohomologyOne K).map f.op).hom (((toCohomologyOne K).app (op U)).hom z)) :=
      (congr($((toSheafify J (cohomologyOne K)).naturality f.op).hom
        (((toCohomologyOne K).app (op U)).hom z))).symm
    exact (hn x).trans ((congrArg _ ((key f).2 (h f hf))).trans (hn y).symm)

end One

end Sheaf

section OfHom

/-- The presheaf of two-term complexes given by a morphism `d : P ⟶ Q` of abelian presheaves. -/
@[expose, simps]
def ofHom {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (d : P ⟶ Q) : Cᵒᵖ ⥤ Arrow AddCommGrpCat.{w} where
  obj U := .mk (d.app U)
  map f := Arrow.homMk (P.map f) (Q.map f) (d.naturality f)

variable {J : GrothendieckTopology C} {A B : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B)

/-- The quotient groupoids of a two-term complex of abelian sheaves form a prestack. -/
instance isPrestack_quotientGroupoid_ofHom : (quotientGroupoid (ofHom d.hom)).IsPrestack J :=
  isPrestack_quotientGroupoid _ J
    (A.isSheaf_obj_comp (forget AddCommGrpCat))
    (B.isSheaf_obj_comp (forget AddCommGrpCat)).isSeparated

/-- The inclusion `H⁰ ⟶ A` for a two-term complex `d : A ⟶ B` of abelian sheaves. -/
@[expose]
def cohomologySheafZeroι : cohomologySheafZero J (ofHom d.hom) ⟶ A :=
  ⟨{ app U := AddCommGrpCat.ofHom (d.hom.app U).hom.ker.subtype
     naturality _ _ _ := rfl }⟩

/-- The inclusion `H⁰ ⟶ A` sends a section of `ker d` to itself. -/
@[simp]
lemma cohomologySheafZeroι_hom_app_hom_apply (U : Cᵒᵖ) (a : (d.hom.app U).hom.ker) :
    ((cohomologySheafZeroι d).hom.app U).hom a = a.val :=
  rfl

/-- The composite `H⁰ ⟶ A ⟶ B` vanishes. -/
@[reassoc (attr := simp)]
lemma cohomologySheafZeroι_comp : cohomologySheafZeroι d ≫ d = 0 :=
  Sheaf.hom_ext_iff.2 (NatTrans.ext (funext fun _ ↦ AddCommGrpCat.hom_ext
    (AddMonoidHom.ext fun a ↦ a.property)))

/-- **`H⁰` is the kernel** of `d` in the category of abelian sheaves. -/
def isLimitCohomologySheafZero :
    IsLimit (KernelFork.ofι (cohomologySheafZeroι d) (cohomologySheafZeroι_comp d)) :=
  KernelFork.IsLimit.ofι _ _
    (fun g hg ↦ ⟨{
      app U := AddCommGrpCat.ofHom ((g.hom.app U).hom.codRestrict (d.hom.app U).hom.ker
        fun a ↦ congr((($hg).hom.app U).hom a))
      naturality _ _ f := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a ↦
        Subtype.ext congr($(g.hom.naturality f).hom a)) }⟩)
    (fun _ _ ↦ rfl)
    (fun _ _ _ hm ↦ Sheaf.hom_ext_iff.2 (NatTrans.ext (funext fun U ↦ AddCommGrpCat.hom_ext
      (AddMonoidHom.ext fun a ↦ Subtype.ext (congr((($hm).hom.app U).hom a))))))

variable [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The projection `B ⟶ H¹` for a two-term complex `d : A ⟶ B` of abelian sheaves. -/
noncomputable def cohomologySheafOneπ : B ⟶ cohomologySheafOne J (ofHom d.hom) :=
  ⟨toCohomologySheafOne J (ofHom d.hom)⟩

/-- The projection `B ⟶ H¹` is `toCohomologySheafOne`. -/
@[simp]
lemma cohomologySheafOneπ_hom :
    (cohomologySheafOneπ d).hom = toCohomologySheafOne J (ofHom d.hom) :=
  (rfl)

/-- The composite `A ⟶ B ⟶ H¹` vanishes. -/
@[reassoc (attr := simp)]
lemma comp_cohomologySheafOneπ : d ≫ cohomologySheafOneπ d = 0 :=
  Sheaf.hom_ext_iff.2 (NatTrans.ext (funext fun _ ↦ AddCommGrpCat.hom_ext
    (AddMonoidHom.ext fun a ↦ toCohomologySheafOne_app_hom_apply_d J (ofHom d.hom) a)))

/-- **`H¹` is the cokernel** of `d` in the category of abelian sheaves. -/
noncomputable def isColimitCohomologySheafOne :
    IsColimit (CokernelCofork.ofπ (cohomologySheafOneπ d) (comp_cohomologySheafOneπ d)) :=
  -- A morphism `g : B ⟶ Z` with `d ≫ g = 0` factors through the presheaf cokernel.
  letI desc {Z : Sheaf J AddCommGrpCat.{w}} (g : B ⟶ Z) (hg : d ≫ g = 0) :
      cohomologyOne (ofHom d.hom) ⟶ Z.obj :=
    { app U := AddCommGrpCat.ofHom (QuotientAddGroup.lift _ (g.hom.app U).hom (by
        rintro _ ⟨a, rfl⟩
        exact congr((($hg).hom.app U).hom a)))
      naturality U V f := AddCommGrpCat.hom_ext (QuotientAddGroup.addMonoidHom_ext _
        (AddMonoidHom.ext fun b ↦ congr($(g.hom.naturality f).hom b))) }
  CokernelCofork.IsColimit.ofπ _ _
    (fun {Z} g hg ↦ ⟨sheafifyLift J (desc g hg) Z.property⟩)
    (fun {Z} g hg ↦ Sheaf.hom_ext_iff.2 (by
      refine (Category.assoc _ _ _).trans
        ((congrArg (toCohomologyOne _ ≫ ·) (toSheafify_sheafifyLift J _ _)).trans ?_)
      rfl))
    (fun {Z} g hg m hm ↦ Sheaf.hom_ext_iff.2 (sheafifyLift_unique J _ _ _
      (NatTrans.ext (funext fun U ↦ AddCommGrpCat.hom_ext (QuotientAddGroup.addMonoidHom_ext _
        (AddMonoidHom.ext fun b ↦ congr((($hm).hom.app U).hom b)))))))

end OfHom

end TauCeti.TwoTermComplex
