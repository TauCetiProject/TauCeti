/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.GroupTheory.GroupExtension.Basic
public import TauCeti.AlgebraicGeometry.AugmentationPoint.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
public import TauCeti.AlgebraicGeometry.Deformation.InfinitesimalAut.Basic

/-!
# Infinitesimal automorphisms of prestable maps

Let `F` be a prestable map to `q : V ⟶ S` and let `p : T ⟶ S` be a morphism with a section
`i : S ⟶ T`. Base change along `i` undoes base change along `p`, so a morphism `F_T ⟶ G_T` between
base changes along `p` *restricts* along `i` to a morphism `F ⟶ G`. On total spaces, the
restriction of `f` is the unique morphism `g` with `g ≫ ι = ι ≫ f`, where `ι : C ⟶ C ×_S T` is the
inclusion of the total space over the section. Restriction is functorial and is a left inverse of
base change along `p`.

In particular every automorphism of `F_T = F.pullback p` restricts to an automorphism of `F`.
Restriction is a surjective group homomorphism `Aut F_T →* Aut F`, split by base change along
`p`. Its kernel consists of the automorphisms of `F_T` that restrict to the identity of `F`, and

`Aut F_T ≃* ker ⋊ Aut F`.

For `S = Spec R`, base change along `Spec R[ε] ⟶ Spec R` with the section `ε ↦ 0` gives the
**infinitesimal automorphisms** of `F`: the automorphisms of the trivial first-order deformation
`F_{R[ε]}` of `F` that reduce to the identity modulo `ε`. Being automorphisms of a prestable map,
they fix every marking and commute with the map to the target. Over an algebraically closed field,
these are the infinitesimal automorphisms of stable-map theory: a stable map has finitely many
automorphisms, and, under a generic separability hypothesis, no infinitesimal ones.

## Main definitions

* `TauCeti.AlgebraicGeometry.PrestableMap.pullbackSectionι`: the inclusion `C ⟶ C ×_S T` of the
  total space of `F` over the section of `p`.
* `TauCeti.AlgebraicGeometry.PrestableMap.restrictHom`: restriction of morphisms of base changes
  along the section.
* `TauCeti.AlgebraicGeometry.PrestableMap.restrictAut`: restriction of automorphisms of `F_T`
  along the section.
* `TauCeti.AlgebraicGeometry.PrestableMap.autPullbackExtension`,
  `TauCeti.AlgebraicGeometry.PrestableMap.autPullbackSplitting`: `Aut F_T` as a split extension
  of `Aut F` by the kernel of restriction.
* `TauCeti.AlgebraicGeometry.PrestableMap.autPullbackMulEquiv`: the resulting decomposition of
  `Aut F_T` as a semidirect product.
* `TauCeti.AlgebraicGeometry.PrestableMap.infinitesimalAut`: the infinitesimal automorphisms of
  a prestable map over `Spec R`.
* `TauCeti.AlgebraicGeometry.PrestableMap.infinitesimalAutToTotal`: forgetting the map and the
  markings, an infinitesimal automorphism of `F` is one of its total space,
  `TauCeti.AlgebraicGeometry.infinitesimalAut`.
* `TauCeti.AlgebraicGeometry.PrestableMap.autPullbackConstMulEquiv`: the automorphisms of the
  base change of a constant map are those of the base change of its source curve.

## Main results

* `TauCeti.AlgebraicGeometry.PrestableMap.restrictHom_eq_iff`,
  `TauCeti.AlgebraicGeometry.PrestableMap.restrictAut_eq_iff`: the restriction is characterized by
  compatibility with `ι`.
* `TauCeti.AlgebraicGeometry.PrestableMap.restrictHom_pullbackMap`,
  `TauCeti.AlgebraicGeometry.PrestableMap.restrictAut_pullbackAut`: restriction is a left inverse
  of base change along `p`.
* `TauCeti.AlgebraicGeometry.PrestableMap.mem_ker_restrictAut_iff`: an automorphism of `F_T`
  restricts to the identity exactly when it fixes the total space of `F` along `ι`.
* `TauCeti.AlgebraicGeometry.PrestableMap.mem_infinitesimalAut_iff`: the same description of
  infinitesimal automorphisms.
* `TauCeti.AlgebraicGeometry.PrestableMap.infinitesimalAutToTotal_injective`: an infinitesimal
  automorphism of a prestable map is determined by the one of its total space.
* `TauCeti.AlgebraicGeometry.PrestableMap.autPullbackConstMulEquiv_symm_mem_infinitesimalAut_iff`:
  the infinitesimal automorphisms of a constant map are the automorphisms of the trivial
  first-order deformation of its source curve that reduce to the identity modulo `ε`.

## References

* K. Behrend and Yu. Manin, *Stacks of stable maps and Gromov–Witten invariants*,
  Duke Math. J. 85 (1996), 1–60, for automorphisms and infinitesimal automorphisms of prestable
  maps.
* R. Hartshorne, *Deformation Theory*, Graduate Texts in Mathematics 257, Springer, 2010,
  Chapter 1, for first-order deformations over the dual numbers.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

namespace PrestableMap

variable {V S T : Scheme.{u}} {q : V ⟶ S} {n : ℕ} {p : T ⟶ S}

/-! ### The inclusion over the section -/

section SectionInclusion

variable (F : PrestableMap q n) (h : SplitEpi p)

/-- The inclusion `C ⟶ C ×_S T` of the total space of `F` into the total space of its base
change along `p`, over the section of `p`: its projections are `𝟙 C` and `π ≫ i`, where `π` is the
structure morphism of `F` and `i` the section. -/
def pullbackSectionι : F.curve.total ⟶ (F.pullback p).curve.total :=
  -- The ascription presents the total space of the base change as the chosen pullback.
  (Limits.pullback.lift (𝟙 F.curve.total) (F.curve.toBase ≫ h.section_) (by simp) :
    F.curve.total ⟶ Limits.pullback F.curve.toBase p)

@[simp, reassoc]
theorem pullbackSectionι_fst :
    F.pullbackSectionι h ≫ Limits.pullback.fst F.curve.toBase p = 𝟙 F.curve.total :=
  Limits.pullback.lift_fst _ _ _

@[simp, reassoc]
theorem pullbackSectionι_snd :
    F.pullbackSectionι h ≫ Limits.pullback.snd F.curve.toBase p = F.curve.toBase ≫ h.section_ :=
  Limits.pullback.lift_snd _ _ _

/-- The inclusion over the section is a split monomorphism, split by the first projection. -/
instance : IsSplitMono (F.pullbackSectionι h) :=
  .mk' ⟨Limits.pullback.fst F.curve.toBase p, F.pullbackSectionι_fst h⟩

/-- The inclusion over the section carries each marking of `F` to the section followed by the
corresponding marking of the base change. -/
@[reassoc (attr := simp)]
theorem marking_comp_pullbackSectionι (i : Fin n) :
    F.curve.marking i ≫ F.pullbackSectionι h = h.section_ ≫ (F.pullback p).curve.marking i := by
  dsimp only [pullbackSectionι, pullback, PointedPrestableFamily.pullback]
  apply Limits.pullback.hom_ext <;> simp [h.id_assoc]

end SectionInclusion

/-! ### Restriction of morphisms -/

section RestrictHom

variable {F G H : PrestableMap q n} (h : SplitEpi p)

/-- **Restriction along the section.** A morphism `f : F_T ⟶ G_T` of base changes along `p`
restricts, along the section of `p`, to a morphism `F ⟶ G`: on total spaces it is the composite
`C ⟶ C ×_S T ⟶ D ×_S T ⟶ D` of the inclusion over the section, `f` and the first projection. It
is characterized by `restrictHom_eq_iff`. -/
def restrictHom (f : F.pullback p ⟶ G.pullback p) : F ⟶ G where
  curve :=
    { hom := F.pullbackSectionι h ≫ f.curve.hom ≫ Limits.pullback.fst G.curve.toBase p
      hom_comp_toBase := by
        have hf := f.curve.hom_comp_toBase
        dsimp only [pullbackSectionι, pullback, PointedPrestableFamily.pullback] at hf ⊢
        simp [Limits.pullback.condition, reassoc_of% hf]
      marking_comp_hom i := by
        have hf := f.curve.marking_comp_hom i
        rw [marking_comp_pullbackSectionι_assoc]
        dsimp only [pullback, PointedPrestableFamily.pullback] at hf ⊢
        simp [reassoc_of% hf, h.id_assoc] }
  hom_comp_map := by
    have hf := congr($(f.hom_comp_map) ≫ Limits.pullback.fst q p)
    dsimp only [pullbackSectionι, pullback, PointedPrestableFamily.pullback] at hf ⊢
    simp only [Category.assoc, Limits.pullback.lift_fst] at hf ⊢
    rw [hf, Limits.pullback.lift_fst_assoc, Category.id_comp]

/-- The restriction of `f` agrees with `f` along the inclusions over the section. -/
@[reassoc]
theorem restrictHom_hom_comp_pullbackSectionι (f : F.pullback p ⟶ G.pullback p) :
    (restrictHom h f).curve.hom ≫ G.pullbackSectionι h = F.pullbackSectionι h ≫ f.curve.hom := by
  have hf := f.curve.hom_comp_toBase
  dsimp only [restrictHom, pullbackSectionι, pullback, PointedPrestableFamily.pullback] at hf ⊢
  apply Limits.pullback.hom_ext
  · simp
  · simp [Limits.pullback.condition_assoc, hf, reassoc_of% hf, h.id_assoc]

/-- **Characterization of the restriction.** The restriction of `f : F_T ⟶ G_T` is the unique
morphism `g : F ⟶ G` with `g ≫ ι = ι ≫ f` on total spaces, where `ι` denotes the inclusions over
the section. -/
theorem restrictHom_eq_iff (f : F.pullback p ⟶ G.pullback p) (g : F ⟶ G) :
    restrictHom h f = g ↔
      g.curve.hom ≫ G.pullbackSectionι h = F.pullbackSectionι h ≫ f.curve.hom := by
  refine ⟨?_, fun hg ↦ hom_ext (PointedPrestableFamily.hom_ext ?_)⟩
  · rintro rfl
    exact restrictHom_hom_comp_pullbackSectionι h f
  · rw [← cancel_mono (G.pullbackSectionι h), restrictHom_hom_comp_pullbackSectionι, hg]

@[simp]
theorem restrictHom_id : restrictHom h (𝟙 (F.pullback p)) = 𝟙 F := by
  simp [restrictHom_eq_iff]

@[simp]
theorem restrictHom_comp (f : F.pullback p ⟶ G.pullback p) (g : G.pullback p ⟶ H.pullback p) :
    restrictHom h (f ≫ g) = restrictHom h f ≫ restrictHom h g := by
  simp [restrictHom_eq_iff, restrictHom_hom_comp_pullbackSectionι,
    restrictHom_hom_comp_pullbackSectionι_assoc]

/-- Restriction along the section is a left inverse of base change along `p`. -/
@[simp]
theorem restrictHom_pullbackMap (f : F ⟶ G) : restrictHom h (pullbackMap p f) = f := by
  rw [restrictHom_eq_iff, pullbackMap_curve, PointedPrestableFamily.pullbackMap_hom]
  have hf := f.curve.hom_comp_toBase
  dsimp only [pullbackSectionι, pullback, PointedPrestableFamily.pullback]
  apply Limits.pullback.hom_ext <;> simp [reassoc_of% hf]

end RestrictHom

/-! ### Restriction of automorphisms -/

section RestrictAut

variable (F : PrestableMap q n) (h : SplitEpi p)

/-- **Restriction of automorphisms along the section**: an automorphism of the base change
`F.pullback p` restricts, along the section of `p`, to an automorphism of `F`. -/
def restrictAut : Aut (F.pullback p) →* Aut F where
  toFun e := .of
    { hom := restrictHom h e.asIso.hom
      inv := restrictHom h e.asIso.inv
      hom_inv_id := by rw [← restrictHom_comp, Iso.hom_inv_id, restrictHom_id]
      inv_hom_id := by rw [← restrictHom_comp, Iso.inv_hom_id, restrictHom_id] }
  map_one' := Aut.ext (Iso.ext (restrictHom_id h))
  map_mul' e e' := Aut.ext (Iso.ext (restrictHom_comp h _ _))

@[simp]
theorem restrictAut_apply_asIso_hom (e : Aut (F.pullback p)) :
    (F.restrictAut h e).asIso.hom = restrictHom h e.asIso.hom :=
  (rfl)

/-- The restriction of an automorphism `e` of `F.pullback p` is the unique automorphism `g` of
`F` with `g ≫ ι = ι ≫ e` on total spaces, where `ι` is the inclusion over the section. -/
theorem restrictAut_eq_iff (e : Aut (F.pullback p)) (g : Aut F) :
    F.restrictAut h e = g ↔
      g.asIso.hom.curve.hom ≫ F.pullbackSectionι h =
        F.pullbackSectionι h ≫ e.asIso.hom.curve.hom := by
  rw [← restrictHom_eq_iff, ← restrictAut_apply_asIso_hom]
  exact ⟨fun he ↦ he ▸ rfl, fun hg ↦ Aut.ext (Iso.ext hg)⟩

/-- Restriction along the section is a left inverse of base change along `p`. -/
@[simp]
theorem restrictAut_pullbackAut (g : Aut F) :
    F.restrictAut h (F.pullbackAut p g) = g :=
  Aut.ext (Iso.ext (by rw [restrictAut_apply_asIso_hom, pullbackAut_apply_asIso_hom,
    restrictHom_pullbackMap]))

/-- Every automorphism of `F` is the restriction of an automorphism of `F.pullback p`, namely of
its base change. -/
theorem restrictAut_surjective : Function.Surjective (F.restrictAut h) :=
  fun g ↦ ⟨_, F.restrictAut_pullbackAut h g⟩

/-- An automorphism of `F.pullback p` restricts to the identity of `F` exactly when it fixes the
total space of `F`, included over the section. -/
theorem mem_ker_restrictAut_iff (e : Aut (F.pullback p)) :
    e ∈ (F.restrictAut h).ker ↔
      F.pullbackSectionι h ≫ e.asIso.hom.curve.hom = F.pullbackSectionι h := by
  rw [MonoidHom.mem_ker, restrictAut_eq_iff, eq_comm]
  simp

/-! ### The semidirect product decomposition -/

/-- The automorphism group of `F.pullback p` is an extension of the automorphism group of `F` by
the automorphisms restricting to the identity along the section. -/
def autPullbackExtension :
    GroupExtension (F.restrictAut h).ker (Aut (F.pullback p)) (Aut F) where
  inl := (F.restrictAut h).ker.subtype
  rightHom := F.restrictAut h
  inl_injective := Subtype.val_injective
  range_inl_eq_ker_rightHom := Subgroup.range_subtype _
  rightHom_surjective := F.restrictAut_surjective h

/-- The kernel inclusion of the automorphism extension is the subgroup inclusion. -/
@[simp]
theorem autPullbackExtension_inl :
    (F.autPullbackExtension h).inl = (F.restrictAut h).ker.subtype :=
  (rfl)

/-- The quotient map of the automorphism extension is restriction along the section. -/
@[simp]
theorem autPullbackExtension_rightHom :
    (F.autPullbackExtension h).rightHom = F.restrictAut h :=
  (rfl)

/-- Base change along `p` splits the extension `autPullbackExtension`. -/
def autPullbackSplitting : (F.autPullbackExtension h).Splitting where
  toMonoidHom := F.pullbackAut p
  rightInverse_rightHom := F.restrictAut_pullbackAut h

/-- The splitting homomorphism is base change of automorphisms. -/
@[simp]
theorem autPullbackSplitting_toMonoidHom :
    (F.autPullbackSplitting h).toMonoidHom = F.pullbackAut p :=
  (rfl)

/-- Applying the splitting is base change of an automorphism. -/
@[simp]
theorem autPullbackSplitting_apply (g : Aut F) :
    (F.autPullbackSplitting h) g = F.pullbackAut p g :=
  (rfl)

/-- The conjugation action of the automorphism extension on the restriction kernel is
conjugation in `Aut (F.pullback p)`. -/
@[simp]
theorem autPullbackExtension_conjAct_apply_coe (e : Aut (F.pullback p))
    (x : (F.restrictAut h).ker) :
    ((F.autPullbackExtension h).conjAct e x : Aut (F.pullback p)) =
      e * (x : Aut (F.pullback p)) * e⁻¹ := by
  simpa only [autPullbackExtension_inl, Subgroup.subtype_apply] using
    (F.autPullbackExtension h).inl_conjAct_comm (e := e) (n := x)

/-- The action on the restriction kernel is conjugation by the base-changed automorphism. -/
theorem autPullbackSplitting_conjAct_apply_coe (g : Aut F) (x : (F.restrictAut h).ker) :
    ((F.autPullbackSplitting h).conjAct g x : Aut (F.pullback p)) =
      F.pullbackAut p g * (x : Aut (F.pullback p)) * (F.pullbackAut p g)⁻¹ :=
  F.autPullbackExtension_conjAct_apply_coe h (F.pullbackAut p g) x

/-- The automorphism group of `F.pullback p` is the semidirect product of the automorphisms
restricting to the identity along the section and the base changes of the automorphisms of `F`,
which act by conjugation. -/
def autPullbackMulEquiv :
    (F.restrictAut h).ker ⋊[(F.autPullbackSplitting h).conjAct] Aut F ≃* Aut (F.pullback p) :=
  (F.autPullbackSplitting h).semidirectProductMulEquiv

@[simp]
theorem autPullbackMulEquiv_apply
    (x : (F.restrictAut h).ker ⋊[(F.autPullbackSplitting h).conjAct] Aut F) :
    F.autPullbackMulEquiv h x = x.left * F.pullbackAut p x.right :=
  (rfl)

end RestrictAut

/-! ### Infinitesimal automorphisms -/

section Infinitesimal

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {q : V ⟶ Spec (.of R)}

/-- The **infinitesimal automorphisms** of a prestable map `F` over `Spec R`: the automorphisms of
its base change along `Spec R[ε] ⟶ Spec R` to the dual numbers that reduce to the identity modulo
`ε`, that is, restrict to the identity of `F` along `ε ↦ 0`. As automorphisms of a prestable map,
they fix every marking and commute with the map to the target. -/
def infinitesimalAut (F : PrestableMap q n) :
    Subgroup (Aut (F.pullback (Spec.map (CommRingCat.ofHom (algebraMap R (DualNumber R)))))) :=
  (F.restrictAut (TrivSqZeroExt.fstHom R R R).specSplitEpi).ker

/-- An automorphism of the base change of `F` to the dual numbers is infinitesimal exactly when it
fixes the total space of `F`, included over `ε ↦ 0`. -/
theorem mem_infinitesimalAut_iff (F : PrestableMap q n)
    (e : Aut (F.pullback (Spec.map (CommRingCat.ofHom (algebraMap R (DualNumber R)))))) :
    e ∈ F.infinitesimalAut ↔
      F.pullbackSectionι (TrivSqZeroExt.fstHom R R R).specSplitEpi ≫ e.asIso.hom.curve.hom =
        F.pullbackSectionι (TrivSqZeroExt.fstHom R R R).specSplitEpi :=
  F.mem_ker_restrictAut_iff _ e

/-- The inclusion over `ε ↦ 0` of the total space of `F` into its base change to the dual numbers
is the inclusion `TauCeti.AlgebraicGeometry.dualNumberDeformationι` of the total space over
`Spec R`. -/
theorem pullbackSectionι_fstHom_specSplitEpi (F : PrestableMap q n) :
    F.pullbackSectionι (TrivSqZeroExt.fstHom R R R).specSplitEpi =
      dualNumberDeformationι F.curve.toBase := by
  refine Limits.pullback.hom_ext ?_ ?_
  · exact (F.pullbackSectionι_fst _).trans (dualNumberDeformationι_fst _).symm
  · refine (F.pullbackSectionι_snd _).trans ?_
    rw [AlgHom.specSplitEpi_section]
    exact (dualNumberDeformationι_snd _).symm

/-- Forgetting the map and the markings, from the automorphisms of the base change of `F` to the
dual numbers to the automorphisms of the base change of its total space. -/
private def autPullbackToTotal (F : PrestableMap q n) :
    Aut (F.pullback (Spec.map (CommRingCat.ofHom (algebraMap R (DualNumber R))))) →*
      Aut (dualNumberDeformation F.curve.toBase) :=
  (PointedPrestableFamily.autToOver _).comp (autToCurve _)

private theorem autPullbackToTotal_apply_asIso_hom_left (F : PrestableMap q n)
    (e : Aut (F.pullback (Spec.map (CommRingCat.ofHom (algebraMap R (DualNumber R)))))) :
    (F.autPullbackToTotal e).asIso.hom.left = e.asIso.hom.curve.hom :=
  (PointedPrestableFamily.autToOver_apply_asIso_hom_left _).trans
    congr(PointedPrestableFamily.Hom.hom $(autToCurve_apply_asIso_hom e))

/-- Forgetting the map and the markings, an infinitesimal automorphism of a prestable map over
`Spec R` is an infinitesimal automorphism of its total space over `Spec R`. -/
def infinitesimalAutToTotal (F : PrestableMap q n) :
    F.infinitesimalAut →* TauCeti.AlgebraicGeometry.infinitesimalAut F.curve.toBase :=
  (F.autPullbackToTotal.comp F.infinitesimalAut.subtype).codRestrict _ fun e ↦ by
    rw [MonoidHom.comp_apply, TauCeti.AlgebraicGeometry.mem_infinitesimalAut_iff,
      autPullbackToTotal_apply_asIso_hom_left,
      ← pullbackSectionι_fstHom_specSplitEpi]
    exact (F.mem_infinitesimalAut_iff e.val).1 e.property

@[simp]
theorem infinitesimalAutToTotal_apply_asIso_hom_left (F : PrestableMap q n)
    (e : F.infinitesimalAut) :
    (F.infinitesimalAutToTotal e).val.asIso.hom.left = e.val.asIso.hom.curve.hom :=
  F.autPullbackToTotal_apply_asIso_hom_left e.val

/-- An infinitesimal automorphism of a prestable map is determined by the infinitesimal
automorphism of its total space. -/
theorem infinitesimalAutToTotal_injective (F : PrestableMap q n) :
    Function.Injective F.infinitesimalAutToTotal := fun _ _ h ↦
  Subtype.ext (autToCurve_injective _ (PointedPrestableFamily.autToOver_injective _
    congr(Subtype.val $h)))

end Infinitesimal

/-! ### Constant maps -/

section Const

/-- Every automorphism of the source curve of the base change of a constant map commutes with the
map. -/
theorem autToCurve_pullback_const_surjective (P : PointedPrestableFamily S n) (σ : S ⟶ V)
    (hσ : σ ≫ q = 𝟙 S) (g : T ⟶ S) :
    Function.Surjective (autToCurve ((const P σ hσ).pullback g)) := by
  rw [pullback_const]
  exact autToCurve_const_surjective _ _ _

/-- **The automorphisms of the base change of a constant prestable map are those of the base
change of its source curve.** -/
def autPullbackConstMulEquiv (P : PointedPrestableFamily S n) (σ : S ⟶ V) (hσ : σ ≫ q = 𝟙 S)
    (g : T ⟶ S) : Aut ((const P σ hσ).pullback g) ≃* Aut (P.pullback g) :=
  MulEquiv.ofBijective (autToCurve _)
    ⟨autToCurve_injective _, autToCurve_pullback_const_surjective P σ hσ g⟩

/-- `autPullbackConstMulEquiv` keeps the automorphism of the source curve. -/
@[simp]
theorem autPullbackConstMulEquiv_apply_asIso_hom (P : PointedPrestableFamily S n) (σ : S ⟶ V)
    (hσ : σ ≫ q = 𝟙 S) (g : T ⟶ S) (e : Aut ((const P σ hσ).pullback g)) :
    (autPullbackConstMulEquiv P σ hσ g e).asIso.hom = e.asIso.hom.curve :=
  autToCurve_apply_asIso_hom e

/-- The inverse of `autPullbackConstMulEquiv` keeps the automorphism of the source curve. -/
@[simp]
theorem autPullbackConstMulEquiv_symm_apply_asIso_hom_curve (P : PointedPrestableFamily S n)
    (σ : S ⟶ V) (hσ : σ ≫ q = 𝟙 S) (g : T ⟶ S) (e : Aut (P.pullback g)) :
    ((autPullbackConstMulEquiv P σ hσ g).symm e).asIso.hom.curve = e.asIso.hom := by
  rw [← autPullbackConstMulEquiv_apply_asIso_hom, MulEquiv.apply_symm_apply]

/-- **Infinitesimal automorphisms of a constant map.** An automorphism of the base change of the
source curve to the dual numbers is an infinitesimal automorphism of the constant map exactly when
it reduces to the identity modulo `ε`. -/
theorem autPullbackConstMulEquiv_symm_mem_infinitesimalAut_iff {R : Type u} [CommRing R]
    {q : V ⟶ Spec (.of R)} (P : PointedPrestableFamily (Spec (.of R)) n)
    (σ : Spec (.of R) ⟶ V) (hσ : σ ≫ q = 𝟙 _)
    (e : Aut (P.pullback (Spec.map (CommRingCat.ofHom (algebraMap R (DualNumber R)))))) :
    (autPullbackConstMulEquiv P σ hσ _).symm e ∈ (const P σ hσ).infinitesimalAut ↔
      dualNumberDeformationι P.toBase ≫ e.asIso.hom.hom = dualNumberDeformationι P.toBase := by
  rw [mem_infinitesimalAut_iff, pullbackSectionι_fstHom_specSplitEpi]
  exact Iff.of_eq (congrArg (fun f ↦ dualNumberDeformationι P.toBase ≫ f.hom =
    dualNumberDeformationι P.toBase)
      (autPullbackConstMulEquiv_symm_apply_asIso_hom_curve P σ hσ _ e))

end Const

end PrestableMap

end TauCeti.AlgebraicGeometry
