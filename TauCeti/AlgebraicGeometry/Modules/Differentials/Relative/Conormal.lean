/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Pullback

import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# The conormal map over an arbitrary base

Let `f : X ⟶ S` and `s : Z ⟶ X` be morphisms of schemes, and let `I` be an ideal sheaf on `X`
contained in the kernel of `s`. The functions in `I` vanish after pullback along `s`, so by the
Leibniz rule `a ↦ da` is linear on `I` after pullback to `Z`. This gives the *conormal map*

`s^* I ⟶ s^* Ω_{X/S}`,

which sends the pullback of a local section `a` of `I` to the pullback of `da`.

The two main cases are `I = s.ker`, for any morphism `s`, and the inclusion `s = I.subschemeι` of
the closed subscheme cut out by `I`. In the second case `s^* I` is the conormal sheaf `I/I²`.
In the first case, if `s` is a quasi-compact immersion, then
`AlgebraicGeometry.Scheme.Hom.conormalObjIsoPullbackKer` identifies the conormal sheaf of `s`
with `s^* I`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.conormalMap`: the conormal map `s^* I ⟶ s^* Ω_{X/S}` for an ideal
  sheaf `I ≤ s.ker`.
* `AlgebraicGeometry.Scheme.Hom.conormalMap_app_pullbackSectionsLE` and
  `AlgebraicGeometry.Scheme.Hom.conormalMap_app_pullbackSections`: its values on pulled-back
  sections of `I`.
* `AlgebraicGeometry.Scheme.Hom.map_sheafHomOfLE_comp_conormalMap`: its restriction to a smaller
  ideal sheaf.
* `CategoryTheory.CommSq.conormalMap_comp_relativeDifferentialsPullbackHom`: for a
  commutative square with upper side `s`, its composite with `s^* Ω_{X/S} ⟶ Ω_{Z/T}` is zero.
* `AlgebraicGeometry.Scheme.Hom.isIso_conormalMap_of_comp_eq_id`: for a quasi-compact section
  `s` of `f`, the conormal map for `s.ker` is an isomorphism.

## References

* [The Stacks Project, Tag 01UZ](https://stacks.math.columbia.edu/tag/01UZ), for a closed
  immersion `s` and `I = s.ker`.
* The construction is generalized from the one for closed subschemes over an affine base in
  [QPainleve](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Modules/Differentials/Conormal.lean)
  (Apache-2.0).
-/

public noncomputable section

open CategoryTheory Opposite PresheafOfModulesOfCommRing

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S Z : Scheme.{u}} (s : Z ⟶ X) (f : X ⟶ S) {I J : X.IdealSheafData}

/-- The derivation `𝒪_X → s_* s^* Ω_{X/S}` over `S` sending a function `a` to the pullback of `da`:
the universal derivation followed by the unit of the adjunction between pullback and
pushforward. -/
private def pullbackDerivation :
    Derivation' (R := X.presheaf)
      ((Modules.pushforward s).obj ((Modules.pullback s).obj f.relativeDifferentials)).val
      f.inverseImageStructurePresheafHom :=
  f.universalDerivation.postcomp
    ((Modules.pullbackPushforwardAdjunction s).unit.app f.relativeDifferentials).val

/-- The derivation `𝒪_X → s_* s^* Ω_{X/S}` sends a function `a` over `U` to the pullback of `da`. -/
private lemma pullbackDerivation_d (U : X.Opens) (a : Γ(X, U)) :
    (s.pullbackDerivation f).d (X := op U) a =
      s.pullbackSections f.relativeDifferentials U (f.universalDerivation.d (X := op U) a) :=
  (Derivation.postcomp_d_apply _ _ _).trans
    ((Modules.Hom.app_apply _ U _).symm.trans (s.pullbackSections_apply _ U _).symm)

/-- The `Γ(X, U)`-linear map sending a section `a` of `I` over `U` to the pullback of `da` along
`s`. It is linear since `a` pulls back to zero. -/
private def conormalMapAdjointApp (h : I ≤ s.ker) (U : X.Opens) :
    Γ(I.sheaf, U) →ₗ[Γ(X, U)]
      Γ((Modules.pushforward s).obj ((Modules.pullback s).obj f.relativeDifferentials), U) where
  toFun a := (s.pullbackDerivation f).d (X := op U) (I.sheafι.app U a)
  map_add' a b := by
    rw [map_add]
    -- `d a` is typed as a section of `.val`, which is by definition a section of `.presheaf`.
    exact map_add (s.pullbackDerivation f).d _ _
  map_smul' r a := by
    let x : Γ(X, U) := I.sheafι.app U a
    let D := s.pullbackDerivation f
    have hx : s.app U x = 0 := s.app_eq_zero_of_mem_sections h (I.sheafι_app_mem U a)
    have hr : x • D.d (X := op U) r = 0 := by
      refine (TauCeti.AlgebraicGeometry.pushforward_obj_smul s _ x _).trans ?_
      rw [hx, zero_smul]
      -- The zero of the sections of the pullback over `s⁻¹ U` is the zero of the pushforward.
      rfl
    -- `D.d_mul` is about sections of `.val`, with the same scalars by definition.
    exact (congrArg D.d (Modules.Hom.app_smul I.sheafι r a)).trans
      ((D.d_mul (X := op U) r x).trans (add_eq_left.mpr hr))

/-- The morphism `I ⟶ s_* s^* Ω_{X/S}` sending a local section `a` of `I` to the pullback of `da`.
It is adjoint to the conormal map. -/
private def conormalMapAdjoint (h : I ≤ s.ker) :
    I.sheaf ⟶ (Modules.pushforward s).obj ((Modules.pullback s).obj f.relativeDifferentials) where
  val :=
    { app := fun U ↦ ConcreteCategory.ofHom (s.conormalMapAdjointApp f h U.unop)
      naturality := fun {U V} i ↦ by
        ext a
        -- `sheafι_app_map` uses restriction in `.presheaf`, which is by definition that in `.val`.
        exact (congrArg (s.pullbackDerivation f).d (I.sheafι_app_map i.unop a)).trans
          ((s.pullbackDerivation f).d_map i _) }

/-- The adjoint of the conormal map sends a section `a` of `I` over `U` to the pullback of `da`. -/
private lemma conormalMapAdjoint_app (h : I ≤ s.ker) (U : X.Opens) (a : Γ(I.sheaf, U)) :
    (s.conormalMapAdjoint f h).app U a =
      s.pullbackSections f.relativeDifferentials U
        (f.universalDerivation.d (X := op U) (I.sheafι.app U a)) :=
  s.pullbackDerivation_d f U _

/-- The conormal map `s^* I ⟶ s^* Ω_{X/S}` for an ideal sheaf `I` contained in the kernel of `s`.
It sends the pullback of a local section `a` of `I` to the pullback of `da`. -/
def conormalMap (h : I ≤ s.ker) :
    (Modules.pullback s).obj I.sheaf ⟶ (Modules.pullback s).obj f.relativeDifferentials :=
  ((Modules.pullbackPushforwardAdjunction s).homEquiv _ _).symm (s.conormalMapAdjoint f h)

/-- Over an open `V ≤ s⁻¹ U`, the conormal map sends the pullback of a section `a` of the ideal
sheaf over `U` to the pullback of `da`. -/
@[simp]
theorem conormalMap_app_pullbackSectionsLE (h : I ≤ s.ker) (U : X.Opens) (V : Z.Opens)
    (hV : V ≤ s ⁻¹ᵁ U) (a : Γ(I.sheaf, U)) :
    (s.conormalMap f h).app V (s.pullbackSectionsLE I.sheaf U V hV a) =
      s.pullbackSectionsLE f.relativeDifferentials U V hV
        (f.universalDerivation.d (X := op U) (I.sheafι.app U a)) := by
  rw [conormalMap, Modules.pullbackPushforwardAdjunction_homEquiv_symm_app_pullbackSectionsLE,
    conormalMapAdjoint_app]
  -- `d a` is typed as a section of `.val`, which is by definition a section of `.presheaf`.
  exact (s.pullbackSectionsLE_apply f.relativeDifferentials U V hV _).symm

/-- The conormal map sends the pullback of a section `a` of the ideal sheaf over `U` to the
pullback of `da`. -/
@[simp]
theorem conormalMap_app_pullbackSections (h : I ≤ s.ker) (U : X.Opens) (a : Γ(I.sheaf, U)) :
    (s.conormalMap f h).app (s ⁻¹ᵁ U) (s.pullbackSections I.sheaf U a) =
      s.pullbackSections f.relativeDifferentials U
        (f.universalDerivation.d (X := op U) (I.sheafι.app U a)) := by
  rw [← pullbackSectionsLE_self, conormalMap_app_pullbackSectionsLE]
  -- `d a` is typed as a section of `.val`, which is by definition a section of `.presheaf`.
  exact s.pullbackSectionsLE_self f.relativeDifferentials U _

/-- The conormal map of an ideal sheaf restricts to the conormal map of every smaller ideal
sheaf. -/
@[reassoc (attr := simp)]
theorem map_sheafHomOfLE_comp_conormalMap (hIJ : I ≤ J) (h : J ≤ s.ker) :
    (Modules.pullback s).map (I.sheafHomOfLE hIJ) ≫ s.conormalMap f h =
      s.conormalMap f (hIJ.trans h) := by
  refine Modules.pullback_hom_ext fun U a ↦ ?_
  rw [Modules.Hom.comp_app, ConcreteCategory.comp_apply, pullbackSections_naturality,
    conormalMap_app_pullbackSections, conormalMap_app_pullbackSections,
    I.sheafι_app_sheafHomOfLE_app]

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.CommSq

open AlgebraicGeometry

/-- For a commutative square with upper side `s : Z ⟶ X`, left side `g : Z ⟶ T` and right side
`f : X ⟶ S`, the conormal map followed by the canonical morphism `s^* Ω_{X/S} ⟶ Ω_{Z/T}` is
zero. -/
@[reassoc (attr := simp)]
theorem conormalMap_comp_relativeDifferentialsPullbackHom {X S Z T : Scheme.{u}}
    {s : Z ⟶ X} {f : X ⟶ S} {g : Z ⟶ T} {c : T ⟶ S} {I : X.IdealSheafData}
    (sq : CommSq s g f c) (h : I ≤ s.ker) :
    s.conormalMap f h ≫ sq.relativeDifferentialsPullbackHom = 0 := by
  refine Scheme.Modules.pullback_hom_ext fun U a ↦ ?_
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    s.conormalMap_app_pullbackSections, Scheme.Modules.Hom.zero_app, AddCommGrpCat.zero_apply]
  -- `d a` is typed as a section of `.val`, which is by definition a section of `.presheaf`.
  exact (sq.relativeDifferentialsPullbackHom_app_pullbackSections_d U _).trans
    ((congrArg g.universalDerivation.d
      (s.app_eq_zero_of_mem_sections h (I.sheafι_app_mem U a))).trans (map_zero _))

end CategoryTheory.CommSq

namespace AlgebraicGeometry.Scheme.Hom

open Modules

variable {X S : Scheme.{u}} {s : S ⟶ X} {f : X ⟶ S} (hs : s ≫ f = 𝟙 S)

/-! ### Quasi-compact sections

We construct the inverse by sending `da` along the section to the class of `a - f^*s^*a`
on the open where both functions are defined. -/

namespace Section

/-- The common open where both terms of the difference are defined. -/
private abbrev domain (s : S ⟶ X) (f : X ⟶ S) (U : X.Opens) :=
  U ⊓ f ⁻¹ᵁ (s ⁻¹ᵁ U)

include hs in
private lemma le_preimage_domain (U : X.Opens) :
    s ⁻¹ᵁ U ≤ s ⁻¹ᵁ domain s f U := by
  rw [domain, preimage_inf, ← comp_preimage, hs, id_preimage, inf_idem]

/-- Restrict a function on `U` to the common open. -/
private abbrev res (s : S ⟶ X) (f : X ⟶ S) (U : X.Opens) :
    Γ(X, U) ⟶ Γ(X, domain s f U) :=
  X.presheaf.map (homOfLE inf_le_left).op

/-- Pull `s^*a` back along `f` on the common open `U ∩ f⁻¹(s⁻¹(U))`. -/
private abbrev lift (s : S ⟶ X) (f : X ⟶ S) (U : X.Opens) :
    Γ(X, U) ⟶ Γ(X, domain s f U) :=
  s.app U ≫ f.appLE _ _ inf_le_right

-- Ordinary rewriting does not unfold the composite preimage to match the iterated one.
/-- On the common open, `lift` is the restricted pullback by the composite `f ≫ s`. -/
private lemma lift_eq_appLE (s : S ⟶ X) (f : X ⟶ S) (U : X.Opens) :
    lift s f U = (f ≫ s).appLE U (domain s f U) (by rw [comp_preimage]; exact inf_le_right) :=
  (comp_appLE f s U _ _).symm

private lemma app_res (U : X.Opens) (a : Γ(X, U)) :
    s.appLE _ _ (le_preimage_domain hs U) (res s f U a) = s.app U a := by
  rw [← ConcreteCategory.comp_apply, res, map_appLE, appLE_eq_app]

private lemma app_lift (U : X.Opens) (a : Γ(X, U)) :
    s.appLE _ _ (le_preimage_domain hs U) (lift s f U a) = s.app U a := by
  rw [← ConcreteCategory.comp_apply, lift, Category.assoc,
    s.appLE_comp_appLE_eq_id_of_comp_eq_id hs, Category.comp_id]

variable [QuasiCompact s]

private def difference (U : X.Opens) (a : Γ(X, U)) : Γ(s.ker.sheaf, domain s f U) :=
  s.ker.sectionMk (res s f U a - lift s f U a) (by
    have h : s ≫ 𝟙 X = s ≫ f ≫ s := by
      rw [← Category.assoc, hs, Category.id_comp, Category.comp_id]
    have hf : domain s f U ≤ (f ≫ s) ⁻¹ᵁ U := by
      rw [comp_preimage]
      exact inf_le_right
    simpa only [id_appLE, res, lift_eq_appLE] using
      s.sub_mem_ker_sections_of_comp_eq h (V := domain s f U) inf_le_left hf a)

@[simp]
private lemma sheafι_app_difference (U : X.Opens) (a : Γ(X, U)) :
    s.ker.sheafι.app _ (difference hs U a) = res s f U a - lift s f U a :=
  s.ker.sheafι_app_sectionMk _ _

private def differential (U : X.Opens) :
    Γ(X, U) →+ Γ((pullback s).obj s.ker.sheaf, s ⁻¹ᵁ U) :=
  AddMonoidHom.mk' (fun a ↦
    s.pullbackSectionsLE s.ker.sheaf _ _ (le_preimage_domain hs U) (difference hs U a))
    fun a b ↦ by
      rw [← map_add]
      congr 1
      unfold difference
      rw [← s.ker.sectionMk_add, s.ker.sectionMk_inj, map_add, map_add, add_sub_add_comm]

-- For M = s^*s.ker.sheaf, sections of s_*M on U are definitionally sections of M on s ⁻¹ᵁ U.
-- Both `show` annotations select the Γ(X, U)-action on s_*M, so that a acts on the
-- differential of b and b acts on the differential of a via s.app U.
private lemma differential_mul (U : X.Opens) (a b : Γ(X, U)) :
    differential hs U (a * b) =
      a • (show Γ((pushforward s).obj ((pullback s).obj s.ker.sheaf), U) from
        differential hs U b) +
      b • (show Γ((pushforward s).obj ((pullback s).obj s.ker.sheaf), U) from
        differential hs U a) := by
  rw [TauCeti.AlgebraicGeometry.pushforward_obj_smul,
    TauCeti.AlgebraicGeometry.pushforward_obj_smul]
  have h : difference hs U (a * b) =
      res s f U a • difference hs U b + lift s f U b • difference hs U a := by
    unfold difference
    rw [s.ker.smul_sectionMk, s.ker.smul_sectionMk, ← s.ker.sectionMk_add,
      s.ker.sectionMk_inj, map_mul, map_mul]
    ring
  simp only [differential, AddMonoidHom.mk'_apply, h, map_add,
    LinearMap.map_smulₛₗ]
  exact congrArg₂ (· + ·)
    (congrArg (· • _) (app_res hs U a)) (congrArg (· • _) (app_lift hs U b))

private lemma differential_map {U V : X.Opens} (i : V ⟶ U) (a : Γ(X, U)) :
    differential hs V (X.presheaf.map i.op a) =
      ((pushforward s).obj ((pullback s).obj s.ker.sheaf)).presheaf.map i.op
        (differential hs U a) := by
  rw [Modules.pushforward_obj_presheaf_map]
  let j : domain s f V ⟶ domain s f U :=
    homOfLE (inf_le_inf i.le (f.preimage_mono (s.preimage_mono i.le)))
  have he : difference hs V (X.presheaf.map i.op a) =
      s.ker.sheaf.presheaf.map j.op (difference hs U a) := by
    apply s.ker.sheafι_app_injective
    rw [sheafι_app_difference, s.ker.sheafι_app_map, sheafι_app_difference, map_sub]
    congr 1
    · simp only [res, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      -- The two composites are the same inclusion of opens.
      rfl
    · simp only [lift_eq_appLE, ← ConcreteCategory.comp_apply, appLE_map, map_appLE]
  simp only [differential, AddMonoidHom.mk'_apply, he]
  refine Eq.trans ?_ (s.presheaf_map_pullbackSectionsLE s.ker.sheaf _ _
    (le_preimage_domain hs U) ((TopologicalSpace.Opens.map s.base).map i) _).symm
  exact s.pullbackSectionsLE_map _ _ _ _ j _ _

private lemma differential_app (V : S.Opens) (a : Γ(S, V)) :
    differential hs (f ⁻¹ᵁ V) (f.app V a) = 0 := by
  have hz : difference hs (f ⁻¹ᵁ V) (f.app V a) = 0 := by
    apply s.ker.sheafι_app_injective
    rw [sheafι_app_difference, map_zero]
    apply sub_eq_zero.mpr
    have h : (f ≫ s) ≫ f = f := by rw [Category.assoc, hs, Category.comp_id]
    simp only [res, lift_eq_appLE, ← ConcreteCategory.comp_apply]
    rw [← appLE_eq_app, appLE_map, appLE_comp_appLE]
    exact ConcreteCategory.congr_hom (congr_appLE _ h _ _ _ _).symm a
  simp only [differential, AddMonoidHom.mk'_apply, hz, map_zero]

private def derivation :
    PresheafOfModulesOfCommRing.Derivation' (R := X.presheaf)
      ((pushforward s).obj ((pullback s).obj s.ker.sheaf)).val
      f.inverseImageStructurePresheafHom :=
  f.derivationMk (fun {U} ↦ differential hs U.unop)
    (fun {U} ↦ differential_mul hs U.unop)
    (fun {_ _} i ↦ differential_map hs i.unop) (differential_app hs)

private def inverse : (pullback s).obj f.relativeDifferentials ⟶ (pullback s).obj s.ker.sheaf :=
  ((pullbackPushforwardAdjunction s).homEquiv _ _).symm
    ((f.relativeDifferentialsHomEquiv _).symm (derivation hs))

private lemma inverse_d (U : X.Opens) (a : Γ(X, U)) :
    (inverse hs).app _ (s.pullbackSections f.relativeDifferentials U
      (f.universalDerivation.d a)) =
      s.pullbackSectionsLE s.ker.sheaf _ _ (le_preimage_domain hs U) (difference hs U a) := by
  refine (pullbackPushforwardAdjunction_homEquiv_app_apply s (inverse hs) U _).symm.trans ?_
  rw [inverse, Equiv.apply_symm_apply]
  refine (f.relativeDifferentialsHomEquiv_symm_app_d (derivation hs) a).trans ?_
  exact f.derivationMk_d (M := ((pushforward s).obj ((pullback s).obj s.ker.sheaf)).val)
    (fun {V} ↦ differential hs V.unop)
    (fun {V} ↦ differential_mul hs V.unop)
    (fun {_ _} i ↦ differential_map hs i.unop) (differential_app hs) a

private lemma hom_inv : s.conormalMap f le_rfl ≫ inverse hs = 𝟙 _ := by
  apply pullback_hom_ext
  intro U t
  rw [Modules.Hom.comp_app, ConcreteCategory.comp_apply, conormalMap_app_pullbackSections,
    Modules.Hom.id_app, ConcreteCategory.id_apply]
  refine (inverse_d hs U (s.ker.sheafι.app U t)).trans ?_
  let i : domain s f U ⟶ U := homOfLE inf_le_left
  have he : difference hs U (s.ker.sheafι.app U t) = s.ker.sheaf.presheaf.map i.op t := by
    apply s.ker.sheafι_app_injective
    let a : Γ(X, U) := s.ker.sheafι.app U t
    have ha : s.app U a = 0 := s.app_eq_zero_of_mem_sections le_rfl (s.ker.sheafι_app_mem U t)
    refine (sheafι_app_difference hs U a).trans ?_
    rw [lift, ConcreteCategory.comp_apply, ha, map_zero, sub_zero, res]
    exact (s.ker.sheafι_app_map i t).symm
  rw [he, pullbackSectionsLE_map _ _ _ _ le_rfl, pullbackSectionsLE_self]

private lemma inv_hom : inverse hs ≫ s.conormalMap f le_rfl = 𝟙 _ := by
  apply pullback_relativeDifferentials_hom_ext
  intro U a
  rw [Modules.Hom.comp_app, ConcreteCategory.comp_apply, inverse_d,
    conormalMap_app_pullbackSectionsLE, sheafι_app_difference, map_sub]
  rw [lift, ConcreteCategory.comp_apply, f.universalDerivation.d_hom_appLE, sub_zero]
  rw [res, f.universalDerivation.d_map, Modules.Hom.id_app, ConcreteCategory.id_apply]
  refine (s.pullbackSectionsLE_map f.relativeDifferentials U _ le_rfl
    (homOfLE inf_le_left) (le_preimage_domain hs U) _).trans ?_
  exact s.pullbackSectionsLE_self _ _ _

end Section

/-- For a quasi-compact section, the conormal map identifies the pullback of its kernel
ideal with the pullback of the relative differentials. -/
theorem isIso_conormalMap_of_comp_eq_id (s : S ⟶ X) [QuasiCompact s] {f : X ⟶ S}
    (hs : s ≫ f = 𝟙 S) :
    IsIso (s.conormalMap f le_rfl) :=
  ⟨Section.inverse hs, Section.hom_inv hs, Section.inv_hom hs⟩

end AlgebraicGeometry.Scheme.Hom
