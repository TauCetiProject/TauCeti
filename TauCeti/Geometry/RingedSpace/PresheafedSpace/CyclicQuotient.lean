/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import TauCeti.Dynamics.WanderingSet
public import TauCeti.Geometry.RingedSpace.PresheafedSpace.HasColimits
public import TauCeti.Topology.Category.TopCat.CyclicQuotient

import TauCeti.CategoryTheory.Aut.Basic
import TauCeti.CategoryTheory.Thin
import TauCeti.Topology.Maps.IsOpenMap
import TauCeti.Topology.Sets.Opens.Translate
import TauCeti.Topology.Sheaves.DisjointGluing

/-!
# Quotients of presheafed spaces by an automorphism

Let `φ` be an automorphism of a presheafed space `X` with values in a category `C` with equalizers,
and let `q : X ⟶ Z` be its quotient, that is, a coequalizer of `𝟙 X` and `φ`. This file describes
`Z` without choosing a construction of the coequalizer: every statement about `Z` takes the colimit
property of `q` as a hypothesis, so it applies to Mathlib's `coequalizer (𝟙 X) φ` as well as to a
quotient built by hand. On points `q` is then the quotient by the homeomorphism underlying `φ`, by
`isColimitCoforkMapOfIsColimit` for the forgetful functor to topological spaces, and
`TauCeti.Topology.Category.TopCat.CyclicQuotient` applies: the points of `Z` are the orbits of the
integer powers of `φ`, and `q` is an open quotient map.

* The sections of `𝒪_Z` over `U` are the `φ`-invariant sections of `𝒪_X` over `q⁻¹ U`.
* If `𝒪_X` is a sheaf and `V` is a wandering open, disjoint from its images under the positive
  iterates of `φ`, then `V ⟶ X ⟶ Z` is an open immersion. Indeed `q⁻¹ (q V)` is the disjoint union
  of the translates of `V`, so a section over `V` extends uniquely to an invariant one.
* Some results concern only `X` and `φ`, and need neither a quotient nor equalizers in `C`. They
  assume that `𝒪_X` is a sheaf, or that it becomes a sheaf of types under a functor `F` from `C` to
  types; sections are then elements of their images under `F`. Let `W` be the union of the
  translates of a wandering open `V`; it is `q⁻¹ (q V)` if there is a quotient.
  A family of sections over `V` indexed by a type with a permutation `G` extends uniquely to a
  family `s` over `W` with `φ (s m) = s (G m)`; in particular, every section over `V` extends
  uniquely to a `φ`-invariant one. If `φ` is only a homeomorphism on points, sections over `W` can
  still be glued from sections over the translates of `V`. For sheaves of rings, every
  `φ`-invariant invertible function `a` on `W`, for instance the pullback of one on `q V`, is then
  an eigenvalue: there is an invertible function `u` on `W` with `φ u = a * u`.

The homeomorphism underlying `φ` is an argument `e : X ≃ₜ X` with `⇑φ.base = e`, so that the integer
powers can be taken in the form in which they are known in an application.

## Main definitions

* `AlgebraicGeometry.PresheafedSpace.isLimitInvariantSectionsFork`: the sections of the
  quotient are the equalizer of the identity and `φ` on the sections of `X`.

## Main results

* `AlgebraicGeometry.PresheafedSpace.existsUnique_appLE_eq_and_map_eq_of_isWanderingOpen`: sections
  over a wandering open extend uniquely to invariant sections over the union of its translates.
* `AlgebraicGeometry.PresheafedSpace.isIso_appLE_of_isWanderingOpen`: over the image of a wandering
  open `V`, the sections of `𝒪_Z` are the sections of `𝒪_X` over `V`.
* `AlgebraicGeometry.PresheafedSpace.isOpenImmersion_ofRestrict_comp_of_isWanderingOpen`: wandering
  opens are charts of the quotient.
* `AlgebraicGeometry.PresheafedSpace.existsUnique_appLE_eq_apply_and_map_eq_of_isWanderingOpen`:
  families of sections over a wandering open extend uniquely to families over the union of its
  translates on which `φ` acts through a given permutation of the index type.
* `AlgebraicGeometry.PresheafedSpace.existsUnique_map_eq_of_isWanderingOpen`,
  `AlgebraicGeometry.PresheafedSpace.appLE_eq_of_forall_map_eq`: gluing along the translates of a
  wandering open, and the pullback of glued sections.
* `AlgebraicGeometry.PresheafedSpace.exists_isUnit_appLE_eq_mul_of_isWanderingOpen`: eigenunits over
  the union of the translates of a wandering open.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §II.1, where
  the relative Fargues–Fontaine curve is formed as such a quotient.
* `TauCeti.FarguesFontaine.isIso_spaXPresheafRestrict`, for the `p`-typical Fargues–Fontaine curve,
  is the case of Frobenius of the theorem on sections over wandering opens.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open TauCeti

namespace AlgebraicGeometry.PresheafedSpace

universe w v u

variable {C : Type u} [Category.{v} C]

/-! ### Sections over the quotient -/

variable {X Z : PresheafedSpace.{v, u, v} C} {φ : X ⟶ X} {q : X ⟶ Z}

section Sections

variable [HasEqualizers C] {w : 𝟙 X ≫ q = φ ≫ q} (hq : IsColimit (Cofork.ofπ q w))
include hq

/-- **The sections of the quotient are the invariant sections**: over an open `U` of the quotient of
`X` by `φ`, the sections of `𝒪_Z` are the equalizer of the identity and `φ` on the sections of
`𝒪_X` over the preimage of `U`. -/
noncomputable def isLimitInvariantSectionsFork (U : Opens Z) :
    IsLimit (Fork.ofι (f := 𝟙 _)
      (g := φ.appLE _ _ (Opens.map_obj_le_of_comp_eq (congrArg Hom.base w) U))
      (q.c.app (op U)) ((Category.comp_id _).trans (c_app_comp_appLE_of_comp_eq w U).symm)) :=
  have h : (𝟙 X : X ⟶ X).appLE _ _ le_rfl = 𝟙 (X.presheaf.obj (op ((Opens.map q.base).obj U))) :=
    (Hom.appLE_eq_app _ _).trans ((id_c_app _ _).trans (X.presheaf.map_id _))
  by
    refine IsLimit.equivOfNatIsoOfIso (parallelPair.eqOfHomEq h rfl) _ _ ?_
      (isLimitSectionsForkOfIsColimitCofork hq U)
    exact Fork.ext (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)

end Sections

/-! ### Sections over the translates of a wandering open -/

section Wandering

variable {e : X ≃ₜ X} {V W : Opens X}

/-- An isomorphism `X ⟶ X` as an element of the group of automorphisms of `X`. -/
private noncomputable abbrev aut (φ : X ⟶ X) [IsIso φ] : Aut X := .of (asIso φ)

/-- The `k`-th power of `φ` carries the translate `φ⁻ᵏ V` into `V`. -/
private theorem translate_le_map_aut_zpow [IsIso φ] (he : ⇑φ.base = e) (k : ℤ) :
    e.opensTranslate V k ≤ (Opens.map (aut φ ^ k).asIso.hom.base).obj V := fun _ hx ↦
  Opens.mem_map.mpr ((aut φ).coe_base_zpow he k ▸ hx)

/-- The morphism `φ` carries the translate `φ⁻ᵏ V` into `φ⁻⁽ᵏ⁻¹⁾ V`. -/
private theorem translate_le_map_translate_sub_one (he : ⇑φ.base = e) (k : ℤ) :
    e.opensTranslate V k ≤ (Opens.map φ.base).obj (e.opensTranslate V (k - 1)) := by
  rw [TopCat.opensMap_obj_opensTranslate he, sub_add_cancel]

/-- Pulling back along `φ` a section over the union `W` of the translates of `V`, and restricting to
`φ⁻ᵏ V`, is restricting to `φ⁻⁽ᵏ⁻¹⁾ V` and pulling back along `φ`. -/
private theorem appLE_comp_map_translate (he : ⇑φ.base = e) {W : Opens X}
    (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) (k : ℤ) :
    φ.appLE W W (TopCat.opensMap_obj_eq_of_eq_iUnion he hW).ge ≫
        X.presheaf.map (homOfLE (Homeomorph.opensTranslate_le hW k)).op =
      X.presheaf.map (homOfLE (Homeomorph.opensTranslate_le hW (k - 1))).op ≫
        φ.appLE _ _ (translate_le_map_translate_sub_one he k) := by
  rw [Hom.appLE_map, Hom.map_appLE]

/-- For an automorphism `φ`, pullback along `φ` is an isomorphism from the sections over
`φ⁻⁽ᵏ⁻¹⁾ V` to those over its preimage `φ⁻ᵏ V`. -/
private theorem isIso_appLE_translate [IsIso φ] (he : ⇑φ.base = e) (k : ℤ) :
    IsIso (φ.appLE _ _ (translate_le_map_translate_sub_one (V := V) he k)) := by
  have hle := translate_le_map_translate_sub_one (V := V) he k
  have : IsIso (homOfLE hle) := homOfLE_isIso_of_eq hle
    (by rw [TopCat.opensMap_obj_opensTranslate he, sub_add_cancel])
  rw [Hom.appLE_def]
  infer_instance

/-- Transporting sections over `V` to `φ⁻⁽ᵏ⁻¹⁾ V` by `φᵏ⁻¹` and pulling back along `φ` is
transporting them to `φ⁻ᵏ V` by `φᵏ`. -/
private theorem appLE_aut_zpow_sub_one_comp_appLE [IsIso φ] (he : ⇑φ.base = e) (k : ℤ) :
    (aut φ ^ (k - 1)).asIso.hom.appLE V _ (translate_le_map_aut_zpow he (k - 1)) ≫
        φ.appLE _ _ (translate_le_map_translate_sub_one he k) =
      (aut φ ^ k).asIso.hom.appLE V _ (translate_le_map_aut_zpow he k) := by
  have hk : φ ≫ (aut φ ^ (k - 1)).asIso.hom = (aut φ ^ k).asIso.hom := by
    conv_rhs => rw [← sub_add_cancel k 1, zpow_add_one, Aut.mul_asIso, Iso.trans_hom]
    rw [asIso_hom]
  rw [Hom.appLE_comp_appLE]
  exact Hom.congr_appLE hk _ _

/-- Transporting sections over `V` to `φ⁰ V` and restricting them to `V` is the identity. -/
private theorem appLE_aut_zpow_zero_comp_map [IsIso φ] (he : ⇑φ.base = e) :
    (aut φ ^ (0 : ℤ)).asIso.hom.appLE V _ (translate_le_map_aut_zpow he 0) ≫
      X.presheaf.map (homOfLE Homeomorph.opensTranslate_zero.ge).op = 𝟙 _ := by
  have h : (aut φ ^ (0 : ℤ)).asIso.hom = 𝟙 X := by rw [zpow_zero, Aut.one_asIso, Iso.refl_hom]
  rw [Hom.appLE_map]
  refine (Hom.congr_appLE h _ le_rfl).trans ?_
  rw [Hom.id_appLE]
  exact X.presheaf.map_id _

/-! Below, sections are taken as elements of their images under a functor `F` to types for which
`𝒪_X` becomes a sheaf of types. This can be the forgetful functor of commutative rings, or the
functor `Hom(T, -)` for an object `T` of `C`. -/

variable (F : C ⥤ Type v)

/-- If `V` is a wandering open, then sections over its translates glue to a unique section over the
union `W` of the translates: distinct translates are disjoint, so there is no compatibility
condition. -/
private theorem existsUnique_map_translate_eq (hX : TopCat.Presheaf.IsSheaf (X.presheaf ⋙ F))
    (hV : IsWanderingOpen e V) (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V)
    (f : ∀ k : ℤ, F.obj (X.presheaf.obj (op (e.opensTranslate V k)))) :
    ∃! s : F.obj (X.presheaf.obj (op W)),
      ∀ k, F.map (X.presheaf.map (homOfLE (Homeomorph.opensTranslate_le hW k)).op) s = f k := by
  obtain rfl := Homeomorph.iSup_opensTranslate_eq hW
  obtain ⟨s, hs⟩ := hX.exists_isGluing_of_pairwise_disjoint
    (fun _ _ hij ↦ hV.disjoint_opensTranslate hij) f
  exact ⟨s, hs, fun t ht ↦ TopCat.Sheaf.eq_of_locally_eq ⟨X.presheaf ⋙ F, hX⟩ _ t s fun k ↦
    (ht k).trans (hs k).symm⟩

/-- `appLE_aut_zpow_sub_one_comp_appLE` on sections. -/
private theorem map_appLE_map_appLE_aut_zpow [IsIso φ] (he : ⇑φ.base = e) (k : ℤ)
    (r : F.obj (X.presheaf.obj (op V))) :
    F.map (φ.appLE _ _ (translate_le_map_translate_sub_one he k))
        (F.map ((aut φ ^ (k - 1)).asIso.hom.appLE V _ (translate_le_map_aut_zpow he (k - 1))) r) =
      F.map ((aut φ ^ k).asIso.hom.appLE V _ (translate_le_map_aut_zpow he k)) r := by
  have h := congrArg F.map (appLE_aut_zpow_sub_one_comp_appLE (V := V) he k)
  simp only [F.map_comp] at h
  simpa only [comp_apply] using congr($h r)

/-- `appLE_aut_zpow_zero_comp_map` on sections. -/
private theorem map_map_appLE_aut_zpow_zero [IsIso φ] (he : ⇑φ.base = e)
    (r : F.obj (X.presheaf.obj (op V))) :
    F.map (X.presheaf.map (homOfLE Homeomorph.opensTranslate_zero.ge).op)
      (F.map ((aut φ ^ (0 : ℤ)).asIso.hom.appLE V _ (translate_le_map_aut_zpow he 0)) r) = r := by
  have h := congrArg F.map (appLE_aut_zpow_zero_comp_map (V := V) he)
  simp only [F.map_comp, F.map_id] at h
  simpa only [comp_apply, id_apply] using congr($h r)

/-- `appLE_comp_map_translate` on sections. -/
private theorem map_translate_map_appLE (he : ⇑φ.base = e)
    (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) (k : ℤ)
    (s : F.obj (X.presheaf.obj (op W))) :
    F.map (X.presheaf.map (homOfLE (Homeomorph.opensTranslate_le hW k)).op)
        (F.map (φ.appLE W W (TopCat.opensMap_obj_eq_of_eq_iUnion he hW).ge) s) =
      F.map (φ.appLE _ _ (translate_le_map_translate_sub_one he k))
        (F.map (X.presheaf.map (homOfLE (Homeomorph.opensTranslate_le hW (k - 1))).op) s) := by
  have h := congrArg F.map (appLE_comp_map_translate he hW k)
  simp only [F.map_comp] at h
  simpa only [comp_apply] using congr($h s)

/-- Let `φ` act on two families of sections over the union `W` of the translates of `V` through the
same permutation `G` of the index type. If the families agree on `V`, then they agree on every
translate of `V`. -/
private theorem map_translate_eq_of_appLE_eq_apply [IsIso φ] (he : ⇑φ.base = e)
    (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) (hVW : V ≤ W) {M : Type*} (G : M ≃ M)
    {s t : M → F.obj (X.presheaf.obj (op W))}
    (hs : ∀ m, F.map (φ.appLE W W (TopCat.opensMap_obj_eq_of_eq_iUnion he hW).ge) (s m) = s (G m))
    (ht : ∀ m, F.map (φ.appLE W W (TopCat.opensMap_obj_eq_of_eq_iUnion he hW).ge) (t m) = t (G m))
    (h : ∀ m, F.map (X.presheaf.map (homOfLE hVW).op) (s m) =
      F.map (X.presheaf.map (homOfLE hVW).op) (t m)) (k : ℤ) :
    ∀ m, F.map (X.presheaf.map (homOfLE (Homeomorph.opensTranslate_le hW k)).op) (s m) =
      F.map (X.presheaf.map (homOfLE (Homeomorph.opensTranslate_le hW k)).op) (t m) := by
  -- the families agree on `φ⁻ᵏ V` exactly when they agree on `φ⁻⁽ᵏ⁻¹⁾ V`
  have hstep (k : ℤ) :
      (∀ m, F.map (X.presheaf.map (homOfLE (Homeomorph.opensTranslate_le hW k)).op) (s m) =
          F.map (X.presheaf.map (homOfLE (Homeomorph.opensTranslate_le hW k)).op) (t m)) ↔
        ∀ m, F.map (X.presheaf.map (homOfLE (Homeomorph.opensTranslate_le hW (k - 1))).op) (s m) =
          F.map (X.presheaf.map (homOfLE (Homeomorph.opensTranslate_le hW (k - 1))).op) (t m) := by
    have := isIso_appLE_translate (V := V) he k
    have hinj := ((isIso_iff_bijective (F.map (φ.appLE _ _
      (translate_le_map_translate_sub_one (V := V) he k)))).mp inferInstance).injective
    rw [← G.forall_congr_right]
    refine forall_congr' fun m ↦ ?_
    rw [← hs, ← ht, map_translate_map_appLE F he hW, map_translate_map_appLE F he hW,
      hinj.eq_iff]
  induction k using Int.induction_on with
  | zero =>
    have h0 : e.opensTranslate V 0 ≤ V := Homeomorph.opensTranslate_zero.le
    intro m
    refine ((X.presheaf ⋙ F).map_map_apply (homOfLE hVW).op (homOfLE h0).op _ (s m)).symm.trans ?_
    refine Eq.trans ?_ ((X.presheaf ⋙ F).map_map_apply (homOfLE hVW).op (homOfLE h0).op _ (t m))
    exact congrArg (F.map (X.presheaf.map (homOfLE h0).op)) (h m)
  | succ k ih => exact (hstep _).mpr (by rwa [add_sub_cancel_right])
  | pred k ih => exact (hstep _).mp ih

/-- **Equivariant families extend uniquely from a wandering open.** Let `φ` be an automorphism of a
presheafed space `X`, let `V` be a wandering open and let `W` be the union of its translates by the
integer powers of `φ`. Let `G` be a permutation of a type `M`. Then every family `g` of sections
over `V` indexed by `M` is the restriction of a unique family `s` of sections over `W` with
`φ (s m) = s (G m)`: on `φ⁻ᵏ V` the section `s m` is the pullback of `g (G⁻ᵏ m)` along `φᵏ`.

Sections are taken as elements of their images under a functor `F` to types for which `𝒪_X` becomes
a sheaf of types, for instance the forgetful functor of commutative rings, or `Hom(T, -)`, if `𝒪_X`
is a sheaf. For `M` a point this is `existsUnique_appLE_eq_and_map_eq_of_isWanderingOpen`. -/
theorem existsUnique_appLE_eq_apply_and_map_eq_of_isWanderingOpen [IsIso φ]
    (hX : TopCat.Presheaf.IsSheaf (X.presheaf ⋙ F)) (he : ⇑φ.base = e) (hV : IsWanderingOpen e V)
    (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) (hVW : V ≤ W) {M : Type*} (G : M ≃ M)
    (g : M → F.obj (X.presheaf.obj (op V))) :
    ∃! s : M → F.obj (X.presheaf.obj (op W)),
      (∀ m, F.map (φ.appLE W W (TopCat.opensMap_obj_eq_of_eq_iUnion he hW).ge) (s m) =
        s (G m)) ∧
      ∀ m, F.map (X.presheaf.map (homOfLE hVW).op) (s m) = g m := by
  have hglue := existsUnique_map_translate_eq F hX hV hW
  choose s hs using fun m ↦ (hglue fun k ↦ F.map ((aut φ ^ k).asIso.hom.appLE V _
    (translate_le_map_aut_zpow he k)) (g ((G ^ (-k)) m))).exists
  have hφs (m : M) :
      F.map (φ.appLE W W (TopCat.opensMap_obj_eq_of_eq_iUnion he hW).ge) (s m) = s (G m) := by
    have hG (k : ℤ) : (G ^ (-(k - 1))) m = (G ^ (-k)) (G m) := by
      rw [← Equiv.Perm.mul_apply, ← zpow_add_one]
      congr 2
      omega
    refine (hglue _).unique (fun k ↦ ?_) (hs (G m))
    rw [map_translate_map_appLE F he hW, hs, map_appLE_map_appLE_aut_zpow F he, hG]
  have hsg (m : M) : F.map (X.presheaf.map (homOfLE hVW).op) (s m) = g m := by
    refine ((X.presheaf ⋙ F).map_map_apply (homOfLE (Homeomorph.opensTranslate_le hW 0)).op
      (homOfLE Homeomorph.opensTranslate_zero.ge).op _ (s m)).symm.trans ?_
    refine (congrArg (F.map (X.presheaf.map (homOfLE Homeomorph.opensTranslate_zero.ge).op))
      (hs m 0)).trans ?_
    rw [map_map_appLE_aut_zpow_zero F he]
    simp
  refine ⟨s, ⟨hφs, hsg⟩, fun t ⟨hφt, htg⟩ ↦ funext fun m ↦
    (hglue _).unique (fun k ↦ ?_) fun _ ↦ rfl⟩
  exact map_translate_eq_of_appLE_eq_apply F he hW hVW G hφt hφs
    (fun m ↦ (htg m).trans (hsg m).symm) k m

/-- **Invariant sections on the translates of a wandering open.** Let `φ` be an automorphism of a
presheafed space `X`, let `V` be a wandering open and let `W` be the union of its translates by the
integer powers of `φ`. Then every section over `V` extends uniquely to a section `s` over `W` with
`φ s = s`. Sections are taken as in `existsUnique_appLE_eq_apply_and_map_eq_of_isWanderingOpen`. -/
theorem existsUnique_appLE_eq_and_map_eq_of_isWanderingOpen [IsIso φ]
    (hX : TopCat.Presheaf.IsSheaf (X.presheaf ⋙ F)) (he : ⇑φ.base = e) (hV : IsWanderingOpen e V)
    (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) (hVW : V ≤ W)
    (r : F.obj (X.presheaf.obj (op V))) :
    ∃! s, F.map (φ.appLE W W (TopCat.opensMap_obj_eq_of_eq_iUnion he hW).ge) s = s ∧
      F.map (X.presheaf.map (homOfLE hVW).op) s = r := by
  obtain ⟨s, ⟨hs, hsr⟩, huniq⟩ := existsUnique_appLE_eq_apply_and_map_eq_of_isWanderingOpen F hX he
    hV hW hVW (.refl Unit) fun _ ↦ r
  exact ⟨s (), ⟨hs (), hsr ()⟩, fun t ht ↦
    congrFun (huniq (fun _ ↦ t) ⟨fun _ ↦ ht.1, fun _ ↦ ht.2⟩) ()⟩

/-- **Gluing along the translates of a wandering open.** Let `V` be a wandering open for a
homeomorphism `e`, let `W` be the union of its translates by the integer powers of `e`, and let
`f k` be a section over `W` for every integer `k`. Then there is a unique section over `W` that
agrees with `f k` on the opens contained in `e⁻ᵏ V`, for every `k`. Sections are taken as in
`existsUnique_appLE_eq_apply_and_map_eq_of_isWanderingOpen`: they are elements of their images under
a functor `F` to types for which `𝒪_X` becomes a sheaf of types. -/
theorem existsUnique_map_eq_of_isWanderingOpen (hX : TopCat.Presheaf.IsSheaf (X.presheaf ⋙ F))
    (hV : IsWanderingOpen e V) (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V)
    (f : ℤ → F.obj (X.presheaf.obj (op W))) :
    ∃! s, ∀ (k : ℤ) ⦃V' : Opens X⦄ (hV' : V' ≤ W), (V' : Set X) ⊆ ⇑(e ^ k) ⁻¹' V →
      F.map (X.presheaf.map (homOfLE hV').op) s =
        F.map (X.presheaf.map (homOfLE hV').op) (f k) := by
  obtain ⟨s, hs, huniq⟩ := existsUnique_map_translate_eq F hX hV hW
    fun k ↦ F.map (X.presheaf.map (homOfLE (Homeomorph.opensTranslate_le hW k)).op) (f k)
  refine ⟨s, fun k V' hV' hk ↦ ?_, fun t ht ↦ huniq t fun k ↦ ht k _ subset_rfl⟩
  have h : V' ≤ e.opensTranslate V k := hk
  refine ((X.presheaf ⋙ F).map_map_apply (homOfLE (Homeomorph.opensTranslate_le hW k)).op
    (homOfLE h).op _ s).symm.trans ?_
  refine Eq.trans ?_ ((X.presheaf ⋙ F).map_map_apply
    (homOfLE (Homeomorph.opensTranslate_le hW k)).op (homOfLE h).op _ (f k))
  exact congrArg (F.map (X.presheaf.map (homOfLE h).op)) (hs k)

/-- **Pullback of sections glued along the translates of an open.** Let `φ` be an endomorphism of
`X` that is a homeomorphism `e` on points. Let `s` and `t` be sections over the union `W` of the
translates of an open `V` that agree with `f k` and `g k` on `e⁻ᵏ V`, for every integer `k`. If
`φ (f k) = g (k + 1)` for every `k`, then `φ s = t`. For a wandering open `V`, such sections exist
by `existsUnique_map_eq_of_isWanderingOpen`. As there, sections are elements of their images under a
functor `F` to types for which `𝒪_X` becomes a sheaf of types. -/
theorem appLE_eq_of_forall_map_eq (hX : TopCat.Presheaf.IsSheaf (X.presheaf ⋙ F))
    (he : ⇑φ.base = e) (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V)
    {f g : ℤ → F.obj (X.presheaf.obj (op W))}
    {s t : F.obj (X.presheaf.obj (op W))}
    (hs : ∀ (k : ℤ) ⦃V' : Opens X⦄ (hV' : V' ≤ W), (V' : Set X) ⊆ ⇑(e ^ k) ⁻¹' V →
      F.map (X.presheaf.map (homOfLE hV').op) s = F.map (X.presheaf.map (homOfLE hV').op) (f k))
    (ht : ∀ (k : ℤ) ⦃V' : Opens X⦄ (hV' : V' ≤ W), (V' : Set X) ⊆ ⇑(e ^ k) ⁻¹' V →
      F.map (X.presheaf.map (homOfLE hV').op) t = F.map (X.presheaf.map (homOfLE hV').op) (g k))
    (hfg : ∀ k, F.map (φ.appLE W W (TopCat.opensMap_obj_eq_of_eq_iUnion he hW).ge) (f k) =
      g (k + 1)) :
    F.map (φ.appLE W W (TopCat.opensMap_obj_eq_of_eq_iUnion he hW).ge) s = t := by
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨X.presheaf ⋙ F, hX⟩ (e.opensTranslate V) W
    (fun k ↦ homOfLE (Homeomorph.opensTranslate_le hW k))
    (Homeomorph.iSup_opensTranslate_eq hW).ge _ _ fun k ↦ ?_
  refine (map_translate_map_appLE F he hW k s).trans ?_
  rw [hs _ _ subset_rfl, ← map_translate_map_appLE F he hW, hfg, sub_add_cancel]
  exact (ht _ _ subset_rfl).symm

/-- The sections over a wandering open `V` are the equalizer of the identity and `φ` on the sections
over the union `W` of its translates, by a map `s` which is a section of the restriction to `V`. -/
private theorem exists_isLimit_fork_comp_map_eq_id [IsIso φ] (hX : X.presheaf.IsSheaf)
    (he : ⇑φ.base = e) (hV : IsWanderingOpen e V)
    (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) (hVW : V ≤ W) :
    ∃ (s : X.presheaf.obj (op V) ⟶ X.presheaf.obj (op W))
      (hs : s ≫ 𝟙 _ = s ≫ φ.appLE W W (TopCat.opensMap_obj_eq_of_eq_iUnion he hW).ge),
      Nonempty (IsLimit (Fork.ofι s hs)) ∧ s ≫ X.presheaf.map (homOfLE hVW).op = 𝟙 _ := by
  -- morphisms `T ⟶ -` are the elements of the values of the functor `Hom(T, -)`, by definition
  have hinv (T : C) (r : T ⟶ X.presheaf.obj (op V)) : ∃! s : T ⟶ X.presheaf.obj (op W),
      s ≫ φ.appLE W W (TopCat.opensMap_obj_eq_of_eq_iUnion he hW).ge = s ∧
        s ≫ X.presheaf.map (homOfLE hVW).op = r :=
    existsUnique_appLE_eq_and_map_eq_of_isWanderingOpen (coyoneda.obj (op T))
      ((isSheaf_iff_isSheaf_of_type _ _).mpr (hX T)) he hV hW hVW r
  obtain ⟨s, hs, hs1⟩ := (hinv _ (𝟙 _)).exists
  have : Mono s := mono_of_mono_fac hs1
  refine ⟨s, (Category.comp_id s).trans hs.symm, ⟨Fork.IsLimit.mk' _ fun t ↦ ?_⟩, hs1⟩
  have ht : (t.ι ≫ X.presheaf.map (homOfLE hVW).op) ≫ s = t.ι :=
    (hinv _ _).unique ⟨by rw [Category.assoc, hs], by rw [Category.assoc, hs1, Category.comp_id]⟩
      ⟨t.condition.symm.trans (Category.comp_id _), rfl⟩
  exact ⟨_, ht, fun hm ↦ (cancel_mono s).mp (hm.trans ht.symm)⟩

/-! ### Charts on wandering opens -/

variable [HasEqualizers C] {w : 𝟙 X ≫ q = φ ≫ q} (hq : IsColimit (Cofork.ofπ q w))

include hq

/-- **Sections over the image of a wandering open.** Let `q : X ⟶ Z` be the quotient of `X` by an
automorphism `φ`, with `𝒪_X` a sheaf. If `V` is a wandering open, disjoint from its translates by
the nontrivial powers of `φ`, then restriction identifies the sections of `𝒪_Z` over the image of
`V` with the sections of `𝒪_X` over `V`. -/
theorem isIso_appLE_of_isWanderingOpen [IsIso φ] (hX : X.presheaf.IsSheaf)
    (he : ⇑φ.base = e) (hV : IsWanderingOpen e V) {U : Opens Z} (hVU : V ≤ (Opens.map q.base).obj U)
    (hU : (U : Set Z) ⊆ q.base '' V) : IsIso (q.appLE U V hVU) := by
  have hW : ((Opens.map q.base).obj U : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V :=
    TopCat.preimage_eq_iUnion_preimage_zpow_of_isColimit_cyclicQuotient
      (isColimitCoforkMapOfIsColimit (forget C) w hq) he hVU hU
  -- the sections over `U` and those over `V` are both the invariant sections over `q⁻¹ U`
  obtain ⟨s, hs, ⟨hlim⟩, hs1⟩ := exists_isLimit_fork_comp_map_eq_id hX he hV hW hVU
  let i : X.presheaf.obj (op V) ≅ Z.presheaf.obj (op U) :=
    hlim.conePointUniqueUpToIso (isLimitInvariantSectionsFork hq U)
  have hi : i.hom ≫ q.c.app (op U) = s := hlim.conePointUniqueUpToIso_hom_comp _ .zero
  refine isIso_of_hom_comp_eq_id i.hom ?_
  rw [Hom.appLE_def, reassoc_of% hi, hs1]

/-- A wandering open embeds as an open subspace of the quotient. -/
private theorem isOpenEmbedding_ofRestrict_comp_base (he : ⇑φ.base = e) (hV : IsWanderingOpen e V) :
    IsOpenEmbedding (X.ofRestrict V.isOpenEmbedding ≫ q).base :=
  have hb := isColimitCoforkMapOfIsColimit (forget C) w hq
  have ho := TopCat.isOpenQuotientMap_of_isColimit_cyclicQuotient hb he
  ho.isOpenMap.isOpenEmbedding_domRestrict ho.continuous.continuousOn V.isOpen
    (e.injOn_of_disjoint_preimage_zpow
      (fun _ _ ↦ (TopCat.apply_eq_apply_iff_of_isColimit_cyclicQuotient hb he).mp)
      (e.isWanderingOpen_iff_forall_disjoint_preimage_zpow.mp hV).2)

/-- **Wandering opens are charts of the quotient.** Let `q : X ⟶ Z` be the quotient of `X` by an
automorphism `φ`, with `𝒪_X` a sheaf. If `V` is a wandering open, then `V ⟶ X ⟶ Z` is an open
immersion. -/
theorem isOpenImmersion_ofRestrict_comp_of_isWanderingOpen [IsIso φ]
    (hX : X.presheaf.IsSheaf) (he : ⇑φ.base = e) (hV : IsWanderingOpen e V) :
    IsOpenImmersion (X.ofRestrict V.isOpenEmbedding ≫ q) where
  base_open := isOpenEmbedding_ofRestrict_comp_base hq he hV
  c_iso W := by
    -- the open `V'` of `X` over which the sections of the restriction of `X` to `V` are computed
    let U : Opens Z := (isOpenEmbedding_ofRestrict_comp_base hq he hV).functor.obj W
    let V' : Opens X := V.isOpenEmbedding.functor.obj
      ((Opens.map V.inclusion').obj ((Opens.map q.base).obj U))
    have hV'V : V' ≤ V := by
      rintro _ ⟨x, -, rfl⟩
      exact x.property
    have hVU : V' ≤ (Opens.map q.base).obj U := by
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    have := isIso_appLE_of_isWanderingOpen hq hX he (hV.mono V'.isOpen hV'V) hVU (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x.val, ⟨x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩)
    rw [Hom.appLE_def] at this
    rw [comp_c_app, ofRestrict_c_app]
    -- morphisms of opens are unique, so the two restrictions to `V'` agree
    exact this

end Wandering

/-! ### Eigenunits over the translates of a wandering open -/

section RingedSpace

variable {X : PresheafedSpace.{v, v + 1, v} CommRingCat.{v}} {φ : X ⟶ X} {e : X ≃ₜ X}
  {V W : Opens X}

/-- **Eigenunits over the translates of a wandering open.** Let `φ` be an endomorphism of a ringed
space `X` that is a homeomorphism `e` on points, for instance an automorphism. Let `V` be a
wandering open and `W` the union of its translates by the integer powers of `φ`, and let `a` be a
unit of `𝒪_X(W)` with `φ a = a`. Then there is a unit `u` of `𝒪_X(W)` with `φ u = a * u` that
restricts to `1` on `V`. If `φ` is an automorphism, these properties force `u` to be `a⁻ᵏ` on the
translate `φ⁻ᵏ V`.

If `q : X ⟶ Z` is a quotient by `φ`, then `W` is the preimage of the image `U` of `V`, by
`Homeomorph.preimage_eq_iUnion_preimage_zpow`, and `a` can be the pullback of a function on `U`. -/
theorem exists_isUnit_appLE_eq_mul_of_isWanderingOpen (hX : X.presheaf.IsSheaf)
    (he : ⇑φ.base = e) (hV : IsWanderingOpen e V) (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V)
    (hVW : V ≤ W) {a : X.presheaf.obj (op W)} (ha : IsUnit a)
    (hφa : φ.appLE W W (TopCat.opensMap_obj_eq_of_eq_iUnion he hW).ge a = a) :
    ∃ u : X.presheaf.obj (op W), IsUnit u ∧
      φ.appLE W W (TopCat.opensMap_obj_eq_of_eq_iUnion he hW).ge u = a * u ∧
      X.presheaf.map (homOfLE hVW).op u = 1 := by
  have hφW := (TopCat.opensMap_obj_eq_of_eq_iUnion he hW).ge
  obtain ⟨a, rfl⟩ := ha
  -- the forgetful functor to types sends a ring homomorphism to its underlying function
  let F := CategoryTheory.forget CommRingCat.{v}
  have hF : TopCat.Presheaf.IsSheaf (X.presheaf ⋙ F) :=
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp' F _).mp hX
  have hglue (f : ℤ → X.presheaf.obj (op W)) : ∃! s : X.presheaf.obj (op W),
      ∀ (k : ℤ) ⦃V' : Opens X⦄ (hV' : V' ≤ W), (V' : Set X) ⊆ ⇑(e ^ k) ⁻¹' V →
        X.presheaf.map (homOfLE hV').op s = X.presheaf.map (homOfLE hV').op (f k) :=
    existsUnique_map_eq_of_isWanderingOpen F hF hV hW f
  -- `φ` fixes all the powers of `a`
  have hφa' (m : ℤ) : φ.appLE W W hφW ↑(a ^ m) = ↑(a ^ m) := by
    let Φ := (φ.appLE W W hφW).hom
    have : Units.map Φ.toMonoidHom a = a := Units.ext hφa
    simpa [-map_zpow] using congrArg Units.val ((map_zpow (Units.map Φ.toMonoidHom) a m).trans
      (congrArg (· ^ m) this))
  obtain ⟨u, hu⟩ := (hglue fun k ↦ ↑(a ^ (-k))).exists
  obtain ⟨v, hv⟩ := (hglue fun k ↦ ↑(a ^ k)).exists
  have huv : u * v = 1 := (hglue fun _ ↦ 1).unique (fun k V' hV' hk ↦ by
    rw [map_mul, hu k hV' hk, hv k hV' hk, ← map_mul, ← Units.val_mul, ← zpow_add, neg_add_cancel,
      zpow_zero, Units.val_one]) fun _ _ _ _ ↦ rfl
  refine ⟨u, .of_mul_eq_one _ huv, ?_, ?_⟩
  · -- `φ` carries `a⁻ᵏ` on `φ⁻ᵏ V` to `a⁻ᵏ = a * a⁻⁽ᵏ⁺¹⁾` on `φ⁻⁽ᵏ⁺¹⁾ V`
    refine appLE_eq_of_forall_map_eq F hF he hW (g := fun k ↦ a * ↑(a ^ (-k))) hu
      (fun k V' hV' hk ↦ ?_) fun k ↦ (hφa' _).trans ?_
    · let ρ := (X.presheaf.map (homOfLE hV').op).hom
      exact (map_mul ρ _ _).trans ((congrArg (ρ a * ·) (hu k hV' hk)).trans (map_mul ρ _ _).symm)
    · rw [← Units.val_mul, ← zpow_one_add]
      congr! 2
      omega
  · -- on `V = φ⁰ V` the glued section is `a⁰ = 1`
    rw [hu 0 hVW (by simp), neg_zero, zpow_zero, Units.val_one, map_one]

end RingedSpace

end AlgebraicGeometry.PresheafedSpace
