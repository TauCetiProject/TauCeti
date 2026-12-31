/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import TauCeti.Dynamics.WanderingSet
public import TauCeti.Geometry.RingedSpace.PresheafedSpace.HasColimits

import TauCeti.CategoryTheory.Aut.Basic
import TauCeti.CategoryTheory.Sites.IsSheafForTrans
import TauCeti.CategoryTheory.Thin
import TauCeti.Topology.Category.TopCat.CyclicQuotient
import TauCeti.Topology.Maps.IsOpenMap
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
* Three results concern only `X` and `φ`, and need neither a quotient nor equalizers in `C`. Let `W`
  be the union of the translates of a wandering open `V`; it is `q⁻¹ (q V)` if there is a quotient.
  Every section over `V` extends uniquely to a `φ`-invariant one over `W`. For sheaves of rings,
  a family of functions on `V` indexed by a type with a permutation `F` extends uniquely to a family
  `s` on `W` with `φ (s m) = s (F m)`. For sheaves of rings, where `φ` need only be a homeomorphism
  on points, every `φ`-invariant invertible function `a` on `W`, for instance the pullback of one on
  `q V`, is an eigenvalue: there is an invertible function `u` on `W` with `φ u = a * u`.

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
  families of functions over a wandering open extend uniquely to families over the union of its
  translates on which `φ` acts through a given permutation of the index type.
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
    IsLimit (Fork.ofι (f := 𝟙 _) (g := φ.appLE _ _ (map_base_obj_le_of_comp_eq w U))
      (q.c.app (op U)) ((Category.comp_id _).trans (c_app_comp_appLE_of_comp_eq w U).symm)) :=
  have h : (𝟙 X : X ⟶ X).appLE _ _ le_rfl = 𝟙 (X.presheaf.obj (op ((Opens.map q.base).obj U))) :=
    (Hom.appLE_eq_app _ _).trans ((id_c_app _ _).trans (X.presheaf.map_id _))
  by
    refine IsLimit.equivOfNatIsoOfIso (parallelPair.eqOfHomEq h rfl) _ _ ?_
      (isLimitSectionsForkOfIsColimitCofork hq U)
    exact Fork.ext (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)

end Sections

/-! ### Charts on wandering opens -/

section Wandering

variable {e : X ≃ₜ X} {V : Opens X}

/-- An isomorphism `X ⟶ X` as an element of the group of automorphisms of `X`. -/
private noncomputable abbrev aut (φ : X ⟶ X) [IsIso φ] : Aut X := .of (asIso φ)

/-- The translate `φ⁻ᵏ V` of an open `V`, where `e` is the homeomorphism underlying `φ`. -/
private abbrev translate (e : X ≃ₜ X) (V : Opens X) (k : ℤ) : Opens X :=
  ⟨⇑(e ^ k) ⁻¹' V, V.isOpen.preimage (e ^ k).continuous⟩

private theorem disjoint_translate (hV : IsWanderingOpen e V) {i j : ℤ}
    (hij : i ≠ j) : translate e V i ⊓ translate e V j = ⊥ := by
  have h : Disjoint (⇑(e ^ i) ⁻¹' (V : Set X)) (⇑(e ^ j) ⁻¹' (V : Set X)) := by
    simpa [Function.onFun, zpow_neg, ← Homeomorph.inv_def, Homeomorph.image_symm] using
      (e.isWanderingOpen_iff_pairwise_disjoint_zpow.mp hV).2 (neg_injective.ne hij)
  exact Opens.ext (Set.disjoint_iff_inter_eq_empty.mp h)

/-- The `k`-th power of `φ` carries the translate `φ⁻ᵏ V` into `V`. -/
private theorem translate_le_map_aut_zpow [IsIso φ] (he : ⇑φ.base = e) (k : ℤ) :
    translate e V k ≤ (Opens.map (aut φ ^ k).asIso.hom.base).obj V := fun _ hx ↦
  Opens.mem_map.mpr ((aut φ).coe_base_zpow he k ▸ hx)

/-- The morphism `φ` carries the translate `φ⁻ᵏ V` into `φ⁻⁽ᵏ⁻¹⁾ V`. -/
private theorem translate_le_map_translate_sub_one (he : ⇑φ.base = e) (k : ℤ) :
    translate e V k ≤ (Opens.map φ.base).obj (translate e V (k - 1)) := fun x hx ↦ by
  have h : (e ^ (k - 1)) (φ.base x) ∈ V := by
    rw [he, ← Homeomorph.mul_apply, ← zpow_add_one, sub_add_cancel]
    exact hx
  exact h

/-- Restriction to the translates of `V` transports sections over `V` by the powers of `φ`: this
family of maps is compatible, as the translates are disjoint. -/
private theorem appLE_aut_zpow_comp_map_eq [IsIso φ] (hX : X.presheaf.IsSheaf) (he : ⇑φ.base = e)
    (hV : IsWanderingOpen e V) ⦃W : Opens X⦄ ⦃i j : ℤ⦄ (a : W ⟶ translate e V i)
    (b : W ⟶ translate e V j) :
    (aut φ ^ i).asIso.hom.appLE V _ (translate_le_map_aut_zpow he i) ≫ X.presheaf.map a.op =
      (aut φ ^ j).asIso.hom.appLE V _ (translate_le_map_aut_zpow he j) ≫ X.presheaf.map b.op := by
  rcases eq_or_ne i j with rfl | hij
  · rw [Subsingleton.elim a b]
  · exact (TopCat.Sheaf.isTerminalOfEqEmpty ⟨_, hX⟩
      (le_bot_iff.mp ((le_inf a.le b.le).trans (disjoint_translate hV hij).le))).hom_ext _ _

/-- The translates of `V` lie in their union `W`. -/
private theorem translate_le {W : Opens X} (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) (k : ℤ) :
    translate e V k ≤ W :=
  (Set.subset_iUnion (fun k : ℤ ↦ ⇑(e ^ k) ⁻¹' (V : Set X)) k).trans hW.ge

/-- The translates of `V` cover their union `W`. -/
private theorem ofArrows_translate_mem {W : Opens X}
    (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) :
    Sieve.ofArrows _ (fun k ↦ homOfLE (translate_le hW k)) ∈ Opens.grothendieckTopology _ W :=
  (TauCeti.TopologicalSpace.Opens.ofArrows_mem_grothendieckTopology_iff _).mpr fun _ hx ↦
    Set.mem_iUnion.mp (hW.le hx)

/-- Pulling back along `φ` a section over the union `W` of the translates of `V`, and restricting to
`φ⁻ᵏ V`, is restricting to `φ⁻⁽ᵏ⁻¹⁾ V` and pulling back along `φ`. -/
private theorem appLE_comp_map_translate (he : ⇑φ.base = e) {W : Opens X}
    (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) (hφW : W ≤ (Opens.map φ.base).obj W) (k : ℤ) :
    φ.appLE W W hφW ≫ X.presheaf.map (homOfLE (translate_le hW k)).op =
      X.presheaf.map (homOfLE (translate_le hW (k - 1))).op ≫
        φ.appLE _ _ (translate_le_map_translate_sub_one he k) := by
  rw [Hom.appLE_map, Hom.map_appLE]

/-- For an automorphism `φ`, pullback along `φ` is an isomorphism from the sections over
`φ⁻⁽ᵏ⁻¹⁾ V` to those over its preimage `φ⁻ᵏ V`. -/
private theorem isIso_appLE_translate [IsIso φ] (he : ⇑φ.base = e) (k : ℤ) :
    IsIso (φ.appLE _ _ (translate_le_map_translate_sub_one (V := V) he k)) := by
  have hle := translate_le_map_translate_sub_one (V := V) he k
  have h : (Opens.map φ.base).obj (translate e V (k - 1)) ≤ translate e V k := fun x hx ↦ by
    have hx : (e ^ (k - 1)) (φ.base x) ∈ V := hx
    rw [he, ← Homeomorph.mul_apply, ← zpow_add_one, sub_add_cancel] at hx
    exact hx
  have : IsIso (homOfLE hle) := ⟨homOfLE h, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rw [Hom.appLE_def]
  infer_instance

/-- Let `φ` act on two families of sections over the union `W` of the translates of `V` through the
same permutation `G` of the index type. If the families agree on `V`, then they agree on every
translate of `V`. Sections are taken as elements of their images under a functor to types. -/
private theorem map_translate_eq_of_appLE_eq_apply [IsIso φ] (F : C ⥤ Type v) (he : ⇑φ.base = e)
    {W : Opens X} (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) (hVW : V ≤ W)
    (hφW : W ≤ (Opens.map φ.base).obj W) {M : Type*} (G : M ≃ M)
    {s t : M → F.obj (X.presheaf.obj (op W))}
    (hs : ∀ m, F.map (φ.appLE W W hφW) (s m) = s (G m))
    (ht : ∀ m, F.map (φ.appLE W W hφW) (t m) = t (G m))
    (h : ∀ m, F.map (X.presheaf.map (homOfLE hVW).op) (s m) =
      F.map (X.presheaf.map (homOfLE hVW).op) (t m)) (k : ℤ) :
    ∀ m, F.map (X.presheaf.map (homOfLE (translate_le hW k)).op) (s m) =
      F.map (X.presheaf.map (homOfLE (translate_le hW k)).op) (t m) := by
  -- the families agree on `φ⁻ᵏ V` exactly when they agree on `φ⁻⁽ᵏ⁻¹⁾ V`
  have hstep (k : ℤ) :
      (∀ m, F.map (X.presheaf.map (homOfLE (translate_le hW k)).op) (s m) =
          F.map (X.presheaf.map (homOfLE (translate_le hW k)).op) (t m)) ↔
        ∀ m, F.map (X.presheaf.map (homOfLE (translate_le hW (k - 1))).op) (s m) =
          F.map (X.presheaf.map (homOfLE (translate_le hW (k - 1))).op) (t m) := by
    have := isIso_appLE_translate (V := V) he k
    have hinj := ((isIso_iff_bijective (F.map (φ.appLE _ _
      (translate_le_map_translate_sub_one (V := V) he k)))).mp inferInstance).injective
    rw [← G.forall_congr_right]
    refine forall_congr' fun m ↦ ?_
    rw [← hs, ← ht, ← comp_apply, ← comp_apply, ← F.map_comp, appLE_comp_map_translate he hW hφW k,
      F.map_comp, comp_apply, comp_apply, hinj.eq_iff]
  induction k using Int.induction_on with
  | zero =>
    have h0 : translate e V 0 ≤ V := fun x hx ↦ by simpa using hx
    intro m
    rw [← X.presheaf.map_comp_map_eq (homOfLE hVW).op (homOfLE h0).op, F.map_comp, comp_apply,
      comp_apply, h]
  | succ k ih => exact (hstep _).mpr (by rwa [add_sub_cancel_right])
  | pred k ih => exact (hstep _).mp ih

/-- An invariant section over the union `W` of the translates of `V` is determined by its
restriction to `V`. -/
private theorem hom_ext_of_comp_appLE_eq [IsIso φ] (hX : X.presheaf.IsSheaf) (he : ⇑φ.base = e)
    {W : Opens X} (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) (hVW : V ≤ W)
    (hφW : W ≤ (Opens.map φ.base).obj W) {T : C} {s t : T ⟶ X.presheaf.obj (op W)}
    (hs : s ≫ φ.appLE W W hφW = s) (ht : t ≫ φ.appLE W W hφW = t)
    (h : s ≫ X.presheaf.map (homOfLE hVW).op = t ≫ X.presheaf.map (homOfLE hVW).op) : s = t := by
  -- morphisms `T ⟶ -` are the elements of the values of the functor `Hom(T, -)`, by definition
  exact hX.hom_ext_ofArrows _ (ofArrows_translate_mem hW) fun k ↦
    map_translate_eq_of_appLE_eq_apply (coyoneda.obj (op T)) he hW hVW hφW (.refl Unit)
      (s := fun _ ↦ s) (t := fun _ ↦ t) (fun _ ↦ hs) (fun _ ↦ ht) (fun _ ↦ h) k ⟨⟩

/-- Every section over a wandering open `V` extends to an invariant section over the union `W` of
its translates: its transports to the translates of `V` glue. -/
private theorem exists_comp_appLE_eq_and_comp_map_eq_id [IsIso φ] (hX : X.presheaf.IsSheaf)
    (he : ⇑φ.base = e) (hV : IsWanderingOpen e V) {W : Opens X}
    (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) (hVW : V ≤ W)
    (hφW : W ≤ (Opens.map φ.base).obj W) :
    ∃ s, s ≫ φ.appLE W W hφW = s ∧ s ≫ X.presheaf.map (homOfLE hVW).op = 𝟙 _ := by
  have hcover := ofArrows_translate_mem hW
  let s := hX.amalgamateOfArrows _ hcover _ fun _ _ _ a b _ ↦
    appLE_aut_zpow_comp_map_eq hX he hV a b
  have hs (k : ℤ) : s ≫ X.presheaf.map (homOfLE (translate_le hW k)).op =
      (aut φ ^ k).asIso.hom.appLE V _ (translate_le_map_aut_zpow he k) :=
    hX.amalgamateOfArrows_map _ hcover _ _ k
  refine ⟨s, hX.hom_ext_ofArrows _ hcover fun k ↦ ?_, ?_⟩
  · -- `φ` shifts the transports, so `s` is invariant
    have hk : φ ≫ (aut φ ^ (k - 1)).asIso.hom = (aut φ ^ k).asIso.hom := by
      conv_rhs => rw [← sub_add_cancel k 1, zpow_add_one, Aut.mul_asIso, Iso.trans_hom]
      rw [asIso_hom]
    rw [hs, Category.assoc, appLE_comp_map_translate he hW hφW, reassoc_of% hs,
      Hom.appLE_comp_appLE]
    exact Hom.congr_appLE hk _ _
  · -- restriction to `V` factors through the translate `φ⁰ V`
    have h0 : V ≤ translate e V 0 := fun x hx ↦ by simpa using hx
    rw [← X.presheaf.map_comp_map_eq (homOfLE (translate_le hW 0)).op (homOfLE h0).op,
      reassoc_of% hs, Hom.appLE_map]
    have h1 : (aut φ ^ (0 : ℤ)).asIso.hom = 𝟙 X := by rw [zpow_zero, Aut.one_asIso, Iso.refl_hom]
    refine (Hom.congr_appLE h1 _ le_rfl).trans ?_
    rw [Hom.id_appLE]
    exact X.presheaf.map_id _

/-- The sections over a wandering open `V` are the equalizer of the identity and `φ` on the sections
over the union `W` of its translates, by a map `s` which is a section of the restriction to `V`. -/
private theorem exists_isLimit_fork_comp_map_eq_id [IsIso φ] (hX : X.presheaf.IsSheaf)
    (he : ⇑φ.base = e) (hV : IsWanderingOpen e V) {W : Opens X}
    (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) (hVW : V ≤ W)
    (hφW : W ≤ (Opens.map φ.base).obj W) :
    ∃ (s : X.presheaf.obj (op V) ⟶ X.presheaf.obj (op W))
      (hs : s ≫ 𝟙 _ = s ≫ φ.appLE W W hφW),
      Nonempty (IsLimit (Fork.ofι s hs)) ∧ s ≫ X.presheaf.map (homOfLE hVW).op = 𝟙 _ := by
  obtain ⟨s, hs, hs1⟩ := exists_comp_appLE_eq_and_comp_map_eq_id hX he hV hW hVW hφW
  have : Mono s := mono_of_mono_fac hs1
  refine ⟨s, (Category.comp_id s).trans hs.symm, ⟨Fork.IsLimit.mk' _ fun t ↦ ?_⟩, hs1⟩
  have ht : (t.ι ≫ X.presheaf.map (homOfLE hVW).op) ≫ s = t.ι :=
    hom_ext_of_comp_appLE_eq hX he hW hVW hφW (by rw [Category.assoc, hs])
      (t.condition.symm.trans (Category.comp_id _))
      (by rw [Category.assoc, hs1, Category.comp_id])
  exact ⟨_, ht, fun hm ↦ (cancel_mono s).mp (hm.trans ht.symm)⟩

/-- **Invariant sections on the translates of a wandering open.** Let `φ` be an automorphism of a
presheafed space `X` with `𝒪_X` a sheaf, let `V` be a wandering open and let `W` be the union of its
translates by the integer powers of `φ`. Then every section over `V` extends uniquely to a section
`s` over `W` with `φ s = s`. Sections are taken as elements of their images under a functor `F` to
types that preserves equalizers, for instance the forgetful functor of commutative rings, or
`Hom(T, -)`. -/
theorem existsUnique_appLE_eq_and_map_eq_of_isWanderingOpen [IsIso φ] (F : C ⥤ Type v)
    [PreservesLimitsOfShape WalkingParallelPair F] (hX : X.presheaf.IsSheaf) (he : ⇑φ.base = e)
    (hV : IsWanderingOpen e V) {W : Opens X} (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V)
    (hVW : V ≤ W) (hφW : W ≤ (Opens.map φ.base).obj W) (r : F.obj (X.presheaf.obj (op V))) :
    ∃! s, F.map (φ.appLE W W hφW) s = s ∧ F.map (X.presheaf.map (homOfLE hVW).op) s = r := by
  obtain ⟨t, ht, ⟨hlim⟩, ht1⟩ := exists_isLimit_fork_comp_map_eq_id hX he hV hW hVW hφW
  have hres (x) : F.map (X.presheaf.map (homOfLE hVW).op) (F.map t x) = x := by
    rw [← comp_apply, ← F.map_comp, ht1, F.map_id, id_apply]
  refine ⟨F.map t r, ⟨?_, hres r⟩, ?_⟩
  · rw [← comp_apply, ← F.map_comp, ← ht, Category.comp_id]
  · rintro s ⟨hs, rfl⟩
    obtain ⟨x, rfl⟩ := (Types.unique_of_type_equalizer _ _ (isLimitForkMapOfIsLimit F _ hlim) s
      (by rw [hs, F.map_id, id_apply])).exists
    rw [hres]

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
    (map_base_obj_le_of_comp_eq w U)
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

/-! ### Equivariant families and eigenunits over the translates of a wandering open -/

section RingedSpace

variable {X : PresheafedSpace.{v, v + 1, v} CommRingCat.{v}} {φ : X ⟶ X} {e : X ≃ₜ X}
  {V W : Opens X}

/-- If `V` is a wandering open and `f k` is a function on the union `W` of its translates for each
integer `k`, there is a unique function on `W` which agrees with `f k` on the translate `φ⁻ᵏ V` for
every `k`. -/
private theorem existsUnique_map_translate_eq (hX : X.presheaf.IsSheaf) (hV : IsWanderingOpen e V)
    (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) (f : ℤ → X.presheaf.obj (op W)) :
    ∃! s, ∀ k, X.presheaf.map (homOfLE (translate_le hW k)).op s =
      X.presheaf.map (homOfLE (translate_le hW k)).op (f k) := by
  -- distinct translates are disjoint, so there is no compatibility condition
  obtain rfl : W = iSup (translate e V) :=
    Opens.ext (hW.trans (Opens.coe_iSup (translate e V)).symm)
  obtain ⟨s, hs⟩ :=
    ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (CategoryTheory.forget CommRingCat.{v}) _).mp
      hX).exists_isGluing_of_pairwise_disjoint
        (fun _ _ hij ↦ disjoint_iff.mpr (disjoint_translate hV hij))
        fun k ↦ X.presheaf.map (homOfLE (translate_le hW k)).op (f k)
  exact ⟨s, hs, fun t ht ↦ TopCat.Sheaf.eq_of_locally_eq ⟨X.presheaf, hX⟩ _ t s fun k ↦
    (ht k).trans (hs k).symm⟩

/-- Pulling back along `φ` shifts the translates of `V`: functions that agree on `φ⁻⁽ˡ⁻¹⁾ V` have
pullbacks that agree on `φ⁻ˡ V`. -/
private theorem map_translate_appLE_congr (he : ⇑φ.base = e)
    (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) (hφW : W ≤ (Opens.map φ.base).obj W) (l : ℤ)
    {s t : X.presheaf.obj (op W)}
    (hst : X.presheaf.map (homOfLE (translate_le hW (l - 1))).op s =
      X.presheaf.map (homOfLE (translate_le hW (l - 1))).op t) :
    X.presheaf.map (homOfLE (translate_le hW l)).op (φ.appLE W W hφW s) =
      X.presheaf.map (homOfLE (translate_le hW l)).op (φ.appLE W W hφW t) := by
  simp only [← ConcreteCategory.comp_apply, appLE_comp_map_translate he hW hφW l]
  rw [ConcreteCategory.comp_apply, hst, ConcreteCategory.comp_apply]

/-- **Equivariant families extend uniquely from a wandering open.** Let `V` be a wandering open for
an automorphism `φ` of a ringed space, and `W` the union of its translates by the integer powers of
`φ`. Let `F` be a permutation of a type `M`. Then every family `g : M → 𝒪_X(V)` is the restriction
of a unique family `s : M → 𝒪_X(W)` with `φ (s m) = s (F m)`: on `φ⁻ᵏ V` the function `s m` is the
pullback of `g (F⁻ᵏ m)` along `φᵏ`.

For `M` a point this is `existsUnique_appLE_eq_and_map_eq_of_isWanderingOpen`. -/
theorem existsUnique_appLE_eq_apply_and_map_eq_of_isWanderingOpen [IsIso φ]
    (hX : X.presheaf.IsSheaf) (he : ⇑φ.base = e) (hV : IsWanderingOpen e V)
    (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) (hVW : V ≤ W)
    (hφW : W ≤ (Opens.map φ.base).obj W) {M : Type*} (F : M ≃ M)
    (g : M → X.presheaf.obj (op V)) :
    ∃! s : M → X.presheaf.obj (op W), (∀ m, φ.appLE W W hφW (s m) = s (F m)) ∧
      ∀ m, X.presheaf.map (homOfLE hVW).op (s m) = g m := by
  have hglue := existsUnique_map_translate_eq hX hV hW
  -- `t x` is the `φ`-invariant extension of `x`, which on `φ⁻ᵏ V` is the pullback of `x` by `φᵏ`
  choose t ht hφt using fun x : X.presheaf.obj (op V) ↦
    (existsUnique_appLE_eq_and_map_eq_of_isWanderingOpen (CategoryTheory.forget CommRingCat.{v})
      hX he hV hW hVW hφW x).exists
  choose s hs using fun m ↦ (hglue fun k ↦ t (g ((F ^ (-k)) m))).exists
  have hφs (m : M) : φ.appLE W W hφW (s m) = s (F m) := by
    refine (hglue fun _ ↦ s (F m)).unique (fun k ↦ ?_) fun _ ↦ rfl
    refine (map_translate_appLE_congr he hW hφW k (hs m (k - 1))).trans ?_
    refine (congrArg _ (ht _)).trans ((hs (F m) k).trans ?_).symm
    rw [← Equiv.Perm.mul_apply, ← zpow_add_one, neg_sub, sub_eq_neg_add]
  have hsg (m : M) : X.presheaf.map (homOfLE hVW).op (s m) = g m := by
    have h0 : V ≤ translate e V 0 := fun x hx ↦ by simpa using hx
    have h : X.presheaf.map (homOfLE hVW).op (s m) = X.presheaf.map (homOfLE hVW).op (t (g m)) := by
      rw [← X.presheaf.map_comp_map_eq (homOfLE (translate_le hW 0)).op (homOfLE h0).op,
        ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hs, neg_zero, zpow_zero,
        Equiv.Perm.one_apply]
    exact h.trans (hφt (g m))
  refine ⟨s, ⟨hφs, hsg⟩, fun s' ⟨hφ', hg'⟩ ↦ ?_⟩
  -- the forgetful functor to types sends a ring homomorphism to its underlying function
  have hall := map_translate_eq_of_appLE_eq_apply (CategoryTheory.forget CommRingCat.{v}) he hW hVW
    hφW F hφ' hφs fun m ↦ (hg' m).trans (hsg m).symm
  exact funext fun m ↦ (hglue fun _ ↦ s m).unique (fun k ↦ hall k m) fun _ ↦ rfl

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
    (hVW : V ≤ W) (hφW : W ≤ (Opens.map φ.base).obj W) {a : X.presheaf.obj (op W)} (ha : IsUnit a)
    (hφa : φ.appLE W W hφW a = a) :
    ∃ u : X.presheaf.obj (op W), IsUnit u ∧ φ.appLE W W hφW u = a * u ∧
      X.presheaf.map (homOfLE hVW).op u = 1 := by
  obtain ⟨a, rfl⟩ := ha
  have hglue := existsUnique_map_translate_eq hX hV hW
  let Φ := (φ.appLE W W hφW).hom
  let r (k : ℤ) := (X.presheaf.map (homOfLE (translate_le hW k)).op).hom
  have hext {s t} (hst : ∀ k, r k s = r k t) : s = t := (hglue fun _ ↦ t).unique hst fun _ ↦ rfl
  -- `φ` fixes all the powers of `a`
  have hΦ (m : ℤ) : Φ ↑(a ^ m) = ↑(a ^ m) := by
    have : Units.map Φ.toMonoidHom a = a := Units.ext hφa
    simpa [-map_zpow] using congrArg Units.val ((map_zpow (Units.map Φ.toMonoidHom) a m).trans
      (congrArg (· ^ m) this))
  -- the glued functions `u` and `v`, with their restrictions written through the ring
  -- homomorphisms `r k`, to which the application of a morphism of `CommRingCat` reduces
  obtain ⟨u, hu⟩ : ∃ u, ∀ k, r k u = r k ↑(a ^ (-k)) := (hglue fun k ↦ ↑(a ^ (-k))).exists
  obtain ⟨v, hv⟩ : ∃ v, ∀ k, r k v = r k ↑(a ^ k) := (hglue fun k ↦ ↑(a ^ k)).exists
  have huv : u * v = 1 := hext fun k ↦ by
    rw [map_mul, hu, hv, ← map_mul, ← Units.val_mul,
      ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  refine ⟨u, .of_mul_eq_one _ huv, hext fun l ↦ ?_, ?_⟩
  · -- `φ` carries `a⁻ᵏ` on `φ⁻ᵏ V` to `a⁻ᵏ = a * a⁻⁽ᵏ⁺¹⁾` on `φ⁻⁽ᵏ⁺¹⁾ V`
    calc r l (Φ u) = r l (Φ ↑(a ^ (-(l - 1)))) :=
          map_translate_appLE_congr he hW hφW l (hu (l - 1))
      _ = r l a * r l ↑(a ^ (-l)) := by
          rw [hΦ, ← map_mul, ← Units.val_mul, ← zpow_one_add]
          congr! 3
          omega
      _ = r l (a * u) := by rw [map_mul, hu]
  · -- on `V = φ⁰ V` the glued section is `a⁰ = 1`
    have h0 : V ≤ translate e V 0 := fun x hx ↦ by simpa using hx
    have h (s) : X.presheaf.map (homOfLE hVW).op s = X.presheaf.map (homOfLE h0).op (r 0 s) :=
      -- `r 0` is the restriction to `φ⁰ V`, by definition
      (CategoryTheory.Functor.map_map_apply X.presheaf (homOfLE (translate_le hW 0)).op
        (homOfLE h0).op (homOfLE hVW).op s).symm
    rw [h, hu, neg_zero, zpow_zero, Units.val_one, map_one, map_one]

end RingedSpace

end AlgebraicGeometry.PresheafedSpace
