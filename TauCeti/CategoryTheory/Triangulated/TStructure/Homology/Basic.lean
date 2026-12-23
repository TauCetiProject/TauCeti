/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import TauCeti.CategoryTheory.Triangulated.TStructure.Heart.Basic

/-!
# Zeroth homology of a `t`-structure

The Mathlib composite truncation `t.truncGELE 0 0` takes values in the heart `t.heart`.
We lift it to the full subcategory as `TStructure.homologyZero` and identify its
composition with the inclusion via `TStructure.homologyZeroCompHeartιIso`. In particular `H⁰ X`
is zero exactly when `(t.truncGELE 0 0).obj X` is (`TStructure.isZero_homologyZero_obj_iff`).
Restricted to the heart, `t.homologyZero` is naturally the identity
(`TStructure.heartιCompHomologyZeroIso`).

When `C` satisfies the octahedral axiom, the heart is abelian
(`TStructure.instAbelianHeartFullSubcategory`), and `t.homologyZero` is a homological functor to
it (`TStructure.isHomological_homologyZero`): a distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` gives
an exact sequence `H⁰ X ⟶ H⁰ Y ⟶ H⁰ Z` in the heart. This is what produces the long exact
sequence of `t`-cohomology objects of a distinguished triangle. The proof follows BBD 1.3.6: when
`X` and `Y` are `≤ 0`, `H⁰` agrees with `τ_{≥0}`, and the cokernel of `H⁰ X ⟶ H⁰ Y` is reached
through morphisms out of `Y`; when `X` and `Z` are `≥ 0`, `H⁰` agrees with `τ_{≤0}`, and
`H⁰ X ⟶ H⁰ Y` is a monomorphism, tested by morphisms into `X`. The octahedral axiom reduces the
general case to these two. Along the way, `H⁰` inverts the truncation morphisms
`τ_{≤0} X ⟶ X` and `X ⟶ τ_{≥0} X`.

## Main results

* `CategoryTheory.Triangulated.TStructure.heartιCompHomologyZeroIso`: on the heart,
  `t.homologyZero` is naturally isomorphic to the identity functor.
* `CategoryTheory.Triangulated.TStructure.isHomological_homologyZero`: `t.homologyZero` is a
  homological functor.
* `CategoryTheory.Triangulated.TStructure.mono_homologyZero_map_mor₁_of_isGE`: for a
  distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` with `Z` in `t.ge 0`, the morphism `H⁰ X ⟶ H⁰ Y` is
  a monomorphism.
* `CategoryTheory.Triangulated.TStructure.epi_homologyZero_map_mor₂_of_isLE`: for a
  distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` with `X` in `t.le 0`, the morphism `H⁰ Y ⟶ H⁰ Z` is
  an epimorphism.
* `CategoryTheory.Triangulated.TStructure.isIso_homologyZero_map_of_isIso_truncLE_map` and
  `CategoryTheory.Triangulated.TStructure.isIso_homologyZero_map_of_isIso_truncGE_map`:
  `t.homologyZero` inverts the morphisms which `t.truncLE 0` (resp., when `C` satisfies the
  octahedral axiom, `t.truncGE 0`) inverts.

## References

* [Beilinson, Bernstein, Deligne, Gabber, *Faisceaux pervers*][bbd-1982], 1.3.6
-/

public section

namespace CategoryTheory.Triangulated.TStructure

open Limits Pretriangulated

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (t : TStructure C)

/-- The zeroth homology functor of `t`, obtained by lifting `t.truncGELE 0 0`
to the heart ([BBD][bbd-1982], 1.3.6). -/
noncomputable def homologyZero : C ⥤ t.heart.FullSubcategory :=
  t.heart.lift (t.truncGELE 0 0) fun X ↦ by
    refine (t.mem_heart_iff _).2 ⟨?_, inferInstance⟩
    -- The rotated truncation triangle puts the upper bound on the middle object.
    let Y := (t.truncLE 0).obj X
    have hY : t.IsLE Y 0 := t.isLE_truncLE_obj X 0 0 le_rfl
    have : t.IsLE ((t.truncLT 0).obj Y) 1 := t.isLE_truncLT_obj Y 0 1
    have hShift : t.IsLE (((t.truncLT 0).obj Y)⟦(1 : ℤ)⟧) 0 :=
      t.isLE_shift _ 1 1 0
    exact t.isLE₂ _ (rot_of_distTriang _ (t.triangleLTGE_distinguished 0 Y)) 0 hY hShift

/-- After inclusion in `C`, the zeroth homology functor is naturally isomorphic
to the composite truncation `t.truncGELE 0 0`. -/
noncomputable def homologyZeroCompHeartιIso : t.homologyZero ⋙ t.heart.ι ≅ t.truncGELE 0 0 :=
  t.heart.liftCompιIso _ _

/-- The underlying object of `t.homologyZero.obj X` is the composite truncation of `X`. -/
@[simp]
lemma homologyZero_obj_obj (X : C) : (t.homologyZero.obj X).obj = (t.truncGELE 0 0).obj X :=
  (rfl)

/-- The underlying morphism of `t.homologyZero.map f` is the composite truncation map
transported along the underlying object equalities. -/
@[simp]
lemma homologyZero_map_hom {X Y : C} (f : X ⟶ Y) :
    (t.homologyZero.map f).hom =
      eqToHom (t.homologyZero_obj_obj X) ≫ (t.truncGELE 0 0).map f ≫
        eqToHom (t.homologyZero_obj_obj Y).symm :=
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The forward comparison at `X` is induced by the underlying object equality. -/
@[simp]
lemma homologyZeroCompHeartιIso_hom_app (X : C) :
    t.homologyZeroCompHeartιIso.hom.app X = eqToHom (t.homologyZero_obj_obj X) :=
  (rfl)

/-- The inverse comparison at `X` is induced by the reverse underlying object equality. -/
@[simp]
lemma homologyZeroCompHeartιIso_inv_app (X : C) :
    t.homologyZeroCompHeartιIso.inv.app X = eqToHom (t.homologyZero_obj_obj X).symm :=
  (rfl)

instance : t.homologyZero.Additive := by
  dsimp only [homologyZero]
  infer_instance

/-- `t.homologyZero` inverts exactly the morphisms which `t.truncGELE 0 0` inverts. -/
lemma isIso_homologyZero_map_iff {X Y : C} (f : X ⟶ Y) :
    IsIso (t.homologyZero.map f) ↔ IsIso ((t.truncGELE 0 0).map f) :=
  (isIso_iff_of_reflects_iso _ t.heart.ι).symm.trans
    (NatIso.isIso_map_iff t.homologyZeroCompHeartιIso f)

/-- `t.homologyZero` inverts every morphism which `t.truncLE 0` inverts. -/
lemma isIso_homologyZero_map_of_isIso_truncLE_map {X Y : C} (f : X ⟶ Y)
    [IsIso ((t.truncLE 0).map f)] : IsIso (t.homologyZero.map f) := by
  rw [isIso_homologyZero_map_iff, Functor.comp_map]
  infer_instance

instance isIso_homologyZero_map_truncLEι_app (X : C) :
    IsIso (t.homologyZero.map ((t.truncLEι 0).app X)) := by
  -- Mathlib's instance for `IsIso ((t.truncLE 0).map ((t.truncLEι 0).app X))` assumes the
  -- octahedral axiom; here `(t.truncLE 0).map ((t.truncLEι 0).app X)` is itself a `truncLEι`.
  have e : (t.truncLE 0).map ((t.truncLEι 0).app X) = (t.truncLEι 0).app ((t.truncLE 0).obj X) :=
    t.to_truncLE_obj_ext (by simp)
  have : IsIso ((t.truncLE 0).map ((t.truncLEι 0).app X)) := by rw [e]; infer_instance
  exact t.isIso_homologyZero_map_of_isIso_truncLE_map _

/-- Zeroth cohomology is zero exactly when its underlying composite truncation is zero. -/
lemma isZero_homologyZero_obj_iff (X : C) :
    IsZero (t.homologyZero.obj X) ↔ IsZero ((t.truncGELE 0 0).obj X) := by
  rw [← (t.homologyZeroCompHeartιIso.app X).isZero_iff]
  exact ⟨t.heart.ι.map_isZero,
    IsZero.of_full_of_faithful_of_isZero t.heart.ι _⟩

/-- Restricted to the heart, zeroth cohomology is naturally the identity: on an object `X` of
the heart, it is `τ_{≥0}` of the invertible truncation map `τ_{≤0} X ⟶ X`, followed by the inverse
of the invertible truncation map `X ⟶ τ_{≥0} X`. -/
noncomputable def heartιCompHomologyZeroIso :
    t.heart.ι ⋙ t.homologyZero ≅ 𝟭 t.heart.FullSubcategory :=
  NatIso.ofComponents (fun X ↦
    have := ((t.mem_heart_iff X.obj).1 X.property).1
    have := ((t.mem_heart_iff X.obj).1 X.property).2
    ObjectProperty.isoMk _ (eqToIso (t.homologyZero_obj_obj X.obj) ≪≫
      (t.truncGE 0).mapIso (asIso ((t.truncLEι 0).app X.obj)) ≪≫
      (asIso ((t.truncGEπ 0).app X.obj)).symm))
    fun {X Y} f ↦ ObjectProperty.hom_ext _ (by
      have := ((t.mem_heart_iff X.obj).1 X.property).2
      have := ((t.mem_heart_iff Y.obj).1 Y.property).2
      simp only [Functor.comp_map, ObjectProperty.ι_map, Functor.id_map, ObjectProperty.isoMk_hom,
        ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom, Iso.trans_hom,
        eqToIso.hom, Functor.mapIso_hom, asIso_hom, Iso.symm_hom, asIso_inv, homologyZero_map_hom,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      have e₁ : (t.truncLE 0).map f.hom ≫ (t.truncLEι 0).app Y.obj =
          (t.truncLEι 0).app X.obj ≫ f.hom :=
        (t.truncLEι 0).naturality f.hom
      have e₂ : (t.truncGE 0).map f.hom ≫ inv ((t.truncGEπ 0).app Y.obj) =
          inv ((t.truncGEπ 0).app X.obj) ≫ f.hom := by
        rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
        exact ((t.truncGEπ 0).naturality f.hom).symm
      rw [← Functor.map_comp_assoc, e₁, Functor.map_comp_assoc, e₂])

/-- The identification with the identity on the heart is induced by the truncation maps,
transported along the underlying-object equality for zeroth cohomology. -/
@[reassoc (attr := simp)]
lemma heartιCompHomologyZeroIso_hom_app_hom_comp (X : t.heart.FullSubcategory) :
    (t.heartιCompHomologyZeroIso.hom.app X).hom ≫ (t.truncGEπ 0).app X.obj =
      eqToHom (t.homologyZero_obj_obj X.obj) ≫
        (t.truncGE 0).map ((t.truncLEι 0).app X.obj) := by
  have := ((t.mem_heart_iff X.obj).1 X.property).2
  simp only [heartιCompHomologyZeroIso, NatIso.ofComponents_hom_app, ObjectProperty.isoMk_hom,
    ObjectProperty.homMk_hom, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_hom,
    asIso_inv, eqToIso.hom, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

section Homological

variable [IsTriangulated C]

/-- `t.homologyZero` inverts every morphism which `t.truncGE 0` inverts. -/
lemma isIso_homologyZero_map_of_isIso_truncGE_map {X Y : C} (f : X ⟶ Y)
    [IsIso ((t.truncGE 0).map f)] : IsIso (t.homologyZero.map f) := by
  rw [isIso_homologyZero_map_iff, NatIso.isIso_map_iff (t.truncGELEIsoLEGE 0 0), Functor.comp_map]
  infer_instance

instance isIso_homologyZero_map_truncGEπ_app (X : C) :
    IsIso (t.homologyZero.map ((t.truncGEπ 0).app X)) :=
  t.isIso_homologyZero_map_of_isIso_truncGE_map _

omit [IsTriangulated C] in
/-- The case of `mono_homologyZero_map_mor₁_of_isGE` where all three vertices are `≥ 0`: then
`t.homologyZero` agrees with `t.truncLE 0`, and morphisms from an object of the heart to
`(t.truncLE 0).obj X` are morphisms to `X`. -/
private lemma mono_homologyZero_map_mor₁_of_isGE_of_isGE (T : Triangle C)
    (hT : T ∈ distTriang C) (h₁ : t.IsGE T.obj₁ 0) (h₃ : t.IsGE T.obj₃ 0) :
    Mono (t.homologyZero.map T.mor₁) := by
  have := t.isGE₂ T hT 0 h₁ h₃
  refine Preadditive.mono_of_cancel_zero _ fun {W} φ hφ ↦ ObjectProperty.hom_ext _ ?_
  have := ((t.mem_heart_iff W.obj).1 W.property).1
  -- The underlying morphism of `φ`, with its target written as a truncation: the object
  -- `(t.homologyZero.obj X).obj` is `(t.truncGELE 0 0).obj X` by `rfl` (`homologyZero_obj_obj`),
  -- and likewise the underlying morphism of `t.homologyZero.map f` is `(t.truncGELE 0 0).map f`.
  let φ' : W.obj ⟶ (t.truncGE 0).obj ((t.truncLE 0).obj T.obj₁) := φ.hom
  have hφ' : φ' ≫ (t.truncGE 0).map ((t.truncLE 0).map T.mor₁) = 0 :=
    congr_arg InducedCategory.Hom.hom hφ
  -- `φ'` corresponds to the morphism `ψ : W ⟶ T.obj₁`, which `T.mor₁` kills.
  let ψ : W.obj ⟶ T.obj₁ := φ' ≫ inv ((t.truncGEπ 0).app ((t.truncLE 0).obj T.obj₁)) ≫
    (t.truncLEι 0).app T.obj₁
  have hψ : ψ ≫ T.mor₁ = 0 := by
    have e : inv ((t.truncGEπ 0).app ((t.truncLE 0).obj T.obj₁)) ≫ (t.truncLE 0).map T.mor₁ =
        (t.truncGE 0).map ((t.truncLE 0).map T.mor₁) ≫
          inv ((t.truncGEπ 0).app ((t.truncLE 0).obj T.obj₂)) := by
      rw [IsIso.eq_comp_inv, Category.assoc, IsIso.inv_comp_eq]
      exact (t.truncGEπ 0).naturality ((t.truncLE 0).map T.mor₁)
    have e' : (t.truncLEι 0).app T.obj₁ ≫ T.mor₁ =
        (t.truncLE 0).map T.mor₁ ≫ (t.truncLEι 0).app T.obj₂ :=
      ((t.truncLEι 0).naturality T.mor₁).symm
    simp only [ψ, Category.assoc, e', reassoc_of% e, reassoc_of% hφ', zero_comp]
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) ψ hψ
  have : t.IsGE T.invRotate.obj₁ 1 := t.isGE_shift T.obj₃ 0 (-1) 1
  have hψ' : ψ = 0 := by rw [hg, t.zero g 0 1, zero_comp]
  have : φ' ≫ inv ((t.truncGEπ 0).app ((t.truncLE 0).obj T.obj₁)) = 0 :=
    t.to_truncLE_obj_ext (by simpa [ψ] using hψ')
  -- `inv π` is an isomorphism, so `φ' = 0`, which is the goal `φ.hom = 0` up to `rfl`.
  have hφ'0 : φ' = 0 := by simpa using this
  exact hφ'0

/-- If `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` is a distinguished triangle with `Z` in `t.ge 0`, then
`H⁰ X ⟶ H⁰ Y` is a monomorphism. -/
lemma mono_homologyZero_map_mor₁_of_isGE (T : Triangle C) (hT : T ∈ distTriang C)
    (h₃ : t.IsGE T.obj₃ 0) : Mono (t.homologyZero.map T.mor₁) := by
  -- Since `T.obj₃ ≥ 0`, the truncations `τ_{<0}` of `T.obj₁` and `T.obj₂` agree, and the
  -- octahedral axiom gives a distinguished triangle `τ_{≥0} X ⟶ τ_{≥0} Y ⟶ Z ⟶ …`.
  have := t.isIso₁_truncLT_map_of_isGE T hT 0 h₃
  have h₁₃ : Triangle.mk ((t.truncLTι 0).app T.obj₁ ≫ T.mor₁) ((t.truncGEπ 0).app T.obj₂)
      ((t.truncGEδLT 0).app T.obj₂ ≫ (inv ((t.truncLT 0).map T.mor₁))⟦(1 : ℤ)⟧') ∈
        distTriang C :=
    isomorphic_distinguished _ (t.triangleLTGE_distinguished 0 T.obj₂) _
      (Triangle.isoMk _ _ (asIso ((t.truncLT 0).map T.mor₁)) (Iso.refl _) (Iso.refl _))
  let o := someOctahedron rfl (t.triangleLTGE_distinguished 0 T.obj₁) hT h₁₃
  have : Mono (t.homologyZero.map o.m₁) :=
    t.mono_homologyZero_map_mor₁_of_isGE_of_isGE _ o.mem (by dsimp; infer_instance) h₃
  have e : t.homologyZero.map T.mor₁ ≫ t.homologyZero.map ((t.truncGEπ 0).app T.obj₂) =
      t.homologyZero.map ((t.truncGEπ 0).app T.obj₁) ≫ t.homologyZero.map o.m₁ := by
    rw [← Functor.map_comp, ← Functor.map_comp, o.comm₁]
  exact mono_of_mono_fac e

/-- The case of `isHomological_homologyZero` where `X` and `Y` are `≤ 0`: then
`t.homologyZero` agrees with `t.truncGE 0`, and morphisms from `(t.truncGE 0).obj X` to an object
of the heart are morphisms from `X`. -/
private lemma exact_homologyZero_of_isLE_of_isLE (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : t.IsLE T.obj₁ 0) (h₂ : t.IsLE T.obj₂ 0) :
    ((shortComplexOfDistTriangle T hT).map t.homologyZero).Exact := by
  set S := (shortComplexOfDistTriangle T hT).map t.homologyZero
  -- We show that the cokernel projection of `S.f` factors through `S.g`.
  rw [ShortComplex.exact_iff_mono_cokernel_desc]
  have := ((t.mem_heart_iff (cokernel S.f).obj).1 (cokernel S.f).property).2
  -- The underlying morphism of the cokernel projection, with its source written as a truncation
  -- (by `rfl`, as in `homologyZero_obj_obj`).
  let c : (t.truncGE 0).obj ((t.truncLE 0).obj T.obj₂) ⟶ (cokernel S.f).obj :=
    (cokernel.π S.f).hom
  have hc : (t.truncGE 0).map ((t.truncLE 0).map T.mor₁) ≫ c = 0 :=
    congr_arg InducedCategory.Hom.hom (cokernel.condition S.f)
  let p : T.obj₂ ⟶ (cokernel S.f).obj := inv ((t.truncLEι 0).app T.obj₂) ≫
    (t.truncGEπ 0).app ((t.truncLE 0).obj T.obj₂) ≫ c
  have hp : T.mor₁ ≫ p = 0 := by
    have e : T.mor₁ ≫ inv ((t.truncLEι 0).app T.obj₂) =
        inv ((t.truncLEι 0).app T.obj₁) ≫ (t.truncLE 0).map T.mor₁ := by
      rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
      exact ((t.truncLEι 0).naturality T.mor₁).symm
    have e' : (t.truncLE 0).map T.mor₁ ≫ (t.truncGEπ 0).app ((t.truncLE 0).obj T.obj₂) =
        (t.truncGEπ 0).app ((t.truncLE 0).obj T.obj₁) ≫
          (t.truncGE 0).map ((t.truncLE 0).map T.mor₁) :=
      (t.truncGEπ 0).naturality ((t.truncLE 0).map T.mor₁)
    simp only [p, reassoc_of% e, reassoc_of% e', hc, comp_zero]
  obtain ⟨q, hq⟩ := Triangle.yoneda_exact₂ T hT p hp
  let r : t.homologyZero.obj T.obj₃ ⟶ cokernel S.f :=
    ObjectProperty.homMk (t.descTruncGE ((t.truncLEι 0).app T.obj₃ ≫ q) 0)
  have hr : S.g ≫ r = cokernel.π S.f := by
    -- The underlying morphism of `S.g` is `(t.truncGELE 0 0).map T.mor₂` by `rfl`.
    refine ObjectProperty.hom_ext _ (?_ : (t.truncGE 0).map ((t.truncLE 0).map T.mor₂) ≫
      t.descTruncGE ((t.truncLEι 0).app T.obj₃ ≫ q) 0 = c)
    refine t.from_truncGE_obj_ext ?_
    simp only [← (t.truncGEπ 0).naturality_assoc, Functor.id_map, π_descTruncGE,
      (t.truncLEι 0).naturality_assoc, ← hq, p, IsIso.hom_inv_id_assoc]
  have : cokernel.desc S.f S.g S.zero ≫ r = 𝟙 _ := by
    refine coequalizer.hom_ext ?_
    simp [hr]
  have : IsSplitMono (cokernel.desc S.f S.g S.zero) := IsSplitMono.mk' ⟨r, this⟩
  infer_instance

/-- The case of `isHomological_homologyZero` where `X` is in `t.le 0`. -/
private lemma exact_homologyZero_of_isLE (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : t.IsLE T.obj₁ 0) :
    ((shortComplexOfDistTriangle T hT).map t.homologyZero).Exact := by
  -- The octahedral axiom for `X ⟶ τ_{≤0} Y ⟶ Y` gives a distinguished triangle
  -- `X ⟶ τ_{≤0} Y ⟶ Z' ⟶ X⟦1⟧` with vertices `≤ 0`, and a morphism `Z' ⟶ Z` which
  -- `τ_{≤0}` inverts.
  obtain ⟨Z', v, w, h₁₂⟩ := distinguished_cocone_triangle (t.liftTruncLE T.mor₁ 0)
  let o := someOctahedron (t.liftTruncLE_ι T.mor₁ 0) h₁₂ (t.triangleLEGT_distinguished 0 T.obj₂)
    hT
  have : t.IsLE (T.obj₁⟦(1 : ℤ)⟧) 0 :=
    have := t.isLE_shift T.obj₁ 0 1 (-1)
    t.isLE_of_le _ (-1) 0
  have : t.IsLE Z' 0 :=
    t.isLE₂ _ (rot_of_distTriang _ h₁₂) 0 (by dsimp; infer_instance) (by dsimp; infer_instance)
  have : IsIso ((t.truncLE 0).map o.m₁) := t.isIso₁_truncLE_map_of_isGE _ o.mem 0 1 rfl
    (by dsimp; exact t.isGE_truncGT_obj _ 0 1)
  have : IsIso (t.homologyZero.map o.m₁) := t.isIso_homologyZero_map_of_isIso_truncLE_map _
  let φ : (shortComplexOfDistTriangle _ h₁₂).map t.homologyZero ⟶
      (shortComplexOfDistTriangle T hT).map t.homologyZero :=
    { τ₁ := 𝟙 _
      τ₂ := t.homologyZero.map ((t.truncLEι 0).app T.obj₂)
      τ₃ := t.homologyZero.map o.m₁
      comm₁₂ := by simp [← Functor.map_comp]
      comm₂₃ := by simp [← Functor.map_comp, o.comm₁] }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1
    (t.exact_homologyZero_of_isLE_of_isLE _ h₁₂ h₁ (by dsimp; infer_instance))

/-- **The zeroth cohomology functor of a `t`-structure is homological** ([BBD][bbd-1982],
Théorème 1.3.6): it sends a distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` to an exact sequence
`H⁰ X ⟶ H⁰ Y ⟶ H⁰ Z` of the abelian heart. -/
instance isHomological_homologyZero : t.homologyZero.IsHomological where
  exact T hT := by
    -- The octahedral axiom for `τ_{≤0} X ⟶ X ⟶ Y` gives distinguished triangles
    -- `τ_{≤0} X ⟶ Y ⟶ Y' ⟶ …`, to which `exact_homologyZero_of_isLE` applies, and
    -- `τ_{>0} X ⟶ Y' ⟶ Z ⟶ …`, whose rotation shows that `H⁰ Y' ⟶ H⁰ Z` is a monomorphism.
    obtain ⟨Y', v, w, h₁₃⟩ :=
      distinguished_cocone_triangle ((t.truncLEι 0).app T.obj₁ ≫ T.mor₁)
    let o := someOctahedron rfl (t.triangleLEGT_distinguished 0 T.obj₁) hT h₁₃
    have : t.IsGE ((t.truncGT 0).obj T.obj₁) 1 := t.isGE_truncGT_obj _ 0 1
    have : Mono (t.homologyZero.map o.m₃) :=
      t.mono_homologyZero_map_mor₁_of_isGE _ (rot_of_distTriang _ o.mem)
        (by dsimp; exact t.isGE_shift _ 1 1 0)
    let φ : (shortComplexOfDistTriangle _ h₁₃).map t.homologyZero ⟶
        (shortComplexOfDistTriangle T hT).map t.homologyZero :=
      { τ₁ := t.homologyZero.map ((t.truncLEι 0).app T.obj₁)
        τ₂ := 𝟙 _
        τ₃ := t.homologyZero.map o.m₃
        comm₁₂ := by simp
        comm₂₃ := by simp [← Functor.map_comp, o.comm₃] }
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1
      (t.exact_homologyZero_of_isLE _ h₁₃ (by dsimp; infer_instance))

/-- If `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` is a distinguished triangle with `X` in `t.le 0`, then
`H⁰ Y ⟶ H⁰ Z` is an epimorphism. -/
lemma epi_homologyZero_map_mor₂_of_isLE (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : t.IsLE T.obj₁ 0) : Epi (t.homologyZero.map T.mor₂) := by
  -- In the exact sequence `H⁰ Y ⟶ H⁰ Z ⟶ H⁰ (X⟦1⟧)` of the rotated triangle, the last object
  -- is zero because `X⟦1⟧` is in `t.le (-1)`.
  have : t.IsLE (T.obj₁⟦(1 : ℤ)⟧) (-1) := t.isLE_shift T.obj₁ 0 1 (-1)
  have hZ : IsZero (t.homologyZero.obj (T.obj₁⟦(1 : ℤ)⟧)).obj := by
    rw [homologyZero_obj_obj, truncGELE, Functor.comp_obj]
    exact t.isZero_truncGE_obj_of_isLE (-1) 0 (by lia) _
  exact (t.homologyZero.map_distinguished_exact _ (rot_of_distTriang _ hT)).epi_f
    (ObjectProperty.hom_ext _ (hZ.eq_of_tgt _ _))

end Homological

end CategoryTheory.Triangulated.TStructure
