/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# Maps of closed subschemes

A morphism factors uniquely through the closed subscheme cut out by an ideal
sheaf if and only if its kernel contains that ideal (`existsUnique_lift_iff_le_ker`).

For ideal sheaves `I ≤ J` on `X`, restricting functions from `X` to `V(I)` and then to the smaller
closed subscheme `V(J)` is restricting them to `V(J)` (`subschemeι_app_inclusion_app`).

When `I` and `J` have the same support, the inclusion `V(J) ⟶ V(I)` is surjective
(`inclusion_surjective_of_support_le`).

The range of the composite `V(I) ⟶ X ⟶ Y` is the image of the support of `I`
(`range_subschemeι_comp`).

Let `f : X ⟶ Y` be a morphism of schemes, and let `I` and `J` be ideal sheaves on `X` and `Y` with
`J ≤ I.map f`, so that `f` restricts to the morphism `subschemeMap I J f H : V(I) ⟶ V(J)` of
closed subschemes. When `f` is a closed immersion, for instance an isomorphism, with
`I.map f = J`, this morphism is an isomorphism (`isIso_subschemeMap_of_map_eq`). This file also
describes that morphism on sections.

For opens `U ⊆ Y` and `V ⊆ f⁻¹ U`, restricting sections to the closed subschemes commutes with
the section maps of `f` and of `subschemeMap I J f H` (`subschemeι_app_subschemeMap_appLE`).
Consequently, when `U` and `V` are affine, the section map `Γ(Y, U) ⟶ Γ(X, V)` of `f` carries
`J(U)` into `I(V)` (`ideal_le_comap_ideal_of_le_map`), and under the identifications
`Γ(V(J), U) ≅ Γ(Y, U) ⧸ J(U)` and `Γ(V(I), V) ≅ Γ(X, V) ⧸ I(V)` the section map of
`subschemeMap I J f H` is the induced map of quotients (`subschemeMap_appLE`).

For the pullback ideal sheaf `I.comap f`, the square formed by `subschemeMap`, `f` and the two
closed immersions is cartesian (`isPullback_comap_subschemeι`). Consequently, if `X = Y ×_S Z` and
`V(I)` maps isomorphically onto `S`, then `V(I.comap f)` maps isomorphically onto `Z`
(`isIso_comap_subschemeι_comp_of_isPullback`), and the two have the same topological Krull
dimension (`topologicalKrullDim_comap_subscheme_eq_of_isPullback`).
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- For `I ≤ J`, the trace on `V(J)` of the open `V(I) ∩ U` of `V(I)` is `V(J) ∩ U`. -/
@[simp]
theorem inclusion_preimage_subschemeι_preimage {X : Scheme.{u}} {I J : X.IdealSheafData}
    (h : I ≤ J) (U : X.Opens) :
    inclusion h ⁻¹ᵁ I.subschemeι ⁻¹ᵁ U = J.subschemeι ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, inclusion_subschemeι]

/-- For `I ≤ J`, restricting a function on an open `U` of `X` to `V(I)` and then to the smaller
closed subscheme `V(J)` is restricting it to `V(J)`. -/
theorem subschemeι_app_inclusion_app {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J)
    (U : X.Opens) :
    I.subschemeι.app U ≫ (inclusion h).app (I.subschemeι ⁻¹ᵁ U) =
      J.subschemeι.appLE U (inclusion h ⁻¹ᵁ I.subschemeι ⁻¹ᵁ U)
        (inclusion_preimage_subschemeι_preimage h U).le := by
  rw [← Scheme.Hom.comp_app, Scheme.Hom.app_eq_appLE]
  simp only [Scheme.Hom.comp_preimage, inclusion_subschemeι]

/-- The maps induced by a morphism commute with inclusions of closed subschemes. -/
@[reassoc]
theorem inclusion_subschemeMap {X Y : Scheme.{u}} {I₁ I₂ : X.IdealSheafData}
    {J₁ J₂ : Y.IdealSheafData} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) (f : X ⟶ Y)
    (h₁ : J₁ ≤ I₁.map f) (h₂ : J₂ ≤ I₂.map f) :
    inclusion hI ≫ subschemeMap I₁ J₁ f h₁ = subschemeMap I₂ J₂ f h₂ ≫ inclusion hJ := by
  rw [← cancel_mono J₁.subschemeι]
  simp

/-- A morphism lifts uniquely through a closed subscheme exactly when its kernel
contains the defining ideal sheaf. -/
theorem existsUnique_lift_iff_le_ker {A B : Scheme.{u}} (D : B.IdealSheafData) (f : A ⟶ B) :
    (∃! h : A ⟶ D.subscheme, h ≫ D.subschemeι = f) ↔ D ≤ f.ker := by
  constructor
  · rintro ⟨h, rfl, _⟩
    exact (ker_subschemeι D).ge.trans (Scheme.Hom.le_ker_comp _ _)
  · intro h
    refine ⟨IsClosedImmersion.lift D.subschemeι f (by rwa [ker_subschemeι]),
      IsClosedImmersion.lift_fac _ _ _, fun t ht ↦ ?_⟩
    rw [← cancel_mono D.subschemeι, ht, IsClosedImmersion.lift_fac]

/-- Closed subschemes covering the support of a larger closed subscheme also cover it
via the induced inclusions. -/
theorem exists_mem_range_inclusion_of_support_cover {X : Scheme} {ι : Type*}
    {D : X.IdealSheafData} {J : ι → X.IdealSheafData} (h : ∀ i, D ≤ J i)
    (hs : ∀ x ∈ D.support, ∃ i, x ∈ (J i).support) (x : D.subscheme) :
    ∃ i, x ∈ Set.range (inclusion (h i)) := by
  have hx : D.subschemeι x ∈ (D.support : Set X) := by
    rw [← range_subschemeι]
    exact Set.mem_range_self x
  obtain ⟨i, hi⟩ := hs _ hx
  rw [← SetLike.mem_coe, ← range_subschemeι] at hi
  obtain ⟨y, hy⟩ := hi
  refine ⟨i, y, D.subschemeι.isEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, inclusion_subschemeι]
  exact hy

/-- For ideal sheaves `I ≤ J` with the same support, the inclusion `V(J) ⟶ V(I)` of closed
subschemes is surjective. -/
theorem inclusion_surjective_of_support_le {X : Scheme} {I J : X.IdealSheafData} (h : I ≤ J)
    (hs : I.support ≤ J.support) : Function.Surjective (inclusion h) := fun x ↦
  (exists_mem_range_inclusion_of_support_cover (ι := Unit) (fun _ ↦ h)
    (fun _ hy ↦ ⟨(), hs hy⟩) x).choose_spec

/-- The range of the inclusion of the closed subscheme cut out by `I` followed by `f`
is the image of the support of `I` under `f`. -/
theorem range_subschemeι_comp {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : X ⟶ Y) :
    Set.range (I.subschemeι ≫ f) = f '' I.support := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, I.range_subschemeι]

/-- Transport along an equality of ideal sheaves commutes with the closed immersions of their
subschemes. -/
@[reassoc]
theorem eqToHom_subschemeι {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I = J) :
    eqToHom (congrArg subscheme h) ≫ J.subschemeι = I.subschemeι := by
  subst h
  exact Category.id_comp _

variable {X Y : Scheme.{u}} {I : X.IdealSheafData} {J : Y.IdealSheafData} {f : X ⟶ Y}

/-- On points, the map of closed subschemes agrees with the ambient morphism. -/
@[simp]
theorem subschemeMap_apply_subschemeι (h : J ≤ I.map f) (y : I.subscheme) :
    J.subschemeι (subschemeMap I J f h y) = f (I.subschemeι y) := by
  rw [← Scheme.Hom.comp_apply, subschemeMap_subschemeι, Scheme.Hom.comp_apply]

/-- **A closed immersion carrying one ideal sheaf onto another induces an isomorphism of closed
subschemes.** If `f` is a closed immersion, for instance an isomorphism, and `I.map f = J`, then
`subschemeMap I J f _ : V(I) ⟶ V(J)` is an isomorphism. -/
theorem isIso_subschemeMap_of_map_eq [IsClosedImmersion f] (h : I.map f = J) :
    IsIso (subschemeMap I J f h.ge) :=
  -- Both `V(I) ⟶ X ⟶ Y` and `V(J) ⟶ Y` are closed immersions into `Y` with the same ideal sheaf.
  IsClosedImmersion.isIso_of_ker_eq _ _ _ (subschemeMap_subschemeι ..)
    (h.trans (ker_subschemeι _).symm)

/-- The inverse image under `subschemeMap I J f H` of the part of `V(J)` over an open `U` of `Y`
is the part of `V(I)` over `f⁻¹ U`. -/
theorem preimage_subschemeMap (H : J ≤ I.map f) (U : Y.Opens) :
    subschemeMap I J f H ⁻¹ᵁ (J.subschemeι ⁻¹ᵁ U) = I.subschemeι ⁻¹ᵁ (f ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, subschemeMap_subschemeι, Scheme.Hom.comp_preimage]

/-- **Restriction to closed subschemes commutes with section maps.** For opens `U ⊆ Y` and
`V ⊆ f⁻¹ U`, restricting a section of `𝒪_Y` over `U` to `V(J)` and then applying
`subschemeMap I J f H` agrees with applying `f` and then restricting to `V(I)`. -/
@[reassoc]
theorem subschemeι_app_subschemeMap_appLE (H : J ≤ I.map f) (U : Y.Opens) (V : X.Opens)
    (hVU : V ≤ f ⁻¹ᵁ U) :
    J.subschemeι.app U ≫ (subschemeMap I J f H).appLE (J.subschemeι ⁻¹ᵁ U)
        (I.subschemeι ⁻¹ᵁ V)
        ((I.subschemeι.preimage_mono hVU).trans (preimage_subschemeMap H U).ge) =
      f.appLE U V hVU ≫ I.subschemeι.app V := by
  rw [I.subschemeι.app_eq_appLE]
  refine ((Scheme.Hom.comp_appLE (subschemeMap I J f H) J.subschemeι U _ _).symm.trans ?_).trans
    (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).symm
  -- The two composites agree as morphisms; their section maps then agree by proof irrelevance.
  congr 1
  exact subschemeMap_subschemeι I J f H

/-- If `J ≤ I.map f`, the section map of `f` over affine opens `U` and `V ⊆ f⁻¹ U` carries the
ideal `J(U)` into `I(V)`. -/
theorem ideal_le_comap_ideal_of_le_map (H : J ≤ I.map f) (U : Y.affineOpens)
    (V : X.affineOpens) (hVU : V.val ≤ f ⁻¹ᵁ U.val) :
    J.ideal U ≤ (I.ideal V).comap (f.appLE U V hVU).hom := by
  intro a ha
  rw [← ker_subschemeι_app, RingHom.mem_ker] at ha
  have h := congr($(subschemeι_app_subschemeMap_appLE H U V hVU) a)
  simpa [← ker_subschemeι_app, ha] using h.symm

/-- **The map of closed subschemes on affine charts.** If `J ≤ I.map f`, then over affine opens
`U` and `V ⊆ f⁻¹ U`, the section map of `subschemeMap I J f H` is, under the identifications
`Γ(V(J), U) ≅ Γ(Y, U) ⧸ J(U)` and `Γ(V(I), V) ≅ Γ(X, V) ⧸ I(V)`, the map of quotients induced by
the section map `f.appLE U V` of `f`. -/
theorem subschemeMap_appLE (H : J ≤ I.map f) (U : Y.affineOpens) (V : X.affineOpens)
    (hVU : V.val ≤ f ⁻¹ᵁ U.val) :
    (subschemeMap I J f H).appLE (J.subschemeι ⁻¹ᵁ U.val) (I.subschemeι ⁻¹ᵁ V.val)
        ((I.subschemeι.preimage_mono hVU).trans (preimage_subschemeMap H U.val).ge) =
      (J.subschemeObjIso U).hom ≫
        CommRingCat.ofHom (Ideal.quotientMap (I.ideal V) (f.appLE U V hVU).hom
          (ideal_le_comap_ideal_of_le_map H U V hVU)) ≫
        (I.subschemeObjIso V).inv := by
  have := ConcreteCategory.epi_of_surjective _ (J.subschemeι_app_surjective U)
  rw [← cancel_epi (J.subschemeι.app U), subschemeι_app_subschemeMap_appLE H U V hVU]
  ext a
  simp [subschemeι_app]

/-- **The pullback square of a pullback ideal sheaf.** The closed subscheme of `I.comap f` is the
fibre product of `f` with the closed immersion of `I`, along the maps `(I.comap f).subschemeι`
and `subschemeMap`. -/
theorem isPullback_comap_subschemeι (I : Y.IdealSheafData) (f : X ⟶ Y) :
    IsPullback (I.comap f).subschemeι (subschemeMap (I.comap f) I f (I.le_map_comap f)) f
      I.subschemeι :=
  .of_iso_pullback ⟨(subschemeMap_subschemeι _ _ _ _).symm⟩ (I.comapIso f) (by simp) (by simp)

/-- Restricting the pullback square of a pullback ideal sheaf to opens `W ≤ f ⁻¹ᵁ U` gives
the corresponding pullback square of open parts of its closed subschemes. -/
theorem isPullback_resLE_subschemeMap (I : Y.IdealSheafData) (f : X ⟶ Y)
    (U : Y.Opens) (W : X.Opens) (hWU : W ≤ f ⁻¹ᵁ U)
    (hZ : (I.comap f).subschemeι ⁻¹ᵁ W ≤
      subschemeMap (I.comap f) I f (I.le_map_comap f) ⁻¹ᵁ (I.subschemeι ⁻¹ᵁ U)) :
    IsPullback ((I.comap f).subschemeι.resLE W ((I.comap f).subschemeι ⁻¹ᵁ W) le_rfl)
      ((subschemeMap (I.comap f) I f (I.le_map_comap f)).resLE
        (I.subschemeι ⁻¹ᵁ U) ((I.comap f).subschemeι ⁻¹ᵁ W) hZ)
      (f.resLE U W hWU) (I.subschemeι.resLE U (I.subschemeι ⁻¹ᵁ U) le_rfl) :=
  Scheme.Hom.isPullback_resLE (I.isPullback_comap_subschemeι f)
    (UX := W) (UT := I.subschemeι ⁻¹ᵁ U) le_rfl hWU (inf_eq_left.mpr hZ).symm

/-- **The fibre of a fibre product over a section of the base.** Let `X = Y ×_S Z` with projections
`f` and `g`. If the closed subscheme `V(I)` of `Y` maps isomorphically onto `S`, for instance a
rational point of a scheme over a field, then its inverse image `V(I.comap f)` maps isomorphically
onto `Z` along `g`. -/
theorem isIso_comap_subschemeι_comp_of_isPullback (I : Y.IdealSheafData) {Z S : Scheme.{u}}
    {g : X ⟶ Z} {p : Y ⟶ S} {q : Z ⟶ S} (h : IsPullback f g p q) [IsIso (I.subschemeι ≫ p)] :
    IsIso ((I.comap f).subschemeι ≫ g) :=
  ((isPullback_comap_subschemeι I f).flip.paste_vert h).isIso_snd_of_isIso

/-- **The fibre of a fibre product over a section of the base has the dimension of the other
factor.** Let `X = Y ×_S Z` with projections `f` and `g`. If the closed subscheme `V(I)` of `Y`
maps isomorphically onto `S`, then `V(I.comap f)` is homeomorphic to `Z`, so the two have the same
topological Krull dimension. -/
theorem topologicalKrullDim_comap_subscheme_eq_of_isPullback (I : Y.IdealSheafData)
    {Z S : Scheme.{u}} {g : X ⟶ Z} {p : Y ⟶ S} {q : Z ⟶ S} (h : IsPullback f g p q)
    [IsIso (I.subschemeι ≫ p)] :
    topologicalKrullDim (I.comap f).subscheme = topologicalKrullDim Z := by
  have := I.isIso_comap_subschemeι_comp_of_isPullback h
  exact ((I.comap f).subschemeι ≫ g).homeomorph.isHomeomorph.topologicalKrullDim_eq

/-- A closed subscheme is nonempty exactly when its ideal sheaf is proper. -/
@[simp] lemma nonempty_subscheme_iff_ne_top {X : Scheme.{u}} (I : X.IdealSheafData) :
    Nonempty I.subscheme ↔ I ≠ ⊤ := by
  rw [← not_isEmpty_iff, ← I.subschemeι.ker_eq_top_iff_isEmpty, I.ker_subschemeι]

/-- A closed subscheme is empty exactly when its ideal sheaf is the unit ideal sheaf. -/
@[simp] lemma isEmpty_subscheme_iff_eq_top {X : Scheme.{u}} (I : X.IdealSheafData) :
    IsEmpty I.subscheme ↔ I = ⊤ := by
  rw [← not_nonempty_iff, nonempty_subscheme_iff_ne_top, ne_eq, not_not]

end AlgebraicGeometry.Scheme.IdealSheafData
