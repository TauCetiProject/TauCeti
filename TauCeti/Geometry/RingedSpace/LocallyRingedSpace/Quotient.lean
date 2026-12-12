/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import Mathlib.Topology.Sheaves.LocallySurjective
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Ideal.Quotient

/-!
# The quotient of a locally ringed space by an ideal sheaf

Let `X` be a locally ringed space and `𝒥 ⊆ O_X` an ideal sheaf which is a proper ideal over every
nonempty open set. Then the quotient sheaf `O_X ⧸ 𝒥` (`SheafOfModules.Submodule.quotient`) on the
underlying space of `X` has local stalks, and `X.quotient 𝒥 h𝒥 = (X, O_X ⧸ 𝒥)` is a locally ringed
space with a morphism `X.quotientι 𝒥 h𝒥 : X.quotient 𝒥 h𝒥 ⟶ X` which

* is the identity on underlying spaces (`quotientι_base_apply`);
* has kernel `𝒥`: a section of `O_X` maps to zero exactly when it is a section of `𝒥`
  (`quotientι_c_app_eq_zero_iff`);
* is surjective on stalks (`quotientι_stalkMap_surjective`).

It is the closed subspace of `X` cut out by `𝒥`, whose support is all of `X`: a morphism of locally
ringed spaces `g : T ⟶ X` whose sheaf map kills `𝒥` factors uniquely through `X.quotientι 𝒥 h𝒥`
(`quotientLift`, `quotientLift_quotientι`, `quotientι_hom_ext`). These three properties determine
the quotient: a morphism `g : T ⟶ X` which is a homeomorphism on underlying spaces, is surjective
on stalks and has kernel exactly `𝒥` induces an isomorphism `T ≅ X.quotient 𝒥 h𝒥`
(`isIso_quotientLift`). For an ideal of definition `𝒥` of a formal scheme `X` this is the space
`X_𝒥 = (X, O_X ⧸ 𝒥)` underlying the thickenings of `X`.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I, 10.5.2.
* K. Fujiwara and F. Kato, *Foundations of Rigid Geometry I*, Ch. I, 1.1.19–1.1.20.
-/

public section

open CategoryTheory TopologicalSpace Opposite
open TauCeti.SheafOfModules

namespace AlgebraicGeometry.LocallyRingedSpace

universe u

variable (X : LocallyRingedSpace.{u}) (𝒥 : (SheafOfModules.unit (ringCatSheaf X.sheaf)).Submodule)

/-! ### Stalks of the quotient sheaf -/

/-- The projection `O_X ⟶ O_X ⧸ 𝒥` is surjective on every stalk. -/
theorem stalkFunctor_map_toQuotient_surjective (x : X) :
    Function.Surjective ((TopCat.Presheaf.stalkFunctor CommRingCat x).map 𝒥.toQuotient.hom) :=
  (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp
    (SheafOfModules.Submodule.isLocallySurjective_toQuotient 𝒥) x

variable {X 𝒥}

/-- The stalks of `O_X ⧸ 𝒥` are nonzero when `𝒥` is a proper ideal over every nonempty open set. -/
theorem nontrivial_stalk_quotient (h𝒥 : ∀ U : Opens X, 𝒥.sections (op U) = ⊤ → U = ⊥)
    (x : X) :
    Nontrivial (TopCat.Presheaf.stalk (C := CommRingCat) 𝒥.quotient.obj x) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  -- the germs of `1` and `0` agree, so `1` maps to zero in the quotient over a neighbourhood `W`
  obtain ⟨W, hxW, i, j, hW⟩ := TopCat.Presheaf.germ_eq (C := CommRingCat) 𝒥.quotient.obj x
    (U := ⊤) (V := ⊤) trivial trivial 1 0 (by rw [map_one, map_zero]; exact h)
  have h1 : 𝒥.toQuotient.hom.app (op W) 1 = 0 := by
    rw [map_one]
    simpa using hW
  have hW' := h𝒥 W ((Ideal.eq_top_iff_one _).mpr
    ((SheafOfModules.Submodule.toQuotient_app_eq_zero_iff 𝒥).mp h1))
  subst hW'
  exact hxW

/-- The stalks of `O_X ⧸ 𝒥` are local rings: they are nonzero quotients of the local rings
`O_{X,x}`. -/
theorem isLocalRing_stalk_quotient (h𝒥 : ∀ U : Opens X, 𝒥.sections (op U) = ⊤ → U = ⊥)
    (x : X) :
    IsLocalRing (TopCat.Presheaf.stalk (C := CommRingCat) 𝒥.quotient.obj x) :=
  have := nontrivial_stalk_quotient h𝒥 x
  have : IsLocalRing ((TopCat.Presheaf.stalkFunctor CommRingCat x).obj X.sheaf.obj) :=
    X.isLocalRing x
  IsLocalRing.of_surjective' _ (stalkFunctor_map_toQuotient_surjective X 𝒥 x)

/-! ### The quotient locally ringed space -/

variable (X 𝒥)

/-- The quotient `(X, O_X ⧸ 𝒥)` of a locally ringed space by an ideal sheaf `𝒥` which is a proper
ideal over every nonempty open set: the closed subspace of `X` cut out by `𝒥`, with the same
underlying space as `X`. -/
@[expose] noncomputable def quotient (h𝒥 : ∀ U : Opens X, 𝒥.sections (op U) = ⊤ → U = ⊥) :
    LocallyRingedSpace.{u} where
  carrier := X.carrier
  presheaf := 𝒥.quotient.obj
  IsSheaf := 𝒥.quotient.property
  isLocalRing := isLocalRing_stalk_quotient h𝒥

variable (h𝒥 : ∀ U : Opens X, 𝒥.sections (op U) = ⊤ → U = ⊥)

/-- The underlying space of the quotient is that of `X`. -/
@[simp]
theorem quotient_carrier : (X.quotient 𝒥 h𝒥).carrier = X.carrier :=
  (rfl)

/-- The structure sheaf of the quotient is `O_X ⧸ 𝒥`. -/
@[simp]
theorem quotient_presheaf : (X.quotient 𝒥 h𝒥).presheaf = 𝒥.quotient.obj :=
  (rfl)

/-- The morphism of presheafed spaces underlying `quotientι`: the identity of the underlying space,
with the projection `O_X ⟶ O_X ⧸ 𝒥` as sheaf map. -/
private noncomputable def quotientιHom :
    (X.quotient 𝒥 h𝒥).toPresheafedSpace ⟶ X.toPresheafedSpace where
  base := 𝟙 (X.quotient 𝒥 h𝒥).carrier
  c := 𝒥.toQuotient.hom

/-- The stalk maps of `quotientιHom` are surjective: every germ of `O_X ⧸ 𝒥` is locally the class
of a section of `O_X`. -/
private theorem stalkMap_surjective_aux (x : X.quotient 𝒥 h𝒥) :
    Function.Surjective ((quotientιHom X 𝒥 h𝒥).stalkMap x) := by
  -- the stalk map is the stalk of the projection followed by the stalk pushforward along the
  -- identity, which is an isomorphism
  have := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing CommRingCat
    (f := 𝟙 (X.quotient 𝒥 h𝒥).carrier) Topology.IsInducing.id 𝒥.quotient.obj x
  exact (ConcreteCategory.bijective_of_isIso
    (TopCat.Presheaf.stalkPushforward CommRingCat (𝟙 (X.quotient 𝒥 h𝒥).carrier)
      𝒥.quotient.obj x)).2.comp (stalkFunctor_map_toQuotient_surjective X 𝒥 x)

/-- The canonical morphism `X.quotient 𝒥 h𝒥 ⟶ X`: the identity on underlying spaces, with the
projection `O_X ⟶ O_X ⧸ 𝒥` as sheaf map. -/
@[expose] noncomputable def quotientι : X.quotient 𝒥 h𝒥 ⟶ X where
  base := 𝟙 (X.quotient 𝒥 h𝒥).carrier
  c := 𝒥.toQuotient.hom
  prop x := by
    have := nontrivial_stalk_quotient h𝒥 x
    exact IsLocalHom.of_surjective _ (stalkMap_surjective_aux X 𝒥 h𝒥 x)

/-- The canonical morphism to `X` is the identity on underlying points. -/
@[simp]
theorem quotientι_base_apply (x : X.quotient 𝒥 h𝒥) : (X.quotientι 𝒥 h𝒥).base x = x :=
  (rfl)

/-- The sheaf map of the canonical morphism to `X` is the projection `O_X ⟶ O_X ⧸ 𝒥`. -/
@[simp]
theorem quotientι_c : (X.quotientι 𝒥 h𝒥).c = 𝒥.toQuotient.hom :=
  (rfl)

/-- **The kernel of the quotient map.** A section of `O_X` maps to zero in `O_X ⧸ 𝒥` exactly when it
is a section of `𝒥`. -/
theorem quotientι_c_app_eq_zero_iff {U : Opens X} {s : X.presheaf.obj (op U)} :
    (X.quotientι 𝒥 h𝒥).c.app (op U) s = 0 ↔ s ∈ 𝒥.sections (op U) :=
  SheafOfModules.Submodule.toQuotient_app_eq_zero_iff 𝒥

/-- The canonical morphism to `X` is surjective on stalks. -/
theorem quotientι_stalkMap_surjective (x : X.quotient 𝒥 h𝒥) :
    Function.Surjective ((X.quotientι 𝒥 h𝒥).stalkMap x) :=
  stalkMap_surjective_aux X 𝒥 h𝒥 x

/-! ### The universal property -/

variable {X 𝒥 h𝒥} {T : LocallyRingedSpace.{u}}

/-- A morphism whose sheaf map kills the sections of `𝒥` has ideal kernel containing `𝒥`. -/
theorem le_idealKernel_c (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    𝒥 ≤ Sheaf.idealKernel
      (⟨g.c⟩ : X.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat g.base).obj T.sheaf) :=
  (Sheaf.le_idealKernel_iff
    (⟨g.c⟩ : X.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat g.base).obj T.sheaf) 𝒥).mpr
    fun U s hs ↦ hg U.unop s ((SheafOfModules.Submodule.mem_sections (R := X.sheaf)).mpr hs)

/-- The morphism of presheafed spaces underlying `quotientLift`. -/
private noncomputable def quotientLiftHom (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    T.toPresheafedSpace ⟶ (X.quotient 𝒥 h𝒥).toPresheafedSpace where
  base := g.base
  c := (𝒥.quotientLift _ (le_idealKernel_c g hg)).hom

/-- The component formula for the sheaf map of `quotientLiftHom g hg ≫ quotientιHom X 𝒥 h𝒥`: the
projection to `O_X ⧸ 𝒥` followed by the lift. -/
private theorem quotientLiftHom_comp_quotientιHom_c_app (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) (U : (Opens X)ᵒᵖ) :
    (quotientLiftHom (h𝒥 := h𝒥) g hg ≫ quotientιHom X 𝒥 h𝒥).c.app U =
      (𝒥.toQuotient ≫ 𝒥.quotientLift _ (le_idealKernel_c g hg)).hom.app U :=
  (rfl)

private theorem quotientLiftHom_comp_quotientιHom_base (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    (quotientLiftHom (h𝒥 := h𝒥) g hg ≫ quotientιHom X 𝒥 h𝒥).base = g.base :=
  Category.comp_id g.base

private theorem quotientLiftHom_comp_quotientιHom (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    quotientLiftHom (h𝒥 := h𝒥) g hg ≫ quotientιHom X 𝒥 h𝒥 = g.toHom := by
  refine PresheafedSpace.ext _ _ (quotientLiftHom_comp_quotientιHom_base g hg)
    (TopCat.Presheaf.ext fun U ↦ ?_)
  -- the sheaf map of the composite is the projection to `O_X ⧸ 𝒥` followed by the lift, i.e. `g.c`
  rw [TopCat.Presheaf.comp_app, Functor.whiskerRight_app, quotientLiftHom_comp_quotientιHom_c_app,
    𝒥.toQuotient_quotientLift, eqToHom_app, eqToHom_map]
  -- the `eqToHom` is between the sections over `(g.base ≫ 𝟙)⁻¹ U` and `g.base⁻¹ U`, which are the
  -- same open by definition of composition in `TopCat`, so it is definitionally the identity
  exact Category.comp_id _

/-- **The universal property of the quotient.** A morphism of locally ringed spaces `g : T ⟶ X`
whose sheaf map kills `𝒥` factors through `X.quotient 𝒥 h𝒥` (`quotientLift_quotientι`), uniquely
(`quotientι_hom_ext`). -/
@[expose] noncomputable def quotientLift (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    T ⟶ X.quotient 𝒥 h𝒥 where
  base := g.base
  c := (𝒥.quotientLift _ (le_idealKernel_c g hg)).hom
  prop x := by
    -- the stalk map of `g` is the surjective stalk map of `quotientι` followed by that of the lift
    have hg' : IsLocalHom
        ((quotientLiftHom (h𝒥 := h𝒥) g hg ≫ quotientιHom X 𝒥 h𝒥).stalkMap x).hom := by
      rw [quotientLiftHom_comp_quotientιHom]
      exact g.prop x
    rw [PresheafedSpace.stalkMap.comp] at hg'
    refine ⟨fun a ha ↦ ?_⟩
    obtain ⟨b, rfl⟩ := stalkMap_surjective_aux X 𝒥 h𝒥 ((quotientLiftHom g hg).base x) a
    exact (hg'.map_nonunit b ha).map _

/-- The lift agrees with the given morphism on underlying spaces. -/
@[simp]
theorem quotientLift_base (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    (quotientLift (h𝒥 := h𝒥) g hg).base = g.base :=
  (rfl)

/-- The sheaf map of the lift is the morphism out of the quotient sheaf induced by the sheaf map
of `g`. -/
@[simp]
theorem quotientLift_c (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    (quotientLift (h𝒥 := h𝒥) g hg).c = (𝒥.quotientLift _ (le_idealKernel_c g hg)).hom :=
  (rfl)

/-- The lift composed with the canonical morphism to `X` is the given morphism. -/
@[reassoc (attr := simp)]
theorem quotientLift_quotientι (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    quotientLift (h𝒥 := h𝒥) g hg ≫ X.quotientι 𝒥 h𝒥 = g :=
  Hom.ext' (quotientLiftHom_comp_quotientιHom g hg)

/-- Morphisms into the quotient agree when they agree after the canonical morphism to `X`. -/
theorem quotientι_hom_ext {f₁ f₂ : T ⟶ X.quotient 𝒥 h𝒥}
    (h : f₁ ≫ X.quotientι 𝒥 h𝒥 = f₂ ≫ X.quotientι 𝒥 h𝒥) : f₁ = f₂ := by
  obtain ⟨⟨b₁, c₁⟩, _⟩ := f₁
  obtain ⟨⟨b₂, c₂⟩, _⟩ := f₂
  -- the canonical morphism is the identity on spaces, so the underlying maps agree
  have hb : b₁ = b₂ := congrArg (fun f ↦ f.base) h
  subst hb
  -- the sheaf maps agree after the projection `O_X ⟶ O_X ⧸ 𝒥`, which is an epimorphism of sheaves
  have h' := congrArg Hom.toHom h
  injection h' with _ hc'
  -- the sheaf map of a composite whose second factor is the identity on spaces is the plain
  -- composite of sheaf maps, since pushforward along the identity is the identity on objects
  have hc : 𝒥.toQuotient.hom ≫ c₁ = 𝒥.toQuotient.hom ≫ c₂ := hc'
  have := 𝒥.quotient_hom_ext (S := (TopCat.Sheaf.pushforward CommRingCat b₁).obj T.sheaf)
    (ψ₁ := ⟨c₁⟩) (ψ₂ := ⟨c₂⟩) (by ext1; exact hc)
  cases this
  rfl

/-- The canonical morphism from the quotient to `X` is a monomorphism. -/
instance : Mono (X.quotientι 𝒥 h𝒥) :=
  ⟨fun _ _ h ↦ quotientι_hom_ext h⟩

/-! ### Uniqueness of the quotient -/

/-- If `g : T ⟶ X` is a homeomorphism on underlying spaces whose kernel is contained in `𝒥`, then a
germ killed by the stalk map of `g` is killed by the stalk map of the quotient morphism. -/
private theorem quotientι_stalkMap_eq_zero_of_stalkMap_eq_zero (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), g.c.app (op U) s = 0 →
      s ∈ 𝒥.sections (op U))
    (hb : IsHomeomorph g.base) {x : T} {b : X.presheaf.stalk (g.base x)}
    (hb0 : g.stalkMap x b = 0) : (X.quotientι 𝒥 h𝒥).stalkMap (g.base x) b = 0 := by
  obtain ⟨W, hxW, s, rfl⟩ := X.presheaf.exists_germ_eq b
  rw [stalkMap_germ_apply] at hb0
  -- the image of `s` vanishes on a neighbourhood `V` of `x`, hence `s` lies in `𝒥` on `g '' V`
  obtain ⟨V, hxV, iV, i0, hV⟩ := T.presheaf.germ_eq (U := (Opens.map g.base).obj W)
    (V := (Opens.map g.base).obj W) x hxW hxW _ 0 (hb0.trans (map_zero _).symm)
  rw [map_zero] at hV
  let W' : Opens X := ⟨g.base '' V, hb.isOpenMap _ V.isOpen⟩
  have hW'W : W' ≤ W := by
    rintro _ ⟨y, hy, rfl⟩
    exact iV.le hy
  have hpre : (Opens.map g.base).obj W' ≤ V := fun y hy ↦ by
    obtain ⟨z, hz, hzy⟩ := hy
    exact hb.injective hzy ▸ hz
  have hs' : g.c.app (op W') (X.presheaf.map (homOfLE hW'W).op s) = 0 := by
    rw [NatTrans.naturality_apply]
    -- the restriction from `g⁻¹ W` to `g⁻¹ W'` factors through `V`
    have h := congrArg (T.presheaf.map (homOfLE hpre).op) hV
    rw [map_zero, ← ConcreteCategory.comp_apply, ← T.presheaf.map_comp] at h
    exact h
  rw [← X.presheaf.germ_res_apply (homOfLE hW'W) _ ⟨x, hxV, rfl⟩]
  refine (stalkMap_germ_apply (X.quotientι 𝒥 h𝒥) W' (g.base x) ⟨x, hxV, rfl⟩ _).trans ?_
  rw [(quotientι_c_app_eq_zero_iff X 𝒥 h𝒥).mpr (hg W' _ hs'), map_zero]

/-- **Uniqueness of the quotient.** A morphism of locally ringed spaces `g : T ⟶ X` which is a
homeomorphism on underlying spaces, is surjective on stalks, and whose sheaf map has kernel exactly
`𝒥`, induces an isomorphism `T ≅ X.quotient 𝒥 h𝒥` over `X`. -/
theorem isIso_quotientLift (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) ↔
      g.c.app (op U) s = 0)
    (hb : IsHomeomorph g.base) (hs : ∀ x, Function.Surjective (g.stalkMap x)) :
    IsIso (quotientLift (h𝒥 := h𝒥) g fun U s ↦ (hg U s).mp) := by
  set φ := quotientLift (h𝒥 := h𝒥) g fun U s ↦ (hg U s).mp
  have hφ : φ ≫ X.quotientι 𝒥 h𝒥 = g := quotientLift_quotientι _ _
  have hstalk (x : T) : IsIso (φ.stalkMap x) := by
    have e1 (b) : φ.stalkMap x ((X.quotientι 𝒥 h𝒥).stalkMap (φ.base x) b) =
        (φ ≫ X.quotientι 𝒥 h𝒥).stalkMap x b := by
      rw [stalkMap_comp]
      rfl
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, ?_⟩
    · -- a germ killed by `φ` comes from a germ killed by `g`, hence killed by `quotientι`
      refine (injective_iff_map_eq_zero (φ.stalkMap x).hom).mpr fun a ha ↦ ?_
      obtain ⟨b, rfl⟩ := quotientι_stalkMap_surjective X 𝒥 h𝒥 (φ.base x) a
      have K := fun b (hb0 : g.stalkMap x b = 0) ↦
        quotientι_stalkMap_eq_zero_of_stalkMap_eq_zero (h𝒥 := h𝒥) g (fun U s ↦ (hg U s).mpr) hb
          hb0
      rw [← hφ] at K
      exact K b ((e1 b).symm.trans ha)
    · -- the stalk maps of `g` are surjective and factor through those of `φ`
      have hsurj : Function.Surjective ((φ ≫ X.quotientι 𝒥 h𝒥).stalkMap x) := by
        rw [hφ]
        exact hs x
      intro c
      obtain ⟨b, rfl⟩ := hsurj c
      exact ⟨_, e1 b⟩
  have : IsOpenImmersion φ := IsOpenImmersion.of_stalk_iso φ hb.isOpenEmbedding
  have : Epi φ.base := (TopCat.epi_iff_surjective _).mpr hb.surjective
  exact IsOpenImmersion.to_iso φ

end AlgebraicGeometry.LocallyRingedSpace
