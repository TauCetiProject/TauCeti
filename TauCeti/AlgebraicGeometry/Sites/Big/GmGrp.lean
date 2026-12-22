/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
public import TauCeti.CategoryTheory.Sites.AbelianSheafToGrpSheaf
public import TauCeti.CategoryTheory.Sites.Over.Basic

/-!
# The multiplicative group as a sheaf of groups on a big site

The abelian sheaf `AlgebraicGeometry.Scheme.Gm S`, the multiplicative group `T ↦ Γ(T, 𝒪_T)ˣ` on
the big fpqc site of a scheme `S`, is a sheaf for every topology `J` coarser than the fpqc
topology. This file records it as a sheaf of groups on the big `J`-site, the form in which it acts
on torsors (`CategoryTheory.Sheaf.Torsor`), and identifies its sections over an `S`-scheme `T`
with the units of `Γ(T, 𝒪_T)`, the restriction maps being the maps of units induced by pullback
of functions.

## Main declarations

* `AlgebraicGeometry.Scheme.isSheaf_Gm_of_le`: `𝔾_m` is a sheaf for every topology coarser than
  the fpqc topology.
* `AlgebraicGeometry.Scheme.GmGrp S J hJ`: `𝔾_m` as a sheaf of groups on the big `J`-site of `S`.
* `AlgebraicGeometry.Scheme.GmGrpObjEquiv`: its sections over `T` are the units of `Γ(T, 𝒪_T)`.
* `AlgebraicGeometry.Scheme.GmULift`: the multiplicative group as an abelian sheaf with coefficients
  in the object universe of the big site.
-/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u}) {J : GrothendieckTopology Scheme.{u}}

/-- The abelian sheaf `𝔾_m : T ↦ Γ(T, 𝒪_T)ˣ` on the big fpqc site of `S` is a sheaf for every
topology coarser than the fpqc topology. -/
lemma isSheaf_Gm_of_le (hJ : J ≤ fpqcTopology) : Presheaf.IsSheaf (J.over S) (Gm S).obj :=
  fun E ↦ Presieve.isSheaf_of_le _ (GrothendieckTopology.over_mono hJ S) ((Gm S).property E)

variable (J) in
/-- The multiplicative group `𝔾_m : T ↦ Γ(T, 𝒪_T)ˣ` as a sheaf of groups on the big site of `S`
for a topology `J` coarser than the fpqc topology. -/
-- An abbreviation, so that statements about its sections see the sheaf of groups underlying the
-- abelian sheaf `Gm S` (`GmGrpObjEquiv`).
noncomputable abbrev GmGrp (hJ : J ≤ fpqcTopology) : Sheaf (J.over S) GrpCat.{u} :=
  (abelianSheafToGrpSheaf (J.over S)).obj ⟨(Gm S).obj, isSheaf_Gm_of_le S hJ⟩

variable {S} {hJ : J ≤ fpqcTopology}

/-- The sections of `𝔾_m` over an `S`-scheme `T` are the units of `Γ(T, 𝒪_T)`. -/
noncomputable def GmGrpObjEquiv (T : Over S) : Γ(T.left, ⊤)ˣ ≃* (GmGrp S J hJ).obj.obj (op T) :=
  (MulEquiv.multiplicativeAdditive _).symm.trans
    (abelianSheafToGrpSheafObjEquiv ⟨(Gm S).obj, isSheaf_Gm_of_le S hJ⟩ (op T))

/-- The global unit represents the corresponding section of the underlying group sheaf. -/
theorem GmGrpObjEquiv_apply (T : Over S) (r : Γ(T.left, ⊤)ˣ) :
    GmGrpObjEquiv (hJ := hJ) T r =
      abelianSheafToGrpSheafObjEquiv ⟨(Gm S).obj, isSheaf_Gm_of_le S hJ⟩ (op T)
        (.ofAdd (.ofMul r)) := (rfl)

/-- The restriction maps of `𝔾_m` are the maps of units induced by pullback of functions. -/
@[simp]
lemma GmGrp_map_GmGrpObjEquiv {T T' : Over S} (f : T ⟶ T') (a : Γ(T'.left, ⊤)ˣ) :
    (GmGrp S J hJ).obj.map f.op (GmGrpObjEquiv T' a) =
      GmGrpObjEquiv T (Units.map f.left.appTop.hom a) :=
  abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv _ _ _

variable (hJ) in
/-- The nth-power endomorphism of the multiplicative group sheaf on the big site. -/
noncomputable def gmGrpPowHom (n : ℕ) : GmGrp S J hJ ⟶ GmGrp S J hJ :=
  (abelianSheafToGrpSheaf (J.over S)).map
    (ObjectProperty.homMk (powHom S n).hom)

variable (hJ) in
@[simp]
lemma gmGrpPowHom_hom_app (n : ℕ) (T : (Over S)ᵒᵖ) (g : (GmGrp S J hJ).obj.obj T) :
    (gmGrpPowHom hJ n).hom.app T g = g ^ n := by
  obtain ⟨a, rfl⟩ := (GmGrpObjEquiv (hJ := hJ) T.unop).surjective g
  cases T with | op T =>
  rw [← map_pow, GmGrpObjEquiv_apply, GmGrpObjEquiv_apply, gmGrpPowHom,
    abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv, ObjectProperty.homMk_hom]
  -- What remains is `powHom_app_apply` under the group equivalence. It cannot be used to rewrite:
  -- `Multiplicative.ofAdd` tags the type `Additive Γ(T.left, ⊤)ˣ`, while `Multiplicative.toAdd`
  -- removes the tag from the sections of `Gm S`, which are that type only after unfolding `Gm`,
  -- so `toAdd_ofAdd` does not match syntactically.
  exact congrArg (fun x ↦ abelianSheafToGrpSheafObjEquiv
    ⟨(Gm S).obj, isSheaf_Gm_of_le S hJ⟩ (op T) (.ofAdd x))
    (powHom_app_apply S n T (Additive.ofMul a))

variable (hJ) in
/-- The power homomorphism is obtained by restricting the abelian power map to the big
site with topology `J` and passing to sheaves of groups. -/
lemma gmGrpPowHom_eq_map_powHom [(𝟭 (Over S)).IsContinuous (J.over S) (fpqcTopology.over S)]
    (n : ℕ) : gmGrpPowHom hJ n = (abelianSheafToGrpSheaf (J.over S)).map
      (((𝟭 (Over S)).sheafPushforwardContinuous AddCommGrpCat.{u} (J.over S)
        (fpqcTopology.over S)).map (powHom S n)) := by
  rw [gmGrpPowHom]
  -- Pushforward along `𝟭` is precomposition with `𝟭.op`, so it leaves the values of the sheaf
  -- `Gm S` and of `powHom S n` unchanged, and both sides agree definitionally. No rewrite applies:
  -- the sheaves on the two sides are different terms, so the identification changes the type of
  -- the morphism.
  rfl

/-- The multiplicative group on the big `J`-site, with coefficients in the object universe. -/
noncomputable def GmULift (S : Scheme.{u}) (J : GrothendieckTopology Scheme.{u})
    (hJ : J ≤ fpqcTopology) : Sheaf (J.over S) AddCommGrpCat.{u + 1} :=
  (sheafCompose _ AddCommGrpCat.uliftFunctor.{u + 1}).obj
    ⟨(Gm S).obj, isSheaf_Gm_of_le S hJ⟩

/-- Sections of the lifted multiplicative group are lifted units, written additively. -/
noncomputable def GmULiftObjEquiv (T : Over S) :
    ULift.{u + 1} (Additive Γ(T.left, ⊤)ˣ) ≃+ (GmULift S J hJ).obj.obj (op T) :=
  AddEquiv.refl _

/-- Restriction of lifted units is given by pullback of functions. -/
@[simp]
lemma GmULift_map_GmULiftObjEquiv {T T' : Over S} (f : T ⟶ T')
    (a : ULift.{u + 1} (Additive Γ(T'.left, ⊤)ˣ)) :
    (GmULift S J hJ).obj.map f.op (GmULiftObjEquiv T' a) =
      GmULiftObjEquiv T (ULift.up (Additive.ofMul (Units.map f.left.appTop.hom a.down.toMul))) :=
  (rfl)

/-- The lifted multiplicative group sheaf agrees with the group underlying the lifted abelian
sheaf of units. -/
noncomputable def GmULiftGrpIso (S : Scheme.{u}) (J : GrothendieckTopology Scheme.{u})
    (hJ : J ≤ fpqcTopology) :
    (sheafCompose (J.over S) GrpCat.uliftFunctor.{u + 1, u}).obj (GmGrp S J hJ) ≅
      (abelianSheafToGrpSheaf (J.over S)).obj (GmULift S J hJ) :=
  (abelianSheafToGrpSheafUliftIso (J.over S)).app ⟨(Gm S).obj, isSheaf_Gm_of_le S hJ⟩

/-- The group-sheaf comparison sends a lifted unit to the same unit written additively and
then presented multiplicatively. -/
@[simp]
lemma GmULiftGrpIso_hom_app (T : Over S) (a : Γ(T.left, ⊤)ˣ) :
    -- Use the normal form of the section map's source and target for simp matching.
    (show GrpCat.uliftFunctor.{u + 1, u}.obj ((GmGrp S J hJ).obj.obj (op T)) →*
      ((abelianSheafToGrpSheaf (J.over S)).obj (GmULift S J hJ)).obj.obj (op T) from
      ((GmULiftGrpIso S J hJ).hom.hom.app (op T)).hom)
        (ULift.up (GmGrpObjEquiv (hJ := hJ) T a)) =
      abelianSheafToGrpSheafObjEquiv (GmULift S J hJ) (op T)
        (.ofAdd (GmULiftObjEquiv T (ULift.up (.ofMul a)))) := by
  rw [GmGrpObjEquiv_apply]
  -- Use the definitional equality with the general comparison: `GmULift` is obtained by
  -- `sheafCompose` and `GmULiftObjEquiv` is `AddEquiv.refl` on its lifted section type.
  exact abelianSheafToGrpSheafUliftIso_hom_app_hom_app ⟨(Gm S).obj, isSheaf_Gm_of_le S hJ⟩
    (op T) (.ofAdd (.ofMul a))

/-- The inverse group-sheaf comparison returns the lifted multiplicative section. -/
@[simp]
lemma GmULiftGrpIso_inv_app (T : Over S) (a : Γ(T.left, ⊤)ˣ) :
    -- Use the normal form of the section map's source and target for simp matching.
    (show ((abelianSheafToGrpSheaf (J.over S)).obj (GmULift S J hJ)).obj.obj (op T) →*
      GrpCat.uliftFunctor.{u + 1, u}.obj ((GmGrp S J hJ).obj.obj (op T)) from
      ((GmULiftGrpIso S J hJ).inv.hom.app (op T)).hom)
        (abelianSheafToGrpSheafObjEquiv (GmULift S J hJ) (op T)
          (.ofAdd (GmULiftObjEquiv T (ULift.up (.ofMul a))))) =
      ULift.up (GmGrpObjEquiv (hJ := hJ) T a) := by
  rw [GmGrpObjEquiv_apply]
  -- As for the forward map, `GmULiftObjEquiv` is definitionally the identity on lifted sections.
  exact abelianSheafToGrpSheafUliftIso_inv_app_hom_app ⟨(Gm S).obj, isSheaf_Gm_of_le S hJ⟩
    (op T) (.ofAdd (.ofMul a))

end AlgebraicGeometry.Scheme
