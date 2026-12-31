/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Ideal.Quotient
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Ideal.Stalk
public import TauCeti.Geometry.RingedSpace.PresheafedSpace.Stalks
public import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Basic

/-!
# The quotient of a locally ringed space by an ideal sheaf

Let `X` be a locally ringed space and `𝒥 ⊆ O_X` an ideal sheaf. The support `X.support 𝒥` of `𝒥`
is the closed set of points near which `𝒥` is nowhere the unit ideal (`isClosed_support`), that
is, the points at which the stalk of `𝒥` is a proper ideal
(`mem_support_iff_stalkIdeal_ne_top`). It is the support of the quotient sheaf `O_X ⧸ 𝒥`
(`SheafOfModules.Submodule.quotient`), whose stalks there are local rings
(`nontrivial_stalk_quotient_iff`, `isLocalRing_stalk_quotient`), and it is all of `X` exactly when
`𝒥` is a proper ideal over every nonempty open set (`support_eq_univ_iff`). A morphism
`g : T ⟶ X` which is inducing on points and kills only sections of `𝒥` detects `𝒥` on germs: a
section of `O_X` whose image has zero germ at `x` lies in `𝒥` near `g x`
(`exists_map_mem_sections_of_germ_eq_zero`). If such a `g`, surjective on stalks, factors as
`φ ≫ ι` through a morphism `ι` which kills `𝒥` and is surjective on stalks, and `φ` is a
homeomorphism on points, then `φ` is an isomorphism (`isIso_of_comp_eq_of_isHomeomorph`).

Suppose now that `𝒥` is a proper ideal over every nonempty open set. Then the quotient sheaf
`O_X ⧸ 𝒥` on the underlying space of `X` has local stalks, and `X.quotient 𝒥 h𝒥 = (X, O_X ⧸ 𝒥)` is
a locally ringed space with a morphism `X.quotientι 𝒥 h𝒥 : X.quotient 𝒥 h𝒥 ⟶ X` which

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
`X_𝒥 = (X, O_X ⧸ 𝒥)` underlying the thickenings of `X`. For an ideal sheaf with arbitrary support,
the closed subspace is `AlgebraicGeometry.LocallyRingedSpace.closedSubspace`, on the support.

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

/-! ### The support of an ideal sheaf -/

/-- The support of an ideal sheaf `𝒥`: the points `x` such that `𝒥` is not the unit ideal over any
open neighbourhood of `x`. It is the support of `O_X ⧸ 𝒥` (`nontrivial_stalk_quotient_iff`) and
the underlying set of the closed subspace cut out by `𝒥`. -/
def support : Set X :=
  {x | ∀ U : Opens X, x ∈ U → 𝒥.sections (op U) ≠ ⊤}

variable {X 𝒥}

theorem mem_support_iff {x : X} :
    x ∈ X.support 𝒥 ↔ ∀ U : Opens X, x ∈ U → 𝒥.sections (op U) ≠ ⊤ :=
  Iff.rfl

/-- The support of an ideal sheaf is closed: if `𝒥` is the unit ideal over an open set `U`, the
points of `U` lie outside the support. -/
theorem isClosed_support : IsClosed (X.support 𝒥) := by
  refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_)
  simp only [Set.mem_compl_iff, mem_support_iff, not_forall, not_not] at hx
  obtain ⟨U, hxU, hU⟩ := hx
  exact ⟨U, fun y hyU hy ↦ hy U hyU hU, U.isOpen, hxU⟩

/-- The support of `𝒥` is everything exactly when `𝒥` is a proper ideal over every nonempty open
set, the hypothesis of `AlgebraicGeometry.LocallyRingedSpace.quotient`. -/
theorem support_eq_univ_iff :
    X.support 𝒥 = Set.univ ↔ ∀ U : Opens X, 𝒥.sections (op U) = ⊤ → U = ⊥ := by
  refine ⟨fun h U hU ↦ ?_, fun h ↦ Set.eq_univ_of_forall fun x U hxU hU ↦ ?_⟩
  · exact le_bot_iff.mp fun x hxU ↦ ((h ▸ Set.mem_univ x : x ∈ X.support 𝒥) U hxU hU).elim
  · have := h U hU
    subst this
    exact hxU

/-- **The support of the quotient sheaf.** The stalk of `O_X ⧸ 𝒥` at `x` is nonzero exactly when
`x` lies in the support of `𝒥`. -/
theorem nontrivial_stalk_quotient_iff (x : X) :
    Nontrivial (TopCat.Presheaf.stalk (C := CommRingCat) 𝒥.quotient.obj x) ↔ x ∈ X.support 𝒥 := by
  refine ⟨fun h U hxU hU ↦ ?_, fun hx ↦ ⟨⟨1, 0, fun h ↦ ?_⟩⟩⟩
  · -- `1` lies in `𝒥` over `U`, so it maps to zero in `O_X ⧸ 𝒥` over `U` and its germ vanishes
    have h1 : 𝒥.toQuotient.hom.app (op U) 1 = 0 :=
      (SheafOfModules.Submodule.toQuotient_app_eq_zero_iff 𝒥).mpr ((Ideal.eq_top_iff_one _).mp hU)
    rw [map_one] at h1
    have h0 := congrArg (TopCat.Presheaf.germ (C := CommRingCat) 𝒥.quotient.obj U x hxU) h1
    rw [map_one, map_zero] at h0
    exact one_ne_zero h0
  · -- the germs of `1` and `0` agree, so `1` maps to zero in the quotient over a neighbourhood `W`
    obtain ⟨W, hxW, i, j, hW⟩ := TopCat.Presheaf.germ_eq (C := CommRingCat) 𝒥.quotient.obj x
      (U := ⊤) (V := ⊤) trivial trivial 1 0 (by rw [map_one, map_zero]; exact h)
    have h1 : 𝒥.toQuotient.hom.app (op W) 1 = 0 := by
      rw [map_one]
      simpa using hW
    exact hx W hxW ((Ideal.eq_top_iff_one _).mpr
      ((SheafOfModules.Submodule.toQuotient_app_eq_zero_iff 𝒥).mp h1))

/-- **The support on stalks.** A point lies in the support of `𝒥` exactly when the stalk of `𝒥`
there is a proper ideal of `O_{X,x}`. -/
theorem mem_support_iff_stalkIdeal_ne_top {x : X} :
    x ∈ X.support 𝒥 ↔ 𝒥.stalkIdeal (R := X.sheaf) x ≠ ⊤ := by
  refine ⟨fun hx h ↦ ?_, fun h U hxU hU ↦ h ?_⟩
  · -- `1` is the germ of a section `s` of `𝒥`, so `s` restricts to `1` on a neighbourhood `W`
    obtain ⟨U, hxU, s, hs, hs1⟩ :=
      SheafOfModules.Submodule.mem_stalkIdeal_iff.mp ((Ideal.eq_top_iff_one _).mp h)
    obtain ⟨W, hxW, i, j, hW⟩ := TopCat.Presheaf.germ_eq X.presheaf x hxU hxU s 1
      (hs1.trans (map_one _).symm)
    refine hx W hxW ((Ideal.eq_top_iff_one _).mpr ?_)
    have h₁ := SheafOfModules.Submodule.map_sections_le 𝒥 i.op (Ideal.mem_map_of_mem _ hs)
    rwa [show X.sheaf.obj.map i.op s = 1 from hW.trans (map_one _)] at h₁
  · have h₁ := SheafOfModules.Submodule.germ_mem_stalkIdeal (N := 𝒥)
      ((Ideal.eq_top_iff_one _).mp hU) hxU
    rwa [map_one, ← Ideal.eq_top_iff_one] at h₁

/-- The stalks of `O_X ⧸ 𝒥` at the points of the support of `𝒥` are local rings: they are nonzero
quotients of the local rings `O_{X,x}`. -/
theorem isLocalRing_stalk_quotient {x : X} (hx : x ∈ X.support 𝒥) :
    IsLocalRing (TopCat.Presheaf.stalk (C := CommRingCat) 𝒥.quotient.obj x) :=
  have := (nontrivial_stalk_quotient_iff x).mpr hx
  have : IsLocalRing ((TopCat.Presheaf.stalkFunctor CommRingCat x).obj X.sheaf.obj) :=
    X.isLocalRing x
  IsLocalRing.of_surjective' _ (stalkFunctor_map_toQuotient_surjective X 𝒥 x)

/-! ### Morphisms with kernel inside `𝒥` -/

/-- Let `g : T ⟶ X` be inducing on points, with every section of `O_X` killed by its sheaf map a
section of `𝒥`. If the image under `g` of a section `s` of `O_X` over `W` has zero germ at `x`, then
`s` lies in `𝒥` on an open neighbourhood `W' ⊆ W` of `g x`. -/
theorem exists_map_mem_sections_of_germ_eq_zero {T : LocallyRingedSpace.{u}} (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), g.c.app (op U) s = 0 →
      s ∈ 𝒥.sections (op U))
    (hb : Topology.IsInducing g.base) {W : Opens X} {x : T} (hxW : g.base x ∈ W)
    {s : X.presheaf.obj (op W)}
    (hs : T.presheaf.germ ((Opens.map g.base).obj W) x hxW (g.c.app (op W) s) = 0) :
    ∃ (W' : Opens X) (h : W' ≤ W), g.base x ∈ W' ∧
      X.presheaf.map (homOfLE h).op s ∈ 𝒥.sections (op W') := by
  -- the image of `s` vanishes on a neighbourhood `V` of `x`, which is the preimage of an open `W''`
  obtain ⟨V, hxV, iV, i0, hV⟩ := T.presheaf.germ_eq (U := (Opens.map g.base).obj W)
    (V := (Opens.map g.base).obj W) x hxW hxW _ 0 (hs.trans (map_zero _).symm)
  rw [map_zero] at hV
  obtain ⟨W'', hW'', hpre⟩ := hb.isOpen_iff.mp V.isOpen
  let W' : Opens X := ⟨W'', hW''⟩ ⊓ W
  have hpreV : (Opens.map g.base).obj W' ≤ V := fun y hy ↦ by
    rw [← SetLike.mem_coe, ← hpre]
    exact hy.1
  refine ⟨W', inf_le_right, ⟨(hpre.symm ▸ hxV : x ∈ g.base ⁻¹' W''), hxW⟩, hg W' _ ?_⟩
  rw [NatTrans.naturality_apply]
  -- the restriction from `g⁻¹ W` to `g⁻¹ W'` factors through `V`
  have h := congrArg (T.presheaf.map (homOfLE hpreV).op) hV
  rw [map_zero, ← ConcreteCategory.comp_apply, ← T.presheaf.map_comp] at h
  exact h

/-- Let `φ : T ⟶ Y` and `ι : Y ⟶ X` be morphisms of locally ringed spaces, where `ι` kills `𝒥` and
`φ ≫ ι` is inducing on points and kills only sections of `𝒥`. Then every germ killed by the stalk
map of `φ ≫ ι` at `x` is killed by the stalk map of `ι` at `φ x`. -/
theorem stalkMap_eq_zero_of_stalkMap_comp_eq_zero {T Y : LocallyRingedSpace.{u}} (φ : T ⟶ Y)
    (ι : Y ⟶ X)
    (hι : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      ι.c.app (op U) s = 0)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), (φ ≫ ι).c.app (op U) s = 0 →
      s ∈ 𝒥.sections (op U))
    (hb : Topology.IsInducing (φ ≫ ι).base) (x : T) (b : X.presheaf.stalk ((φ ≫ ι).base x))
    (hb0 : (φ ≫ ι).stalkMap x b = 0) : ι.stalkMap (φ.base x) b = 0 := by
  -- `b` is the germ of a section lying in `𝒥` near `(φ ≫ ι) x`, which `ι` kills
  obtain ⟨W, hxW, s, rfl⟩ := X.presheaf.exists_germ_eq b
  rw [stalkMap_germ_apply] at hb0
  obtain ⟨W', hW'W, hxW', hs⟩ := exists_map_mem_sections_of_germ_eq_zero _ hg hb hxW hb0
  rw [← X.presheaf.germ_res_apply (homOfLE hW'W) _ hxW']
  refine (stalkMap_germ_apply ι W' (φ.base x) hxW' _).trans ?_
  rw [hι W' _ hs, map_zero]

/-- Let `φ : T ⟶ Y` and `ι : Y ⟶ X` be morphisms of locally ringed spaces with `φ ≫ ι = g`, where
`ι` kills `𝒥` and is surjective on stalks, and `g` is inducing on points, kills only sections of `𝒥`
and is surjective on stalks. If `φ` is a homeomorphism on points, it is an isomorphism: its stalk
maps are bijective, so it is an open immersion, and it is surjective on points. -/
theorem isIso_of_comp_eq_of_isHomeomorph {T Y : LocallyRingedSpace.{u}} (φ : T ⟶ Y) (ι : Y ⟶ X)
    (g : T ⟶ X) (hφ : φ ≫ ι = g)
    (hι : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      ι.c.app (op U) s = 0)
    (hιs : ∀ y, Function.Surjective (ι.stalkMap y))
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), g.c.app (op U) s = 0 →
      s ∈ 𝒥.sections (op U))
    (hb : Topology.IsInducing g.base) (hs : ∀ x, Function.Surjective (g.stalkMap x))
    (hφb : IsHomeomorph φ.base) : IsIso φ := by
  subst hφ
  have hstalk (x : T) : IsIso (φ.stalkMap x) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (stalkMap_bijective_of_comp φ ι x (hιs _) (hs x)
        (stalkMap_eq_zero_of_stalkMap_comp_eq_zero φ ι hι hg hb x))
  have : IsOpenImmersion φ := IsOpenImmersion.of_stalk_iso φ hφb.isOpenEmbedding
  have : Epi φ.base := (TopCat.epi_iff_surjective _).mpr hφb.surjective
  exact IsOpenImmersion.to_iso φ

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
  isLocalRing x := isLocalRing_stalk_quotient (support_eq_univ_iff.mpr h𝒥 ▸ Set.mem_univ x)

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

/-- The stalk maps of `quotientιHom` are surjective: it is the identity on spaces and its sheaf
map, the projection `O_X ⟶ O_X ⧸ 𝒥`, is locally surjective. -/
private theorem stalkMap_surjective_aux (x : X.quotient 𝒥 h𝒥) :
    Function.Surjective ((quotientιHom X 𝒥 h𝒥).stalkMap x) :=
  PresheafedSpace.stalkMap_surjective_of_isInducing_of_isLocallySurjective _
    Topology.IsInducing.id (SheafOfModules.Submodule.isLocallySurjective_toQuotient 𝒥) x

/-- The canonical morphism `X.quotient 𝒥 h𝒥 ⟶ X`: the identity on underlying spaces, with the
projection `O_X ⟶ O_X ⧸ 𝒥` as sheaf map. -/
@[expose] noncomputable def quotientι : X.quotient 𝒥 h𝒥 ⟶ X where
  base := 𝟙 (X.quotient 𝒥 h𝒥).carrier
  c := 𝒥.toQuotient.hom
  prop x := by
    have := (nontrivial_stalk_quotient_iff (X := X) (𝒥 := 𝒥) x).mpr
      (support_eq_univ_iff.mpr h𝒥 ▸ Set.mem_univ x)
    exact IsLocalHom.of_surjective _ (stalkMap_surjective_aux X 𝒥 h𝒥 x)

/-- The morphism of presheafed spaces underlying `quotientι` is `quotientιHom`. -/
private theorem quotientι_toHom : (X.quotientι 𝒥 h𝒥).toHom = quotientιHom X 𝒥 h𝒥 :=
  (rfl)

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
    Function.Surjective ((X.quotientι 𝒥 h𝒥).stalkMap x) := by
  dsimp only [Hom.stalkMap, Hom.toShHom, InducedCategory.homMk_hom]
  rw [quotientι_toHom]
  exact stalkMap_surjective_aux X 𝒥 h𝒥 x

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

/-- A composite with `quotientιHom`, which is the identity on underlying spaces, has the same
underlying map, and its sheaf map is the projection `O_X ⟶ O_X ⧸ 𝒥` followed by the sheaf map of
the first factor. This holds by definition: the composite `f.base ≫ 𝟙` in `TopCat` is `f.base`, and
pushforward along it agrees with pushforward along `f.base` on objects. All later identifications of
composites with `quotientιHom` go through this lemma. -/
private theorem comp_quotientιHom (f : T.toPresheafedSpace ⟶ (X.quotient 𝒥 h𝒥).toPresheafedSpace) :
    f ≫ quotientιHom X 𝒥 h𝒥 = { base := f.base, c := 𝒥.toQuotient.hom ≫ f.c } :=
  (rfl)

private theorem quotientLiftHom_comp_quotientιHom (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    quotientLiftHom (h𝒥 := h𝒥) g hg ≫ quotientιHom X 𝒥 h𝒥 = g.toHom := by
  -- the sheaf map of the composite is the projection to `O_X ⧸ 𝒥` followed by the lift, i.e. `g.c`
  have hc : 𝒥.toQuotient.hom ≫ (𝒥.quotientLift _ (le_idealKernel_c g hg)).hom = g.c := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, 𝒥.toQuotient_quotientLift]
  rw [comp_quotientιHom]
  exact congrArg (PresheafedSpace.Hom.mk g.base) hc

/-- **The universal property of the quotient.** A morphism of locally ringed spaces `g : T ⟶ X`
whose sheaf map kills `𝒥` factors through `X.quotient 𝒥 h𝒥` (`quotientLift_quotientι`), uniquely
(`quotientι_hom_ext`). -/
@[expose] noncomputable def quotientLift (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    T ⟶ X.quotient 𝒥 h𝒥 where
  base := g.base
  c := (𝒥.quotientLift _ (le_idealKernel_c g hg)).hom
  -- the stalk map of `g` is the surjective stalk map of `quotientι` followed by that of the lift
  prop x := by
    exact isLocalHom_stalkMap_of_comp_eq_of_surjective (quotientLiftHom g hg) (X.quotientι 𝒥 h𝒥) g
      (quotientLiftHom_comp_quotientιHom g hg) x (quotientι_stalkMap_surjective X 𝒥 h𝒥 _)

/-- The morphism of presheafed spaces underlying `quotientLift` is `quotientLiftHom`. -/
private theorem quotientLift_toHom (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    (quotientLift (h𝒥 := h𝒥) g hg).toHom = quotientLiftHom g hg :=
  (rfl)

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
  Hom.ext' (by
    rw [comp_toHom, quotientLift_toHom, quotientι_toHom]
    exact quotientLiftHom_comp_quotientιHom g hg)

/-- Morphisms into the quotient agree when they agree after the canonical morphism to `X`. -/
theorem quotientι_hom_ext {f₁ f₂ : T ⟶ X.quotient 𝒥 h𝒥}
    (h : f₁ ≫ X.quotientι 𝒥 h𝒥 = f₂ ≫ X.quotientι 𝒥 h𝒥) : f₁ = f₂ := by
  obtain ⟨⟨b₁, c₁⟩, _⟩ := f₁
  obtain ⟨⟨b₂, c₂⟩, _⟩ := f₂
  -- composing with `quotientι` keeps the underlying map and precomposes the sheaf map with the
  -- projection `O_X ⟶ O_X ⧸ 𝒥`
  have h' := congrArg Hom.toHom h
  rw [comp_toHom, comp_toHom, quotientι_toHom, comp_quotientιHom, comp_quotientιHom] at h'
  injection h' with hb hc
  subst hb
  -- the projection `O_X ⟶ O_X ⧸ 𝒥` is an epimorphism of sheaves
  have := 𝒥.quotient_hom_ext (S := (TopCat.Sheaf.pushforward CommRingCat b₁).obj T.sheaf)
    (ψ₁ := ⟨c₁⟩) (ψ₂ := ⟨c₂⟩) (by ext1; exact eq_of_heq hc)
  cases this
  rfl

/-- The canonical morphism from the quotient to `X` is a monomorphism. -/
instance : Mono (X.quotientι 𝒥 h𝒥) :=
  ⟨fun _ _ h ↦ quotientι_hom_ext h⟩

/-! ### Uniqueness of the quotient -/

/-- **Uniqueness of the quotient.** A morphism of locally ringed spaces `g : T ⟶ X` which is a
homeomorphism on underlying spaces, is surjective on stalks, and whose sheaf map has kernel exactly
`𝒥`, induces an isomorphism `T ≅ X.quotient 𝒥 h𝒥` over `X`. -/
theorem isIso_quotientLift (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) ↔
      g.c.app (op U) s = 0)
    (hb : IsHomeomorph g.base) (hs : ∀ x, Function.Surjective (g.stalkMap x)) :
    IsIso (quotientLift (h𝒥 := h𝒥) g fun U s ↦ (hg U s).mp) :=
  isIso_of_comp_eq_of_isHomeomorph _ (X.quotientι 𝒥 h𝒥) g (quotientLift_quotientι _ _)
    (fun _ _ ↦ (quotientι_c_app_eq_zero_iff X 𝒥 h𝒥).mpr) (quotientι_stalkMap_surjective X 𝒥 h𝒥)
    (fun U s ↦ (hg U s).mpr) hb.isInducing hs hb

/-- A morphism to the quotient is an open immersion if its composite with the projection
is an open embedding on points and induces the prescribed quotients on stalks. -/
theorem isOpenImmersion_of_comp_quotientι_eq (g : T ⟶ X)
    (hb : Topology.IsOpenEmbedding g.base) (hs : ∀ y, Function.Surjective (g.stalkMap y))
    (hk : ∀ y, RingHom.ker (g.stalkMap y).hom = 𝒥.stalkIdeal (R := X.sheaf) (g.base y))
    (φ : T ⟶ X.quotient 𝒥 h𝒥) (e : φ ≫ X.quotientι 𝒥 h𝒥 = g) :
    IsOpenImmersion φ := by
  subst g
  let ι := X.quotientι 𝒥 h𝒥
  -- The quotient projection is the identity on points.
  refine IsOpenImmersion.of_stalk_iso φ hb (stalk_iso := fun y ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (stalkMap_bijective_of_comp φ ι y
        (quotientι_stalkMap_surjective _ _ _ _) (hs y) ?_))
  intro b hb
  obtain ⟨U, hy, s, hs, rfl⟩ :=
    SheafOfModules.Submodule.mem_stalkIdeal_iff.mp ((hk y).le (RingHom.mem_ker.mpr hb))
  refine (stalkMap_germ_apply ι U (φ.base y) hy s).trans ?_
  rw [(quotientι_c_app_eq_zero_iff _ _ _).mpr hs, map_zero]

end AlgebraicGeometry.LocallyRingedSpace
