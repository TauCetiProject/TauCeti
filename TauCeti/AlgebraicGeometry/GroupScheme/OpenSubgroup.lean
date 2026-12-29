/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Monoidal.Grp.Subobject
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.AlgebraicGeometry.Morphisms.OverTensorUnit

/-!
# Open subgroup schemes

Let `G` be a group scheme over a scheme `S`. An open subscheme `U` of `G` is a subgroup scheme when
the products and inverses of `T`-valued points of `U` are again points of `U`, and the unit section
lands in `U` (`CategoryTheory.Grp.IsOpenSubgroup`). The group law of `G` then restricts to `U`,
giving a group scheme `G.openSubgroup hU` with a homomorphism `G.openSubgroupι hU` to `G`. A
morphism to `G` factors through it exactly when its image lies in `U`.

Over a connected base, a connected component of `G` that meets the unit section is an open subgroup
scheme as soon as it is open and its fibre square over `S` is connected
(`CategoryTheory.Grp.isOpenSubgroup_of_eq_connectedComponent`).

## Main declarations

* `CategoryTheory.Grp.IsOpenSubgroup`: the condition on an open subscheme.
* `CategoryTheory.Grp.openSubgroup`, `CategoryTheory.Grp.openSubgroupι`: the group scheme and its
  inclusion.
* `CategoryTheory.Grp.openSubgroupLiftOfRange`, `CategoryTheory.Grp.openSubgroupLift`:
  factorization of morphisms and of homomorphisms.
* `CategoryTheory.Grp.isOpenSubgroup_of_eq_connectedComponent`: the connected component of the unit
  section.
* `CategoryTheory.Grp.isOpenSubgroup_range`: the image of a homomorphism, when it is open.
* `CategoryTheory.Grp.isIso_of_isOpenImmersion_of_surjective`: a surjective homomorphism that is an
  open immersion is an isomorphism.

## References

* M. Demazure and A. Grothendieck, *Schémas en groupes I* (SGA 3), Exposé VI_A, 2.1.1 and 2.3.1.
-/

public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace CategoryTheory.Grp

universe u

noncomputable section

variable {S : Scheme.{u}} (G : Grp (Over S))

/-- An open subscheme `U` of a group scheme `G` is an open subgroup scheme if the unit section lands
in `U` and the `T`-valued points of `U` are stable under products and inverses, for every scheme `T`
over the base. -/
structure IsOpenSubgroup (U : G.X.left.Opens) : Prop where
  /-- The unit section lands in `U`. -/
  range_one_subset : Set.range η[G.X].left ⊆ U
  /-- Products of points of `U` are points of `U`. -/
  range_mul_subset {T : Over S} {a b : T ⟶ G.X} (ha : Set.range a.left ⊆ U)
    (hb : Set.range b.left ⊆ U) : Set.range (a * b).left ⊆ U
  /-- Inverses of points of `U` are points of `U`. -/
  range_inv_subset {T : Over S} {a : T ⟶ G.X} (ha : Set.range a.left ⊆ U) :
    Set.range a⁻¹.left ⊆ U

private abbrev openOver (U : G.X.left.Opens) : Over S := Over.mk (U.ι ≫ G.X.hom)

private abbrev openOverι (U : G.X.left.Opens) : G.openOver U ⟶ G.X := Over.homMk U.ι

private instance (U : G.X.left.Opens) : Mono (G.openOverι U) := Over.mono_of_mono_left _

private instance (U : G.X.left.Opens) : IsOpenImmersion (G.openOverι U).left :=
  inferInstanceAs (IsOpenImmersion U.ι)

private theorem range_openOverι (U : G.X.left.Opens) : Set.range (G.openOverι U).left = U :=
  U.range_ι

private theorem range_comp_openOverι_subset {U : G.X.left.Opens} {T : Over S}
    (a : T ⟶ G.openOver U) : Set.range (a ≫ G.openOverι U).left ⊆ U :=
  (Scheme.Hom.range_comp_subset_range a.left _).trans (G.range_openOverι U).subset

private def openOverLift {U : G.X.left.Opens} {T : Over S} (a : T ⟶ G.X)
    (ha : Set.range a.left ⊆ U) : T ⟶ G.openOver U :=
  (TauCeti.AlgebraicGeometry.overHomEquivOfIsOpenImmersion (G.openOverι U)).symm
    ⟨a, by rwa [range_openOverι]⟩

@[simp]
private theorem openOverLift_openOverι {U : G.X.left.Opens} {T : Over S} (a : T ⟶ G.X)
    (ha : Set.range a.left ⊆ U) : G.openOverLift a ha ≫ G.openOverι U = a :=
  TauCeti.AlgebraicGeometry.overHomEquivOfIsOpenImmersion_symm_comp _ _

variable {G} {U : G.X.left.Opens} (hU : G.IsOpenSubgroup U)

namespace IsOpenSubgroup

include hU

private theorem range_tensorHom_mul_subset :
    Set.range ((G.openOverι U ⊗ₘ G.openOverι U) ≫ μ[G.X]).left ⊆ U := by
  rw [← lift_fst_comp_snd_comp, ← Hom.mul_def]
  exact hU.range_mul_subset (G.range_comp_openOverι_subset _) (G.range_comp_openOverι_subset _)

private theorem range_comp_inv_subset : Set.range (G.openOverι U ≫ ι[G.X]).left ⊆ U := by
  rw [← Hom.inv_def]
  exact hU.range_inv_subset (G.range_openOverι U).subset

end IsOpenSubgroup

variable (G)

private abbrev openOverGrpObj : GrpObj (G.openOver U) :=
  TauCeti.grpObjOfMono (G.openOverι U) (G.openOverLift _ hU.range_one_subset)
    (G.openOverLift _ hU.range_tensorHom_mul_subset) (G.openOverLift _ hU.range_comp_inv_subset)
    (openOverLift_openOverι ..) (openOverLift_openOverι ..) (openOverLift_openOverι ..)

/-- An open subgroup scheme, with its open subscheme structure and the restricted group law. -/
def openSubgroup : Grp (Over S) :=
  letI := G.openOverGrpObj hU
  Grp.mk (G.openOver U)

/-- The scheme over `S` underlying an open subgroup scheme is the open subscheme `U`. -/
theorem openSubgroup_X : (G.openSubgroup hU).X = Over.mk (U.ι ≫ G.X.hom) :=
  (rfl)

/-- The inclusion of an open subgroup scheme. -/
def openSubgroupι : G.openSubgroup hU ⟶ G :=
  letI := G.openOverGrpObj hU
  haveI : IsMonHom (G.openOverι U) := TauCeti.isMonHom_grpObjOfMono ..
  Grp.ofHom (G.openOverι U)

instance isOpenImmersion_openSubgroupι : IsOpenImmersion (G.openSubgroupι hU).hom.hom.left :=
  inferInstanceAs (IsOpenImmersion U.ι)

instance mono_openSubgroupι_hom_hom : Mono (G.openSubgroupι hU).hom.hom :=
  Over.mono_of_mono_left _

instance mono_openSubgroupι : Mono (G.openSubgroupι hU) :=
  (Grp.forget _).mono_of_mono_map (inferInstanceAs (Mono (G.openSubgroupι hU).hom.hom))

/-- The inclusion of an open subgroup scheme with closed underlying set is a closed immersion. -/
theorem isClosedImmersion_openSubgroupι (h : IsClosed (U : Set G.X.left)) :
    IsClosedImmersion (G.openSubgroupι hU).hom.hom.left :=
  U.isClosedImmersion_ι_iff.mpr h

/-- An open subgroup scheme of a commutative group scheme is commutative. -/
instance isCommMonObj_openSubgroup [IsCommMonObj G.X] : IsCommMonObj (G.openSubgroup hU).X :=
  TauCeti.isCommMonObj_of_mono (G.openSubgroupι hU).hom.hom

/-- The image of the inclusion of an open subgroup scheme is the open subset defining it. -/
@[simp]
theorem range_openSubgroupι : Set.range (G.openSubgroupι hU).hom.hom.left = U :=
  G.range_openOverι U

/-- A morphism over `S` whose image lies in `U` factors through the open subgroup scheme `U`.
Uniqueness follows by cancelling the monomorphism `openSubgroupι`. -/
def openSubgroupLiftOfRange {T : Over S} (a : T ⟶ G.X) (ha : Set.range a.left ⊆ U) :
    T ⟶ (G.openSubgroup hU).X :=
  G.openOverLift a ha

/-- Composing the lift with the inclusion recovers the original morphism. -/
@[reassoc (attr := simp)]
theorem openSubgroupLiftOfRange_openSubgroupι {T : Over S} (a : T ⟶ G.X)
    (ha : Set.range a.left ⊆ U) :
    G.openSubgroupLiftOfRange hU a ha ≫ (G.openSubgroupι hU).hom.hom = a :=
  G.openOverLift_openOverι a ha

/-- A homomorphism of group schemes whose image lies in `U` factors through the open subgroup scheme
`U`. Uniqueness follows by cancelling the monomorphism `openSubgroupι`. -/
def openSubgroupLift {H : Grp (Over S)} (f : H ⟶ G) (hf : Set.range f.hom.hom.left ⊆ U) :
    H ⟶ G.openSubgroup hU :=
  haveI : IsMonHom (G.openSubgroupLiftOfRange hU f.hom.hom hf) := by
    constructor <;> rw [← cancel_mono (G.openSubgroupι hU).hom.hom] <;>
      simp only [Category.assoc, IsMonHom.one_hom, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc,
        openSubgroupLiftOfRange_openSubgroupι]
  Grp.homMk (G.openSubgroupLiftOfRange hU f.hom.hom hf)

/-- Composing the lift with the inclusion recovers the original homomorphism. -/
@[reassoc (attr := simp)]
theorem openSubgroupLift_openSubgroupι {H : Grp (Over S)} (f : H ⟶ G)
    (hf : Set.range f.hom.hom.left ⊆ U) :
    G.openSubgroupLift hU f hf ≫ G.openSubgroupι hU = f :=
  Grp.hom_ext _ _ (G.openSubgroupLiftOfRange_openSubgroupι hU f.hom.hom hf)

section Connected

variable {G} {s : S}

/-- A morphism from a preconnected scheme to `G`, sending a section to the unit section, lands in
the connected component of any point of the unit section. -/
theorem range_subset_connectedComponent_of_comp_eq_one {X : Over S} [PreconnectedSpace X.left]
    (f : X ⟶ G.X) (a : 𝟙_ (Over S) ⟶ X) (h : a ≫ f = η[G.X]) :
    Set.range f.left ⊆ connectedComponent (η[G.X].left s) :=
  (isPreconnected_range f.left.continuous).subset_connectedComponent
    ⟨a.left s, by rw [← Scheme.Hom.comp_apply, ← Over.comp_left, h]⟩

/-- **The connected component of the unit section is an open subgroup scheme.** Let `S` be a
preconnected base, and let `U` be an open subscheme of `G` whose underlying set is the connected
component of a point of the unit section. If the fibre square of `U` over `S` is preconnected, then
`U` is an open subgroup scheme. -/
theorem isOpenSubgroup_of_eq_connectedComponent [PreconnectedSpace S] {U : G.X.left.Opens}
    (hU : (U : Set G.X.left) = connectedComponent (η[G.X].left s))
    (hUU : PreconnectedSpace ↥(pullback (U.ι ≫ G.X.hom) (U.ι ≫ G.X.hom))) :
    G.IsOpenSubgroup U := by
  have h1 : Set.range η[G.X].left ⊆ U :=
    hU ▸ range_subset_connectedComponent_of_comp_eq_one η[G.X] (𝟙 _) (Category.id_comp _)
  have h1ι := G.openOverLift_openOverι η[G.X] h1
  have : PreconnectedSpace (G.openOver U).left := isPreconnected_iff_preconnectedSpace.mp
    (hU ▸ isPreconnected_connectedComponent)
  have : PreconnectedSpace (G.openOver U ⊗ G.openOver U).left := by
    rw [Over.tensorObj_left]
    exact hUU
  refine ⟨h1, fun {T a b} ha hb ↦ ?_, fun {T a} ha ↦ ?_⟩
  · let m : G.openOver U ⊗ G.openOver U ⟶ G.X :=
      (fst _ _ ≫ G.openOverι U) * (snd _ _ ≫ G.openOverι U)
    have hab : a * b = lift (G.openOverLift a ha) (G.openOverLift b hb) ≫ m := by
      simp [m, MonObj.comp_mul]
    rw [hab, Over.comp_left]
    refine (Scheme.Hom.range_comp_subset_range _ _).trans (hU ▸ ?_)
    refine range_subset_connectedComponent_of_comp_eq_one _
      (lift (G.openOverLift _ h1) (G.openOverLift _ h1)) ?_
    simp [m, MonObj.comp_mul, MonObj.one_eq_one]
  · have ha' : a⁻¹ = G.openOverLift a ha ≫ (G.openOverι U)⁻¹ := by simp [GrpObj.comp_inv]
    rw [ha', Over.comp_left]
    refine (Scheme.Hom.range_comp_subset_range _ _).trans (hU ▸ ?_)
    refine range_subset_connectedComponent_of_comp_eq_one _ (G.openOverLift _ h1) ?_
    rw [GrpObj.comp_inv, h1ι, MonObj.one_eq_one, inv_one]

end Connected

section Image

variable {G} {H : Grp (Over S)}

/-- A morphism whose image lies in that of `f` lifts to `f` after a surjective base change. -/
private theorem exists_surjective_comp_eq_comp (f : H ⟶ G) {T : Over S} (a : T ⟶ G.X)
    (ha : Set.range a.left ⊆ Set.range f.hom.hom.left) :
    ∃ (T' : Over S) (p : T' ⟶ T) (a' : T' ⟶ H.X), Function.Surjective p.left ∧
      p ≫ a = a' ≫ f.hom.hom := by
  refine ⟨Over.mk (pullback.fst a.left f.hom.hom.left ≫ T.hom), Over.homMk (pullback.fst _ _),
    Over.homMk (pullback.snd _ _) ?_, fun t ↦ ?_, Over.OverMorphism.ext pullback.condition⟩
  · rw [← Over.w f.hom.hom, ← pullback.condition_assoc, Over.w a]
    rfl
  · obtain ⟨h, hh⟩ := ha ⟨t, rfl⟩
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback t h hh.symm
    exact ⟨z, hz⟩

/-- A morphism whose image lies, after a surjective base change, in that of `f` has image in that
of `f`. -/
private theorem range_subset_of_surjective_comp (f : H ⟶ G) {T T' : Over S} {p : T' ⟶ T}
    (hp : Function.Surjective p.left) {c : T ⟶ G.X} {c' : T' ⟶ H.X}
    (h : p ≫ c = c' ≫ f.hom.hom) : Set.range c.left ⊆ Set.range f.hom.hom.left := by
  rintro - ⟨t, rfl⟩
  obtain ⟨t', rfl⟩ := hp t
  exact ⟨c'.left t', by simp only [← Scheme.Hom.comp_apply, ← Over.comp_left, h]⟩

/-- **An open image is an open subgroup scheme.** If the image of a homomorphism of group schemes is
open, it is an open subgroup scheme. This applies to homomorphisms that are flat and locally of
finite presentation, for instance étale ones. -/
theorem isOpenSubgroup_range (f : H ⟶ G) (hf : IsOpen (Set.range f.hom.hom.left)) :
    G.IsOpenSubgroup ⟨Set.range f.hom.hom.left, hf⟩ where
  range_one_subset := by
    -- The coercion of the open subscheme to a set is by definition the image of `f`.
    change _ ⊆ Set.range f.hom.hom.left
    rw [← IsMonHom.one_hom f.hom.hom, Over.comp_left]
    exact Scheme.Hom.range_comp_subset_range _ _
  range_mul_subset {T a b} ha hb := by
    obtain ⟨T₁, p, a', hp, h₁⟩ := exists_surjective_comp_eq_comp f a ha
    obtain ⟨T₂, q, b', hq, h₂⟩ := exists_surjective_comp_eq_comp f (p ≫ b)
      ((Scheme.Hom.range_comp_subset_range _ _).trans hb)
    refine range_subset_of_surjective_comp f (p := q ≫ p) (c' := (q ≫ a') * b')
      (by simpa using hp.comp hq) ?_
    rw [MonObj.comp_mul, MonObj.mul_comp, Category.assoc, Category.assoc, Category.assoc, h₁, h₂]
  range_inv_subset {T a} ha := by
    obtain ⟨T₁, p, a', hp, h₁⟩ := exists_surjective_comp_eq_comp f a ha
    refine range_subset_of_surjective_comp f hp (c' := a'⁻¹) ?_
    rw [GrpObj.comp_inv, GrpObj.inv_comp, h₁]

end Image

/-- A homomorphism of group schemes whose underlying morphism of schemes is a surjective open
immersion is an isomorphism. -/
theorem isIso_of_isOpenImmersion_of_surjective {G H : Grp (Over S)} (f : H ⟶ G)
    [IsOpenImmersion f.hom.hom.left] [Surjective f.hom.hom.left] : IsIso f := by
  have : IsIso f.hom.hom.left :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, inferInstance⟩
  -- The forgetful functor `Grp ⥤ Mon ⥤ Over ⥤ Scheme` reflects isomorphisms, and its value on `f`
  -- is by definition `f.hom.hom.left`.
  have : IsIso ((Grp.forget₂Mon _ ⋙ Mon.forget _ ⋙ Over.forget _).map f) :=
    inferInstanceAs (IsIso f.hom.hom.left)
  exact isIso_of_reflects_iso _ (Grp.forget₂Mon _ ⋙ Mon.forget _ ⋙ Over.forget _)

end

end CategoryTheory.Grp
