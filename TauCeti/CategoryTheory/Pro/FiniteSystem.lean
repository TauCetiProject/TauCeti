/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.Limits
public import TauCeti.CategoryTheory.CofilteredSystem
public import TauCeti.CategoryTheory.Pro.Hom

/-!
# Cofiltered systems of finite sets or finite groups with finite limit are pro-constant

Let `F` be a cofiltered diagram of finite sets whose limit `L` is finite. Then the comparison from
the constant pro-set on `L` to the pro-set presented by `F` is an isomorphism of pro-objects. No
transition map need be surjective, and the stages and `L` may be empty. The same holds for
cofiltered diagrams of finite groups, as pro-groups, and of finite commutative groups, together with
the additive versions.

The inverse is represented at one stage `i` by the map `F.obj i ⟶ L` sending `y` to the point of
`L` whose value at a stage `k₀`, where the projection from `L` is injective, is the image of `y`;
the stage `i` is one whose image in `F.obj k₀` is that of `L`. For groups this map is a
homomorphism. Being represented at a single stage, the inverse is compatible with any functor
applied to the system (`TauCeti.Pro.isIso_lift_mapCone_mapCone`); for instance a direct sum of
copies of such a comparison of abelian groups is again a pro-isomorphism.

## Main results

* `TauCeti.Pro.isIso_lift_mapCone_of_finite`: cofiltered systems of finite sets.
* `TauCeti.Pro.isIso_lift_mapCone_of_finite_grpCat`,
  `TauCeti.Pro.isIso_lift_mapCone_of_finite_addGrpCat`: cofiltered systems of finite groups.
* `TauCeti.Pro.isIso_lift_mapCone_of_finite_commGrpCat`,
  `TauCeti.Pro.isIso_lift_mapCone_of_finite_addCommGrpCat`: cofiltered systems of finite
  commutative groups.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018), no. 2,
  203–409, Lemma III.1.8.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Function

namespace TauCeti.Pro

universe u

variable {I : Type u} [SmallCategory I] [IsCofiltered I]

/-- **A cofiltered system of finite sets with finite limit is pro-constant.** If `F` is a
cofiltered diagram of finite sets and `c` is a limit cone over `F` with finite vertex, then the
comparison from the constant pro-set on `c.pt` to the pro-set presented by `F` is an isomorphism.
-/
theorem isIso_lift_mapCone_of_finite {F : I ⥤ Type u} [∀ i, Finite (F.obj i)] {c : Cone F}
    (hc : IsLimit c) [Finite c.pt] : IsIso (lift (const.mapCone c)) := by
  let e := Types.isLimitEquivSections hc
  have : Finite F.sections := .of_equiv _ e
  obtain ⟨k₀, hk₀⟩ := F.eventually_injective_eval_section
  have hinj := hk₀ k₀ (𝟙 k₀)
  obtain ⟨i, b, hb⟩ := F.exists_range_map_eq_range_eval_section k₀
  -- The lift of `F.map b` through the projection at `k₀`, which is injective.
  let g (y : F.obj i) : F.sections :=
    (Equiv.ofInjective _ hinj).symm ⟨F.map b y, hb ▸ mem_range_self y⟩
  have hg (y : F.obj i) : (g y).val k₀ = F.map b y := Equiv.apply_ofInjective_symm hinj _
  refine (isIso_lift_mapCone_iff c).2
    ⟨i, ↾(e.symm ∘ g), ConcreteCategory.hom_ext _ _ fun x ↦ ?_, fun j ↦ ?_⟩
  · -- `g` is a retraction of the projection to `F.obj i`, as the projection to `F.obj k₀` is
    -- injective.
    have : g ((e x).val i) = e x := hinj <| (hg _).trans ((e x).prop b)
    simpa [e] using congrArg e.symm this
  · obtain ⟨k, a, b', h⟩ := Functor.exists_eval_section_apply_map_eq_map hinj hg j
    refine ⟨k, a, b', ConcreteCategory.hom_ext _ _ fun y ↦ ?_⟩
    simp [e, h]

/-- **A cofiltered system of finite groups with finite limit is pro-constant.** If `F` is a
cofiltered diagram of finite groups and `c` is a limit cone over `F` with finite vertex, then the
comparison from the constant pro-group on `c.pt` to the pro-group presented by `F` is an
isomorphism. -/
@[to_additive /-- **A cofiltered system of finite additive groups with finite limit is
pro-constant.** If `F` is a cofiltered diagram of finite additive groups and `c` is a limit cone
over `F` with finite vertex, then the comparison from the constant pro-object on `c.pt` to the
pro-object presented by `F` is an isomorphism. -/]
theorem isIso_lift_mapCone_of_finite_grpCat {F : I ⥤ GrpCat.{u}} [∀ i, Finite (F.obj i)]
    {c : Cone F} (hc : IsLimit c) [Finite c.pt] : IsIso (lift (const.mapCone c)) := by
  let U := F ⋙ forget GrpCat
  let e := Types.isLimitEquivSections (isLimitOfPreserves (forget GrpCat) hc)
  have : Finite U.sections := .of_equiv c.pt e
  obtain ⟨k₀, hk₀⟩ := U.eventually_injective_eval_section
  have hinj : Injective fun s : U.sections ↦ s.val k₀ := hk₀ k₀ (𝟙 k₀)
  have hinj' : Injective (GrpCat.sectionsπMonoidHom F k₀) := fun s t h ↦
    hinj (by simpa using h)
  obtain ⟨i, b, hb⟩ := U.exists_range_map_eq_range_eval_section k₀
  -- The lift of `F.map b` through the projection at `k₀`, which is injective: a homomorphism to
  -- the group of sections.
  let r := (F.map b).hom.codRestrict (GrpCat.sectionsπMonoidHom F k₀).range fun y ↦ by
    simpa [U] using hb.subset (mem_range_self y)
  let g : F.obj i →* U.sections := (MonoidHom.ofInjective hinj').symm.toMonoidHom.comp r
  have hg (y : F.obj i) : (g y).val k₀ = U.map b y := by
    have := MonoidHom.apply_ofInjective_symm hinj' (r y)
    rw [GrpCat.sectionsπMonoidHom_apply] at this
    simpa [g, r, U] using this
  -- The cone with vertex `F.obj i` whose legs are the values of `g`.
  let d : Cone F :=
    { pt := F.obj i
      π :=
        { app j := GrpCat.ofHom ((GrpCat.sectionsπMonoidHom F j).comp g)
          -- The legs are compatible because each `g y` is a section.
          naturality j j' f := by
            ext y
            simpa [U] using ((g y).prop f).symm } }
  refine (isIso_lift_mapCone_iff c).2 ⟨i, hc.lift d, hc.hom_ext fun j ↦ ?_, fun j ↦ ?_⟩
  · -- `g` is a retraction of the projection to `F.obj i`, as the projection to `F.obj k₀` is
    -- injective; compare the values at `j` of the sections `g (c.π.app i x)` and `e x`.
    rw [Category.assoc, hc.fac]
    ext x
    have : g ((e x).val i) = e x := hinj <| (hg _).trans ((e x).prop b)
    have h := congrArg (fun s : U.sections ↦ s.val j) this
    simp only [e, U, Types.isLimitEquivSections_apply] at h
    simpa [d, U] using h
  · obtain ⟨k, a, b', h⟩ := Functor.exists_eval_section_apply_map_eq_map hinj hg j
    refine ⟨k, a, b', ?_⟩
    rw [hc.fac]
    ext y
    -- The leg of `d` at `j` sends `F.map a y` to the value at `j` of `g (F.map a y)`.
    simpa [d, U] using h y

/-- **A cofiltered system of finite commutative groups with finite limit is pro-constant.** If `F`
is a cofiltered diagram of finite commutative groups and `c` is a limit cone over `F` with finite
vertex, then the comparison from the constant pro-object on `c.pt` to the pro-object presented by
`F` is an isomorphism. -/
@[to_additive /-- **A cofiltered system of finite abelian groups with finite limit is
pro-constant.** If `F` is a cofiltered diagram of finite abelian groups and `c` is a limit cone
over `F` with finite vertex, then the comparison from the constant pro-abelian group on `c.pt` to
the pro-abelian group presented by `F` is an isomorphism. -/]
theorem isIso_lift_mapCone_of_finite_commGrpCat {F : I ⥤ CommGrpCat.{u}} [∀ i, Finite (F.obj i)]
    {c : Cone F} (hc : IsLimit c) [Finite c.pt] : IsIso (lift (const.mapCone c)) := by
  -- `forget₂ CommGrpCat GrpCat` does not change the underlying types.
  have : Finite ((forget₂ CommGrpCat GrpCat).mapCone c).pt := inferInstanceAs (Finite c.pt)
  have (i : I) : Finite ((F ⋙ forget₂ CommGrpCat GrpCat).obj i) :=
    inferInstanceAs (Finite (F.obj i))
  exact (isIso_lift_mapCone_mapCone_iff (forget₂ CommGrpCat GrpCat) c).1
    (isIso_lift_mapCone_of_finite_grpCat (isLimitOfPreserves _ hc))

end TauCeti.Pro
