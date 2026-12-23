/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.SheafQuasiCompact
public import TauCeti.AlgebraicGeometry.Sites.Etale.PiXEqLocus
public import TauCeti.CategoryTheory.Sites.Over.Basic

import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint

/-!
# `π_X⁻¹ F` is an fpqc sheaf

Let `X` be a scheme, `F` a sheaf on the small étale site of `X` with values in a concrete category
`A`, and `π_X⁻¹ F` its inverse image to the big étale site of `X`
(`AlgebraicGeometry.Scheme.piXPullback`), whose sections over an `X`-scheme `f : T ⟶ X` are
`Γ(T_ét, f⁻¹ F)`. This file proves Stacks, Lemma 59.39.2: `π_X⁻¹ F` is a sheaf for the fpqc
topology (`CategoryTheory.Sheaf.isSheaf_piXPullback_fpqcTopology`), hence for every coarser
topology, such as the fppf topology (`CategoryTheory.Sheaf.isSheaf_piXPullback_of_le`).

The separation half is `CategoryTheory.Sheaf.isSeparated_piXPullback_fpqcTopology`, in
`TauCeti/AlgebraicGeometry/Sites/Etale/PiXEqLocus.lean`. For gluing, Mathlib's
`AlgebraicGeometry.isSheaf_type_propQCTopology_iff` (Stacks, Tag 022H) reduces the fpqc sheaf
property of a Zariski sheaf to the sheaf condition for a single flat, surjective and quasi-compact
morphism `g : Z ⟶ Y`, which is
`CategoryTheory.Sheaf.isSheafFor_piXPullback_singleton_of_flat_of_surjective`. Its proof follows
Stacks: let `s` be a section of `π_X⁻¹ F` over `Z` whose two pullbacks to `Z ×_Y Z` agree, and
let `y ∈ Y` be the image of `z ∈ Z`.

* At a geometric point `t` over `z`, the restriction of `s` lies in the stalk of `F` at `t`
  (`AlgebraicGeometry.Scheme.piXPullbackCompEvaluationIso`), so it is the germ of a section `a` of
  `F` over an étale `X`-scheme `U`. Pulling `a` back to `V = U ×_X Y` gives a section `σ` over an
  étale neighbourhood `V ⟶ Y` of `y`, which agrees with `s` at a point of `V ×_Y Z`.
* The agreement locus `E` of the pullbacks of `σ` and `s` to `V ×_Y Z` is open, and it is stable
  under the two projections of `(V ×_Y Z) ×_V (V ×_Y Z)` by the descent condition on `s` and the
  stability of agreement loci under base change
  (`CategoryTheory.Sheaf.bigEtaleEqLocus_piXPullback_map`). So `E` is the preimage of its image
  in `V`, which is open since the base change `V ×_Y Z ⟶ V` of `g` is a quotient map
  (`AlgebraicGeometry.Flat.isQuotientMap_of_surjective`). Over that image, `σ` and `s` agree on
  `V ×_Y Z`.
* These étale neighbourhoods cover `Y`, and their sections agree on overlaps, since they agree
  after pulling back along the surjective base change of `g`. As `π_X⁻¹ F` is an étale sheaf,
  they glue to a section over `Y`, whose pullback to `Z` is `s`.

## Main declarations

* `CategoryTheory.Sheaf.isSheafFor_piXPullback_singleton_of_flat_of_surjective`: descent of
  sections of `π_X⁻¹ F` along a flat, surjective, quasi-compact morphism of `X`-schemes.
* `CategoryTheory.Sheaf.isSheaf_piXPullback_fpqcTopology`: `π_X⁻¹ F` is an fpqc sheaf.
* `CategoryTheory.Sheaf.isSheaf_piXPullback_of_le`,
  `CategoryTheory.Sheaf.isSheaf_obj_piXPullback_of_le`: it is a sheaf for every topology coarser
  than the fpqc topology, as a presheaf of sets and as a presheaf with values in `A`.

## References

* [Stacks Project, Lemma 59.39.2](https://stacks.math.columbia.edu/tag/09XN).
* [Stacks Project, Tag 022H](https://stacks.math.columbia.edu/tag/022H).
-/

public section

universe u

open AlgebraicGeometry Scheme CategoryTheory Limits Opposite TopologicalSpace

namespace CategoryTheory.Sheaf

variable {X : Scheme.{u}}

/-! ### Fibre products of `X`-schemes -/

section OverPullback

variable {V Y Z : Over X} (v : V ⟶ Y) (g : Z ⟶ Y)

/-- The fibre product `V ×_Y Z` of morphisms of `X`-schemes, computed on underlying schemes. -/
private noncomputable abbrev overPullback : Over X :=
  Over.mk (pullback.fst v.left g.left ≫ V.hom)

/-- The first projection of `overPullback v g`. -/
private noncomputable abbrev overPullbackFst : overPullback v g ⟶ V :=
  Over.homMk (pullback.fst v.left g.left)

/-- The second projection of `overPullback v g`. -/
private noncomputable abbrev overPullbackSnd : overPullback v g ⟶ Z :=
  Over.homMk (pullback.snd v.left g.left) (by
    -- The structure morphism of the `Over.mk` above, which `rw [Over.mk_hom]` does not expose
    -- through the abbreviation `overPullback`.
    change _ = pullback.fst v.left g.left ≫ V.hom
    rw [← Over.w g, ← pullback.condition_assoc, Over.w v])

private theorem overPullback_condition :
    overPullbackFst v g ≫ v = overPullbackSnd v g ≫ g :=
  Over.OverMorphism.ext pullback.condition

/-- The morphism to `overPullback v g` defined by two morphisms with equal composites to `Y`. -/
private noncomputable abbrev overPullbackLift {R : Over X} (a : R ⟶ V) (b : R ⟶ Z)
    (h : a ≫ v = b ≫ g) : R ⟶ overPullback v g :=
  Over.homMk (pullback.lift a.left b.left (congrArg CommaMorphism.left h)) (by simp)

@[simp]
private theorem overPullbackLift_fst {R : Over X} (a : R ⟶ V) (b : R ⟶ Z) (h : a ≫ v = b ≫ g) :
    overPullbackLift v g a b h ≫ overPullbackFst v g = a :=
  Over.OverMorphism.ext (pullback.lift_fst _ _ _)

@[simp]
private theorem overPullbackLift_snd {R : Over X} (a : R ⟶ V) (b : R ⟶ Z) (h : a ≫ v = b ≫ g) :
    overPullbackLift v g a b h ≫ overPullbackSnd v g = b :=
  Over.OverMorphism.ext (pullback.lift_snd _ _ _)

/-- Every pair of points of `V` and `Z` with the same image in `Y` comes from a point of
`overPullback v g`. -/
private theorem exists_overPullback_apply {p : V.left} {z : Z.left}
    (h : v.left p = g.left z) :
    ∃ w : (overPullback v g).left,
      (overPullbackFst v g).left w = p ∧ (overPullbackSnd v g).left w = z :=
  Scheme.Pullback.exists_preimage_pullback p z h

end OverPullback

/-! ### Descent along a flat, surjective, quasi-compact morphism -/

section Descent

variable {A : Type*} [Category* A] {FA : A → A → Type*} {CA : A → Type*}
  [∀ M N, FunLike (FA M N) (CA M) (CA N)] [ConcreteCategory A FA]
  [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]
  [HasColimitsOfSize.{u, u} A] [HasProducts.{u} A]

section Germ

variable [(piXPushforward X A).IsRightAdjoint] (F : Sheaf (smallEtaleTopology X) A)

/-- Every section of `π_X⁻¹ F` over a geometric point `t` of `X` is the restriction along a lift
`y` of `t` of the section of `π_X⁻¹ F` defined by a section `a` of `F` over an étale `X`-scheme:
the sections over `t` are the stalk of `F` at `t`, whose elements are germs. -/
private theorem exists_piXPullback_map_unit_eq {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (t : Spec (.of Ω) ⟶ X) (c : ToType (((piXPullback X A).obj F).obj.obj (op (Over.mk t)))) :
    ∃ (U : X.Etale) (y : Over.mk t ⟶ (Etale.forget X).obj U) (a : ToType (F.obj.obj (op U))),
      ((piXPullback X A).obj F).obj.map y.op
        (((piXAdjunction X A).unit.app F).hom.app (op U) a) = c := by
  let e := (piXPullbackCompEvaluationIso A t).hom.app F
  obtain ⟨U, y, a, ha⟩ := (pointSmallEtale t).toPresheafFiber_jointly_surjective (e c)
  refine ⟨U, y, a, (ConcreteCategory.bijective_of_isIso e).1 ?_⟩
  have h := ConcreteCategory.congr_hom (unit_map_piXPullbackCompEvaluationIso_hom A t F U y) a
  rw [ConcreteCategory.comp_apply] at h
  -- The middle object is the sections of `π_X⁻¹ F` over `U` on one side and of its direct image
  -- on the other, equal only after unfolding the direct image, so `rw` cannot split it.
  erw [ConcreteCategory.comp_apply] at h
  exact h.trans ha

end Germ

variable [∀ T : Scheme.{u}, (piXPushforward T A).IsRightAdjoint]
  [∀ {T : Scheme.{u}} (f : T ⟶ X), (f.smallEtalePushforward A).IsRightAdjoint]
  [∀ (T : Scheme.{u}) (G : T.Etaleᵒᵖ ⥤ A), (Etale.forget T).op.HasPointwiseRightKanExtension G]
  [∀ T : Scheme.{u}, (smallEtaleTopology T).HasSheafCompose (CategoryTheory.forget A)]
  (F : Sheaf (smallEtaleTopology X) A)

/-- **The agreement locus of a descent datum is saturated.** If two sections `a, b` of `π_X⁻¹ F`
over `M` each have equal pullbacks along any two morphisms with equal composites with
`q : M ⟶ V`, then a point of `M` with the same image in `V` as a point of the agreement locus of
`a` and `b` lies in the agreement locus. -/
private theorem mem_bigEtaleEqLocus_of_apply_eq {M V : Over X} (q : M ⟶ V)
    {a b : ToType (((piXPullback X A).obj F).obj.obj (op M))}
    (ha : ∀ ⦃R : Over X⦄ (r₁ r₂ : R ⟶ M), r₁ ≫ q = r₂ ≫ q →
      ((piXPullback X A).obj F).obj.map r₁.op a = ((piXPullback X A).obj F).obj.map r₂.op a)
    (hb : ∀ ⦃R : Over X⦄ (r₁ r₂ : R ⟶ M), r₁ ≫ q = r₂ ≫ q →
      ((piXPullback X A).obj F).obj.map r₁.op b = ((piXPullback X A).obj F).obj.map r₂.op b)
    {e x : M.left} (he : e ∈ ((piXPullback X A).obj F).bigEtaleEqLocus a b)
    (hx : q.left e = q.left x) :
    x ∈ ((piXPullback X A).obj F).bigEtaleEqLocus a b := by
  let P := (piXPullback X A).obj F
  obtain ⟨n, hn₁, hn₂⟩ := exists_overPullback_apply q q hx
  have hq := overPullback_condition q q
  have hloc : (overPullbackFst q q).left ⁻¹ᵁ P.bigEtaleEqLocus a b =
      (overPullbackSnd q q).left ⁻¹ᵁ P.bigEtaleEqLocus a b := by
    rw [← bigEtaleEqLocus_piXPullback_map, ← bigEtaleEqLocus_piXPullback_map, ha _ _ hq,
      hb _ _ hq]
  have hn : n ∈ (overPullbackFst q q).left ⁻¹ᵁ P.bigEtaleEqLocus a b := by
    rw [Scheme.Hom.mem_preimage, hn₁]
    exact he
  rw [hloc, Scheme.Hom.mem_preimage, hn₂] at hn
  exact hn

variable {Y Z : Over X} (g : Z ⟶ Y)

/-- **Sections over `Z` agree étale-locally on `Y` with sections over `Y`-schemes.** For a section
`s` of `π_X⁻¹ F` over `Z` and a point `z` of `Z`, there are an étale morphism `v : V ⟶ Y` of
`X`-schemes, a section `σ` over `V` and a point of `V ×_Y Z` over `z` at which the pullbacks of
`σ` and `s` agree. At a geometric point `t` over `z`, the restriction of `s` is the germ of a
section `a` of `F` over an étale `X`-scheme `U`; then `V = U ×_X Y` and `σ` is pulled back from
`a`. -/
private theorem exists_etale_mem_bigEtaleEqLocus
    (s : ToType (((piXPullback X A).obj F).obj.obj (op Z))) (z : Z.left) :
    ∃ (V : Over X) (v : V ⟶ Y) (σ : ToType (((piXPullback X A).obj F).obj.obj (op V)))
      (e : (overPullback v g).left), Etale v.left ∧ (overPullbackSnd v g).left e = z ∧
        e ∈ ((piXPullback X A).obj F).bigEtaleEqLocus
          (((piXPullback X A).obj F).obj.map (overPullbackFst v g).op σ)
          (((piXPullback X A).obj F).obj.map (overPullbackSnd v g).op s) := by
  let P := (piXPullback X A).obj F
  -- A geometric point `t` over `z`, and the germ at `t` realising the restriction of `s`.
  let p := TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.ofPoint z
  let pz : Over.mk (p.hom ≫ Z.hom) ⟶ Z := Over.homMk p.hom rfl
  obtain ⟨U, y', a, ha⟩ := exists_piXPullback_map_unit_eq F (p.hom ≫ Z.hom) (P.obj.map pz.op s)
  -- The étale `Y`-scheme `V = U ×_X Y`, with the section `σ` pulled back from `a`.
  have : Etale U.hom := U.prop
  let V : Over X := Over.mk (pullback.snd U.hom Y.hom ≫ Y.hom)
  let v : V ⟶ Y := Over.homMk (pullback.snd U.hom Y.hom) rfl
  let pU : V ⟶ (Etale.forget X).obj U :=
    Over.homMk (pullback.fst U.hom Y.hom) pullback.condition
  let u : ToType (P.obj.obj (op ((Etale.forget X).obj U))) :=
    ((piXAdjunction X A).unit.app F).hom.app (op U) a
  have hu : P.obj.map y'.op u = P.obj.map pz.op s := ha
  obtain ⟨σ, hσ⟩ : ∃ σ, P.obj.map pU.op u = σ := ⟨_, rfl⟩
  have hw : y'.left ≫ U.hom = (p.hom ≫ g.left) ≫ Y.hom :=
    (Over.w y').trans (by simp only [Over.mk_hom, Category.assoc, Over.w g])
  let w : Over.mk (p.hom ≫ Z.hom) ⟶ V := Over.homMk (pullback.lift _ _ hw)
    ((pullback.lift_snd_assoc _ _ hw Y.hom).trans (by simp only [Category.assoc, Over.w g]; rfl))
  have hwU : w ≫ pU = y' := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have hwv : w ≫ v = pz ≫ g := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  -- The point of `V ×_Y Z` defined by `t` lies over `z` and in the agreement locus.
  let k := overPullbackLift v g w pz hwv
  have hk : P.obj.map k.op (P.obj.map (overPullbackFst v g).op σ) =
      P.obj.map k.op (P.obj.map (overPullbackSnd v g).op s) := by
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
      overPullbackLift_fst, overPullbackLift_snd, ← hu, ← hwU, op_comp, Functor.map_comp_apply,
      hσ]
  refine ⟨V, v, σ, k.left (default : Spec (.of p.Ω)), inferInstanceAs (Etale (pullback.snd _ _)),
    ?_, (piXPullback_map_eq_map_iff_range_subset_bigEtaleEqLocus F _ _ k).1 hk ⟨_, rfl⟩⟩
  refine Eq.trans ?_ (TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.ofPoint_hom_apply z
    (default : Spec (.of p.Ω)))
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, overPullbackLift_snd]
  -- `pz` is `Over.homMk p.hom`, whose underlying morphism is `p.hom` by `Over.homMk_left`.
  rfl

variable [Flat g.left] [QuasiCompact g.left] [Surjective g.left]

/-- **Shrinking to the agreement locus.** Let `s` be a section of `π_X⁻¹ F` over `Z` whose
pullbacks along any two morphisms with equal composites with `g` agree, and let `σ` be a section
over an `X`-scheme `V` with a morphism `v : V ⟶ Y`. If the pullbacks of `σ` and `s` to
`V ×_Y Z` agree near a point `e`, then the image of `e` in `V` has an open neighbourhood `O`
over which `σ` agrees with `s`: the pullback of `σ` along any `a : R ⟶ V` landing in `O` is the
pullback of `s` along any `b : R ⟶ Z` with `a ≫ v = b ≫ g`. The neighbourhood is the image of
the agreement locus, which is open as `V ×_Y Z ⟶ V` is a quotient map. -/
private theorem exists_opens_forall_map_eq_of_mem_bigEtaleEqLocus
    (s : ToType (((piXPullback X A).obj F).obj.obj (op Z)))
    (hs : ∀ ⦃R : Over X⦄ (p₁ p₂ : R ⟶ Z), p₁ ≫ g = p₂ ≫ g →
      ((piXPullback X A).obj F).obj.map p₁.op s = ((piXPullback X A).obj F).obj.map p₂.op s)
    {V : Over X} (v : V ⟶ Y) (σ : ToType (((piXPullback X A).obj F).obj.obj (op V)))
    {e : (overPullback v g).left}
    (he : e ∈ ((piXPullback X A).obj F).bigEtaleEqLocus
      (((piXPullback X A).obj F).obj.map (overPullbackFst v g).op σ)
      (((piXPullback X A).obj F).obj.map (overPullbackSnd v g).op s)) :
    ∃ O : V.left.Opens, (overPullbackFst v g).left e ∈ O ∧
      ∀ ⦃R : Over X⦄ (a : R ⟶ V) (b : R ⟶ Z), a ≫ v = b ≫ g → Set.range a.left ⊆ O →
        ((piXPullback X A).obj F).obj.map a.op σ = ((piXPullback X A).obj F).obj.map b.op s := by
  let P := (piXPullback X A).obj F
  let q := overPullbackFst v g
  let m := overPullbackSnd v g
  have hqm := overPullback_condition v g
  let E := P.bigEtaleEqLocus (P.obj.map q.op σ) (P.obj.map m.op s)
  -- The descent condition on `s` makes `E` saturated for `q`.
  have hsat {e x : (overPullback v g).left} (he : e ∈ E) (hx : q.left e = q.left x) : x ∈ E := by
    refine mem_bigEtaleEqLocus_of_apply_eq F q (fun R r₁ r₂ hr ↦ ?_) (fun R r₁ r₂ hr ↦ ?_) he hx
    · rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hr]
    · rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
      refine hs _ _ ?_
      rw [Category.assoc, Category.assoc, ← hqm, ← Category.assoc, hr, Category.assoc]
  -- So `E` is the preimage of its image, which is open since `q` is a quotient map.
  have : Flat q.left := inferInstanceAs (Flat (pullback.fst v.left g.left))
  have : QuasiCompact q.left := inferInstanceAs (QuasiCompact (pullback.fst v.left g.left))
  have : Surjective q.left := inferInstanceAs (Surjective (pullback.fst v.left g.left))
  have hpre : q.left ⁻¹' (q.left '' (E : Set (overPullback v g).left)) = E :=
    Set.Subset.antisymm (fun _ hx ↦ by obtain ⟨e, he, hex⟩ := hx; exact hsat he hex)
      (Set.subset_preimage_image _ _)
  have hO : IsOpen (q.left '' (E : Set (overPullback v g).left)) :=
    (Flat.isQuotientMap_of_surjective q.left).isOpen_preimage.1 (hpre.symm ▸ E.isOpen)
  refine ⟨⟨_, hO⟩, ⟨e, he, rfl⟩, fun R a b hab ha ↦ ?_⟩
  -- Along `l : R ⟶ V ×_Y Z` lifting `a` and `b`, the pullbacks of `σ` and `s` agree, as `l` lands
  -- in `q⁻¹ O = E`.
  let l := overPullbackLift v g a b hab
  have hl : Set.range l.left ⊆ (E : Set (overPullback v g).left) := by
    rintro _ ⟨r, rfl⟩
    rw [← hpre, Set.mem_preimage, ← Scheme.Hom.comp_apply, ← Over.comp_left,
      overPullbackLift_fst]
    exact ha ⟨r, rfl⟩
  have h := (piXPullback_map_eq_map_iff_range_subset_bigEtaleEqLocus F _ _ l).2 hl
  rwa [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
    overPullbackLift_fst, overPullbackLift_snd] at h

/-- **Local descent.** Let `s` be a section of `π_X⁻¹ F` over `Z` whose pullbacks along any two
morphisms with equal composites with `g` agree. Every point `y` of `Y` lies in the image of an
étale morphism `v : V ⟶ Y` of `X`-schemes carrying a section `σ` that agrees with `s` on
`V ×_Y Z`: its pullback along any `a : R ⟶ V` is the pullback of `s` along any `b : R ⟶ Z` with
`a ≫ v = b ≫ g`. -/
private theorem exists_etale_section_of_flat_of_surjective
    (s : ToType (((piXPullback X A).obj F).obj.obj (op Z)))
    (hs : ∀ ⦃R : Over X⦄ (p₁ p₂ : R ⟶ Z), p₁ ≫ g = p₂ ≫ g →
      ((piXPullback X A).obj F).obj.map p₁.op s = ((piXPullback X A).obj F).obj.map p₂.op s)
    (y : Y.left) :
    ∃ (V : Over X) (v : V ⟶ Y) (σ : ToType (((piXPullback X A).obj F).obj.obj (op V))),
      Etale v.left ∧ y ∈ Set.range v.left ∧
        ∀ ⦃R : Over X⦄ (a : R ⟶ V) (b : R ⟶ Z), a ≫ v = b ≫ g →
          ((piXPullback X A).obj F).obj.map a.op σ = ((piXPullback X A).obj F).obj.map b.op s := by
  obtain ⟨z, rfl⟩ := g.left.surjective y
  obtain ⟨V, v, σ, e, hv, hez, he⟩ := exists_etale_mem_bigEtaleEqLocus F g s z
  obtain ⟨O, hO, hσO⟩ := exists_opens_forall_map_eq_of_mem_bigEtaleEqLocus F g s hs v σ he
  -- Restrict `σ` to the open neighbourhood `O` of the image of `e`.
  let ι : Over.mk (O.ι ≫ V.hom) ⟶ V := Over.homMk O.ι rfl
  refine ⟨_, ι ≫ v, ((piXPullback X A).obj F).obj.map ι.op σ, ?_, ⟨⟨_, hO⟩, ?_⟩,
    fun R b₁ b₂ hb ↦ ?_⟩
  · rw [Over.comp_left]
    exact inferInstanceAs (Etale (O.ι ≫ v.left))
  · -- The source of `ι` is `O` only after unfolding `Over.mk`, so `Scheme.Hom.comp_apply` does
    -- not rewrite the composite; state the application through `O.ι` directly.
    change v.left (O.ι ⟨_, hO⟩) = _
    rw [Scheme.Opens.ι_apply, ← Scheme.Hom.comp_apply, ← Over.comp_left, overPullback_condition,
      Over.comp_left, Scheme.Hom.comp_apply, hez]
  · rw [← Functor.map_comp_apply, ← op_comp]
    refine hσO (b₁ ≫ ι) b₂ (by rw [Category.assoc, hb]) ?_
    rintro _ ⟨r, rfl⟩
    rw [Over.comp_left, Scheme.Hom.comp_apply]
    exact (Scheme.Opens.range_ι O).subset ⟨_, rfl⟩

/-- **Descent of sections of `π_X⁻¹ F` along a flat, surjective, quasi-compact morphism** (the
gluing step of Stacks, Lemma 59.39.2). For a morphism `g : Z ⟶ Y` of `X`-schemes whose
underlying morphism is flat, surjective and quasi-compact, `π_X⁻¹ F` satisfies the sheaf
condition for the single morphism `g`. -/
theorem isSheafFor_piXPullback_singleton_of_flat_of_surjective
    [(etaleTopology.over X).HasSheafCompose (CategoryTheory.forget A)] :
    Presieve.IsSheafFor (((piXPullback X A).obj F).obj ⋙ CategoryTheory.forget A)
      (.singleton g) := by
  let P := (piXPullback X A).obj F
  rw [Presieve.isSheafFor_singleton]
  intro s hs
  refine existsUnique_of_exists_of_unique ?_ fun t₁ t₂ h₁ h₂ ↦
    piXPullback_map_injective_of_surjective F g (h₁.trans h₂.symm)
  choose V v σ hv hy hσ using
    exists_etale_section_of_flat_of_surjective F g s fun _ p₁ p₂ h ↦ hs p₁ p₂ h
  -- The étale neighbourhoods `v y` cover `Y`, and `π_X⁻¹ F` is an étale sheaf.
  have hcov : Sieve.ofArrows V v ∈ etaleTopology.over X Y := by
    rw [GrothendieckTopology.ofArrows_mem_over_iff]
    exact Precoverage.generate_mem_toGrothendieck
      ((ofArrows_mem_precoverage_iff _).2 ⟨fun y ↦ ⟨y, hy y⟩, hv⟩)
  have hP : Presieve.IsSheaf (etaleTopology.over X) (P.obj ⋙ CategoryTheory.forget A) :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      (GrothendieckTopology.HasSheafCompose.isSheaf P.obj P.property)
  obtain ⟨t, ht, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1
    ((Presieve.isSheafFor_iff_generate _).2 (hP _ hcov)) σ (fun i j R aᵢ aⱼ hij ↦ by
      -- `σ i` and `σ j` agree on `R`, since they agree after pulling back along the surjective
      -- base change `R ×_Y Z ⟶ R` of `g`.
      let c := overPullbackFst (aᵢ ≫ v i) g
      let d := overPullbackSnd (aᵢ ≫ v i) g
      have hcd := overPullback_condition (aᵢ ≫ v i) g
      have : Surjective c.left :=
        inferInstanceAs (Surjective (pullback.fst (aᵢ ≫ v i).left g.left))
      refine piXPullback_map_injective_of_surjective F c ?_
      change P.obj.map c.op (P.obj.map aᵢ.op (σ i)) = P.obj.map c.op (P.obj.map aⱼ.op (σ j))
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
        hσ i (c ≫ aᵢ) d (by rw [Category.assoc, hcd]),
        hσ j (c ≫ aⱼ) d (by rw [Category.assoc, ← hij, hcd])])
  refine ⟨t, eq_of_piXPullback_map_eq_of_iUnion_range_eq_univ F
    (fun y ↦ overPullbackSnd (v y) g) ?_ fun y ↦ ?_⟩
  · refine Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.2 ?_
    obtain ⟨p, hp⟩ := hy (g.left z)
    obtain ⟨w, -, hw⟩ := exists_overPullback_apply (v (g.left z)) g hp
    exact ⟨g.left z, w, hw⟩
  · change P.obj.map _ (P.obj.map g.op t) = P.obj.map _ s
    rw [← Functor.map_comp_apply, ← op_comp, ← overPullback_condition, op_comp,
      Functor.map_comp_apply]
    exact (congrArg _ (ht y)).trans (hσ y _ _ (overPullback_condition (v y) g))

/-- **`π_X⁻¹ F` is an fpqc sheaf** (Stacks, Lemma 59.39.2). For a sheaf `F` on the small étale
site of `X`, the presheaf of sets underlying the inverse image `π_X⁻¹ F : (f : T ⟶ X) ↦
Γ(T_ét, f⁻¹ F)` is a sheaf for the fpqc topology on `X`-schemes. -/
theorem isSheaf_piXPullback_fpqcTopology
    [(etaleTopology.over X).HasSheafCompose (CategoryTheory.forget A)] :
    Presieve.IsSheaf (fpqcTopology.over X)
      (((piXPullback X A).obj F).obj ⋙ CategoryTheory.forget A) := by
  let P := (piXPullback X A).obj F
  have hX (J : GrothendieckTopology Scheme.{u}) [J.Subcanonical] :
      Presieve.IsSheaf J (yoneda.obj X) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  -- Default instance search does not match Mathlib's generic source-locality instance here.
  have : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  have hP : Presieve.IsSheaf (etaleTopology.over X) (P.obj ⋙ CategoryTheory.forget A) :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      (GrothendieckTopology.HasSheafCompose.isSheaf P.obj P.property)
  rw [Over.isSheaf_over_iff_isSheaf_sigmaPresheaf _ (hX _), fpqcTopology_eq_propQCTopology]
  refine (isSheaf_type_propQCTopology_iff (P := @Flat) _).2 ⟨?_, fun f hf _ ↦ ?_⟩
  · rw [← Over.isSheaf_over_iff_isSheaf_sigmaPresheaf _ (hX _)]
    exact Presieve.isSheaf_of_le _
      (GrothendieckTopology.over_mono zariskiTopology_le_etaleTopology X) hP
  · have : Flat (Spec.map f) := hf
    rw [Presieve.isSheafFor_iff_generate, ← Presieve.ofArrows_pUnit.{0}]
    refine Over.isSheafFor_sigmaPresheaf (Sieve.ofArrows _ fun _ ↦ Spec.map f) ?_ fun h ↦ ?_
    · refine GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := fpqcTopology) _ _ ?_
      rw [Sieve.ofArrows, Presieve.ofArrows_pUnit, fpqcTopology_eq_propQCTopology]
      exact (Spec.map f).generate_singleton_mem_propQCTopology (P := @Flat) inferInstance
    · -- Over `(Spec R, h)`, the sieve is generated by the single morphism `Spec.map f` over `X`.
      let g : Over.mk (Spec.map f ≫ h) ⟶ Over.mk h := Over.homMk (Spec.map f) rfl
      have hsieve :
          (Sieve.overEquiv (Over.mk h)).symm (Sieve.ofArrows _ fun _ : PUnit.{1} ↦ Spec.map f) =
            Sieve.ofArrows _ fun _ : PUnit.{1} ↦ g :=
        (Sieve.overEquiv _).symm_apply_eq.mpr
          (Sieve.overEquiv_ofArrows (fun _ : PUnit.{1} ↦ Over.mk (Spec.map f ≫ h)) fun _ ↦ g).symm
      rw [hsieve, Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate, Presieve.ofArrows_pUnit]
      have : Flat g.left := inferInstanceAs (Flat (Spec.map f))
      have : Surjective g.left := inferInstanceAs (Surjective (Spec.map f))
      have : QuasiCompact g.left := inferInstanceAs (QuasiCompact (Spec.map f))
      exact isSheafFor_piXPullback_singleton_of_flat_of_surjective F g

/-- **`π_X⁻¹ F` is a sheaf for every topology coarser than the fpqc topology**, such as the
Zariski, étale and fppf topologies on `X`-schemes. -/
theorem isSheaf_piXPullback_of_le
    [(etaleTopology.over X).HasSheafCompose (CategoryTheory.forget A)]
    {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ fpqcTopology) :
    Presieve.IsSheaf (J.over X) (((piXPullback X A).obj F).obj ⋙ CategoryTheory.forget A) :=
  Presieve.isSheaf_of_le _ (GrothendieckTopology.over_mono hJ X)
    (isSheaf_piXPullback_fpqcTopology F)

/-- **`π_X⁻¹ F` is a sheaf with values in `A` for every topology coarser than the fpqc topology**,
when the forgetful functor of `A` reflects limits, as it does for abelian groups. -/
theorem isSheaf_obj_piXPullback_of_le
    [(etaleTopology.over X).HasSheafCompose (CategoryTheory.forget A)]
    [ReflectsLimitsOfSize.{u, u + 1} (CategoryTheory.forget A)]
    {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ fpqcTopology) :
    Presheaf.IsSheaf (J.over X) ((piXPullback X A).obj F).obj :=
  Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget A)
    ((isSheaf_iff_isSheaf_of_type _ _).2 (isSheaf_piXPullback_of_le F hJ))

end Descent

/- The results apply to abelian sheaves with coefficients in `AddCommGrpCat.{u + 1}`, for which the
inverse image `π_X⁻¹` exists on every scheme. The forgetful functor preserves filtered colimits of
size `u + 1`, hence of size `u`. -/
example (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) :
    Presieve.IsSheaf (fpqcTopology.over X)
      (((piXPullback X AddCommGrpCat.{u + 1}).obj F).obj ⋙ CategoryTheory.forget _) :=
  letI : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget AddCommGrpCat.{u + 1}) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
  F.isSheaf_piXPullback_fpqcTopology

end CategoryTheory.Sheaf
