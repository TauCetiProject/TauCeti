/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.OpenSubfunctor
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Sheaf
import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Fpqc
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Zariski.FlatEpi
import TauCeti.CategoryTheory.Sites.Subsheaf
import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# Closed subschemes and closed subfunctors of the points functor

Let `X` be a scheme over `Spec R`, given as a locally ringed space, and consider its points functor
`A ↦ X(A)` on commutative `R`-algebras. We show that closed subschemes of `X` are the same as closed
subfunctors of the points functor: a closed immersion of schemes gives a closed immersion of points
functors, and a closed subfunctor `G` is represented by a closed subscheme of `X`. On an affine open
`U` the ideal of this subscheme is the ideal of `Γ(X, U)` that cuts out `G` at the point
`Spec Γ(X, U) ⟶ X`. It follows that a morphism of schemes is a closed immersion exactly when it is
one on points.

We also show that the points functor of a quasi-compact scheme is not the union of a family of
proper Zariski subsheaves, because a finite affine open cover gives one affine scheme over `X`
through which all points factor locally.

## Main definitions

* `TauCeti.FunctorOfPoints.IsClosedSubfunctor.closedSubscheme`: the closed subscheme cut out by a
  closed subfunctor, with its inclusion `closedSubschemeι`, the isomorphism `closedSubschemeIso` of
  its points functor with the subfunctor, and the universal property `closedSubschemeLift`.

## Main results

* `TauCeti.CommAlgCat.le_of_inf_openPoints_le`: inclusions into a Zariski sheaf of points are local
  on the scheme.
* `TauCeti.CommAlgCat.exists_eq_top_of_iSup_eq_top`: a family of Zariski subsheaves with union the
  points functor of a quasi-compact scheme has a member equal to it.
* `TauCeti.CommAlgCat.range_pointsFunctor_map_closedSubschemeι`: the points of the closed subscheme
  are those of the closed subfunctor.
* `TauCeti.FunctorOfPoints.IsClosedImmersion.exists_isPullback_pointsFunctor_map`: the pullback of a
  closed immersion of presheaves to a scheme is a closed subscheme.
* `TauCeti.CommAlgCat.isClosedImmersion_iff_isClosedImmersion_pointsFunctor_map`: closed immersions
  of schemes are the morphisms that are closed immersions on points.

## References

* M. Demazure, P. Gabriel, *Groupes algébriques I*, I.2.4.
* J. C. Jantzen, *Representations of algebraic groups*, I.1.12.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace TauCeti.CommAlgCat

open _root_.CommAlgCat TauCeti.FunctorOfPoints TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {X Y : Over (Spec (CommRingCat.of R))}

/-- **Inclusions into a Zariski sheaf of points are local on the scheme.** Let the opens `U i` cover
`X`, let `G` and `G'` be subfunctors of the points functor of `X`, and suppose that `G'` is a
Zariski sheaf; this holds for closed subfunctors. If the points of `G` landing in some `U i` lie in
`G'`, then `G ≤ G'`. -/
theorem le_of_inf_openPoints_le {G G' : Subfunctor ((pointsFunctor R).obj X)}
    (hG' : Presieve.IsSheaf (zariskiTopology R) G'.toFunctor) {ι : Type*}
    {U : ι → X.left.Opens} (hU : iSup U = ⊤) (h : ∀ i, G ⊓ openPoints X (U i) ≤ G') : G ≤ G' := by
  rintro ⟨⟨A⟩⟩ y hy
  refine (G'.isSheaf_iff
    ((isSheaf_iff_isSheaf_of_type _ _).1 X.isSheaf_pointsFunctor_obj_zariskiTopology)).1 hG' _ _ <|
    (zariskiTopology R).superset_covering (fun B g hg ↦ ?_) <|
      (jointlySurjectiveZariski_iff_sieveOfSection _).1
        (jointlySurjectiveZariski_openPoints_of_iSup_eq_top hU) A y
  obtain ⟨i, hi⟩ := (Subfunctor.mem_sieveOfSection_iSup_iff _ _).1 hg
  exact h i _ ⟨G.map g.op hy, hi⟩

/-- A closed subfunctor of the points functor of a scheme is a Zariski sheaf. -/
theorem _root_.TauCeti.FunctorOfPoints.IsClosedSubfunctor.isSheaf_zariskiTopology
    {G : Subfunctor ((pointsFunctor R).obj X)} (hG : IsClosedSubfunctor G) :
    Presieve.IsSheaf (zariskiTopology R) G.toFunctor :=
  hG.isSheaf_of_le (zariskiTopology_le_fpqcTopology R)
    ((isSheaf_iff_isSheaf_of_type _ _).1 X.isSheaf_pointsFunctor_obj_zariskiTopology)

/-! ### Points of affine opens -/

/-- For a morphism `g : Spec B ⟶ X`, regard `B` as an `R`-algebra through `Spec B ⟶ X ⟶ Spec R` and
`g` as a point of `X`. A point `Spec A ⟶ Spec B ⟶ X` given by a ring map `ψ : B ⟶ A` is the
restriction of this point along `ψ`, which is a map of `R`-algebras. -/
private theorem exists_point_of_hom {B : CommRingCat.{u}} (g : Spec B ⟶ X.left) :
    ∃ (_ : Algebra R B) (x : ((pointsFunctor R).obj X).obj (op (op (CommAlgCat.of R B)))),
      ∀ ⦃A : CommAlgCat.{u} R⦄ (y : ((pointsFunctor R).obj X).obj (op (op A)))
        (ψ : B ⟶ .of A), Spec.map ψ ≫ g = pointHom y →
          ∃ φ : CommAlgCat.of R B ⟶ A, φ.hom.toRingHom = ψ.hom ∧
            ((pointsFunctor R).obj X).map φ.op.op x = y := by
  let : Algebra R B := (Spec.preimage (g ≫ X.hom)).hom.toAlgebra
  have halg : Spec.map (CommRingCat.ofHom (algebraMap R B)) = g ≫ X.hom := Spec.map_preimage _
  refine ⟨this, Over.homMk g halg.symm, fun A y ψ hψ ↦ ?_⟩
  have hR : CommRingCat.ofHom (algebraMap R B) ≫ ψ =
      CommRingCat.ofHom (algebraMap R A) := Spec.map_injective <| by
    rw [Spec.map_comp, halg, reassoc_of% hψ]
    exact Over.w y
  exact ⟨ofHom { ψ.hom with commutes' := fun r ↦ congr($(hR).hom r) }, rfl,
    Over.OverMorphism.ext hψ⟩

/-- A point landing in an affine open `U` factors through `Spec Γ(X, U)`. -/
private theorem exists_specMap_comp_fromSpec_eq {U : X.left.Opens} (hU : IsAffineOpen U)
    {A : CommAlgCat.{u} R} {y : ((pointsFunctor R).obj X).obj (op (op A))}
    (hy : y ∈ (openPoints X U).obj _) :
    ∃ ψ : Γ(X.left, U) ⟶ .of A, Spec.map ψ ≫ hU.fromSpec = pointHom y := by
  have hr := ((mem_openPoints_iff _ y).1 hy).trans_eq hU.range_fromSpec.symm
  exact ⟨Spec.preimage (IsOpenImmersion.lift _ (pointHom y) hr), by
    rw [Spec.map_preimage, IsOpenImmersion.lift_fac]⟩

/-- **A quasi-compact scheme is not a union of proper subsheaves of points.** If the points functor
of a quasi-compact scheme `X` over `Spec R` is the union of a family of Zariski subsheaves, for
instance of closed subfunctors, then it is equal to one of them. -/
theorem exists_eq_top_of_iSup_eq_top [CompactSpace X.left] {ι : Sort*}
    {G : ι → Subfunctor ((pointsFunctor R).obj X)}
    (hG : ∀ i, Presieve.IsSheaf (zariskiTopology R) (G i).toFunctor) (h : ⨆ i, G i = ⊤) :
    ∃ i, G i = ⊤ := by
  obtain ⟨s, hs, hU⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.1
    (show IsCompact ((⊤ : X.left.Opens) : Set X.left) from isCompact_univ)
  have : Finite s := hs
  -- The disjoint union of a finite affine open cover is affine, so its map to `X` is a point of `X`
  -- and lies in some `G i`.
  let B (U : s) : CommRingCat := Γ(X.left, U)
  let c : (∐ fun U ↦ Spec (B U)) ⟶ X.left := Limits.Sigma.desc fun U ↦ U.val.property.fromSpec
  obtain ⟨_, x, hx⟩ := exists_point_of_hom (inv (sigmaSpec B) ≫ c)
  have hxG : x ∈ (⨆ i, G i).obj _ := h ▸ Set.mem_univ x
  rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hxG
  obtain ⟨i, hi⟩ := hxG
  -- Every point landing in a member of the cover is a restriction of this point.
  refine ⟨i, top_le_iff.1 <| le_of_inf_openPoints_le (hG i) (U := fun U : s ↦ (U : X.left.Opens))
    (by rw [iSup_subtype', eq_comm] at hU; exact hU) ?_⟩
  rintro U ⟨⟨A⟩⟩ y ⟨-, hy⟩
  obtain ⟨ψ, hψ⟩ := exists_specMap_comp_fromSpec_eq U.val.property hy
  obtain ⟨φ, -, rfl⟩ := hx y (CommRingCat.ofHom (Pi.evalRingHom _ U) ≫ ψ) <| by
    rw [Spec.map_comp, Category.assoc, ← ι_sigmaSpec B U, Category.assoc,
      IsIso.hom_inv_id_assoc, Limits.Sigma.ι_comp_desc, hψ]
  exact (G i).map φ.op.op hi

/-! ### Closed immersions -/

/-- A closed immersion of schemes over `Spec R` gives a closed immersion of points functors. -/
theorem isClosedImmersion_pointsFunctor_map (f : Y ⟶ X) [IsClosedImmersion f.left] :
    FunctorOfPoints.IsClosedImmersion ((pointsFunctor R).map f) := by
  have : Mono f := Over.mono_of_mono_left f
  refine ⟨fun A ↦ (mono_iff_injective _).1 inferInstance, (isClosedSubfunctor_iff _).2 fun A x ↦ ?_⟩
  -- The pullback of `f` along `x` is the closed immersion `Spec (A ⧸ I) ⟶ Spec A` of an ideal `I`.
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.1
    (inferInstance : IsClosedImmersion (Limits.pullback.snd f.left (pointHom x)))
  have hc := Limits.pullback.condition (f := f.left) (g := pointHom x)
  refine ⟨I, fun B φ ↦ ⟨?_, fun h ↦ ?_⟩⟩
  · rintro ⟨y, hy⟩ a ha
    have hy' : pointHom y ≫ f.left = Spec.map (CommRingCat.ofHom φ.hom.toRingHom) ≫ pointHom x :=
      congrArg pointHom hy
    let l := Limits.pullback.lift _ _ hy'
    have hl : Spec.map (Spec.preimage (l ≫ e.hom)) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) =
          Spec.map (CommRingCat.ofHom φ.hom.toRingHom) := by
      rw [Spec.map_preimage, Category.assoc, ← he, Limits.pullback.lift_snd]
    rw [← Spec.map_comp] at hl
    have := congr($(Spec.map_injective hl).hom a)
    simpa [Ideal.Quotient.eq_zero_iff_mem.2 ha] using this.symm
  · let ψ : A ⧸ I →+* B := Ideal.Quotient.lift I φ.hom.toRingHom h
    have hψ : Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) =
        Spec.map (CommRingCat.ofHom φ.hom.toRingHom) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Ideal.Quotient.lift_comp_mk]
    have hl : (Spec.map (CommRingCat.ofHom ψ) ≫ e.inv ≫ Limits.pullback.fst _ _) ≫ f.left =
        pointHom (((pointsFunctor R).obj X).map φ.op.op x) := by
      rw [pointHom_map, ← hψ, Category.assoc, Category.assoc, Category.assoc, hc, he,
        Category.assoc, e.inv_hom_id_assoc]
    exact ⟨Over.homMk _ ((congrArg (_ ≫ ·) (Over.w f).symm).trans <|
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ X.hom) hl).trans <|
        Over.w (((pointsFunctor R).obj X).map φ.op.op x)),
      Over.OverMorphism.ext hl⟩

/-! ### The closed subscheme of a closed subfunctor -/

section ClosedSubscheme

variable {G : Subfunctor ((pointsFunctor R).obj X)}

/-- For an affine open `U` of `X`, the ideal `I` of `Γ(X, U)` cuts out the subfunctor `G` on `U`: a
point `Spec A ⟶ U ⟶ X`, given by a ring map `ψ : Γ(X, U) ⟶ A`, lies in `G` iff `ψ` kills `I`. -/
private def CutsOutOn (G : Subfunctor ((pointsFunctor R).obj X)) {U : X.left.Opens}
    (hU : IsAffineOpen U) (I : Ideal Γ(X.left, U)) : Prop :=
  ∀ ⦃A : CommAlgCat.{u} R⦄ (y : ((pointsFunctor R).obj X).obj (op (op A)))
    (ψ : Γ(X.left, U) ⟶ .of A), Spec.map ψ ≫ hU.fromSpec = pointHom y →
      (y ∈ G.obj _ ↔ ∀ a ∈ I, ψ.hom a = 0)

private theorem exists_cutsOutOn (hG : IsClosedSubfunctor G) {U : X.left.Opens}
    (hU : IsAffineOpen U) : ∃ I, CutsOutOn G hU I := by
  obtain ⟨_, x, hx⟩ := exists_point_of_hom hU.fromSpec
  obtain ⟨I, hI⟩ := (isClosedSubfunctor_iff G).1 hG _ x
  refine ⟨I, fun A y ψ hψ ↦ ?_⟩
  obtain ⟨φ, hφ, rfl⟩ := hx y ψ hψ
  rw [← hφ]
  exact hI A φ

/-- Two ideals cutting out the same subfunctor on an affine open agree. -/
private theorem CutsOutOn.le {U : X.left.Opens} {hU : IsAffineOpen U} {I J : Ideal Γ(X.left, U)}
    (hI : CutsOutOn G hU I) (hJ : CutsOutOn G hU J) : I ≤ J := by
  -- Test on the point `Spec (Γ(X, U) ⧸ J) ⟶ X`.
  let z := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ hU.fromSpec
  let : Algebra R (Γ(X.left, U) ⧸ J) := (Spec.preimage (z ≫ X.hom)).hom.toAlgebra
  let y : ((pointsFunctor R).obj X).obj (op (op (CommAlgCat.of R (Γ(X.left, U) ⧸ J)))) :=
    Over.homMk z (Spec.map_preimage _).symm
  intro a ha
  exact Ideal.Quotient.eq_zero_iff_mem.1 <| (hI y _ rfl).1
    ((hJ y (CommRingCat.ofHom (Ideal.Quotient.mk J)) rfl).2
      fun b hb ↦ Ideal.Quotient.eq_zero_iff_mem.2 hb) a ha

/-- The ideal cutting out a subfunctor on an affine open `U` restricts to the ideal cutting it out
on a basic open of `U`. -/
private theorem CutsOutOn.map_basicOpen {U : X.left.Opens} {hU : IsAffineOpen U}
    {I : Ideal Γ(X.left, U)} (h : CutsOutOn G hU I) (f : Γ(X.left, U)) :
    CutsOutOn G (hU.basicOpen f)
      (I.map (X.left.presheaf.map (homOfLE <| X.left.basicOpen_le f).op).hom) := by
  intro A y ψ hψ
  rw [h y (X.left.presheaf.map (homOfLE <| X.left.basicOpen_le f).op ≫ ψ)
    (by rw [Spec.map_comp, Category.assoc, hU.map_fromSpec (hU.basicOpen f), hψ])]
  exact (Ideal.map_le_iff_le_comap (K := RingHom.ker ψ.hom)).symm

/-- **The ideal sheaf of a closed subfunctor.** For a closed subfunctor `G` of the points functor of
`X`, its component at an affine open `U` is the ideal of `Γ(X, U)` which cuts out `G` on the points
`Spec A ⟶ X` factoring through `U`. -/
private noncomputable def _root_.TauCeti.FunctorOfPoints.IsClosedSubfunctor.idealSheafData
    (hG : IsClosedSubfunctor G) : X.left.IdealSheafData where
  ideal U := (exists_cutsOutOn hG U.property).choose
  map_ideal_basicOpen U f :=
    have h := (exists_cutsOutOn hG U.property).choose_spec.map_basicOpen f
    have hf := (exists_cutsOutOn hG (X.left.affineBasicOpen f).property).choose_spec
    le_antisymm (h.le hf) (hf.le h)

private theorem cutsOutOn_idealSheafData (hG : IsClosedSubfunctor G) (U : X.left.affineOpens) :
    CutsOutOn G U.property (hG.idealSheafData.ideal U) :=
  (exists_cutsOutOn hG U.property).choose_spec

/-- The closed subscheme of `X` cut out by a closed subfunctor of its points functor. -/
noncomputable def _root_.TauCeti.FunctorOfPoints.IsClosedSubfunctor.closedSubscheme
    (hG : IsClosedSubfunctor G) : Over (Spec (CommRingCat.of R)) :=
  Over.mk (hG.idealSheafData.subschemeι ≫ X.hom)

/-- The inclusion into `X` of the closed subscheme cut out by a closed subfunctor. -/
noncomputable def _root_.TauCeti.FunctorOfPoints.IsClosedSubfunctor.closedSubschemeι
    (hG : IsClosedSubfunctor G) : hG.closedSubscheme ⟶ X :=
  Over.homMk hG.idealSheafData.subschemeι

instance (hG : IsClosedSubfunctor G) : IsClosedImmersion hG.closedSubschemeι.left :=
  inferInstanceAs (IsClosedImmersion hG.idealSheafData.subschemeι)

instance (hG : IsClosedSubfunctor G) : Mono hG.closedSubschemeι := Over.mono_of_mono_left _

/-- The closed subscheme of an ideal sheaf `I` is cut out on an affine open `U` by `I(U)`. -/
private theorem cutsOutOn_range_pointsFunctor_map (hG : IsClosedSubfunctor G)
    (U : X.left.affineOpens) :
    CutsOutOn (Subfunctor.range ((pointsFunctor R).map hG.closedSubschemeι)) U.property
      (hG.idealSheafData.ideal U) := by
  intro A x ψ hψ
  let I := hG.idealSheafData
  -- The preimage of `U` in the closed subscheme is `Spec (Γ(X, U) ⧸ I(U))`.
  let c : Spec (.of (Γ(X.left, U) ⧸ I.ideal U)) ⟶ I.subscheme := I.subschemeCover.f U
  have : IsOpenImmersion c := I.subschemeCover.map_prop U
  have : IsOpenImmersion U.property.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec _
  have hc : c ≫ I.subschemeι =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫ U.property.fromSpec :=
    (I.subschemeCover_map_subschemeι U).trans (I.glueDataObjι_ι U)
  constructor
  · rintro ⟨y, hy⟩ a ha
    let y' : Spec (.of A) ⟶ I.subscheme := pointHom y
    have hy' : y' ≫ I.subschemeι = Spec.map ψ ≫ U.property.fromSpec :=
      (congrArg pointHom hy).trans hψ.symm
    have hr : Set.range y' ⊆ Set.range c := by
      refine Set.Subset.trans ?_ (I.opensRange_subschemeCover_map U).ge
      rintro _ ⟨p, rfl⟩
      exact ((Scheme.Hom.range_comp_subset_range (Spec.map ψ) U.property.fromSpec).trans
        U.property.range_fromSpec.le) (hy' ▸ ⟨p, rfl⟩)
    have hl : Spec.map (Spec.preimage (IsOpenImmersion.lift c y' hr)) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) = Spec.map ψ := by
      rw [← cancel_mono U.property.fromSpec, Category.assoc, ← hc, Spec.map_preimage,
        IsOpenImmersion.lift_fac_assoc, hy']
    rw [← Spec.map_comp] at hl
    have := congr($(Spec.map_injective hl).hom a)
    simpa [I, Ideal.Quotient.eq_zero_iff_mem.2 ha] using this.symm
  · intro h
    have hl : (Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift _ ψ.hom h)) ≫ c) ≫
        I.subschemeι = pointHom x := by
      rw [Category.assoc, hc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
        Ideal.Quotient.lift_comp_mk, CommRingCat.ofHom_hom, hψ]
    exact ⟨Over.homMk _ ((Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ X.hom) hl).trans (Over.w x)), Over.OverMorphism.ext hl⟩

/-- A subfunctor cut out on every affine open of `X` by the same ideals as a closed subfunctor `G'`
is contained in `G'`. -/
private theorem le_of_cutsOutOn {G' : Subfunctor ((pointsFunctor R).obj X)}
    (hG' : IsClosedSubfunctor G') (I : ∀ U : X.left.affineOpens, Ideal Γ(X.left, U))
    (h : ∀ U : X.left.affineOpens, CutsOutOn G U.property (I U))
    (h' : ∀ U : X.left.affineOpens, CutsOutOn G' U.property (I U)) : G ≤ G' := by
  refine le_of_inf_openPoints_le hG'.isSheaf_zariskiTopology (iSup_affineOpens_eq_top _) ?_
  rintro U ⟨⟨A⟩⟩ y ⟨hy, hyU⟩
  obtain ⟨ψ, hψ⟩ := exists_specMap_comp_fromSpec_eq U.property hyU
  exact (h' U y ψ hψ).2 ((h U y ψ hψ).1 hy)

/-- The points of the closed subscheme cut out by a closed subfunctor `G` are those of `G`. -/
@[simp]
theorem range_pointsFunctor_map_closedSubschemeι (hG : IsClosedSubfunctor G) :
    Subfunctor.range ((pointsFunctor R).map hG.closedSubschemeι) = G :=
  le_antisymm
    (le_of_cutsOutOn hG _ (cutsOutOn_range_pointsFunctor_map hG) (cutsOutOn_idealSheafData hG))
    (le_of_cutsOutOn (isClosedImmersion_pointsFunctor_map _).isClosedSubfunctor_range _
      (cutsOutOn_idealSheafData hG) (cutsOutOn_range_pointsFunctor_map hG))

/-- **Closed subfunctors are closed subschemes.** A closed subfunctor `G` of the points functor of
`X` is represented by the closed subscheme of `X` which it cuts out. -/
noncomputable def _root_.TauCeti.FunctorOfPoints.IsClosedSubfunctor.closedSubschemeIso
    (hG : IsClosedSubfunctor G) : (pointsFunctor R).obj hG.closedSubscheme ≅ G.toFunctor :=
  have := (isClosedImmersion_pointsFunctor_map hG.closedSubschemeι).mono
  Subfunctor.isoOfRangeEq _ (range_pointsFunctor_map_closedSubschemeι hG)

@[reassoc (attr := simp)]
theorem _root_.TauCeti.FunctorOfPoints.IsClosedSubfunctor.closedSubschemeIso_hom_ι
    (hG : IsClosedSubfunctor G) :
    hG.closedSubschemeIso.hom ≫ G.ι = (pointsFunctor R).map hG.closedSubschemeι :=
  have := (isClosedImmersion_pointsFunctor_map hG.closedSubschemeι).mono
  Subfunctor.isoOfRangeEq_hom_ι _ _

/-- **The universal property of the closed subscheme of a closed subfunctor.** A morphism `f` to `X`
whose points lie in the closed subfunctor `G` factors through the closed subscheme cut out by
`G`. -/
noncomputable def _root_.TauCeti.FunctorOfPoints.IsClosedSubfunctor.closedSubschemeLift
    (hG : IsClosedSubfunctor G) (f : Y ⟶ X)
    (hf : Subfunctor.range ((pointsFunctor R).map f) ≤ G) : Y ⟶ hG.closedSubscheme :=
  (fullyFaithfulPointsFunctor R).preimage (Subfunctor.lift _ hf ≫ hG.closedSubschemeIso.inv)

@[reassoc (attr := simp)]
theorem _root_.TauCeti.FunctorOfPoints.IsClosedSubfunctor.closedSubschemeLift_ι
    (hG : IsClosedSubfunctor G) (f : Y ⟶ X)
    (hf : Subfunctor.range ((pointsFunctor R).map f) ≤ G) :
    hG.closedSubschemeLift f hf ≫ hG.closedSubschemeι = f :=
  (pointsFunctor R).map_injective <| by
    rw [Functor.map_comp, IsClosedSubfunctor.closedSubschemeLift,
      Functor.FullyFaithful.map_preimage, ← hG.closedSubschemeIso_hom_ι, Category.assoc,
      Iso.inv_hom_id_assoc, Subfunctor.lift_ι]

/-- **Closed immersions pull back to closed subschemes.** The pullback of a closed immersion of
presheaves `p : G ⟶ F` along a morphism to `F` from the points functor of `X` is the points functor
of a closed subscheme of `X`. -/
theorem _root_.TauCeti.FunctorOfPoints.IsClosedImmersion.exists_isPullback_pointsFunctor_map
    {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} {p : G ⟶ F} (hp : FunctorOfPoints.IsClosedImmersion p)
    (x : (pointsFunctor R).obj X ⟶ F) :
    ∃ (Z : Over (Spec (CommRingCat.of R))) (i : Z ⟶ X) (y : (pointsFunctor R).obj Z ⟶ G),
      IsClosedImmersion i.left ∧ IsPullback y ((pointsFunctor R).map i) p x := by
  have := hp.mono
  have hS := hp.isClosedSubfunctor_range.preimage x
  have := (isClosedImmersion_pointsFunctor_map hS.closedSubschemeι).mono
  let e := Subfunctor.isoOfRangeEq p rfl
  refine ⟨hS.closedSubscheme, hS.closedSubschemeι,
    hS.closedSubschemeIso.hom ≫ (Subfunctor.range p).fromPreimage x ≫ e.inv, inferInstance,
    NatTrans.isPullback_of_preimage_range _ _ _ _ ?_
      (range_pointsFunctor_map_closedSubschemeι hS).symm⟩
  rw [Category.assoc, Category.assoc, e.inv_comp_eq.2 (Subfunctor.isoOfRangeEq_hom_ι p rfl).symm,
    Subfunctor.fromPreimage_ι, hS.closedSubschemeIso_hom_ι_assoc]

end ClosedSubscheme

/-- **Closed immersions in terms of points.** A morphism `f` of LRS-schemes over `Spec R` is a
closed immersion iff its map of points functors is a closed immersion of presheaves. -/
theorem isClosedImmersion_iff_isClosedImmersion_pointsFunctor_map (f : Y ⟶ X) :
    IsClosedImmersion f.left ↔ FunctorOfPoints.IsClosedImmersion ((pointsFunctor R).map f) := by
  refine ⟨fun _ ↦ isClosedImmersion_pointsFunctor_map f, fun h ↦ ?_⟩
  have := h.mono
  -- `f` is the inclusion of the closed subscheme cut out by its range.
  let hG := h.isClosedSubfunctor_range
  let e := (fullyFaithfulPointsFunctor R).preimageIso
    (asIso (Subfunctor.toRange ((pointsFunctor R).map f)) ≪≫ hG.closedSubschemeIso.symm)
  have he : e.hom ≫ hG.closedSubschemeι = f := (pointsFunctor R).map_injective <| by
    rw [Functor.map_comp, Functor.FullyFaithful.preimageIso_hom,
      Functor.FullyFaithful.map_preimage, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc,
      ← hG.closedSubschemeIso_hom_ι, Iso.inv_hom_id_assoc, Subfunctor.toRange_ι]
  rw [← he, Over.comp_left]
  infer_instance

end TauCeti.CommAlgCat
