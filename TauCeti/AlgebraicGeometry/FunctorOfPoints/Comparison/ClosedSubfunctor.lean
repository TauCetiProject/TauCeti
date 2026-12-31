/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.OpenSubfunctor
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Sheaf
import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Sheaf
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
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

## Main definitions

* `TauCeti.FunctorOfPoints.IsClosedSubfunctor.closedSubscheme`: the closed subscheme cut out by a
  closed subfunctor, with its inclusion `closedSubschemeι`, the isomorphism `closedSubschemeIso` of
  its points functor with the subfunctor, and the universal property `closedSubschemeLift`.
* `TauCeti.FunctorOfPoints.IsClosedSubfunctor.isoClosedSubscheme`: a closed subscheme with the same
  points is isomorphic to it.

## Main results

* `TauCeti.CommAlgCat.range_pointsFunctor_map_closedSubschemeι`: the points of the closed subscheme
  are those of the closed subfunctor.
* `TauCeti.FunctorOfPoints.IsClosedSubfunctor.mem_iff_ideal_ker_closedSubschemeι_le`: its ideal on an
  affine open cuts out the subfunctor there.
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

/-! ### Closed immersions -/

/-- A closed immersion of schemes over `Spec R` gives a closed immersion of points functors. -/
theorem isClosedImmersion_pointsFunctor_map (f : Y ⟶ X) [IsClosedImmersion f.left] :
    FunctorOfPoints.IsClosedImmersion ((pointsFunctor R).map f) := by
  have : Mono f := Over.mono_of_mono_left f
  refine ⟨fun A ↦ (mono_iff_injective _).1 inferInstance, (isClosedSubfunctor_iff _).2 fun A x ↦ ?_⟩
  obtain ⟨I, -, hI⟩ := Scheme.Hom.exists_ideal_le_ker_iff_factors f.left (pointHom x)
  refine ⟨I, fun B φ ↦ ?_⟩
  rw [mem_range_pointsFunctor_map_iff, pointHom_map, ← hI]
  simp only [IsMemLE.le_iff_mem_imp_mem, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

/-! ### The closed subscheme of a closed subfunctor -/

section ClosedSubscheme

variable {G : Subfunctor ((pointsFunctor R).obj X)}

/-- For an affine open `U` of `X`, the ideal `I` of `Γ(X, U)` cuts out the subfunctor `G` on `U`: a
point `Spec A ⟶ U ⟶ X`, given by a ring map `ψ : Γ(X, U) ⟶ A`, lies in `G` iff `ψ` kills `I`. -/
private def CutsOutOn (G : Subfunctor ((pointsFunctor R).obj X)) {U : X.left.Opens}
    (hU : IsAffineOpen U) (I : Ideal Γ(X.left, U)) : Prop :=
  ∀ ⦃A : CommAlgCat.{u} R⦄ (y : ((pointsFunctor R).obj X).obj (op (op A)))
    (ψ : Γ(X.left, U) ⟶ .of A), Spec.map ψ ≫ hU.fromSpec = pointHom y →
      (y ∈ G.obj _ ↔ I ≤ RingHom.ker ψ.hom)

private theorem exists_cutsOutOn (hG : IsClosedSubfunctor G) {U : X.left.Opens}
    (hU : IsAffineOpen U) : ∃ I, CutsOutOn G hU I := by
  obtain ⟨I, hI⟩ := (isClosedSubfunctor_iff G).1 hG _ (pointOfHom hU.fromSpec)
  refine ⟨I, fun A y ψ hψ ↦ ?_⟩
  obtain ⟨φ, hφ, rfl⟩ := exists_map_pointOfHom_eq _ y ψ hψ
  simp only [IsMemLE.le_iff_mem_imp_mem, RingHom.mem_ker, ← hφ]
  exact hI A φ

/-- Two ideals cutting out the same subfunctor on an affine open agree. -/
private theorem CutsOutOn.le {U : X.left.Opens} {hU : IsAffineOpen U} {I J : Ideal Γ(X.left, U)}
    (hI : CutsOutOn G hU I) (hJ : CutsOutOn G hU J) : I ≤ J := by
  -- Test on the point `Spec (Γ(X, U) ⧸ J) ⟶ X`.
  let π : Γ(X.left, U) ⟶ .of (Γ(X.left, U) ⧸ J) := CommRingCat.ofHom (Ideal.Quotient.mk J)
  let g := Spec.map π ≫ hU.fromSpec
  let _ := algebraOfHom g
  let y : ((pointsFunctor R).obj X).obj (op (op (CommAlgCat.of R (Γ(X.left, U) ⧸ J)))) :=
    pointOfHom g
  have hy : pointHom y = g := pointHom_pointOfHom g
  have hπ : RingHom.ker π.hom = J := by rw [CommRingCat.hom_ofHom, Ideal.mk_ker]
  exact ((hI y π hy.symm).1 ((hJ y π hy.symm).2 hπ.ge)).trans hπ.le

/-- The ideal cutting out a subfunctor on an affine open `U` restricts to the ideal cutting it out
on a basic open of `U`. -/
private theorem CutsOutOn.map_basicOpen {U : X.left.Opens} {hU : IsAffineOpen U}
    {I : Ideal Γ(X.left, U)} (h : CutsOutOn G hU I) (f : Γ(X.left, U)) :
    CutsOutOn G (hU.basicOpen f)
      (I.map (X.left.presheaf.map (homOfLE <| X.left.basicOpen_le f).op).hom) := by
  intro A y ψ hψ
  rw [h y (X.left.presheaf.map (homOfLE <| X.left.basicOpen_le f).op ≫ ψ)
    (by rw [Spec.map_comp, Category.assoc, hU.map_fromSpec (hU.basicOpen f), hψ]),
    Ideal.map_le_iff_le_comap, RingHom.comap_ker, CommRingCat.hom_comp]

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
  hG.idealSheafData.subschemeOver X.hom

/-- The inclusion into `X` of the closed subscheme cut out by a closed subfunctor. -/
noncomputable def _root_.TauCeti.FunctorOfPoints.IsClosedSubfunctor.closedSubschemeι
    (hG : IsClosedSubfunctor G) : hG.closedSubscheme ⟶ X :=
  hG.idealSheafData.subschemeOverι X.hom

instance (hG : IsClosedSubfunctor G) : IsClosedImmersion hG.closedSubschemeι.left :=
  hG.idealSheafData.isClosedImmersion_subschemeOverι_left X.hom

instance (hG : IsClosedSubfunctor G) : Mono hG.closedSubschemeι :=
  hG.idealSheafData.mono_subschemeOverι X.hom

/-- The ideal sheaf of the closed subscheme cut out by `G` is `idealSheafData`. -/
private theorem ker_closedSubschemeι_left (hG : IsClosedSubfunctor G) :
    hG.closedSubschemeι.left.ker = hG.idealSheafData :=
  (congrArg Scheme.Hom.ker (hG.idealSheafData.subschemeOverι_left X.hom)).trans
    hG.idealSheafData.ker_subschemeι

/-- **The ideal of the closed subscheme of a closed subfunctor.** On an affine open `U` of `X`, the
closed subscheme cut out by `G` is given by the ideal of `Γ(X, U)` that cuts out `G`: a point
`Spec A ⟶ U ⟶ X`, given by a ring map `ψ : Γ(X, U) ⟶ A`, lies in `G` iff `ψ` kills this ideal. -/
theorem _root_.TauCeti.FunctorOfPoints.IsClosedSubfunctor.mem_iff_ideal_ker_closedSubschemeι_le
    (hG : IsClosedSubfunctor G) (U : X.left.affineOpens) {A : CommAlgCat.{u} R}
    (y : ((pointsFunctor R).obj X).obj (op (op A))) (ψ : Γ(X.left, U) ⟶ .of A)
    (hψ : Spec.map ψ ≫ U.property.fromSpec = pointHom y) :
    y ∈ G.obj _ ↔ hG.closedSubschemeι.left.ker.ideal U ≤ RingHom.ker ψ.hom := by
  rw [ker_closedSubschemeι_left]
  exact cutsOutOn_idealSheafData hG U y ψ hψ

/-- On an affine open `U`, the points of a closed subscheme are cut out by its ideal. -/
private theorem cutsOutOn_range_pointsFunctor_map (f : Y ⟶ X) [IsClosedImmersion f.left]
    (U : X.left.affineOpens) :
    CutsOutOn (Subfunctor.range ((pointsFunctor R).map f)) U.property (f.left.ker.ideal U) := by
  intro A x ψ hψ
  -- A point `x` factors through `f` iff the kernel of `x` contains the ideal sheaf of `f`. By
  -- definition of `pointsFunctor`, points are morphisms over `Spec R`, on which `f` acts by
  -- composition.
  have h : x ∈ (Subfunctor.range ((pointsFunctor R).map f)).obj _ ↔
      f.left.ker ≤ (pointHom x).ker := exists_over_comp_eq_iff_ker_le_ker f x
  rw [h, ← hψ, Scheme.Hom.ker_comp, Scheme.IdealSheafData.le_map_iff_comap_le,
    Scheme.IdealSheafData.comap_fromSpec_eq_ofIdealTop _ U.property,
    Ideal.ofIdealTop_le_ker_Spec_map_iff]

/-- A subfunctor cut out on every affine open of `X` by the same ideals as a closed subfunctor `G'`
is contained in `G'`. -/
private theorem le_of_cutsOutOn {G' : Subfunctor ((pointsFunctor R).obj X)}
    (hG' : IsClosedSubfunctor G') (I : ∀ U : X.left.affineOpens, Ideal Γ(X.left, U))
    (h : ∀ U : X.left.affineOpens, CutsOutOn G U.property (I U))
    (h' : ∀ U : X.left.affineOpens, CutsOutOn G' U.property (I U)) : G ≤ G' := by
  refine le_of_inf_openPoints_le (hG'.isSheaf
    ((isSheaf_iff_isSheaf_of_type _ _).1 X.isSheaf_pointsFunctor_obj_zariskiTopology))
    (iSup_affineOpens_eq_top _) ?_
  rintro U ⟨⟨A⟩⟩ y ⟨hy, hyU⟩
  obtain ⟨ψ, hψ⟩ := U.property.exists_SpecMap_comp_fromSpec_eq _ ((mem_openPoints_iff _ y).1 hyU)
  exact (h' U y ψ hψ).2 ((h U y ψ hψ).1 hy)

/-- The points of the closed subscheme cut out by a closed subfunctor `G` are those of `G`. -/
@[simp]
theorem range_pointsFunctor_map_closedSubschemeι (hG : IsClosedSubfunctor G) :
    Subfunctor.range ((pointsFunctor R).map hG.closedSubschemeι) = G :=
  le_antisymm
    (le_of_cutsOutOn hG _ (cutsOutOn_range_pointsFunctor_map _)
      hG.mem_iff_ideal_ker_closedSubschemeι_le)
    (le_of_cutsOutOn (isClosedImmersion_pointsFunctor_map _).isClosedSubfunctor_range _
      hG.mem_iff_ideal_ker_closedSubschemeι_le (cutsOutOn_range_pointsFunctor_map _))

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

@[reassoc (attr := simp)]
theorem _root_.TauCeti.FunctorOfPoints.IsClosedSubfunctor.closedSubschemeIso_inv_map_ι
    (hG : IsClosedSubfunctor G) :
    hG.closedSubschemeIso.inv ≫ (pointsFunctor R).map hG.closedSubschemeι = G.ι :=
  have := (isClosedImmersion_pointsFunctor_map hG.closedSubschemeι).mono
  Subfunctor.isoOfRangeEq_inv_comp _ _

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
  (pointsFunctor R).map_injective <| by simp [IsClosedSubfunctor.closedSubschemeLift]

/-- **A closed subscheme is determined by its points.** A monomorphism `f : Y ⟶ X` whose points are
those of the closed subfunctor `G` identifies `Y` with the closed subscheme cut out by `G`. -/
noncomputable def _root_.TauCeti.FunctorOfPoints.IsClosedSubfunctor.isoClosedSubscheme
    (hG : IsClosedSubfunctor G) (f : Y ⟶ X) [Mono f]
    (hf : Subfunctor.range ((pointsFunctor R).map f) = G) : Y ≅ hG.closedSubscheme :=
  (fullyFaithfulPointsFunctor R).preimageIso
    (Subfunctor.isoOfRangeEq _ hf ≪≫ hG.closedSubschemeIso.symm)

@[reassoc (attr := simp)]
theorem _root_.TauCeti.FunctorOfPoints.IsClosedSubfunctor.isoClosedSubscheme_hom_ι
    (hG : IsClosedSubfunctor G) (f : Y ⟶ X) [Mono f]
    (hf : Subfunctor.range ((pointsFunctor R).map f) = G) :
    (hG.isoClosedSubscheme f hf).hom ≫ hG.closedSubschemeι = f :=
  (pointsFunctor R).map_injective <| by simp [IsClosedSubfunctor.isoClosedSubscheme]

@[reassoc (attr := simp)]
theorem _root_.TauCeti.FunctorOfPoints.IsClosedSubfunctor.isoClosedSubscheme_inv_comp
    (hG : IsClosedSubfunctor G) (f : Y ⟶ X) [Mono f]
    (hf : Subfunctor.range ((pointsFunctor R).map f) = G) :
    (hG.isoClosedSubscheme f hf).inv ≫ f = hG.closedSubschemeι := by
  rw [Iso.inv_comp_eq, IsClosedSubfunctor.isoClosedSubscheme_hom_ι]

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
  simp [e, Subfunctor.fromPreimage_ι]

end ClosedSubscheme

/-- **Closed immersions in terms of points.** A morphism `f` of LRS-schemes over `Spec R` is a
closed immersion iff its map of points functors is a closed immersion of presheaves. -/
theorem isClosedImmersion_iff_isClosedImmersion_pointsFunctor_map (f : Y ⟶ X) :
    IsClosedImmersion f.left ↔ FunctorOfPoints.IsClosedImmersion ((pointsFunctor R).map f) := by
  refine ⟨fun _ ↦ isClosedImmersion_pointsFunctor_map f, fun h ↦ ?_⟩
  have := h.mono
  have : Mono f := (pointsFunctor R).mono_of_mono_map this
  -- `f` is the inclusion of the closed subscheme cut out by its range.
  rw [← h.isClosedSubfunctor_range.isoClosedSubscheme_hom_ι f rfl, Over.comp_left]
  infer_instance

end TauCeti.CommAlgCat
