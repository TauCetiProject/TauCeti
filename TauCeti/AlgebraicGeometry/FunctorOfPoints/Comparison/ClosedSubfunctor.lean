/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.ClosedIdeal
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor
public import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.PointIdeals

/-!
# Ideal sheaves of an LRS-scheme are closed subfunctors of its points functor

For an LRS-scheme `X` over `Spec R` and an ideal sheaf `I` of `X`, the points `Spec A ⟶ X` that
factor through the closed subscheme cut out by `I`, that is whose kernel contains `I`, form a
subfunctor of the points functor of `X`. This file shows that it is a closed subfunctor in the
native sense of `TauCeti.FunctorOfPoints.IsClosedSubfunctor`, and that `I ↦ (points through I)` is
an order-reversing isomorphism from ideal sheaves of `X` to closed subfunctors of its points
functor. It then characterizes closed immersions through points. These are comparison results: the
native theory does not use them.

At a point `x : Spec A ⟶ X` the closed subfunctor is cut out by the ideal of `A` of the pullback
ideal sheaf `I.comap x`, since `I ≤ ker (g ≫ x)` iff `I.comap x ≤ ker g`. Conversely, a closed
subfunctor `G` is cut out at each point `Spec A ⟶ X` by an ideal of `A`
(`TauCeti.FunctorOfPoints.closedIdeal`); these ideals are compatible with restriction along
`R`-algebra maps, so they glue to an ideal sheaf
(`AlgebraicGeometry.Scheme.Hom.idealSheafOfAffinePoints`), through which a point factors exactly
when its ideal vanishes, that is when it lies in `G`. The dictionary is with ideal sheaves, not
closed subsets: `V(t²)` and `V(t)` in `𝔸¹` have the same points with values in any reduced ring,
in particular in any field, but different closed subfunctors.

## Main declarations

* `TauCeti.CommAlgCat.subfunctorOfIdealSheaf`: the subfunctor of points factoring through the closed
  subscheme of an ideal sheaf, a closed subfunctor by
  `TauCeti.CommAlgCat.isClosedSubfunctor_subfunctorOfIdealSheaf`.
* `TauCeti.CommAlgCat.subfunctorOfIdealSheaf_le_subfunctorOfIdealSheaf_iff`:
  `I ↦ subfunctorOfIdealSheaf X I` reverses and reflects the order.
* `TauCeti.CommAlgCat.idealOfClosedSubfunctor`: the ideal sheaf cutting out a closed subfunctor,
  glued from its ideals at points, with the round trips
  `subfunctorOfIdealSheaf_idealOfClosedSubfunctor` and
  `idealOfClosedSubfunctor_subfunctorOfIdealSheaf`.
* `TauCeti.CommAlgCat.idealSheafEquivClosedSubfunctor`: ideal sheaves of `X` are the closed
  subfunctors of its points functor, order-reversingly.
* `TauCeti.CommAlgCat.isClosedImmersion_iff_pointsFunctor`: a morphism over `Spec R` is a closed
  immersion iff its map of points functors is, up to isomorphism of the source, the inclusion of a
  closed subfunctor.
* `TauCeti.CommAlgCat.closedSubfunctor_eq_preimage_subfunctorOfIdealSheaf`: on `Spec A`, the
  native affine closed subfunctor `V(I)` is the closed subfunctor of the ideal sheaf of `I`.
* `TauCeti.CommAlgCat.mem_subfunctorOfIdealSheaf_idealSheafXPow_two_iff_one`,
  `TauCeti.CommAlgCat.subfunctorOfIdealSheaf_idealSheafXPow_two_ne_one`: the check on `V(t²)` and
  `V(t)`.

## References

* [N. P. Strickland, *Formal schemes and formal groups*, §§2.3, 3](
  https://arxiv.org/abs/math/0011121)
* M. Demazure, P. Gabriel, *Groupes algébriques I*, I.1.3.6 and I.2.4.1.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace TauCeti.CommAlgCat

open _root_.CommAlgCat TauCeti.FunctorOfPoints TauCeti.AlgebraicGeometry Scheme

variable {R : Type u} [CommRing R] {X : Over (Spec (CommRingCat.of R))}

variable (X) in
/-- The subfunctor of the points functor of `X` of the points `x : Spec A ⟶ X` factoring through
the closed subscheme cut out by an ideal sheaf `I`, that is with `I ≤ ker x`. -/
def subfunctorOfIdealSheaf (I : X.left.IdealSheafData) : Subfunctor ((pointsFunctor R).obj X) where
  obj _ := {x | I ≤ x.left.ker}
  map _ _ hx := hx.trans (Hom.le_ker_comp _ _)

@[simp]
theorem mem_subfunctorOfIdealSheaf_iff (I : X.left.IdealSheafData) {A : CommAlgCat.{u} R}
    (x : ((pointsFunctor R).obj X).obj (op (op A))) :
    x ∈ (subfunctorOfIdealSheaf X I).obj _ ↔ I ≤ x.left.ker :=
  Iff.rfl

/-- **The points factoring through a closed subscheme form a closed subfunctor.** At a point
`x : Spec A ⟶ X`, the closed subfunctor is cut out by the ideal of `A` of the pullback ideal sheaf
`I.comap x`. -/
theorem isClosedSubfunctor_subfunctorOfIdealSheaf (I : X.left.IdealSheafData) :
    IsClosedSubfunctor (subfunctorOfIdealSheaf X I) := by
  rw [isClosedSubfunctor_iff]
  intro A x
  let g : Spec (CommRingCat.of A) ⟶ X.left := x.left
  let iA := (ΓSpecIso (CommRingCat.of A)).inv.hom
  let K := (IdealSheafData.equivOfIsAffine (I.comap g)).comap iA
  -- On the affine scheme `Spec A`, `I.comap g` is generated by its global sections `K`.
  have hK : I.comap g = IdealSheafData.ofIdealTop (K.map iA) := by
    rw [Ideal.map_comap_of_surjective _ (ConcreteCategory.bijective_of_isIso _).2,
      ← IdealSheafData.equivOfIsAffine_symm_apply, OrderRingIso.symm_apply_apply]
  refine ⟨K, fun B φ ↦ ?_⟩
  -- Unfold the restriction of `x` along `φ` to `Spec φ ≫ g`; rewriting with
  -- `pointsFunctor_obj_map_apply` fails, since the goal is not type correct at reducible
  -- transparency (the points functor's values are only definitionally hom types).
  change I ≤ (Spec.map (CommRingCat.ofHom φ.hom.toRingHom) ≫ g).ker ↔ _
  rw [← IdealSheafData.map_ker, IdealSheafData.le_map_iff_comap_le, hK,
    Ideal.ofIdealTop_le_ker_Spec_map_iff]
  rfl

/-- **Ideal sheaves are determined by their points.** `I ↦ subfunctorOfIdealSheaf X I` reverses
and reflects the order: the closed subscheme cut out by `I` is covered by affine charts, which are
points of `X` factoring through it, and `I` is the infimum of their kernels. -/
@[simp]
theorem subfunctorOfIdealSheaf_le_subfunctorOfIdealSheaf_iff {I J : X.left.IdealSheafData} :
    subfunctorOfIdealSheaf X I ≤ subfunctorOfIdealSheaf X J ↔ J ≤ I := by
  refine ⟨fun h ↦ ?_, fun h A x hx ↦ h.trans hx⟩
  let 𝒰 := I.subscheme.affineOpenCover
  refine le_trans ?_ ((Hom.iInf_ker_openCover_map_comp I.subschemeι 𝒰.openCover).trans
    I.ker_subschemeι).le
  refine le_iInf fun i ↦ ?_
  let _ : Algebra R (𝒰.X i) :=
    (Spec.preimage ((𝒰.f i ≫ I.subschemeι) ≫ X.hom)).hom.toAlgebra
  -- The chart `Spec B ⟶ I.subscheme ⟶ X` as a point of `X` factoring through `I`.
  let w : ((pointsFunctor R).obj X).obj (op (op (CommAlgCat.of R (𝒰.X i)))) :=
    Over.homMk (𝒰.f i ≫ I.subschemeι) (Spec.map_preimage _).symm
  have hw : w ∈ (subfunctorOfIdealSheaf X I).obj (op (op (CommAlgCat.of R (𝒰.X i)))) :=
    (mem_subfunctorOfIdealSheaf_iff I w).2 (I.ker_subschemeι.symm.le.trans (Hom.le_ker_comp _ _))
  exact (mem_subfunctorOfIdealSheaf_iff J w).1 (h _ hw)

/-- `I ↦ subfunctorOfIdealSheaf X I` is injective. -/
theorem subfunctorOfIdealSheaf_injective : Function.Injective (subfunctorOfIdealSheaf X) :=
  fun _ _ h ↦ le_antisymm (subfunctorOfIdealSheaf_le_subfunctorOfIdealSheaf_iff.1 h.ge)
    (subfunctorOfIdealSheaf_le_subfunctorOfIdealSheaf_iff.1 h.le)

/-! ### The ideal sheaf of a closed subfunctor -/

/-- A morphism `Spec A ⟶ X` over `Spec R`, for an `R`-algebra `A`, as a point of the points
functor of `X`. -/
private noncomputable def pointOfSpec {A : Type u} [CommRing A] [Algebra R A]
    (g : {g : Spec (.of A) ⟶ X.left // g ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap R A))}) :
    ((pointsFunctor R).obj X).obj (op (op (CommAlgCat.of R A))) :=
  Over.homMk g.val g.property

variable {G : Subfunctor ((pointsFunctor R).obj X)}

/-- The ideals cutting out a closed subfunctor at the points `Spec A ⟶ X` are compatible with
restriction along `R`-algebra maps. -/
private theorem closedIdeal_pointOfSpec_of_comp_eq (hG : IsClosedSubfunctor G)
    {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (g : {g : Spec (.of A) ⟶ X.left // g ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap R A))})
    (g' : {g : Spec (.of B) ⟶ X.left // g ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap R B))})
    (h : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ g.val = g'.val) :
    closedIdeal hG (pointOfSpec g') = (closedIdeal hG (pointOfSpec g)).map f := by
  have hg' : pointOfSpec g' =
      ((pointsFunctor R).obj X).map (CommAlgCat.ofHom f).op.op (pointOfSpec g) :=
    Over.OverMorphism.ext h.symm
  rw [hg', closedIdeal_map]
  rfl

/-- The ideal sheaf of `X` cutting out a closed subfunctor `G` of its points functor, glued from
the ideals `closedIdeal` cutting out `G` at the points `Spec A ⟶ X`. -/
noncomputable def idealOfClosedSubfunctor (hG : IsClosedSubfunctor G) : X.left.IdealSheafData :=
  X.hom.idealSheafOfAffinePoints (fun g ↦ closedIdeal hG (pointOfSpec g))
    (closedIdeal_pointOfSpec_of_comp_eq hG)

/-- **Closed subfunctors come from ideal sheaves.** A closed subfunctor of the points functor of
`X` is the closed subfunctor of the ideal sheaf it cuts out at points: a point factors through the
glued ideal sheaf iff its ideal vanishes. -/
@[simp]
theorem subfunctorOfIdealSheaf_idealOfClosedSubfunctor (hG : IsClosedSubfunctor G) :
    subfunctorOfIdealSheaf X (idealOfClosedSubfunctor hG) = G := by
  ext ⟨⟨A⟩⟩ y
  exact (X.hom.idealSheafOfAffinePoints_le_ker_iff _ (closedIdeal_pointOfSpec_of_comp_eq hG)
    ⟨y.left, Over.w y⟩).trans
    (mem_iff_closedIdeal_eq_bot hG (pointOfSpec ⟨y.left, Over.w y⟩)).symm

/-! ### The affine case -/

/-- **Affine closed subfunctors.** Under the identification of the points of `Spec A` with the
functor represented by `A`, the points factoring through the closed subscheme `V(I)` form the
native affine closed subfunctor `V(I)`. -/
theorem closedSubfunctor_eq_preimage_subfunctorOfIdealSheaf (A : CommAlgCat.{u} R) (I : Ideal A) :
    closedSubfunctor A I = (subfunctorOfIdealSheaf ((algSpec (CommRingCat.of R)).obj (op A))
      (IdealSheafData.ofIdealTop
      (I.map (ΓSpecIso (CommRingCat.of A)).inv.hom))).preimage
        ((pointsFunctorAlgSpecIso R).inv.app (op A)) := by
  ext ⟨⟨B⟩⟩ φ
  obtain ⟨ψ, rfl⟩ : ∃ ψ : A ⟶ B, φ = ψ.op := ⟨φ.unop, rfl⟩
  rw [mem_closedSubfunctor_iff, Subfunctor.preimage_obj, Set.mem_preimage,
    pointsFunctorAlgSpecIso_inv_app_app_apply]
  -- Unfold membership in `subfunctorOfIdealSheaf` at `Spec ψ`; `mem_subfunctorOfIdealSheaf_iff`
  -- does not rewrite, since the statement's ideal sheaf lives on `Spec A` only up to unfolding
  -- `algSpec`.
  change _ ↔ IdealSheafData.ofIdealTop (I.map (ΓSpecIso (CommRingCat.of A)).inv.hom) ≤
    (Spec.map (CommRingCat.ofHom ψ.hom.toRingHom)).ker
  rw [Ideal.ofIdealTop_le_ker_Spec_map_iff]
  rfl

/-! ### Closed immersions -/

/-- **Closed immersions give closed subfunctors.** The points functor of a closed immersion
`f : Y ⟶ X` over `Spec R` is, up to isomorphism of its source, the inclusion of the closed
subfunctor of points whose kernel contains that of `f`. -/
theorem exists_closedSubfunctor_of_isClosedImmersion {Y : Over (Spec (CommRingCat.of R))}
    (f : Y ⟶ X) [IsClosedImmersion f.left] :
    ∃ G : Subfunctor ((pointsFunctor R).obj X), IsClosedSubfunctor G ∧
      ∃ e : (pointsFunctor R).obj Y ≅ G.toFunctor, (pointsFunctor R).map f = e.hom ≫ G.ι :=
  ⟨subfunctorOfIdealSheaf X f.left.ker, isClosedSubfunctor_subfunctorOfIdealSheaf _,
    NatIso.ofComponents (fun A ↦ Equiv.toIso (overHomEquivOfIsClosedImmersion f))
      fun φ ↦ by
        ext y
        exact Subtype.ext <| (overHomEquivOfIsClosedImmersion_apply_coe f _).trans <|
          (Category.assoc ((algSpec (CommRingCat.of R)).map φ.unop) y f).trans <|
            congrArg _ (overHomEquivOfIsClosedImmersion_apply_coe f y).symm,
    by ext A y; exact (overHomEquivOfIsClosedImmersion_apply_coe f y).symm⟩

/-- The ideal sheaf cutting out the closed subfunctor of an ideal sheaf `I` is `I`. -/
@[simp]
theorem idealOfClosedSubfunctor_subfunctorOfIdealSheaf (I : X.left.IdealSheafData)
    (hI : IsClosedSubfunctor (subfunctorOfIdealSheaf X I)) : idealOfClosedSubfunctor hI = I :=
  subfunctorOfIdealSheaf_injective (subfunctorOfIdealSheaf_idealOfClosedSubfunctor _)

variable (X) in
/-- **Ideal sheaves are closed subfunctors.** The ideal sheaves `I` of an LRS-scheme `X` over
`Spec R` correspond to the closed subfunctors of its points functor, by
`I ↦ (x ↦ x factors through the closed subscheme of I)`, as an order-reversing isomorphism. -/
noncomputable def idealSheafEquivClosedSubfunctor :
    X.left.IdealSheafData ≃o
      {G : Subfunctor ((pointsFunctor R).obj X) // IsClosedSubfunctor G}ᵒᵈ where
  toFun I := OrderDual.toDual
    ⟨subfunctorOfIdealSheaf X I, isClosedSubfunctor_subfunctorOfIdealSheaf I⟩
  invFun G := idealOfClosedSubfunctor (OrderDual.ofDual G).property
  left_inv I := idealOfClosedSubfunctor_subfunctorOfIdealSheaf I _
  right_inv _ := OrderDual.ofDual.injective
    (Subtype.ext (subfunctorOfIdealSheaf_idealOfClosedSubfunctor _))
  -- The order on the order dual of the subtype is the reversed order on subfunctors.
  map_rel_iff' := subfunctorOfIdealSheaf_le_subfunctorOfIdealSheaf_iff

@[simp]
theorem idealSheafEquivClosedSubfunctor_apply_coe (I : X.left.IdealSheafData) :
    ((OrderDual.ofDual (idealSheafEquivClosedSubfunctor X I) :
      {G : Subfunctor ((pointsFunctor R).obj X) // IsClosedSubfunctor G}) :
        Subfunctor ((pointsFunctor R).obj X)) = subfunctorOfIdealSheaf X I :=
  (rfl)

/-- The inverse of `idealSheafEquivClosedSubfunctor` is `idealOfClosedSubfunctor`. -/
@[simp]
theorem idealSheafEquivClosedSubfunctor_symm_apply
    (G : {G : Subfunctor ((pointsFunctor R).obj X) // IsClosedSubfunctor G}ᵒᵈ) :
    (idealSheafEquivClosedSubfunctor X).symm G =
      idealOfClosedSubfunctor (OrderDual.ofDual G).property :=
  (rfl)

/-- A morphism `f : Y ⟶ X` all of whose points factor through the closed subscheme of `I` factors
on points through it. -/
private noncomputable def pointsLiftToClosed {Y : Over (Spec (CommRingCat.of R))} (f : Y ⟶ X)
    (I : X.left.IdealSheafData)
    (h : ∀ (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) (y : ((pointsFunctor R).obj Y).obj A),
      I ≤ (y ≫ f).left.ker) :
    (pointsFunctor R).obj Y ⟶ (pointsFunctor R).obj (Over.mk (I.subschemeι ≫ X.hom)) where
  app A := TypeCat.ofHom fun y ↦ (overHomEquivOfIsClosedImmersion I.subschemeOverι).symm
    ⟨y ≫ f, I.ker_subschemeι.le.trans (h A y)⟩
  naturality A B g := by
    ext y
    refine (cancel_mono I.subschemeOverι).1 ?_
    -- Unfold both sides to composites in `Over (Spec R)`: the values of the points functor are
    -- hom types only up to unfolding, so `pointsFunctor_obj_map_apply` does not rewrite here.
    change (overHomEquivOfIsClosedImmersion I.subschemeOverι).symm
        ⟨((algSpec (CommRingCat.of R)).map g.unop ≫ y) ≫ f, _⟩ ≫ I.subschemeOverι =
      ((algSpec (CommRingCat.of R)).map g.unop ≫
        (overHomEquivOfIsClosedImmersion I.subschemeOverι).symm
          ⟨y ≫ f, I.ker_subschemeι.le.trans (h A y)⟩) ≫ I.subschemeOverι
    rw [overHomEquivOfIsClosedImmersion_symm_comp, Category.assoc,
      overHomEquivOfIsClosedImmersion_symm_comp]
    exact Category.assoc _ _ _

private theorem pointsLiftToClosed_app_comp {Y : Over (Spec (CommRingCat.of R))} (f : Y ⟶ X)
    (I : X.left.IdealSheafData) (h) (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (y : ((pointsFunctor R).obj Y).obj A) :
    (pointsLiftToClosed f I h).app A y ≫ I.subschemeOverι = y ≫ f :=
  overHomEquivOfIsClosedImmersion_symm_comp _ _

/-- If the points of `f : Y ⟶ X` factor bijectively through the closed subscheme of `I`, then `f`
is a closed immersion: by full faithfulness of the points functor, `Y` is isomorphic to that
closed subscheme over `X`. -/
private theorem isClosedImmersion_of_isIso_pointsLiftToClosed {Y : Over (Spec (CommRingCat.of R))}
    (f : Y ⟶ X) (I : X.left.IdealSheafData) (h) [IsIso (pointsLiftToClosed f I h)] :
    IsClosedImmersion f.left := by
  let m := (fullyFaithfulPointsFunctor R).preimage (pointsLiftToClosed f I h)
  have : IsIso ((pointsFunctor R).map m) := by
    rw [Functor.FullyFaithful.map_preimage]
    infer_instance
  have : IsIso m := (fullyFaithfulPointsFunctor R).isIso_of_isIso_map m
  have hm : m ≫ I.subschemeOverι = f := (fullyFaithfulPointsFunctor R).map_injective (by
    rw [Functor.map_comp, Functor.FullyFaithful.map_preimage]
    ext A y
    exact pointsLiftToClosed_app_comp f I h A y)
  have : IsIso m.left := (Over.forget _).map_isIso m
  rw [← hm]
  exact inferInstanceAs (IsClosedImmersion (m.left ≫ I.subschemeι))

/-- **Closed immersions in terms of points.** A morphism `f : Y ⟶ X` of LRS-schemes over
`Spec R` is a closed immersion iff its map of points functors is, up to isomorphism of its
source, the inclusion of a closed subfunctor. -/
theorem isClosedImmersion_iff_pointsFunctor {Y : Over (Spec (CommRingCat.of R))} (f : Y ⟶ X) :
    IsClosedImmersion f.left ↔
      ∃ G : Subfunctor ((pointsFunctor R).obj X), IsClosedSubfunctor G ∧
        ∃ e : (pointsFunctor R).obj Y ≅ G.toFunctor, (pointsFunctor R).map f = e.hom ≫ G.ι := by
  refine ⟨fun _ ↦ exists_closedSubfunctor_of_isClosedImmersion f, ?_⟩
  rintro ⟨G, hG, e, he⟩
  -- The points of `f` factor bijectively through the closed subscheme of the ideal sheaf of `G`.
  let I := idealOfClosedSubfunctor hG
  have hpt (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) (y : ((pointsFunctor R).obj Y).obj A) :
      ((pointsFunctor R).map f).app A y = G.ι.app A (e.hom.app A y) := by
    rw [he]; rfl
  have hmem (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) (y : ((pointsFunctor R).obj Y).obj A) :
      I ≤ (y ≫ f).left.ker := by
    have h : ((pointsFunctor R).map f).app A y ∈ (subfunctorOfIdealSheaf X I).obj A := by
      rw [subfunctorOfIdealSheaf_idealOfClosedSubfunctor hG, hpt]
      exact (e.hom.app A y).property
    exact h
  have : IsIso (pointsLiftToClosed f I hmem) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro A
    rw [isIso_iff_bijective]
    refine ⟨fun y y' hyy ↦ ?_, fun z ↦ ?_⟩
    · have h := congrArg (· ≫ I.subschemeOverι) hyy
      simp only [pointsLiftToClosed_app_comp] at h
      -- Fold `y ≫ f` back to `(pointsFunctor R).map f` applied to `y`: rewriting with
      -- `pointsFunctor_map_app_apply` fails, `y` being a hom only up to unfolding.
      change ((pointsFunctor R).map f).app A y = ((pointsFunctor R).map f).app A y' at h
      rw [hpt, hpt] at h
      exact (isIso_iff_bijective (e.hom.app A)).1 inferInstance |>.1 (Subtype.val_injective h)
    · have hz : z ≫ I.subschemeOverι ∈ G.obj A := by
        rw [← subfunctorOfIdealSheaf_idealOfClosedSubfunctor hG]
        exact I.ker_subschemeι.symm.le.trans (Hom.le_ker_comp _ _)
      refine ⟨e.inv.app A ⟨z ≫ I.subschemeOverι, hz⟩, (cancel_mono I.subschemeOverι).1 ?_⟩
      rw [pointsLiftToClosed_app_comp]
      -- Fold `_ ≫ f` back to `(pointsFunctor R).map f`, as in the injectivity half.
      change ((pointsFunctor R).map f).app A _ = _
      rw [hpt, Iso.inv_hom_id_app_apply]
      rfl
  exact isClosedImmersion_of_isIso_pointsLiftToClosed f I hmem

/-! ### Check: the dictionary is with ideal sheaves, not closed subsets -/

section Check

variable (R) in
/-- The affine line `𝔸¹ = Spec R[t]` over `Spec R`. -/
noncomputable abbrev affineLineOver : Over (Spec (CommRingCat.of R)) :=
  (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R (Polynomial R)))

variable (R) in
/-- The ideal sheaf of `𝔸¹` of the closed subscheme `V(tⁿ)`. -/
noncomputable abbrev idealSheafXPow (n : ℕ) :
    (Spec (CommRingCat.of (Polynomial R))).IdealSheafData :=
  IdealSheafData.ofIdealTop ((Ideal.span {(Polynomial.X : Polynomial R) ^ n}).map
    (ΓSpecIso (CommRingCat.of (Polynomial R))).inv.hom)

/-- A point of `𝔸¹`, an `R`-algebra map `φ : R[t] ⟶ A`, factors through `V(tⁿ)` iff `φ(t)ⁿ = 0`. -/
theorem mem_subfunctorOfIdealSheaf_idealSheafXPow_iff (n : ℕ) {A : CommAlgCat.{u} R}
    (φ : CommAlgCat.of R (Polynomial R) ⟶ A) :
    (algSpec (CommRingCat.of R)).map φ.op ∈
        (subfunctorOfIdealSheaf (affineLineOver R) (idealSheafXPow R n)).obj (op (op A)) ↔
      φ Polynomial.X ^ n = 0 := by
  -- Unfold membership at the point `Spec φ`; `mem_subfunctorOfIdealSheaf_iff` does not rewrite,
  -- since `(algSpec R).map φ.op` is a point of `𝔸¹` only after unfolding the points functor.
  change idealSheafXPow R n ≤ (Spec.map (CommRingCat.ofHom φ.hom.toRingHom)).ker ↔ _
  rw [Ideal.ofIdealTop_le_ker_Spec_map_iff, Ideal.span_le, Set.singleton_subset_iff,
    SetLike.mem_coe, RingHom.mem_ker, ← map_pow]
  rfl

/-- **`V(t²)` and `V(t)` have the same points with values in a reduced ring**, in particular the
same field-valued points. -/
theorem mem_subfunctorOfIdealSheaf_idealSheafXPow_two_iff_one {K : Type u} [CommRing K]
    [IsReduced K] [Algebra R K]
    (x : ((pointsFunctor R).obj (affineLineOver R)).obj (op (op (CommAlgCat.of R K)))) :
    x ∈ (subfunctorOfIdealSheaf (affineLineOver R) (idealSheafXPow R 2)).obj _ ↔
      x ∈ (subfunctorOfIdealSheaf (affineLineOver R) (idealSheafXPow R 1)).obj _ := by
  obtain ⟨φ, rfl⟩ := (AlgebraicGeometry.algSpecHomEquivAlgHom (R := CommRingCat.of R)
    (CommAlgCat.of R (Polynomial R)) (CommAlgCat.of R K)).symm.surjective x
  rw [AlgebraicGeometry.algSpecHomEquivAlgHom_symm_apply]
  refine (mem_subfunctorOfIdealSheaf_idealSheafXPow_iff 2 _).trans
    (Iff.trans ?_ (mem_subfunctorOfIdealSheaf_idealSheafXPow_iff 1 _).symm)
  rw [pow_one]
  exact ⟨eq_zero_of_pow_eq_zero, fun h ↦ by rw [h, zero_pow two_ne_zero]⟩

/-- **`V(t²)` and `V(t)` are different closed subfunctors** for `R ≠ 0`: the ideal sheaves differ,
although their closed subsets agree. -/
theorem subfunctorOfIdealSheaf_idealSheafXPow_two_ne_one [Nontrivial R] :
    subfunctorOfIdealSheaf (affineLineOver R) (idealSheafXPow R 2) ≠
      subfunctorOfIdealSheaf (affineLineOver R) (idealSheafXPow R 1) := by
  intro h
  refine closedSubfunctor_X_ne_X_sq R ?_
  rw [closedSubfunctor_eq_preimage_subfunctorOfIdealSheaf,
    closedSubfunctor_eq_preimage_subfunctorOfIdealSheaf]
  simp only [idealSheafXPow, pow_one] at h
  exact congrArg (Subfunctor.preimage · _) h.symm

end Check

end TauCeti.CommAlgCat
