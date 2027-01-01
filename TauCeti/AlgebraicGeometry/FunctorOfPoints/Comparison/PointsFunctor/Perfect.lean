/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.LocallyCorepresentable
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Basic
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.AlgebraicGeometry.Cover.Open
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.OpenSubfunctor
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Sheaf
import TauCeti.AlgebraicGeometry.Morphisms.Immersion
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.Characteristic
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.AlgebraicGeometry.Scheme.ToSpecZMod
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.CategoryTheory.Subfunctor.Equalizer

/-!
# The points of a perfect scheme over perfect algebras

Let `p` be a prime and `R` a commutative ring. A scheme `X` over `R` has a functor of points on the
perfect `R`-algebras of characteristic `p`. It is a Zariski sheaf, and if `p = 0` on `X` it does not
change when `X` is replaced by its perfection.

If `X` itself is perfect, the ring of functions on an open `U` of `X` is an object of the category
of perfect `R`-algebras, and if `U` is affine, its inclusion is a point of `X` with values in this
ring. These points are open charts which cover the functor of points of `X`. They are compatible
with restriction to smaller affine opens, so any morphism from the functor of points of `X` to
another functor `F` gives compatible elements of `F(Γ(X, U))`, the images of these points. If `F` is
a Zariski sheaf, these elements determine the morphism. It follows that morphisms from a perfect
scheme `X` to any scheme are the same as maps between the functors of points.

Closed conditions on points over perfect algebras define closed subschemes. Here a condition is
closed if, for every point over an algebra `A`, it holds after a map `A ⟶ B` exactly when this map
kills some fixed ideal of `A`. Consequently the fibre product of two schemes over a functor in which
equality is a closed condition is represented by a closed subscheme of their product.

## Main definitions

* `TauCeti.CommAlgCat.perfectPointsFunctor p R`: the functor of points of schemes over `R`, on
  perfect `R`-algebras.
* `TauCeti.CommAlgCat.perfectPointsFunctorFromPerfectionIso p X hX`: the functors of points of the
  perfection of `X` and of `X` are isomorphic.
* `CategoryTheory.Over.perfectSectionsAlg X U`: the ring `Γ(X, U)` as a perfect `R`-algebra.
* `CategoryTheory.Over.perfectSectionsAlgMap X h`: restriction of functions for `V ≤ U`, as a
  map of perfect `R`-algebras.

## Main results

* `TauCeti.CommAlgCat.isSheaf_perfectPointsFunctor_obj`: the functor of points is a Zariski sheaf.
* `TauCeti.CommAlgCat.perfectPointsFunctor_obj_map_apply_left`,
  `TauCeti.CommAlgCat.perfectPointsFunctor_map_app_apply_left`: maps of algebras act on points by
  precomposition, and morphisms of schemes by postcomposition.
* `TauCeti.CommAlgCat.perfectPointsFunctor_obj_map_perfectStructureMap_left`: the extension of a
  point over `S` to a perfect `S`-algebra `T` is the composite with `Spec T ⟶ Spec S`.
* `TauCeti.CommAlgCat.isIso_perfectPointsFunctor_map_of_bijective`: a morphism of schemes over `R`
  is bijective on points if composition with it is bijective on morphisms from the schemes `Spec A`.
* `TauCeti.CommAlgCat.exists_isPerfect_isIso_perfectPointsFunctor_map`: every scheme over `R`
  receives a universally closed morphism from a perfect scheme which is bijective on points over
  perfect algebras.
* `CategoryTheory.Over.Hom.exists_perfectPointsFunctor_map_app_eq_iff`: a point lifts along a
  morphism of schemes exactly when it factors through it.
* `CategoryTheory.Over.Hom.isIso_perfectPointsFunctor_map_of_forall_exists_comp_eq`: a
  monomorphism through which all points over perfect algebras factor is bijective on these points.
* `CategoryTheory.Over.map_fromSpecOver_left`: a map `φ : Γ(X, U) ⟶ A` sends the inclusion
  `AlgebraicGeometry.IsAffineOpen.fromSpecOver` of an affine open `U`, as a point of `X` with values
  in `Γ(X, U)`, to the morphism `Spec A ⟶ Spec Γ(X, U) ⟶ X`.
* `CategoryTheory.Over.map_perfectSectionsAlgMap_fromSpecOver`: these points are compatible with
  restriction to smaller affine opens.
* `AlgebraicGeometry.IsAffineOpen.isOpenChart_fromSpecOver`: these points are open charts.
* `AlgebraicGeometry.IsAffineOpen.exists_map_fromSpecOver_eq_iff`: a point factors through the chart
  of `U` exactly when its image is contained in `U`.
* `AlgebraicGeometry.IsAffineOpen.exists_map_fromSpecOver_eq_iff_closedPoint_mem`: a point with
  values in a local ring factors through the chart of `U` exactly when it sends the closed point
  into `U`.
* `CategoryTheory.Over.exists_affineOpens_map_fromSpecOver_eq`: a point with values in a local ring
  factors through the chart of some affine open.
* `CategoryTheory.Presieve.IsSeparated.perfectPointsFunctor_obj_hom_ext`,
  `TauCeti.CommAlgCat.bijective_perfectPointsFunctor_map`: maps from the functor of points of a
  perfect scheme `X` to a Zariski separated presheaf are determined on the affine opens of `X`, and
  those to the functor of points of a scheme `Y` are the morphisms `X ⟶ Y`.
* `CategoryTheory.Over.Hom.isIso_perfectPointsFunctor_map_iff`: a morphism of schemes with `p = 0`
  is bijective on points over perfect algebras exactly when its perfection is an isomorphism.
* `CategoryTheory.Over.Hom.isIso_of_isIso_perfectPointsFunctor_map`: a morphism of perfect schemes
  which is bijective on points over perfect algebras is an isomorphism.
* `CategoryTheory.Over.Hom.universallyClosed_left_of_perfectPointsFunctor_iso`: whether a morphism
  to a scheme with `p = 0` in all residue fields is universally closed depends only on its points
  over perfect algebras.
* `TauCeti.CommAlgCat.isIso_perfectPointsFunctor_map_specMap_quotientMk`,
  `TauCeti.CommAlgCat.exists_isClosedImmersion_isIso_perfectPointsFunctor_map`: `Spec R` has the
  same points over perfect algebras as `Spec (R ⧸ p)`, and every scheme has the same points as a
  closed subscheme on which `p = 0`.
* `TauCeti.CommAlgCat.exists_isClosedImmersion_range_eq`: a closed condition on the points of a
  scheme defines a closed subscheme.
* `TauCeti.CommAlgCat.exists_isClosedImmersion_lift_isPullback`: fibre products of schemes over a
  functor with closed diagonal are closed subschemes of the product.
* `TauCeti.CommAlgCat.exists_perfectPoint_left_eq`: a morphism from the spectrum of a perfect field
  to a scheme with `p = 0` in all residue fields is a point over a perfect algebra.
* `TauCeti.CommAlgCat.surjective_left_of_isPullback`: surjectivity of a base change, to a scheme
  with `p = 0` in all residue fields, can be checked on points over algebraically closed fields of
  characteristic `p`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §3.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite CommAlgCat TauCeti.CommAlgCat

universe u

namespace TauCeti.CommAlgCat

variable (p : ℕ) (R : Type u) [CommRing R]

/-- The functor sending a scheme over `R` to its functor of points on perfect `R`-algebras of
characteristic `p`. -/
noncomputable abbrev perfectPointsFunctor :
    Over (Spec (CommRingCat.of R)) ⥤ PerfectFpAlgCat.{u} p R ⥤ Type u :=
  algebraPointsFunctor R ⋙ (Functor.whiskeringLeft _ _ _).obj (isPerfectFpAlgebra p).ι

variable {p R} in
/-- A map of perfect `R`-algebras acts on the points of a scheme by precomposition with the map of
spectra. -/
theorem perfectPointsFunctor_obj_map_apply_left {X : Over (Spec (CommRingCat.of R))}
    {A B : PerfectFpAlgCat.{u} p R} (φ : A ⟶ B) (y : ((perfectPointsFunctor p R).obj X).obj A) :
    Over.Hom.left (((perfectPointsFunctor p R).obj X).map φ y) =
      Spec.map (CommRingCat.ofHom φ.hom.hom.toRingHom) ≫ Over.Hom.left y :=
  -- By definition `φ` acts by composition with `(algSpec _).map φ.hom.op`, a morphism over `Spec R`
  -- with underlying morphism `Spec.map φ`.
  Over.comp_left ..

variable {p R} in
/-- The extension of a point `s` over a perfect `R`-algebra `S` to a perfect `S`-algebra `T` is the
composite `Spec T ⟶ Spec S ⟶ X`. -/
theorem perfectPointsFunctor_obj_map_perfectStructureMap_left
    {X : Over (Spec (CommRingCat.of R))} {S : PerfectFpAlgCat.{u} p R}
    (T : PerfectFpAlgCat.{u} p S.obj) (s : ((perfectPointsFunctor p R).obj X).obj S) :
    Over.Hom.left (((perfectPointsFunctor p R).obj X).map (perfectStructureMap T) s) =
      Spec.map (CommRingCat.ofHom (algebraMap S.obj T.obj)) ≫ Over.Hom.left s :=
  (perfectPointsFunctor_obj_map_apply_left _ s).trans <|
    congrArg (fun φ : S.obj →+* T.obj ↦ Spec.map (CommRingCat.ofHom φ) ≫ Over.Hom.left s)
      (RingHom.ext (perfectStructureMap_hom_hom_apply T))

variable {p R} in
/-- A morphism of schemes over `R` acts on points by postcomposition. -/
theorem perfectPointsFunctor_map_app_apply_left {X Y : Over (Spec (CommRingCat.of R))} (f : X ⟶ Y)
    {A : PerfectFpAlgCat.{u} p R} (y : ((perfectPointsFunctor p R).obj X).obj A) :
    Over.Hom.left (((perfectPointsFunctor p R).map f).app A y) = Over.Hom.left y ≫ f.left :=
  -- By definition `f` acts by composition of morphisms over `Spec R`.
  Over.comp_left ..

variable {p R} in
/-- A point `y` of `Y` over `A` comes from a point of `X` exactly when the morphism of schemes
`Spec A ⟶ Y` factors through `X`. -/
theorem _root_.CategoryTheory.Over.Hom.exists_perfectPointsFunctor_map_app_eq_iff
    {X Y : Over (Spec (CommRingCat.of R))} (f : X ⟶ Y) {A : PerfectFpAlgCat.{u} p R}
    (y : ((perfectPointsFunctor p R).obj Y).obj A) :
    (∃ z, ((perfectPointsFunctor p R).map f).app A z = y) ↔
      ∃ g : Spec (.of A.obj) ⟶ X.left, g ≫ f.left = Over.Hom.left y :=
  -- By definition `f` acts by composition of morphisms over `Spec R`.
  f.exists_comp_eq_iff y

variable {p R} in
/-- A monomorphism of schemes over `R` through which every point of the target over a perfect
algebra factors is bijective on points over perfect algebras. -/
theorem _root_.CategoryTheory.Over.Hom.isIso_perfectPointsFunctor_map_of_forall_exists_comp_eq
    {X Y : Over (Spec (CommRingCat.of R))} (i : X ⟶ Y) [Mono i.left]
    (h : ∀ {A : PerfectFpAlgCat.{u} p R} (y : ((perfectPointsFunctor p R).obj Y).obj A),
      ∃ g : Spec (.of A.obj) ⟶ X.left, g ≫ i.left = Over.Hom.left y) :
    IsIso ((perfectPointsFunctor p R).map i) := by
  have := Over.mono_of_mono_left i
  exact (NatTrans.isIso_iff_isIso_app _).2 fun A ↦ (isIso_iff_bijective _).2
    ⟨(mono_iff_injective (((perfectPointsFunctor p R).map i).app A)).1 inferInstance,
      fun y ↦ (i.exists_perfectPointsFunctor_map_app_eq_iff y).2 (h y)⟩

section

variable {p R} {X : Over (Spec (CommRingCat.of R))}

/-- A map `φ` from `A` to a perfect field sends a point `y` over `A` to a point with image `y t`,
where `t` is the point of `Spec A` given by the kernel of `φ`. -/
theorem _root_.IsField.perfectPointsFunctor_obj_map_apply_left_apply
    {A K : PerfectFpAlgCat.{u} p R} (hK : IsField K.obj) (φ : A ⟶ K)
    (y : ((perfectPointsFunctor p R).obj X).obj A) (s : Spec (.of K.obj)) (t : Spec (.of A.obj))
    (ht : t.asIdeal = RingHom.ker (φ.hom.hom : A.obj →+* K.obj)) :
    Over.Hom.left (((perfectPointsFunctor p R).obj X).map φ y) s = Over.Hom.left y t := by
  let := hK.toField
  have hs : Spec.map (CommRingCat.ofHom φ.hom.hom.toRingHom) s = t :=
    (Spec.map_apply ..).trans <| PrimeSpectrum.ext <|
      (PrimeSpectrum.comap_asIdeal_eq_ker _ s).trans ht.symm
  exact congr($(perfectPointsFunctor_obj_map_apply_left φ y) s).trans <|
    (Scheme.Hom.comp_apply ..).trans (congrArg _ hs)

variable (p R) in
/-- The closed subscheme `Spec (R ⧸ p)` of `Spec R` has the same points over perfect `R`-algebras of
characteristic `p` as `Spec R`, namely one over each algebra. -/
theorem isIso_perfectPointsFunctor_map_specMap_quotientMk :
    IsIso ((perfectPointsFunctor p R).map
      (Over.homMk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(p : R)})))) :
        Over.mk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(p : R)})))) ⟶
          Over.mk (𝟙 (Spec (.of R))))) := by
  let I : Ideal R := Ideal.span {(p : R)}
  let j : Spec (.of (R ⧸ I)) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have : IsClosedImmersion j := .spec_of_surjective _ Ideal.Quotient.mk_surjective
  let i : Over.mk j ⟶ Over.mk (𝟙 (Spec (.of R))) := Over.homMk j
  have : Mono i.left := inferInstanceAs (Mono j)
  refine i.isIso_perfectPointsFunctor_map_of_forall_exists_comp_eq fun {A} y ↦ ?_
  -- The structure map of `A` factors through `R ⧸ p`.
  let ρ : R ⧸ I →+* A.obj := Ideal.Quotient.lift I (algebraMap R A.obj) fun a ha ↦ by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, map_natCast, A.property.natCast_eq_zero, mul_zero]
  have h : CommRingCat.ofHom (algebraMap R A.obj) =
      CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ CommRingCat.ofHom ρ :=
    congrArg CommRingCat.ofHom (Ideal.Quotient.lift_comp_mk I (algebraMap R A.obj) _).symm
  have hy : Over.Hom.left y = Spec.map (CommRingCat.ofHom (algebraMap R A.obj)) :=
    (Category.comp_id _).symm.trans <| (Over.w y).trans (algSpec_obj_hom _)
  exact ⟨Spec.map (CommRingCat.ofHom ρ),
    (Spec.map_comp _ _).symm.trans <| (congrArg Spec.map h).symm.trans hy.symm⟩

variable (p) in
/-- **Points over perfect algebras only see the locus `p = 0`.** Every scheme `X` over `R` has a
closed subscheme on which `p = 0` with the same points over perfect `R`-algebras. -/
theorem exists_isClosedImmersion_isIso_perfectPointsFunctor_map
    (X : Over (Spec (CommRingCat.of R))) :
    ∃ (X₀ : Over (Spec (CommRingCat.of R))) (i : X₀ ⟶ X), IsClosedImmersion i.left ∧
      (p : Γ(X₀.left, ⊤)) = 0 ∧ IsIso ((perfectPointsFunctor p R).map i) := by
  obtain ⟨X₀, j, hj, hX₀, hfac⟩ := X.left.exists_isClosedImmersion_natCast_eq_zero p
  let i : Over.mk (j ≫ X.hom) ⟶ X := Over.homMk j rfl
  have : Mono i.left := inferInstanceAs (Mono j)
  refine ⟨_, i, hj, hX₀,
    i.isIso_perfectPointsFunctor_map_of_forall_exists_comp_eq fun {A} y ↦ ?_⟩
  -- `p = 0` on `Spec A`, so every point over `A` factors through the closed subscheme.
  have hA : (p : Γ(Spec (.of A.obj), ⊤)) = 0 := by
    rw [← map_natCast (Scheme.ΓSpecIso (.of A.obj)).inv.hom]
    exact (congrArg _ A.property.natCast_eq_zero).trans (map_zero _)
  exact hfac (Over.Hom.left y) hA

end

variable {R} [Fact p.Prime] (X : Over (Spec (CommRingCat.of R)))

/-- The functor of points of a scheme on perfect algebras is a Zariski sheaf. -/
theorem isSheaf_perfectPointsFunctor_obj :
    Presieve.IsSheaf (perfectZariskiTopology p R)
      (unopUnop _ ⋙ (perfectPointsFunctor p R).obj X) := by
  -- The inclusion of the perfect algebras is known to be continuous as a composite with restriction
  -- of scalars along a ring map, which here is the identity of `R`.
  have h := Functor.op_comp_isSheaf_of_isSheaf_type
    ((isPerfectFpAlgebra.{u} (R := R) p).ι ⋙ restrictScalars (RingHom.id R)).op
    (perfectZariskiTopology p R)
    ((isSheaf_iff_isSheaf_of_type _ _).1 (Over.isSheaf_pointsFunctor_obj_zariskiTopology X))
  let e : unopUnop _ ⋙ (isPerfectFpAlgebra.{u} (R := R) p).ι ⋙ restrictScalars (RingHom.id R) ⋙
      (algebraPointsFunctor R).obj X ≅ unopUnop _ ⋙ (perfectPointsFunctor p R).obj X :=
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
      (RingHom.commAlgCatRestrictScalarsId (RingHom.id R) rfl) ((algebraPointsFunctor R).obj X)))
  -- By definition the presheaf in `h`, which is composed with an opposite functor, has the same
  -- values and the same maps as the domain of `e`.
  exact Presieve.isSheaf_iso _ e h

omit [Fact p.Prime] in
variable {X} in
/-- A morphism `f : Y ⟶ X` of schemes over `R` is bijective on points over perfect `R`-algebras if
every morphism `Spec A ⟶ X`, for `A` a perfect `R`-algebra of characteristic `p`, factors uniquely
through `f`. -/
theorem isIso_perfectPointsFunctor_map_of_bijective {Y : Over (Spec (CommRingCat.of R))}
    (f : Y ⟶ X) (h : ∀ A : PerfectFpAlgCat.{u} p R,
      Function.Bijective fun g : Spec (.of A.obj) ⟶ Y.left ↦ g ≫ f.left) :
    IsIso ((perfectPointsFunctor p R).map f) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun A ↦ (isIso_iff_bijective _).2
    ⟨fun a b hab ↦ Over.OverMorphism.ext <| (h A).1 <|
      (perfectPointsFunctor_map_app_apply_left f a).symm.trans <|
        congr(Over.Hom.left $hab).trans (perfectPointsFunctor_map_app_apply_left f b), fun g ↦ ?_⟩
  obtain ⟨g₀, hg₀ : g₀ ≫ f.left = Over.Hom.left g⟩ := (h A).2 (Over.Hom.left g)
  refine ⟨Over.homMk g₀ ?_,
    Over.OverMorphism.ext ((perfectPointsFunctor_map_app_apply_left f _).trans hg₀)⟩
  -- By definition the structure morphism of `g` is that of `Spec A` over `Spec R`.
  exact (congrArg (g₀ ≫ ·) (Over.w f)).symm.trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ X.hom) hg₀).trans (Over.w g)

variable (hX : (p : Γ(X.left, ⊤)) = 0)

/-- The perfection of a scheme on which `p = 0` has the same points over perfect algebras. -/
theorem isIso_perfectPointsFunctor_map_fromPerfection :
    IsIso ((perfectPointsFunctor p R).map (Over.homMk (X.left.fromPerfection p hX) rfl :
      Over.mk (X.left.fromPerfection p hX ≫ X.hom) ⟶ X)) := by
  refine isIso_perfectPointsFunctor_map_of_bijective p _ fun A ↦ ?_
  have : Scheme.IsPerfect (Spec (.of A.obj)) p :=
    (Scheme.isPerfect_Spec_iff _).2 (isPerfectFpAlgebra_iff.1 A.property).symm
  -- By definition the source of `Over.homMk (X.left.fromPerfection p hX)` is the perfection, and
  -- its underlying morphism of schemes is `X.left.fromPerfection p hX`.
  exact Scheme.bijective_comp_fromPerfection (T := Spec (.of A.obj)) (hX := hX)

/-- A scheme over `R` in which `p = 0` and its perfection have the same points over perfect
`R`-algebras. -/
noncomputable def perfectPointsFunctorFromPerfectionIso :
    (perfectPointsFunctor p R).obj (Over.mk (X.left.fromPerfection p hX ≫ X.hom)) ≅
      (perfectPointsFunctor p R).obj X :=
  haveI := isIso_perfectPointsFunctor_map_fromPerfection p X hX
  asIso ((perfectPointsFunctor p R).map (Over.homMk (X.left.fromPerfection p hX) rfl :
    Over.mk (X.left.fromPerfection p hX ≫ X.hom) ⟶ X))

/-- `perfectPointsFunctorFromPerfectionIso` is composition with `X^perf ⟶ X`. -/
@[simp]
theorem perfectPointsFunctorFromPerfectionIso_hom :
    (perfectPointsFunctorFromPerfectionIso p X hX).hom =
      (perfectPointsFunctor p R).map (Over.homMk (X.left.fromPerfection p hX) rfl :
        Over.mk (X.left.fromPerfection p hX ≫ X.hom) ⟶ X) :=
  (rfl)

omit hX in
/-- **Every scheme has the same points over perfect algebras as a perfect scheme.** For a scheme `X`
over `R`, in which `p` need not vanish, there are a perfect scheme `T` over `R` and a universally
closed morphism `T ⟶ X` over `R` which is bijective on points over perfect `R`-algebras of
characteristic `p`. -/
theorem exists_isPerfect_isIso_perfectPointsFunctor_map :
    ∃ (T : Over (Spec (CommRingCat.of R))) (f : T ⟶ X), Scheme.IsPerfect T.left p ∧
      IsIso ((perfectPointsFunctor p R).map f) ∧ UniversallyClosed f.left := by
  -- The closed subscheme `Y` of `X` on which `p = 0` has the same points over perfect algebras.
  obtain ⟨X₀, i, _, hY, hfac⟩ := X.left.exists_isClosedImmersion_natCast_eq_zero p
  let Y : Over (Spec (.of R)) := Over.mk (i ≫ X.hom)
  let j : Y ⟶ X := Over.homMk i rfl
  -- By definition the underlying morphism of schemes of `j` is `i`.
  have hj : IsIso ((perfectPointsFunctor p R).map j) :=
    isIso_perfectPointsFunctor_map_of_bijective p j fun A ↦ ⟨fun _ _ ↦ (cancel_mono i).1,
      fun g ↦ hfac g <| ((TauCeti.AlgebraicGeometry.SchemeCharP.spec_iff_natCast_eq_zero
        (.of A.obj)).2 A.property.natCast_eq_zero).natCast_eq_zero ⊤⟩
  have := isIso_perfectPointsFunctor_map_fromPerfection p Y hY
  let π : Over.mk (Y.left.fromPerfection p hY ≫ Y.hom) ⟶ Y :=
    Over.homMk (Y.left.fromPerfection p hY) rfl
  refine ⟨_, π ≫ j, Y.left.isPerfect_perfection p hY, ?_, ?_⟩
  · rw [Functor.map_comp]
    infer_instance
  · have : UniversallyClosed j.left := inferInstanceAs (UniversallyClosed i)
    have : TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism π.left :=
      Y.left.isUniversalHomeomorphism_fromPerfection p hY
    rw [Over.comp_left]
    infer_instance

end TauCeti.CommAlgCat

namespace CategoryTheory.Over

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (X : Over (Spec (CommRingCat.of R)))
  [Scheme.IsPerfect X.left p]

/-- The ring of functions on an open of a perfect scheme over `R`, as a perfect `R`-algebra. -/
noncomputable abbrev perfectSectionsAlg (U : X.left.Opens) : PerfectFpAlgCat.{u} p R :=
  letI := X.hom.sectionsAlgebra U
  ⟨.of R Γ(X.left, U), isPerfectFpAlgebra_iff.2 ⟨inferInstanceAs (PerfectRing Γ(X.left, U) p),
    Scheme.natCast_app_eq_zero (Scheme.IsPerfect.natCast_eq_zero (X := X.left)) U⟩⟩

/-- Restriction of functions between opens of a perfect scheme over `R`, as a map of perfect
`R`-algebras. -/
noncomputable def perfectSectionsAlgMap {U V : X.left.Opens} (h : V ≤ U) :
    perfectSectionsAlg (p := p) X U ⟶ perfectSectionsAlg X V :=
  letI := X.hom.sectionsAlgebra U
  letI := X.hom.sectionsAlgebra V
  ObjectProperty.homMk (ofHom (X.hom.resₐ h))

/-- The ring map underlying `perfectSectionsAlgMap X h` is restriction of functions. -/
@[simp]
theorem perfectSectionsAlgMap_hom_hom {U V : X.left.Opens} (h : V ≤ U) :
    ((perfectSectionsAlgMap (p := p) X h).hom.hom : Γ(X.left, U) →+* Γ(X.left, V)) =
      (X.left.presheaf.map (homOfLE h).op).hom :=
  X.hom.resₐ_toRingHom h

/-- A map `φ : Γ(X, U) ⟶ A` of perfect `R`-algebras sends the inclusion of an affine open `U`, as a
point of `X` with values in `Γ(X, U)`, to the morphism `Spec A ⟶ Spec Γ(X, U) ⟶ X`. -/
theorem map_fromSpecOver_left {U : X.left.Opens} (hU : IsAffineOpen U)
    {A : PerfectFpAlgCat.{u} p R} (φ : X.perfectSectionsAlg U ⟶ A) :
    letI := X.hom.sectionsAlgebra U
    Over.Hom.left (((perfectPointsFunctor p R).obj X).map φ (hU.fromSpecOver (R := R))) =
      Spec.map (CommRingCat.ofHom φ.hom.hom.toRingHom) ≫ hU.fromSpec :=
  (perfectPointsFunctor_obj_map_apply_left ..).trans (congrArg (_ ≫ ·) hU.fromSpecOver_left)

/-- The inclusion of an affine open `U` is a point of `X` with values in `Γ(X, U)`. Restriction to
`V ≤ U` sends it to the inclusion of `V`. -/
theorem map_perfectSectionsAlgMap_fromSpecOver {U V : X.left.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (h : V ≤ U) :
    ((perfectPointsFunctor p R).obj X).map (X.perfectSectionsAlgMap h) (hU.fromSpecOver (R := R)) =
      hV.fromSpecOver (R := R) := by
  refine Over.OverMorphism.ext ((X.map_fromSpecOver_left hU _).trans ?_)
  rw [hV.fromSpecOver_left, ← hU.map_fromSpec hV (homOfLE h).op]
  exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f) ≫ hU.fromSpec)
    (perfectSectionsAlgMap_hom_hom (p := p) X h)

/-- For a perfect algebra `T` over `Γ(X, U)`, the point of `X` with values in `T` induced by the
inclusion of an affine open `U` is the morphism `Spec T ⟶ Spec Γ(X, U) ⟶ X`. -/
theorem map_perfectStructureMap_fromSpecOver_left {U : X.left.Opens} (hU : IsAffineOpen U)
    (T : PerfectFpAlgCat.{u} p (perfectSectionsAlg (p := p) X U).obj) :
    Over.Hom.left (((perfectPointsFunctor p R).obj X).map (perfectStructureMap T)
      (hU.fromSpecOver (R := R))) =
        Spec.map (CommRingCat.ofHom (algebraMap Γ(X.left, U) T.obj)) ≫ hU.fromSpec :=
  (perfectPointsFunctor_obj_map_perfectStructureMap_left T _).trans
    (congrArg (_ ≫ ·) hU.fromSpecOver_left)

end CategoryTheory.Over

namespace AlgebraicGeometry.IsAffineOpen

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] {X : Over (Spec (CommRingCat.of R))}
  [Scheme.IsPerfect X.left p] {U : X.left.Opens} (hU : IsAffineOpen U)

/-- A point of `X` with values in `A` factors through the chart of an affine open `U` exactly when
the image of `Spec A` is contained in `U`. -/
theorem exists_map_fromSpecOver_eq_iff {A : PerfectFpAlgCat.{u} p R}
    {y : ((perfectPointsFunctor p R).obj X).obj A} :
    (∃ φ : X.perfectSectionsAlg U ⟶ A,
      ((perfectPointsFunctor p R).obj X).map φ (hU.fromSpecOver (R := R)) = y) ↔
        Set.range (Over.Hom.left y) ⊆ U := by
  constructor
  · rintro ⟨φ, rfl⟩
    rw [X.map_fromSpecOver_left]
    exact (Scheme.Hom.range_comp_subset_range _ hU.fromSpec).trans hU.range_fromSpec.subset
  · intro hy
    let := X.hom.sectionsAlgebra U
    let f : Spec (.of A.obj) ⟶ X.left := Over.Hom.left y
    have : hU.fromSpec.IsOver (Spec (.of R)) := ⟨X.hom.fromSpec_toSpec hU⟩
    have : f.IsOver (Spec (.of R)) := ⟨Over.w y⟩
    obtain ⟨φ, hφ, -⟩ := TauCeti.AlgebraicGeometry.existsUnique_spec_map_comp_eq_of_range_subset
      (R := R) hU.fromSpec f (hy.trans hU.range_fromSpec.superset)
    let φ' : X.perfectSectionsAlg U ⟶ A := ObjectProperty.homMk (ofHom φ)
    exact ⟨φ', Over.OverMorphism.ext ((X.map_fromSpecOver_left hU φ').trans hφ)⟩

/-- A point of `X` with values in a local ring `A` factors through the chart of an affine open `U`
exactly when it sends the closed point of `Spec A` into `U`. -/
theorem exists_map_fromSpecOver_eq_iff_closedPoint_mem {A : PerfectFpAlgCat.{u} p R}
    [IsLocalRing A.obj] {y : ((perfectPointsFunctor p R).obj X).obj A} :
    (∃ φ : X.perfectSectionsAlg U ⟶ A,
      ((perfectPointsFunctor p R).obj X).map φ (hU.fromSpecOver (R := R)) = y) ↔
        Over.Hom.left y (IsLocalRing.closedPoint A.obj) ∈ U := by
  let f : Spec (.of A.obj) ⟶ X.left := Over.Hom.left y
  refine hU.exists_map_fromSpecOver_eq_iff.trans ⟨fun h ↦ h ⟨_, rfl⟩, fun h ↦ ?_⟩
  exact (Scheme.range_subset_range_of_closedPoint_mem f hU.fromSpec
    (hU.range_fromSpec.superset h)).trans hU.range_fromSpec.subset

variable (X) in
/-- Every point of a perfect scheme with values in a local ring factors through the chart of an
affine open. -/
theorem _root_.CategoryTheory.Over.exists_affineOpens_map_fromSpecOver_eq
    {A : PerfectFpAlgCat.{u} p R} [IsLocalRing A.obj]
    (y : ((perfectPointsFunctor p R).obj X).obj A) :
    ∃ (U : X.left.affineOpens) (φ : X.perfectSectionsAlg U.val ⟶ A),
      ((perfectPointsFunctor p R).obj X).map φ (U.property.fromSpecOver (R := R)) = y := by
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (Over.Hom.left y (IsLocalRing.closedPoint A.obj)))
  exact ⟨⟨U, hU⟩, hU.exists_map_fromSpecOver_eq_iff_closedPoint_mem.2 hyU⟩

/-- The inclusion of an affine open is an open chart of the functor of points. -/
theorem isOpenChart_fromSpecOver :
    TauCeti.FunctorOfPoints.Perfect.IsOpenChart (F := (perfectPointsFunctor p R).obj X)
      (E := X.perfectSectionsAlg U) (hU.fromSpecOver (R := R)) where
  injective {A φ ψ} h := by
    let := X.hom.sectionsAlgebra U
    have h' := (X.map_fromSpecOver_left hU φ).symm.trans <|
      (congrArg (fun z ↦ Over.Hom.left z) h).trans (X.map_fromSpecOver_left hU ψ)
    exact ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <| AlgHom.ext fun a ↦
      congr($(Spec.map_injective ((cancel_mono _).1 h')) a)
  -- By definition a point of `X` over a perfect algebra is a point over the underlying algebra, on
  -- which a map `φ` of perfect algebras acts through `φ.hom`.
  exists_ideal y := ((TauCeti.FunctorOfPoints.isOpenSubfunctor_iff _).1
    (isOpenSubfunctor_openPoints U) _ y).imp fun _ hI _ φ ↦
      hU.exists_map_fromSpecOver_eq_iff.trans <| (mem_openPoints_iff U _).symm.trans (hI _ φ.hom)

end AlgebraicGeometry.IsAffineOpen

namespace TauCeti.CommAlgCat

open TauCeti.FunctorOfPoints.Perfect Limits

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

/-- **Maps out of a perfect scheme are determined on affine opens.** Two maps from the functor of
points of a perfect scheme `X` to a Zariski separated presheaf `F` agree if they agree at the
inclusions of the affine opens of `X`. -/
theorem _root_.CategoryTheory.Presieve.IsSeparated.perfectPointsFunctor_obj_hom_ext
    {X : Over (Spec (CommRingCat.of R))} [Scheme.IsPerfect X.left p]
    {F : PerfectFpAlgCat.{u} p R ⥤ Type u}
    (hF : Presieve.IsSeparated (perfectZariskiTopology p R) (unopUnop _ ⋙ F))
    {η θ : (perfectPointsFunctor p R).obj X ⟶ F}
    (h : ∀ U : X.left.affineOpens, η.app (X.perfectSectionsAlg U.val)
      (U.property.fromSpecOver (R := R)) =
        θ.app (X.perfectSectionsAlg U.val) (U.property.fromSpecOver (R := R))) : η = θ := by
  refine IsOpenChart.hom_ext (fun U : X.left.affineOpens ↦
    U.property.isOpenChart_fromSpecOver (p := p) (R := R)) (fun K hK y ↦ ?_) hF h
  let := hK.toField
  exact X.exists_affineOpens_map_fromSpecOver_eq y

variable (p) in
/-- **Perfect schemes are determined by their points over perfect algebras.** For schemes `X` and
`Y` over `R` with `X` perfect, every map between their functors of points on perfect `R`-algebras
comes from exactly one morphism `X ⟶ Y`. -/
theorem bijective_perfectPointsFunctor_map (X Y : Over (Spec (CommRingCat.of R)))
    [Scheme.IsPerfect X.left p] :
    Function.Bijective fun f : X ⟶ Y ↦ (perfectPointsFunctor p R).map f := by
  -- The point of `X` given by the inclusion of an affine open `U`.
  let x (U : X.left.affineOpens) :
      ((perfectPointsFunctor p R).obj X).obj (X.perfectSectionsAlg U.val) :=
    U.property.fromSpecOver (R := R)
  constructor
  · intro f g h
    refine Over.OverMorphism.ext <| Scheme.hom_ext_of_fromSpec fun U ↦ ?_
    have h' : Over.Hom.left (x U) ≫ f.left = Over.Hom.left (x U) ≫ g.left :=
      (perfectPointsFunctor_map_app_apply_left f (x U)).symm.trans <|
        congr(Over.Hom.left ($(h).app _ (x U))).trans (perfectPointsFunctor_map_app_apply_left g _)
    rwa [U.property.fromSpecOver_left] at h'
  · intro η
    -- `X` is the colimit of the spectra of its affine opens, and `η` gives a cocone on them. The
    -- maps of the diagram are by definition the spectra of the restriction maps.
    let c : Cocone (Scheme.AffineZariskiSite.toOpensFunctor X.left ⋙
        X.left.presheaf.rightOp ⋙ Scheme.Spec) :=
      { pt := Y.left
        ι.app U := Over.Hom.left (η.app _ (x ⟨U.toOpens, U.property⟩))
        ι.naturality U V h := by
          have h' := Scheme.AffineZariskiSite.toOpens_mono h.le
          have key : η.app _ (x ⟨U.toOpens, U.property⟩) = ((perfectPointsFunctor p R).obj Y).map
              (X.perfectSectionsAlgMap h') (η.app _ (x ⟨V.toOpens, V.property⟩)) :=
            (congrArg _ (X.map_perfectSectionsAlgMap_fromSpecOver V.property U.property h').symm)
              |>.trans (NatTrans.naturality_apply η _ _)
          have key' := congr(Over.Hom.left $key).trans (perfectPointsFunctor_obj_map_apply_left ..)
          refine .trans ?_ (key'.symm.trans (Category.comp_id _).symm)
          exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f) ≫ _)
            (X.perfectSectionsAlgMap_hom_hom (p := p) h').symm }
    let hX := Scheme.AffineZariskiSite.isColimitCocone X.left
    have hc (U : X.left.affineOpens) :
        U.property.fromSpec ≫ hX.desc c = Over.Hom.left (η.app _ (x U)) :=
      (congrArg (· ≫ _) (Scheme.AffineZariskiSite.cocone_ι_app ..).symm).trans
        (hX.fac c ⟨U.val, U.property⟩)
    let f : X ⟶ Y := Over.homMk (hX.desc c) <| Scheme.hom_ext_of_fromSpec fun U ↦
      (Category.assoc ..).symm.trans <| (congrArg (· ≫ Y.hom) (hc U)).trans <|
        (Over.w (η.app _ (x U))).trans <| (Over.w (x U)).symm.trans <|
          congrArg (· ≫ X.hom) U.property.fromSpecOver_left
    refine ⟨f, (isSheaf_perfectPointsFunctor_obj p Y).isSeparated.perfectPointsFunctor_obj_hom_ext
      fun U ↦ Over.OverMorphism.ext ?_⟩
    refine (perfectPointsFunctor_map_app_apply_left f (x U)).trans ?_
    exact (congrArg (· ≫ f.left) U.property.fromSpecOver_left).trans (hc U)

variable {X : Over (Spec (CommRingCat.of R))}

/-- Let `I` be an ideal of functions on an affine open `U`. A map `φ` from `Γ(X, U)` to a perfect
field kills `I` exactly when the image of the corresponding point of `X` is not in the open subset
of `U` where `I` does not vanish. -/
private theorem map_fromSpecOver_mem_iff [Scheme.IsPerfect X.left p] {U : X.left.Opens}
    (hU : IsAffineOpen U) {I : Ideal (X.perfectSectionsAlg (p := p) U).obj}
    {K : PerfectFpAlgCat.{u} p R} [IsLocalRing K.obj] (hK : IsField K.obj)
    (φ : X.perfectSectionsAlg U ⟶ K) :
    I ≤ RingHom.ker (φ.hom.hom : (X.perfectSectionsAlg (p := p) U).obj →+* K.obj) ↔
      Over.Hom.left (((perfectPointsFunctor p R).obj X).map φ (hU.fromSpecOver (R := R)))
        (IsLocalRing.closedPoint K.obj) ∉
          hU.fromSpec '' (PrimeSpectrum.zeroLocus (I : Set Γ(X.left, U)))ᶜ := by
  let t : Spec (.of Γ(X.left, U)) :=
    ⟨RingHom.ker (φ.hom.hom : _ →+* K.obj), let := hK.toField; RingHom.ker_isPrime _⟩
  have h : Over.Hom.left (((perfectPointsFunctor p R).obj X).map φ (hU.fromSpecOver (R := R)))
      (IsLocalRing.closedPoint K.obj) = hU.fromSpec t :=
    (hK.perfectPointsFunctor_obj_map_apply_left_apply φ (hU.fromSpecOver (R := R))
      (IsLocalRing.closedPoint K.obj) t rfl).trans <|
        congrArg (fun f : Spec (.of Γ(X.left, U)) ⟶ X.left ↦ f t) (hU.fromSpecOver_left (R := R))
  have := hU.isOpenImmersion_fromSpec
  rw [h, hU.fromSpec.isOpenEmbedding.injective.mem_set_image]
  exact SetLike.coe_subset_coe.symm.trans <| (PrimeSpectrum.mem_zeroLocus t _).symm.trans <|
    not_not.symm.trans (Set.mem_compl_iff _ _).not.symm

/-- The case of a perfect scheme in `exists_closeds_forall_mem_iff`. The closed subset is the
complement of the open subsets of the affine opens `U` where the ideal testing the inclusion of `U`
does not vanish. -/
private theorem exists_closeds_forall_mem_iff_of_isPerfect [Scheme.IsPerfect X.left p]
    {G : Subfunctor ((perfectPointsFunctor p R).obj X)}
    (hG : ∀ {A : PerfectFpAlgCat.{u} p R} (y : ((perfectPointsFunctor p R).obj X).obj A),
      ∃ I : Ideal A.obj, ∀ {B : PerfectFpAlgCat.{u} p R} (φ : A ⟶ B),
        ((perfectPointsFunctor p R).obj X).map φ y ∈ G.obj B ↔
          I ≤ RingHom.ker (φ.hom.hom : A.obj →+* B.obj)) :
    ∃ C : TopologicalSpace.Closeds X.left, ∀ {A : PerfectFpAlgCat.{u} p R}
      (y : ((perfectPointsFunctor p R).obj X).obj A),
        y ∈ G.obj A ↔ Set.range (Over.Hom.left y) ⊆ C := by
  let u (U : X.left.affineOpens) :
      ((perfectPointsFunctor p R).obj X).obj (X.perfectSectionsAlg U.val) :=
    U.property.fromSpecOver (R := R)
  choose I hI using fun U ↦ hG (u U)
  let D (U : X.left.affineOpens) : Set X.left :=
    U.property.fromSpec '' (PrimeSpectrum.zeroLocus (I U : Set Γ(X.left, U.val)))ᶜ
  have hD (U) : IsOpen (D U) := by
    have := U.property.isOpenImmersion_fromSpec
    exact U.property.fromSpec.isOpenEmbedding.isOpenMap _
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
  refine ⟨⟨(⋃ U, D U)ᶜ, (isOpen_iUnion hD).isClosed_compl⟩, fun {A} y ↦ ?_⟩
  -- A point over a perfect field lies in `G` exactly when its image is not in any `D U`.
  have key {K : PerfectFpAlgCat.{u} p R} [IsLocalRing K.obj] (hK : IsField K.obj)
      (z : ((perfectPointsFunctor p R).obj X).obj K) :
      z ∈ G.obj K ↔ ∀ U, Over.Hom.left z (IsLocalRing.closedPoint K.obj) ∉ D U := by
    have hU (U : X.left.affineOpens) (φ : X.perfectSectionsAlg U.val ⟶ K)
        (hφ : ((perfectPointsFunctor p R).obj X).map φ (u U) = z) :
        z ∈ G.obj K ↔ Over.Hom.left z (IsLocalRing.closedPoint K.obj) ∉ D U := by
      rw [← hφ]
      exact (hI U φ).trans (map_fromSpecOver_mem_iff U.property hK φ)
    refine ⟨fun hz U h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨q, -, hq⟩ := id h
      obtain ⟨φ, hφ⟩ := U.property.exists_map_fromSpecOver_eq_iff_closedPoint_mem.2
        (hq ▸ U.property.range_fromSpec.le ⟨q, rfl⟩)
      exact (hU U φ hφ).1 hz h
    · obtain ⟨U, φ, hφ⟩ := X.exists_affineOpens_map_fromSpecOver_eq z
      exact (hU U φ hφ).2 (h _)
  -- Test at a map to a perfect field with a given kernel.
  constructor
  · rintro hy _ ⟨s, rfl⟩ h
    obtain ⟨U, hU⟩ := Set.mem_iUnion.1 h
    let q : PrimeSpectrum A.obj := s
    obtain ⟨K, hK, φ, hφ⟩ := A.exists_isField_ker_eq q.asIdeal
    let := hK.toField
    refine (key hK _).1 (G.map φ hy) U ?_
    exact (hK.perfectPointsFunctor_obj_map_apply_left_apply φ y _ s hφ.symm).symm ▸ hU
  · intro hy
    obtain ⟨J, hJ⟩ := hG y
    have hJ' : J = ⊥ := by
      refine eq_bot_iff.2 fun a ha ↦ (nilpotent_iff_mem_prime.2 fun P hP ↦ ?_).eq_zero
      obtain ⟨K, hK, φ, rfl⟩ := A.exists_isField_ker_eq P
      let := hK.toField
      refine (hJ φ).1 ((key hK _).2 fun U hU ↦ hy ?_ (Set.mem_iUnion_of_mem _ hU)) ha
      exact ⟨_, (congr($(perfectPointsFunctor_obj_map_apply_left φ y) _).trans
        (Scheme.Hom.comp_apply ..)).symm⟩
    simpa using (hJ (𝟙 A)).2 (hJ' ▸ bot_le)

/-- The case in `exists_closeds_forall_mem_iff` of a scheme with a closed embedding `π` from a
perfect scheme which is bijective on points over perfect algebras. -/
private theorem exists_closeds_forall_mem_iff_of_isClosedEmbedding
    {X' : Over (Spec (CommRingCat.of R))} [Scheme.IsPerfect X'.left p] (π : X' ⟶ X)
    (hπ : Topology.IsClosedEmbedding π.left)
    [IsIso ((perfectPointsFunctor p R).map π)]
    {G : Subfunctor ((perfectPointsFunctor p R).obj X)}
    (hG : ∀ {A : PerfectFpAlgCat.{u} p R} (y : ((perfectPointsFunctor p R).obj X).obj A),
      ∃ I : Ideal A.obj, ∀ {B : PerfectFpAlgCat.{u} p R} (φ : A ⟶ B),
        ((perfectPointsFunctor p R).obj X).map φ y ∈ G.obj B ↔
          I ≤ RingHom.ker (φ.hom.hom : A.obj →+* B.obj)) :
    ∃ C : TopologicalSpace.Closeds X.left, ∀ {A : PerfectFpAlgCat.{u} p R}
      (y : ((perfectPointsFunctor p R).obj X).obj A),
        y ∈ G.obj A ↔ Set.range (Over.Hom.left y) ⊆ C := by
  -- Keep `e` opaque: unfolding it makes the unification below slow.
  obtain ⟨e, he⟩ : ∃ e, e = (perfectPointsFunctor p R).map π := ⟨_, rfl⟩
  have : IsIso e := he ▸ inferInstance
  obtain ⟨C, hC⟩ := exists_closeds_forall_mem_iff_of_isPerfect (G := G.preimage e) fun y ↦
    (hG (e.app _ y)).imp fun I hI _ φ ↦
      (iff_of_eq (congrArg (· ∈ G.obj _) (NatTrans.naturality_apply e φ y))).trans (hI φ)
  refine ⟨⟨π.left '' C, hπ.isClosedMap _ C.isClosed⟩, fun {A} y ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso (e.app A)).2 y
  let f : Spec (.of A.obj) ⟶ X'.left := Over.Hom.left y
  have hf : Set.range (Over.Hom.left (e.app A y)) = π.left '' Set.range f := by
    rw [← Set.range_comp]
    subst he
    exact congr(Set.range $(perfectPointsFunctor_map_app_apply_left π y)).trans <|
      congrArg Set.range (funext fun _ ↦ Scheme.Hom.comp_apply ..)
  exact (hC y).trans <| (Set.image_subset_image_iff hπ.injective).symm.trans <|
    iff_of_eq (congrArg (· ⊆ π.left '' C) hf.symm)

/-- **Closed conditions on points are closed subsets.** Let `G` be a subfunctor of the functor of
points of `X` on perfect algebras. Suppose that for every point `y` over `A` there is an ideal of
`A` which a map `A ⟶ B` kills exactly when it sends `y` into `G`. Then there is a closed subset `C`
of `X` such that `G` consists of the points with image in `C`. -/
theorem exists_closeds_forall_mem_iff
    {G : Subfunctor ((perfectPointsFunctor p R).obj X)}
    (hG : ∀ {A : PerfectFpAlgCat.{u} p R} (y : ((perfectPointsFunctor p R).obj X).obj A),
      ∃ I : Ideal A.obj, ∀ {B : PerfectFpAlgCat.{u} p R} (φ : A ⟶ B),
        ((perfectPointsFunctor p R).obj X).map φ y ∈ G.obj B ↔
          I ≤ RingHom.ker (φ.hom.hom : A.obj →+* B.obj)) :
    ∃ C : TopologicalSpace.Closeds X.left, ∀ {A : PerfectFpAlgCat.{u} p R}
      (y : ((perfectPointsFunctor p R).obj X).obj A),
        y ∈ G.obj A ↔ Set.range (Over.Hom.left y) ⊆ C := by
  obtain ⟨X₀, i, _, hX₀, _⟩ := exists_isClosedImmersion_isIso_perfectPointsFunctor_map p X
  let π : Over.mk (X₀.left.fromPerfection p hX₀ ≫ X₀.hom) ⟶ X₀ :=
    Over.homMk (X₀.left.fromPerfection p hX₀) rfl
  have := isIso_perfectPointsFunctor_map_fromPerfection p X₀ hX₀
  have : Scheme.IsPerfect (Over.mk (X₀.left.fromPerfection p hX₀ ≫ X₀.hom)).left p :=
    X₀.left.isPerfect_perfection p hX₀
  have : IsIso ((perfectPointsFunctor p R).map (π ≫ i)) := by
    rw [Functor.map_comp]
    infer_instance
  have hπ : IsHomeomorph π.left :=
    (Scheme.isUniversalHomeomorphism_fromPerfection X₀.left p hX₀).isHomeomorph
  refine exists_closeds_forall_mem_iff_of_isClosedEmbedding (π ≫ i) ?_ hG
  rw [Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp]
  exact i.left.isClosedEmbedding.comp hπ.isClosedEmbedding

/-- **Closed conditions on points are closed subschemes.** Let `G` be a subfunctor of the functor of
points of `X` on perfect algebras which is closed, in the sense that it is tested by ideals. Then
`G` is the functor of points of a closed subscheme of `X`. -/
theorem exists_isClosedImmersion_range_eq
    {G : Subfunctor ((perfectPointsFunctor p R).obj X)}
    (hG : ∀ {A : PerfectFpAlgCat.{u} p R} (y : ((perfectPointsFunctor p R).obj X).obj A),
      ∃ I : Ideal A.obj, ∀ {B : PerfectFpAlgCat.{u} p R} (φ : A ⟶ B),
        ((perfectPointsFunctor p R).obj X).map φ y ∈ G.obj B ↔
          I ≤ RingHom.ker (φ.hom.hom : A.obj →+* B.obj)) :
    ∃ (Z : Over (Spec (.of R))) (i : Z ⟶ X), IsClosedImmersion i.left ∧
      Subfunctor.range ((perfectPointsFunctor p R).map i) = G := by
  obtain ⟨C, hC⟩ := exists_closeds_forall_mem_iff hG
  let ι := (Scheme.IdealSheafData.vanishingIdeal C).subschemeι
  have hι : Set.range ι = C := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  refine ⟨Over.mk (ι ≫ X.hom), Over.homMk ι rfl, inferInstanceAs (IsClosedImmersion ι), ?_⟩
  refine Subfunctor.ext <| funext fun A ↦ Set.ext fun y ↦ ?_
  rw [hC, ← hι]
  constructor
  · rintro ⟨z, rfl⟩
    exact congr(Set.range $(perfectPointsFunctor_map_app_apply_left _ z)).trans_subset
      (Scheme.Hom.range_comp_subset_range (Over.Hom.left z) ι)
  · intro hy
    let f : Spec (.of A.obj) ⟶ X.left := Over.Hom.left y
    exact (Over.Hom.exists_perfectPointsFunctor_map_app_eq_iff _ y).2
      (f.exists_comp_eq_of_isImmersion_of_range_subset ι hy)

variable {F : PerfectFpAlgCat.{u} p R ⥤ Type u}

/-- **Equalizers into a functor with closed diagonal are closed subschemes.** Let `F` be a functor
in which equality of two points is a closed condition. For two maps `a` and `b` from the functor of
points of `X` to `F` there is a closed subscheme of `X` whose points are the points of `X` with the
same image under `a` and `b`. -/
theorem exists_isClosedImmersion_exists_map_app_eq_iff
    (hF : ∀ {A : PerfectFpAlgCat.{u} p R} (x x' : F.obj A),
      ∃ I : Ideal A.obj, ∀ {B : PerfectFpAlgCat.{u} p R} (φ : A ⟶ B),
        F.map φ x = F.map φ x' ↔ I ≤ RingHom.ker (φ.hom.hom : A.obj →+* B.obj))
    (a b : (perfectPointsFunctor p R).obj X ⟶ F) :
    ∃ (Z : Over (Spec (.of R))) (i : Z ⟶ X), IsClosedImmersion i.left ∧
      ∀ {A : PerfectFpAlgCat.{u} p R} (y : ((perfectPointsFunctor p R).obj X).obj A),
        (∃ z, ((perfectPointsFunctor p R).map i).app A z = y) ↔ a.app A y = b.app A y := by
  obtain ⟨Z, i, hi, hiG⟩ := exists_isClosedImmersion_range_eq
    (G := Subfunctor.equalizer ((⊤ : Subfunctor _).ι ≫ a) ((⊤ : Subfunctor _).ι ≫ b)) fun y ↦
      (hF (a.app _ y) (b.app _ y)).imp fun I hI _ φ ↦ by
        rw [Subfunctor.mem_equalizer_top_iff, NatTrans.naturality_apply,
          NatTrans.naturality_apply, hI]
  refine ⟨Z, i, hi, fun {A} y ↦ ?_⟩
  rw [← Subfunctor.mem_equalizer_top_iff, ← hiG, Subfunctor.range_obj, Set.mem_range]

open MonoidalCategory CartesianMonoidalCategory in
attribute [local instance] Over.cartesianMonoidalCategory in
/-- **Fibre products over a functor with closed diagonal are closed subschemes.** Let `X` and `Y` be
schemes over `R`, and `a`, `b` maps from their functors of points to a functor `F` in which equality
of two points is a closed condition. Then the fibre product over `F` of the points of `X` and of `Y`
is the functor of points of a closed subscheme of `X ×_R Y`. -/
theorem exists_isClosedImmersion_lift_isPullback {Y : Over (Spec (CommRingCat.of R))}
    (hF : ∀ {A : PerfectFpAlgCat.{u} p R} (x x' : F.obj A),
      ∃ I : Ideal A.obj, ∀ {B : PerfectFpAlgCat.{u} p R} (φ : A ⟶ B),
        F.map φ x = F.map φ x' ↔ I ≤ RingHom.ker (φ.hom.hom : A.obj →+* B.obj))
    (a : (perfectPointsFunctor p R).obj X ⟶ F) (b : (perfectPointsFunctor p R).obj Y ⟶ F) :
    ∃ (Z : Over (Spec (.of R))) (q : Z ⟶ X) (r : Z ⟶ Y),
      IsClosedImmersion (pullback.lift q.left r.left ((Over.w q).trans (Over.w r).symm)) ∧
        IsPullback ((perfectPointsFunctor p R).map q) ((perfectPointsFunctor p R).map r) a b := by
  -- The functor of points preserves the product `X ⊗ Y` over `R`.
  have hP : IsPullback (fst X Y) (snd X Y) (Over.mkIdTerminal.from X) (Over.mkIdTerminal.from Y) :=
    .of_is_product' (tensorProductIsBinaryProduct X Y) Over.mkIdTerminal
  obtain ⟨Z, i, hi, hiG⟩ := exists_isClosedImmersion_exists_map_app_eq_iff (X := X ⊗ Y) hF
      ((perfectPointsFunctor p R).map (fst X Y) ≫ a) ((perfectPointsFunctor p R).map (snd X Y) ≫ b)
  refine ⟨Z, i ≫ fst X Y, i ≫ snd X Y, ?_, .of_forall_isPullback_app fun A ↦ ?_⟩
  · rwa [← Over.lift_left, lift_comp_fst_snd]
  have hPA := (hP.map (perfectPointsFunctor p R)).app A
  have := Over.mono_of_mono_left i
  rw [Functor.map_comp, Functor.map_comp]
  refine (Types.isPullback_iff ..).2
    ⟨ConcreteCategory.hom_ext _ _ fun z ↦ (hiG _).1 ⟨z, rfl⟩, fun z z' h ↦ ?_, fun x y h ↦ ?_⟩
  · exact (mono_iff_injective (((perfectPointsFunctor p R).map i).app A)).1 inferInstance
      (Types.ext_of_isPullback hPA h.1 h.2)
  · obtain ⟨w, hx, hy⟩ := Types.exists_of_isPullback hPA x y (Over.mkIdTerminal.hom_ext _ _)
    obtain ⟨z, hz⟩ := (hiG w).2 <| (congrArg (a.app A) hx).trans <|
      h.trans (congrArg (b.app A) hy).symm
    exact ⟨z, (congrArg _ hz).trans hx, (congrArg _ hz).trans hy⟩

/-- **Points over perfect fields.** Let `K` be a perfect field and `q` a morphism from `Spec K` to a
scheme `Y` over `R` with `p = 0` in all residue fields. Then `K` is a perfect `R`-algebra of
characteristic `p` for some algebra structure, and `q` is a point of `Y` over this algebra. -/
theorem exists_perfectPoint_left_eq {Y : Over (Spec (CommRingCat.of R))}
    (hY : ∀ t : Y.left, (p : Y.left.residueField t) = 0) {K : Type u} [Field K] [PerfectField K]
    (q : Spec (.of K) ⟶ Y.left) :
    ∃ (_ : Algebra R K) (hK : isPerfectFpAlgebra p (of R K))
      (a : ((perfectPointsFunctor p R).obj Y).obj ⟨of R K, hK⟩), Over.Hom.left a = q := by
  -- The field `K` contains the residue field of the image of `q`, so `p = 0` in `K`.
  have hp : (p : K) = 0 := by
    let φ := (Scheme.SpecToEquivOfField K Y.left q).2
    exact (map_natCast φ.hom p).symm.trans ((congrArg _ (hY _)).trans (map_zero _))
  have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
  let := (Spec.preimage (q ≫ Y.hom)).hom.toAlgebra
  have hq : Spec.map (CommRingCat.ofHom (algebraMap R K)) = q ≫ Y.hom := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]
  -- By definition (`algSpec_obj_hom`) the left side of `hq` is the structure morphism of `Spec K`
  -- as an object over `Spec R`. A rewrite with this lemma does not unify the algebra structures.
  exact ⟨inferInstance, isPerfectFpAlgebra_iff.2 ⟨PerfectField.toPerfectRing p, hp⟩,
    Over.homMk q hq.symm, rfl⟩

/-- **Surjectivity on geometric points.** Let `f` be the base change of a map `π : E ⟶ F` of
functors along a map from the points of a scheme `Y` to `F`. If `π` is surjective on the points over
algebraically closed fields of characteristic `p`, and `p = 0` in all residue fields of `Y`, then
`f` is surjective. -/
theorem surjective_left_of_isPullback {Y : Over (Spec (CommRingCat.of R))}
    (hY : ∀ t : Y.left, (p : Y.left.residueField t) = 0)
    {E : PerfectFpAlgCat.{u} p R ⥤ Type u} {π : E ⟶ F} {f : X ⟶ Y}
    {x : (perfectPointsFunctor p R).obj X ⟶ E} {y : (perfectPointsFunctor p R).obj Y ⟶ F}
    (h : IsPullback x ((perfectPointsFunctor p R).map f) π y)
    (hπ : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K]
      (hK : isPerfectFpAlgebra p (of R K)), Function.Surjective (π.app ⟨of R K, hK⟩)) :
    Surjective f.left := by
  refine f.left.surjective_of_geometricPoint_lifts fun K _ _ q ↦ ?_
  obtain ⟨_, hK, a, rfl⟩ := exists_perfectPoint_left_eq hY q
  obtain ⟨e, he⟩ := hπ K hK (y.app _ a)
  obtain ⟨z, -, hz⟩ := Types.exists_of_isPullback (h.app _) e a he
  exact ⟨Over.Hom.left z, (perfectPointsFunctor_map_app_apply_left f z).symm.trans
    congr(Over.Hom.left $hz)⟩

end TauCeti.CommAlgCat

namespace CategoryTheory.Over.Hom

open TauCeti.CommAlgCat

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

/-- A morphism of perfect schemes over `R` which is bijective on points over perfect algebras is an
isomorphism. -/
theorem isIso_of_isIso_perfectPointsFunctor_map {X Y : Over (Spec (CommRingCat.of R))}
    [Scheme.IsPerfect X.left p] [Scheme.IsPerfect Y.left p] (f : X ⟶ Y)
    [IsIso ((perfectPointsFunctor p R).map f)] : IsIso f := by
  obtain ⟨g, hg⟩ := (bijective_perfectPointsFunctor_map p Y X).2
    (inv ((perfectPointsFunctor p R).map f))
  replace hg : (perfectPointsFunctor p R).map g = _ := hg
  refine ⟨g, (bijective_perfectPointsFunctor_map p X X).1 ?_,
    (bijective_perfectPointsFunctor_map p Y Y).1 ?_⟩ <;> beta_reduce
  · rw [Functor.map_comp, hg, IsIso.hom_inv_id, Functor.map_id]
  · rw [Functor.map_comp, hg, IsIso.inv_hom_id, Functor.map_id]

/-- **Isomorphisms on points over perfect algebras.** A morphism `X ⟶ Y` of schemes over `R` with
`p = 0` on `Y`, and hence on `X`, is bijective on points over perfect algebras exactly when its
perfection is an isomorphism. -/
theorem isIso_perfectPointsFunctor_map_iff {X Y : Over (Spec (CommRingCat.of R))} (f : X ⟶ Y)
    (hY : (p : Γ(Y.left, ⊤)) = 0) :
    IsIso ((perfectPointsFunctor p R).map f) ↔
      IsIso (f.left.perfection p (Scheme.natCast_eq_zero_of_hom f.left hY) hY) := by
  have hX := Scheme.natCast_eq_zero_of_hom f.left hY
  let πX : Over.mk (X.left.fromPerfection p hX ≫ X.hom) ⟶ X :=
    Over.homMk (X.left.fromPerfection p hX) rfl
  let πY : Over.mk (Y.left.fromPerfection p hY ≫ Y.hom) ⟶ Y :=
    Over.homMk (Y.left.fromPerfection p hY) rfl
  let g : Over.mk (X.left.fromPerfection p hX ≫ X.hom) ⟶
      Over.mk (Y.left.fromPerfection p hY ≫ Y.hom) :=
    Over.homMk (f.left.perfection p hX hY) <| (f.left.perfection_fromPerfection_assoc ..).trans
      (congrArg _ (Over.w f))
  have hg : g ≫ πY = πX ≫ f := Over.OverMorphism.ext (f.left.perfection_fromPerfection ..)
  have := isIso_perfectPointsFunctor_map_fromPerfection p X hX
  have := isIso_perfectPointsFunctor_map_fromPerfection p Y hY
  have h : IsIso ((perfectPointsFunctor p R).map f) ↔ IsIso ((perfectPointsFunctor p R).map g) := by
    rw [← isIso_comp_left_iff ((perfectPointsFunctor p R).map πX), ← Functor.map_comp, ← hg,
      Functor.map_comp, isIso_comp_right_iff]
  have hgl : (Over.forget _).map g = f.left.perfection p hX hY := Over.homMk_left ..
  rw [h, ← hgl]
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have : Scheme.IsPerfect (Over.mk (X.left.fromPerfection p hX ≫ X.hom)).left p :=
      X.left.isPerfect_perfection p hX
    have : Scheme.IsPerfect (Over.mk (Y.left.fromPerfection p hY ≫ Y.hom)).left p :=
      Y.left.isPerfect_perfection p hY
    have := isIso_of_isIso_perfectPointsFunctor_map (p := p) g
    infer_instance
  · have : IsIso g := isIso_of_reflects_iso g (Over.forget _)
    infer_instance

/-- **Universally closed morphisms are detected on points.** Let `f : X ⟶ Y` and `f' : X' ⟶ Y` be
morphisms of schemes over `R` with `p = 0` in all residue fields of `Y`. If `X` and `X'` have the
same points over perfect algebras, compatibly with the maps to the points of `Y`, and `f'` is
universally closed, then so is `f`. -/
theorem universallyClosed_left_of_perfectPointsFunctor_iso {X X' Y : Over (Spec (CommRingCat.of R))}
    {f : X ⟶ Y} {f' : X' ⟶ Y} (hY : ∀ t : Y.left, (p : Y.left.residueField t) = 0)
    (e : (perfectPointsFunctor p R).obj X ≅ (perfectPointsFunctor p R).obj X')
    (he : e.hom ≫ (perfectPointsFunctor p R).map f' = (perfectPointsFunctor p R).map f)
    [UniversallyClosed f'.left] : UniversallyClosed f.left := by
  obtain ⟨P, π, _, hπ, _⟩ := exists_isPerfect_isIso_perfectPointsFunctor_map p X
  obtain ⟨P', π', _, hπ', _⟩ := exists_isPerfect_isIso_perfectPointsFunctor_map p X'
  -- The perfect schemes `P` and `P'` are isomorphic over `Y`.
  obtain ⟨g, hg⟩ := (bijective_perfectPointsFunctor_map p P P').2
    ((perfectPointsFunctor p R).map π ≫ e.hom ≫ inv ((perfectPointsFunctor p R).map π'))
  replace hg : (perfectPointsFunctor p R).map g = _ := hg
  have : IsIso ((perfectPointsFunctor p R).map g) := by
    rw [hg]
    infer_instance
  have := isIso_of_isIso_perfectPointsFunctor_map (p := p) g
  have hgf : g ≫ π' ≫ f' = π ≫ f := (bijective_perfectPointsFunctor_map p P Y).1 <| by
    beta_reduce
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, hg, Category.assoc, Category.assoc,
      IsIso.inv_hom_id_assoc, he]
  have h := congrArg (fun φ ↦ φ.left) hgf
  simp only [Over.comp_left] at h
  have : UniversallyClosed (π.left ≫ f.left) := h ▸ inferInstance
  -- The points of `X` over algebraically closed fields lift to `P`.
  have hX (t : X.left) : (p : X.left.residueField t) = 0 :=
    not_ne_iff.1 fun ht ↦ f.left.natCast_residueField_ne_zero_iff.1 ht (hY _)
  have : Surjective π.left := surjective_left_of_isPullback hX (.id_horiz _)
    fun _ _ _ _ _ ↦ (ConcreteCategory.bijective_of_isIso _).2
  exact .of_comp_surjective π.left f.left

end CategoryTheory.Over.Hom
