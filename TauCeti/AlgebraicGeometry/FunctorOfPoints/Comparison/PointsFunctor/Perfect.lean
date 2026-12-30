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
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.OpenSubfunctor
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Sheaf
import TauCeti.AlgebraicGeometry.Scheme.Characteristic
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum

/-!
# The points of a perfect scheme over perfect algebras

Let `p` be a prime and `R` a commutative ring. A scheme `X` over `R` has a functor of points on the
perfect `R`-algebras of characteristic `p`. It is a Zariski sheaf, and if `p = 0` on `X` it does not
change when `X` is replaced by its perfection.

If `X` itself is perfect, the ring of functions on an open `U` of `X` is an object of the category
of perfect `R`-algebras, and if `U` is affine, its inclusion is a point of `X` with values in this
ring. These points are open charts which cover the functor of points of `X`. They are compatible
with restriction to smaller affine opens, so any morphism from the functor of points of `X` to
another functor `F` gives compatible elements of `F(Γ(X, U))`, the images of these points.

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
* `TauCeti.CommAlgCat.exists_isPerfect_isIso_perfectPointsFunctor_map`: every scheme over `R`
  receives a morphism from a perfect scheme which is bijective on points over perfect algebras.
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
/-- A morphism of schemes over `R` acts on points by postcomposition. -/
theorem perfectPointsFunctor_map_app_apply_left {X Y : Over (Spec (CommRingCat.of R))} (f : X ⟶ Y)
    {A : PerfectFpAlgCat.{u} p R} (y : ((perfectPointsFunctor p R).obj X).obj A) :
    Over.Hom.left (((perfectPointsFunctor p R).map f).app A y) = Over.Hom.left y ≫ f.left :=
  -- By definition `f` acts by composition of morphisms over `Spec R`.
  Over.comp_left ..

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

variable (hX : (p : Γ(X.left, ⊤)) = 0)

/-- The perfection of a scheme on which `p = 0` has the same points over perfect algebras. -/
theorem isIso_perfectPointsFunctor_map_fromPerfection :
    IsIso ((perfectPointsFunctor p R).map (Over.homMk (X.left.fromPerfection p hX) rfl :
      Over.mk (X.left.fromPerfection p hX ≫ X.hom) ⟶ X)) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun A ↦ (isIso_iff_bijective _).2 ?_
  have : Scheme.IsPerfect (Spec (.of A.obj)) p :=
    (Scheme.isPerfect_Spec_iff _).2 (isPerfectFpAlgebra_iff.1 A.property).symm
  have h := Scheme.bijective_comp_fromPerfection (T := Spec (.of A.obj)) (hX := hX)
  refine ⟨fun a b hab ↦ Over.OverMorphism.ext <| h.1 <|
    (perfectPointsFunctor_map_app_apply_left _ a).symm.trans <|
      congr(Over.Hom.left $hab).trans (perfectPointsFunctor_map_app_apply_left _ b), fun g ↦ ?_⟩
  obtain ⟨f, hf⟩ := h.2 (Over.Hom.left g)
  exact ⟨Over.homMk f ((Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ X.hom) hf).trans (Over.w g)),
      Over.OverMorphism.ext ((perfectPointsFunctor_map_app_apply_left _ _).trans hf)⟩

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
over `R`, in which `p` need not vanish, there are a perfect scheme `T` over `R` and a morphism
`T ⟶ X` over `R` which is bijective on points over perfect `R`-algebras of characteristic `p`. -/
theorem exists_isPerfect_isIso_perfectPointsFunctor_map :
    ∃ (T : Over (Spec (CommRingCat.of R))) (f : T ⟶ X), Scheme.IsPerfect T.left p ∧
      IsIso ((perfectPointsFunctor p R).map f) := by
  let I : Ideal R := Ideal.span {(p : R)}
  let q : R →+* R ⧸ I := Ideal.Quotient.mk I
  let i : Spec (.of (R ⧸ I)) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom q)
  have : IsClosedImmersion i := .spec_of_surjective _ Ideal.Quotient.mk_surjective
  let Y : Over (Spec (.of R)) := Over.mk (Limits.pullback.fst X.hom i ≫ X.hom)
  let j : Y ⟶ X := Over.homMk (Limits.pullback.fst X.hom i) rfl
  have hI : (p : R ⧸ I) = 0 :=
    (map_natCast q p).symm.trans <|
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have hY : (p : Γ(Y.left, ⊤)) = 0 :=
    Scheme.natCast_eq_zero_of_hom (Limits.pullback.snd X.hom i)
      (((TauCeti.AlgebraicGeometry.SchemeCharP.spec_iff_natCast_eq_zero (.of (R ⧸ I))).2
        hI).natCast_eq_zero ⊤)
  have hj : IsIso ((perfectPointsFunctor p R).map j) := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun A ↦ (isIso_iff_bijective _).2
      ⟨fun a b hab ↦ Over.OverMorphism.ext ?_, fun g ↦ ?_⟩
    · exact (cancel_mono (Limits.pullback.fst X.hom i)).1 <|
        (perfectPointsFunctor_map_app_apply_left j a).symm.trans <|
          congr(Over.Hom.left $hab).trans (perfectPointsFunctor_map_app_apply_left j b)
    · -- As `p = 0` in `A`, the structure map of `Spec A` factors through `Spec (R ⧸ p)`.
      let φ : R ⧸ I →+* A.obj := Ideal.Quotient.lift I (algebraMap R A.obj) fun a ha ↦ by
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
        rw [map_mul, map_natCast, A.property.natCast_eq_zero, mul_zero]
      have hφ : Over.Hom.left g ≫ X.hom = Spec.map (CommRingCat.ofHom φ) ≫ i := by
        refine (Over.w g).trans (Eq.trans ?_ (Spec.map_comp _ _))
        exact congrArg (fun ψ ↦ Spec.map (CommRingCat.ofHom ψ))
          (Ideal.Quotient.lift_comp_mk _ _ _).symm
      refine ⟨Over.homMk (Limits.pullback.lift (Over.Hom.left g) _ hφ) ?_,
        Over.OverMorphism.ext ((perfectPointsFunctor_map_app_apply_left j _).trans
          (Limits.pullback.lift_fst _ _ hφ))⟩
      exact (Limits.pullback.lift_fst_assoc _ _ hφ _).trans (Over.w g)
  have := isIso_perfectPointsFunctor_map_fromPerfection p Y hY
  refine ⟨Over.mk (Y.left.fromPerfection p hY ≫ Y.hom),
    Over.homMk (Y.left.fromPerfection p hY) rfl ≫ j, Y.left.isPerfect_perfection p hY, ?_⟩
  rw [Functor.map_comp]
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
  (X.map_fromSpecOver_left hU _).trans <|
    congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec)
      (RingHom.ext (perfectStructureMap_hom_hom_apply T))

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
