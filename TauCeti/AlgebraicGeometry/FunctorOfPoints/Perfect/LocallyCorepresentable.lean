/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.LocallyRepresentable.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Points
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Site
import TauCeti.Algebra.Category.CommAlgCat.BaseChange
import TauCeti.AlgebraicGeometry.FunctorOfPoints.LocallyRepresentable.Subfunctor
import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Covering
import TauCeti.CategoryTheory.Subfunctor.Representable

/-!
# Perfect schemes as functors of points

Let `p` be a prime and `R` a commutative ring. A perfect scheme over `R` of characteristic `p` is
determined by its points over perfect `R`-algebras. This file describes the functors on perfect
`R`-algebras which arise in this way, without constructing the scheme: `F` is *locally
corepresentable* when it is a Zariski sheaf which has a family of open charts, that is, open
subfunctors of the form `Hom(E, -)`, containing every point of `F` over a perfect field.

Openness is the usual functorial condition: for every point `y ∈ F(A)` there is an ideal `I` of `A`
such that a map out of `A` carries `y` into the chart exactly when it sends `I` to the unit ideal.

A scheme over a ring `R₀`, given by its functor of points, restricts along any ring map `R₀ → R` to
a locally corepresentable functor on perfect `R`-algebras. The charts used in the proof are the
perfections of the base changes to `R` of the affine charts of the scheme.

## Main definitions

* `TauCeti.FunctorOfPoints.Perfect.IsOpenChart x`: the point `x ∈ F(E)` identifies `Hom(E, -)` with
  an open subfunctor of `F`.
* `TauCeti.FunctorOfPoints.Perfect.IsLocallyCorepresentable F`: `F` is a perfect scheme, in the
  sense above.

## Main results

* `TauCeti.FunctorOfPoints.Perfect.IsOpenChart.sieve_mem_perfectZariskiTopology`: a point whose
  images over perfect fields lie in open charts lies in these charts Zariski-locally. In particular
  charts which contain every point over a perfect field cover `F` Zariski-locally.
* `TauCeti.FunctorOfPoints.Perfect.IsOpenChart.hom_ext`: maps from `F` to a Zariski separated
  presheaf are determined on such a family of charts.
* `TauCeti.FunctorOfPoints.Perfect.IsOpenChart.isFieldwiseEmbedding`: open charts are fieldwise
  embeddings.
* `TauCeti.FunctorOfPoints.Perfect.isLocallyCorepresentable_of_isCorepresentable`: corepresentable
  functors are locally corepresentable.
* `TauCeti.FunctorOfPoints.IsLocallyRepresentable.isLocallyCorepresentable_perfect`: schemes
  restrict to perfect schemes.
* `TauCeti.FunctorOfPoints.Perfect.IsLocallyCorepresentable.of_nonempty_iff_map_eq_top`: open
  subschemes of `Spec R` give locally corepresentable functors.

## References

* M. Demazure, P. Gabriel, *Groupes algébriques I*, I.1.3.
* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017).
-/

public section

open CategoryTheory Opposite CommAlgCat TauCeti.CommAlgCat

universe u

namespace TauCeti.FunctorOfPoints.Perfect

variable {p : ℕ} {R : Type u} [CommRing R]

/-! ### Open charts -/

variable {F : PerfectFpAlgCat.{u} p R ⥤ Type u}

/-- A point `x ∈ F(E)` over a perfect algebra `E` is an *open chart* of `F` when the map
`Hom(E, -) → F` it induces is injective and is an open subfunctor: for every point `y ∈ F(A)` there
is an ideal `I` of `A` such that a map `φ : A ⟶ B` carries `y` into the chart exactly when `φ` sends
`I` to the unit ideal. -/
structure IsOpenChart {E : PerfectFpAlgCat.{u} p R} (x : F.obj E) : Prop where
  injective {A : PerfectFpAlgCat.{u} p R} {φ ψ : E ⟶ A} (h : F.map φ x = F.map ψ x) : φ = ψ
  exists_ideal {A : PerfectFpAlgCat.{u} p R} (y : F.obj A) : ∃ I : Ideal A.obj,
    ∀ {B : PerfectFpAlgCat.{u} p R} (φ : A ⟶ B),
      (∃ ψ : E ⟶ B, F.map ψ x = F.map φ y) ↔ I.map (φ.hom.hom : A.obj →+* B.obj) = ⊤

/-- An open chart `Hom(E, -) → F` is a fieldwise embedding: whether a point of `F` over a perfect
field lies in the chart can be tested over any perfect extension field. -/
theorem IsOpenChart.isFieldwiseEmbedding {E : PerfectFpAlgCat.{u} p R} {x : F.obj E}
    (hx : IsOpenChart x) : IsFieldwiseEmbedding (coyonedaEquiv.symm x) := by
  refine .of_exists_ideal (fun K _ φ ψ h ↦ hx.injective ?_) fun y ↦ ?_
  · rwa [coyonedaEquiv_symm_app_apply, coyonedaEquiv_symm_app_apply] at h
  · obtain ⟨I, hI⟩ := hx.exists_ideal y
    refine ⟨⊥, I, fun φ ↦ ?_⟩
    rw [Set.mem_range, ← hI φ, and_iff_right bot_le]
    exact exists_congr fun ψ ↦ by rw [coyonedaEquiv_symm_app_apply]

/-- The universal point of a corepresentable subfunctor `V` of `F` is an open chart of `F` when `V`
is open. -/
theorem IsOpenChart.of_corepresentableBy {V : Subfunctor F} {E : PerfectFpAlgCat.{u} p R}
    (h : V.toFunctor.CorepresentableBy E)
    (hV : ∀ {A : PerfectFpAlgCat.{u} p R} (y : F.obj A), ∃ I : Ideal A.obj,
      ∀ {B : PerfectFpAlgCat.{u} p R} (φ : A ⟶ B),
        F.map φ y ∈ V.obj B ↔ I.map (φ.hom.hom : A.obj →+* B.obj) = ⊤) :
    IsOpenChart (h.homEquiv (𝟙 E)).val where
  injective H := h.homEquiv.injective <| (h.homEquiv_eq _).trans <|
    (Subtype.ext H).trans (h.homEquiv_eq _).symm
  exists_ideal y := (hV y).imp fun _ hI _ φ ↦ h.exists_map_homEquiv_eq_iff_mem.trans (hI φ)

/-- An open chart remains one under an isomorphism of functors. -/
theorem IsOpenChart.map_iso {G : PerfectFpAlgCat.{u} p R ⥤ Type u} (e : F ≅ G)
    {E : PerfectFpAlgCat.{u} p R} {x : F.obj E} (hx : IsOpenChart x) :
    IsOpenChart (e.hom.app E x) where
  injective {A φ ψ} h := hx.injective <| (e.app A).toEquiv.injective <|
    (NatTrans.naturality_apply e.hom φ x).trans
      (h.trans (NatTrans.naturality_apply e.hom ψ x).symm)
  exists_ideal {A} y := by
    obtain ⟨I, hI⟩ := hx.exists_ideal (e.inv.app A y)
    refine ⟨I, fun {B} φ ↦ (exists_congr fun ψ ↦ ?_).trans (hI φ)⟩
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    exact (e.app B).toEquiv.eq_symm_apply.symm

variable (F) in
/-- **Perfect schemes as functors of points.** A functor on perfect `R`-algebras of characteristic
`p` is *locally corepresentable* when it is a sheaf for the Zariski topology and has a family of
open charts through which every point over a perfect field factors. -/
structure IsLocallyCorepresentable : Prop where
  isSheaf : Presieve.IsSheaf (perfectZariskiTopology p R) (unopUnop _ ⋙ F)
  exists_cover : ∃ (ι : Type u) (E : ι → PerfectFpAlgCat.{u} p R) (x : ∀ i, F.obj (E i)),
    (∀ i, IsOpenChart (x i)) ∧ ∀ (K : PerfectFpAlgCat.{u} p R), IsField K.obj → ∀ y : F.obj K,
      ∃ (i : ι) (φ : E i ⟶ K), F.map φ (x i) = y

/-- Local corepresentability is invariant under isomorphism of functors. -/
theorem IsLocallyCorepresentable.of_iso {G : PerfectFpAlgCat.{u} p R ⥤ Type u} (e : F ≅ G)
    (hF : IsLocallyCorepresentable F) : IsLocallyCorepresentable G where
  isSheaf := Presieve.isSheaf_iso _ (Functor.isoWhiskerLeft _ e) hF.isSheaf
  exists_cover := by
    obtain ⟨ι, E, x, hx, hcov⟩ := hF.exists_cover
    refine ⟨ι, E, fun i ↦ e.hom.app _ (x i), fun i ↦ (hx i).map_iso e, fun K hK y ↦ ?_⟩
    obtain ⟨i, φ, hφ⟩ := hcov K hK (e.inv.app K y)
    exact ⟨i, φ, (NatTrans.naturality_apply e.hom φ (x i)).symm.trans
      ((congrArg _ hφ).trans ((e.app K).toEquiv.apply_symm_apply y))⟩

variable [Fact p.Prime]

/-- If the images of a point `y ∈ F(A)` over the perfect fields under `A` factor through some of a
family of open charts, then `y` lies in some chart of the family after passing to a Zariski covering
of `A`. In particular, open charts through which every point over a perfect field factors cover `F`
Zariski-locally. -/
theorem IsOpenChart.sieve_mem_perfectZariskiTopology {ι : Type*} {E : ι → PerfectFpAlgCat.{u} p R}
    {x : ∀ i, F.obj (E i)} (hx : ∀ i, IsOpenChart (x i)) {A : PerfectFpAlgCat.{u} p R}
    (y : F.obj A)
    (hy : ∀ (K : PerfectFpAlgCat.{u} p R), IsField K.obj → ∀ φ : A ⟶ K,
      ∃ (i : ι) (ψ : E i ⟶ K), F.map ψ (x i) = F.map φ y)
    {S : Sieve (op A)}
    (hS : ∀ ⦃B : PerfectFpAlgCat.{u} p R⦄ (φ : A ⟶ B) (i : ι) (ψ : E i ⟶ B),
      F.map ψ (x i) = F.map φ y → S φ.op) : S ∈ perfectZariskiTopology p R (op A) := by
  refine mem_perfectZariskiTopology_iff.2 fun m _ ↦ ?_
  obtain ⟨i, ψ, hψ⟩ := hy _ (A.isField_residueField m) (A.toResidueField m)
  obtain ⟨I, hI⟩ := (hx i).exists_ideal y
  have hIm := PerfectFpAlgCat.map_toResidueField_eq_top_iff.1 ((hI _).1 ⟨ψ, hψ⟩)
  obtain ⟨a, haI, ham⟩ := Set.not_subset.1 hIm
  refine ⟨a, ham, fun B φ hφ ↦ ?_⟩
  obtain ⟨χ, hχ⟩ := (hI φ).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ haI) hφ)
  exact hS φ i χ hχ

/-- **Maps are determined on open charts.** Let `x i` be open charts of `F` through which every
point over a perfect field factors. Two maps from `F` to a Zariski separated presheaf `G` agree if
they agree at the points `x i`. -/
theorem IsOpenChart.hom_ext {ι : Type*} {E : ι → PerfectFpAlgCat.{u} p R} {x : ∀ i, F.obj (E i)}
    (hx : ∀ i, IsOpenChart (x i))
    (hcov : ∀ (K : PerfectFpAlgCat.{u} p R), IsField K.obj → ∀ y : F.obj K,
      ∃ (i : ι) (φ : E i ⟶ K), F.map φ (x i) = y)
    {G : PerfectFpAlgCat.{u} p R ⥤ Type u}
    (hG : Presieve.IsSeparated (perfectZariskiTopology p R) (unopUnop _ ⋙ G)) {η θ : F ⟶ G}
    (h : ∀ i, η.app (E i) (x i) = θ.app (E i) (x i)) : η = θ := by
  refine NatTrans.ext <| funext fun A ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_
  -- Both images of `y` agree wherever `y` factors through a chart, and this is a covering of `A`.
  refine (hG (Presheaf.equalizerSieve (F := unopUnop _ ⋙ G) (X := .op (.op A)) (η.app A y)
    (θ.app A y)) (sieve_mem_perfectZariskiTopology hx y (fun K hK φ ↦ hcov K hK _)
      fun B φ i ψ hψ ↦ ?_)).ext fun _ _ h ↦ h
  have key (ζ : F ⟶ G) : G.map φ (ζ.app A y) = G.map ψ (ζ.app _ (x i)) :=
    (NatTrans.naturality_apply ζ _ _).symm.trans <|
      (congrArg _ hψ.symm).trans (NatTrans.naturality_apply ζ _ _)
  exact (key η).trans <| (congrArg _ (h i)).trans (key θ).symm

/-! ### Restriction of schemes to perfect algebras -/

section Restrict

variable {R₀ : Type u} [CommRing R₀] {G : CommAlgCat.{u} R₀ ⥤ Type u}

variable (p) in
/-- **Schemes restrict to perfect schemes.** Let `G` be a locally representable functor on
`R₀`-algebras, that is, an `R₀`-scheme seen as a functor of points, and let `f : R₀ → R` be a ring
map. Then the restriction of `G` to the perfect `R`-algebras of characteristic `p` is locally
corepresentable. -/
theorem _root_.TauCeti.FunctorOfPoints.IsLocallyRepresentable.isLocallyCorepresentable_perfect
    (hG : IsLocallyRepresentable (unopUnop _ ⋙ G)) (f : R₀ →+* R) :
    IsLocallyCorepresentable
      ((isPerfectFpAlgebra.{u} (R := R) p).ι ⋙ restrictScalars f ⋙ G) where
  isSheaf :=
    Functor.op_comp_isSheaf_of_isSheaf_type
      ((isPerfectFpAlgebra.{u} (R := R) p).ι ⋙ restrictScalars f).op _
      ((isSheaf_iff_isSheaf_of_type _ _).1 hG.isSheaf)
  exists_cover := by
    -- The charts are the perfections of the base changes to `R` of the charts of `G`.
    obtain ⟨ι, U, hopen, hrep, hcov⟩ := hG.exists_cover
    let := f.toAlgebra
    let adj := (extendRestrictScalarsAdj.{u, u, u} R₀ R).comp (perfectionAdjunction.{u} p R)
    let P := (isPerfectFpAlgebra.{u} (R := R) p).ι ⋙ restrictScalars f
    -- `Hom(X, P -)` is the restriction along `P` of the functor represented by `X`.
    let r (i : ι) :=
      ((adj.corepresentableBy (U i).toFunctor.reprX.unop).ofIso <|
        Functor.isoWhiskerLeft P <| (Coyoneda.opIso.app (U i).toFunctor.reprX).symm ≪≫
          Functor.isoWhiskerLeft (opOp _) (U i).toFunctor.reprW).ofIso
        ((U i).whiskerLeftToFunctorIso (P ⋙ opOp _))
    refine ⟨ι, _, fun i ↦ ((r i).homEquiv (𝟙 _)).val,
      fun i ↦ .of_corepresentableBy (r i) fun y ↦ ?_, fun K hK y ↦ ?_⟩
    · obtain ⟨I, hI⟩ := (isOpenSubfunctor_iff _).1 (hopen i) (P.obj _) y
      exact ⟨I, fun φ ↦ ((U i).mem_whiskerLeft_obj_iff _ _).trans (hI _ (P.map φ))⟩
    · let := hK.toField
      have : IsLocalRing (P.obj K) := inferInstanceAs (IsLocalRing K.obj)
      obtain ⟨i, hi⟩ := hcov.exists_mem_of_isLocalRing (A := P.obj K) y
      exact ⟨i, (r i).exists_map_homEquiv_eq_iff_mem.2 (((U i).mem_whiskerLeft_obj_iff _ _).2 hi)⟩

end Restrict

/-- **Affine perfect schemes.** A functor corepresented by a perfect algebra is locally
corepresentable. -/
theorem isLocallyCorepresentable_of_isCorepresentable (F : PerfectFpAlgCat.{u} p R ⥤ Type u)
    [F.IsCorepresentable] : IsLocallyCorepresentable F := by
  let hι := ObjectProperty.fullyFaithfulι (isPerfectFpAlgebra.{u} (R := R) p)
  let E := F.coreprX
  let G : CommAlgCat.{u} R ⥤ Type u := opOp _ ⋙ yoneda.obj (op E.obj)
  -- `F` is the restriction to perfect algebras of the functor `G` corepresented by `E`.
  let e : ObjectProperty.ι _ ⋙ coyoneda.obj (op E.obj) ≅ coyoneda.obj (op E) :=
    Functor.isoWhiskerLeft _ (uliftCoyonedaIsoCoyoneda.symm.app (op E.obj)) ≪≫
      hι.homNatIso' E ≪≫ uliftCoyonedaIsoCoyoneda.app (op E)
  let e' : restrictScalars (RingHom.id R) ⋙ G ≅ coyoneda.obj (op E.obj) :=
    Functor.isoWhiskerRight (RingHom.commAlgCatRestrictScalarsId _ rfl) G ≪≫ G.leftUnitor ≪≫
      Coyoneda.opIso.app (op E.obj)
  exact ((isLocallyRepresentable_of_isRepresentable (yoneda.obj (op E.obj)))
    |>.isLocallyCorepresentable_perfect p (G := G) (RingHom.id R)).of_iso
      (Functor.isoWhiskerLeft _ e' ≪≫ e ≪≫ F.coreprW)

/-- **Open subschemes of the base.** If `F(A)` has at most one point for every `A`, and has one
exactly when the ideal `I` of `R` generates the unit ideal of `A`, then `F` is the restriction to
perfect algebras of the open subscheme `D(I)` of `Spec R`, so it is locally corepresentable. -/
theorem IsLocallyCorepresentable.of_nonempty_iff_map_eq_top (I : Ideal R)
    (h : ∀ A : PerfectFpAlgCat.{u} p R, Subsingleton (F.obj A))
    (hI : ∀ A : PerfectFpAlgCat.{u} p R,
      Nonempty (F.obj A) ↔ I.map (algebraMap R A.obj) = ⊤) :
    IsLocallyCorepresentable F := by
  let U := (openSubfunctor (.of R R) I).toFunctor
  let P := (isPerfectFpAlgebra.{u} (R := R) p).ι ⋙ restrictScalars (RingHom.id R)
  have hU (A : PerfectFpAlgCat.{u} p R) : Subsingleton (U.obj (op (op (P.obj A)))) :=
    ⟨fun φ ψ ↦ Subtype.ext <| Quiver.Hom.unop_inj <| CommAlgCat.hom_ext <| Subsingleton.elim _ _⟩
  have hU' (A : PerfectFpAlgCat.{u} p R) :
      Nonempty (U.obj (op (op (P.obj A)))) ↔ Nonempty (F.obj A) := by
    refine .trans ?_ (hI A).symm
    have hmap (φ : CommAlgCat.of R R ⟶ P.obj A) : (φ.hom : R →+* P.obj A) = algebraMap R A.obj :=
      φ.hom.comp_algebraMap
    refine ⟨fun ⟨φ⟩ ↦ hmap φ.val.unop ▸ (mem_openSubfunctor_iff _).1 φ.property,
      fun h ↦ ⟨(ofHom (Algebra.ofId R _)).op, ?_⟩⟩
    exact (mem_openSubfunctor_iff _).2 ((congrArg I.map (hmap _)).trans h)
  exact ((isLocallyRepresentable_openSubfunctor (.of R R) I).isLocallyCorepresentable_perfect p
    (G := opOp _ ⋙ U) (RingHom.id R)).of_iso <| NatIso.ofComponents
      (fun A ↦ (equivOfSubsingletonOfSubsingleton
        (fun x ↦ ((hU' A).1 ⟨x⟩).some) fun y ↦ ((hU' A).2 ⟨y⟩).some).toIso)
        fun _ ↦ by ext; exact Subsingleton.elim _ _

end TauCeti.FunctorOfPoints.Perfect
