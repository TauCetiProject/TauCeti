/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.LocallyRepresentable.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Site
import TauCeti.Algebra.Category.CommAlgCat.BaseChange
import TauCeti.AlgebraicGeometry.FunctorOfPoints.LocallyRepresentable.Subfunctor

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
a locally corepresentable functor on perfect `R`-algebras. Its charts are the perfections of the
base changes to `R` of the affine charts of the scheme.

## Main definitions

* `TauCeti.FunctorOfPoints.Perfect.IsOpenChart x`: the point `x ∈ F(E)` identifies `Hom(E, -)` with
  an open subfunctor of `F`.
* `TauCeti.FunctorOfPoints.Perfect.IsLocallyCorepresentable F`: `F` is a perfect scheme, in the
  sense above.

## Main results

* `TauCeti.FunctorOfPoints.Perfect.IsOpenChart.sieve_mem_perfectZariskiTopology`: charts which
  contain every point over a perfect field cover `F` Zariski-locally.
* `TauCeti.FunctorOfPoints.IsLocallyRepresentable.isLocallyCorepresentable_perfect`: schemes
  restrict to perfect schemes.
* `TauCeti.FunctorOfPoints.Perfect.IsLocallyCorepresentable.of_subsingleton`: open subschemes of
  `Spec R` give locally corepresentable functors.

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

/-- The points of a corepresentable open subfunctor `V` of `F` are the points which factor through
the universal point of `V`. -/
theorem exists_map_homEquiv_eq_iff_mem {V : Subfunctor F} {E : PerfectFpAlgCat.{u} p R}
    (h : V.toFunctor.CorepresentableBy E) {A : PerfectFpAlgCat.{u} p R} {y : F.obj A} :
    (∃ φ : E ⟶ A, F.map φ (h.homEquiv (𝟙 E)).val = y) ↔ y ∈ V.obj A := by
  have key (φ : E ⟶ A) : F.map φ (h.homEquiv (𝟙 E)).val = (h.homEquiv φ).val :=
    congrArg Subtype.val (h.homEquiv_eq φ).symm
  simp only [key]
  exact ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ (h.homEquiv φ).property,
    fun hy ↦ ⟨h.homEquiv.symm ⟨y, hy⟩, congrArg Subtype.val (h.homEquiv.apply_symm_apply _)⟩⟩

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
  exists_ideal y := (hV y).imp fun _ hI _ φ ↦ (exists_map_homEquiv_eq_iff_mem h).trans (hI φ)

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

/-- Open charts through which every point over a perfect field factors cover `F` Zariski-locally:
every point `y ∈ F(A)` lies in some chart after passing to a Zariski covering of `A`. -/
theorem IsOpenChart.sieve_mem_perfectZariskiTopology {ι : Type*} {E : ι → PerfectFpAlgCat.{u} p R}
    {x : ∀ i, F.obj (E i)} (hx : ∀ i, IsOpenChart (x i))
    (hF : ∀ (K : PerfectFpAlgCat.{u} p R), IsField K.obj → ∀ y : F.obj K,
      ∃ (i : ι) (φ : E i ⟶ K), F.map φ (x i) = y)
    {A : PerfectFpAlgCat.{u} p R} (y : F.obj A) {S : Sieve (op A)}
    (hS : ∀ ⦃B : PerfectFpAlgCat.{u} p R⦄ (φ : A ⟶ B) (i : ι) (ψ : E i ⟶ B),
      F.map ψ (x i) = F.map φ y → S φ.op) : S ∈ perfectZariskiTopology p R (op A) := by
  refine mem_perfectZariskiTopology_iff.2 fun m _ ↦ ?_
  obtain ⟨i, ψ, hψ⟩ := hF _ (A.isField_residueField m) (F.map (A.toResidueField m) y)
  obtain ⟨I, hI⟩ := (hx i).exists_ideal y
  have hIm := PerfectFpAlgCat.map_toResidueField_eq_top_iff.1 ((hI _).1 ⟨ψ, hψ⟩)
  obtain ⟨a, haI, ham⟩ := Set.not_subset.1 hIm
  refine ⟨a, ham, fun B φ hφ ↦ ?_⟩
  obtain ⟨χ, hχ⟩ := (hI φ).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ haI) hφ)
  exact hS φ i χ hχ

/-! ### Restriction of schemes to perfect algebras -/

section Restrict

variable {R₀ : Type u} [CommRing R₀] {G : CommAlgCat.{u} R₀ ⥤ Type u}

variable (p) in
/-- **Schemes restrict to perfect schemes.** Let `G` be a locally representable functor on
`R₀`-algebras, that is, an `R₀`-scheme seen as a functor of points, and let `f : R₀ → R` be a ring
map. Then the restriction of `G` to the perfect `R`-algebras of characteristic `p` is locally
corepresentable; its charts are the perfections of the base changes to `R` of the charts of `G`. -/
theorem _root_.TauCeti.FunctorOfPoints.IsLocallyRepresentable.isLocallyCorepresentable_perfect
    (hG : IsLocallyRepresentable (unopUnop _ ⋙ G)) (f : R₀ →+* R) :
    IsLocallyCorepresentable
      ((isPerfectFpAlgebra.{u} (R := R) p).ι ⋙ restrictScalars f ⋙ G) where
  isSheaf :=
    Functor.op_comp_isSheaf_of_isSheaf_type
      ((isPerfectFpAlgebra.{u} (R := R) p).ι ⋙ restrictScalars f).op _
      ((isSheaf_iff_isSheaf_of_type _ _).1 hG.isSheaf)
  exists_cover := by
    obtain ⟨ι, U, hopen, hrep, hcov⟩ := hG.exists_cover
    let := f.toAlgebra
    let adj := (extendRestrictScalarsAdj.{u, u, u} R₀ R).comp (perfectionAdjunction.{u} p R)
    let P := (isPerfectFpAlgebra.{u} (R := R) p).ι ⋙ restrictScalars f
    let V (i : ι) : Subfunctor (P ⋙ G) :=
      { obj A := (U i).obj (op (op (P.obj A)))
        map φ := (U i).map (P.map φ).op.op }
    let r (i : ι) : (V i).toFunctor.CorepresentableBy
        ((perfection p R).obj ((extendScalars R₀ R).obj (U i).toFunctor.reprX.unop)) :=
      { homEquiv {A} := (adj.homEquiv _ A).trans <|
          (opEquiv _ _).symm.trans
            ((U i).toFunctor.representableBy.homEquiv (X := op (P.obj A)))
        homEquiv_comp {A B} φ ψ := by
          exact (congrArg (fun χ ↦ (U i).toFunctor.representableBy.homEquiv (Quiver.Hom.op χ))
            (adj.homEquiv_naturality_right ψ φ)).trans
              (Subtype.ext (congrArg Subtype.val
                ((U i).toFunctor.representableBy.homEquiv_comp (P.map φ).op _))) }
    refine ⟨ι, _, fun i ↦ ((r i).homEquiv (𝟙 _)).val,
      fun i ↦ .of_corepresentableBy (r i) fun y ↦ ?_, fun K hK y ↦ ?_⟩
    · obtain ⟨I, hI⟩ := (isOpenSubfunctor_iff _).1 (hopen i) (P.obj _) y
      exact ⟨I, fun φ ↦ hI _ (P.map φ)⟩
    · obtain ⟨n, a, ha, h⟩ := (jointlySurjectiveZariski_iff U).1 hcov (P.obj K) y
      obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
        have := hK.nontrivial
        by_contra! h0
        refine top_ne_bot (α := Ideal K.obj) (ha.symm.trans ?_)
        rw [Ideal.span_eq_bot]
        rintro _ ⟨k, rfl⟩
        exact h0 k
      obtain ⟨i, hi⟩ := h k
      refine ⟨i, (exists_map_homEquiv_eq_iff_mem (r i)).2 ?_⟩
      have hu : IsUnit ((𝟙 (P.obj K) : P.obj K ⟶ P.obj K) (a k)) := by
        obtain ⟨b, hb⟩ := hK.mul_inv_cancel hk
        rw [CommAlgCat.id_apply]
        exact .of_mul_eq_one b hb
      have := (U i).map (awayLift (a k) (𝟙 (P.obj K)) hu).op.op hi
      rwa [Set.mem_preimage, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
        principalLocalizationMap_awayLift, op_id, op_id, Functor.map_id_apply] at this

end Restrict

/-- **Open subschemes of the base.** If `F(A)` has at most one point for every `A`, and has one
exactly when the ideal `I` of `R` generates the unit ideal of `A`, then `F` is the restriction to
perfect algebras of the open subscheme `D(I)` of `Spec R`, so it is locally corepresentable. -/
theorem IsLocallyCorepresentable.of_subsingleton (I : Ideal R)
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
