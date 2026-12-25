/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.AlgebraicTopology.SimplicialObject.TotalComplex
public import TauCeti.AlgebraicTopology.Singular.Fibration.FiberwiseSimplices

/-!
# Dress's double complex of a continuous map

Let `p : E ⟶ B` be a continuous map. The singular cochain complexes `C^•(simplexLifts p s; M)` of
the simplicial space of lifts of singular simplices of `B` form a double complex, with the singular
coboundary in the degree `t` and the alternating sum of the maps induced by the faces in the
simplicial degree `s`. This file shows that its total complex computes the singular cohomology of
`E`, for an arbitrary continuous map `p`:

`H^n(Tot C^•(simplexLifts p •; M)) ≅ H^n(E; M)`.

The proof exchanges the two directions. The singular `t`-simplices of the space of lifts of singular
`s`-simplices are the singular `s`-simplices of the space `fiberwiseSimplices p t` of maps from `Δᵗ`
to the fibres of `p` (`TopCat.Hom.simplexLiftsEquivFiberwiseSimplices`), so the row `t` of the
double complex is the singular cochain complex of this space
(`TopCat.Hom.simplexLiftsDoubleComplexIso`). As `Δᵗ` is contractible, the inclusion of `E` in it as
the constant simplices is a homotopy equivalence. So every row computes the cohomology of `E`, and
the simplicial structure maps relate the rows by quasi-isomorphisms, whence the total complex
computes the cohomology of `E` too.

The total complexes of first-quadrant bicomplexes and their spectral sequences are developed for
homological differentials, so the double complex takes its values in the opposite of the category of
modules, and is obtained from the simplicial space by the covariant functor sending a space to the
opposite of its singular cochain complex.

## Main definitions and results

* `TopCat.singularCochainComplexOp`: the opposite of the singular cochain complex, as a functor.
* `TopCat.Hom.simplexLiftsDoubleComplex`: the double complex, with columns the opposites of the
  singular cochain complexes of the terms of the simplicial space of lifts.
* `TopCat.Hom.simplexLiftsDoubleComplexIso`: the description of its rows.
* `TopCat.Hom.simplexLiftsTotalι`: the map from the opposite of the singular cochain complex of `E`
  to the total complex. On cochains, it restricts a cochain of the total complex to the simplices of
  bidegree `(n, 0)` which are constant at a lift, and so at a singular `n`-simplex of `E`
  (`TopCat.Hom.simplexLiftsTotalι_f`).
* `TopCat.Hom.quasiIso_simplexLiftsTotalι`: this map is a quasi-isomorphism.
* `TopCat.Hom.simplexLiftsTotalHomologyIso`: the total complex computes the cohomology of `E`.

## References

* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Opposite TauCeti

open scoped Simplicial

universe w v u

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- The functor sending a space to the opposite of its singular cochain complex, a chain complex in
the opposite of the category of modules. -/
@[expose, simps]
def singularCochainComplexOp : TopCat.{w} ⥤ ChainComplex (ModuleCat.{v} k)ᵒᵖ ℕ where
  obj X := (X.singularCochainComplex R k M).op
  map f := (HomologicalComplex.opFunctor _ (ComplexShape.up ℕ)).map (singularCochainComplexMap f).op

/-- The functor sending a set `S` to the opposite of the module of cochains on `S`, that is, of
morphisms to `M` from the coproduct of copies of `R` indexed by `S`. -/
abbrev cochainsOp : Type w ⥤ (ModuleCat.{v} k)ᵒᵖ :=
  sigmaConst.obj R ⋙ ((linearYoneda k C).obj M).rightOp

/-- In degree `n`, the map of opposite singular cochain complexes induced by a continuous map is the
map of cochains induced by the map of sets of singular `n`-simplices. -/
lemma singularCochainComplexOp_map_f {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ) :
    ((singularCochainComplexOp R k M).map f).f n =
      (cochainsOp R k M).map ((toSSet.map f).app (op ⦋n⦌)) :=
  (rfl)

/-- The differential of the opposite singular cochain complex is the alternating sum of the maps of
cochains induced by the faces. -/
lemma singularCochainComplexOp_obj_d (X : TopCat.{w}) (n : ℕ) :
    ((singularCochainComplexOp R k M).obj X).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (cochainsOp R k M).map ((toSSet.obj X).δ i) := by
  -- the differential is by definition the one induced by that of the singular chain complex
  refine (congrArg ((linearYoneda k C).obj M).rightOp.map
    (alternatingFaceMapComplex_obj_d _ n)).trans ?_
  rw [AlternatingFaceMapComplex.objD, Functor.map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Functor.map_zsmul _

/-- The homology of the opposite singular cochain complex is the opposite of singular cohomology,
naturally in the space. -/
def singularCochainComplexOpHomologyIso (n : ℕ) :
    singularCochainComplexOp R k M ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{v} k)ᵒᵖ (ComplexShape.down ℕ) n ≅
      (singularCohomologyFunctor R k M n).rightOp :=
  NatIso.ofComponents (fun X ↦ (X.singularCochainComplex R k M).homologyOp n)
    fun f ↦ HomologicalComplex.homologyOp_hom_naturality (singularCochainComplexMap f) n

@[simp]
lemma singularCochainComplexOpHomologyIso_hom_app (X : TopCat.{w}) (n : ℕ) :
    (singularCochainComplexOpHomologyIso R k M n).hom.app X =
      ((X.singularCochainComplex R k M).homologyOp n).hom :=
  (rfl)

/-- A homotopy equivalence induces a quasi-isomorphism of opposite singular cochain complexes. -/
lemma quasiIso_singularCochainComplexOp_map {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) :
    QuasiIso ((singularCochainComplexOp R k M).map (ofHom e.toFun)) := by
  have (n : ℕ) : IsIso (HomologicalComplex.homologyMap
      (singularCochainComplexMap (R := R) (k := k) (M := M) (ofHom e.toFun)) n) :=
    e.isIso_singularCohomologyMap R k M n
  have : QuasiIso (singularCochainComplexMap (R := R) (k := k) (M := M) (ofHom e.toFun)) :=
    (quasiIso_iff _).2 fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ n).2 (this n)
  exact (HomologicalComplex.quasiIso_opFunctor_map_iff _).2 this

namespace Hom

variable {E B : TopCat.{w}} (p : E ⟶ B)

/-- **Dress's double complex** of a continuous map `p : E ⟶ B`, in the opposite of the category of
modules. Its column in degree `s` is the opposite of the singular cochain complex of the space of
lifts along `p` of singular `s`-simplices of `B`, and its horizontal differential is the alternating
sum of the maps induced by the faces. -/
@[expose]
def simplexLiftsDoubleComplex :
    HomologicalComplex₂ (ModuleCat.{v} k)ᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  (alternatingFaceMapComplex _).obj (p.simplexLifts ⋙ singularCochainComplexOp R k M)

/-- The column in degree `s` of Dress's double complex is the opposite of the singular cochain
complex of the space of lifts of singular `s`-simplices. -/
@[simp]
lemma simplexLiftsDoubleComplex_X (s : ℕ) :
    (p.simplexLiftsDoubleComplex R k M).X s =
      ((p.simplexLifts _⦋s⦌).singularCochainComplex R k M).op :=
  (rfl)

/-- The horizontal differential of Dress's double complex is the alternating sum of the maps of
cochains induced by the faces of the simplicial space of lifts. -/
lemma simplexLiftsDoubleComplex_d_f (s t : ℕ) :
    ((p.simplexLiftsDoubleComplex R k M).d (s + 1) s).f t =
      ∑ i : Fin (s + 2), (-1 : ℤ) ^ (i : ℕ) •
        (cochainsOp R k M).map ((toSSet.map (p.simplexLifts.δ i)).app (op ⦋t⦌)) :=
  SimplicialObject.alternatingFaceMapComplex_obj_d_f _ s t

/-- A square of maps of sets for every index of an alternating sum induces a square of cochains. -/
private lemma cochainsOp_map_comp_sum {S S' T T' : Type w} {n : ℕ} (a : S ⟶ T) (d : S' ⟶ T')
    (b : Fin n → (T ⟶ T')) (c : Fin n → (S ⟶ S')) (h : ∀ i, a ≫ b i = c i ≫ d) :
    (cochainsOp R k M).map a ≫ ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • (cochainsOp R k M).map (b i) =
      (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • (cochainsOp R k M).map (c i)) ≫
        (cochainsOp R k M).map d := by
  rw [Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, ← Functor.map_comp, ← Functor.map_comp, h]

/-- **The rows of Dress's double complex.** The exchange of variables identifies the row `t` of the
double complex with the opposite of the singular cochain complex of the space of `t`-simplices in
the fibres of `p`, compatibly with the simplicial structure. -/
def simplexLiftsDoubleComplexIso :
    p.simplexLiftsDoubleComplex R k M ≅
      HomologicalComplex₂.flip ((alternatingFaceMapComplex _).obj
        (p.fiberwiseSimplices ⋙ singularCochainComplexOp R k M)) :=
  SimplicialObject.alternatingFaceMapComplexIsoFlip _ _
    (fun s t ↦ (cochainsOp R k M).mapIso
      (p.simplexLiftsEquivFiberwiseSimplices (op ⦋s⦌) (op ⦋t⦌)).toIso)
    (fun s t ↦ (cochainsOp_map_comp_sum R k M _ _
        (fun i ↦ (toSSet.map (p.fiberwiseSimplices.δ i)).app (op ⦋s⦌))
        (fun i ↦ (toSSet.obj (p.simplexLifts _⦋s⦌)).δ i) fun i ↦ by
          ext σ
          exact (p.simplexLiftsEquivFiberwiseSimplices_map _ _ σ).symm).trans
      (congrArg (· ≫ _) (singularCochainComplexOp_obj_d R k M (p.simplexLifts _⦋s⦌) t)).symm)
    (fun s t ↦ (congrArg (_ ≫ ·)
        (singularCochainComplexOp_obj_d R k M (p.fiberwiseSimplices _⦋t⦌) s)).trans
      (cochainsOp_map_comp_sum R k M _ _
        (fun i ↦ (toSSet.obj (p.fiberwiseSimplices _⦋t⦌)).δ i)
        (fun i ↦ (toSSet.map (p.simplexLifts.δ i)).app (op ⦋t⦌)) fun i ↦ by
          ext σ
          exact (p.simplexLiftsEquivFiberwiseSimplices_app_map _ _ σ).symm))

/-- In bidegree `(s, t)` the identification of the rows of Dress's double complex is induced by the
exchange of variables. -/
@[simp]
lemma simplexLiftsDoubleComplexIso_hom_f_f (s t : ℕ) :
    ((p.simplexLiftsDoubleComplexIso R k M).hom.f s).f t =
      (cochainsOp R k M).map (p.simplexLiftsEquivFiberwiseSimplices (op ⦋s⦌) (op ⦋t⦌)).toIso.hom :=
  SimplicialObject.alternatingFaceMapComplexIsoFlip_hom_f_f _ _ _ _ _ s t

/-- In bidegree `(s, t)` the inverse of the identification of the rows of Dress's double complex is
induced by the inverse of the exchange of variables. -/
@[simp]
lemma simplexLiftsDoubleComplexIso_inv_f_f (s t : ℕ) :
    ((p.simplexLiftsDoubleComplexIso R k M).inv.f s).f t =
      (cochainsOp R k M).map (p.simplexLiftsEquivFiberwiseSimplices (op ⦋s⦌) (op ⦋t⦌)).toIso.inv :=
  SimplicialObject.alternatingFaceMapComplexIsoFlip_inv_f_f _ _ _ _ _ s t

/-- The map induced on opposite singular cochain complexes by the inclusion of `E` in the simplicial
space of simplices in the fibres of `p` as the constant simplices. -/
def singularCochainComplexOpConstFiberwiseSimplices :
    (SimplicialObject.const _).obj (E.singularCochainComplex R k M).op ⟶
      p.fiberwiseSimplices ⋙ singularCochainComplexOp R k M where
  app n := (singularCochainComplexOp R k M).map (p.constFiberwiseSimplices.app n)
  naturality _ _ _ := (Category.id_comp _).trans <|
    (congrArg (singularCochainComplexOp R k M).map
      (p.fiberwiseConst_comp_fiberwisePrecomp _).symm).trans
      ((singularCochainComplexOp R k M).map_comp _ _)

@[simp]
lemma singularCochainComplexOpConstFiberwiseSimplices_app (n : SimplexCategoryᵒᵖ) :
    (p.singularCochainComplexOpConstFiberwiseSimplices R k M).app n =
      (singularCochainComplexOp R k M).map (p.constFiberwiseSimplices.app n) :=
  (rfl)

/-- The map from the opposite of the singular cochain complex of `E` to the total complex of Dress's
double complex, given by the inclusion of `E` in the simplicial space of simplices in the fibres of
`p` as the constant simplices. -/
def simplexLiftsTotalι :
    (E.singularCochainComplex R k M).op ⟶
      (p.simplexLiftsDoubleComplex R k M).total (ComplexShape.down ℕ) :=
  SimplicialObject.constTotalι (p.singularCochainComplexOpConstFiberwiseSimplices R k M) ≫
    HomologicalComplex₂.total.map (p.simplexLiftsDoubleComplexIso R k M).inv (ComplexShape.down ℕ)

/-- In degree `n`, the map to the total complex is the map of cochains induced by the map sending a
singular `n`-simplex `σ` of `E` to the singular `0`-simplex at `σ`, a lift of the `n`-simplex
`p ∘ σ` of `B`, followed by the inclusion of the summand of bidegree `(n, 0)`. -/
lemma simplexLiftsTotalι_f (n : ℕ) :
    (p.simplexLiftsTotalι R k M).f n =
      (cochainsOp R k M).map (↾(p.constLift (s := op ⦋n⦌))) ≫
        (p.simplexLiftsDoubleComplex R k M).ιTotal (ComplexShape.down ℕ) n 0 n (add_zero n) := by
  -- the inclusion of `E` followed by the inverse of the exchange of variables
  have h : (toSSet.map (p.constFiberwiseSimplices.app (op ⦋0⦌))).app (op ⦋n⦌) ≫
      (p.simplexLiftsEquivFiberwiseSimplices (op ⦋n⦌) (op ⦋0⦌)).toIso.inv = ↾(p.constLift) := by
    ext σ
    exact (Equiv.symm_apply_eq _).2 (p.simplexLiftsEquivFiberwiseSimplices_constLift σ).symm
  rw [simplexLiftsTotalι, HomologicalComplex.comp_f, SimplicialObject.constTotalι_f,
    Category.assoc, HomologicalComplex₂.ιTotal_map, simplexLiftsDoubleComplexIso_inv_f_f,
    singularCochainComplexOpConstFiberwiseSimplices_app, singularCochainComplexOp_map_f, ← h,
    Functor.map_comp]
  -- the terms of the complexes are values of `cochainsOp` by definition, so the associativity is
  -- applied as a term
  exact (Category.assoc _ _ _).symm

/-- **Dress's double complex computes the cohomology of `E`.** For any continuous map `p : E ⟶ B`,
the map from the opposite of the singular cochain complex of `E` to the total complex of the double
complex of singular cochains of the simplicial space of lifts is a quasi-isomorphism. -/
instance quasiIso_simplexLiftsTotalι : QuasiIso (p.simplexLiftsTotalι R k M) := by
  have h : QuasiIso
      (SimplicialObject.constTotalι (p.singularCochainComplexOpConstFiberwiseSimplices R k M)) :=
    SimplicialObject.quasiIso_constTotalι _ fun n ↦ by
      have := quasiIso_singularCochainComplexOp_map R k M
        (p.fiberwiseConstHomotopyEquiv (SimplexCategory.toTopInitialVertex.{w} ⦋n⦌))
      rwa [fiberwiseConstHomotopyEquiv_toFun] at this
  have : IsIso (HomologicalComplex₂.total.map (p.simplexLiftsDoubleComplexIso R k M).inv
      (ComplexShape.down ℕ)) :=
    (HomologicalComplex₂.total.mapIso (p.simplexLiftsDoubleComplexIso R k M) _).isIso_inv
  rw [simplexLiftsTotalι, quasiIso_iff_comp_right]
  exact h

/-- **The homology of the total complex of Dress's double complex** in degree `n` is the opposite of
the singular cohomology `H^n(E; M)`. -/
def simplexLiftsTotalHomologyIso (n : ℕ) :
    ((p.simplexLiftsDoubleComplex R k M).total (ComplexShape.down ℕ)).homology n ≅
      op (E.singularCohomology R k M n) :=
  (asIso (HomologicalComplex.homologyMap (p.simplexLiftsTotalι R k M) n)).symm ≪≫
    (E.singularCochainComplex R k M).homologyOp n

/-- The inverse of the identification of the homology of the total complex with the cohomology of
`E` is induced by the map `TopCat.Hom.simplexLiftsTotalι`. -/
lemma simplexLiftsTotalHomologyIso_inv (n : ℕ) :
    (p.simplexLiftsTotalHomologyIso R k M n).inv =
      ((E.singularCochainComplex R k M).homologyOp n).inv ≫
        HomologicalComplex.homologyMap (p.simplexLiftsTotalι R k M) n :=
  (rfl)

/-- The identification of the homology of the total complex with the cohomology of `E` retracts the
map induced by `TopCat.Hom.simplexLiftsTotalι`. -/
@[reassoc (attr := simp)]
lemma homologyMap_simplexLiftsTotalι_comp_simplexLiftsTotalHomologyIso_hom (n : ℕ) :
    HomologicalComplex.homologyMap (p.simplexLiftsTotalι R k M) n ≫
        (p.simplexLiftsTotalHomologyIso R k M n).hom =
      ((E.singularCochainComplex R k M).homologyOp n).hom :=
  IsIso.hom_inv_id_assoc (HomologicalComplex.homologyMap (p.simplexLiftsTotalι R k M) n) _

end Hom

end TopCat
