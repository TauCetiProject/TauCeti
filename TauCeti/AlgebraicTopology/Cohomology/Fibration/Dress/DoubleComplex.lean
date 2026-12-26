/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.TotalComplex.Product
public import TauCeti.AlgebraicTopology.AlternatingCofaceMapComplex
public import TauCeti.AlgebraicTopology.Cohomology.Opposite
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
(`TopCat.Hom.simplexLiftsDoubleComplexIsoFlip`). As `Δᵗ` is contractible, the inclusion of `E` in
it as the constant simplices is a homotopy equivalence. So every row computes the cohomology of `E`,
and the simplicial structure maps relate the rows by quasi-isomorphisms, whence the total complex
computes the cohomology of `E` too.

The total complexes of first-quadrant bicomplexes and their spectral sequences are developed for
homological differentials, so the double complex takes its values in the opposite of the category of
modules, and is obtained from the simplicial space by the covariant functor
`TauCeti.singularCochainComplexOpFunctor` sending a space to the opposite of its singular cochain
complex.

Products are maps of modules, so for them the same terms are also arranged as a bicomplex of modules
with cohomological differentials, the alternating coface map complex of the cosimplicial cochain
complex `s ↦ C^•(simplexLifts p s; M)` (`TopCat.Hom.simplexLiftsBicomplex`). It is compared with the
double complex above by `TopCat.Hom.simplexLiftsDoubleComplexIsoOp`, and its total complex maps
quasi-isomorphically to the singular cochain complex of `E` (`TopCat.Hom.simplexLiftsTotalπ`).

## Main definitions and results

* `TopCat.Hom.simplexLiftsDoubleComplex`: the double complex, with columns the opposites of the
  singular cochain complexes of the terms of the simplicial space of lifts.
* `TopCat.Hom.simplexLiftsDoubleComplexIsoFlip`: the description of its rows.
* `TopCat.Hom.simplexLiftsTotalι`: the map from the opposite of the singular cochain complex of `E`
  to the total complex. On cochains, it restricts a cochain of the total complex to the simplices of
  bidegree `(n, 0)` which are constant at a lift, and so at a singular `n`-simplex of `E`
  (`TopCat.Hom.simplexLiftsTotalι_f`).
* `TopCat.Hom.quasiIso_simplexLiftsTotalι`: this map is a quasi-isomorphism.
* `TopCat.Hom.simplexLiftsTotalHomologyIso`: the total complex computes the cohomology of `E`.
* `TopCat.Hom.simplexLiftsBicomplex`: the bicomplex of modules of cochains of the simplicial space
  of lifts, and `TopCat.Hom.simplexLiftsDoubleComplexIsoOp`, its comparison with the double complex.
* `TopCat.Hom.simplexLiftsTotalπ`: the quasi-isomorphism from its total complex to the singular
  cochains of `E`. It vanishes outside the bidegrees `(n, 0)`, where it evaluates a cochain at the
  singular `0`-simplices `TopCat.Hom.constLift p σ` (`TopCat.Hom.ιTotal_simplexLiftsTotalπ_f_zero`).

## References

* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Opposite TauCeti

open scoped Simplicial

universe w v u

namespace TopCat.Hom

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

variable {E B : TopCat.{w}} (p : E ⟶ B)

/-- **Dress's double complex** of a continuous map `p : E ⟶ B`, in the opposite of the category of
modules. Its column in degree `s` is the opposite of the singular cochain complex of the space of
lifts along `p` of singular `s`-simplices of `B`, and its horizontal differential is the alternating
sum of the maps induced by the faces. -/
@[expose]
def simplexLiftsDoubleComplex :
    HomologicalComplex₂ (ModuleCat.{v} k)ᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  (alternatingFaceMapComplex _).obj (p.simplexLifts ⋙ singularCochainComplexOpFunctor R k M)

/-- The column in degree `s` of Dress's double complex is the opposite of the singular cochain
complex of the space of lifts of singular `s`-simplices. -/
@[simp]
lemma simplexLiftsDoubleComplex_X (s : ℕ) :
    (p.simplexLiftsDoubleComplex R k M).X s =
      ((p.simplexLifts _⦋s⦌).singularCochainComplex R k M).op :=
  (rfl)

/-- The vertical differential of Dress's double complex, that of the column in degree `s`, is the
alternating sum of the maps of cochains induced by the faces of the singular simplices of the space
of lifts of singular `s`-simplices. -/
lemma simplexLiftsDoubleComplex_X_d (s t : ℕ) :
    ((p.simplexLiftsDoubleComplex R k M).X s).d (t + 1) t =
      ∑ i : Fin (t + 2), (-1 : ℤ) ^ (i : ℕ) •
        (cochainsOp R k M).map ((toSSet.obj (p.simplexLifts _⦋s⦌)).δ i) :=
  -- the column is the opposite singular cochain complex by `simplexLiftsDoubleComplex_X`, but `rw`
  -- cannot replace it inside `HomologicalComplex.d`, whose type depends on the complex
  TopCat.singularCochainComplex_op_d R k M _ t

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
def simplexLiftsDoubleComplexIsoFlip :
    p.simplexLiftsDoubleComplex R k M ≅
      HomologicalComplex₂.flip ((alternatingFaceMapComplex _).obj
        (p.fiberwiseSimplices ⋙ singularCochainComplexOpFunctor R k M)) :=
  SimplicialObject.alternatingFaceMapComplexIsoFlip _ _
    (fun s t ↦ (cochainsOp R k M).mapIso
      (p.simplexLiftsEquivFiberwiseSimplices (op ⦋s⦌) (op ⦋t⦌)).toIso)
    -- The terms and the faces of the composite simplicial objects are complexes and maps of
    -- cochains only after unfolding `Functor.comp` and `singularCochainComplexOpFunctor`, and the
    -- isomorphisms `e s t` are typed by these unfolded terms, so `rw` cannot rewrite the
    -- differentials (the motive is not type correct). The two squares are therefore the squares
    -- `cochainsOp_map_comp_sum` with the differentials given by
    -- `TopCat.singularCochainComplex_op_d`, which agree with the goals by definition.
    (fun s t ↦ (cochainsOp_map_comp_sum R k M _ _
        (fun i ↦ (toSSet.map (p.fiberwiseSimplices.δ i)).app (op ⦋s⦌))
        (fun i ↦ (toSSet.obj (p.simplexLifts _⦋s⦌)).δ i) fun i ↦ by
          ext σ
          exact (p.simplexLiftsEquivFiberwiseSimplices_map _ _ σ).symm).trans
      (congrArg (· ≫ _) (TopCat.singularCochainComplex_op_d R k M (p.simplexLifts _⦋s⦌) t)).symm)
    (fun s t ↦ (congrArg (_ ≫ ·)
        (TopCat.singularCochainComplex_op_d R k M (p.fiberwiseSimplices _⦋t⦌) s)).trans
      (cochainsOp_map_comp_sum R k M _ _
        (fun i ↦ (toSSet.obj (p.fiberwiseSimplices _⦋t⦌)).δ i)
        (fun i ↦ (toSSet.map (p.simplexLifts.δ i)).app (op ⦋t⦌)) fun i ↦ by
          ext σ
          exact (p.simplexLiftsEquivFiberwiseSimplices_app_map _ _ σ).symm))

/-- In bidegree `(s, t)` the identification of the rows of Dress's double complex is induced by the
exchange of variables. -/
@[simp]
lemma simplexLiftsDoubleComplexIsoFlip_hom_f_f (s t : ℕ) :
    ((p.simplexLiftsDoubleComplexIsoFlip R k M).hom.f s).f t =
      (cochainsOp R k M).map (p.simplexLiftsEquivFiberwiseSimplices (op ⦋s⦌) (op ⦋t⦌)).toIso.hom :=
  SimplicialObject.alternatingFaceMapComplexIsoFlip_hom_f_f _ _ _ _ _ s t

/-- In bidegree `(s, t)` the inverse of the identification of the rows of Dress's double complex is
induced by the inverse of the exchange of variables. -/
@[simp]
lemma simplexLiftsDoubleComplexIsoFlip_inv_f_f (s t : ℕ) :
    ((p.simplexLiftsDoubleComplexIsoFlip R k M).inv.f s).f t =
      (cochainsOp R k M).map (p.simplexLiftsEquivFiberwiseSimplices (op ⦋s⦌) (op ⦋t⦌)).toIso.inv :=
  SimplicialObject.alternatingFaceMapComplexIsoFlip_inv_f_f _ _ _ _ _ s t

/-- The map induced on opposite singular cochain complexes by the inclusion of `E` in the simplicial
space of simplices in the fibres of `p` as the constant simplices. -/
def singularCochainComplexOpConstFiberwiseSimplices :
    (SimplicialObject.const _).obj (E.singularCochainComplex R k M).op ⟶
      p.fiberwiseSimplices ⋙ singularCochainComplexOpFunctor R k M where
  app n := (singularCochainComplexOpFunctor R k M).map (p.constFiberwiseSimplices.app n)
  -- The goal is typed by the terms of the constant simplicial object and of the composite functor,
  -- which are the opposite singular cochain complexes only by unfolding `Functor.const` and
  -- `Functor.comp`, so `rw [← Functor.map_comp]` finds no type-correct motive. The square is the
  -- image under the functor of `fiberwiseConst_comp_fiberwisePrecomp`, after removing the identity
  -- structure map of the constant simplicial object with `Category.id_comp`.
  naturality _ _ _ := (Category.id_comp _).trans <|
    (congrArg (singularCochainComplexOpFunctor R k M).map
      (p.fiberwiseConst_comp_fiberwisePrecomp _).symm).trans
      ((singularCochainComplexOpFunctor R k M).map_comp _ _)

@[simp]
lemma singularCochainComplexOpConstFiberwiseSimplices_app (n : SimplexCategoryᵒᵖ) :
    (p.singularCochainComplexOpConstFiberwiseSimplices R k M).app n =
      (singularCochainComplexOpFunctor R k M).map (p.constFiberwiseSimplices.app n) :=
  (rfl)

/-- The map from the opposite of the singular cochain complex of `E` to the total complex of Dress's
double complex, given by the inclusion of `E` in the simplicial space of simplices in the fibres of
`p` as the constant simplices. -/
def simplexLiftsTotalι :
    (E.singularCochainComplex R k M).op ⟶
      (p.simplexLiftsDoubleComplex R k M).total (ComplexShape.down ℕ) :=
  SimplicialObject.constTotalι (p.singularCochainComplexOpConstFiberwiseSimplices R k M) ≫
    HomologicalComplex₂.total.map (p.simplexLiftsDoubleComplexIsoFlip R k M).inv
      (ComplexShape.down ℕ)

/-- In degree `n`, the map to the total complex is the map of cochains induced by the map sending a
singular `n`-simplex `σ` of `E` to the singular `0`-simplex at `σ`, a lift of the `n`-simplex
`p ∘ σ` of `B`, followed by the inclusion of the summand of bidegree `(n, 0)`. -/
@[simp]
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
    Category.assoc, HomologicalComplex₂.ιTotal_map, simplexLiftsDoubleComplexIsoFlip_inv_f_f,
    singularCochainComplexOpConstFiberwiseSimplices_app, singularCochainComplexOpFunctor_map_f, ← h,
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
      have := ContinuousMap.HomotopyEquiv.quasiIso_singularCochainComplexOpFunctor_map R k M
        (p.fiberwiseConstHomotopyEquiv (SimplexCategory.toTopInitialVertex.{w} ⦋n⦌))
      rw [fiberwiseConstHomotopyEquiv_toFun, TopCat.ofHom_hom] at this
      rw [singularCochainComplexOpConstFiberwiseSimplices_app, constFiberwiseSimplices_app]
      exact this
  have : IsIso (HomologicalComplex₂.total.map (p.simplexLiftsDoubleComplexIsoFlip R k M).inv
      (ComplexShape.down ℕ)) :=
    (HomologicalComplex₂.total.mapIso (p.simplexLiftsDoubleComplexIsoFlip R k M) _).isIso_inv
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
      ((E.singularCochainComplex R k M).homologyOp n).hom := by
  rw [simplexLiftsTotalHomologyIso, Iso.trans_hom, Iso.symm_hom, asIso_inv,
    IsIso.hom_inv_id_assoc]

section Bicomplex

open HomologicalComplex₂ ComplexShape

/-- The cosimplicial cochain complex `s ↦ C^•(simplexLifts p s; M)` of singular cochains of the
simplicial space of lifts of singular simplices. -/
@[expose, simps]
def simplexLiftsCochains : CosimplicialObject (CochainComplex (ModuleCat.{v} k) ℕ) where
  obj n := (p.simplexLifts.obj (op n)).singularCochainComplex R k M
  map α := TopCat.singularCochainComplexMap (p.simplexLifts.map α.op)
  map_id n := (congrArg TopCat.singularCochainComplexMap (p.simplexLifts.map_id (op n))).trans
    (TopCat.singularCochainComplexMap_id _)
  map_comp α β := (congrArg TopCat.singularCochainComplexMap
    (p.simplexLifts.map_comp β.op α.op)).trans (TopCat.singularCochainComplexMap_comp _ _)

/-- **The bicomplex of cochains of the simplicial space of lifts**, with the terms
`Cᵗ(simplexLifts p s; M)`. The horizontal differential is the alternating sum of the maps induced
by the faces, and the vertical one is the singular coboundary. -/
abbrev simplexLiftsBicomplex : HomologicalComplex₂ (ModuleCat.{v} k) (up ℕ) (up ℕ) :=
  (alternatingCofaceMapComplex _).obj (p.simplexLiftsCochains R k M)

/-- The horizontal differentials of the two forms of Dress's double complex agree: both are the
alternating sum of the maps of cochains induced by the faces. -/
private lemma op_simplexLiftsBicomplex_d_f (s t : ℕ) :
    (((p.simplexLiftsBicomplex R k M).d s (s + 1)).f t).op =
      ((p.simplexLiftsDoubleComplex R k M).d (s + 1) s).f t := by
  -- The terms of the two bicomplexes agree only after unfolding `singularCochainComplexOpFunctor`
  -- and `HomologicalComplex.op`, so the two alternating sums are inserted as terms, not by `rw`.
  refine Eq.trans ?_ (SimplicialObject.alternatingFaceMapComplex_obj_d_f
    (p.simplexLifts ⋙ singularCochainComplexOpFunctor R k M) s t).symm
  apply Quiver.Hom.unop_inj
  refine (congrArg (fun f ↦ HomologicalComplex.Hom.f f t)
    (AlternatingCofaceMapComplex.obj_d_eq (p.simplexLiftsCochains R k M) s)).trans
    ((HomologicalComplex.sum_f _ _ _).trans (Eq.trans ?_ (unop_sum _ _ _ _).symm))
  exact Finset.sum_congr rfl fun i _ ↦ (unop_zsmul _ _ _).symm

/-- Dress's double complex `TopCat.Hom.simplexLiftsDoubleComplex` is the bicomplex of cochains of
the simplicial space of lifts, with the opposite differentials. -/
def simplexLiftsDoubleComplexIsoOp : p.simplexLiftsDoubleComplex R k M ≅
    (opFunctor _ _ _).obj (op (p.simplexLiftsBicomplex R k M)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun s ↦ Iso.refl (((p.simplexLiftsBicomplex R k M).X s).op)) (by
    rintro _ s rfl
    ext t : 1
    -- the components of the isomorphism are identities by definition
    exact ((Category.id_comp _).trans (p.op_simplexLiftsBicomplex_d_f R k M s t)).trans
      (Category.comp_id _).symm)

/-- The comparison of the two forms of Dress's double complex is the identity in every bidegree. -/
@[simp]
lemma simplexLiftsDoubleComplexIsoOp_hom_f_f (s t : ℕ) :
    ((p.simplexLiftsDoubleComplexIsoOp R k M).hom.f s).f t =
      𝟙 (op (((p.simplexLiftsBicomplex R k M).X s).X t)) :=
  (rfl)

/-- The inverse of the comparison of the two forms of Dress's double complex is the identity in
every bidegree. -/
@[simp]
lemma simplexLiftsDoubleComplexIsoOp_inv_f_f (s t : ℕ) :
    ((p.simplexLiftsDoubleComplexIsoOp R k M).inv.f s).f t =
      𝟙 (op (((p.simplexLiftsBicomplex R k M).X s).X t)) :=
  (rfl)

/-- The map from the total complex of the bicomplex of cochains to the singular cochain complex of
`E`, the opposite of `TopCat.Hom.simplexLiftsTotalι`. On the summand of bidegree `(n, 0)` it is
`TopCat.Hom.constLiftCochains`, and it vanishes on the other summands
(`TopCat.Hom.ιTotal_simplexLiftsTotalπ_f_zero`,
`TopCat.Hom.ιTotal_simplexLiftsTotalπ_f_of_ne_zero`). -/
def simplexLiftsTotalπ : (p.simplexLiftsBicomplex R k M).total (up ℕ) ⟶
    E.singularCochainComplex R k M :=
  totalToTotalProduct _ ≫ (totalProductIsoUnop _ _).hom ≫ (HomologicalComplex.unopFunctor _ _).map
    (p.simplexLiftsTotalι R k M ≫ total.map (p.simplexLiftsDoubleComplexIsoOp R k M).hom _).op

/-- **The total complex of the bicomplex of cochains computes the cohomology of `E`**, for any
continuous map `p : E ⟶ B`. -/
instance quasiIso_simplexLiftsTotalπ : QuasiIso (p.simplexLiftsTotalπ R k M) := by
  have h₁ : IsIso (p.simplexLiftsBicomplex R k M).totalToTotalProduct :=
    isIso_totalToTotalProduct _ fun n ↦ (Finset.finite_toSet (Finset.antidiagonal n)).subset
      fun x hx ↦ Finset.mem_coe.2 (Finset.mem_antidiagonal.2 hx.1)
  have h₂ : IsIso (total.map (p.simplexLiftsDoubleComplexIsoOp R k M).hom (down ℕ)) :=
    (total.mapIso (p.simplexLiftsDoubleComplexIsoOp R k M) (down ℕ)).isIso_hom
  have h₃ : QuasiIso ((HomologicalComplex.unopFunctor _ _).map
      (p.simplexLiftsTotalι R k M ≫
        total.map (p.simplexLiftsDoubleComplexIsoOp R k M).hom (down ℕ)).op) :=
    (HomologicalComplex.quasiIso_unopFunctor_map_iff _).2 inferInstance
  rw [simplexLiftsTotalπ]
  have := quasiIso_comp (totalProductIsoUnop (p.simplexLiftsBicomplex R k M) (up ℕ)).hom
    ((HomologicalComplex.unopFunctor _ _).map
      (p.simplexLiftsTotalι R k M ≫
        total.map (p.simplexLiftsDoubleComplexIsoOp R k M).hom (down ℕ)).op)
  exact quasiIso_comp _ _

/-- The map `C⁰(simplexLifts p n; M) ⟶ Cⁿ(E; M)` which evaluates a cochain at the singular
`0`-simplices `TopCat.Hom.constLift p σ`, for the singular `n`-simplices `σ` of `E`. -/
def constLiftCochains (n : ℕ) : ((p.simplexLiftsBicomplex R k M).X n).X 0 ⟶
    (E.singularCochainComplex R k M).X n :=
  ((cochainsOp R k M).map (↾(p.constLift (s := op ⦋n⦌)))).unop

/-- The value of `TopCat.Hom.constLiftCochains` on a singular simplex `σ` of `E` is the value of the
given cochain at `TopCat.Hom.constLift p σ`. -/
lemma ιChainComplex_constLiftCochains (n : ℕ)
    (φ : ((TopCat.toSSet.obj (p.simplexLifts.obj (op ⦋n⦌))).chainComplex R).X 0 ⟶ M)
    (σ : (TopCat.toSSet.obj E) _⦋n⦌) :
    (TopCat.toSSet.obj E).ιChainComplex σ ≫ (p.constLiftCochains R k M n).hom φ =
      (TopCat.toSSet.obj (p.simplexLifts.obj (op ⦋n⦌))).ιChainComplex (p.constLift σ) ≫ φ := by
  -- `constLiftCochains` precomposes a cochain with the map of coproducts induced by `constLift`,
  -- and `ιChainComplex` is the inclusion of a summand, both by definition
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ) ?_)
  exact (Sigma.ι_comp_map' (g := fun _ : (TopCat.toSSet.obj E) _⦋n⦌ ↦ R)
    (f := fun _ : (TopCat.toSSet.obj (p.simplexLifts.obj (op ⦋n⦌))) _⦋0⦌ ↦ R)
    p.constLift (fun _ ↦ 𝟙 R) σ).trans (Category.id_comp _)

/-- In degree `n` the map to the cochains of `E` projects to the bidegree `(n, 0)`. -/
private lemma simplexLiftsTotalπ_f (n : ℕ) :
    (p.simplexLiftsTotalπ R k M).f n =
      (p.simplexLiftsBicomplex R k M).totalToTotalProduct.f n ≫
        (p.simplexLiftsBicomplex R k M).πTotalProduct (up ℕ) n 0 n (add_zero n) ≫
          p.constLiftCochains R k M n := by
  have h : (p.simplexLiftsTotalι R k M).f n ≫
      (total.map (p.simplexLiftsDoubleComplexIsoOp R k M).hom (down ℕ)).f n =
      (p.constLiftCochains R k M n).op ≫
        ((opFunctor _ (up ℕ) (up ℕ)).obj (op (p.simplexLiftsBicomplex R k M))).ιTotal
          (up ℕ).symm n 0 n (add_zero n) := by
    -- the terms of the two double complexes agree only by unfolding, so `rw` finds no type-correct
    -- motive, and the composites are rewritten as terms
    refine (congrArg (· ≫ _) (p.simplexLiftsTotalι_f R k M n)).trans
      ((Category.assoc _ _ _).trans (congrArg ((p.constLiftCochains R k M n).op ≫ ·) ?_))
    exact (ιTotal_map _ _ _ _ _ _ _ _).trans (Category.id_comp _)
  refine (congrArg (fun g ↦ (p.simplexLiftsBicomplex R k M).totalToTotalProduct.f n ≫
    ((p.simplexLiftsBicomplex R k M).totalProductIsoUnop (up ℕ)).hom.f n ≫ g)
      (congrArg Quiver.Hom.unop h)).trans ?_
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (totalProductIsoUnop_hom_f_ιTotal_unop _ (up ℕ) n 0 n (add_zero n))))

/-- The map to the cochains of `E` vanishes on the bidegrees `(s, t)` with `t ≠ 0`. -/
lemma ιTotal_simplexLiftsTotalπ_f_of_ne_zero (s t n : ℕ) (h : s + t = n) (ht : t ≠ 0) :
    (p.simplexLiftsBicomplex R k M).ιTotal (up ℕ) s t n h ≫ (p.simplexLiftsTotalπ R k M).f n =
      0 := by
  rw [simplexLiftsTotalπ_f, ιTotal_totalToTotalProduct_f_πTotalProduct_of_ne_assoc _ _ _ _ _ _ _ _
    (by simp [ht]), zero_comp]

/-- On the bidegree `(n, 0)` the map to the cochains of `E` is `TopCat.Hom.constLiftCochains`. -/
@[reassoc (attr := simp)]
lemma ιTotal_simplexLiftsTotalπ_f_zero (n : ℕ) :
    (p.simplexLiftsBicomplex R k M).ιTotal (up ℕ) n 0 n (add_zero n) ≫
        (p.simplexLiftsTotalπ R k M).f n = p.constLiftCochains R k M n := by
  rw [simplexLiftsTotalπ_f, ιTotal_totalToTotalProduct_f_πTotalProduct_self_assoc]

end Bicomplex

end TopCat.Hom
