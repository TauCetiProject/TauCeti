/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Bicomplex.Pairing
public import TauCeti.Algebra.Homology.TotalComplex.Product
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.Dress.DoubleComplex
public import TauCeti.AlgebraicTopology.CosimplicialObject.Bicomplex

/-!
# Cup products on Dress's double complex

Let `p : E ⟶ B` be a continuous map. The singular cochains `Cᵗ(simplexLifts p s; M)` of the
simplicial space of lifts of singular simplices of `B` form a bicomplex
(`TopCat.Hom.simplexLiftsBicomplex`), whose total complex computes the cohomology of `E` and whose
filtration by the simplicial degree `s` gives the cohomological Serre spectral sequence of `p`. This
file constructs its products.

The cup product of singular cochains is natural, so it is a product of cosimplicial cochain
complexes (`TopCat.Hom.simplexLiftsCochainPairing`), and it combines with the front-face/back-face
product in the simplicial direction. For `a ∈ Cᵗ(simplexLifts p s; M)` and
`b ∈ C^{t'}(simplexLifts p s'; N)` the product is `a|[0, …, s] ⌣ b|[s, …, s + s']`, a cochain of
degree `t + t'` on `simplexLifts p (s + s')`. This is a pairing of bicomplexes
(`TopCat.Hom.simplexLiftsPairing`), so `HomologicalComplex₂.Pairing` provides products on the total
complex and on all pages of the column filtration, for which every differential is a derivation
(`HomologicalComplex₂.Pairing.pageD_pageProduct`).

These products are identified at the two ends of the spectral sequence.

* On the first page `E₁^{s,s+t} ≅ Hᵗ(simplexLifts p s; M)` the product of `x` and `y` is
  `(-1)^{t s'}` times the cup product of their restrictions to the front `s`-face and to the back
  `s'`-face (`TopCat.Hom.simplexLifts_pageProduct_columnHomologyEquivPageOne`).
* The quasi-isomorphism `TopCat.Hom.simplexLiftsTotalπ` from the total complex to the singular
  cochain complex of `E` carries the product to the cup product of cochains on the nose
  (`TopCat.Hom.simplexLiftsTotalπ_total`), and so to the cup product on `H^•(E)`
  (`TopCat.Hom.homologyMap_simplexLiftsTotalπ_homologyProduct`).

The second statement holds on cochains because the quasi-isomorphism only sees the bidegrees
`(n, 0)`. There it evaluates a cochain at the singular `0`-simplex `TopCat.Hom.constLift p σ` given
by a singular `n`-simplex `σ` of `E`. The restrictions of this `0`-simplex to the front and back
faces are the ones given by the front and back faces of `σ`
(`TopCat.Hom.simplexLifts_map_app_constLift`), so the product becomes the Alexander–Whitney formula.

The double complex `TopCat.Hom.simplexLiftsDoubleComplex` has the same terms in the opposite of the
category of modules, where the total complexes and spectral sequences of homological bicomplexes
apply; products are maps of modules, so they are constructed on the bicomplex of modules itself. The
two are compared by `TopCat.Hom.simplexLiftsDoubleComplexIsoOp`.

The ring `k` lies in the universe of the morphisms of `C`, where the modules of cochains live, as
products of cosimplicial modules use the tensor product of modules in a single universe.

## Main definitions and results

* `TopCat.Hom.simplexLiftsBicomplex`: the bicomplex of cochains of the simplicial space of lifts.
* `TopCat.Hom.simplexLiftsTotalπ`: the quasi-isomorphism from its total complex to the singular
  cochains of `E`.
* `TopCat.Hom.simplexLiftsPairing`: the cup product of these bicomplexes.
* `TopCat.Hom.simplexLiftsTotalπ_total`: the quasi-isomorphism is multiplicative on cochains.
* `TopCat.Hom.homologyMap_simplexLiftsTotalπ_homologyProduct`: it is multiplicative on cohomology.
* `TopCat.Hom.simplexLifts_pageProduct_columnHomologyEquivPageOne`: the product on the first page.

## References

* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178.
* J.-P. Serre, *Homologie singulière des espaces fibrés*, Ann. of Math. 54 (1951), 425–505,
  Chapter II.
* A. Hatcher, *Spectral Sequences in Algebraic Topology*, Chapter 1, the multiplicative structure
  of the cohomological Serre spectral sequence after Theorem 1.14.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Opposite TauCeti MonoidalCategory
  HomologicalComplex₂ ComplexShape

open scoped Simplicial

universe w v u

namespace TopCat.Hom

variable {E B : TopCat.{w}} (p : E ⟶ B)

section Bicomplex

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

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
  refine (CosimplicialObject.alternatingCofaceMapComplex_obj_d_f _ s t).trans
    ((AlternatingCofaceMapComplex.obj_d_eq _ s).trans (Eq.trans ?_ (unop_sum _ _ _ _).symm))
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

section Cup

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] (k : Type v) [CommRing k] [Linear k C] [MonoidalLinear k C]
  {R S T M N P : C} (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P)

/-- The cup product of singular cochains of the simplicial space of lifts, as a product of
cosimplicial cochain complexes. -/
def simplexLiftsCochainPairing :
    CosimplicialObject.CochainPairing (p.simplexLiftsCochains R k M) (p.simplexLiftsCochains S k N)
      (p.simplexLiftsCochains T k P) where
  μ n t t' t'' h := TauCeti.ChainComplex.cupCochain k
    ((p.simplexLifts.obj (op n)).alexanderWhitneyDiagonal u) μ t t' t'' h
  naturality _ _ α t t' t'' h a b :=
    (TauCeti.ChainComplex.cupCochain_naturality _ μ _ _ _ _
      (alexanderWhitneyDiagonal_naturality (p.simplexLifts.map α.op) u) t t' t'' h a b).symm
  d_μ n t t' t'' h a b :=
    TauCeti.ChainComplex.d_comp_cupCochain ((p.simplexLifts.obj (op n)).alexanderWhitneyDiagonal u)
      μ t t' t'' h a b

/-- In each degree the product of cosimplicial cochain complexes is the cup product of singular
cochains. -/
lemma simplexLiftsCochainPairing_μ_apply (n : SimplexCategory) (t t' t'' : ℕ) (h : t + t' = t'')
    (a : ((p.simplexLiftsCochains R k M).obj n).X t)
    (b : ((p.simplexLiftsCochains S k N).obj n).X t') :
    (p.simplexLiftsCochainPairing k u μ).μ n t t' t'' h a b =
      TauCeti.ChainComplex.cupCochain k
        ((p.simplexLifts.obj (op n)).alexanderWhitneyDiagonal u) μ t t' t'' h a b :=
  (rfl)

/-- **The cup product on Dress's double complex**, a pairing of the bicomplexes of cochains of the
simplicial space of lifts: `a|[0, …, s] ⌣ b|[s, …, s + s']` for `a` of bidegree `(s, t)` and `b` of
bidegree `(s', t')`. -/
abbrev simplexLiftsPairing :
    Pairing (p.simplexLiftsBicomplex R k M) (p.simplexLiftsBicomplex S k N)
      (p.simplexLiftsBicomplex T k P) :=
  (p.simplexLiftsCochainPairing k u μ).pairing

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The value at `constLift σ` of the restriction of a `0`-cochain along a simplicial structure map
is its value at the corresponding face of `σ`. The map `β`, necessarily the identity, is the form
in which the front and back `0`-faces of a `0`-simplex arise. -/
private lemma ιChainComplex_constLift_map {n m : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (β : ⦋0⦌ ⟶ ⦋0⦌)
    (a : ((TopCat.toSSet.obj (p.simplexLifts.obj (op ⦋m⦌))).chainComplex R).X 0 ⟶ M)
    (σ : (TopCat.toSSet.obj E) _⦋n⦌) :
    (TopCat.toSSet.obj (p.simplexLifts.obj (op ⦋n⦌))).ιChainComplex
        ((TopCat.toSSet.obj (p.simplexLifts.obj (op ⦋n⦌))).map β.op (p.constLift σ)) ≫
          (((p.simplexLiftsCochains R k M).map α).f 0).hom a =
      (TopCat.toSSet.obj E).ιChainComplex ((TopCat.toSSet.obj E).map α.op σ) ≫
        (p.constLiftCochains R k M m).hom a := by
  obtain rfl : β = 𝟙 _ := Subsingleton.elim _ _
  rw [ιChainComplex_constLiftCochains, op_id, CategoryTheory.Functor.map_id_apply,
    ← p.simplexLifts_map_app_constLift α.op σ]
  refine (congrArg (_ ≫ ·) (TopCat.singularCochainComplexMap_f_apply _ 0 a)).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a) (SSet.ι_chainComplexMap_f _ _ _ _ _))

/-- Evaluation at the simplices `TopCat.Hom.constLift p σ` carries the product of bidegree `(n, 0)`
to the cup product of cochains of `E`. -/
lemma constLiftCochains_pairing_μ (s s' n : ℕ) (hs : s + s' = n)
    (a : ((p.simplexLiftsBicomplex R k M).X s).X 0)
    (b : ((p.simplexLiftsBicomplex S k N).X s').X 0) :
    (p.constLiftCochains T k P n).hom ((p.simplexLiftsPairing k u μ).μ s 0 s' 0 n 0 hs rfl a b) =
      TauCeti.ChainComplex.cupCochain k (E.alexanderWhitneyDiagonal u) μ s s' n hs
        ((p.constLiftCochains R k M s).hom a) ((p.constLiftCochains S k N s').hom b) := by
  refine SSet.chainComplex_hom_ext fun σ ↦ ?_
  -- Cochains are elements of the terms of the bicomplexes only by unfolding the alternating coface
  -- map complex, so the evaluation formulas are composed as terms.
  refine (p.ιChainComplex_constLiftCochains T k P n _ σ).trans ?_
  refine (congrArg (_ ≫ ·) ((p.simplexLiftsCochainPairing k u μ).pairing_μ_apply
    s 0 s' 0 n 0 hs rfl a b)).trans ?_
  refine (ιChainComplex_cupCochain_alexanderWhitneyDiagonal _ u μ 0 0 0 rfl _ _ _).trans ?_
  refine Eq.trans ?_ (ιChainComplex_cupCochain_alexanderWhitneyDiagonal E u μ s s' n hs _ _ σ).symm
  exact congrArg₂ (fun f g ↦ u ≫ (f ⊗ₘ g) ≫ μ) (p.ιChainComplex_constLift_map k _ _ a σ)
    (p.ιChainComplex_constLift_map k _ _ b σ)

/-- **The map from the total complex to the cochains of `E` is multiplicative**, on cochains: it
carries the product of the total complex to the cup product of singular cochains. -/
theorem simplexLiftsTotalπ_total (a b n : ℕ) (h : a + b = n)
    (x : ((p.simplexLiftsBicomplex R k M).total (up ℕ)).X a)
    (y : ((p.simplexLiftsBicomplex S k N).total (up ℕ)).X b) :
    ((p.simplexLiftsTotalπ T k P).f n).hom ((p.simplexLiftsPairing k u μ).total a b n h x y) =
      TauCeti.ChainComplex.cupCochain k (E.alexanderWhitneyDiagonal u) μ a b n h
        (((p.simplexLiftsTotalπ R k M).f a).hom x) (((p.simplexLiftsTotalπ S k N).f b).hom y) := by
  have hne := fun (R M : C) (s t n : ℕ) (h : s + t = n) (ht : t ≠ 0) x ↦ LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (p.ιTotal_simplexLiftsTotalπ_f_of_ne_zero R k M s t n h ht)) x
  have h0 := fun (R M : C) (n : ℕ) x ↦ LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (p.ιTotal_simplexLiftsTotalπ_f_zero R k M n)) x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
    at hne h0
  induction x using total_induction with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | ι s t hs x =>
    induction y using total_induction with
    | zero => simp only [map_zero]
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | ι s' t' hs' y =>
      rw [Pairing.total_ιTotal_ιTotal _ h hs hs' rfl rfl, map_zsmul]
      by_cases ht : t = 0
      · by_cases ht' : t' = 0
        · subst ht ht'
          obtain rfl : s = a := by omega
          obtain rfl : s' = b := by omega
          rw [Nat.zero_mul, pow_zero, one_smul, h0 R M s x, h0 S N s' y]
          subst h
          exact (h0 T P (s + s') _).trans (p.constLiftCochains_pairing_μ k u μ s s' _ rfl x y)
        · rw [hne T P _ _ _ _ (by omega), hne S N _ _ _ _ ht', smul_zero, map_zero]
      · rw [hne T P _ _ _ _ (by omega), hne R M _ _ _ _ ht, smul_zero, map_zero,
          LinearMap.zero_apply]

/-- **The total complex computes the cohomology of `E` with its cup product.** The isomorphisms on
cohomology induced by `TopCat.Hom.simplexLiftsTotalπ` carry the product of the total complex to the
cup product of `H^•(E)`. -/
theorem homologyMap_simplexLiftsTotalπ_homologyProduct (a b n : ℕ) (h : a + b = n)
    (α : ((p.simplexLiftsBicomplex R k M).total (up ℕ)).homology a)
    (β : ((p.simplexLiftsBicomplex S k N).total (up ℕ)).homology b) :
    HomologicalComplex.homologyMap (p.simplexLiftsTotalπ T k P) n
        ((p.simplexLiftsPairing k u μ).homologyProduct a b n h α β) =
      E.singularCup k u μ a b n h
        (HomologicalComplex.homologyMap (p.simplexLiftsTotalπ R k M) a α)
        (HomologicalComplex.homologyMap (p.simplexLiftsTotalπ S k N) b β) := by
  obtain ⟨x, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ a α
  obtain ⟨y, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ b β
  rw [TauCeti.CochainComplex.moduleCatHomologyMap₂_homologyπ,
    HomologicalComplex.moduleCat_homologyMap_homologyπ,
    HomologicalComplex.moduleCat_homologyMap_homologyπ,
    HomologicalComplex.moduleCat_homologyMap_homologyπ, TopCat.singularCup_homologyπ]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    TauCeti.CochainComplex.iCycles_moduleCatCyclesMap₂, TauCeti.ChainComplex.iCycles_cupCycles,
    HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
  exact p.simplexLiftsTotalπ_total k u μ a b n h _ _

/-- The product on the vertical cohomology of the columns `Hᵗ(simplexLifts p s; M)` is the cup
product of the restrictions to the front `s`-face and to the back `s'`-face. -/
lemma columnHomologyProduct_simplexLiftsPairing (s s' s'' : ℕ) (hs : s + s' = s'')
    (t t' t'' : ℕ) (ht : t + t' = t'')
    (α : (p.simplexLifts.obj (op ⦋s⦌)).singularCohomology R k M t)
    (β : (p.simplexLifts.obj (op ⦋s'⦌)).singularCohomology S k N t') :
    (p.simplexLiftsPairing k u μ).columnHomologyProduct s s' s'' hs t t' t'' ht α β =
      (p.simplexLifts.obj (op ⦋s''⦌)).singularCup k u μ t t' t'' ht
        (TopCat.singularCohomologyMap
          (p.simplexLifts.map (SimplexCategory.subinterval 0 s (by omega)).op) t α)
        (TopCat.singularCohomologyMap
          (p.simplexLifts.map (SimplexCategory.subinterval s s' (by omega)).op) t' β) := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ t α
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ t' β
  refine (TauCeti.CochainComplex.moduleCatHomologyMap₂_homologyπ _ _ t t' t'' ht a b).trans ?_
  rw [TopCat.singularCohomologyMap, TopCat.singularCohomologyMap,
    HomologicalComplex.moduleCat_homologyMap_homologyπ,
    HomologicalComplex.moduleCat_homologyMap_homologyπ, TopCat.singularCup_homologyπ]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  refine (TauCeti.CochainComplex.iCycles_moduleCatCyclesMap₂ _ _ t t' t'' ht a b).trans ?_
  -- the columns of the bicomplexes are the cochain complexes of `X` by definition, and `f` and `g`
  -- are the restrictions to the front and back faces
  let X := p.simplexLifts.obj (op ⦋s''⦌)
  let f := TopCat.singularCochainComplexMap (R := R) (k := k) (M := M)
    (p.simplexLifts.map (SimplexCategory.subinterval (n := s'') 0 s (by omega)).op)
  let g := TopCat.singularCochainComplexMap (R := S) (k := k) (M := N)
    (p.simplexLifts.map (SimplexCategory.subinterval (n := s'') s s' (by omega)).op)
  refine ((p.simplexLiftsCochainPairing k u μ).pairing_μ_apply
    s t s' t' s'' t'' hs ht _ _).trans ?_
  exact (congrArg₂ (fun x y ↦ TauCeti.ChainComplex.cupCochain k (X.alexanderWhitneyDiagonal u) μ
      t t' t'' ht x y) (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ _ f a).symm
        (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ _ g b).symm).trans
    (TauCeti.ChainComplex.iCycles_cupCycles (k := k) (X.alexanderWhitneyDiagonal u) μ t t' t'' ht
      (HomologicalComplex.cyclesMap f t a) (HomologicalComplex.cyclesMap g t' b)).symm

/-- **The product on the first page** of the filtration of Dress's double complex by the simplicial
degree. For `α ∈ Hᵗ(simplexLifts p s; M)` and `β ∈ H^{t'}(simplexLifts p s'; N)` it is
`(-1)^{t s'}` times the cup product of the restrictions of `α` to the front `s`-face and of `β` to
the back `s'`-face. -/
theorem simplexLifts_pageProduct_columnHomologyEquivPageOne {s t s' t' s'' t'' a b n : ℕ}
    (h : a + b = n) (ha : s + t = a) (hb : s' + t' = b) (hs : s + s' = s'') (ht : t + t' = t'')
    (α : (p.simplexLifts.obj (op ⦋s⦌)).singularCohomology R k M t)
    (β : (p.simplexLifts.obj (op ⦋s'⦌)).singularCohomology S k N t') :
    (p.simplexLiftsPairing k u μ).pageProduct 1 s s' s'' (by omega) a b n h
        ((p.simplexLiftsBicomplex R k M).columnHomologyEquivPageOne s t a ha α)
        ((p.simplexLiftsBicomplex S k N).columnHomologyEquivPageOne s' t' b hb β) =
      (-1 : ℤ) ^ (t * s') •
        (p.simplexLiftsBicomplex T k P).columnHomologyEquivPageOne s'' t'' n (by omega)
          ((p.simplexLifts.obj (op ⦋s''⦌)).singularCup k u μ t t' t'' ht
            (TopCat.singularCohomologyMap
              (p.simplexLifts.map (SimplexCategory.subinterval 0 s (by omega)).op) t α)
            (TopCat.singularCohomologyMap
              (p.simplexLifts.map (SimplexCategory.subinterval s s' (by omega)).op) t' β)) :=
  ((p.simplexLiftsPairing k u μ).pageProduct_columnHomologyEquivPageOne h ha hb hs ht α β).trans
    (congrArg (fun x ↦ (-1 : ℤ) ^ (t * s') •
      (p.simplexLiftsBicomplex T k P).columnHomologyEquivPageOne s'' t'' n (by omega) x)
      (p.columnHomologyProduct_simplexLiftsPairing k u μ s s' s'' hs t t' t'' ht α β))

end Cup

end TopCat.Hom
