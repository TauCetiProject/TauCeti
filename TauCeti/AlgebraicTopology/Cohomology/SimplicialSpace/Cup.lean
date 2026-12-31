/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Bicomplex.Pairing
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.SimplicialSpace.Bicomplex
public import TauCeti.AlgebraicTopology.CosimplicialObject.Bicomplex

/-!
# Cup products on the bicomplex of singular cochains of a simplicial space

Let `X` be a simplicial space. The cup product of singular cochains is natural, so it is a product
of the cosimplicial cochain complexes `s ↦ C^•(X_s; M)`
(`CategoryTheory.SimplicialObject.singularCochainPairing`), and it combines with the
front-face/back-face product in the simplicial direction. For `a ∈ Cᵗ(X_s; M)` and
`b ∈ C^{t'}(X_{s'}; N)` the product is `a|[0, …, s] ⌣ b|[s, …, s + s']`, a cochain of degree
`t + t'` on `X_{s + s'}`. This is a pairing of the bicomplexes of singular cochains
(`CategoryTheory.SimplicialObject.cochainBicomplexPairing`), so
`HomologicalComplex₂.Pairing` provides products on the total complex and on all pages of the column
filtration, for which every differential is a derivation
(`HomologicalComplex₂.Pairing.pageD_pageProduct`).

On the first page `E₁^{s,s+t} ≅ Hᵗ(X_s; M)` the product of `x` and `y` is `(-1)^{t s'}` times the
cup product of their restrictions to the front `s`-face and to the back `s'`-face
(`CategoryTheory.SimplicialObject.cochainBicomplexPairing_pageProduct_columnHomologyEquivPageOne`).
On the second page `E₂^{s,s+t} ≅ Hˢ(s ↦ Hᵗ(X_s; M))` it is `(-1)^{t s'}` times the product induced
by the degreewise cup product of the cosimplicial modules `s ↦ Hᵗ(X_s; M)`
(`CategoryTheory.SimplicialObject.cochainBicomplexPairing_pageProduct_cohomologyEquivPageTwo`).

The ring `k` lies in the universe of the morphisms of `C`, where the modules of cochains live, as
products of cosimplicial modules use the tensor product of modules in a single universe.

## Main definitions and results

* `CategoryTheory.SimplicialObject.singularCochainPairing`: the cup product, as a product of
  cosimplicial cochain complexes.
* `CategoryTheory.SimplicialObject.cochainBicomplexPairing`: the cup product of the
  bicomplexes.
* `CategoryTheory.SimplicialObject.columnHomologyProduct_cochainBicomplexPairing`: the
  product on the cohomology of the columns.
* `CategoryTheory.SimplicialObject.singularCohomologyCupPairing`: the cup product of the
  cosimplicial modules of cohomology.
* `CategoryTheory.SimplicialObject.cochainBicomplexPairing_pageProduct_cohomologyEquivPageTwo`: the
  product on the second page.

## References

* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178.
* A. Hatcher, *Spectral Sequences in Algebraic Topology*, Chapter 1, the multiplicative structure
  of the cohomological Serre spectral sequence after Theorem 1.14.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Opposite TauCeti MonoidalCategory
  HomologicalComplex₂ ComplexShape

open scoped Simplicial

universe w v u

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] (X : SimplicialObject TopCat.{w}) (k : Type v) [CommRing k] [Linear k C]
  [MonoidalLinear k C] {R S T M N P : C} (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P)

/-- The cup product of singular cochains of a simplicial space, as a product of cosimplicial cochain
complexes. -/
def singularCochainPairing :
    CosimplicialObject.CochainPairing (X.singularCochains R k M) (X.singularCochains S k N)
      (X.singularCochains T k P) where
  μ n t t' t'' h := TauCeti.ChainComplex.cupCochain k
    ((X.obj (op n)).alexanderWhitneyDiagonal u) μ t t' t'' h
  naturality _ _ α t t' t'' h a b :=
    (TauCeti.ChainComplex.cupCochain_naturality _ μ _ _ _ _
      (TopCat.alexanderWhitneyDiagonal_naturality (X.map α.op) u) t t' t'' h a b).symm
  d_μ n t t' t'' h a b :=
    TauCeti.ChainComplex.d_comp_cupCochain ((X.obj (op n)).alexanderWhitneyDiagonal u)
      μ t t' t'' h a b

/-- In each degree the product of cosimplicial cochain complexes is the cup product of singular
cochains. -/
lemma singularCochainPairing_μ_apply (n : SimplexCategory) (t t' t'' : ℕ) (h : t + t' = t'')
    (a : ((X.singularCochains R k M).obj n).X t) (b : ((X.singularCochains S k N).obj n).X t') :
    (X.singularCochainPairing k u μ).μ n t t' t'' h a b =
      TauCeti.ChainComplex.cupCochain k
        ((X.obj (op n)).alexanderWhitneyDiagonal u) μ t t' t'' h a b :=
  (rfl)

/-- **The cup product on the bicomplex of singular cochains of a simplicial space**:
`a|[0, …, s] ⌣ b|[s, …, s + s']` for `a` of bidegree `(s, t)` and `b` of bidegree `(s', t')`. -/
abbrev cochainBicomplexPairing :
    Pairing (X.singularCochainBicomplex R k M) (X.singularCochainBicomplex S k N)
      (X.singularCochainBicomplex T k P) :=
  (X.singularCochainPairing k u μ).pairing

/-- The product on the vertical cohomology of the columns `Hᵗ(X_s; M)` is the cup product of the
restrictions to the front `s`-face and to the back `s'`-face. -/
lemma columnHomologyProduct_cochainBicomplexPairing (s s' s'' : ℕ) (hs : s + s' = s'')
    (t t' t'' : ℕ) (ht : t + t' = t'')
    (α : (X.obj (op ⦋s⦌)).singularCohomology R k M t)
    (β : (X.obj (op ⦋s'⦌)).singularCohomology S k N t') :
    (X.cochainBicomplexPairing k u μ).columnHomologyProduct s s' s'' hs t t' t'' ht α β =
      (X.obj (op ⦋s''⦌)).singularCup k u μ t t' t'' ht
        (TopCat.singularCohomologyMap
          (X.map (SimplexCategory.subinterval 0 s (by omega)).op) t α)
        (TopCat.singularCohomologyMap
          (X.map (SimplexCategory.subinterval s s' (by omega)).op) t' β) := by
  rw [TauCeti.singularCup_def]
  -- The columns of the bicomplexes are the cochain complexes of the spaces `X_s` by definition, and
  -- the product is carried to the cup product by the identity and the restrictions to the faces.
  refine Eq.trans ?_ (TauCeti.ChainComplex.homologyMap_moduleCatHomologyMap₂_eq_cup
    ((X.obj (op ⦋s''⦌)).alexanderWhitneyDiagonal u) μ
    (fun t t' t'' ht ↦ (X.cochainBicomplexPairing k u μ).μ s t s' t' s'' t'' hs ht)
    (fun t t' t'' ht a b ↦ (X.cochainBicomplexPairing k u μ).X_d_μ s t s' t' s'' t'' hs ht
      a b)
    (TopCat.singularCochainComplexMap (X.map (SimplexCategory.subinterval 0 s (by omega)).op))
    (TopCat.singularCochainComplexMap (X.map (SimplexCategory.subinterval s s' (by omega)).op))
    (𝟙 ((X.obj (op ⦋s''⦌)).singularCochainComplex T k P))
    (fun t t' t'' ht a b ↦ (X.singularCochainPairing k u μ).pairing_μ_apply
      s t s' t' s'' t'' hs ht a b) t t' t'' ht α β)
  exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_id
    ((X.obj (op ⦋s''⦌)).singularCochainComplex T k P) t'') _).symm

/-- **The product on the first page** of the filtration of the bicomplex of singular cochains by the
simplicial degree. For `α ∈ Hᵗ(X_s; M)` and `β ∈ H^{t'}(X_{s'}; N)` it is `(-1)^{t s'}` times the
cup product of the restrictions of `α` to the front `s`-face and of `β` to the back `s'`-face. -/
theorem cochainBicomplexPairing_pageProduct_columnHomologyEquivPageOne
    {s t s' t' s'' t'' a b n : ℕ}
    (h : a + b = n) (ha : s + t = a) (hb : s' + t' = b) (hs : s + s' = s'') (ht : t + t' = t'')
    (α : (X.obj (op ⦋s⦌)).singularCohomology R k M t)
    (β : (X.obj (op ⦋s'⦌)).singularCohomology S k N t') :
    (X.cochainBicomplexPairing k u μ).pageProduct 1 s s' s'' (by omega) a b n h
        ((X.singularCochainBicomplex R k M).columnHomologyEquivPageOne s t a ha α)
        ((X.singularCochainBicomplex S k N).columnHomologyEquivPageOne s' t' b hb β) =
      (-1 : ℤ) ^ (t * s') •
        (X.singularCochainBicomplex T k P).columnHomologyEquivPageOne s'' t'' n (by omega)
          ((X.obj (op ⦋s''⦌)).singularCup k u μ t t' t'' ht
            (TopCat.singularCohomologyMap
              (X.map (SimplexCategory.subinterval 0 s (by omega)).op) t α)
            (TopCat.singularCohomologyMap
              (X.map (SimplexCategory.subinterval s s' (by omega)).op) t' β)) :=
  ((X.cochainBicomplexPairing k u μ).pageProduct_columnHomologyEquivPageOne
    h ha hb hs ht α β).trans
    (congrArg (fun x ↦ (-1 : ℤ) ^ (t * s') •
      (X.singularCochainBicomplex T k P).columnHomologyEquivPageOne s'' t'' n (by omega) x)
      (X.columnHomologyProduct_cochainBicomplexPairing k u μ s s' s'' hs t t' t'' ht α β))

/-! ### The second page -/

section SecondPage

/-- The cup product of the cohomology of the space `X_n`, as a map out of the tensor product. -/
private def singularCohomologyCupHom (t t' t'' : ℕ) (ht : t + t' = t'') (n : SimplexCategory) :
    (X.singularCohomologyModule R k M t).obj n ⊗ (X.singularCohomologyModule S k N t').obj n ⟶
      (X.singularCohomologyModule T k P t'').obj n :=
  ModuleCat.ofHom (TensorProduct.lift ((X.obj (op n)).singularCup k u μ t t' t'' ht))

/-- The cup product morphism sends `a ⊗ b` to `a ⌣ b`. This is `ModuleCat.hom_ofHom` followed by
`TensorProduct.lift.tmul`, which cannot be rewritten in turn: the source and target of
`singularCohomologyCupHom` are the cohomology modules only by unfolding the cosimplicial modules. -/
private lemma singularCohomologyCupHom_tmul (t t' t'' : ℕ) (ht : t + t' = t'')
    (n : SimplexCategory) (a : (X.obj (op n)).singularCohomology R k M t)
    (b : (X.obj (op n)).singularCohomology S k N t') :
    (X.singularCohomologyCupHom k u μ t t' t'' ht n).hom (a ⊗ₜ[k] b) =
      (X.obj (op n)).singularCup k u μ t t' t'' ht a b :=
  rfl

/-- The cup product `Hᵗ(X_s; M) ⊗ H^{t'}(X_s; N) ⟶ H^{t''}(X_s; P)` in every simplicial degree, as a
cup pairing of the cosimplicial modules of cohomology. -/
def singularCohomologyCupPairing (t t' t'' : ℕ) (ht : t + t' = t'') :
    CosimplicialObject.CupPairing (X.singularCohomologyModule R k M t)
      (X.singularCohomologyModule S k N t') (X.singularCohomologyModule T k P t'') :=
  CosimplicialObject.CupPairing.mk' (X.singularCohomologyCupHom k u μ t t' t'' ht)
    fun _ _ α ↦ ModuleCat.hom_ext <| TensorProduct.ext' fun a b ↦
      TopCat.singularCup_naturality (X.map α.op) k u μ t t' t'' ht a b

/-- The cup pairing of the cosimplicial modules of cohomology is, in every simplicial degree, the
cup product. -/
lemma singularCohomologyCupPairing_μ_tmul (t t' t'' : ℕ) (ht : t + t' = t'')
    (n : SimplexCategory) (a : (X.obj (op n)).singularCohomology R k M t)
    (b : (X.obj (op n)).singularCohomology S k N t') :
    ((X.singularCohomologyCupPairing k u μ t t' t'' ht).μ n).hom (a ⊗ₜ[k] b) =
      (X.obj (op n)).singularCup k u μ t t' t'' ht a b := by
  rw [singularCohomologyCupPairing, CosimplicialObject.CupPairing.mk'_μ,
    singularCohomologyCupHom_tmul]

/-- The comparison of the complexes of vertical cohomology modules with the alternating coface map
complexes of the cosimplicial modules of cohomology carries the product on the cohomology of the
columns to the cosimplicial cup product of the cup pairing of cohomology. -/
private lemma columnHomologyComplexSingularCochainBicomplexIso_hom_f_columnHomologyProduct
    (t t' t'' : ℕ) (ht : t + t' = t'') (s s' s'' : ℕ) (hs : s + s' = s'')
    (a : ((X.singularCochainBicomplex R k M).columnHomologyComplex t).X s)
    (b : ((X.singularCochainBicomplex S k N).columnHomologyComplex t').X s') :
    ((X.columnHomologyComplexSingularCochainBicomplexIso T k P t'').hom.f s'').hom
        ((X.cochainBicomplexPairing k u μ).columnHomologyProduct s s' s'' hs t t' t'' ht a b) =
      (X.singularCohomologyCupPairing k u μ t t' t'' ht).cupBilin s s' s'' hs
        (((X.columnHomologyComplexSingularCochainBicomplexIso R k M t).hom.f s).hom a)
        (((X.columnHomologyComplexSingularCochainBicomplexIso S k N t').hom.f s').hom b) := by
  -- the comparisons are identities in every degree
  have he {R M : C} (t s : ℕ)
      (x : ((X.singularCochainBicomplex R k M).columnHomologyComplex t).X s) :
      ((X.columnHomologyComplexSingularCochainBicomplexIso R k M t).hom.f s).hom x = x :=
    congrArg (fun f ↦ f.hom x) (X.columnHomologyComplexSingularCochainBicomplexIso_hom_f R k M t s)
  rw [he, he, he]
  -- The terms of the two complexes agree only by unfolding the alternating coface map complex, so
  -- the remaining evaluation formulas are composed as terms.
  exact (X.columnHomologyProduct_cochainBicomplexPairing k u μ s s' s'' hs t t' t'' ht a b).trans
    (((X.singularCohomologyCupPairing k u μ t t' t'' ht).cupBilin_apply s s' s'' hs a b).trans
      (X.singularCohomologyCupPairing_μ_tmul k u μ t t' t'' ht ⦋s''⦌ _ _)).symm

/-- **The product on the second page** of the filtration of the bicomplex of singular cochains by
the simplicial degree. For `α ∈ Hˢ(s ↦ Hᵗ(X_s; M))` and `β ∈ H^{s'}(s' ↦ H^{t'}(X_{s'}; N))` it is
`(-1)^{t s'}` times the product of the cosimplicial cup product
`CategoryTheory.CosimplicialObject.CupPairing.cupBilin` of the cup pairing of cohomology. -/
theorem cochainBicomplexPairing_pageProduct_cohomologyEquivPageTwo
    {s t s' t' s'' t'' a b n : ℕ}
    (h : a + b = n) (ha : s + t = a) (hb : s' + t' = b) (hs : s + s' = s'') (ht : t + t' = t'')
    (α : ((alternatingCofaceMapComplex _).obj (X.singularCohomologyModule R k M t)).homology s)
    (β : ((alternatingCofaceMapComplex _).obj
      (X.singularCohomologyModule S k N t')).homology s') :
    (X.cochainBicomplexPairing k u μ).pageProduct 2 s s' s'' (by omega) a b n h
        (X.cohomologyEquivPageTwo R k M s t a ha α)
        (X.cohomologyEquivPageTwo S k N s' t' b hb β) =
      (-1 : ℤ) ^ (t * s') • X.cohomologyEquivPageTwo T k P s'' t'' n (by omega)
        (TauCeti.CochainComplex.moduleCatHomologyMap₂
          (X.singularCohomologyCupPairing k u μ t t' t'' ht).cupBilin
          (X.singularCohomologyCupPairing k u μ t t' t'' ht).d_cupBilin s s' s'' hs α β) := by
  obtain ⟨α, rfl⟩ := (HomologicalComplex.homologyMapIso
    (X.columnHomologyComplexSingularCochainBicomplexIso R k M t) s).toLinearEquiv.surjective α
  obtain ⟨β, rfl⟩ := (HomologicalComplex.homologyMapIso
    (X.columnHomologyComplexSingularCochainBicomplexIso S k N t') s').toLinearEquiv.surjective β
  have key := TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂
    (fun s s' s'' hs ↦ (X.cochainBicomplexPairing k u μ).columnHomologyProduct s s' s'' hs
      t t' t'' ht) ((X.cochainBicomplexPairing k u μ).d_columnHomologyProduct ht)
    (X.singularCohomologyCupPairing k u μ t t' t'' ht).cupBilin
    (X.singularCohomologyCupPairing k u μ t t' t'' ht).d_cupBilin
    (X.columnHomologyComplexSingularCochainBicomplexIso R k M t).hom
    (X.columnHomologyComplexSingularCochainBicomplexIso S k N t').hom
    (X.columnHomologyComplexSingularCochainBicomplexIso T k P t'').hom
    (X.columnHomologyComplexSingularCochainBicomplexIso_hom_f_columnHomologyProduct k u μ
      t t' t'' ht)
    s s' s'' hs α β
  refine (congrArg₂ (fun x y ↦ (X.cochainBicomplexPairing k u μ).pageProduct 2 s s' s''
      (by omega) a b n h x y) (X.cohomologyEquivPageTwo_homologyMap R k M s t a ha α)
    (X.cohomologyEquivPageTwo_homologyMap S k N s' t' b hb β)).trans ?_
  refine ((X.cochainBicomplexPairing k u μ).pageProduct_columnHomologyEquivPageTwo
    h ha hb hs ht α β).trans (congrArg ((-1 : ℤ) ^ (t * s') • ·) ?_)
  exact (X.cohomologyEquivPageTwo_homologyMap T k P s'' t'' n (by omega) _).symm.trans
    (congrArg (X.cohomologyEquivPageTwo T k P s'' t'' n (by omega)) key)

end SecondPage

end CategoryTheory.SimplicialObject
