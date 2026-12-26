/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Bicomplex.Pairing
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.Dress.DoubleComplex
public import TauCeti.AlgebraicTopology.CosimplicialObject.Bicomplex

/-!
# Cup products on Dress's double complex

Let `p : E ⟶ B` be a continuous map. The singular cochains `Cᵗ(simplexLifts p s; M)` of the
simplicial space of lifts of singular simplices of `B` form a bicomplex of modules
(`TopCat.Hom.simplexLiftsBicomplex`), whose total complex computes the cohomology of `E`. Its
filtration by the simplicial degree `s` (`HomologicalComplex₂.totalColumnFiltration`) gives a
spectral sequence of submodule pages, and this file puts products on it. This bicomplex is the
module form of Dress's double complex `TopCat.Hom.simplexLiftsDoubleComplex`, whose spectral
sequence `TopCat.Hom.dressSpectralSequence` is, for a Serre fibration, the cohomological Serre
spectral sequence. The comparison of the pages of the column filtration with
`TopCat.Hom.dressSpectralSequence` is not proved here.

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
  `s'`-face (`TopCat.Hom.simplexLiftsPairing_pageProduct_columnHomologyEquivPageOne`).
* The quasi-isomorphism `TopCat.Hom.simplexLiftsTotalπ` from the total complex to the singular
  cochain complex of `E` carries the product to the cup product of cochains on the nose
  (`TopCat.Hom.simplexLiftsTotalπ_total`), and so to the cup product on `H^•(E)`
  (`TopCat.Hom.homologyMap_simplexLiftsTotalπ_homologyProduct`).

The second statement holds on cochains because the quasi-isomorphism only sees the bidegrees
`(n, 0)`. There it evaluates a cochain at the singular `0`-simplex `TopCat.Hom.constLift p σ` given
by a singular `n`-simplex `σ` of `E`. The restrictions of this `0`-simplex to the front and back
faces are the ones given by the front and back faces of `σ`
(`TopCat.Hom.simplexLifts_map_app_constLift`), so the product becomes the Alexander–Whitney formula.

The ring `k` lies in the universe of the morphisms of `C`, where the modules of cochains live, as
products of cosimplicial modules use the tensor product of modules in a single universe.

## Main definitions and results

* `TopCat.Hom.simplexLiftsPairing`: the cup product of these bicomplexes.
* `TopCat.Hom.simplexLiftsTotalπ_total`: the quasi-isomorphism is multiplicative on cochains.
* `TopCat.Hom.homologyMap_simplexLiftsTotalπ_homologyProduct`: it is multiplicative on cohomology.
* `TopCat.Hom.simplexLiftsPairing_pageProduct_columnHomologyEquivPageOne`: the product on the first
  page.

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
lemma constLiftCochains_simplexLiftsPairing_μ (s s' n : ℕ) (hs : s + s' = n)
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
          exact (h0 T P (s + s') _).trans
            (p.constLiftCochains_simplexLiftsPairing_μ k u μ s s' _ rfl x y)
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
theorem simplexLiftsPairing_pageProduct_columnHomologyEquivPageOne {s t s' t' s'' t'' a b n : ℕ}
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
