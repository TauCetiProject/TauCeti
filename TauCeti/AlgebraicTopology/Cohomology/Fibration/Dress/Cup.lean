/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.CupPairing
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.Dress.DoubleComplex
public import TauCeti.AlgebraicTopology.Cohomology.SimplicialSpace.Cup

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

The bicomplex is that of the singular cochains of a simplicial space, so it has the cup product of
`CategoryTheory.SimplicialObject.cochainBicomplexPairing`, here `TopCat.Hom.simplexLiftsPairing`.
For `a ∈ Cᵗ(simplexLifts p s; M)` and
`b ∈ C^{t'}(simplexLifts p s'; N)` the product is `a|[0, …, s] ⌣ b|[s, …, s + s']`, a cochain of
degree `t + t'` on `simplexLifts p (s + s')`. `HomologicalComplex₂.Pairing` provides the products on
the total complex and on all pages of the column filtration, for which every differential is a
derivation (`HomologicalComplex₂.Pairing.pageD_pageProduct`).

These products are identified on the first two pages and on the abutment.

* On the first page `E₁^{s,s+t} ≅ Hᵗ(simplexLifts p s; M)` the product of `x` and `y` is
  `(-1)^{t s'}` times the cup product of their restrictions to the front `s`-face and to the back
  `s'`-face. This holds for every simplicial space, by
  `CategoryTheory.SimplicialObject.cochainBicomplexPairing_pageProduct_columnHomologyEquivPageOne`.
* If `p` is a Serre fibration, the second page is the cohomology of the base with values in the
  local system of the cohomology of the fibres, `E₂^{s,s+t} ≅ Hˢ(B; Hᵗ(F; M))`
  (`TauCeti.TopCat.cohomologyEquivPageTwo`), and the product of `α` and `β` is `(-1)^{t s'}` times
  their cup product with local coefficients, through the cup product of the cohomology of the fibres
  (`TauCeti.TopCat.simplexLiftsPairing_pageProduct_cohomologyEquivPageTwo`).
* The quasi-isomorphism `TopCat.Hom.simplexLiftsTotalπ` from the total complex to the singular
  cochain complex of `E` carries the product to the cup product of cochains on the nose
  (`TopCat.Hom.simplexLiftsTotalπ_total`), and so to the cup product on `H^•(E)`
  (`TopCat.Hom.homologyMap_simplexLiftsTotalπ_homologyProduct`).

The last statement holds on cochains because the quasi-isomorphism only sees the bidegrees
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
* `TauCeti.TopCat.cohomologyEquivPageTwo`: the second page for a Serre fibration.
* `TauCeti.TopCat.simplexLiftsPairing_pageProduct_cohomologyEquivPageTwo`: the product on it is, up
  to sign, the cup product with local coefficients.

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

/-- **The cup product on Dress's double complex**, a pairing of the bicomplexes of cochains of the
simplicial space of lifts: `a|[0, …, s] ⌣ b|[s, …, s + s']` for `a` of bidegree `(s, t)` and `b` of
bidegree `(s', t')`. It is the case of the simplicial space of lifts of
`CategoryTheory.SimplicialObject.cochainBicomplexPairing`. -/
abbrev simplexLiftsPairing :
    Pairing (p.simplexLiftsBicomplex R k M) (p.simplexLiftsBicomplex S k N)
      (p.simplexLiftsBicomplex T k P) :=
  p.simplexLifts.cochainBicomplexPairing k u μ

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The value at `constLift σ` of the restriction of a `0`-cochain along a simplicial structure map
is its value at the corresponding face of `σ`. The map `β`, necessarily the identity, is the form
in which the front and back `0`-faces of a `0`-simplex arise. -/
private lemma ιChainComplex_constLift_map {n m : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (β : ⦋0⦌ ⟶ ⦋0⦌)
    (a : ((TopCat.toSSet.obj (p.simplexLifts.obj (op ⦋m⦌))).chainComplex R).X 0 ⟶ M)
    (σ : (TopCat.toSSet.obj E) _⦋n⦌) :
    (TopCat.toSSet.obj (p.simplexLifts.obj (op ⦋n⦌))).ιChainComplex
        ((TopCat.toSSet.obj (p.simplexLifts.obj (op ⦋n⦌))).map β.op (p.constLift σ)) ≫
          (((p.simplexLifts.singularCochains R k M).map α).f 0).hom a =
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
  refine (congrArg (_ ≫ ·) (((p.simplexLifts.singularCochainPairing k u μ).pairing_μ_apply
    s 0 s' 0 n 0 hs rfl a b).trans
      (p.simplexLifts.singularCochainPairing_μ_apply k u μ _ 0 0 0 rfl _ _))).trans ?_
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
  induction x using total_induction with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | ι s t hs x =>
    induction y using total_induction with
    | zero => simp only [map_zero]
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | ι s' t' hs' y =>
      rw [π_eq_add] at hs hs'
      rw [Pairing.total_ιTotal_ιTotal _ h hs hs' rfl rfl, map_zsmul]
      by_cases ht : t = 0
      · by_cases ht' : t' = 0
        · subst ht ht'
          obtain rfl : s = a := by omega
          obtain rfl : s' = b := by omega
          rw [Nat.zero_mul, pow_zero, one_smul, ιTotal_simplexLiftsTotalπ_f_zero_apply,
            ιTotal_simplexLiftsTotalπ_f_zero_apply]
          subst h
          exact (p.ιTotal_simplexLiftsTotalπ_f_zero_apply T k P (s + s') _).trans
            (p.constLiftCochains_simplexLiftsPairing_μ k u μ s s' _ rfl x y)
        · rw [p.ιTotal_simplexLiftsTotalπ_f_of_ne_zero_apply _ _ _ _ _ _ _ (by omega),
            p.ιTotal_simplexLiftsTotalπ_f_of_ne_zero_apply _ _ _ _ _ _ _ ht']
          simp only [smul_zero, map_zero]
      · rw [p.ιTotal_simplexLiftsTotalπ_f_of_ne_zero_apply _ _ _ _ _ _ _ (by omega),
          p.ιTotal_simplexLiftsTotalπ_f_of_ne_zero_apply _ _ _ _ _ _ _ ht]
        simp only [LinearMap.zero_apply, smul_zero, map_zero]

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
  rw [TauCeti.singularCup_def]
  exact TauCeti.ChainComplex.homologyMap_moduleCatHomologyMap₂_eq_cup
    (E.alexanderWhitneyDiagonal u) μ
    (p.simplexLiftsPairing k u μ).total (p.simplexLiftsPairing k u μ).d_total
    (p.simplexLiftsTotalπ R k M) (p.simplexLiftsTotalπ S k N) (p.simplexLiftsTotalπ T k P)
    (p.simplexLiftsTotalπ_total k u μ) a b n h α β

end Cup

end TopCat.Hom

/-! ### The second page for a Serre fibration -/

namespace TauCeti.TopCat

open LocalCoefficientSystem

variable {E B : TopCat.{w}} {p : E ⟶ B} (hp : serreFibrations p) {A : Type w} [CommRing A]

section Page

variable (R : ModuleCat.{w} A) (k : Type w) [CommRing k] [Linear k (ModuleCat.{w} A)]
  (M : ModuleCat.{w} A)

/-- **The second page for a Serre fibration.** The second page of the filtration of the bicomplex
`Cᵗ(simplexLifts p s; M)` by the simplicial degree is the cohomology of the base with values in the
local system of the cohomology of the fibres: `Hˢ(B; Hᵗ(F; M)) ≅ E₂^{s,s+t}`. -/
def cohomologyEquivPageTwo (s t n : ℕ) (h : s + t = n) :
    cohomology (serreFiberCohomologyLocalSystem hp R k M t) s ≃ₗ[k]
      (p.simplexLiftsBicomplex R k M).totalColumnFiltration.page 2 s n :=
  (cohomologyIsoSimplexLifts hp R k M t s).toLinearEquiv ≪≫ₗ
    p.simplexLifts.cohomologyEquivPageTwo R k M s t n h

/-- The identification of the second page is that of the simplicial space of lifts, after the
isomorphism `TauCeti.TopCat.cohomologyIsoSimplexLifts` from the cohomology of the base to the
cohomology of the cosimplicial module `s ↦ Hᵗ(simplexLifts p s; M)`. -/
lemma cohomologyEquivPageTwo_apply (s t n : ℕ) (h : s + t = n)
    (x : cohomology (serreFiberCohomologyLocalSystem hp R k M t) s) :
    cohomologyEquivPageTwo hp R k M s t n h x =
      p.simplexLifts.cohomologyEquivPageTwo R k M s t n h
        ((cohomologyIsoSimplexLifts hp R k M t s).hom x) :=
  (rfl)

end Page

variable {R S T M N P : ModuleCat.{w} A} (k : Type w) [CommRing k] [Linear k (ModuleCat.{w} A)]
  [MonoidalLinear k (ModuleCat.{w} A)] (v : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P)

/-- **The product on the second page for a Serre fibration.** Under
`E₂^{s,s+t} ≅ Hˢ(B; Hᵗ(F; M))`, the product of `α ∈ Hˢ(B; Hᵗ(F; M))` and
`β ∈ H^{s'}(B; H^{t'}(F; N))` is `(-1)^{t s'}` times their cup product with local coefficients,
through the cup product `Hᵗ(F; M) ⊗ H^{t'}(F; N) ⟶ H^{t + t'}(F; P)` of the cohomology of the
fibres. -/
theorem simplexLiftsPairing_pageProduct_cohomologyEquivPageTwo {s t s' t' s'' t'' a b n : ℕ}
    (h : a + b = n) (ha : s + t = a) (hb : s' + t' = b) (hs : s + s' = s'') (ht : t + t' = t'')
    (α : cohomology (serreFiberCohomologyLocalSystem hp R k M t) s)
    (β : cohomology (serreFiberCohomologyLocalSystem hp S k N t') s') :
    (p.simplexLiftsPairing k v μ).pageProduct 2 s s' s'' (by omega) a b n h
        (cohomologyEquivPageTwo hp R k M s t a ha α)
        (cohomologyEquivPageTwo hp S k N s' t' b hb β) =
      (-1 : ℤ) ^ (t * s') • cohomologyEquivPageTwo hp T k P s'' t'' n (by omega)
        (cup.{w, w} (serreFiberCohomologyLocalSystemCup hp k v μ t t' t'' ht) s s' s'' hs α β) := by
  rw [cohomologyEquivPageTwo_apply, cohomologyEquivPageTwo_apply, cohomologyEquivPageTwo_apply,
    cohomologyIsoSimplexLifts_hom_cup]
  exact p.simplexLifts.cochainBicomplexPairing_pageProduct_cohomologyEquivPageTwo k v μ
    h ha hb hs ht _ _

end TauCeti.TopCat
