/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.Order.Fin.Tuple
public import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplexOne
public import TauCeti.Algebra.Homology.Monoidal.Summand
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Pairing
public import TauCeti.CategoryTheory.Monoidal.Preadditive
import Mathlib.Tactic.FinCases

/-!
# The shuffle map

Let `C` be a preadditive monoidal category with `w`-small coproducts, in which tensoring on either
side preserves `w`-small coproducts (for instance `ModuleCat k`).  For simplicial sets `K` and `L`
and objects `R` and `S` of `C`, the shuffle map of Eilenberg and Mac Lane is the morphism of chain
complexes `SSet.shuffle K L R S` from `K.chainComplex R ⊗ L.chainComplex S`, the tensor product of
the simplicial chains of the factors, to `(K ⊗ L).chainComplex (R ⊗ S)`, the simplicial chains of
the product `K × L`.  The tensor product of chain complexes is Mathlib's monoidal structure on
`ChainComplex C ℕ`, whose differential is `d (a ⊗ b) = d a ⊗ b + (-1)^p a ⊗ d b` for `a` of
degree `p`.  The shuffle map is the other half, besides the Alexander–Whitney map
`SSet.alexanderWhitney`, of the Eilenberg–Zilber comparison between chains on a product and tensor
products of chains.

The shuffle map is first constructed on the standard simplices.  The shuffle chain
`SSet.shuffleChain T p q (p + q)` is a `(p + q)`-chain of `Δ[p] ⊗ Δ[q]` with coefficients in `T`.
Unwinding its recursion, it is the signed sum of the nondegenerate `(p + q)`-simplices of
`Δ[p] ⊗ Δ[q]`: the monotone lattice paths from `(0, 0)` to `(p, q)`, each with the sign
`(-1)^N`, where `N` counts the pairs of a vertical step followed, later on the path, by a
horizontal step.  Here a path is built from its first step: either a horizontal step `(0, 0) →
(1, 0)` followed by a path from `(1, 0)`, or a vertical step `(0, 0) → (0, 1)` followed by a path
from `(0, 1)` with the sign `(-1)^p`.  The two cases are the cone from `(0, 0)`
(`SSet.stdSimplex.prodConeChain`) on the shuffle chains of `Δ[p - 1] ⊗ Δ[q]` and `Δ[p] ⊗ Δ[q - 1]`,
pushed along the zeroth face maps.  The shuffle map then sends the summand of a `p`-simplex `x` of
`K` and a `q`-simplex `y` of `L` to the image of the shuffle chain under the map
`Δ[p] ⊗ Δ[q] ⟶ K ⊗ L` classifying `(x, y)` (`SSet.ιChainComplex_tensorHom_ιChainComplex_shuffle_f`).
This is the classical formula `x ⊗ y ↦ ∑ ± (s_ν x, s_μ y)` over the `(p, q)`-shuffles `(μ, ν)`,
the interval case is stated explicitly by `SSet.shuffleChain_right_interval`, while the
general case uses the recursion.

The boundary of the cone is `∂ (c σ) = σ - c (∂ σ)` in positive degrees
(`SSet.stdSimplex.prodConeChain_d`).  An induction on the degree then shows that the boundary of
the shuffle chain is the alternating sum of its faces in the first factor plus `(-1)^p` times the
alternating sum of its faces in the second factor, which is exactly the statement that the shuffle
map is a morphism of chain complexes.

## Main definitions and results

* `SSet.stdSimplex.coneChain`: the cone from the vertex `0` on the simplicial chains of `Δ[a]`,
  with `SSet.stdSimplex.coneChain_d` and `SSet.stdSimplex.coneChain_zero_d` its boundary formulas.
* `SSet.stdSimplex.prodConeChain`: the cone from the vertex `(0, 0)` on the simplicial chains of
  `Δ[a] ⊗ Δ[b]`, with `SSet.stdSimplex.prodConeChain_d` its boundary formula.
* `SSet.shuffleChain`: the shuffle chain of `Δ[p] ⊗ Δ[q]`, with its defining recursion
  `SSet.shuffleChain_zero_zero`, `SSet.shuffleChain_succ_zero`, `SSet.shuffleChain_zero_succ` and
  `SSet.shuffleChain_succ_succ`, its values `SSet.shuffleChain_zero_left` on a vertex and a
  simplex and `SSet.shuffleChain_zero_right` on a simplex and a vertex, its boundary formula
  `SSet.shuffleChain_d_succ_succ`,
  `SSet.shuffleChain_d_succ_zero` and `SSet.shuffleChain_d_zero_succ`, and its naturality in the
  coefficient object.
* `SSet.shuffleChain_chainComplexMap_braiding`: the swap `Δ[p] ⊗ Δ[q] ⟶ Δ[q] ⊗ Δ[p]` sends the
  shuffle chain of `Δ[p] ⊗ Δ[q]` to `(-1)^(p * q)` times that of `Δ[q] ⊗ Δ[p]`.
* `SSet.shuffle`: the shuffle map, a morphism of chain complexes.
* `SSet.ιChainComplex_tensorHom_ιChainComplex_shuffle_f`: its value on the summand of a pair of
  simplices, `SSet.ιChainComplex_tensorHom_ιChainComplex_shuffle_f_zero` in degree zero,
  `SSet.ιChainComplex_tensorHom_ιChainComplex_shuffle_f_snd` on a vertex and a simplex followed by
  the projection to the second factor, `SSet.ιChainComplex_tensorHom_ιChainComplex_shuffle_f_fst`
  on a simplex and a vertex followed by the projection to the first factor, and
  `SSet.ιChainComplex_tensorHom_ιChainComplex_shuffle_f_one_one` on two `1`-simplices.
* `SSet.shuffle_naturality`: it is natural in both simplicial sets.
* `SSet.shuffle_coefficient_naturality`: it is natural in both coefficient objects.

* `SSet.shuffleChain_right_interval`: the signed native prism expansion in every degree.

## References

* S. Eilenberg and S. Mac Lane, *On the groups `H(Π, n)`, I*, Ann. of Math. 58 (1953).
* S. Eilenberg and J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953).
* C. Weibel, *An Introduction to Homological Algebra*, Section 8.5.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial HomologicalComplex

universe w v u

namespace SSet

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

namespace stdSimplex

/-- The cone from the vertex `0` on a simplex `x` of the standard simplex `Δ[a]`: the simplex
whose vertices are `0, x 0, …, x m`. -/
def cone {a m : ℕ} (x : (Δ[a] : SSet.{w}) _⦋m⦌) : (Δ[a] : SSet.{w}) _⦋m + 1⦌ :=
  objMk ⟨Matrix.vecCons 0 x, (monotone_apply x).vecCons (Fin.zero_le _)⟩

@[simp]
lemma cone_apply_zero {a m : ℕ} (x : (Δ[a] : SSet.{w}) _⦋m⦌) : cone x 0 = 0 := (rfl)

@[simp]
lemma cone_apply_succ {a m : ℕ} (x : (Δ[a] : SSet.{w}) _⦋m⦌) (i : Fin (m + 1)) :
    cone x i.succ = x i := (rfl)

/-- The zeroth face of the cone on `x` is `x`. -/
@[simp]
lemma δ_zero_cone {a m : ℕ} (x : (Δ[a] : SSet.{w}) _⦋m⦌) : Δ[a].δ 0 (cone x) = x := by
  ext j
  simp [δ_apply]

/-- The `(i + 1)`-st face of the cone on `x` is the cone on the `i`-th face of `x`. -/
@[simp]
lemma δ_succ_cone {a m : ℕ} (x : (Δ[a] : SSet.{w}) _⦋m + 1⦌) (i : Fin (m + 2)) :
    Δ[a].δ i.succ (cone x) = cone (Δ[a].δ i x) := by
  ext j
  cases j using Fin.cases with
  | zero => simp [δ_apply]
  | succ j => simp [δ_apply, Fin.succ_succAbove_succ]

/-- The second face (index `1`) of the cone on a vertex `x` is the vertex `0`. -/
lemma δ_one_cone {a : ℕ} (x : (Δ[a] : SSet.{w}) _⦋0⦌) : Δ[a].δ 1 (cone x) = const a 0 _ := by
  ext j
  fin_cases j
  -- both vertices are `0`
  rfl

/-- The cone on the zeroth face of the top simplex of `Δ[q]` is the top simplex of `Δ[q + 1]`:
both have the vertices `0, 1, …, q + 1`. -/
lemma cone_δ_zero_yonedaEquiv_id (q : ℕ) :
    cone ((stdSimplex.δ 0).app _ (yonedaEquiv (𝟙 (Δ[q] : SSet.{w})))) =
      yonedaEquiv (𝟙 (Δ[q + 1] : SSet.{w})) :=
  stdSimplex.ext _ _ fun j ↦ by
    cases j using Fin.cases with
    | zero => rfl
    | succ j => rfl

/-- A map of standard simplices which fixes the vertex `0` commutes with cones. -/
lemma map_cone {a b m : ℕ} (g : ⦋a⦌ ⟶ ⦋b⦌) (hg : g.toOrderHom 0 = 0)
    (x : (Δ[a] : SSet.{w}) _⦋m⦌) :
    (stdSimplex.map g).app _ (cone x) = cone ((stdSimplex.map g).app _ x) := by
  ext j
  cases j using Fin.cases with
  | zero => exact congrArg Fin.val hg
  -- both sides are `g` evaluated at the vertex `x j`
  | succ j => rfl

/-- The cone from the vertex `(0, 0)` on a simplex of the product `Δ[a] ⊗ Δ[b]`. -/
def prodCone {a b m : ℕ} (x : ((Δ[a] : SSet.{w}) ⊗ Δ[b]) _⦋m⦌) :
    ((Δ[a] : SSet.{w}) ⊗ Δ[b]) _⦋m + 1⦌ :=
  (cone x.1, cone x.2)

/-- The zeroth face of the cone on a simplex `x` of `Δ[a] ⊗ Δ[b]` is `x`. -/
lemma δ_zero_prodCone {a b m : ℕ} (x : ((Δ[a] : SSet.{w}) ⊗ Δ[b]) _⦋m⦌) :
    ((Δ[a] : SSet.{w}) ⊗ Δ[b]).δ 0 (prodCone x) = x :=
  Prod.ext (δ_zero_cone _) (δ_zero_cone _)

/-- The `(i + 1)`-st face of the cone on a simplex `x` of `Δ[a] ⊗ Δ[b]` is the cone on the `i`-th
face of `x`. -/
lemma δ_succ_prodCone {a b m : ℕ} (x : ((Δ[a] : SSet.{w}) ⊗ Δ[b]) _⦋m + 1⦌) (i : Fin (m + 2)) :
    ((Δ[a] : SSet.{w}) ⊗ Δ[b]).δ i.succ (prodCone x) =
      prodCone (((Δ[a] : SSet.{w}) ⊗ Δ[b]).δ i x) :=
  Prod.ext (δ_succ_cone _ _) (δ_succ_cone _ _)

section Chain

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]

variable (a b : ℕ) (T : C)

/-- The cone from the vertex `0`, as a map raising the degree of the simplicial chains of `Δ[a]`
by one.  It is a contracting homotopy in positive degrees (`SSet.stdSimplex.coneChain_d`), and in
degree zero it contracts onto the vertex `0` (`SSet.stdSimplex.coneChain_zero_d`). -/
def coneChain (m : ℕ) :
    ((Δ[a] : SSet.{w}).chainComplex T).X m ⟶ ((Δ[a] : SSet.{w}).chainComplex T).X (m + 1) :=
  Cofan.IsColimit.desc (isColimitChainComplexXCofan _ T m) fun x ↦
    (Δ[a] : SSet.{w}).ιChainComplex (cone x)

@[reassoc (attr := simp)]
lemma ιChainComplex_coneChain {m : ℕ} (x : (Δ[a] : SSet.{w}) _⦋m⦌) :
    (Δ[a] : SSet.{w}).ιChainComplex (R := T) x ≫ coneChain a T m =
      (Δ[a] : SSet.{w}).ιChainComplex (cone x) :=
  Cofan.IsColimit.fac _ _ x

/-- The cone on the simplicial chains of `Δ[a]` is a contracting homotopy in positive degrees:
`∂ (c ∘ σ) = σ - c ∘ ∂ σ` for a chain `σ` of positive degree. -/
lemma coneChain_d (m : ℕ) :
    coneChain a T (m + 1) ≫ ((Δ[a] : SSet.{w}).chainComplex T).d (m + 1 + 1) (m + 1) =
      𝟙 _ - ((Δ[a] : SSet.{w}).chainComplex T).d (m + 1) m ≫ coneChain a T m := by
  ext x
  simp only [ιChainComplex_coneChain_assoc, ιChainComplex_d, Preadditive.comp_sub,
    Category.comp_id, ιChainComplex_d_assoc, Preadditive.sum_comp, Preadditive.zsmul_comp,
    ιChainComplex_coneChain]
  rw [Fin.sum_univ_succ, δ_zero_cone, Fin.val_zero, pow_zero, one_smul]
  simp only [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib,
    sub_eq_add_neg, δ_succ_cone]

/-- The map on the `0`-chains of `Δ[a]` which sends the summand of every vertex to the summand of
the vertex `0`. -/
def constZeroChain :
    ((Δ[a] : SSet.{w}).chainComplex T).X 0 ⟶ ((Δ[a] : SSet.{w}).chainComplex T).X 0 :=
  Cofan.IsColimit.desc (isColimitChainComplexXCofan _ T 0) fun _ ↦
    (Δ[a] : SSet.{w}).ιChainComplex (const a 0 _)

@[reassoc (attr := simp)]
lemma ιChainComplex_constZeroChain (x : (Δ[a] : SSet.{w}) _⦋0⦌) :
    (Δ[a] : SSet.{w}).ιChainComplex (R := T) x ≫ constZeroChain a T =
      (Δ[a] : SSet.{w}).ιChainComplex (const a 0 _) :=
  Cofan.IsColimit.fac _ _ x

/-- In degree zero, the boundary of the cone on a vertex `x` is `x` minus the vertex `0`. -/
lemma coneChain_zero_d :
    coneChain a T 0 ≫ ((Δ[a] : SSet.{w}).chainComplex T).d 1 0 = 𝟙 _ - constZeroChain a T := by
  ext x
  simp [ιChainComplex_d, Fin.sum_univ_two, δ_one_cone, sub_eq_add_neg]

/-- Collapsing every vertex onto the vertex `0` kills boundaries. -/
@[reassoc (attr := simp)]
lemma d_constZeroChain :
    ((Δ[a] : SSet.{w}).chainComplex T).d 1 0 ≫ constZeroChain a T = 0 := by
  ext x
  simp [Fin.sum_univ_two]

/-- The cone on simplicial chains of `Δ[a]` is natural in the coefficient object. -/
@[reassoc]
lemma coneChain_chainComplexFunctor_map_app_f {T' : C} (u : T ⟶ T') (m : ℕ) :
    coneChain a T m ≫ (((chainComplexFunctor C).map u).app (Δ[a] : SSet.{w})).f (m + 1) =
      (((chainComplexFunctor C).map u).app (Δ[a] : SSet.{w})).f m ≫ coneChain a T' m := by
  ext x
  rw [ιChainComplex_coneChain_assoc, SSet.ιChainComplex_chainComplexFunctor_map_app_f,
    SSet.ιChainComplex_chainComplexFunctor_map_app_f_assoc, ιChainComplex_coneChain]

/-- Collapsing every vertex onto the vertex `0` is natural in the coefficient object. -/
@[reassoc]
lemma constZeroChain_chainComplexFunctor_map_app_f {T' : C} (u : T ⟶ T') :
    constZeroChain a T ≫ (((chainComplexFunctor C).map u).app (Δ[a] : SSet.{w})).f 0 =
      (((chainComplexFunctor C).map u).app (Δ[a] : SSet.{w})).f 0 ≫ constZeroChain a T' := by
  ext x
  rw [ιChainComplex_constZeroChain_assoc, SSet.ιChainComplex_chainComplexFunctor_map_app_f,
    SSet.ιChainComplex_chainComplexFunctor_map_app_f_assoc, ιChainComplex_constZeroChain]

/-- The cone from the vertex `(0, 0)`, as a map raising the degree of the simplicial chains of
`Δ[a] ⊗ Δ[b]` by one.  It is a contracting homotopy in positive degrees
(`SSet.stdSimplex.prodConeChain_d`). -/
def prodConeChain (m : ℕ) :
    (((Δ[a] : SSet.{w}) ⊗ Δ[b]).chainComplex T).X m ⟶
      (((Δ[a] : SSet.{w}) ⊗ Δ[b]).chainComplex T).X (m + 1) :=
  Cofan.IsColimit.desc (isColimitChainComplexXCofan _ T m) fun x ↦
    ((Δ[a] : SSet.{w}) ⊗ Δ[b]).ιChainComplex (prodCone x)

@[reassoc (attr := simp)]
lemma ιChainComplex_prodConeChain {m : ℕ} (x : ((Δ[a] : SSet.{w}) ⊗ Δ[b]) _⦋m⦌) :
    ((Δ[a] : SSet.{w}) ⊗ Δ[b]).ιChainComplex (R := T) x ≫ prodConeChain a b T m =
      ((Δ[a] : SSet.{w}) ⊗ Δ[b]).ιChainComplex (prodCone x) :=
  Cofan.IsColimit.fac _ _ x

/-- The cone on the simplicial chains of `Δ[a] ⊗ Δ[b]` is a contracting homotopy in positive
degrees: `∂ (c ∘ σ) = σ - c ∘ ∂ σ` for a chain `σ` of positive degree. -/
lemma prodConeChain_d (m : ℕ) :
    prodConeChain a b T (m + 1) ≫
        (((Δ[a] : SSet.{w}) ⊗ Δ[b]).chainComplex T).d (m + 1 + 1) (m + 1) =
      𝟙 _ - (((Δ[a] : SSet.{w}) ⊗ Δ[b]).chainComplex T).d (m + 1) m ≫ prodConeChain a b T m := by
  ext x
  simp only [ιChainComplex_prodConeChain_assoc, ιChainComplex_d, Preadditive.comp_sub,
    Category.comp_id, ιChainComplex_d_assoc, Preadditive.sum_comp, Preadditive.zsmul_comp,
    ιChainComplex_prodConeChain]
  rw [Fin.sum_univ_succ, δ_zero_prodCone, Fin.val_zero, pow_zero, one_smul]
  simp only [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib,
    sub_eq_add_neg]
  refine congrArg (_ + ·) (congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [δ_succ_prodCone]

variable {a b} in
/-- A map of products of standard simplices which commutes with the cones commutes with the
cone on simplicial chains. -/
@[reassoc]
lemma chainComplexMap_f_prodConeChain {a' b' : ℕ}
    (f : (Δ[a] : SSet.{w}) ⊗ Δ[b] ⟶ (Δ[a'] : SSet.{w}) ⊗ Δ[b'])
    (hf : ∀ (m : ℕ) (x : ((Δ[a] : SSet.{w}) ⊗ Δ[b]) _⦋m⦌),
      f.app _ (prodCone x) = prodCone (f.app _ x)) (m : ℕ) :
    (chainComplexMap f T).f m ≫ prodConeChain a' b' T m =
      prodConeChain a b T m ≫ (chainComplexMap f T).f (m + 1) := by
  ext x
  simp only [ι_chainComplexMap_f_assoc]
  rw [ιChainComplex_prodConeChain, ιChainComplex_prodConeChain_assoc, ι_chainComplexMap_f, hf]

/-- The cone on simplicial chains of `Δ[a] ⊗ Δ[b]` is natural in the coefficient object. -/
@[reassoc]
lemma prodConeChain_chainComplexFunctor_map_app_f {T' : C} (u : T ⟶ T') (m : ℕ) :
    prodConeChain a b T m ≫
        (((chainComplexFunctor C).map u).app ((Δ[a] : SSet.{w}) ⊗ Δ[b])).f (m + 1) =
      (((chainComplexFunctor C).map u).app ((Δ[a] : SSet.{w}) ⊗ Δ[b])).f m ≫
        prodConeChain a b T' m := by
  ext x
  rw [ιChainComplex_prodConeChain_assoc,
    SSet.ιChainComplex_chainComplexFunctor_map_app_f,
    SSet.ιChainComplex_chainComplexFunctor_map_app_f_assoc, ιChainComplex_prodConeChain]

end Chain

end stdSimplex

section ShuffleChain

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (T : C)

open stdSimplex

private lemma whiskerRight_app_prodCone {p q : ℕ} (k : Fin (p + 1)) {m : ℕ}
    (x : ((Δ[p] : SSet.{w}) ⊗ Δ[q]) _⦋m⦌) :
    (stdSimplex.δ k.succ ▷ (Δ[q] : SSet.{w})).app _ (prodCone x) =
      prodCone ((stdSimplex.δ k.succ ▷ (Δ[q] : SSet.{w})).app _ x) :=
  -- a whiskered map acts on the components of a simplex of a product separately
  Prod.ext (map_cone (SimplexCategory.δ k.succ) (Fin.succ_succAbove_zero k) x.1) rfl

private lemma whiskerLeft_app_prodCone {p q : ℕ} (k : Fin (q + 1)) {m : ℕ}
    (x : ((Δ[p] : SSet.{w}) ⊗ Δ[q]) _⦋m⦌) :
    ((Δ[p] : SSet.{w}) ◁ stdSimplex.δ k.succ).app _ (prodCone x) =
      prodCone (((Δ[p] : SSet.{w}) ◁ stdSimplex.δ k.succ).app _ x) :=
  -- a whiskered map acts on the components of a simplex of a product separately
  Prod.ext rfl (map_cone (SimplexCategory.δ k.succ) (Fin.succ_succAbove_zero k) x.2)

private lemma braiding_hom_app_prodCone {p q m : ℕ} (x : ((Δ[p] : SSet.{w}) ⊗ Δ[q]) _⦋m⦌) :
    (β_ (Δ[p] : SSet.{w}) Δ[q]).hom.app _ (prodCone x) =
      prodCone ((β_ (Δ[p] : SSet.{w}) Δ[q]).hom.app _ x) :=
  -- the swap of simplicial sets exchanges the two components of a simplex of the product
  rfl

/-- The step adding a first horizontal edge: the face `δ 0` in the first factor followed by the
cone from `(0, 0)`. -/
private def hStep (p q n : ℕ) :
    (((Δ[p] : SSet.{w}) ⊗ Δ[q]).chainComplex T).X n ⟶
      (((Δ[p + 1] : SSet.{w}) ⊗ Δ[q]).chainComplex T).X (n + 1) :=
  (chainComplexMap (stdSimplex.δ 0 ▷ (Δ[q] : SSet.{w})) T).f n ≫ prodConeChain (p + 1) q T n

/-- The step adding a first vertical edge: the face `δ 0` in the second factor followed by the
cone from `(0, 0)`. -/
private def vStep (p q n : ℕ) :
    (((Δ[p] : SSet.{w}) ⊗ Δ[q]).chainComplex T).X n ⟶
      (((Δ[p] : SSet.{w}) ⊗ Δ[q + 1]).chainComplex T).X (n + 1) :=
  (chainComplexMap ((Δ[p] : SSet.{w}) ◁ stdSimplex.δ 0) T).f n ≫ prodConeChain p (q + 1) T n

/-- The alternating sum of the faces in the first factor. -/
private def xFaces (p q n : ℕ) :
    (((Δ[p] : SSet.{w}) ⊗ Δ[q]).chainComplex T).X n ⟶
      (((Δ[p + 1] : SSet.{w}) ⊗ Δ[q]).chainComplex T).X n :=
  ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) •
    (chainComplexMap (stdSimplex.δ j ▷ (Δ[q] : SSet.{w})) T).f n

/-- The alternating sum of the faces in the second factor. -/
private def yFaces (p q n : ℕ) :
    (((Δ[p] : SSet.{w}) ⊗ Δ[q]).chainComplex T).X n ⟶
      (((Δ[p] : SSet.{w}) ⊗ Δ[q + 1]).chainComplex T).X n :=
  ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) •
    (chainComplexMap ((Δ[p] : SSet.{w}) ◁ stdSimplex.δ j) T).f n

private lemma hStep_d (p q n : ℕ) :
    hStep T p q (n + 1) ≫ (((Δ[p + 1] : SSet.{w}) ⊗ Δ[q]).chainComplex T).d (n + 1 + 1) (n + 1) =
      (chainComplexMap (stdSimplex.δ 0 ▷ (Δ[q] : SSet.{w})) T).f (n + 1) -
        (((Δ[p] : SSet.{w}) ⊗ Δ[q]).chainComplex T).d (n + 1) n ≫ hStep T p q n := by
  rw [hStep, hStep, Category.assoc, prodConeChain_d, Preadditive.comp_sub, Category.comp_id,
    (chainComplexMap _ T).comm_assoc]

private lemma vStep_d (p q n : ℕ) :
    vStep T p q (n + 1) ≫ (((Δ[p] : SSet.{w}) ⊗ Δ[q + 1]).chainComplex T).d (n + 1 + 1) (n + 1) =
      (chainComplexMap ((Δ[p] : SSet.{w}) ◁ stdSimplex.δ 0) T).f (n + 1) -
        (((Δ[p] : SSet.{w}) ⊗ Δ[q]).chainComplex T).d (n + 1) n ≫ vStep T p q n := by
  rw [vStep, vStep, Category.assoc, prodConeChain_d, Preadditive.comp_sub, Category.comp_id,
    (chainComplexMap _ T).comm_assoc]

private lemma hStep_whiskerRight_succ (p q n : ℕ) (k : Fin (p + 2)) :
    hStep T p q n ≫ (chainComplexMap (stdSimplex.δ k.succ ▷ (Δ[q] : SSet.{w})) T).f (n + 1) =
      (chainComplexMap (stdSimplex.δ k ▷ (Δ[q] : SSet.{w})) T).f n ≫ hStep T (p + 1) q n := by
  rw [hStep, hStep, Category.assoc, ← chainComplexMap_f_prodConeChain _ _
      (fun _ x ↦ whiskerRight_app_prodCone k x),
    chainComplexMap_f_comp_assoc, chainComplexMap_f_comp_assoc, ← comp_whiskerRight,
    ← comp_whiskerRight, stdSimplex.δ_comp_δ (Fin.zero_le k), Fin.castSucc_zero]

private lemma hStep_whiskerLeft_succ (p q n : ℕ) (k : Fin (q + 1)) :
    hStep T p q n ≫ (chainComplexMap ((Δ[p + 1] : SSet.{w}) ◁ stdSimplex.δ k.succ) T).f (n + 1) =
      (chainComplexMap ((Δ[p] : SSet.{w}) ◁ stdSimplex.δ k.succ) T).f n ≫
        hStep T p (q + 1) n := by
  rw [hStep, hStep, Category.assoc, ← chainComplexMap_f_prodConeChain _ _
      (fun _ x ↦ whiskerLeft_app_prodCone k x),
    chainComplexMap_f_comp_assoc, chainComplexMap_f_comp_assoc, whisker_exchange]

private lemma vStep_whiskerLeft_succ (p q n : ℕ) (k : Fin (q + 2)) :
    vStep T p q n ≫ (chainComplexMap ((Δ[p] : SSet.{w}) ◁ stdSimplex.δ k.succ) T).f (n + 1) =
      (chainComplexMap ((Δ[p] : SSet.{w}) ◁ stdSimplex.δ k) T).f n ≫ vStep T p (q + 1) n := by
  rw [vStep, vStep, Category.assoc, ← chainComplexMap_f_prodConeChain _ _
      (fun _ x ↦ whiskerLeft_app_prodCone k x),
    chainComplexMap_f_comp_assoc, chainComplexMap_f_comp_assoc, ← whiskerLeft_comp,
    ← whiskerLeft_comp, stdSimplex.δ_comp_δ (Fin.zero_le k), Fin.castSucc_zero]

private lemma vStep_whiskerRight_succ (p q n : ℕ) (k : Fin (p + 1)) :
    vStep T p q n ≫ (chainComplexMap (stdSimplex.δ k.succ ▷ (Δ[q + 1] : SSet.{w})) T).f (n + 1) =
      (chainComplexMap (stdSimplex.δ k.succ ▷ (Δ[q] : SSet.{w})) T).f n ≫
        vStep T (p + 1) q n := by
  rw [vStep, vStep, Category.assoc, ← chainComplexMap_f_prodConeChain _ _
      (fun _ x ↦ whiskerRight_app_prodCone k x),
    chainComplexMap_f_comp_assoc, chainComplexMap_f_comp_assoc, ← whisker_exchange]

/-- The first horizontal edge followed by the first vertical face is the first vertical edge
followed by the first horizontal face: both send a simplex `σ` to the cone on `σ` shifted
diagonally. -/
@[reassoc]
private lemma whiskerLeft_hStep (p q n : ℕ) :
    (chainComplexMap ((Δ[p] : SSet.{w}) ◁ stdSimplex.δ 0) T).f n ≫ hStep T p (q + 1) n =
      (chainComplexMap (stdSimplex.δ 0 ▷ (Δ[q] : SSet.{w})) T).f n ≫ vStep T (p + 1) q n := by
  rw [hStep, vStep, chainComplexMap_f_comp_assoc, chainComplexMap_f_comp_assoc, whisker_exchange]

@[reassoc]
private lemma hStep_xFaces (p q n : ℕ) :
    hStep T p q n ≫ xFaces T (p + 1) q (n + 1) =
      hStep T p q n ≫ (chainComplexMap (stdSimplex.δ 0 ▷ (Δ[q] : SSet.{w})) T).f (n + 1) -
        xFaces T p q n ≫ hStep T (p + 1) q n := by
  rw [xFaces, xFaces, Fin.sum_univ_succ, Preadditive.comp_add, Preadditive.comp_sum,
    Preadditive.sum_comp]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
    Preadditive.comp_neg, Preadditive.comp_zsmul, Preadditive.zsmul_comp, hStep_whiskerRight_succ,
    Finset.sum_neg_distrib, sub_eq_add_neg]

@[reassoc]
private lemma vStep_yFaces (p q n : ℕ) :
    vStep T p q n ≫ yFaces T p (q + 1) (n + 1) =
      vStep T p q n ≫ (chainComplexMap ((Δ[p] : SSet.{w}) ◁ stdSimplex.δ 0) T).f (n + 1) -
        yFaces T p q n ≫ vStep T p (q + 1) n := by
  rw [yFaces, yFaces, Fin.sum_univ_succ, Preadditive.comp_add, Preadditive.comp_sum,
    Preadditive.sum_comp]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
    Preadditive.comp_neg, Preadditive.comp_zsmul, Preadditive.zsmul_comp, vStep_whiskerLeft_succ,
    Finset.sum_neg_distrib, sub_eq_add_neg]

@[reassoc]
private lemma hStep_yFaces (p q n : ℕ) :
    hStep T p q n ≫ yFaces T (p + 1) q (n + 1) =
      hStep T p q n ≫ (chainComplexMap ((Δ[p + 1] : SSet.{w}) ◁ stdSimplex.δ 0) T).f (n + 1) +
        yFaces T p q n ≫ hStep T p (q + 1) n -
        (chainComplexMap ((Δ[p] : SSet.{w}) ◁ stdSimplex.δ 0) T).f n ≫ hStep T p (q + 1) n := by
  rw [yFaces, yFaces, Preadditive.comp_sum, Preadditive.sum_comp]
  simp only [Fin.sum_univ_succ (n := q + 1), Fin.val_zero, pow_zero, one_smul, Fin.val_succ,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp, hStep_whiskerLeft_succ]
  abel

@[reassoc]
private lemma vStep_xFaces (p q n : ℕ) :
    vStep T p q n ≫ xFaces T p (q + 1) (n + 1) =
      vStep T p q n ≫ (chainComplexMap (stdSimplex.δ 0 ▷ (Δ[q + 1] : SSet.{w})) T).f (n + 1) +
        xFaces T p q n ≫ vStep T (p + 1) q n -
        (chainComplexMap (stdSimplex.δ 0 ▷ (Δ[q] : SSet.{w})) T).f n ≫ vStep T (p + 1) q n := by
  rw [xFaces, xFaces, Preadditive.comp_sum, Preadditive.sum_comp]
  simp only [Fin.sum_univ_succ (n := p + 1), Fin.val_zero, pow_zero, one_smul, Fin.val_succ,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp, vStep_whiskerRight_succ]
  abel

/-- The unique vertex of `Δ[0] ⊗ Δ[0]`. -/
private def vertex : ((Δ[0] : SSet.{w}) ⊗ Δ[0]) _⦋0⦌ := (yonedaEquiv (𝟙 _), yonedaEquiv (𝟙 _))

private lemma eq_vertex (x : ((Δ[0] : SSet.{w}) ⊗ Δ[0]) _⦋0⦌) : x = vertex :=
  Prod.ext (stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
    (stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)

/-- **The shuffle chain** of `Δ[p] ⊗ Δ[q]` with coefficients in `T`, a chain of degree
`n = p + q`.  It is defined by recursion on the first step of a lattice path from `(0, 0)` to
`(p, q)`: the shuffle chain of `Δ[0] ⊗ Δ[0]` is its unique vertex (`SSet.shuffleChain_zero_zero`),
and otherwise it is the cone from `(0, 0)` on the shuffle chain of `Δ[p - 1] ⊗ Δ[q]` pushed along
the zeroth face `Δ[p - 1] ⟶ Δ[p]`, plus `(-1)^p` times the cone on the shuffle chain of
`Δ[p] ⊗ Δ[q - 1]` pushed along the zeroth face `Δ[q - 1] ⟶ Δ[q]`, where a term is absent when the
corresponding index is zero (`SSet.shuffleChain_succ_zero`, `SSet.shuffleChain_zero_succ` and
`SSet.shuffleChain_succ_succ`). -/
def shuffleChain : (p q n : ℕ) → p + q = n →
    (T ⟶ (((Δ[p] : SSet.{w}) ⊗ Δ[q]).chainComplex T).X n)
  | 0, 0, 0, _ => ((Δ[0] : SSet.{w}) ⊗ Δ[0]).ιChainComplex vertex
  | p + 1, 0, n + 1, _ => shuffleChain p 0 n (by omega) ≫
      (chainComplexMap (stdSimplex.δ 0 ▷ (Δ[0] : SSet.{w})) T).f n ≫ prodConeChain (p + 1) 0 T n
  | 0, q + 1, n + 1, _ => shuffleChain 0 q n (by omega) ≫
      (chainComplexMap ((Δ[0] : SSet.{w}) ◁ stdSimplex.δ 0) T).f n ≫ prodConeChain 0 (q + 1) T n
  | p + 1, q + 1, n + 1, _ =>
      shuffleChain p (q + 1) n (by omega) ≫
          (chainComplexMap (stdSimplex.δ 0 ▷ (Δ[q + 1] : SSet.{w})) T).f n ≫
            prodConeChain (p + 1) (q + 1) T n +
        (-1 : ℤ) ^ (p + 1) • shuffleChain (p + 1) q n (by omega) ≫
          (chainComplexMap ((Δ[p + 1] : SSet.{w}) ◁ stdSimplex.δ 0) T).f n ≫
            prodConeChain (p + 1) (q + 1) T n
  | 0, 0, _ + 1, h | _ + 1, _, 0, h | 0, _ + 1, 0, h => absurd h (by omega)

variable {T} in
/-- The shuffle chain is natural in the coefficient object. -/
@[reassoc]
lemma shuffleChain_chainComplexFunctor_map_app_f {T' : C} (u : T ⟶ T') :
    ∀ (p q n : ℕ) (h : p + q = n), shuffleChain T p q n h ≫
        (((chainComplexFunctor C).map u).app ((Δ[p] : SSet.{w}) ⊗ Δ[q])).f n =
      u ≫ shuffleChain T' p q n h
  | 0, 0, 0, _ => by
    rw [shuffleChain, shuffleChain, SSet.ιChainComplex_chainComplexFunctor_map_app_f]
  | p + 1, 0, n + 1, _ => by
    simp only [shuffleChain, Category.assoc, prodConeChain_chainComplexFunctor_map_app_f,
      chainComplexMap_f_chainComplexFunctor_map_app_f_assoc,
      reassoc_of% (shuffleChain_chainComplexFunctor_map_app_f u p 0 n (by omega))]
  | 0, q + 1, n + 1, _ => by
    simp only [shuffleChain, Category.assoc, prodConeChain_chainComplexFunctor_map_app_f,
      chainComplexMap_f_chainComplexFunctor_map_app_f_assoc,
      reassoc_of% (shuffleChain_chainComplexFunctor_map_app_f u 0 q n (by omega))]
  | p + 1, q + 1, n + 1, _ => by
    simp only [shuffleChain, Category.assoc, Preadditive.add_comp, Preadditive.zsmul_comp,
      Preadditive.comp_add, Preadditive.comp_zsmul, prodConeChain_chainComplexFunctor_map_app_f,
      chainComplexMap_f_chainComplexFunctor_map_app_f_assoc,
      reassoc_of% (shuffleChain_chainComplexFunctor_map_app_f u p (q + 1) n (by omega)),
      reassoc_of% (shuffleChain_chainComplexFunctor_map_app_f u (p + 1) q n (by omega))]
  | 0, 0, _ + 1, h | _ + 1, _, 0, h | 0, _ + 1, 0, h => absurd h (by omega)

/-- The shuffle chain of `Δ[0] ⊗ Δ[0]` is its unique vertex. -/
lemma shuffleChain_zero_zero (h : 0 + 0 = 0) (x : ((Δ[0] : SSet.{w}) ⊗ Δ[0]) _⦋0⦌) :
    shuffleChain T 0 0 0 h = ((Δ[0] : SSet.{w}) ⊗ Δ[0]).ιChainComplex x := by
  rw [shuffleChain, eq_vertex x]

/-- The shuffle chain of `Δ[p + 1] ⊗ Δ[0]` is the cone on the shuffle chain of `Δ[p] ⊗ Δ[0]`,
pushed along the zeroth face of `Δ[p + 1]`. -/
lemma shuffleChain_succ_zero (p n : ℕ) (h : p + 1 + 0 = n + 1) :
    shuffleChain T (p + 1) 0 (n + 1) h = shuffleChain T p 0 n (by omega) ≫
      (chainComplexMap (stdSimplex.δ 0 ▷ (Δ[0] : SSet.{w})) T).f n ≫
        prodConeChain (p + 1) 0 T n := by
  rw [shuffleChain]

/-- The shuffle chain of `Δ[0] ⊗ Δ[q + 1]` is the cone on the shuffle chain of `Δ[0] ⊗ Δ[q]`,
pushed along the zeroth face of `Δ[q + 1]`. -/
lemma shuffleChain_zero_succ (q n : ℕ) (h : 0 + (q + 1) = n + 1) :
    shuffleChain T 0 (q + 1) (n + 1) h = shuffleChain T 0 q n (by omega) ≫
      (chainComplexMap ((Δ[0] : SSet.{w}) ◁ stdSimplex.δ 0) T).f n ≫
        prodConeChain 0 (q + 1) T n := by
  rw [shuffleChain]

/-- The shuffle chain of `Δ[p + 1] ⊗ Δ[q + 1]` is the cone on the shuffle chain of
`Δ[p] ⊗ Δ[q + 1]` pushed along the zeroth face of `Δ[p + 1]`, plus `(-1)^(p + 1)` times the cone on
the shuffle chain of `Δ[p + 1] ⊗ Δ[q]` pushed along the zeroth face of `Δ[q + 1]`. -/
lemma shuffleChain_succ_succ (p q n : ℕ) (h : p + 1 + (q + 1) = n + 1) :
    shuffleChain T (p + 1) (q + 1) (n + 1) h =
      shuffleChain T p (q + 1) n (by omega) ≫
          (chainComplexMap (stdSimplex.δ 0 ▷ (Δ[q + 1] : SSet.{w})) T).f n ≫
            prodConeChain (p + 1) (q + 1) T n +
        (-1 : ℤ) ^ (p + 1) • shuffleChain T (p + 1) q n (by omega) ≫
          (chainComplexMap ((Δ[p + 1] : SSet.{w}) ◁ stdSimplex.δ 0) T).f n ≫
            prodConeChain (p + 1) (q + 1) T n := by
  rw [shuffleChain]

private lemma prodCone_horizontal_prism {p : ℕ} (r : Fin (p + 1)) :
    prodCone ((stdSimplex.δ 0 ▷ (Δ[1] : SSet.{w})).app _
        (prodStdSimplex₁.nonDegenerateEquiv r).val) =
      (prodStdSimplex₁.nonDegenerateEquiv r.succ).val := by
  apply Prod.ext
  · apply stdSimplex.ext
    intro k
    cases k using Fin.cases with
    | zero => rfl
    | succ k =>
      -- At a successor vertex the cone drops its leading zero (`cone_apply_succ`),
      -- right whiskering applies the vertex map `Fin.succ` of `δ 0`, and the first prism
      -- coordinate is `σ r`, whose vertex map is `r.predAbove`.
      change (r.predAbove k).succ = r.succ.predAbove k.succ
      exact (Fin.succ_predAbove_succ r k).symm
  · apply stdSimplex.ext
    intro k
    cases k using Fin.cases with
    | zero => rfl
    | succ k =>
      -- The second coordinate is `nonDegenerateEquiv_snd = objMk₁ r.succ.castSucc`.
      -- Its vertex evaluation after the cone is the following comparison in `Fin 2`.
      change (if k.castSucc < r.succ.castSucc then (0 : Fin 2) else 1) =
        if k.succ.castSucc < r.succ.succ.castSucc then 0 else 1
      apply if_congr
      · simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
        omega
      · rfl
      · rfl

private lemma prodCone_vertical_top (p : ℕ) (f : (Δ[p] : SSet.{w}) ⟶ Δ[0]) :
    prodCone (((Δ[p] : SSet.{w}) ◁ stdSimplex.δ 0).app _
        (yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 _) f))) =
      (prodStdSimplex₁.nonDegenerateEquiv (0 : Fin (p + 1))).val := by
  apply Prod.ext
  · apply stdSimplex.ext
    intro k
    cases k using Fin.cases with
    | zero => rfl
    | succ i =>
      -- The horizontal component of the lift is the identity; the cone's successor
      -- value is `i`. The first coordinate of the zeroth prism is `σ 0`.
      change i = (0 : Fin (p + 1)).predAbove i.succ
      simp [Fin.predAbove]
  · apply stdSimplex.ext
    intro k
    cases k using Fin.cases with
    | zero => rfl
    | succ i =>
      -- Left whiskering applies `δ 0` to the vertex of the constant simplex `f`;
      -- `nonDegenerateEquiv_snd` gives the right side's `objMk₁` comparison.
      change (SimplexCategory.δ (0 : Fin 2)) ((yonedaEquiv f) i) =
        if i.succ.castSucc < (0 : Fin (p + 1)).succ.castSucc then 0 else 1
      have hi : (yonedaEquiv f) i = 0 := Fin.eq_zero _
      rw [hi]
      simp [Fin.lt_def, SimplexCategory.coe_δ]

/-- **The shuffle chain of a vertex and a simplex**: the shuffle chain of `Δ[0] ⊗ Δ[q]` is the
single `q`-simplex whose first component is the constant simplex of `Δ[0]` and whose second
component is the top simplex of `Δ[q]`. Here it is written as the simplex classified by the map
`(f, 𝟙) : Δ[q] ⟶ Δ[0] ⊗ Δ[q]`, for the unique map `f : Δ[q] ⟶ Δ[0]`. -/
lemma shuffleChain_zero_left (q : ℕ) (h : 0 + q = q) (f : (Δ[q] : SSet.{w}) ⟶ Δ[0]) :
    shuffleChain T 0 q q h = ((Δ[0] : SSet.{w}) ⊗ Δ[q]).ιChainComplex
      (yonedaEquiv (CartesianMonoidalCategory.lift f (𝟙 _))) := by
  induction q with
  | zero => exact shuffleChain_zero_zero T h _
  | succ q ih =>
    rw [shuffleChain_zero_succ, ih _ (stdSimplex.δ 0 ≫ f), ι_chainComplexMap_f_assoc (Δ[0] ⊗ Δ[q]),
      stdSimplex.ιChainComplex_prodConeChain]
    -- the cone on the constant simplex is constant, and the cone on the zeroth face of the top
    -- simplex is the top simplex
    congr 1
    exact Prod.ext (stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
      (stdSimplex.cone_δ_zero_yonedaEquiv_id q)

/-- **The shuffle chain of a simplex and a vertex**: the shuffle chain of `Δ[p] ⊗ Δ[0]` is the
single `p`-simplex whose first component is the top simplex of `Δ[p]` and whose second component
is the constant simplex of `Δ[0]`. Here it is written as the simplex classified by the map
`(𝟙, f) : Δ[p] ⟶ Δ[p] ⊗ Δ[0]`, for the unique map `f : Δ[p] ⟶ Δ[0]`. -/
lemma shuffleChain_zero_right (p : ℕ) (h : p + 0 = p) (f : (Δ[p] : SSet.{w}) ⟶ Δ[0]) :
    shuffleChain T p 0 p h = ((Δ[p] : SSet.{w}) ⊗ Δ[0]).ιChainComplex
      (yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 _) f)) := by
  induction p with
  | zero => exact shuffleChain_zero_zero T h _
  | succ p ih =>
    rw [shuffleChain_succ_zero, ih _ (stdSimplex.δ 0 ≫ f), ι_chainComplexMap_f_assoc (Δ[p] ⊗ Δ[0]),
      stdSimplex.ιChainComplex_prodConeChain]
    -- the cone on the zeroth face of the top simplex is the top simplex, and the cone on the
    -- constant simplex is constant
    congr 1
    exact Prod.ext (stdSimplex.cone_δ_zero_yonedaEquiv_id p)
      (stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)

/-- The swap `Δ[p] ⊗ Δ[q] ⟶ Δ[q] ⊗ Δ[p]` commutes with the cones from `(0, 0)`. -/
@[reassoc]
private lemma prodConeChain_chainComplexMap_braiding (p q m : ℕ) :
    prodConeChain p q T m ≫ (chainComplexMap (β_ (Δ[p] : SSet.{w}) Δ[q]).hom T).f (m + 1) =
      (chainComplexMap (β_ (Δ[p] : SSet.{w}) Δ[q]).hom T).f m ≫ prodConeChain q p T m :=
  (chainComplexMap_f_prodConeChain T _ (fun _ x ↦ braiding_hom_app_prodCone x) m).symm

/-- The swap turns the first horizontal edge into the first vertical edge. -/
@[reassoc]
private lemma chainComplexMap_whiskerRight_braiding (p q n : ℕ) :
    (chainComplexMap (stdSimplex.δ 0 ▷ (Δ[q] : SSet.{w})) T).f n ≫
        (chainComplexMap (β_ (Δ[p + 1] : SSet.{w}) Δ[q]).hom T).f n =
      (chainComplexMap (β_ (Δ[p] : SSet.{w}) Δ[q]).hom T).f n ≫
        (chainComplexMap ((Δ[q] : SSet.{w}) ◁ stdSimplex.δ 0) T).f n := by
  rw [chainComplexMap_f_comp, chainComplexMap_f_comp, BraidedCategory.braiding_naturality_left]

/-- The swap turns the first vertical edge into the first horizontal edge. -/
@[reassoc]
private lemma chainComplexMap_whiskerLeft_braiding (p q n : ℕ) :
    (chainComplexMap ((Δ[p] : SSet.{w}) ◁ stdSimplex.δ 0) T).f n ≫
        (chainComplexMap (β_ (Δ[p] : SSet.{w}) Δ[q + 1]).hom T).f n =
      (chainComplexMap (β_ (Δ[p] : SSet.{w}) Δ[q]).hom T).f n ≫
        (chainComplexMap (stdSimplex.δ 0 ▷ (Δ[p] : SSet.{w})) T).f n := by
  rw [chainComplexMap_f_comp, chainComplexMap_f_comp, BraidedCategory.braiding_naturality_right]

/-- **The shuffle chain is graded symmetric**: the swap `Δ[p] ⊗ Δ[q] ⟶ Δ[q] ⊗ Δ[p]` sends the
shuffle chain of `Δ[p] ⊗ Δ[q]` to `(-1)^(p * q)` times the shuffle chain of `Δ[q] ⊗ Δ[p]`. The swap
exchanges the horizontal and vertical steps of a lattice path, and the sign counts the pairs of a
horizontal and a vertical step. -/
@[reassoc]
lemma shuffleChain_chainComplexMap_braiding : ∀ (p q n : ℕ) (h : p + q = n),
    shuffleChain T p q n h ≫ (chainComplexMap (β_ (Δ[p] : SSet.{w}) Δ[q]).hom T).f n =
      (-1 : ℤ) ^ (p * q) • shuffleChain T q p n (by omega)
  | 0, 0, 0, h => by
    rw [shuffleChain_zero_zero T h vertex, ι_chainComplexMap_f, Nat.mul_zero, pow_zero, one_smul]
    exact congrArg _ (eq_vertex _)
  | p + 1, 0, n + 1, h => by
    rw [shuffleChain_succ_zero, Category.assoc, Category.assoc,
      prodConeChain_chainComplexMap_braiding, chainComplexMap_whiskerRight_braiding_assoc,
      reassoc_of% (shuffleChain_chainComplexMap_braiding p 0 n (by omega)),
      shuffleChain_zero_succ]
    simp only [Nat.mul_zero, pow_zero, one_smul]
  | 0, q + 1, n + 1, h => by
    rw [shuffleChain_zero_succ, Category.assoc, Category.assoc,
      prodConeChain_chainComplexMap_braiding, chainComplexMap_whiskerLeft_braiding_assoc,
      reassoc_of% (shuffleChain_chainComplexMap_braiding 0 q n (by omega)),
      shuffleChain_succ_zero]
    simp only [Nat.zero_mul, pow_zero, one_smul]
  | p + 1, q + 1, n + 1, h => by
    rw [shuffleChain_succ_succ, shuffleChain_succ_succ, Preadditive.add_comp,
      Preadditive.zsmul_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      prodConeChain_chainComplexMap_braiding, chainComplexMap_whiskerRight_braiding_assoc,
      chainComplexMap_whiskerLeft_braiding_assoc,
      reassoc_of% (shuffleChain_chainComplexMap_braiding p (q + 1) n (by omega)),
      reassoc_of% (shuffleChain_chainComplexMap_braiding (p + 1) q n (by omega))]
    simp only [Preadditive.zsmul_comp, smul_add, smul_smul, ← pow_add]
    -- both sides are the same two cones, with signs of the same parities
    have hs : (-1 : ℤ) ^ ((p + 1) * (q + 1) + (q + 1)) = (-1) ^ (p * (q + 1)) := by
      simp [show (p + 1) * (q + 1) + (q + 1) = p * (q + 1) + 2 * (q + 1) by ring, pow_add, pow_mul]
    rw [show p + 1 + (p + 1) * q = (p + 1) * (q + 1) by ring, hs]
    exact add_comm _ _
  | 0, 0, _ + 1, h | _ + 1, _, 0, h | 0, _ + 1, 0, h => absurd h (by omega)

/-- The faces of the shuffle chain in the first factor. -/
private def xFace : (p q n : ℕ) → p + q = n + 1 →
    (T ⟶ (((Δ[p] : SSet.{w}) ⊗ Δ[q]).chainComplex T).X n)
  | 0, _, _, _ => 0
  | p + 1, q, n, h => shuffleChain T p q n (by omega) ≫ xFaces T p q n

/-- The faces of the shuffle chain in the second factor. -/
private def yFace : (p q n : ℕ) → p + q = n + 1 →
    (T ⟶ (((Δ[p] : SSet.{w}) ⊗ Δ[q]).chainComplex T).X n)
  | _, 0, _, _ => 0
  | p, q + 1, n, h => shuffleChain T p q n (by omega) ≫ yFaces T p q n

private lemma prism_horizontal_ι {p : ℕ} (r : Fin (p + 1)) :
    ((Δ[p] : SSet.{w}) ⊗ Δ[1]).ιChainComplex (R := T)
        (prodStdSimplex₁.nonDegenerateEquiv r).val ≫
      (chainComplexMap (stdSimplex.δ 0 ▷ (Δ[1] : SSet.{w})) T).f (p + 1) ≫
        prodConeChain (p + 1) 1 T (p + 1) =
      ((Δ[p + 1] : SSet.{w}) ⊗ Δ[1]).ιChainComplex
        (prodStdSimplex₁.nonDegenerateEquiv r.succ).val := by
  rw [ι_chainComplexMap_f_assoc, stdSimplex.ιChainComplex_prodConeChain,
    prodCone_horizontal_prism]

/-- The shuffle with an interval is its signed sum over Mathlib's actual nondegenerate
prism simplices, in every degree. The two coordinate maps are given by
`prodStdSimplex₁.nonDegenerateEquiv_fst` and `prodStdSimplex₁.nonDegenerateEquiv_snd`. -/
lemma shuffleChain_right_interval (p : ℕ) (h : p + 1 = p + 1) :
    shuffleChain T p 1 (p + 1) h =
      ∑ r : Fin (p + 1), ((-1 : ℤ) ^ (p + (r : ℕ))) •
        ((Δ[p] : SSet.{w}) ⊗ Δ[1]).ιChainComplex
          (prodStdSimplex₁.nonDegenerateEquiv r).val := by
  induction p with
  | zero =>
    rw [shuffleChain_zero_left T 1 h (stdSimplex.map (SimplexCategory.const _ _ 0)),
      Fin.sum_univ_succ]
    simp only [Fin.sum_univ_zero, add_zero, Fin.val_zero, zero_add, pow_zero, one_smul]
    congr 1
    apply Prod.ext
    · apply stdSimplex.ext
      intro k
      fin_cases k <;> rfl
    · apply stdSimplex.ext
      intro k
      fin_cases k <;> rfl
  | succ p ih =>
    rw [shuffleChain_succ_succ, ih _]
    rw [shuffleChain_zero_right T (p + 1) rfl (stdSimplex.map (SimplexCategory.const _ _ 0))]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    conv_lhs => rw [add_comm]
    apply congrArg₂ (· + ·)
    · simp only [ι_chainComplexMap_f_assoc,
        stdSimplex.ιChainComplex_prodConeChain, prodCone_vertical_top]
    · simp only [Preadditive.sum_comp, Preadditive.zsmul_comp]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hs : (-1 : ℤ) ^ (p + 1 + ((r : ℕ) + 1)) = (-1) ^ (p + (r : ℕ)) := by
        have he : p + 1 + ((r : ℕ) + 1) = p + (r : ℕ) + 2 := by omega
        rw [he, pow_add]
        simp
      rw [hs]
      exact congrArg (fun e ↦ ((-1 : ℤ) ^ (p + (r : ℕ))) • e) (prism_horizontal_ι T r)

private lemma shuffleChain_d_zero_one (h : 0 + 1 = 0 + 1) :
    shuffleChain T 0 1 1 h ≫ (((Δ[0] : SSet.{w}) ⊗ Δ[1]).chainComplex T).d 1 0 =
      xFace T 0 1 0 h + (-1 : ℤ) ^ 0 • yFace T 0 1 0 h := by
  rw [shuffleChain_zero_succ, xFace, yFace, yFaces, shuffleChain]
  simp only [Category.assoc, ιChainComplex_prodConeChain_assoc, ι_chainComplexMap_f_assoc,
    ιChainComplex_d, Preadditive.comp_add, Preadditive.comp_zsmul, ι_chainComplexMap_f, zero_add,
    Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, δ_zero_prodCone, pow_zero, one_smul]
  congr 3
  exact Prod.ext (stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
    (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)

private lemma shuffleChain_d_one_zero (h : 1 + 0 = 0 + 1) :
    shuffleChain T 1 0 1 h ≫ (((Δ[1] : SSet.{w}) ⊗ Δ[0]).chainComplex T).d 1 0 =
      xFace T 1 0 0 h + (-1 : ℤ) ^ 1 • yFace T 1 0 0 h := by
  rw [shuffleChain_succ_zero, xFace, yFace, xFaces, shuffleChain]
  simp only [Category.assoc, ιChainComplex_prodConeChain_assoc, ι_chainComplexMap_f_assoc,
    ιChainComplex_d, Preadditive.comp_add, Preadditive.comp_zsmul, ι_chainComplexMap_f,
    Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, δ_zero_prodCone, Fin.val_zero, pow_zero,
    one_smul, smul_zero]
  congr 3
  exact Prod.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
    (stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)

/-- The boundary of the shuffle chain: the alternating sum of its faces in the first factor plus
`(-1)^p` times the alternating sum of its faces in the second factor. -/
private lemma shuffleChain_d (n : ℕ) : ∀ (p q : ℕ) (h : p + q = n + 1),
    shuffleChain T p q (n + 1) h ≫ (((Δ[p] : SSet.{w}) ⊗ Δ[q]).chainComplex T).d (n + 1) n =
      xFace T p q n h + (-1 : ℤ) ^ p • yFace T p q n h := by
  -- Each shuffle chain is a sum of cones `hStep` and `vStep`, whose boundaries are given by the
  -- cone formula (`hStep_d`, `vStep_d`); the boundaries of the smaller shuffle chains are known by
  -- induction, and the face sums of the cones are computed by `hStep_xFaces` and its siblings.
  -- The terms left over cancel in pairs by `whiskerLeft_hStep`.
  induction n with
  | zero =>
    rintro (_ | _ | p) (_ | _ | q) h <;> try omega
    · exact shuffleChain_d_zero_one T h
    · exact shuffleChain_d_one_zero T h
  | succ n ih =>
    rintro (_ | p) (_ | q) h
    · omega
    · rcases q with _ | q
      · omega
      rw [shuffleChain_zero_succ, ← vStep, Category.assoc, vStep_d, Preadditive.comp_sub,
        reassoc_of% (ih 0 (q + 1) (by omega))]
      simp only [xFace, yFace, shuffleChain_zero_succ, ← vStep.eq_1, Category.assoc,
        vStep_yFaces, Preadditive.comp_sub, zero_add, pow_zero, one_smul]
    · rcases p with _ | p
      · omega
      rw [shuffleChain_succ_zero, ← hStep, Category.assoc, hStep_d, Preadditive.comp_sub,
        reassoc_of% (ih (p + 1) 0 (by omega))]
      simp only [xFace, yFace, shuffleChain_succ_zero, ← hStep.eq_1, Category.assoc,
        hStep_xFaces, Preadditive.comp_sub, smul_zero, add_zero]
    · rw [shuffleChain_succ_succ, ← hStep, ← vStep, Preadditive.add_comp, Preadditive.zsmul_comp,
        Category.assoc, Category.assoc, hStep_d, vStep_d, Preadditive.comp_sub,
        Preadditive.comp_sub, reassoc_of% (ih p (q + 1) (by omega)),
        reassoc_of% (ih (p + 1) q (by omega))]
      -- unfold the smaller shuffle chains one step, which depends on whether `p` and `q` vanish
      rcases p with _ | p <;> rcases q with _ | q
      all_goals
        simp only [xFace, yFace, shuffleChain_succ_succ, shuffleChain_succ_zero,
          shuffleChain_zero_succ, ← hStep.eq_1, ← vStep.eq_1, Category.assoc,
          Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_sub, Preadditive.zsmul_comp,
          smul_zero, zero_add, add_zero, hStep_xFaces, hStep_yFaces, vStep_xFaces, vStep_yFaces,
          whiskerLeft_hStep]
        module

/-- The boundary of the shuffle chain of `Δ[p + 1] ⊗ Δ[q + 1]`: the alternating sum of its faces
in the first factor plus `(-1)^(p + 1)` times the alternating sum of its faces in the second
factor, each face being the image of a smaller shuffle chain under a face map. -/
lemma shuffleChain_d_succ_succ (p q n : ℕ) (h : p + 1 + (q + 1) = n + 1) :
    shuffleChain T (p + 1) (q + 1) (n + 1) h ≫
        (((Δ[p + 1] : SSet.{w}) ⊗ Δ[q + 1]).chainComplex T).d (n + 1) n =
      shuffleChain T p (q + 1) n (by omega) ≫ ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) •
          (chainComplexMap (stdSimplex.δ j ▷ (Δ[q + 1] : SSet.{w})) T).f n +
        (-1 : ℤ) ^ (p + 1) • shuffleChain T (p + 1) q n (by omega) ≫
          ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) •
            (chainComplexMap ((Δ[p + 1] : SSet.{w}) ◁ stdSimplex.δ j) T).f n :=
  shuffleChain_d T n (p + 1) (q + 1) h

/-- The boundary of the shuffle chain of `Δ[p + 1] ⊗ Δ[0]`: the alternating sum of its faces in
the first factor. -/
lemma shuffleChain_d_succ_zero (p n : ℕ) (h : p + 1 + 0 = n + 1) :
    shuffleChain T (p + 1) 0 (n + 1) h ≫
        (((Δ[p + 1] : SSet.{w}) ⊗ Δ[0]).chainComplex T).d (n + 1) n =
      shuffleChain T p 0 n (by omega) ≫ ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) •
        (chainComplexMap (stdSimplex.δ j ▷ (Δ[0] : SSet.{w})) T).f n := by
  rw [shuffleChain_d, yFace, smul_zero, add_zero, xFace, xFaces]

/-- The boundary of the shuffle chain of `Δ[0] ⊗ Δ[q + 1]`: the alternating sum of its faces in
the second factor. -/
lemma shuffleChain_d_zero_succ (q n : ℕ) (h : 0 + (q + 1) = n + 1) :
    shuffleChain T 0 (q + 1) (n + 1) h ≫
        (((Δ[0] : SSet.{w}) ⊗ Δ[q + 1]).chainComplex T).d (n + 1) n =
      shuffleChain T 0 q n (by omega) ≫ ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) •
        (chainComplexMap ((Δ[0] : SSet.{w}) ◁ stdSimplex.δ j) T).f n := by
  rw [shuffleChain_d, xFace, pow_zero, one_smul, zero_add, yFace, yFaces]

end ShuffleChain

section Shuffle

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C]
  [∀ (X : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft X)]
  [∀ (X : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight X)]
  (K L : SSet.{w}) (R S : C)

/-- The degree-`n` component of the shuffle map. -/
private def shuffleX (n : ℕ) :
    (K.chainComplex R ⊗ L.chainComplex S).X n ⟶ ((K ⊗ L).chainComplex (R ⊗ S)).X n :=
  mapBifunctorDesc fun p q h ↦ tensorChainComplexXDesc fun x y ↦
    shuffleChain (R ⊗ S) p q n h ≫
      (chainComplexMap (yonedaEquiv.symm x ⊗ₘ yonedaEquiv.symm y) (R ⊗ S)).f n

@[reassoc]
private lemma ι_shuffleX {p q n : ℕ} (x : K _⦋p⦌) (y : L _⦋q⦌) (h : p + q = n) :
    (K.ιChainComplex x ⊗ₘ L.ιChainComplex y) ≫
        ιTensorObj (K.chainComplex R) (L.chainComplex S) p q n h ≫ shuffleX K L R S n =
      shuffleChain (R ⊗ S) p q n h ≫
        (chainComplexMap (yonedaEquiv.symm x ⊗ₘ yonedaEquiv.symm y) (R ⊗ S)).f n := by
  simp [shuffleX]

variable {K L R S} in
private lemma ι_D₁_shuffleX {p q n : ℕ} (x : K _⦋p⦌) (y : L _⦋q⦌) (h : p + q = n + 1) :
    (K.ιChainComplex x ⊗ₘ L.ιChainComplex y) ≫
        ιTensorObj (K.chainComplex R) (L.chainComplex S) p q (n + 1) h ≫
          mapBifunctor.D₁ (K.chainComplex R) (L.chainComplex S) (curriedTensor C)
            (ComplexShape.down ℕ) (n + 1) n ≫ shuffleX K L R S n =
      xFace (R ⊗ S) p q n h ≫
        (chainComplexMap (yonedaEquiv.symm x ⊗ₘ yonedaEquiv.symm y) (R ⊗ S)).f n := by
  rcases p with _ | p
  · obtain rfl : q = n + 1 := by omega
    rw [ChainComplex.ιTensorObj_D₁_zero_assoc, zero_comp, comp_zero, xFace, zero_comp]
  · rw [ChainComplex.ιTensorObj_D₁_succ_assoc, tensorHom_comp_whiskerRight_assoc, ιChainComplex_d,
      sum_tensor, Preadditive.sum_comp, xFace, xFaces, Category.assoc, Preadditive.sum_comp,
      Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zsmul_tensorHom, Preadditive.zsmul_comp, ι_shuffleX, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, chainComplexMap_f_comp, whiskerRight_comp_tensorHom,
      stdSimplex.δ_comp_yonedaEquiv_symm]

variable {K L R S} in
private lemma ι_D₂_shuffleX {p q n : ℕ} (x : K _⦋p⦌) (y : L _⦋q⦌) (h : p + q = n + 1) :
    (K.ιChainComplex x ⊗ₘ L.ιChainComplex y) ≫
        ιTensorObj (K.chainComplex R) (L.chainComplex S) p q (n + 1) h ≫
          mapBifunctor.D₂ (K.chainComplex R) (L.chainComplex S) (curriedTensor C)
            (ComplexShape.down ℕ) (n + 1) n ≫ shuffleX K L R S n =
      ((-1 : ℤ) ^ p • yFace (R ⊗ S) p q n h) ≫
        (chainComplexMap (yonedaEquiv.symm x ⊗ₘ yonedaEquiv.symm y) (R ⊗ S)).f n := by
  rcases q with _ | q
  · obtain rfl : p = n + 1 := by omega
    rw [ChainComplex.ιTensorObj_D₂_zero_assoc, zero_comp, comp_zero, yFace, smul_zero,
      zero_comp]
  · simp only [ChainComplex.ιTensorObj_D₂_succ_assoc, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, Category.assoc, tensorHom_comp_whiskerLeft_assoc, ιChainComplex_d,
      tensor_sum, Preadditive.sum_comp, yFace, yFaces, Preadditive.comp_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tensorHom_zsmul, Preadditive.zsmul_comp, ι_shuffleX, chainComplexMap_f_comp,
      whiskerLeft_comp_tensorHom, stdSimplex.δ_comp_yonedaEquiv_symm]

/-- **The shuffle map** `C(K; R) ⊗ C(L; S) ⟶ C(K × L; R ⊗ S)` of Eilenberg and Mac Lane.  It sends
the summand of a `p`-simplex `x` of `K` and a `q`-simplex `y` of `L` to the image of the shuffle
chain `SSet.shuffleChain (R ⊗ S) p q (p + q)` under the map `Δ[p] ⊗ Δ[q] ⟶ K ⊗ L` classifying
`(x, y)` (`SSet.ιChainComplex_tensorHom_ιChainComplex_shuffle_f`).  It is a morphism of chain
complexes for the Koszul sign rule on the tensor product. -/
def shuffle : K.chainComplex R ⊗ L.chainComplex S ⟶ (K ⊗ L).chainComplex (R ⊗ S) where
  f := shuffleX K L R S
  comm' := by
    rintro _ n rfl
    refine mapBifunctor.hom_ext fun p q h ↦ tensorChainComplexX_hom_ext fun x y ↦ ?_
    have hd : (K.chainComplex R ⊗ L.chainComplex S).d (n + 1) n =
        mapBifunctor.D₁ _ _ (curriedTensor C) (ComplexShape.down ℕ) (n + 1) n +
          mapBifunctor.D₂ _ _ (curriedTensor C) (ComplexShape.down ℕ) (n + 1) n :=
      mapBifunctor.d_eq _ _ _ _ _ _
    rw [ι_shuffleX_assoc, (chainComplexMap _ _).comm, ← Category.assoc, shuffleChain_d, hd]
    simp only [Preadditive.add_comp, Preadditive.comp_add]
    rw [ι_D₁_shuffleX, ι_D₂_shuffleX]

/-- The shuffle map on the summand of a `p`-simplex `x` of `K` and a `q`-simplex `y` of `L` is the
image of the shuffle chain of `Δ[p] ⊗ Δ[q]` under the map `Δ[p] ⊗ Δ[q] ⟶ K ⊗ L` classifying
`(x, y)`. -/
@[reassoc (attr := simp)]
lemma ιChainComplex_tensorHom_ιChainComplex_shuffle_f {p q n : ℕ} (x : K _⦋p⦌) (y : L _⦋q⦌)
    (h : p + q = n) :
    (K.ιChainComplex x ⊗ₘ L.ιChainComplex y) ≫
        ιTensorObj (K.chainComplex R) (L.chainComplex S) p q n h ≫ (shuffle K L R S).f n =
      shuffleChain (R ⊗ S) p q n h ≫
        (chainComplexMap (yonedaEquiv.symm x ⊗ₘ yonedaEquiv.symm y) (R ⊗ S)).f n :=
  ι_shuffleX K L R S x y h

/-- In degree zero, the shuffle map sends the summand of a pair of vertices `(x, y)` to the summand
of the vertex `(x, y)` of `K × L`. -/
lemma ιChainComplex_tensorHom_ιChainComplex_shuffle_f_zero (x : K _⦋0⦌) (y : L _⦋0⦌) :
    (K.ιChainComplex x ⊗ₘ L.ιChainComplex y) ≫
        ιTensorObj (K.chainComplex R) (L.chainComplex S) 0 0 0 rfl ≫ (shuffle K L R S).f 0 =
      (K ⊗ L).ιChainComplex (x, y) := by
  rw [ιChainComplex_tensorHom_ιChainComplex_shuffle_f,
    shuffleChain_zero_zero _ _ (yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _))),
    ι_chainComplexMap_f]
  -- the two components of the image of the vertex `(𝟙, 𝟙)` are, by definition, the images of `𝟙`
  -- under the maps classifying `x` and `y`
  exact congrArg _ (Prod.ext (yonedaEquiv_symm_app_id x) (yonedaEquiv_symm_app_id y))

/-- In bidegree `(0, q)`, the shuffle map followed by the projection `K × L ⟶ L` sends the summand
of a vertex `x` of `K` and a `q`-simplex `y` of `L` to the summand of `y`: the shuffle product of a
vertex with a simplex projects onto that simplex. -/
@[reassoc]
lemma ιChainComplex_tensorHom_ιChainComplex_shuffle_f_snd {q : ℕ} (x : K _⦋0⦌) (y : L _⦋q⦌) :
    (K.ιChainComplex x ⊗ₘ L.ιChainComplex y) ≫
        ιTensorObj (K.chainComplex R) (L.chainComplex S) 0 q q (zero_add q) ≫
          (shuffle K L R S).f q ≫
            (chainComplexMap (CartesianMonoidalCategory.snd K L) (R ⊗ S)).f q =
      L.ιChainComplex y := by
  rw [ιChainComplex_tensorHom_ιChainComplex_shuffle_f_assoc,
    shuffleChain_zero_left _ q _ (yonedaEquiv.symm (stdSimplex.const 0 0 _)),
    chainComplexMap_f_comp, ι_chainComplexMap_f]
  exact congrArg _ (yonedaEquiv_symm_app_id y)

/-- In bidegree `(p, 0)`, the shuffle map followed by the projection `K × L ⟶ K` sends the summand
of a `p`-simplex `x` of `K` and a vertex `y` of `L` to the summand of `x`: the shuffle product of a
simplex with a vertex projects onto that simplex. -/
@[reassoc]
lemma ιChainComplex_tensorHom_ιChainComplex_shuffle_f_fst {p : ℕ} (x : K _⦋p⦌) (y : L _⦋0⦌) :
    (K.ιChainComplex x ⊗ₘ L.ιChainComplex y) ≫
        ιTensorObj (K.chainComplex R) (L.chainComplex S) p 0 p (add_zero p) ≫
          (shuffle K L R S).f p ≫
            (chainComplexMap (CartesianMonoidalCategory.fst K L) (R ⊗ S)).f p =
      K.ιChainComplex x := by
  rw [ιChainComplex_tensorHom_ιChainComplex_shuffle_f_assoc,
    shuffleChain_zero_right _ p _ (yonedaEquiv.symm (stdSimplex.const 0 0 _)),
    chainComplexMap_f_comp, ι_chainComplexMap_f]
  exact congrArg _ (yonedaEquiv_symm_app_id x)

/-- In bidegree `(1, 1)`, the shuffle map sends the summand of a pair of `1`-simplices `(x, y)` to
`(s₁ x, s₀ y) - (s₀ x, s₁ y)`, the classical formula for the shuffle product of two
`1`-simplices. -/
@[reassoc]
lemma ιChainComplex_tensorHom_ιChainComplex_shuffle_f_one_one (x : K _⦋1⦌) (y : L _⦋1⦌) :
    (K.ιChainComplex x ⊗ₘ L.ιChainComplex y) ≫
        ιTensorObj (K.chainComplex R) (L.chainComplex S) 1 1 2 rfl ≫ (shuffle K L R S).f 2 =
      (K ⊗ L).ιChainComplex ((K.σ 1 x, L.σ 0 y) : (K ⊗ L) _⦋2⦌) -
        (K ⊗ L).ιChainComplex ((K.σ 0 x, L.σ 1 y) : (K ⊗ L) _⦋2⦌) := by
  rw [ιChainComplex_tensorHom_ιChainComplex_shuffle_f, shuffleChain_succ_succ,
    shuffleChain_zero_succ, shuffleChain_succ_zero,
    shuffleChain_zero_zero _ _ (yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _)))]
  simp only [Category.assoc, Preadditive.add_comp, Preadditive.zsmul_comp,
    ι_chainComplexMap_f_assoc, stdSimplex.ιChainComplex_prodConeChain_assoc, ι_chainComplexMap_f]
  rw [show ((-1 : ℤ) ^ (0 + 1)) = -1 from rfl, neg_one_zsmul, ← sub_eq_add_neg]
  -- each component of the two iterated cones is the image of `x` or `y` under a degeneracy, as
  -- one checks on the three vertices
  congr 2 <;> refine Prod.ext ?_ ?_ <;> dsimp <;>
    (first
      | refine congrArg (fun f : ⦋2⦌ ⟶ ⦋1⦌ ↦ K.map f.op x) ?_
      | refine congrArg (fun f : ⦋2⦌ ⟶ ⦋1⦌ ↦ L.map f.op y) ?_) <;>
    ext i : 3 <;> fin_cases i <;> rfl

variable {K L} in
/-- The shuffle map is natural in both simplicial sets. -/
@[reassoc]
lemma shuffle_naturality {K' L' : SSet.{w}} (f : K ⟶ K') (g : L ⟶ L') :
    (chainComplexMap f R ⊗ₘ chainComplexMap g S) ≫ shuffle K' L' R S =
      shuffle K L R S ≫ chainComplexMap (f ⊗ₘ g) (R ⊗ S) := by
  ext n : 1
  refine mapBifunctor.hom_ext fun p q h ↦ tensorChainComplexX_hom_ext fun x y ↦ ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ι_tensorHom_f_assoc,
    tensorHom_comp_tensorHom_assoc, ι_chainComplexMap_f, ι_chainComplexMap_f,
    ιChainComplex_tensorHom_ιChainComplex_shuffle_f,
    ιChainComplex_tensorHom_ιChainComplex_shuffle_f_assoc, chainComplexMap_f_comp,
    tensorHom_comp_tensorHom, yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]

variable {R S} in
/-- The shuffle map is natural in both coefficient objects. -/
@[reassoc]
lemma shuffle_coefficient_naturality {R' S' : C} (f : R ⟶ R') (g : S ⟶ S') :
    (((chainComplexFunctor C).map f).app K ⊗ₘ ((chainComplexFunctor C).map g).app L) ≫
        shuffle K L R' S' =
      shuffle K L R S ≫ ((chainComplexFunctor C).map (f ⊗ₘ g)).app (K ⊗ L) := by
  ext n : 1
  refine mapBifunctor.hom_ext fun p q h ↦ tensorChainComplexX_hom_ext fun x y ↦ ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ι_tensorHom_f_assoc,
    tensorHom_comp_tensorHom_assoc,
    SSet.ιChainComplex_chainComplexFunctor_map_app_f,
    SSet.ιChainComplex_chainComplexFunctor_map_app_f, ← tensorHom_comp_tensorHom_assoc,
    ιChainComplex_tensorHom_ιChainComplex_shuffle_f,
    ιChainComplex_tensorHom_ιChainComplex_shuffle_f_assoc,
    chainComplexMap_f_chainComplexFunctor_map_app_f,
    shuffleChain_chainComplexFunctor_map_app_f_assoc]

end Shuffle

end SSet
