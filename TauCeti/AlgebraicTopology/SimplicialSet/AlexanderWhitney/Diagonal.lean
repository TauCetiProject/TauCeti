/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Tensor.Cochain
public import TauCeti.AlgebraicTopology.SimplicialSet.AlexanderWhitney.Basic

/-!
# The Alexander–Whitney diagonal of a simplicial set

Let `C` be a preadditive monoidal category with coproducts and let `K` be a simplicial set. For a
coefficient morphism `u : T ⟶ R ⊗ S`, the **Alexander–Whitney diagonal**
`K.alexanderWhitneyDiagonal u : C(K; T) ⟶ C(K; R) ⊗ C(K; S)` is `u`, followed by the chain map
induced by the diagonal `K ⟶ K × K` and by the Alexander–Whitney map
`SSet.alexanderWhitney K K R S`. It sends a simplex `σ` of dimension `n` to
`∑_{p + q = n} σ|[0, …, p] ⊗ σ|[p, …, n]`, after `u`. Cup products of simplicial cochains are taken
along it. For the singular simplicial set of a space `X` it is the Alexander–Whitney diagonal
`TopCat.alexanderWhitneyDiagonal` of `X`.

## Main definitions and results

* `SSet.alexanderWhitneyDiagonal`: the Alexander–Whitney diagonal.
* `SSet.ιChainComplex_alexanderWhitneyDiagonal_f`: its value on a simplex.
* `SSet.ιChainComplex_alexanderWhitneyDiagonal_f_tensorCochain`: the tensor product of two
  cochains, precomposed with the diagonal, on a simplex.
* `SSet.alexanderWhitneyDiagonal_naturality`, `SSet.alexanderWhitneyDiagonal_comp_tensorHom`: it is
  natural in the simplicial set and in the coefficients of its two factors.
* `SSet.alexanderWhitneyDiagonal_coefficient_naturality`: compatible maps between coefficient
  diagonals give the corresponding square of chain maps.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, for the front and back faces of a simplex.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial HomologicalComplex

universe w v u

namespace SSet

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C] [HasCoproducts.{w} C] {R S T : C}

/-- **The Alexander–Whitney diagonal** `C(K; T) ⟶ C(K; R) ⊗ C(K; S)` of a simplicial set `K`: the
coefficient morphism `u : T ⟶ R ⊗ S`, followed by the chain map induced by the diagonal
`K ⟶ K × K` and by the Alexander–Whitney map `SSet.alexanderWhitney K K R S`. -/
def alexanderWhitneyDiagonal (K : SSet.{w}) (u : T ⟶ R ⊗ S) :
    K.chainComplex T ⟶ K.chainComplex R ⊗ K.chainComplex S :=
  ((chainComplexFunctor C).map u).app K ≫
    chainComplexMap (lift (𝟙 K) (𝟙 K)) (R ⊗ S) ≫ alexanderWhitney K K R S

/-- The Alexander–Whitney diagonal factors through coefficient change and the diagonal of the
simplicial set. -/
lemma alexanderWhitneyDiagonal_def (K : SSet.{w}) (u : T ⟶ R ⊗ S) :
    K.alexanderWhitneyDiagonal u =
      ((chainComplexFunctor C).map u).app K ≫
        chainComplexMap (lift (𝟙 K) (𝟙 K)) (R ⊗ S) ≫ alexanderWhitney K K R S :=
  (rfl)

/-- The Alexander–Whitney diagonal sends an `n`-simplex `σ` to
`∑_{p + q = n} σ|[0, …, p] ⊗ σ|[p, …, n]`, after the coefficient morphism `u`. -/
@[reassoc (attr := simp)]
lemma ιChainComplex_alexanderWhitneyDiagonal_f (K : SSet.{w}) (u : T ⟶ R ⊗ S) {n : ℕ}
    (σ : K _⦋n⦌) :
    K.ιChainComplex σ ≫ (K.alexanderWhitneyDiagonal u).f n =
      u ≫ ∑ p : Fin (n + 1),
        (K.ιChainComplex (K.map (SimplexCategory.subinterval 0 p (by omega)).op σ) ⊗ₘ
          K.ιChainComplex (K.map (SimplexCategory.subinterval p (n - p) (by omega)).op σ)) ≫
          ιTensorObj _ _ (p : ℕ) (n - p) n (by omega) := by
  simp only [alexanderWhitneyDiagonal, comp_f, ιChainComplex_chainComplexFunctor_map_app_f_assoc,
    ι_chainComplexMap_f_assoc]
  -- the diagonal sends `σ` to the pair `(σ, σ)`
  exact congrArg (u ≫ ·) (ιChainComplex_alexanderWhitney_f K K R S (n := n) (σ, σ))

/-- The tensor product of cochains `φ` of degree `p` and `ψ` of degree `q`
(`TauCeti.ChainComplex.tensorCochain`), precomposed with the Alexander–Whitney diagonal, sends a
`(p + q)`-simplex `σ` to `φ` of the front `p`-face of `σ` tensored with `ψ` of its back `q`-face,
followed by `μ`, after the coefficient morphism `u`.  This evaluates both the cup and the cap
product of simplicial cochains on a simplex. -/
lemma ιChainComplex_alexanderWhitneyDiagonal_f_tensorCochain (K : SSet.{w}) (u : T ⟶ R ⊗ S)
    {M N P : C} (μ : M ⊗ N ⟶ P) (p q n : ℕ) (h : p + q = n)
    (φ : (K.chainComplex R).X p ⟶ M) (ψ : (K.chainComplex S).X q ⟶ N) (σ : K _⦋n⦌) :
    K.ιChainComplex σ ≫ (K.alexanderWhitneyDiagonal u).f n ≫
        TauCeti.ChainComplex.tensorCochain μ φ ψ n =
      u ≫ ((K.ιChainComplex (K.map (SimplexCategory.subinterval 0 p (by omega)).op σ) ≫ φ) ⊗ₘ
          (K.ιChainComplex (K.map (SimplexCategory.subinterval p q (by omega)).op σ) ≫ ψ)) ≫
        μ := by
  subst h
  -- the summand of bidegree `(p, j)` for `j = q`, stated for any such `j`
  have key : ∀ (j : ℕ) (hj : j = q) (hj' : p + j ≤ p + q) (hj'' : p + j = p + q),
      (K.ιChainComplex (K.map (SimplexCategory.subinterval 0 p (by omega)).op σ) ⊗ₘ
        K.ιChainComplex (R := S) (K.map (SimplexCategory.subinterval p j hj').op σ)) ≫
        ιTensorObj _ _ p j (p + q) hj'' ≫ TauCeti.ChainComplex.tensorCochain μ φ ψ (p + q) =
      ((K.ιChainComplex (K.map (SimplexCategory.subinterval 0 p (by omega)).op σ) ≫ φ) ⊗ₘ
          (K.ιChainComplex (K.map (SimplexCategory.subinterval p q (by omega)).op σ) ≫ ψ)) ≫
        μ := by
    rintro _ rfl _ _
    rw [TauCeti.ChainComplex.ιTensorObj_tensorCochain, tensorHom_comp_tensorHom_assoc]
  rw [ιChainComplex_alexanderWhitneyDiagonal_f_assoc, Preadditive.sum_comp,
    Finset.sum_eq_single ⟨p, by omega⟩]
  · simp only [Category.assoc]
    exact congrArg (u ≫ ·) (key (p + q - p) (by omega) _ _)
  · rintro i - hi
    rw [Category.assoc, TauCeti.ChainComplex.ιTensorObj_tensorCochain_of_ne_left _ _ _ _
      (fun h ↦ hi (Fin.ext h)), comp_zero]
  · simp

/-- The Alexander–Whitney diagonal is natural in the simplicial set. -/
@[reassoc]
lemma alexanderWhitneyDiagonal_naturality {K L : SSet.{w}} (f : K ⟶ L) (u : T ⟶ R ⊗ S) :
    chainComplexMap f T ≫ L.alexanderWhitneyDiagonal u =
      K.alexanderWhitneyDiagonal u ≫ (chainComplexMap f R ⊗ₘ chainComplexMap f S) := by
  have hdiag : f ≫ lift (𝟙 L) (𝟙 L) = lift (𝟙 K) (𝟙 K) ≫ (f ⊗ₘ f) := by
    ext <;> simp
  simp only [alexanderWhitneyDiagonal, Category.assoc]
  rw [((chainComplexFunctor C).map u).naturality_assoc, ← CategoryTheory.Functor.map_comp_assoc,
    hdiag, CategoryTheory.Functor.map_comp_assoc, alexanderWhitney_naturality]

/-- Precomposing the coefficient morphism by `f` changes the source coefficients along `f`
before applying the Alexander–Whitney diagonal. -/
@[reassoc]
lemma alexanderWhitneyDiagonal_precomp (K : SSet.{w}) {T' : C} (f : T' ⟶ T) (u : T ⟶ R ⊗ S) :
    K.alexanderWhitneyDiagonal (f ≫ u) =
      ((chainComplexFunctor C).map f).app K ≫ K.alexanderWhitneyDiagonal u := by
  simp only [alexanderWhitneyDiagonal, Functor.map_comp, NatTrans.comp_app, Category.assoc]

/-- The Alexander–Whitney diagonal is natural in the coefficients of its two factors: the diagonal
along `u ≫ (f ⊗ g)` is the diagonal along `u` followed by the changes of coefficients along `f`
and `g`. -/
@[reassoc]
lemma alexanderWhitneyDiagonal_comp_tensorHom (K : SSet.{w}) (u : T ⟶ R ⊗ S) {R' S' : C}
    (f : R ⟶ R') (g : S ⟶ S') :
    K.alexanderWhitneyDiagonal (u ≫ (f ⊗ₘ g)) =
      K.alexanderWhitneyDiagonal u ≫
        (((chainComplexFunctor C).map f).app K ⊗ₘ ((chainComplexFunctor C).map g).app K) := by
  simp only [alexanderWhitneyDiagonal, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [← alexanderWhitney_coefficient_naturality,
    ← ((chainComplexFunctor C).map (f ⊗ₘ g)).naturality_assoc]

/-- If `c ≫ u = u' ≫ (a ⊗ b)`, the Alexander–Whitney diagonals along `u` and `u'` commute with the
chain maps induced by `a`, `b` and `c`. -/
@[reassoc]
theorem alexanderWhitneyDiagonal_coefficient_naturality (K : SSet.{w}) {R' S' T' : C}
    (u : T ⟶ R ⊗ S) (u' : T' ⟶ R' ⊗ S') (a : R' ⟶ R) (b : S' ⟶ S) (c : T' ⟶ T)
    (hu : c ≫ u = u' ≫ (a ⊗ₘ b)) :
    ((chainComplexFunctor C).map c).app K ≫ K.alexanderWhitneyDiagonal u =
      K.alexanderWhitneyDiagonal u' ≫
        (((chainComplexFunctor C).map a).app K ⊗ₘ ((chainComplexFunctor C).map b).app K) := by
  rw [← alexanderWhitneyDiagonal_comp_tensorHom, ← hu, alexanderWhitneyDiagonal_precomp]

end SSet
