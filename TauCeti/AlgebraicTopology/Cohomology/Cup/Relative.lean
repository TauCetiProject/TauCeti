/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KoszulBraiding
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Small
public import TauCeti.AlgebraicTopology.Singular.AlexanderWhitney.RelativeCup

/-!
# Relative cup products in singular cohomology

Relative cup products are cup products along the descents of the Alexander–Whitney diagonal to
relative chains (`TauCeti/AlgebraicTopology/Singular/AlexanderWhitney/RelativeCup.lean`).

* **Absolute–relative product.**  For a pair `(X, A)`, a cochain on `X` cupped with a cochain
  vanishing on `A` vanishes on `A`.  This gives `TopPair.singularCup :
  Hᵖ(X; R, M) × H^q(X, A; S, N) ⟶ Hⁿ(X, A; T, L)`, which needs no hypothesis on `A`.  It is
  associative and unital, so it makes `H*(X, A)` a module over `H*(X)`; it is natural in maps of
  pairs and maps to the absolute cup product under `H*(X, A) ⟶ H*(X)`.  It is graded commutative:
  the cup product `b ⌣ a` of a relative class `b` of degree `q` and an absolute class `a` of
  degree `p`, along the relative Alexander–Whitney diagonal with the relative factor first, is
  `(-1)^(p q) a ⌣ b`.
* **Relative cup product.**  For subsets `U` and `V` of `X`, a cochain vanishing on `U` cupped with
  a cochain vanishing on `V` vanishes on the chains `C(U) + C(V)` of the singular simplices lying
  in `U` or in `V`, but not in general on the chains of `U ∪ V`.  When `U` and `V` are open in
  `U ∪ V`, the small-chain theorem shows that restricting cochains from `C(X, U ∪ V)` to
  `C(X)/(C(U) + C(V))` is an isomorphism on cohomology.  Its inverse gives
  `TopCat.singularRelativeCup : Hᵖ(X, U) × H^q(X, V) ⟶ Hⁿ(X, U ∪ V)`, natural in maps carrying `U`
  and `V` into `U'` and `V'`, and mapping to the absolute cup product.  Some such hypothesis is
  needed: for arbitrary subsets the singular cochains vanishing on `U ∪ V` need not compute the
  cohomology of the quotient by `C(U) + C(V)`.
* **Relative cup product of pulled-back classes.**  For maps `f₁ : X ⟶ Y₁`, `f₂ : X ⟶ Y₂` and open
  `A₁ ⊆ Y₁`, `A₂ ⊆ Y₂`, `TopCat.singularRelativeCupPullback` pairs `Hᵖ(Y₁, A₁)` and `H^q(Y₂, A₂)`
  into `Hⁿ(X, Z)` for any `Z ⊆ f₁⁻¹(A₁) ∪ f₂⁻¹(A₂)`, by the relative cup product of the
  pull-backs.  It specializes to the relative cohomology cross product
  (`TauCeti.AlgebraicTopology.Cohomology.CrossProduct.Relative`), and to the product of classes of
  the Thom pairs of two vector bundles over a common base, a class of the Thom pair of their direct
  sum.

## Main definitions and results

* `TopPair.d_comp_cupCochain_rightAlexanderWhitneyDiagonal`: the Leibniz rule against a
  relative cocycle.
* `TopPair.singularChainComplexMap_f_cupCochain_rightAlexanderWhitneyDiagonal`: the cup product of
  absolute and relative cochains is natural in maps of pairs.
* `TopPair.singularCup`, with `TopPair.singularCup_homologyπ` computing it on classes of cocycles,
  `TopPair.singularCohomologyπ_singularCup` its compatibility with the absolute cup product,
  `TopPair.singularCup_naturality`, the module laws `TopPair.singularCup_assoc` and
  `TopPair.singularCup_constSingularCocycle_left`, and graded commutativity
  `TopPair.singularCup_gradedComm`.
* `TopCat.singularRelativeCup`, characterized by
  `TopCat.homologyMap_cochainComplexMap_singularRelativeCup`, with
  `TopCat.singularCohomologyπ_singularRelativeCup`, `TopCat.singularRelativeCup_naturality`, and
  chain-coefficient change `TopCat.singularRelativeCup_precomp`,
  `TopCat.singularRelativeCup_comp_tensorHom`, and
  `TopCat.singularRelativeCup_eq_homologyMap_singularRelativeCup`.
* `TopCat.singularRelativeCupPullback`, the relative cup product of classes pulled back along two
  maps `f₁ : X ⟶ Y₁` and `f₂ : X ⟶ Y₂`, restricted to a subset of the union of the preimages, with
  its naturality in the source (`TopCat.singularCohomologyMap_singularRelativeCupPullback`),
  the targets (`TopCat.singularRelativeCupPullback_singularCohomologyMap`), combined naturality
  (`TopCat.singularRelativeCupPullback_naturality`), chain-coefficient change
  (`TopCat.singularRelativeCupPullback_precomp` and
  `TopCat.singularRelativeCupPullback_comp_tensorHom`), and its image in absolute cohomology
  (`TopCat.singularCohomologyπ_singularRelativeCupPullback`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, the relative cup products `Hᵏ(X) × Hˡ(X, A) ⟶ Hᵏ⁺ˡ(X, A)` and
  `Hᵏ(X, A) × Hˡ(X, B) ⟶ Hᵏ⁺ˡ(X, A ∪ B)` for `A` and `B` open.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex

universe w v u

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] {R S T M N L : C}

namespace TopPair

/-! ### The action of absolute cohomology on relative cohomology -/

section Cochain

variable {k : Type*} [CommSemiring k] [Linear k C] [MonoidalLinear k C]

/-- Precomposed with the quotient map to relative chains, the cup product of an absolute cochain
`φ` with a relative cochain `ψ` along the right relative Alexander–Whitney diagonal is the absolute
cup product of `φ` with `ψ` pulled back to absolute chains. -/
lemma singularChainComplexπ_f_cupCochain_rightAlexanderWhitneyDiagonal (P : TopPair.{w})
    (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n)
    (φ : ((TopCat.toSSet.obj P.fst).chainComplex R).X p ⟶ M)
    (ψ : (P.singularChainComplex S).X q ⟶ N) :
    (P.singularChainComplexπ T).f n ≫
        TauCeti.ChainComplex.cupCochain k (P.rightAlexanderWhitneyDiagonal u) μ p q n h φ ψ =
      TauCeti.ChainComplex.cupCochain k (P.fst.alexanderWhitneyDiagonal u) μ p q n h φ
        ((P.singularChainComplexπ S).f q ≫ ψ) := by
  simpa using (TauCeti.ChainComplex.cupCochain_naturality (k := k)
    (P.rightAlexanderWhitneyDiagonal u) μ (P.fst.alexanderWhitneyDiagonal u)
    (P.singularChainComplexπ T) (𝟙 _) (P.singularChainComplexπ S)
    (P.singularChainComplexπ_rightAlexanderWhitneyDiagonal u) p q n h φ ψ).symm

/-- **Naturality of the cup product of absolute and relative cochains** in maps of pairs: pulling
back `φ ⌣ ψ` along `f : P ⟶ P'` is the cup product of the pull-backs of `φ` and `ψ`. -/
lemma singularChainComplexMap_f_cupCochain_rightAlexanderWhitneyDiagonal {P P' : TopPair.{w}}
    (f : P ⟶ P') (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n)
    (φ : ((TopCat.toSSet.obj P'.fst).chainComplex R).X p ⟶ M)
    (ψ : (P'.singularChainComplex S).X q ⟶ N) :
    (singularChainComplexMap f T).f n ≫
        TauCeti.ChainComplex.cupCochain k (P'.rightAlexanderWhitneyDiagonal u) μ p q n h φ ψ =
      TauCeti.ChainComplex.cupCochain k (P.rightAlexanderWhitneyDiagonal u) μ p q n h
        ((SSet.chainComplexMap (TopCat.toSSet.map (Hom.fst f)) R).f p ≫ φ)
        ((singularChainComplexMap f S).f q ≫ ψ) :=
  (TauCeti.ChainComplex.cupCochain_naturality _ μ _ _ _ _
    (rightAlexanderWhitneyDiagonal_naturality f u) p q n h φ ψ).symm

/-- **The Leibniz rule against a relative cocycle**: if `ψ` is a cocycle, the coboundary of
`φ ⌣ ψ` is `δφ ⌣ ψ`. -/
lemma d_comp_cupCochain_rightAlexanderWhitneyDiagonal (P : TopPair.{w}) (u : T ⟶ R ⊗ S)
    (μ : M ⊗ N ⟶ L) {p q n : ℕ} (h : p + q = n) (h' : p + 1 + q = n + 1)
    (φ : ((TopCat.toSSet.obj P.fst).chainComplex R).X p ⟶ M)
    (ψ : (P.singularChainComplex S).X q ⟶ N) (hψ : (P.singularChainComplex S).d (q + 1) q ≫ ψ = 0) :
    (P.singularChainComplex T).d (n + 1) n ≫
        TauCeti.ChainComplex.cupCochain k (P.rightAlexanderWhitneyDiagonal u) μ p q n h φ ψ =
      TauCeti.ChainComplex.cupCochain k (P.rightAlexanderWhitneyDiagonal u) μ (p + 1) q (n + 1) h'
        (((TopCat.toSSet.obj P.fst).chainComplex R).d (p + 1) p ≫ φ) ψ := by
  rw [TauCeti.ChainComplex.d_comp_cupCochain, hψ, map_zero, smul_zero, add_zero]

variable {R₁ R₂ T₁₂ T₂₃ M₁ M₂ M₃ M₁₂ M₂₃ : C}

/-- **Associativity of the action of absolute cochains on relative cochains**:
`(φ₁ ⌣ φ₂) ⌣ ψ = φ₁ ⌣ (φ₂ ⌣ ψ)` for absolute cochains `φ₁`, `φ₂` and a relative cochain `ψ`, under
the coassociativity and associativity hypotheses of
`TopCat.cupCochain_alexanderWhitneyDiagonal_assoc`. -/
lemma cupCochain_rightAlexanderWhitneyDiagonal_assoc (P : TopPair.{w})
    {u₁₂ : T₁₂ ⟶ R₁ ⊗ R₂} {u : T ⟶ T₁₂ ⊗ S} {u₂₃ : T₂₃ ⟶ R₂ ⊗ S} {u' : T ⟶ R₁ ⊗ T₂₃}
    (hu : u ≫ u₁₂ ▷ S ≫ (α_ R₁ R₂ S).hom = u' ≫ R₁ ◁ u₂₃)
    {μ₁₂ : M₁ ⊗ M₂ ⟶ M₁₂} {μ : M₁₂ ⊗ M₃ ⟶ L} {μ₂₃ : M₂ ⊗ M₃ ⟶ M₂₃} {μ' : M₁ ⊗ M₂₃ ⟶ L}
    (hμ : μ₁₂ ▷ M₃ ≫ μ = (α_ M₁ M₂ M₃).hom ≫ M₁ ◁ μ₂₃ ≫ μ')
    {p q r m m' n : ℕ} (h₁₂ : p + q = m) (h : m + r = n) (h₂₃ : q + r = m') (h' : p + m' = n)
    (φ₁ : ((TopCat.toSSet.obj P.fst).chainComplex R₁).X p ⟶ M₁)
    (φ₂ : ((TopCat.toSSet.obj P.fst).chainComplex R₂).X q ⟶ M₂)
    (ψ : (P.singularChainComplex S).X r ⟶ M₃) :
    TauCeti.ChainComplex.cupCochain k (P.rightAlexanderWhitneyDiagonal u) μ m r n h
        (TauCeti.ChainComplex.cupCochain k (P.fst.alexanderWhitneyDiagonal u₁₂) μ₁₂ p q m h₁₂ φ₁
          φ₂) ψ =
      TauCeti.ChainComplex.cupCochain k (P.rightAlexanderWhitneyDiagonal u') μ' p m' n h' φ₁
        (TauCeti.ChainComplex.cupCochain k (P.rightAlexanderWhitneyDiagonal u₂₃) μ₂₃ q r m' h₂₃
          φ₂ ψ) := by
  rw [← cancel_epi ((P.singularChainComplexπ T).f n),
    singularChainComplexπ_f_cupCochain_rightAlexanderWhitneyDiagonal,
    singularChainComplexπ_f_cupCochain_rightAlexanderWhitneyDiagonal]
  -- Term-mode step: `rw` cannot rewrite inside the second argument, whose ambient chains appear
  -- both as `(toSSetPair.obj P).right.chainComplex R` and as
  -- `(TopCat.toSSet.obj P.fst).chainComplex R`.
  exact (TopCat.cupCochain_alexanderWhitneyDiagonal_assoc P.fst hu hμ h₁₂ h h₂₃ h' _ _ _).trans
    (congrArg _ (singularChainComplexπ_f_cupCochain_rightAlexanderWhitneyDiagonal P u₂₃ μ₂₃ q r m'
      h₂₃ φ₂ ψ).symm)

/-- **The unit law for the action of absolute cochains on relative cochains**: the constant
`0`-cochain with value `e` acts as the identity, under the hypotheses of
`TopCat.cupCochain_constCochain_left`. -/
lemma cupCochain_rightAlexanderWhitneyDiagonal_constCochain_left (P : TopPair.{w})
    {u : S ⟶ R ⊗ S} {μ : M ⊗ N ⟶ N}
    {e : R ⟶ M} {η : 𝟙_ C ⟶ M} (hu : u ≫ e ▷ S = (λ_ S).inv ≫ η ▷ S)
    (hμ : η ▷ N ≫ μ = (λ_ N).hom) {q : ℕ} (h : 0 + q = q)
    (ψ : (P.singularChainComplex S).X q ⟶ N) :
    TauCeti.ChainComplex.cupCochain k (P.rightAlexanderWhitneyDiagonal u) μ 0 q q h
      ((TopCat.toSSet.obj P.fst).constCochain e) ψ = ψ := by
  rw [← cancel_epi ((P.singularChainComplexπ S).f q),
    singularChainComplexπ_f_cupCochain_rightAlexanderWhitneyDiagonal]
  exact TopCat.cupCochain_constCochain_left P.fst hu hμ h _

end Cochain

variable (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C]

/-- **The cup product of absolute and relative singular cohomology**,
`Hᵖ(X; R, M) × H^q(X, A; S, N) ⟶ Hⁿ(X, A; T, L)` for a pair `(X, A)` and `p + q = n`: the cup
product along the right relative Alexander–Whitney diagonal `P.rightAlexanderWhitneyDiagonal u`
and the pairing `μ : M ⊗ N ⟶ L`.  It makes relative cohomology a module over absolute cohomology
(`TopPair.singularCup_assoc` and `TopPair.singularCup_constSingularCocycle_left`). -/
def singularCup (P : TopPair.{w}) (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n) :
    P.fst.singularCohomology R k M p →ₗ[k] P.singularCohomology S k N q →ₗ[k]
      P.singularCohomology T k L n :=
  TauCeti.ChainComplex.cup k (P.rightAlexanderWhitneyDiagonal u) μ p q n h

/-- The cup product of absolute and relative singular cohomology is the cohomological cup product
along the right relative Alexander–Whitney diagonal. -/
lemma singularCup_def (P : TopPair.{w}) (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (p q n : ℕ)
    (h : p + q = n) :
    P.singularCup k u μ p q n h =
      TauCeti.ChainComplex.cup k (P.rightAlexanderWhitneyDiagonal u) μ p q n h :=
  (rfl)

/-- The cup product of the classes of an absolute and a relative cocycle is the class of their cup
product. -/
@[simp]
lemma singularCup_homologyπ (P : TopPair.{w}) (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (p q n : ℕ)
    (h : p + q = n) (a : (P.fst.singularCochainComplex R k M).cycles p)
    (b : (P.singularCochainComplex S k N).cycles q) :
    P.singularCup k u μ p q n h ((P.fst.singularCochainComplex R k M).homologyπ p a)
        ((P.singularCochainComplex S k N).homologyπ q b) =
      (P.singularCochainComplex T k L).homologyπ n
        (TauCeti.ChainComplex.cupCycles k (P.rightAlexanderWhitneyDiagonal u) μ p q n h a b) :=
  TauCeti.ChainComplex.cup_homologyπ _ _ _ _ _ _ _ _

/-- **Compatibility with the absolute cup product**: the image in `Hⁿ(X)` of the cup product of
`a ∈ Hᵖ(X)` with `b ∈ H^q(X, A)` is the cup product of `a` with the image of `b` in `H^q(X)`. -/
@[simp]
lemma singularCohomologyπ_singularCup (P : TopPair.{w}) (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L)
    (p q n : ℕ) (h : p + q = n) (a : P.fst.singularCohomology R k M p)
    (b : P.singularCohomology S k N q) :
    P.singularCohomologyπ T k L n (P.singularCup k u μ p q n h a b) =
      P.fst.singularCup k u μ p q n h a (P.singularCohomologyπ S k N q b) := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p a
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q b
  rw [singularCup_homologyπ, singularCohomologyπ, singularCohomologyπ,
    singularCochainComplexShortComplex_f_eq, singularCochainComplexShortComplex_f_eq]
  -- The maps to absolute cohomology are now `homologyMap` of `Hom(π, -)`; the lemmas below state
  -- them with source and target written as `linearYonedaObj`, which is by definition
  -- `TopPair.singularCochainComplex`.
  refine (TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply
    (P.singularChainComplexπ T) n _).trans ?_
  refine Eq.trans ?_ (congrArg _
    (TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply
      (P.singularChainComplexπ S) q b)).symm
  -- Term-mode steps: `rw` cannot match here, since the ambient chains appear both as
  -- `(toSSetPair.obj P).right.chainComplex R` and as `(TopCat.toSSet.obj P.fst).chainComplex R`.
  refine Eq.trans ?_ (TopCat.singularCup_homologyπ P.fst k u μ p q n h a _).symm
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  refine (TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply _ n _).trans ?_
  refine Eq.trans ?_ (TauCeti.ChainComplex.iCycles_cupCycles
    (P.fst.alexanderWhitneyDiagonal u) μ p q n h a _).symm
  refine (congrArg (_ ≫ ·) (TauCeti.ChainComplex.iCycles_cupCycles
    (P.rightAlexanderWhitneyDiagonal u) μ p q n h a b)).trans <|
    (singularChainComplexπ_f_cupCochain_rightAlexanderWhitneyDiagonal P u μ p q n h _ _).trans ?_
  exact congrArg _ (TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply _ q b).symm

/-- **Naturality of the cup product of absolute and relative cohomology** in maps of pairs. -/
lemma singularCup_naturality {P P' : TopPair.{w}} (f : P ⟶ P') (u : T ⟶ R ⊗ S)
    (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n) (a : P'.fst.singularCohomology R k M p)
    (b : P'.singularCohomology S k N q) :
    P.singularCup k u μ p q n h (TopCat.singularCohomologyMap (Hom.fst f) p a)
        (TopPair.singularCohomologyMap f q b) =
      TopPair.singularCohomologyMap f n (P'.singularCup k u μ p q n h a b) :=
  TauCeti.ChainComplex.cup_naturality _ μ _ _ _ _ (rightAlexanderWhitneyDiagonal_naturality f u)
    p q n h a b

section Laws

variable {R₁ R₂ T₁₂ T₂₃ M₁ M₂ M₃ M₁₂ M₂₃ : C}

/-- **Associativity of the action of absolute cohomology on relative cohomology**:
`(a ⌣ b) ⌣ c = a ⌣ (b ⌣ c)` for `a`, `b` absolute and `c` relative, under the hypotheses of
`TopCat.singularCup_assoc`. -/
lemma singularCup_assoc (P : TopPair.{w})
    {u₁₂ : T₁₂ ⟶ R₁ ⊗ R₂} {u : T ⟶ T₁₂ ⊗ S} {u₂₃ : T₂₃ ⟶ R₂ ⊗ S} {u' : T ⟶ R₁ ⊗ T₂₃}
    (hu : u ≫ u₁₂ ▷ S ≫ (α_ R₁ R₂ S).hom = u' ≫ R₁ ◁ u₂₃)
    {μ₁₂ : M₁ ⊗ M₂ ⟶ M₁₂} {μ : M₁₂ ⊗ M₃ ⟶ L} {μ₂₃ : M₂ ⊗ M₃ ⟶ M₂₃} {μ' : M₁ ⊗ M₂₃ ⟶ L}
    (hμ : μ₁₂ ▷ M₃ ≫ μ = (α_ M₁ M₂ M₃).hom ≫ M₁ ◁ μ₂₃ ≫ μ')
    {p q r m m' n : ℕ} (h₁₂ : p + q = m) (h : m + r = n) (h₂₃ : q + r = m') (h' : p + m' = n)
    (a : P.fst.singularCohomology R₁ k M₁ p) (b : P.fst.singularCohomology R₂ k M₂ q)
    (c : P.singularCohomology S k M₃ r) :
    P.singularCup k u μ m r n h (P.fst.singularCup k u₁₂ μ₁₂ p q m h₁₂ a b) c =
      P.singularCup k u' μ' p m' n h' a (P.singularCup k u₂₃ μ₂₃ q r m' h₂₃ b c) := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p a
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q b
  obtain ⟨c, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ r c
  simp only [singularCup_homologyπ, TopCat.singularCup_homologyπ]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  simp only [TauCeti.ChainComplex.iCycles_cupCycles]
  exact cupCochain_rightAlexanderWhitneyDiagonal_assoc P hu hμ h₁₂ h h₂₃ h' _ _ _

/-- **The unit law for the action of absolute cohomology on relative cohomology**: the class of
the constant `0`-cocycle with value `e` acts as the identity, under the hypotheses of
`TopCat.cupCochain_constCochain_left`. -/
lemma singularCup_constSingularCocycle_left (P : TopPair.{w}) {u : S ⟶ R ⊗ S} {μ : M ⊗ N ⟶ N}
    {e : R ⟶ M} {η : 𝟙_ C ⟶ M} (hu : u ≫ e ▷ S = (λ_ S).inv ≫ η ▷ S)
    (hμ : η ▷ N ≫ μ = (λ_ N).hom) {q : ℕ} (h : 0 + q = q) (b : P.singularCohomology S k N q) :
    P.singularCup k u μ 0 q q h
      ((P.fst.singularCochainComplex R k M).homologyπ 0 (P.fst.constSingularCocycle k e)) b =
        b := by
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q b
  rw [singularCup_homologyπ]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [TauCeti.ChainComplex.iCycles_cupCycles, TopCat.iCycles_constSingularCocycle]
  exact cupCochain_rightAlexanderWhitneyDiagonal_constCochain_left P hu hμ h _

end Laws

section GradedComm

variable [BraidedCategory C]
  [∀ (X : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft X)]
  [∀ (X : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight X)]

/-- **Graded commutativity of the cup product of absolute and relative cohomology**: for a pair
`(X, A)`, an absolute class `a ∈ Hᵖ(X; R, M)` and a relative class `b ∈ H^q(X, A; S, N)`, the cup
product `b ⌣ a ∈ Hⁿ(X, A; T, L)` with the relative class first, taken along the relative
Alexander–Whitney diagonal `P.alexanderWhitneyDiagonal u'` and the pairing `μ'`, is
`(-1)^(p * q)` times `a ⌣ b` (`TopPair.singularCup`) along `u` and `μ`, whenever `u` and `μ`
agree with `u'` and `μ'` up to the braidings (`hu` and `hμ`). This is the relative form of
`TopCat.singularCup_gradedComm`. -/
theorem singularCup_gradedComm (P : TopPair.{w})
    {u : T ⟶ R ⊗ S} {u' : T ⟶ S ⊗ R} (hu : u ≫ (β_ R S).hom = u') {μ : M ⊗ N ⟶ L}
    {μ' : N ⊗ M ⟶ L} (hμ : (β_ M N).hom ≫ μ' = μ) {p q n : ℕ} (h : p + q = n)
    (a : P.fst.singularCohomology R k M p) (b : P.singularCohomology S k N q) :
    TauCeti.ChainComplex.cup k (P.alexanderWhitneyDiagonal u') μ' q p n (by omega) b a =
      ((-1 : ℤ) ^ (p * q)) • P.singularCup k u μ p q n h a b := by
  subst hu hμ
  rw [singularCup_def, ← TauCeti.ChainComplex.cup_eq_of_homotopy
      (H := P.rightAlexanderWhitneyDiagonalKoszulBraidingHomotopy u),
    ChainComplex.cup_tensorBraiding_hom]

end GradedComm

end TopPair

namespace TopCat

/-! ### The relative cup product of an excisive couple -/

variable (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C] {X Y : TopCat.{w}}

/-- **The relative cup product** `Hᵖ(X, U; R, M) × H^q(X, V; S, N) ⟶ Hⁿ(X, U ∪ V; T, L)` for
subsets `U` and `V` of `X` which are open in `U ∪ V`, and `p + q = n`: the cup product along the
relative Alexander–Whitney diagonal `TopCat.relativeAlexanderWhitneyDiagonal U V u` and the pairing
`μ : M ⊗ N ⟶ L`, which lands in the cohomology of the chains of `X` relative to its singular
simplices lying in `U` or in `V`, followed by the inverse of the small-chain isomorphism with the
cohomology of `(X, U ∪ V)` (`TopCat.homologyMap_cochainComplexMap_singularRelativeCup`). -/
def singularRelativeCup (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (U V : Set X)
    (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V))) (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V)))
    (p q n : ℕ) (h : p + q = n) :
    (TopPair.ofSubset U).singularCohomology R k M p →ₗ[k]
      (TopPair.ofSubset V).singularCohomology S k N q →ₗ[k]
        (TopPair.ofSubset (U ∪ V)).singularCohomology T k L n :=
  have := isIso_homologyMap_cochainComplexMap_smallSingularSubcomplexPairToUnion T k L U V hU hV n
  (TauCeti.ChainComplex.cup k (relativeAlexanderWhitneyDiagonal U V u) μ p q n h).compr₂
    (inv (homologyMap (SSetPair.cochainComplexMap (R := T) (k := k) (M := L)
      (smallSingularSubcomplexPairToUnion U V)) n)).hom

/-- The relative cup product is characterized by its image under the small-chain isomorphism: the
cup product along the relative Alexander–Whitney diagonal. -/
@[simp]
lemma homologyMap_cochainComplexMap_singularRelativeCup (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L)
    (U V : Set X) (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V)))
    (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V))) (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset U).singularCohomology R k M p)
    (b : (TopPair.ofSubset V).singularCohomology S k N q) :
    homologyMap (SSetPair.cochainComplexMap (R := T) (k := k) (M := L)
        (smallSingularSubcomplexPairToUnion U V)) n
        (singularRelativeCup k u μ U V hU hV p q n h a b) =
      TauCeti.ChainComplex.cup k (relativeAlexanderWhitneyDiagonal U V u) μ p q n h a b := by
  have := isIso_homologyMap_cochainComplexMap_smallSingularSubcomplexPairToUnion T k L U V hU hV n
  simp [singularRelativeCup]


/-- **Compatibility with the absolute cup product**: the image in `Hⁿ(X)` of the relative cup
product of `a ∈ Hᵖ(X, U)` and `b ∈ H^q(X, V)` is the cup product of the images of `a` in `Hᵖ(X)` and
of `b` in `H^q(X)`. -/
@[simp]
lemma singularCohomologyπ_singularRelativeCup (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (U V : Set X)
    (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V))) (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V)))
    (p q n : ℕ) (h : p + q = n) (a : (TopPair.ofSubset U).singularCohomology R k M p)
    (b : (TopPair.ofSubset V).singularCohomology S k N q) :
    (TopPair.ofSubset (U ∪ V)).singularCohomologyπ T k L n
        (singularRelativeCup k u μ U V hU hV p q n h a b) =
      X.singularCup k u μ p q n h ((TopPair.ofSubset U).singularCohomologyπ R k M p a)
        ((TopPair.ofSubset V).singularCohomologyπ S k N q b) := by
  -- The map to absolute cohomology factors through the small-chain isomorphism.
  have hπ : (TopPair.ofSubset (U ∪ V)).singularCohomologyπ T k L n =
      homologyMap (K := ((TopPair.ofSubset (U ∪ V)).singularChainComplex T).linearYonedaObj k L)
        (L := ((toSSet.obj X).chainComplex T).linearYonedaObj k L)
        ((TauCeti.ChainComplex.linearYonedaFunctor k L).map
          ((X.smallSingularSubcomplex ![U, V]).pair.chainComplexπ T ≫
            SSetPair.chainComplexMap (smallSingularSubcomplexPairToUnion U V) T).op) n := by
    rw [chainComplexπ_smallSingularSubcomplexPairToUnion, TopPair.singularCohomologyπ,
      TopPair.singularCochainComplexShortComplex_f_eq]
    -- The two sides now differ only in the implicit source and target of `homologyMap`, written
    -- as the cochain complexes of the pair on the left and as `linearYonedaObj` on the right;
    -- `TopPair.singularCochainComplex` is by definition `linearYonedaObj` of the relative chains.
    rfl
  rw [hπ]
  refine (TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_comp_apply _ _ n _).trans ?_
  rw [homologyMap_cochainComplexMap_singularRelativeCup, TauCeti.singularCup_def]
  exact (TauCeti.ChainComplex.cup_naturality (relativeAlexanderWhitneyDiagonal U V u) μ
    (X.alexanderWhitneyDiagonal u) _ _ _ (chainComplexπ_relativeAlexanderWhitneyDiagonal U V u)
    p q n h a b).symm

/-- **Naturality of the relative cup product** in maps `f : X ⟶ Y` carrying `U` into `U'` and `V`
into `V'`. -/
lemma singularRelativeCup_naturality (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) {U V : Set X}
    {U' V' : Set Y} (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V)))
    (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V))) (hU' : IsOpen ((↑) ⁻¹' U' : Set ↥(U' ∪ V')))
    (hV' : IsOpen ((↑) ⁻¹' V' : Set ↥(U' ∪ V'))) (f : X ⟶ Y) (hfU : Set.MapsTo f U U')
    (hfV : Set.MapsTo f V V') (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset U').singularCohomology R k M p)
    (b : (TopPair.ofSubset V').singularCohomology S k N q) :
    singularRelativeCup k u μ U V hU hV p q n h
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap f hfU) p a)
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap f hfV) q b) =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap f (hfU.union_union hfV)) n
        (singularRelativeCup k u μ U' V' hU' hV' p q n h a b) := by
  have := isIso_homologyMap_cochainComplexMap_smallSingularSubcomplexPairToUnion T k L U V hU hV n
  apply (ModuleCat.mono_iff_injective (homologyMap (SSetPair.cochainComplexMap (R := T) (k := k)
    (M := L) (smallSingularSubcomplexPairToUnion U V)) n)).1 inferInstance
  -- The small-chain isomorphisms are natural in `f`.
  have hc : TopPair.singularCohomologyMap (TopPair.ofSubsetMap f (hfU.union_union hfV)) n ≫
      homologyMap (SSetPair.cochainComplexMap (R := T) (k := k) (M := L)
        (smallSingularSubcomplexPairToUnion U V)) n =
      homologyMap (SSetPair.cochainComplexMap (R := T) (k := k) (M := L)
          (smallSingularSubcomplexPairToUnion U' V')) n ≫
        homologyMap (SSetPair.cochainComplexMap (R := T) (k := k) (M := L)
          (smallSingularSubcomplexPairMap ![U, V] ![U', V'] f id
            (Fin.forall_fin_two.2 ⟨hfU, hfV⟩))) n := by
    rw [TopPair.singularCohomologyMap_eq, ← homologyMap_comp, ← homologyMap_comp,
      ← SSetPair.cochainComplexMap_comp, ← SSetPair.cochainComplexMap_comp,
      smallSingularSubcomplexPairToUnion_comp_ofSubsetMap f hfU hfV]
  rw [homologyMap_cochainComplexMap_singularRelativeCup, ← ConcreteCategory.comp_apply, hc,
    ConcreteCategory.comp_apply, homologyMap_cochainComplexMap_singularRelativeCup]
  exact TauCeti.ChainComplex.cup_naturality _ μ _ _ _ _
    (relativeAlexanderWhitneyDiagonal_naturality f hfU hfV u) p q n h a b

open AlgebraicTopology in
/-- **Compatibility of the relative cup product with change of chain coefficients**: for
`f : T' ⟶ T` and `u : T ⟶ R ⊗ S`, the relative cup product along `f ≫ u` is the relative cup
product along `u` followed by the cohomology map precomposing relative cochains with the chain map
induced by `f`. -/
lemma singularRelativeCup_precomp {T' : C} (f : T' ⟶ T) (u : T ⟶ R ⊗ S)
    (μ : M ⊗ N ⟶ L) (U V : Set X) (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V)))
    (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V))) (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset U).singularCohomology R k M p)
    (b : (TopPair.ofSubset V).singularCohomology S k N q) :
    singularRelativeCup k (f ≫ u) μ U V hU hV p q n h a b =
      (TopPair.ofSubset (U ∪ V)).singularCohomologyChainCoefficientMap k L f n
        (singularRelativeCup k u μ U V hU hV p q n h a b) := by
  have := isIso_homologyMap_cochainComplexMap_smallSingularSubcomplexPairToUnion T' k L U V hU hV n
  apply (ModuleCat.mono_iff_injective (homologyMap (SSetPair.cochainComplexMap (R := T') (k := k)
    (M := L) (smallSingularSubcomplexPairToUnion U V)) n)).1 inferInstance
  rw [homologyMap_cochainComplexMap_singularRelativeCup,
    relativeAlexanderWhitneyDiagonal_comp U V f u, TauCeti.ChainComplex.cup_precomp,
    ← homologyMap_cochainComplexMap_singularRelativeCup k u μ U V hU hV,
    TopPair.singularCohomologyChainCoefficientMap,
    ← TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_comp_apply,
    ← ((SSetPair.chainComplexFunctor C).map f).naturality
      (smallSingularSubcomplexPairToUnion U V)]
  exact TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_comp_apply _ _ n _

open AlgebraicTopology in
/-- **Compatibility of the relative cup product with factor chain-coefficient changes**: the
relative cup product along `u ≫ (f ⊗ g)` is the relative cup product along `u` of the classes
pulled back along the changes of chain coefficients `f` and `g` of the two factors. -/
lemma singularRelativeCup_comp_tensorHom {R' S' : C} (u : T ⟶ R' ⊗ S') (f : R' ⟶ R) (g : S' ⟶ S)
    (μ : M ⊗ N ⟶ L) (U V : Set X) (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V)))
    (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V))) (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset U).singularCohomology R k M p)
    (b : (TopPair.ofSubset V).singularCohomology S k N q) :
    singularRelativeCup k (u ≫ (f ⊗ₘ g)) μ U V hU hV p q n h a b =
      singularRelativeCup k u μ U V hU hV p q n h
        ((TopPair.ofSubset U).singularCohomologyChainCoefficientMap k M f p a)
        ((TopPair.ofSubset V).singularCohomologyChainCoefficientMap k N g q b) := by
  have := isIso_homologyMap_cochainComplexMap_smallSingularSubcomplexPairToUnion T k L U V hU hV n
  apply (ModuleCat.mono_iff_injective (homologyMap (SSetPair.cochainComplexMap (R := T) (k := k)
    (M := L) (smallSingularSubcomplexPairToUnion U V)) n)).1 inferInstance
  rw [homologyMap_cochainComplexMap_singularRelativeCup,
    homologyMap_cochainComplexMap_singularRelativeCup]
  have h' := TauCeti.ChainComplex.cup_naturality (k := k)
    (relativeAlexanderWhitneyDiagonal U V (u ≫ (f ⊗ₘ g))) μ
    (relativeAlexanderWhitneyDiagonal U V u) (𝟙 _) _ _
    (by rw [Category.id_comp, relativeAlexanderWhitneyDiagonal_comp_tensorHom]; rfl)
    p q n h a b
  refine .trans ?_ h'.symm
  rw [op_id, CategoryTheory.Functor.map_id]
  exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_id
    (((X.smallSingularSubcomplex ![U, V]).pair.chainComplex T).linearYonedaObj k L) n) _).symm

open AlgebraicTopology in
/-- **The relative cup product changes chain coefficients along its coefficient morphism**: for
`u : T ⟶ R ⊗ S`, the relative cup product along `u` is the relative cup product along `𝟙 (R ⊗ S)`
followed by the cohomology map precomposing relative cochains with the chain map induced by `u`. -/
lemma singularRelativeCup_eq_homologyMap_singularRelativeCup (u : T ⟶ R ⊗ S)
    (μ : M ⊗ N ⟶ L) (U V : Set X) (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V)))
    (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V))) (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset U).singularCohomology R k M p)
    (b : (TopPair.ofSubset V).singularCohomology S k N q) :
    singularRelativeCup k u μ U V hU hV p q n h a b =
      (TopPair.ofSubset (U ∪ V)).singularCohomologyChainCoefficientMap k L u n
        (singularRelativeCup k (𝟙 (R ⊗ S)) μ U V hU hV p q n h a b) := by
  simpa only [Category.comp_id] using
    singularRelativeCup_precomp k u (𝟙 (R ⊗ S)) μ U V hU hV p q n h a b

/-! ### Relative cup products of pulled-back classes -/

section Pullback

variable {X' Y₁ Y₂ Y₁' Y₂' : TopCat.{w}}

/-- **The relative cup product of pulled-back classes.** For continuous maps `f₁ : X ⟶ Y₁` and
`f₂ : X ⟶ Y₂`, open sets `A₁ ⊆ Y₁` and `A₂ ⊆ Y₂`, and a subset `Z ⊆ X` contained in
`f₁⁻¹(A₁) ∪ f₂⁻¹(A₂)`, this is the pairing
`Hᵖ(Y₁, A₁; R, M) × H^q(Y₂, A₂; S, N) ⟶ Hⁿ(X, Z; T, L)`, `p + q = n`, sending `(a, b)` to the
restriction to `(X, Z)` of the relative cup product (`TopCat.singularRelativeCup`) of
`f₁^* a ∈ Hᵖ(X, f₁⁻¹(A₁))` and `f₂^* b ∈ H^q(X, f₂⁻¹(A₂))`. The preimages are open, so the
relative cup product applies. For the two projections of a product and `Z` the union of the
preimages, this is the relative cross product `TauCeti.singularRelativeCross`
(`TauCeti.singularRelativeCross_eq_singularRelativeCupPullback`); for the two
projections of the direct sum of two vector bundles and `Z` its nonzero vectors, it is the
product of classes of the two Thom pairs. -/
def singularRelativeCupPullback (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (f₁ : X ⟶ Y₁) (f₂ : X ⟶ Y₂)
    {A₁ : Set Y₁} {A₂ : Set Y₂} (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂) {Z : Set X}
    (hZ : Z ⊆ f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂) (p q n : ℕ) (h : p + q = n) :
    (TopPair.ofSubset A₁).singularCohomology R k M p →ₗ[k]
      (TopPair.ofSubset A₂).singularCohomology S k N q →ₗ[k]
        (TopPair.ofSubset Z).singularCohomology T k L n :=
  ((singularRelativeCup k u μ (f₁ ⁻¹' A₁) (f₂ ⁻¹' A₂)
    ((hA₁.preimage f₁.hom.continuous).preimage continuous_subtypeVal)
    ((hA₂.preimage f₂.hom.continuous).preimage continuous_subtypeVal) p q n h).compl₁₂
    (TopPair.singularCohomologyMap (TopPair.ofSubsetMap f₁ (Set.mapsTo_preimage _ _)) p).hom
    (TopPair.singularCohomologyMap (TopPair.ofSubsetMap f₂ (Set.mapsTo_preimage _ _)) q).hom
    ).compr₂
    (TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (𝟙 X) (Set.mapsTo_iff_subset_preimage.2 hZ)) n).hom

/-- The relative cup product of pulled-back classes is the restriction of the relative cup product
of the pull-backs. -/
lemma singularRelativeCupPullback_apply (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (f₁ : X ⟶ Y₁)
    (f₂ : X ⟶ Y₂) {A₁ : Set Y₁} {A₂ : Set Y₂} (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂) {Z : Set X}
    (hZ : Z ⊆ f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂) (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset A₁).singularCohomology R k M p)
    (b : (TopPair.ofSubset A₂).singularCohomology S k N q) :
    singularRelativeCupPullback k u μ f₁ f₂ hA₁ hA₂ hZ p q n h a b =
      TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (𝟙 X) (Set.mapsTo_iff_subset_preimage.2 hZ)) n
        (singularRelativeCup k u μ (f₁ ⁻¹' A₁) (f₂ ⁻¹' A₂)
          ((hA₁.preimage f₁.hom.continuous).preimage continuous_subtypeVal)
          ((hA₂.preimage f₂.hom.continuous).preimage continuous_subtypeVal) p q n h
          (TopPair.singularCohomologyMap (TopPair.ofSubsetMap f₁ (Set.mapsTo_preimage _ _)) p a)
          (TopPair.singularCohomologyMap (TopPair.ofSubsetMap f₂ (Set.mapsTo_preimage _ _)) q
            b)) :=
  (rfl)

/-- The relative cup product of pulled-back classes depends only on the two maps: equal maps give
equal products, whatever the proofs that `Z` lies in the union of the preimages. -/
lemma singularRelativeCupPullback_congr (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) {f₁ f₁' : X ⟶ Y₁}
    {f₂ f₂' : X ⟶ Y₂} (h₁ : f₁ = f₁') (h₂ : f₂ = f₂') {A₁ : Set Y₁} {A₂ : Set Y₂}
    (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂) {Z : Set X} (hZ : Z ⊆ f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂)
    (hZ' : Z ⊆ f₁' ⁻¹' A₁ ∪ f₂' ⁻¹' A₂) (p q n : ℕ) (h : p + q = n) :
    singularRelativeCupPullback k u μ f₁ f₂ hA₁ hA₂ hZ p q n h =
      singularRelativeCupPullback k u μ f₁' f₂' hA₁ hA₂ hZ' p q n h := by
  subst h₁ h₂
  rfl

/-- **Naturality in the source**: pulling back the relative cup product of pulled-back classes
along a map `φ : (X', Z') ⟶ (X, Z)` gives the relative cup product of the classes pulled back
along `φ ≫ f₁` and `φ ≫ f₂`. -/
lemma singularCohomologyMap_singularRelativeCupPullback (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L)
    (f₁ : X ⟶ Y₁) (f₂ : X ⟶ Y₂) {A₁ : Set Y₁} {A₂ : Set Y₂} (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂)
    {Z : Set X} (hZ : Z ⊆ f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂) (φ : X' ⟶ X) {Z' : Set X'}
    (hφ : Set.MapsTo φ Z' Z) (hZ' : Z' ⊆ (φ ≫ f₁) ⁻¹' A₁ ∪ (φ ≫ f₂) ⁻¹' A₂) (p q n : ℕ)
    (h : p + q = n)
    (a : (TopPair.ofSubset A₁).singularCohomology R k M p)
    (b : (TopPair.ofSubset A₂).singularCohomology S k N q) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap φ hφ) n
        (singularRelativeCupPullback k u μ f₁ f₂ hA₁ hA₂ hZ p q n h a b) =
      singularRelativeCupPullback k u μ (φ ≫ f₁) (φ ≫ f₂) hA₁ hA₂ hZ' p q n h a b := by
  have hφ₁ : Set.MapsTo φ ((φ ≫ f₁) ⁻¹' A₁) (f₁ ⁻¹' A₁) := fun _ hx ↦ hx
  have hf₁ : TopPair.ofSubsetMap (φ ≫ f₁) (Set.mapsTo_preimage _ A₁) =
      TopPair.ofSubsetMap φ hφ₁ ≫ TopPair.ofSubsetMap f₁ (Set.mapsTo_preimage _ _) :=
    TopPair.ofSubsetMap_comp _ _ _ _ _
  have hφ₂ : Set.MapsTo φ ((φ ≫ f₂) ⁻¹' A₂) (f₂ ⁻¹' A₂) := fun _ hx ↦ hx
  have hf₂ : TopPair.ofSubsetMap (φ ≫ f₂) (Set.mapsTo_preimage _ A₂) =
      TopPair.ofSubsetMap φ hφ₂ ≫ TopPair.ofSubsetMap f₂ (Set.mapsTo_preimage _ _) :=
    TopPair.ofSubsetMap_comp _ _ _ _ _
  rw [singularRelativeCupPullback_apply, singularRelativeCupPullback_apply, hf₁, hf₂,
    TopPair.singularCohomologyMap_comp_apply, TopPair.singularCohomologyMap_comp_apply,
    singularRelativeCup_naturality k u μ
      ((hA₁.preimage (φ ≫ f₁).hom.continuous).preimage continuous_subtypeVal)
      ((hA₂.preimage (φ ≫ f₂).hom.continuous).preimage continuous_subtypeVal)
      ((hA₁.preimage f₁.hom.continuous).preimage continuous_subtypeVal)
      ((hA₂.preimage f₂.hom.continuous).preimage continuous_subtypeVal) φ hφ₁ hφ₂,
    ← TopPair.singularCohomologyMap_comp_apply, ← TopPair.singularCohomologyMap_comp_apply]
  congr 3
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
    (by rw [Category.comp_id, Category.id_comp])

/-- **Naturality in the targets**: the relative cup product of pulled-back classes of
`g₁^* a` and `g₂^* b`, for maps `g₁ : (Y₁', A₁') ⟶ (Y₁, A₁)` and `g₂ : (Y₂', A₂') ⟶ (Y₂, A₂)`, is
the relative cup product of `a` and `b` pulled back along `f₁ ≫ g₁` and `f₂ ≫ g₂`. -/
lemma singularRelativeCupPullback_singularCohomologyMap (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L)
    (f₁ : X ⟶ Y₁') (f₂ : X ⟶ Y₂') (g₁ : Y₁' ⟶ Y₁) (g₂ : Y₂' ⟶ Y₂) {A₁ : Set Y₁} {A₂ : Set Y₂}
    {A₁' : Set Y₁'} {A₂' : Set Y₂'} (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂) (hA₁' : IsOpen A₁')
    (hA₂' : IsOpen A₂') (hg₁ : Set.MapsTo g₁ A₁' A₁) (hg₂ : Set.MapsTo g₂ A₂' A₂) {Z : Set X}
    (hZ : Z ⊆ f₁ ⁻¹' A₁' ∪ f₂ ⁻¹' A₂') (hZ' : Z ⊆ (f₁ ≫ g₁) ⁻¹' A₁ ∪ (f₂ ≫ g₂) ⁻¹' A₂)
    (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset A₁).singularCohomology R k M p)
    (b : (TopPair.ofSubset A₂).singularCohomology S k N q) :
    singularRelativeCupPullback k u μ f₁ f₂ hA₁' hA₂' hZ p q n h
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap g₁ hg₁) p a)
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap g₂ hg₂) q b) =
      singularRelativeCupPullback k u μ (f₁ ≫ g₁) (f₂ ≫ g₂) hA₁ hA₂ hZ' p q n h a b := by
  have hU : Set.MapsTo (𝟙 X) (f₁ ⁻¹' A₁') ((f₁ ≫ g₁) ⁻¹' A₁) := fun _ hx ↦ hg₁ hx
  have hV : Set.MapsTo (𝟙 X) (f₂ ⁻¹' A₂') ((f₂ ≫ g₂) ⁻¹' A₂) := fun _ hx ↦ hg₂ hx
  have hf₁ : TopPair.ofSubsetMap f₁ (Set.mapsTo_preimage _ A₁') ≫ TopPair.ofSubsetMap g₁ hg₁ =
      TopPair.ofSubsetMap (𝟙 X) hU ≫ TopPair.ofSubsetMap (f₁ ≫ g₁) (Set.mapsTo_preimage _ _) :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by simp)
  have hf₂ : TopPair.ofSubsetMap f₂ (Set.mapsTo_preimage _ A₂') ≫ TopPair.ofSubsetMap g₂ hg₂ =
      TopPair.ofSubsetMap (𝟙 X) hV ≫ TopPair.ofSubsetMap (f₂ ≫ g₂) (Set.mapsTo_preimage _ _) :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by simp)
  rw [singularRelativeCupPullback_apply, singularRelativeCupPullback_apply,
    ← TopPair.singularCohomologyMap_comp_apply, ← TopPair.singularCohomologyMap_comp_apply, hf₁,
    hf₂, TopPair.singularCohomologyMap_comp_apply, TopPair.singularCohomologyMap_comp_apply,
    singularRelativeCup_naturality k u μ
      ((hA₁'.preimage f₁.hom.continuous).preimage continuous_subtypeVal)
      ((hA₂'.preimage f₂.hom.continuous).preimage continuous_subtypeVal)
      ((hA₁.preimage (f₁ ≫ g₁).hom.continuous).preimage continuous_subtypeVal)
      ((hA₂.preimage (f₂ ≫ g₂).hom.continuous).preimage continuous_subtypeVal) (𝟙 X) hU hV,
    ← TopPair.singularCohomologyMap_comp_apply]
  congr 3
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _)

/-- **Naturality of `singularRelativeCupPullback`** in a source map `φ : (X, Z) ⟶ (X', Z')` and
two target maps `g₁ : (Y₁, A₁) ⟶ (Y₁', A₁')` and `g₂ : (Y₂, A₂) ⟶ (Y₂', A₂')` forming commuting
squares `f₁ ≫ g₁ = φ ≫ f₁'` and `f₂ ≫ g₂ = φ ≫ f₂'`. -/
lemma singularRelativeCupPullback_naturality (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L)
    {f₁ : X ⟶ Y₁} {f₂ : X ⟶ Y₂} {f₁' : X' ⟶ Y₁'} {f₂' : X' ⟶ Y₂'}
    (φ : X ⟶ X') (g₁ : Y₁ ⟶ Y₁') (g₂ : Y₂ ⟶ Y₂')
    (h₁ : f₁ ≫ g₁ = φ ≫ f₁') (h₂ : f₂ ≫ g₂ = φ ≫ f₂')
    {A₁ : Set Y₁} {A₂ : Set Y₂} {A₁' : Set Y₁'} {A₂' : Set Y₂'}
    (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂) (hA₁' : IsOpen A₁') (hA₂' : IsOpen A₂')
    {hg₁ : Set.MapsTo g₁ A₁ A₁'} {hg₂ : Set.MapsTo g₂ A₂ A₂'}
    {Z : Set X} {Z' : Set X'} (hφ : Set.MapsTo φ Z Z')
    (hZ : Z ⊆ f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂) (hZ' : Z' ⊆ f₁' ⁻¹' A₁' ∪ f₂' ⁻¹' A₂')
    (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset A₁').singularCohomology R k M p)
    (b : (TopPair.ofSubset A₂').singularCohomology S k N q) :
    singularRelativeCupPullback k u μ f₁ f₂ hA₁ hA₂ hZ p q n h
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap g₁ hg₁) p a)
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap g₂ hg₂) q b) =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap φ hφ) n
        (singularRelativeCupPullback k u μ f₁' f₂' hA₁' hA₂' hZ' p q n h a b) := by
  have hZ₁ : Z ⊆ (f₁ ≫ g₁) ⁻¹' A₁' ∪ (f₂ ≫ g₂) ⁻¹' A₂' :=
    hZ.trans (Set.union_subset_union (fun _ hx ↦ hg₁ hx) fun _ hx ↦ hg₂ hx)
  refine (singularRelativeCupPullback_singularCohomologyMap k u μ f₁ f₂ g₁ g₂ hA₁' hA₂' hA₁ hA₂
    hg₁ hg₂ hZ hZ₁ p q n h a b).trans ?_
  refine Eq.trans ?_ (singularCohomologyMap_singularRelativeCupPullback k u μ f₁' f₂' hA₁' hA₂'
    hZ' φ hφ (h₁ ▸ h₂ ▸ hZ₁) p q n h a b).symm
  exact DFunLike.congr_fun (DFunLike.congr_fun
    (singularRelativeCupPullback_congr k u μ h₁ h₂ hA₁' hA₂' hZ₁ _ p q n h) a) b

/-- **Compatibility with the absolute cup product**: the image in `Hⁿ(X)` of the relative cup
product of pulled-back classes of `a` and `b` is the cup product of the pull-backs along `f₁` and
`f₂` of the images of `a` and `b` in absolute cohomology. -/
@[simp]
lemma singularCohomologyπ_singularRelativeCupPullback (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L)
    (f₁ : X ⟶ Y₁) (f₂ : X ⟶ Y₂) {A₁ : Set Y₁} {A₂ : Set Y₂} (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂)
    {Z : Set X} (hZ : Z ⊆ f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂) (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset A₁).singularCohomology R k M p)
    (b : (TopPair.ofSubset A₂).singularCohomology S k N q) :
    (TopPair.ofSubset Z).singularCohomologyπ T k L n
        (singularRelativeCupPullback k u μ f₁ f₂ hA₁ hA₂ hZ p q n h a b) =
      X.singularCup k u μ p q n h
        (TopCat.singularCohomologyMap f₁ p ((TopPair.ofSubset A₁).singularCohomologyπ R k M p a))
        (TopCat.singularCohomologyMap f₂ q
          ((TopPair.ofSubset A₂).singularCohomologyπ S k N q b)) := by
  rw [singularRelativeCupPullback_apply,
    TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap,
    singularCohomologyπ_singularRelativeCup,
    TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap,
    TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap, TopCat.singularCohomologyMap_id]
  rfl

open AlgebraicTopology in
/-- **Compatibility of `singularRelativeCupPullback` with change of chain coefficients**: for
`g : T' ⟶ T` and `u : T ⟶ R ⊗ S`, the relative cup product of pulled-back classes along
`g ≫ u` is the product along `u` followed by the chain-coefficient change induced by `g`. -/
lemma singularRelativeCupPullback_precomp {T' : C} (g : T' ⟶ T) (u : T ⟶ R ⊗ S)
    (μ : M ⊗ N ⟶ L) (f₁ : X ⟶ Y₁) (f₂ : X ⟶ Y₂) {A₁ : Set Y₁} {A₂ : Set Y₂}
    (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂) {Z : Set X} (hZ : Z ⊆ f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂)
    (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset A₁).singularCohomology R k M p)
    (b : (TopPair.ofSubset A₂).singularCohomology S k N q) :
    singularRelativeCupPullback k (g ≫ u) μ f₁ f₂ hA₁ hA₂ hZ p q n h a b =
      (TopPair.ofSubset Z).singularCohomologyChainCoefficientMap k L g n
        (singularRelativeCupPullback k u μ f₁ f₂ hA₁ hA₂ hZ p q n h a b) := by
  rw [singularRelativeCupPullback_apply, singularRelativeCupPullback_apply,
    singularRelativeCup_precomp, ← ConcreteCategory.comp_apply,
    ← TopPair.singularCohomologyChainCoefficientMap_naturality, ConcreteCategory.comp_apply]

open AlgebraicTopology in
/-- **Compatibility of `singularRelativeCupPullback` with factor chain-coefficient changes**: the
relative cup product of pulled-back classes along `u ≫ (f ⊗ g)` is the product along `u` of the
classes pulled back along the changes of chain coefficients `f` and `g` of the two factors. -/
lemma singularRelativeCupPullback_comp_tensorHom {R' S' : C} (u : T ⟶ R' ⊗ S') (f : R' ⟶ R)
    (g : S' ⟶ S) (μ : M ⊗ N ⟶ L) (f₁ : X ⟶ Y₁) (f₂ : X ⟶ Y₂) {A₁ : Set Y₁} {A₂ : Set Y₂}
    (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂) {Z : Set X} (hZ : Z ⊆ f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂) (p q n : ℕ)
    (h : p + q = n) (a : (TopPair.ofSubset A₁).singularCohomology R k M p)
    (b : (TopPair.ofSubset A₂).singularCohomology S k N q) :
    singularRelativeCupPullback k (u ≫ (f ⊗ₘ g)) μ f₁ f₂ hA₁ hA₂ hZ p q n h a b =
      singularRelativeCupPullback k u μ f₁ f₂ hA₁ hA₂ hZ p q n h
        ((TopPair.ofSubset A₁).singularCohomologyChainCoefficientMap k M f p a)
        ((TopPair.ofSubset A₂).singularCohomologyChainCoefficientMap k N g q b) := by
  rw [singularRelativeCupPullback_apply, singularRelativeCupPullback_apply,
    singularRelativeCup_comp_tensorHom]
  simp only [← ConcreteCategory.comp_apply,
    TopPair.singularCohomologyChainCoefficientMap_naturality]

end Pullback

end TopCat
