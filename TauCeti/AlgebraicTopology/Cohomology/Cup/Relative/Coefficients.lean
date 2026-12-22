/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Relative.ULift
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit

/-!
# Relative cup products under changes of coefficients

The relative cup product `Hᵖ(X, U; R, M) × H^q(X, V; S, N) ⟶ Hⁿ(X, U ∪ V; T, L)`
(`TopCat.singularRelativeCup`) is taken along a diagonal `u : T ⟶ R ⊗ S` of the chain coefficients
and a pairing `μ : M ⊗ N ⟶ L` of the cochain values. This file shows that it is natural in both.

* **Chain coefficients.** If `c ≫ u = u' ≫ (a ⊗ b)`, the relative Alexander–Whitney diagonals along
  `u` and `u'` commute with the changes of chain coefficients along `a`, `b` and `c`
  (`TopCat.relativeAlexanderWhitneyDiagonal_coefficient_naturality`, the relative form of
  `TopCat.alexanderWhitneyDiagonal_coefficient_naturality`), so the relative cup product along
  `u'` of classes read with chain coefficients changed along `a` and `b` is the relative cup product
  along `u`, read with chain coefficients changed along `c`
  (`TopCat.singularRelativeCup_coefficient_naturality`).
* **Cochain values.** If `(f ⊗ g) ≫ μ' = μ ≫ e`, the relative cup product along `μ'` of classes with
  values changed along `f` and `g` is the relative cup product along `μ` with values changed along
  `e` (`TopCat.singularRelativeCup_value_naturality`).
* The same holds for relative cup products of pulled-back classes
  (`TopCat.singularRelativeCupPullback_coefficient_naturality`,
  `TopCat.singularRelativeCupPullback_value_naturality`).

**Integral coefficients.** Relative classes such as Thom classes of oriented vector bundles are
built with chain coefficients and values `ULift ℤ`, while the shriek maps of tubes and the integral
intersection theory of closed manifolds use `ℤ`. Through `ULift ℤ ≅ ℤ`, the diagonal `n ↦ 1 ⊗ n`
and the multiplication of `ULift ℤ` (`ModuleCat.uliftTensorSelfIso`) are the inverse left unitor and
the right unitor of `ℤ`. Hence the change to integral coefficients `TopPair.uliftIntCoeffMap`
carries the relative cup product of pulled-back classes with coefficients `ULift ℤ` to the one of
their integral images (`TopCat.uliftIntCoeffMap_singularRelativeCupPullback`). This lets a product
such as `π^* ℓ ⌣ u` of a local class of the base of a vector bundle with a Thom class, which reads
the sign of a tube at a point of its core, be computed with the coefficients `ULift ℤ` of
orientations.

## Main results

* `TopCat.singularRelativeCup_coefficient_naturality`,
  `TopCat.singularRelativeCup_value_naturality`: naturality of the relative cup product in the
  chain coefficients and in the cochain values.
* `TopCat.singularRelativeCupPullback_coefficient_naturality`,
  `TopCat.singularRelativeCupPullback_value_naturality`: the same for pulled-back classes.
* `TopCat.uliftIntCoeffMap_singularRelativeCupPullback`: the change from `ULift ℤ` to `ℤ`
  coefficients commutes with relative cup products of pulled-back classes.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, the relative cup product `Hᵏ(X, A) × Hˡ(X, B) ⟶ Hᵏ⁺ˡ(X, A ∪ B)` and its coefficients.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] {R S T M N L R' S' T' : C}

namespace TopCat

variable {X : TopCat.{w}}

/-- **The relative Alexander–Whitney diagonal is natural in the coefficients.** If
`c ≫ u = u' ≫ (a ⊗ b)`, the relative Alexander–Whitney diagonals of `U` and `V` along `u` and `u'`
commute with the changes of chain coefficients along `a`, `b` and `c`. -/
@[reassoc]
lemma relativeAlexanderWhitneyDiagonal_coefficient_naturality (U V : Set X) (u : T ⟶ R ⊗ S)
    (u' : T' ⟶ R' ⊗ S') (a : R' ⟶ R) (b : S' ⟶ S) (c : T' ⟶ T)
    (hu : c ≫ u = u' ≫ (a ⊗ₘ b)) :
    ((SSetPair.chainComplexFunctor C).map c).app (X.smallSingularSubcomplex ![U, V]).pair ≫
        relativeAlexanderWhitneyDiagonal U V u =
      relativeAlexanderWhitneyDiagonal U V u' ≫
        (((SSetPair.chainComplexFunctor C).map a).app (TopPair.toSSetPair.obj (TopPair.ofSubset U))
          ⊗ₘ ((SSetPair.chainComplexFunctor C).map b).app
            (TopPair.toSSetPair.obj (TopPair.ofSubset V))) := by
  rw [← cancel_epi ((X.smallSingularSubcomplex ![U, V]).pair.chainComplexπ T'),
    chainComplexπ_relativeAlexanderWhitneyDiagonal_assoc]
  have hπ := (SSetPair.chainComplexShortComplexCoefficientMap c
    (X.smallSingularSubcomplex ![U, V]).pair).comm₂₃
  simp only [SSetPair.chainComplexShortComplexCoefficientMap_τ₂,
    SSetPair.chainComplexShortComplexCoefficientMap_τ₃] at hπ
  have hπU := (SSetPair.chainComplexShortComplexCoefficientMap a
    (TopPair.toSSetPair.obj (TopPair.ofSubset U))).comm₂₃
  have hπV := (SSetPair.chainComplexShortComplexCoefficientMap b
    (TopPair.toSSetPair.obj (TopPair.ofSubset V))).comm₂₃
  simp only [SSetPair.chainComplexShortComplexCoefficientMap_τ₂,
    SSetPair.chainComplexShortComplexCoefficientMap_τ₃] at hπU hπV
  rw [← Category.assoc, ← hπ, Category.assoc, chainComplexπ_relativeAlexanderWhitneyDiagonal]
  erw [← Category.assoc, alexanderWhitneyDiagonal_coefficient_naturality X u u' a b c hu]
  rw [Category.assoc]
  congr 1
  exact (HomologicalComplex.tensorHom_comp_tensorHom _ _ _ _).trans
    ((congrArg₂ (· ⊗ₘ ·) hπU hπV).trans (HomologicalComplex.tensorHom_comp_tensorHom _ _ _ _).symm)

variable (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C]

/-- **The relative cup product is natural in the chain coefficients.** If
`c ≫ u = u' ≫ (a ⊗ b)`, then changing the chain coefficients of `x ∈ Hᵖ(X, U)` along `a` and of
`y ∈ H^q(X, V)` along `b` and taking their relative cup product along `u'` is changing the chain
coefficients of their relative cup product along `u` by `c`. -/
lemma singularRelativeCup_coefficient_naturality (u : T ⟶ R ⊗ S) (u' : T' ⟶ R' ⊗ S')
    (a : R' ⟶ R) (b : S' ⟶ S) (c : T' ⟶ T) (hu : c ≫ u = u' ≫ (a ⊗ₘ b)) (μ : M ⊗ N ⟶ L)
    (U V : Set X)
    (hUV : QuasiIso (SSetPair.cochainComplexMap (R := T) (k := k) (M := L)
      (smallSingularSubcomplexPairToUnion U V)))
    (hUV' : QuasiIso (SSetPair.cochainComplexMap (R := T') (k := k) (M := L)
      (smallSingularSubcomplexPairToUnion U V))) (p q n : ℕ) (h : p + q = n)
    (x : (TopPair.ofSubset U).singularCohomology R k M p)
    (y : (TopPair.ofSubset V).singularCohomology S k N q) :
    singularRelativeCup k u' μ U V hUV' p q n h
        ((TopPair.ofSubset U).singularCohomologyChainCoefficientMap k M a p x)
        ((TopPair.ofSubset V).singularCohomologyChainCoefficientMap k N b q y) =
      (TopPair.ofSubset (U ∪ V)).singularCohomologyChainCoefficientMap k L c n
        (singularRelativeCup k u μ U V hUV p q n h x y) := by
  -- Both sides are determined by their images under the small-chain isomorphism.
  refine (ConcreteCategory.injective_of_mono_of_preservesPullback
    (homologyMap (SSetPair.cochainComplexMap (R := T') (k := k) (M := L)
      (smallSingularSubcomplexPairToUnion U V)) n)) ?_
  rw [homologyMap_cochainComplexMap_singularRelativeCup]
  -- The change of chain coefficients commutes with the small-chain map.
  have hnat := congrArg (fun φ ↦ homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k L).map
      φ.op) n) (((SSetPair.chainComplexFunctor C).map c).naturality
        (smallSingularSubcomplexPairToUnion U V))
  simp only [op_comp, Functor.map_comp, HomologicalComplex.homologyMap_comp] at hnat
  rw [← ConcreteCategory.comp_apply]
  -- `erw`: `hnat` writes the small-chain map through `SSetPair.chainComplexFunctor`, the goal
  -- through `SSetPair.cochainComplexMap`; the two agree by definition.
  erw [hnat]
  refine (TauCeti.ChainComplex.cup_naturality _ μ _ _ _ _
    (relativeAlexanderWhitneyDiagonal_coefficient_naturality U V u u' a b c hu) p q n h x
      y).trans ?_
  rw [← homologyMap_cochainComplexMap_singularRelativeCup k u μ U V hUV p q n h x y]
  exact (ConcreteCategory.comp_apply _ _ _).symm

/-- **The relative cup product is natural in the cochain values.** If
`(f ⊗ g) ≫ μ' = μ ≫ e`, then changing the values of `x ∈ Hᵖ(X, U)` along `f` and of
`y ∈ H^q(X, V)` along `g` and taking their relative cup product along `μ'` is changing the values
of their relative cup product along `μ` by `e`. -/
lemma singularRelativeCup_value_naturality {M' N' L' : C} (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L)
    (μ' : M' ⊗ N' ⟶ L') (f : M ⟶ M') (g : N ⟶ N') (e : L ⟶ L') (hμ : (f ⊗ₘ g) ≫ μ' = μ ≫ e)
    (U V : Set X)
    (hUV : QuasiIso (SSetPair.cochainComplexMap (R := T) (k := k) (M := L)
      (smallSingularSubcomplexPairToUnion U V)))
    (hUV' : QuasiIso (SSetPair.cochainComplexMap (R := T) (k := k) (M := L')
      (smallSingularSubcomplexPairToUnion U V))) (p q n : ℕ) (h : p + q = n)
    (x : (TopPair.ofSubset U).singularCohomology R k M p)
    (y : (TopPair.ofSubset V).singularCohomology S k N q) :
    singularRelativeCup k u μ' U V hUV' p q n h
        (homologyMap (((TopPair.ofSubset U).singularChainComplex R).linearYonedaObjMap k f) p x)
        (homologyMap (((TopPair.ofSubset V).singularChainComplex S).linearYonedaObjMap k g) q y) =
      homologyMap (((TopPair.ofSubset (U ∪ V)).singularChainComplex T).linearYonedaObjMap k e) n
        (singularRelativeCup k u μ U V hUV p q n h x y) := by
  -- Both sides are determined by their images under the small-chain isomorphism.
  refine (ConcreteCategory.injective_of_mono_of_preservesPullback
    (homologyMap (SSetPair.cochainComplexMap (R := T) (k := k) (M := L')
      (smallSingularSubcomplexPairToUnion U V)) n)) ?_
  rw [homologyMap_cochainComplexMap_singularRelativeCup,
    TauCeti.ChainComplex.cup_homologyMap_linearYonedaObjMap_left,
    TauCeti.ChainComplex.cup_homologyMap_linearYonedaObjMap_right, ← Category.assoc,
    ← tensorHom_def', hμ]
  rw [← TauCeti.ChainComplex.homologyMap_linearYonedaObjMap_cup,
    ← homologyMap_cochainComplexMap_singularRelativeCup k u μ U V hUV p q n h x y,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  -- The change of values commutes with the small-chain map.
  -- `SSetPair.cochainComplexMap` is by definition the precomposition
  -- `(linearYonedaFunctor k _).map (chainComplexMap _ _).op`.
  have hnat := congrArg (fun φ ↦ homologyMap φ n)
    (ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map k
      (SSetPair.chainComplexMap (smallSingularSubcomplexPairToUnion U V) T) e)
  exact (ConcreteCategory.congr_hom hnat _).symm

section Pullback

variable {Y₁ Y₂ : TopCat.{w}}

/-- **The relative cup product of pulled-back classes is natural in the chain coefficients.** If
`c ≫ u = u' ≫ (a ⊗ b)`, then changing the chain coefficients of `x ∈ Hᵖ(Y₁, A₁)` along `a` and of
`y ∈ H^q(Y₂, A₂)` along `b` and taking the relative cup product of their pull-backs along `u'` is
changing the chain coefficients of the relative cup product along `u` by `c`. -/
lemma singularRelativeCupPullback_coefficient_naturality (u : T ⟶ R ⊗ S) (u' : T' ⟶ R' ⊗ S')
    (a : R' ⟶ R) (b : S' ⟶ S) (c : T' ⟶ T) (hu : c ≫ u = u' ≫ (a ⊗ₘ b)) (μ : M ⊗ N ⟶ L)
    (f₁ : X ⟶ Y₁) (f₂ : X ⟶ Y₂) {A₁ : Set Y₁} {A₂ : Set Y₂} (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂)
    {Z : Set X} (hZ : Z ⊆ f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂) (p q n : ℕ) (h : p + q = n)
    (x : (TopPair.ofSubset A₁).singularCohomology R k M p)
    (y : (TopPair.ofSubset A₂).singularCohomology S k N q) :
    singularRelativeCupPullback k u' μ f₁ f₂ hA₁ hA₂ hZ p q n h
        ((TopPair.ofSubset A₁).singularCohomologyChainCoefficientMap k M a p x)
        ((TopPair.ofSubset A₂).singularCohomologyChainCoefficientMap k N b q y) =
      (TopPair.ofSubset Z).singularCohomologyChainCoefficientMap k L c n
        (singularRelativeCupPullback k u μ f₁ f₂ hA₁ hA₂ hZ p q n h x y) := by
  rw [singularRelativeCupPullback_apply, singularRelativeCupPullback_apply]
  simp only [← ConcreteCategory.comp_apply,
    ← TopPair.singularCohomologyChainCoefficientMap_naturality]
  simp only [ConcreteCategory.comp_apply]
  rw [singularRelativeCup_coefficient_naturality k u u' a b c hu μ _ _
    (quasiIso_cochainComplexMap_smallSingularSubcomplexPairToUnion T k L _ _
      ((hA₁.preimage f₁.hom.continuous).preimage continuous_subtypeVal)
      ((hA₂.preimage f₂.hom.continuous).preimage continuous_subtypeVal))]
  exact (ConcreteCategory.congr_hom
    (TopPair.singularCohomologyChainCoefficientMap_naturality _ k L c n) _).symm

/-- **The relative cup product of pulled-back classes is natural in the cochain values.** If
`(f ⊗ g) ≫ μ' = μ ≫ e`, then changing the values of `x ∈ Hᵖ(Y₁, A₁)` along `f` and of
`y ∈ H^q(Y₂, A₂)` along `g` and taking the relative cup product of their pull-backs along `μ'` is
changing the values of the relative cup product along `μ` by `e`. -/
lemma singularRelativeCupPullback_value_naturality {M' N' L' : C} (u : T ⟶ R ⊗ S)
    (μ : M ⊗ N ⟶ L) (μ' : M' ⊗ N' ⟶ L') (f : M ⟶ M') (g : N ⟶ N') (e : L ⟶ L')
    (hμ : (f ⊗ₘ g) ≫ μ' = μ ≫ e) (f₁ : X ⟶ Y₁) (f₂ : X ⟶ Y₂) {A₁ : Set Y₁} {A₂ : Set Y₂}
    (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂) {Z : Set X} (hZ : Z ⊆ f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂)
    (p q n : ℕ) (h : p + q = n)
    (x : (TopPair.ofSubset A₁).singularCohomology R k M p)
    (y : (TopPair.ofSubset A₂).singularCohomology S k N q) :
    singularRelativeCupPullback k u μ' f₁ f₂ hA₁ hA₂ hZ p q n h
        (homologyMap (((TopPair.ofSubset A₁).singularChainComplex R).linearYonedaObjMap k f) p x)
        (homologyMap (((TopPair.ofSubset A₂).singularChainComplex S).linearYonedaObjMap k g) q y) =
      homologyMap (((TopPair.ofSubset Z).singularChainComplex T).linearYonedaObjMap k e) n
        (singularRelativeCupPullback k u μ f₁ f₂ hA₁ hA₂ hZ p q n h x y) := by
  rw [singularRelativeCupPullback_apply, singularRelativeCupPullback_apply]
  simp only [← ConcreteCategory.comp_apply,
    ← TopPair.singularCohomologyMap_comp_homologyMap_linearYonedaObjMap]
  simp only [ConcreteCategory.comp_apply]
  rw [singularRelativeCup_value_naturality k u μ μ' f g e hμ _ _
    (quasiIso_cochainComplexMap_smallSingularSubcomplexPairToUnion T k L _ _
      ((hA₁.preimage f₁.hom.continuous).preimage continuous_subtypeVal)
      ((hA₂.preimage f₂.hom.continuous).preimage continuous_subtypeVal))]
  exact (ConcreteCategory.congr_hom
    (TopPair.singularCohomologyMap_comp_homologyMap_linearYonedaObjMap _ e n) _).symm

end Pullback

section ULift

open TauCeti

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

/-- The diagonal `n ↦ 1 ⊗ n` of `ULift ℤ`, read on `ℤ` through `ℤ ≅ ULift ℤ`, is the inverse of the
left unitor of `ℤ`. -/
private lemma uliftIntIso_inv_comp_uliftTensorSelfIso_inv :
    uliftIntIso.inv ≫ (ModuleCat.uliftTensorSelfIso ℤ).inv =
      (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv ≫ (uliftIntIso.inv ⊗ₘ uliftIntIso.inv) := by
  ext1
  refine LinearMap.ext_ring ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply (M := 𝟙_ (ModuleCat.{0} ℤ)),
    ModuleCat.MonoidalCategory.tensorHom_tmul]
  -- `erw`: the lemma is stated for `ModuleCat.Hom.hom`, the goal applies `uliftIntIso.inv` through
  -- `ConcreteCategory.hom`; the two agree by definition.
  erw [ModuleCat.uliftTensorSelfIso_inv_apply]
  exact congrArg (· ⊗ₜ _) (uliftIntIso_inv_apply 1).symm

/-- The multiplication of `ULift ℤ`, read in `ℤ` through `ULift ℤ ≅ ℤ`, is the right unitor of
`ℤ`. -/
private lemma tensorHom_uliftIntIso_hom_comp_rightUnitor_hom :
    (uliftIntIso.hom ⊗ₘ uliftIntIso.hom) ≫ (ρ_ (𝟙_ (ModuleCat.{0} ℤ))).hom =
      (ModuleCat.uliftTensorSelfIso ℤ).hom ≫ uliftIntIso.hom := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.uliftTensorSelfIso_hom_tmul,
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply (M := 𝟙_ (ModuleCat.{0} ℤ))]
  -- `erw`: two of the three applications of `uliftIntIso.hom` go through `ConcreteCategory.hom`,
  -- which the lemma, stated for `ModuleCat.Hom.hom`, matches only up to unfolding.
  rw [uliftIntIso_hom_apply]
  erw [uliftIntIso_hom_apply, uliftIntIso_hom_apply]
  exact (smul_eq_mul b.down a.down).trans (mul_comm b.down a.down)

variable {Y₁ Y₂ X : TopCat.{0}}

/-- **The relative cup product of pulled-back classes under the change to integral
coefficients.** Changing the chain coefficients and the values of a relative cup product of
pulled-back classes with coefficients `ULift ℤ`, along the diagonal and the multiplication of
`ULift ℤ` (`ModuleCat.uliftTensorSelfIso`), to `ℤ` (`TopPair.uliftIntCoeffMap`) gives the relative
cup product of the integral images, along the inverse left unitor and the right unitor of `ℤ`. -/
theorem uliftIntCoeffMap_singularRelativeCupPullback (f₁ : X ⟶ Y₁) (f₂ : X ⟶ Y₂) {A₁ : Set Y₁}
    {A₂ : Set Y₂} (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂) {Z : Set X}
    (hZ : Z ⊆ f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂) (p q n : ℕ) (h : p + q = n)
    (x : (TopPair.ofSubset A₁).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) p)
    (y : (TopPair.ofSubset A₂).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) q) :
    (TopPair.ofSubset Z).uliftIntCoeffMap n
        (singularRelativeCupPullback ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
          (ModuleCat.uliftTensorSelfIso ℤ).hom f₁ f₂ hA₁ hA₂ hZ p q n h x y) =
      singularRelativeCupPullback ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv (ρ_ (𝟙_ (ModuleCat.{0} ℤ))).hom
        f₁ f₂ hA₁ hA₂ hZ p q n h ((TopPair.ofSubset A₁).uliftIntCoeffMap p x)
        ((TopPair.ofSubset A₂).uliftIntCoeffMap q y) := by
  simp only [TopPair.uliftIntCoeffMap_def, ConcreteCategory.comp_apply]
  rw [← singularRelativeCupPullback_coefficient_naturality ℤ _ _ _ _ _
      uliftIntIso_inv_comp_uliftTensorSelfIso_inv,
    ← singularRelativeCupPullback_value_naturality ℤ _ _ _ _ _ _
      tensorHom_uliftIntIso_hom_comp_rightUnitor_hom]
  -- The two sides differ only in writing the chain coefficients `ℤ` as `𝟙_ (ModuleCat ℤ)` or as
  -- `ModuleCat.of ℤ ℤ`, which are equal by definition.
  rfl

end ULift

end TopCat
