/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Cap.Cross
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import TauCeti.AlgebraicTopology.Singular.CrossProduct
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.HomologyCross

/-!
# Capping a cross product with a class of the first factor

For spaces `X` and `Y`, a homology class `x ∈ Hₙ(X)`, a homology class `y ∈ H_s(Y)` and a cohomology
class `α ∈ Hᵖ(X)`, the cap product of the cross product `x × y ∈ Hₙ₊ₛ(X × Y)` with the pull-back of
`α` along the projection `pr₁ : X × Y → X` is

`(x × y) ⌢ pr₁^*α = (x ⌢ α) × y`,

with no sign (`TopCat.singularCapLinearMap_singularHomologyCrossBilinear_fst`, with coefficients in
a commutative ring, and `TopCat.singularHomologyCross_comp_singularCap_fst` with coefficients in an
abelian monoidal category). Here the cap product `x ⌢ α` evaluates `α` on front faces, and the
cochain factor is to the left in `x ⌢ (α ⌣ β) = (x ⌢ α) ⌢ β`.

Under the Alexander–Whitney map `C(X × Y) ⟶ C(X) ⊗ C(Y)`, a chain homotopy equivalence inducing
the inverse of the cross product, the identity is the algebraic one of
`TauCeti.Algebra.Homology.Monoidal.Cap.Cross`. What has to be checked is that the diagonal
`C(X × Y) ⟶ C(X × Y) ⊗ C(X × Y)`, projected to `C(X) ⊗ (C(X) ⊗ C(Y))`, is the diagonal of `X`
tensored with `C(Y)`
(`TopCat.alexanderWhitneyDiagonal_comp_tensorHom_fst_alexanderWhitney`). This is the
coassociativity of the Alexander–Whitney map, applied along `(x, y) ↦ (x, x, y)`.

## Main results

* `TopCat.alexanderWhitneyDiagonal_comp_tensorHom_fst_alexanderWhitney`: the diagonal of `X × Y`
  projected to the first factor of its first copy.
* `TopCat.singularHomologyCross_comp_singularCap_fst`,
  `TopCat.singularCapLinearMap_singularHomologyCrossBilinear_fst`: `(x × y) ⌢ pr₁^*α = (x ⌢ α) × y`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Sections 3.3 and 3.B.
* A. Dold, *Lectures on Algebraic Topology*, Chapter VII, §12 (the cap product of a cross product).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicTopology
  HomologicalComplex TensorProduct TauCeti

universe w v u

namespace TopCat

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

section Chain
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] {R S T : C}

/-- **The diagonal of a product, projected to the first factor of its first copy.** The
Alexander–Whitney diagonal of `X × Y`, followed by the projection `C(X × Y) ⟶ C(X)` on the first
tensor factor and by the Alexander–Whitney map `C(X × Y) ⟶ C(X) ⊗ C(Y)` on the second, is the
Alexander–Whitney map of `X × Y` followed by the diagonal of `X`, up to associators. -/
lemma alexanderWhitneyDiagonal_comp_tensorHom_fst_alexanderWhitney (X Y : TopCat.{w}) (S' : C)
    (u : T ⟶ R ⊗ S) :
    (X ⊗ Y).alexanderWhitneyDiagonal ((u ▷ S') ≫ (α_ R S S').hom) ≫
        (SSet.chainComplexMap (toSSet.map (fst X Y)) R ⊗ₘ alexanderWhitney X Y S S') =
      alexanderWhitney X Y T S' ≫ (X.alexanderWhitneyDiagonal u ▷ (toSSet.obj Y).chainComplex S') ≫
        (α_ _ _ _).hom := by
  -- Both sides are pushed to the Alexander–Whitney map of `X × (X × Y)` along `(x, y) ↦ (x, x, y)`.
  have hdiag : lift (𝟙 (X ⊗ Y)) (𝟙 (X ⊗ Y)) ≫ (fst X Y ⊗ₘ 𝟙 (X ⊗ Y)) =
      (lift (𝟙 X) (𝟙 X) ⊗ₘ 𝟙 Y) ≫ (α_ X X Y).hom := by
    ext1 <;> [skip; ext1] <;> simp
  have hfst := alexanderWhitney_naturality (fst X Y) (𝟙 (X ⊗ Y)) R (S ⊗ S')
  have hΔ := alexanderWhitney_naturality (lift (𝟙 X) (𝟙 X)) (𝟙 Y) (R ⊗ S) S'
  have hu := alexanderWhitney_coefficient_naturality X Y u (𝟙 S')
  simp only [CategoryTheory.Functor.map_id, tensorHom_id, NatTrans.id_app] at hfst hΔ hu
  rw [TauCeti.alexanderWhitneyDiagonal_eq_comp_alexanderWhitney,
    TauCeti.alexanderWhitneyDiagonal_eq_comp_alexanderWhitney, tensorHom_def]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← reassoc_of% hfst, ← reassoc_of% hu, ← reassoc_of% hΔ, alexanderWhitney_coassoc]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, NatTrans.naturality_assoc]
  have hdiag' := congrArg (toSSet.map ·) hdiag
  simp only [Functor.map_comp, tensorHom_id] at hdiag'
  simp only [← Functor.map_comp_assoc, hdiag']

end Chain

section Homology
variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] {R S T : C}
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight T)]

/-- **Capping a cross product with a class of the first factor**, `(x × y) ⌢ pr₁^*α = (x ⌢ α) × y`:
for `α ∈ Hᵖ(X; R, 𝟙)` and a coefficient morphism `u : T ⟶ R ⊗ S`, capping the cross product of
`x ∈ Hₙ(X; T)` and `y ∈ H_s(Y; S')` with the pull-back of `α` along the first projection is the
cross product of `x ⌢ α` with `y`. There is no sign. -/
theorem singularHomologyCross_comp_singularCap_fst (X Y : TopCat.{w}) (S' : C)
    (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C] (u : T ⟶ R ⊗ S)
    (p q n s m N : ℕ) (h : p + q = n) (hN : n + s = N) (hm : q + s = m) (h' : p + m = N)
    (α : X.singularCohomology R k (𝟙_ C) p) :
    singularHomologyCross X Y T S' n s N hN ≫
        (X ⊗ Y).singularCap k ((u ▷ S') ≫ (α_ R S S').hom) (λ_ (S ⊗ S')).hom p m N h'
          (TopCat.singularCohomologyMap (fst X Y) p α) =
      (X.singularCap k u (λ_ S).hom p q n h α ▷ _) ≫ singularHomologyCross X Y S S' q s m hm := by
  have hiso : IsIso (homologyMap (alexanderWhitney X Y S S') m) := by
    rw [← eilenbergZilberHomotopyEquiv_hom]
    exact ((eilenbergZilberHomotopyEquiv X Y S S').toHomologyIso m).isIso_hom
  have hnat := TauCeti.ChainComplex.cap_naturality (k := k)
    ((X.alexanderWhitneyDiagonal u ▷ (toSSet.obj Y).chainComplex S') ≫ (α_ _ _ _).hom)
    (HomologicalComplex.unitAction _)
    ((X ⊗ Y).alexanderWhitneyDiagonal ((u ▷ S') ≫ (α_ R S S').hom))
    (HomologicalComplex.unitAction _)
    (alexanderWhitney X Y T S') (SSet.chainComplexMap (toSSet.map (fst X Y)) R)
    (alexanderWhitney X Y S S') (alexanderWhitney X Y S S')
    (alexanderWhitneyDiagonal_comp_tensorHom_fst_alexanderWhitney X Y S' u).symm
    (HomologicalComplex.unitAction_naturality _) p m N h' α
  rw [singularCap_def, singularCap_def, SSet.chainComplexPairing_leftUnitor_hom,
    SSet.chainComplexPairing_leftUnitor_hom]
  -- Singular homology is the homology of the singular chain complex, and `singularCohomologyMap` is
  -- the map of homology in `hnat`, only after unfolding `singularHomologyFunctor` and
  -- `TopCat.singularCohomologyMap`. So `rw` does not find `hnat` or `Category.assoc` here, and the
  -- composites are rewritten and reassociated as terms.
  refine (cancel_mono (homologyMap (alexanderWhitney X Y S S') m)).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hnat).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _)
    (singularHomologyCross_comp_homologyMap_alexanderWhitney X Y T S' n s N hN)).trans ?_
  refine (_root_.ChainComplex.homologyCross_comp_cap_associator _ _ p q n s m N h hN hm h'
    α).trans ?_
  exact (congrArg (_ ≫ ·)
    (singularHomologyCross_comp_homologyMap_alexanderWhitney X Y S S' q s m hm)).symm.trans
      (Category.assoc _ _ _).symm

end Homology

section ModuleCat

variable (k : Type w) [CommRing k]

/-- The cap product with coefficients `k ⊗ k`, along the coefficient diagonal
`k ⊗ k ⟶ k ⊗ (k ⊗ k)` of the first factor, agrees with the cap product with coefficients `k` under
the identification `k ⊗ k ≅ k`. -/
private theorem singularCap_leftUnitor_comp_map_leftUnitor (Z : TopCat.{w}) {p m N : ℕ}
    (h' : p + m = N) (β : Z.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p) :
    Z.singularCap k (((λ_ (𝟙_ (ModuleCat.{w} k))).inv ▷ 𝟙_ (ModuleCat.{w} k)) ≫ (α_ _ _ _).hom)
        (λ_ (𝟙_ (ModuleCat.{w} k) ⊗ 𝟙_ (ModuleCat.{w} k))).hom p m N h' β ≫
        ((singularHomologyFunctor (ModuleCat.{w} k) m).map (λ_ (𝟙_ _)).hom).app Z =
      ((singularHomologyFunctor (ModuleCat.{w} k) N).map (λ_ (𝟙_ _)).hom).app Z ≫
        Z.singularCap k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ (𝟙_ (ModuleCat.{w} k))).hom p m N h'
          β := by
  have h₁ := singularCap_coefficient_naturality Z k (λ_ (𝟙_ (ModuleCat.{w} k))).inv
    (((λ_ (𝟙_ (ModuleCat.{w} k))).inv ▷ 𝟙_ (ModuleCat.{w} k)) ≫ (α_ _ _ _).hom)
    (λ_ (𝟙_ (ModuleCat.{w} k))).hom
    ((λ_ (𝟙_ (ModuleCat.{w} k) ⊗ 𝟙_ (ModuleCat.{w} k))).hom ≫ (λ_ (𝟙_ (ModuleCat.{w} k))).hom)
    (𝟙 _) (λ_ (𝟙_ (ModuleCat.{w} k))).hom (λ_ (𝟙_ (ModuleCat.{w} k))).hom (𝟙 _) (𝟙 _)
    (by
      rw [id_tensorHom, Category.assoc, triangle, ← comp_whiskerRight, ← unitors_equal]
      simp) (by simp) p m N h' β
  have h₂ := singularCap_coefficient_naturality Z k
    (((λ_ (𝟙_ (ModuleCat.{w} k))).inv ▷ 𝟙_ (ModuleCat.{w} k)) ≫ (α_ _ _ _).hom)
    (((λ_ (𝟙_ (ModuleCat.{w} k))).inv ▷ 𝟙_ (ModuleCat.{w} k)) ≫ (α_ _ _ _).hom)
    (λ_ (𝟙_ (ModuleCat.{w} k) ⊗ 𝟙_ (ModuleCat.{w} k))).hom
    ((λ_ (𝟙_ (ModuleCat.{w} k) ⊗ 𝟙_ (ModuleCat.{w} k))).hom ≫ (λ_ (𝟙_ (ModuleCat.{w} k))).hom)
    (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) (λ_ (𝟙_ (ModuleCat.{w} k))).hom (by simp) (by simp) p m N h' β
  rw [h₁] at h₂
  simpa using h₂.symm

/-- **Capping a cross product with a class of the first factor**, `(x × y) ⌢ pr₁^*α = (x ⌢ α) × y`,
with coefficients in a commutative ring. There is no sign. -/
theorem singularCapLinearMap_singularHomologyCrossBilinear_fst {A B : Type w}
    [TopologicalSpace A] [TopologicalSpace B]
    {p q n s m N : ℕ} (h : p + q = n) (hN : n + s = N) (hm : q + s = m) (h' : p + m = N)
    (x : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ (ModuleCat.{w} k))).obj (of A))
    (y : ((singularHomologyFunctor (ModuleCat.{w} k) s).obj (𝟙_ (ModuleCat.{w} k))).obj (of B))
    (α : (of A).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p) :
    (of (A × B)).singularCapLinearMap k h'
        (singularHomologyCrossBilinear k (of A) (of B) n s N hN x y)
        (TopCat.singularCohomologyMap (ofHom (ContinuousMap.fst : C(A × B, A))) p α) =
      singularHomologyCrossBilinear k (of A) (of B) q s m hm
        ((of A).singularCapLinearMap k h x α) y := by
  have hc := singularHomologyCross_comp_singularCap_fst (of A) (of B) (𝟙_ (ModuleCat.{w} k)) k
    (λ_ (𝟙_ (ModuleCat.{w} k))).inv p q n s m N h hN hm h' α =≫
      ((singularHomologyFunctor (ModuleCat.{w} k) m).map (λ_ (𝟙_ _)).hom).app (of A ⊗ of B)
  rw [Category.assoc, singularCap_leftUnitor_comp_map_leftUnitor, Category.assoc] at hc
  -- `of A ⊗ of B` is `of (A × B)` and `fst` is the first projection, by definition of the
  -- cartesian monoidal structure of `TopCat`, which rewriting does not see.
  refine (singularCapLinearMap_apply _ _ _ _ _).trans
    ((congrArg _ (singularHomologyCrossBilinear_apply _ _ _ _ _ _ _ _ _)).trans ?_)
  refine (ConcreteCategory.congr_hom hc (x ⊗ₜ[k] y)).trans ?_
  exact ((singularHomologyCrossBilinear_apply k (of A) (of B) q s m hm _ y).symm.trans
    (congrArg (fun t ↦ singularHomologyCrossBilinear k (of A) (of B) q s m hm t y)
      (singularCapLinearMap_apply _ _ _ _ _).symm) :)

end ModuleCat

end TopCat
