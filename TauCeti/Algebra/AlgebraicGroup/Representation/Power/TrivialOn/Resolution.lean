/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.TrivialOn.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.TrivialAction
import TauCeti.Algebra.Coalgebra.Comodule.Finite.EquivariantlyExact.TrivialAction
import TauCeti.CategoryTheory.ObjectProperty.Map

/-!
# Reduction of trivial actions to a tensor generator

Let `G` be an affine group over `R`, let `C` be a triangulated `R`-linear category, and let
`T : PowerRepAction R H Γ (C ⥤ C)` be a coherent action of the representations of the powers of `G`
on `C`. Let `A` be an object of `C`, and let `P` be the image in `Γ` of a group `K`. We assume that
`R` is a noetherian `𝔞`-adic ring with `𝔞` in the Jacobson radical, that the pro-order of `K` is
invertible in `R`, and that `K` acts FG-continuously on the objects `T_V(A)` through each leg: for
each leg, the map from `K` to the `R`-module of endomorphisms of `T_V(A)` is FG-continuous
(`TauCeti.FGContinuous`). We also assume that `V ↦ T_V(A)` is equivariantly exact, that is, that it
takes exact sequences of representations to distinguished triangles with equivariant connecting
morphisms.

`TauCeti.PowerRepAction.tensorPowRetractHull_le_isTrivialOn` reduces the triviality of the action
of `P^I` on `T_V(A)` to a representation `U` of `G` with one leg, if `V` is a direct summand of a
sum of tensor powers of the representations `U_i` of the factors of `G^I`. Representations need not
be completely reducible, and then these `V` may not be all representations. By exactness, the same
holds for all `V` in the thick tensor hull, and for all `V` with a left resolution by such
representations, if for a t-structure the values of `T` on the syzygies are uniformly bounded above
and `T_V(A)` has no nonzero morphisms to sufficiently negative objects.

## Main results

* `TauCeti.PowerRepAction.isLinearlySplitThick_isTrivialOn_mrange`: the representations `V` of `G^I`
  such that `P^I` acts trivially on `T_V(A)` form a thick class.
* `TauCeti.PowerRepAction.tensorThickHull_le_isTrivialOn_mrange`: the reduction to one leg for the
  thick tensor hull.
* `TauCeti.PowerRepAction.isTrivialOn_mrange_of_isLeftResolution`: these representations are closed
  under left resolutions with bounded values.
* `TauCeti.PowerRepAction.isTrivialOn_mrange_repFactorProjective_of_isLeftResolution`: the reduction
  for representations of `G` with a left resolution by representations in the thick tensor hull.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition IX.5.1 and its proof](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory Limits MonoidalCategory CommHopfAlgCat Pretriangulated TauCeti.FGComoduleCat

universe u v w x

attribute [local instance] endofunctorMonoidalCategory

namespace TauCeti.PowerRepAction

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} {Γ : Type v} [Monoid Γ]
  {C : Type w} [Category.{x} C] [Preadditive C] [Linear R C]
  {T : PowerRepAction R H Γ (C ⥤ C)} {P : Submonoid Γ} {I : Type} [Finite I] {A : C}

section Continuous

variable [TopologicalSpace R] [IsNoetherianRing R] {𝔞 : Ideal R} {K : Type*} [Group K]
  [TopologicalSpace K] {φ : K →* Γ}

omit [Finite I] in
/-- Let `K` act FG-continuously on `M` through each leg. Then the elements of `K`, for all legs, act
on `M` with finite orders which are invertible in the endomorphisms. -/
private theorem exists_isUnit_ρ_mulSingle_pow_eq_one [DecidableEq I] (h𝔞 : IsAdic 𝔞)
    (h𝔞j : 𝔞 ≤ Ring.jacobson R) (hK : HasUnitProOrder R K) {M : Action C (I → Γ)}
    (hφ : ∀ i, FGContinuous R fun x ↦ M.ρ (Pi.mulSingle i (φ x))) :
    ∀ g ∈ Set.range fun p : I × K ↦ (Pi.mulSingle p.1 (φ p.2) : I → Γ),
      ∃ n : ℕ, IsUnit (n : End M.V) ∧ M.ρ g ^ n = 1 := by
  rintro _ ⟨⟨i, x⟩, rfl⟩
  -- `MonoidHom.mulSingle` takes `φ x` to `Pi.mulSingle i (φ x)`, by definition.
  exact Action.exists_isUnit_ρ_pow_eq_one
    (φ := (MonoidHom.mulSingle (fun _ : I ↦ Γ) i).comp φ) h𝔞 h𝔞j hK (hφ i) x

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **The representations with trivial action form a thick class.** Let `R` be a noetherian
`𝔞`-adic ring with `𝔞` in the Jacobson radical, and let `K` be a group whose pro-order is invertible
in `R`. Suppose that `V ↦ T_V(A)` is equivariantly exact on the representations of `G^I`, and that
`K` acts FG-continuously on all `T_V(A)` through each leg. Let `P` be the image of `K`. The class of
the representations `V` of `G^I` such that `P^I` acts trivially on `T_V(A)` is closed under
retracts, and contains all three terms of a linearly split exact sequence as soon as it contains two
of them. -/
theorem isLinearlySplitThick_isTrivialOn_mrange [DecidableEq I] (h𝔞 : IsAdic 𝔞)
    (h𝔞j : 𝔞 ≤ Ring.jacobson R) (hK : HasUnitProOrder R K)
    (hT : (T.actionAt I A).IsEquivariantlyExact)
    (hφ : ∀ V i, FGContinuous R fun x ↦ ((T.actionAt I A).obj V).ρ (Pi.mulSingle i (φ x))) :
    ((T.isTrivialOn (MonoidHom.mrange φ) I A).map
      (FGComoduleCat.isProjective R _).ι).IsLinearlySplitThick := by
  rw [isTrivialOn_mrange_eq]
  exact hT.isLinearlySplitThick_trivialOnSet fun V ↦
    exists_isUnit_ρ_mulSingle_pow_eq_one h𝔞 h𝔞j hK (hφ V)

/-- **Reduction to one leg, for the thick tensor hull.** Under the hypotheses of
`isLinearlySplitThick_isTrivialOn_mrange`, let `U` be a representation of `G`, with one leg, such
that `P` acts trivially on `T_U(A)`. Let `V` be in the thick tensor hull of `⨁ i, U_i`, where `U_i`
is the representation `U` of the factor `i` of `G^I`. Then `P^I` acts trivially on `T_V(A)`. -/
theorem tensorThickHull_le_isTrivialOn_mrange [DecidableEq I] (h𝔞 : IsAdic 𝔞)
    (h𝔞j : 𝔞 ≤ Ring.jacobson R) (hK : HasUnitProOrder R K)
    (hT : (T.actionAt I A).IsEquivariantlyExact)
    (hφ : ∀ V i, FGContinuous R fun x ↦ ((T.actionAt I A).obj V).ρ (Pi.mulSingle i (φ x)))
    {U : PowerRep R H Unit} (hU : T.isTrivialOn (MonoidHom.mrange φ) Unit A U) :
    tensorThickHull (⨁ fun i : I ↦ (repPullbackProjective R H fun _ : Unit ↦ i).obj U).obj ≤
      (T.isTrivialOn (MonoidHom.mrange φ) I A).map (FGComoduleCat.isProjective R _).ι :=
  have := isLinearlySplitThick_isTrivialOn_mrange h𝔞 h𝔞j hK hT hφ
  tensorThickHull_le_iff.mpr <| ObjectProperty.prop_map_obj _ (FGComoduleCat.isProjective R _).ι <|
    tensorPowRetractHull_le_isTrivialOn hU _ (tensorPowRetractHull_self _)

/-- **The representations with trivial action are closed under resolutions.** Let `R` be a
noetherian `𝔞`-adic ring with `𝔞` in the Jacobson radical, and let `K` be a group whose pro-order is
invertible in `R`. Suppose that `V ↦ T_V(A)` is equivariantly exact on the representations of `G^I`.
Let `P` be the image of `K`, and let `V` be a representation of `G^I` such that `K` acts
FG-continuously on `T_V(A)` through each leg. Let `X` be a left resolution of `V` by finite
projective representations, such that `P^I` acts trivially on the values of `T` at its terms.
Suppose that, for a t-structure on `C`,

* the objects `T_Z(A)` are in degrees at most `a`, for all syzygies `Z` of `X`, that is, for the
  factorizations of `X_{n + 1} ⟶ X_n` as a surjection onto a finite projective representation `Z`
  followed by an injection, and
* there are no nonzero morphisms from `T_V(A)` to objects in degrees at most `b`.

Then `P^I` acts trivially on `T_V(A)`. If `K` acts FG-continuously on `T_W(A)` through each leg for
all representations `W` of `G^I`, then by `tensorThickHull_le_isTrivialOn_mrange` the condition on
the terms of `X` holds if they are in the thick tensor hull of `⨁ i, U_i` for a representation `U`
of `G` such that `P` acts trivially on `T_U(A)`. -/
theorem isTrivialOn_mrange_of_isLeftResolution [DecidableEq I] (h𝔞 : IsAdic 𝔞)
    (h𝔞j : 𝔞 ≤ Ring.jacobson R) (hK : HasUnitProOrder R K)
    (hT : (T.actionAt I A).IsEquivariantlyExact) {V : PowerRep R H I}
    (hφ : ∀ i, FGContinuous R fun x ↦ ((T.actionAt I A).obj V).ρ (Pi.mulSingle i (φ x)))
    {X : ChainComplex (FGComoduleCat R _) ℕ} {ε : X.X 0 ⟶ V.obj} (hε : IsLeftResolution ε)
    (hX : ∀ n, (T.isTrivialOn (MonoidHom.mrange φ) I A).map (FGComoduleCat.isProjective R _).ι
      (X.X n))
    (t : Triangulated.TStructure C) (a b : ℤ)
    (ha : ∀ (n : ℕ) (Z : PowerRep R H I) (p : X.X (n + 1) ⟶ Z.obj) (i : Z.obj ⟶ X.X n),
      Function.Surjective p → Function.Injective i → p ≫ i = X.d (n + 1) n →
        t.IsLE ((T.actionAt I A).obj Z).V a)
    (hb : ∀ Y, t.IsLE Y b → ∀ f : ((T.actionAt I A).obj V).V ⟶ Y, f = 0) :
    T.isTrivialOn (MonoidHom.mrange φ) I A V := by
  rw [isTrivialOn_mrange_eq] at hX ⊢
  choose hXp hXt using fun n ↦ ObjectProperty.prop_map_ι_iff.mp (hX n)
  exact hT.trivialOnSet_of_isLeftResolution_of_isLE hε hXp hXt
    (exists_isUnit_ρ_mulSingle_pow_eq_one h𝔞 h𝔞j hK hφ) t a b ha hb

/-- **Reduction to a tensor generator.** Let `R` be a noetherian `𝔞`-adic ring with `𝔞` in the
Jacobson radical, and let `K` be a group whose pro-order is invertible in `R`. Suppose that
`V ↦ T_V(A)` is equivariantly exact on the representations with one leg, and that `K` acts
FG-continuously on all these `T_V(A)`. Let `P` be the image of `K`, and let `U` be a representation
of `G` such that `P` acts trivially on `T_U(A)`. Let `V` be a representation of `G` with a left
resolution `X` whose terms are in the thick tensor hull of `U`. Suppose that, for a t-structure on
`C`,

* the objects `T_Z(A)` are in degrees at most `a`, for all syzygies `Z` of `X`, that is, for the
  factorizations of `X_{n + 1} ⟶ X_n` as a surjection onto a finite projective representation `Z`
  followed by an injection, and
* there are no nonzero morphisms from `T_V(A)` to objects in degrees at most `b`.

Then `P` acts trivially on `T_V(A)`. More generally, `P^I` acts trivially on the value at the
representation `V` of each factor of `G^I`. -/
theorem isTrivialOn_mrange_repFactorProjective_of_isLeftResolution (h𝔞 : IsAdic 𝔞)
    (h𝔞j : 𝔞 ≤ Ring.jacobson R) (hK : HasUnitProOrder R K)
    (hT : (T.actionAt Unit A).IsEquivariantlyExact)
    (hφ : ∀ V : PowerRep R H Unit,
      FGContinuous R fun x ↦ ((T.actionAt Unit A).obj V).ρ (Pi.mulSingle () (φ x)))
    {U V : (FGComoduleCat.isProjective.{u, u, u} R H).FullSubcategory}
    (hU : T.isTrivialOn (MonoidHom.mrange φ) Unit A ((repFactorProjective R H ()).obj U))
    {X : ChainComplex (FGComoduleCat.{u, u, u} R H) ℕ} {ε : X.X 0 ⟶ V.obj}
    (hε : IsLeftResolution ε) (hX : ∀ n, tensorThickHull U.obj (X.X n))
    (t : Triangulated.TStructure C) (a b : ℤ)
    (ha : ∀ (n : ℕ) (Z : (FGComoduleCat.isProjective.{u, u, u} R H).FullSubcategory)
      (p : X.X (n + 1) ⟶ Z.obj) (i : Z.obj ⟶ X.X n), Function.Surjective p →
        Function.Injective i → p ≫ i = X.d (n + 1) n →
          t.IsLE ((T.actionAt Unit A).obj ((repFactorProjective R H ()).obj Z)).V a)
    (hb : ∀ Y, t.IsLE Y b →
      ∀ f : ((T.actionAt Unit A).obj ((repFactorProjective R H ()).obj V)).V ⟶ Y, f = 0) (i : I) :
    T.isTrivialOn (MonoidHom.mrange φ) I A ((repFactorProjective R H i).obj V) := by
  rw [isTrivialOn_repFactorProjective_iff]
  have hF : (repFactorProjective R H () ⋙ T.actionAt Unit A).IsEquivariantlyExact :=
    -- `repFactorProjective` is corestriction along `includeFactor`, by definition.
    hT.corestrict (includeFactor R (fun _ : Unit ↦ H) ()).hom.toCoalgHom
  have hfin (V : (FGComoduleCat.isProjective.{u, u, u} R H).FullSubcategory) :=
    exists_isUnit_ρ_mulSingle_pow_eq_one h𝔞 h𝔞j hK fun _ ↦ hφ ((repFactorProjective R H ()).obj V)
  let Q := (T.isTrivialOn (MonoidHom.mrange φ) Unit A).inverseImage (repFactorProjective R H ())
  have hQ : Q = (Action.trivialOnSet C (Set.range fun p : Unit × K ↦
      Pi.mulSingle p.1 (φ p.2))).inverseImage (repFactorProjective R H () ⋙ T.actionAt Unit A) := by
    simp only [Q, isTrivialOn_mrange_eq]
    -- An inverse image under a composite is a successive inverse image, by definition.
    rfl
  have : (Q.map (FGComoduleCat.isProjective R _).ι).IsLinearlySplitThick := by
    rw [hQ]
    exact hF.isLinearlySplitThick_trivialOnSet hfin
  have hUQ : tensorThickHull U.obj ≤ Q.map (FGComoduleCat.isProjective R _).ι :=
    tensorThickHull_le_iff.mpr (Q.prop_map_obj (FGComoduleCat.isProjective R _).ι hU)
  choose hXp hXt using fun n ↦ ObjectProperty.prop_map_ι_iff.mp (hQ ▸ hUQ _ (hX n))
  have h := hF.trivialOnSet_of_isLeftResolution_of_isLE hε hXp hXt (hfin V) t a b ha hb
  rw [isTrivialOn_mrange_eq, ObjectProperty.prop_inverseImage_iff]
  -- `h` is about the value of the composite functor in `hF`, see `Functor.comp_obj`.
  exact h

end Continuous

end TauCeti.PowerRepAction
