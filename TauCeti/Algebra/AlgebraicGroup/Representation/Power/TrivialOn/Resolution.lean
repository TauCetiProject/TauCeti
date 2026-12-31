/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Factor
public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.TrivialOn.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.TrivialAction
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Coalgebra.Comodule.Finite.EquivariantlyExact.TrivialAction

/-!
# Reduction of trivial actions to a tensor generator

Let `G` be an affine group over `R`, let `C` be a triangulated `R`-linear category, and let
`T : PowerRepAction R H Γ (C ⥤ C)` be a coherent action of the representations of the powers of `G`
on `C`. Let `A` be an object of `C`, and let `P` be the image in `Γ` of a group `K`. We assume that
`R` is a noetherian `𝔞`-adic ring with `𝔞` in the Jacobson radical, that the pro-order of `K` is
invertible in `R`, and that `K` acts continuously on the objects `T_V(A)`. We also assume that
`V ↦ T_V(A)` is equivariantly exact, that is, that it takes exact sequences of representations to
distinguished triangles with equivariant connecting morphisms.

`TauCeti.PowerRepAction.tensorPowRetractHull_le_isTrivialOn` reduces the triviality of the action
of `P^I` on `T_V(A)` to a representation `U` of `G` with one leg, if `V` is a direct summand of a
sum of tensor powers of the representations `U_i` of the factors of `G^I`. Representations need not
be completely reducible, and then there are too few such `V`. By exactness, the same holds for all
`V` in the thick tensor hull. For one leg it holds for all `V` with a left resolution by such
representations, if for a t-structure the values of `T` on the finite projective subrepresentations
of the terms are uniformly bounded above and `T_V(A)` has no nonzero morphisms to sufficiently
negative objects.

## Main results

* `TauCeti.PowerRepAction.isTrivialOn_repFactorProjective_iff`: for a representation of a factor of
  `G^I`, only the leg of this factor matters.
* `TauCeti.PowerRepAction.isLinearlySplitThick_isTrivialOn_mrange`: the representations `V` of `G^I`
  such that `P^I` acts trivially on `T_V(A)` form a thick class.
* `TauCeti.PowerRepAction.tensorThickHull_le_isTrivialOn_mrange`: the reduction to one leg for the
  thick tensor hull.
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

/-- Let `V` be a representation of `G`. Then `P^I` acts trivially on the value at the representation
`V` of the factor `i` of `G^I` exactly when `P` acts trivially on `T_V(A)`, for one leg. -/
theorem isTrivialOn_repFactorProjective_iff
    {V : (FGComoduleCat.isProjective.{u, u, u} R H).FullSubcategory} (i : I) :
    T.isTrivialOn P I A ((repFactorProjective R H i).obj V) ↔
      T.isTrivialOn P Unit A ((repFactorProjective R H ()).obj V) := by
  rw [← isTrivialOn_repPullbackProjective_iff (f := fun _ : Unit ↦ i)
    (Function.injective_of_subsingleton _)]
  exact ((T.isTrivialOn P I A).prop_iff_of_iso
    ((repFactorProjectiveCompPullback R H (fun _ : Unit ↦ i) ()).app V)).symm

section Continuous

variable [TopologicalSpace R] [IsNoetherianRing R] {𝔞 : Ideal R} {K : Type*} [Group K]
  [TopologicalSpace K] {φ : K →* Γ}

/-- Let `K` act continuously on `T_V(A)` through each leg, let `R` be a noetherian `𝔞`-adic ring
with `𝔞` in the Jacobson radical, and let the pro-order of `K` be invertible in `R`. Then each
element of `K` acts on `T_V(A)` through each leg with a finite order dividing an integer which is
invertible in the endomorphisms. -/
theorem exists_isUnit_ρ_pow_eq_one [DecidableEq I] (h𝔞 : IsAdic 𝔞) (h𝔞j : 𝔞 ≤ Ring.jacobson R)
    (hK : HasUnitProOrder R K) {V : PowerRep R H I}
    (hφ : ∀ i, FGContinuous R fun x ↦ ((T.actionAt I A).obj V).ρ (Pi.mulSingle i (φ x))) :
    ∀ g ∈ Set.range fun p : I × K ↦ (Pi.mulSingle p.1 (φ p.2) : I → Γ),
      ∃ n : ℕ, IsUnit (n : End ((T.actionAt I A).obj V).V) ∧
        ((T.actionAt I A).obj V).ρ g ^ n = 1 := by
  rintro _ ⟨⟨i, x⟩, rfl⟩
  obtain ⟨n, hn, hpow⟩ := (((T.actionAt I A).obj V).ρ.comp
    ((MonoidHom.mulSingle (fun _ : I ↦ Γ) i).comp φ)).exists_isUnit_pow_eq_one_of_fgContinuous
      h𝔞 h𝔞j hK (hφ i) x
  exact ⟨n, hn.natCast_of_algebra, hpow⟩

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **The representations with trivial action form a thick class.** Suppose that `V ↦ T_V(A)` is
equivariantly exact on the representations of `G^I`, and that `K` acts continuously on all `T_V(A)`
through each leg. Let `P` be the image of `K`. The representations `V` of `G^I` such that `P^I` acts
trivially on `T_V(A)` are closed under extensions, kernels, cokernels and retracts. -/
theorem isLinearlySplitThick_isTrivialOn_mrange [DecidableEq I] (h𝔞 : IsAdic 𝔞)
    (h𝔞j : 𝔞 ≤ Ring.jacobson R) (hK : HasUnitProOrder R K)
    (hT : IsEquivariantlyExact (T.actionAt I A))
    (hφ : ∀ V i, FGContinuous R fun x ↦ ((T.actionAt I A).obj V).ρ (Pi.mulSingle i (φ x))) :
    ((T.isTrivialOn (MonoidHom.mrange φ) I A).map
      (FGComoduleCat.isProjective R _).ι).IsLinearlySplitThick := by
  rw [isTrivialOn_mrange_eq]
  exact hT.isLinearlySplitThick_trivialOnSet fun V ↦ exists_isUnit_ρ_pow_eq_one h𝔞 h𝔞j hK (hφ V)

/-- **Reduction to one leg, for the thick tensor hull.** Under the hypotheses of
`isLinearlySplitThick_isTrivialOn_mrange`, let `U` be a representation of `G`, with one leg, such
that `P` acts trivially on `T_U(A)`. Let `V` be in the thick tensor hull of `⨁ i, U_i`, where `U_i`
is the representation `U` of the factor `i` of `G^I`. Then `P^I` acts trivially on `T_V(A)`. -/
theorem tensorThickHull_le_isTrivialOn_mrange [DecidableEq I] (h𝔞 : IsAdic 𝔞)
    (h𝔞j : 𝔞 ≤ Ring.jacobson R) (hK : HasUnitProOrder R K)
    (hT : IsEquivariantlyExact (T.actionAt I A))
    (hφ : ∀ V i, FGContinuous R fun x ↦ ((T.actionAt I A).obj V).ρ (Pi.mulSingle i (φ x)))
    {U : PowerRep R H Unit} (hU : T.isTrivialOn (MonoidHom.mrange φ) Unit A U) :
    tensorThickHull (⨁ fun i : I ↦ (repPullbackProjective R H fun _ : Unit ↦ i).obj U).obj ≤
      (T.isTrivialOn (MonoidHom.mrange φ) I A).map (FGComoduleCat.isProjective R _).ι :=
  have := isLinearlySplitThick_isTrivialOn_mrange h𝔞 h𝔞j hK hT hφ
  tensorThickHull_le_iff.mpr <| ObjectProperty.prop_map_obj _ (FGComoduleCat.isProjective R _).ι <|
    tensorPowRetractHull_le_isTrivialOn hU _ (tensorPowRetractHull_self _)

/-- **Reduction to a tensor generator.** Suppose that `V ↦ T_V(A)` is equivariantly exact on the
representations with one leg, and that `K` acts continuously on all these `T_V(A)`. Let `P` be the
image of `K`, and let `U` be a representation of `G` such that `P` acts trivially on `T_U(A)`. Let
`V` be a representation of `G` with a left resolution `X` whose terms are in the thick tensor hull
of `U`. Suppose that, for a t-structure on `C`,

* the objects `T_Z(A)` are in degrees at most `a`, for all finite projective subrepresentations `Z`
  of the terms of `X`, and
* there are no nonzero morphisms from `T_V(A)` to objects in degrees at most `b`.

Then `P` acts trivially on `T_V(A)`. More generally, `P^I` acts trivially on the value at the
representation `V` of each factor of `G^I`. -/
theorem isTrivialOn_mrange_repFactorProjective_of_isLeftResolution (h𝔞 : IsAdic 𝔞)
    (h𝔞j : 𝔞 ≤ Ring.jacobson R) (hK : HasUnitProOrder R K)
    (hT : IsEquivariantlyExact (T.actionAt Unit A))
    (hφ : ∀ V : PowerRep R H Unit,
      FGContinuous R fun x ↦ ((T.actionAt Unit A).obj V).ρ (Pi.mulSingle () (φ x)))
    {U V : (FGComoduleCat.isProjective.{u, u, u} R H).FullSubcategory}
    (hU : T.isTrivialOn (MonoidHom.mrange φ) Unit A ((repFactorProjective R H ()).obj U))
    {X : ChainComplex (FGComoduleCat.{u, u, u} R H) ℕ} {ε : X.X 0 ⟶ V.obj}
    (hε : IsLeftResolution ε) (hX : ∀ n, tensorThickHull U.obj (X.X n))
    (t : Triangulated.TStructure C) (a b : ℤ)
    (ha : ∀ (n : ℕ) (Z : (FGComoduleCat.isProjective.{u, u, u} R H).FullSubcategory)
      (i : Z.obj ⟶ X.X n), Function.Injective i →
        t.IsLE ((T.actionAt Unit A).obj ((repFactorProjective R H ()).obj Z)).V a)
    (hb : ∀ Y, t.IsLE Y b →
      ∀ f : ((T.actionAt Unit A).obj ((repFactorProjective R H ()).obj V)).V ⟶ Y, f = 0) (i : I) :
    T.isTrivialOn (MonoidHom.mrange φ) I A ((repFactorProjective R H i).obj V) := by
  rw [isTrivialOn_repFactorProjective_iff]
  have hF : IsEquivariantlyExact (repFactorProjective R H () ⋙ T.actionAt Unit A) :=
    hT.corestrict _
  have hfin (V : (FGComoduleCat.isProjective.{u, u, u} R H).FullSubcategory) :=
    exists_isUnit_ρ_pow_eq_one h𝔞 h𝔞j hK fun _ ↦ hφ ((repFactorProjective R H ()).obj V)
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
  have h := hF.trivialOnSet_of_isLeftResolution_of_isLE hε (fun n ↦ hQ ▸ hUQ _ (hX n)) (hfin V) t
    a b ha hb
  rwa [isTrivialOn_mrange_eq]

end Continuous

end TauCeti.PowerRepAction
