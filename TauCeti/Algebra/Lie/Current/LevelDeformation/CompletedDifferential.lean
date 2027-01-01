/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.LevelDeformation.OuterDerivation
public import TauCeti.Algebra.Lie.Derivation.DividedCommutator.LieRinehart
import TauCeti.Algebra.Lie.Current.LevelDeformation.ProductDefect
import TauCeti.Algebra.Lie.Current.LevelDeformation.Section

/-!
# Outer derivations attached to continuous differentials of the center of `Û`

Let `Û` be the completed enveloping algebra, at the central value `a`, of the residue central
extension of an invariant symmetric form on a Lie algebra over a field, and let `χ` be a continuous
homomorphism from the coordinate algebra of the `ι`-tuples of Laurent series to the center of `Û`,
which we call a chart of the center (it need not be injective or surjective). The deformation of `Û`
in the level defines a Poisson bracket on the center. If `χ` carries a jointly continuous Poisson
bracket `ρ` on the coordinate algebra to it, then

`θ (∑ f_(i,j) dq_(i,j)) = ∑ χ (f_(i,j)) [δ_(x (i,j))]`,

for lifts `x (i,j)` of `χ q_(i,j)` to the deformation which tend to zero as `j → -∞`, uniformly in
`i`, is a morphism of Lie–Rinehart algebras from the continuous differentials of the coordinate
algebra to the continuous outer derivations of `Û`
(`TauCeti.CurrentAlgebra.completedCotangentToOuterDerivation`). The ordered PBW section provides
such lifts, and `θ` does not depend on them. On the differentials of the coordinate algebra which
are finite sums it is given by the morphism
`TauCeti.CurrentAlgebra.centerCotangentToOuterDerivation` on the algebraic differentials of the
center.

The case of interest is the critical level, but the statements do not need a condition on `a`.

## Main definitions

* `TauCeti.CurrentAlgebra.completedCotangentToOuterDerivation`: the morphism `θ`.
* `TauCeti.CurrentAlgebra.completedLevelDividedDerivation`: the representative
  `∑ χ (f_(i,j)) * δ_(x (i,j))` of `θ (∑ f_(i,j) dq_(i,j))`, for a choice of the lifts.
* `TauCeti.CurrentAlgebra.centerChartPoissonBracket`: for an isomorphism of topological algebras
  from the coordinate algebra to the center, the bracket of the center read on the coordinate
  algebra. It is jointly continuous, so that `θ` is defined for every such isomorphism.

## Main results

* `TauCeti.CurrentAlgebra.completedCotangentToOuterDerivation_ofCompletedDifferential`: `θ` is
  computed by every family of lifts which tends to zero.
* `TauCeti.CurrentAlgebra.completedCotangentToOuterDerivation_completedD`,
  `TauCeti.CurrentAlgebra.completedCotangentToOuterDerivation_toCompleted`: the values of `θ` at
  `df` and at finite sums `∑ f dg`.
* `TauCeti.CurrentAlgebra.continuous_completedCotangentToOuterDerivation`: `θ` is continuous.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §7.4.
-/

public section

noncomputable section

open Filter LieAlgebra TauCeti.LaurentCoordinateAlgebra Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

variable {ι K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a

variable
  {χ : LaurentCoordinateAlgebra ι K →ₐ[K] Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a)}

/-- The images of the coordinates in the center have lifts to the deformation which tend to zero as
`j → -∞`, uniformly in `i`. -/
theorem exists_tendsto_lift_coord (hχ : Continuous χ) :
    ∃ x : ι × ℤ → (Subalgebra.center K Û).comap (levelSpecialization Φ hΦ hΦs a),
      Tendsto x (comap Prod.snd atBot) (𝓝 0) ∧
        ∀ p, levelSpecialization Φ hΦ hΦs a (x p) = χ (coord p.1 p.2) := by
  classical
  let := linearOrderOfSTO (WellOrderingRel (α := Module.Basis.ofVectorSpaceIndex K L))
  let s := levelSection Φ hΦ hΦs a (Module.Basis.ofVectorSpace K L)
  have hs (z : Û) : levelSpecialization Φ hΦ hΦs a (s z) = z := levelSpecialization_levelSection z
  refine ⟨fun p ↦ ⟨s (χ (coord p.1 p.2)), (Subalgebra.mem_comap _ _ _).2 ?_⟩, ?_, fun p ↦ hs _⟩
  · rw [hs]
    exact (χ _).property
  · refine tendsto_subtype_rng.2 ?_
    have h : Continuous fun f ↦ s (χ f) := s.continuous.comp (continuous_subtypeVal.comp hχ)
    exact (h.tendsto' 0 0 (by simp)).comp tendsto_coord

variable {ρ : PoissonBracket K (LaurentCoordinateAlgebra ι K)}
  (hχ : Continuous χ)
  (hρ : Continuous fun y : LaurentCoordinateAlgebra ι K × LaurentCoordinateAlgebra ι K ↦
    ρ y.1 y.2)
  (hχρ : PoissonBracket.IsPoissonHom ρ (completedCenterPoissonBracket Φ hΦ hΦs a) χ)

/-- **The morphism `θ` on continuous differentials, for the completed enveloping algebra**: let `χ`
be a continuous homomorphism from the coordinate algebra of tuples of Laurent series to the center
of `Û`, which carries the Poisson bracket `ρ` to the bracket defined by the deformation in the
level. Then `θ` sends `∑ f_(i,j) dq_(i,j)` to the class of the derivation
`∑ χ (f_(i,j)) * δ_(x (i,j))`, for lifts `x (i,j)` of `χ q_(i,j)` which tend to zero as `j → -∞`,
uniformly in `i`. It is a morphism of Lie–Rinehart algebras. -/
def completedCotangentToOuterDerivation :
    LieRinehartAlgebra.Hom χ (ρ.CompletedCotangent hρ) (ContinuousOuterDerivation K Û) :=
  (levelSpecialization Φ hΦ hΦs a).completedDifferentialToOuterDerivationHom
    (levelParameter Φ hΦ hΦs a) (levelParameter_mem_center Φ hΦ hΦs a)
    (isLeftRegular_levelParameter Φ hΦ hΦs a)
    (exists_levelParameter_mul_eq_of_levelSpecialization_eq_zero Φ hΦ hΦs a)
    (isOpenQuotientMap_levelSpecialization Φ hΦ hΦs a) (isInducing_levelParameter_mul Φ hΦ hΦs a)
    χ hχ (exists_tendsto_lift_coord hχ).choose_spec.1 (exists_tendsto_lift_coord hχ).choose_spec.2
    hρ hχρ

/-- **The morphism `θ` is computed by every family of lifts** `x (i,j)` of `χ q_(i,j)` to the
deformation which tends to zero as `j → -∞`, uniformly in `i`. -/
theorem completedCotangentToOuterDerivation_ofCompletedDifferential
    {x : ι × ℤ → (Subalgebra.center K Û).comap (levelSpecialization Φ hΦ hΦs a)}
    (hx : Tendsto x (comap Prod.snd atBot) (𝓝 0))
    (hxχ : ∀ p, levelSpecialization Φ hΦ hΦs a (x p) = χ (coord p.1 p.2))
    (ξ : CompletedDifferential ι K) :
    completedCotangentToOuterDerivation hχ hρ hχρ (ρ.ofCompletedDifferential hρ ξ) =
      (levelSpecialization Φ hΦ hΦs a).completedDifferentialToOuterDerivation
        (levelParameter Φ hΦ hΦs a) (levelParameter_mem_center Φ hΦ hΦs a)
        (isLeftRegular_levelParameter Φ hΦ hΦs a)
        (exists_levelParameter_mul_eq_of_levelSpecialization_eq_zero Φ hΦ hΦs a)
        (isOpenQuotientMap_levelSpecialization Φ hΦ hΦs a)
        (isInducing_levelParameter_mul Φ hΦ hΦs a) χ hχ hx ξ := by
  rw [completedCotangentToOuterDerivation,
    AlgHom.completedDifferentialToOuterDerivationHom_ofCompletedDifferential]
  exact LinearMap.congr_fun (AlgHom.completedDifferentialToOuterDerivation_eq _ _ _ _ _ _ _ _ _ _ hx
    fun p ↦ ((exists_tendsto_lift_coord hχ).choose_spec.2 p).trans (hxχ p).symm) ξ

/-- **The derivation of `Û` attached to a continuous differential** by lifts `x (i,j)` of
`χ q_(i,j)` to the deformation which tend to zero as `j → -∞`, uniformly in `i`: it sends
`∑ f_(i,j) dq_(i,j)` to `∑ χ (f_(i,j)) * δ_(x (i,j))`, for the divided commutators `δ_x` of
`TauCeti.CurrentAlgebra.levelDividedDerivation`. It is an instance of
`AlgHom.completedDifferentialToDerivation`, whose general lemmas apply. -/
abbrev completedLevelDividedDerivation
    {x : ι × ℤ → (Subalgebra.center K Û).comap (levelSpecialization Φ hΦ hΦs a)}
    (hx : Tendsto x (comap Prod.snd atBot) (𝓝 0)) :
    CompletedDifferential ι K →ₛₗ[(χ : LaurentCoordinateAlgebra ι K →+* Subalgebra.center K Û)]
      continuousDerivationLieAlgebra K Û :=
  (levelSpecialization Φ hΦ hΦs a).completedDifferentialToDerivation
    (levelParameter Φ hΦ hΦs a) (levelParameter_mem_center Φ hΦ hΦs a)
    (isLeftRegular_levelParameter Φ hΦ hΦs a)
    (exists_levelParameter_mul_eq_of_levelSpecialization_eq_zero Φ hΦ hΦs a)
    (isOpenQuotientMap_levelSpecialization Φ hΦ hΦs a) (isInducing_levelParameter_mul Φ hΦ hΦs a)
    χ hχ hx

/-- The value of `θ` at a continuous differential is the class of the derivation attached to it by
any family of lifts which tends to zero. -/
theorem completedCotangentToOuterDerivation_eq_mkQ
    {x : ι × ℤ → (Subalgebra.center K Û).comap (levelSpecialization Φ hΦ hΦs a)}
    (hx : Tendsto x (comap Prod.snd atBot) (𝓝 0))
    (hxχ : ∀ p, levelSpecialization Φ hΦ hΦs a (x p) = χ (coord p.1 p.2))
    (α : ρ.CompletedCotangent hρ) :
    completedCotangentToOuterDerivation hχ hρ hχρ α =
      LieIdeal.mkQ _ (completedLevelDividedDerivation hχ hx
        ((ρ.ofCompletedDifferential hρ).symm α)) := by
  rw [← AlgHom.completedDifferentialToOuterDerivation_apply,
    ← completedCotangentToOuterDerivation_ofCompletedDifferential hχ hρ hχρ hx hxχ,
    ContinuousLinearEquiv.apply_symm_apply]

/-- On finite sums `∑ f dg` the morphism `θ` on continuous differentials is the morphism `θ` on the
algebraic differentials of the center, composed with the map of differentials along `χ`. -/
theorem completedCotangentToOuterDerivation_toCompleted (α : ρ.Cotangent) :
    completedCotangentToOuterDerivation hχ hρ hχρ (PoissonBracket.Cotangent.toCompleted ρ hρ α) =
      centerCotangentToOuterDerivation Φ hΦ hΦs a (hχρ.cotangentMap α) :=
  AlgHom.completedDifferentialToOuterDerivationHom_toCompleted ..

/-- The value of `θ` at `df` is its value on the algebraic differential of the central
element `χ f`. -/
@[simp]
theorem completedCotangentToOuterDerivation_completedD (f : LaurentCoordinateAlgebra ι K) :
    completedCotangentToOuterDerivation hχ hρ hχρ (ρ.completedD hρ f) =
      centerCotangentToOuterDerivation Φ hΦ hΦs a
        ((completedCenterPoissonBracket Φ hΦ hΦs a).d (χ f)) := by
  rw [← PoissonBracket.Cotangent.toCompleted_d, completedCotangentToOuterDerivation_toCompleted,
    PoissonBracket.IsPoissonHom.cotangentMap_d]

/-- The morphism `θ` on continuous differentials is continuous. -/
theorem continuous_completedCotangentToOuterDerivation :
    Continuous (completedCotangentToOuterDerivation hχ hρ hχρ) :=
  AlgHom.continuous_completedDifferentialToOuterDerivationHom ..

/-! ### Isomorphisms of the center with a coordinate algebra -/

section CenterChart

variable (e : LaurentCoordinateAlgebra ι K ≃A[K]
  Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a))

/-- **The Poisson bracket in coordinates on the center.** For an isomorphism `e` of topological
algebras from the coordinate algebra of the `ι`-tuples of Laurent series to the center of `Û`, this
is the bracket of the center, defined by the deformation in the level, read on the coordinate
algebra: `{f, g} = e⁻¹ {e f, e g}`. -/
def centerChartPoissonBracket : PoissonBracket K (LaurentCoordinateAlgebra ι K) :=
  PoissonBracket.congr e.toAlgEquiv.symm (completedCenterPoissonBracket Φ hΦ hΦs a)

/-- The values of the bracket in coordinates. -/
@[simp]
theorem centerChartPoissonBracket_apply (f g : LaurentCoordinateAlgebra ι K) :
    centerChartPoissonBracket e f g = e.symm (completedCenterBracket Φ hΦ hΦs a (e f) (e g)) := by
  rw [centerChartPoissonBracket, PoissonBracket.congr_apply, AlgHom.centerPoissonBracket_apply,
    AlgEquiv.symm_symm, ← ContinuousAlgEquiv.symm_toAlgEquiv, ContinuousAlgEquiv.coe_toAlgEquiv,
    ContinuousAlgEquiv.coe_toAlgEquiv]

/-- The isomorphism `e` is a Poisson homomorphism to the center. -/
theorem isPoissonHom_centerChartPoissonBracket :
    PoissonBracket.IsPoissonHom (centerChartPoissonBracket e)
      (completedCenterPoissonBracket Φ hΦ hΦs a) e.toAlgEquiv.toAlgHom := by
  simpa only [centerChartPoissonBracket, AlgEquiv.symm_symm] using
    (PoissonBracket.isPoissonHom_congr e.toAlgEquiv.symm _).symm

/-- The bracket in coordinates is jointly continuous. -/
theorem continuous_centerChartPoissonBracket :
    Continuous fun y : LaurentCoordinateAlgebra ι K × LaurentCoordinateAlgebra ι K ↦
      centerChartPoissonBracket e y.1 y.2 := by
  simp only [centerChartPoissonBracket_apply]
  exact e.symm.continuous.comp ((continuous_completedCenterBracket Φ hΦ hΦs a).comp
    (e.continuous.prodMap e.continuous))

end CenterChart

end TauCeti.CurrentAlgebra
