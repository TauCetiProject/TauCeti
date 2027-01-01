/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.LevelDeformation.OuterDerivation
public import TauCeti.Algebra.Lie.Derivation.DividedCommutator.LieRinehart

/-!
# Outer derivations attached to continuous differentials of the center of `Û`

Let `Û` be the completed enveloping algebra, at the central value `a`, of the residue central
extension of an invariant symmetric form on a Lie algebra `L` over a commutative ring `R`. Suppose
that `L` and the modules of currents of order at least `n` are free, for instance that `R` is a
field. Let `χ` be a continuous homomorphism from the coordinate algebra of the `ι`-tuples of Laurent
series to the center of `Û`, which we call a chart of the center (it need not be injective or
surjective). The deformation of `Û` in the level defines a Poisson bracket on the center. If `χ`
carries a jointly continuous Poisson bracket `ρ` on the coordinate algebra to it, then

`θ (∑ f_(i,j) dq_(i,j)) = ∑ χ (f_(i,j)) [δ_(x (i,j))]`,

for lifts `x (i,j)` of `χ q_(i,j)` to the deformation which tend to zero as `j → -∞`, uniformly in
`i`, is a morphism of Lie–Rinehart algebras from the continuous differentials of the coordinate
algebra to the continuous outer derivations of `Û`
(`TauCeti.CurrentAlgebra.completedCotangentToOuterDerivation`). Such lifts exist since the
specialization of the deformation to `Û` is an open quotient map, and `θ` does not depend on them.
On the differentials of the coordinate algebra which are finite sums it is given by the morphism
`TauCeti.CurrentAlgebra.centerCotangentToOuterDerivation` on the algebraic differentials of the
center.

The case of interest is the critical level, but the statements do not need a condition on `a`.

## Main definitions

* `TauCeti.CurrentAlgebra.completedCotangentToOuterDerivation`: the morphism `θ`.
* `TauCeti.CurrentAlgebra.completedLevelDividedDerivation`: the representative
  `∑ χ (f_(i,j)) * δ_(x (i,j))` of `θ (∑ f_(i,j) dq_(i,j))`, for a choice of the lifts.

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

variable {ι R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  {Φ : LinearMap.BilinForm R L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : R}

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a

variable
  {χ : LaurentCoordinateAlgebra ι R →ₐ[R] Subalgebra.center R (CompletedEnveloping Φ hΦ hΦs a)}

/-- The images of the coordinates in the center have lifts to the deformation which tend to zero as
`j → -∞`, uniformly in `i`. -/
theorem exists_tendsto_lift_coord (hχ : Continuous χ) :
    ∃ x : ι × ℤ → (Subalgebra.center R Û).comap (levelSpecialization Φ hΦ hΦs a),
      Tendsto x (comap Prod.snd atBot) (𝓝 0) ∧
        ∀ p, levelSpecialization Φ hΦ hΦs a (x p) = χ (coord p.1 p.2) := by
  classical
  have := (levelDeformationTower Φ hΦ hΦs a).hasBasis_nhds_zero.isCountablyGenerated
  obtain ⟨U, hU⟩ := (𝓝 (0 : LevelDeformation Φ hΦ hΦs a)).exists_antitone_basis
  have hπ := isOpenQuotientMap_levelSpecialization Φ hΦ hΦs a
  have hχ₀ : Tendsto (fun p : ι × ℤ ↦ (χ (coord p.1 p.2) : Û)) (comap Prod.snd atBot) (𝓝 0) :=
    ((continuous_subtypeVal.comp hχ).tendsto' 0 0 (by simp)).comp tendsto_coord
  have himage (n : ℕ) : levelSpecialization Φ hΦ hΦs a '' U n ∈ 𝓝 (0 : Û) := by
    simpa only [map_zero] using hπ.isOpenMap.image_mem_nhds (hU.mem n)
  -- Lift `χ q_(i,j)` to `U n` for the largest possible `n ≤ -j`.
  let n (p : ι × ℤ) : ℕ := Nat.findGreatest
    (fun n ↦ (χ (coord p.1 p.2) : Û) ∈ levelSpecialization Φ hΦ hΦs a '' U n) (-p.2).toNat
  have hlift (p : ι × ℤ) : ∃ y, levelSpecialization Φ hΦ hΦs a y = χ (coord p.1 p.2) ∧
      ((χ (coord p.1 p.2) : Û) ∈ levelSpecialization Φ hΦ hΦs a '' U (n p) → y ∈ U (n p)) := by
    by_cases h : (χ (coord p.1 p.2) : Û) ∈ levelSpecialization Φ hΦ hΦs a '' U (n p)
    · obtain ⟨y, hy, hyp⟩ := h
      exact ⟨y, hyp, fun _ ↦ hy⟩
    · obtain ⟨y, hy⟩ := hπ.surjective (χ (coord p.1 p.2) : Û)
      exact ⟨y, hy, fun h' ↦ absurd h' h⟩
  choose y hy hyU using hlift
  refine ⟨fun p ↦ ⟨y p, (Subalgebra.mem_comap _ _ _).2 (by rw [hy]; exact (χ _).property)⟩,
    tendsto_subtype_rng.2 (hU.tendsto_right_iff.2 fun m _ ↦ ?_), hy⟩
  filter_upwards [hχ₀.eventually (himage m),
    tendsto_comap.eventually (eventually_le_atBot (-m : ℤ))] with p hp hpm
  have hm : m ≤ (-p.2).toNat := by omega
  exact hU.antitone (Nat.le_findGreatest hm hp) (hyU p (Nat.findGreatest_spec
    (P := fun n ↦ (χ (coord p.1 p.2) : Û) ∈ levelSpecialization Φ hΦ hΦs a '' U n) hm hp))

-- Over a field the two freeness conditions are found by instance search.
variable [Module.Free R L] [∀ n : ℕ, Module.Free R (orderSubmodule R L n)]

/-- **The derivation of `Û` attached to a continuous differential** by lifts `x (i,j)` of
`χ q_(i,j)` to the deformation which tend to zero as `j → -∞`, uniformly in `i`: it sends
`∑ f_(i,j) dq_(i,j)` to `∑ χ (f_(i,j)) * δ_(x (i,j))`, for the divided commutators `δ_x` of
`TauCeti.CurrentAlgebra.levelDividedDerivation`. It is an instance of
`AlgHom.completedDifferentialToDerivation`, whose general lemmas apply. -/
abbrev completedLevelDividedDerivation (hχ : Continuous χ)
    {x : ι × ℤ → (Subalgebra.center R Û).comap (levelSpecialization Φ hΦ hΦs a)}
    (hx : Tendsto x (comap Prod.snd atBot) (𝓝 0)) :
    CompletedDifferential ι R →ₛₗ[(χ : LaurentCoordinateAlgebra ι R →+* Subalgebra.center R Û)]
      continuousDerivationLieAlgebra R Û :=
  (levelSpecialization Φ hΦ hΦs a).completedDifferentialToDerivation
    (levelParameter Φ hΦ hΦs a) (levelParameter_mem_center Φ hΦ hΦs a)
    (isLeftRegular_levelParameter Φ hΦ hΦs a)
    (exists_levelParameter_mul_eq_of_levelSpecialization_eq_zero Φ hΦ hΦs a)
    (isOpenQuotientMap_levelSpecialization Φ hΦ hΦs a) (isInducing_levelParameter_mul Φ hΦ hΦs a)
    χ hχ hx

variable {ρ : PoissonBracket R (LaurentCoordinateAlgebra ι R)}
  (hχ : Continuous χ)
  (hρ : Continuous fun y : LaurentCoordinateAlgebra ι R × LaurentCoordinateAlgebra ι R ↦
    ρ y.1 y.2)
  (hχρ : PoissonBracket.IsPoissonHom ρ (completedCenterPoissonBracket Φ hΦ hΦs a) χ)

/-- **The morphism `θ` on continuous differentials, for the completed enveloping algebra**: let `χ`
be a continuous homomorphism from the coordinate algebra of tuples of Laurent series to the center
of `Û`, which carries the Poisson bracket `ρ` to the bracket defined by the deformation in the
level. Then `θ` sends `∑ f_(i,j) dq_(i,j)` to the class of the derivation
`∑ χ (f_(i,j)) * δ_(x (i,j))`, for lifts `x (i,j)` of `χ q_(i,j)` which tend to zero as `j → -∞`,
uniformly in `i`. It is a morphism of Lie–Rinehart algebras. -/
def completedCotangentToOuterDerivation :
    LieRinehartAlgebra.Hom χ (ρ.CompletedCotangent hρ) (ContinuousOuterDerivation R Û) :=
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
    {x : ι × ℤ → (Subalgebra.center R Û).comap (levelSpecialization Φ hΦ hΦs a)}
    (hx : Tendsto x (comap Prod.snd atBot) (𝓝 0))
    (hxχ : ∀ p, levelSpecialization Φ hΦ hΦs a (x p) = χ (coord p.1 p.2))
    (ξ : CompletedDifferential ι R) :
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

/-- The value of `θ` at a continuous differential is the class of the derivation attached to it by
any family of lifts which tends to zero. -/
theorem completedCotangentToOuterDerivation_eq_mkQ
    {x : ι × ℤ → (Subalgebra.center R Û).comap (levelSpecialization Φ hΦ hΦs a)}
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
theorem completedCotangentToOuterDerivation_completedD (f : LaurentCoordinateAlgebra ι R) :
    completedCotangentToOuterDerivation hχ hρ hχρ (ρ.completedD hρ f) =
      centerCotangentToOuterDerivation Φ hΦ hΦs a
        ((completedCenterPoissonBracket Φ hΦ hΦs a).d (χ f)) := by
  rw [← PoissonBracket.Cotangent.toCompleted_d, completedCotangentToOuterDerivation_toCompleted,
    PoissonBracket.IsPoissonHom.cotangentMap_d]

/-- The morphism `θ` on continuous differentials is continuous. -/
theorem continuous_completedCotangentToOuterDerivation :
    Continuous (completedCotangentToOuterDerivation hχ hρ hχρ) :=
  AlgHom.continuous_completedDifferentialToOuterDerivationHom ..

end TauCeti.CurrentAlgebra
