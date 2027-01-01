/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.IsPerfect
public import TauCeti.Algebra.Lie.Current.LevelDeformation.CompletedDifferential
public import TauCeti.Algebra.Lie.Current.MaurerCartan.LevelDeformation
public import TauCeti.Algebra.Lie.Derivation.DividedCommutator.InnerCorrection

/-!
# Conjugating the outer derivations attached to continuous differentials

Let `Û` be the completed enveloping algebra of the residue central extension of the currents
`L((t))` at the central value `a`, for a Lie algebra `L` over a commutative ring `R`, and let `A_ℏ`
be its deformation in the level. Suppose that `L` and the modules of currents of order at least `n`
are free, for instance that `R` is a field. Let `χ` be a chart of the center of `Û`: a continuous
homomorphism from the coordinate algebra of the `ι`-tuples of Laurent series. Lifts `x (i,j)` of
`χ q_(i,j)` to `A_ℏ` which tend to zero as `j → -∞`, uniformly in `i`, attach to a continuous
differential `ξ = ∑ f_(i,j) dq_(i,j)` the derivation
`D_ξ = ∑ χ (f_(i,j)) * [x (i,j), -] / ℏ mod ℏ` of `Û`
(`TauCeti.CurrentAlgebra.completedLevelDividedDerivation`). If `χ` carries a jointly continuous
Poisson bracket on the coordinate algebra to the bracket of the center defined by the deformation,
then the class of `D_ξ` is the outer derivation `θ ξ`, for the morphism `θ` of
`TauCeti.CurrentAlgebra.completedCotangentToOuterDerivation`.

Let a monoid `M` act on `Û` through a Maurer–Cartan action, for instance by loops, and suppose that
it fixes the image of `χ` pointwise. This file shows that the elements

`b (g, ξ) = ∑ χ (f_(i,j)) * ((g x (i,j) - x (i,j)) / ℏ mod ℏ)`

of `Û` satisfy `g ∘ D_ξ ∘ g⁻¹ = D_ξ + ad (b (g, ξ))` and
`b (g g', ξ) = b (g, ξ) + g (b (g', ξ))`. Hence, for a chart compatible with Poisson brackets as
above, every continuous derivation in the class `θ ξ` has an inner correction, and only one if `M`
is a perfect group which fixes the whole center. For algebraic differentials of the center this is
proved in `TauCeti.Algebra.Lie.Current.MaurerCartan.OuterDerivation`; here the differentials are
infinite sums.

At an exact differential `dz` the element `b (g, dz)` is the divided change `(g w - w) / ℏ mod ℏ` of
a single lift `w` of `χ z`, the ordered substitution of the `x (i,j)` in `z`, and `D_(dz)` is the
divided commutator with the same `w` (`AlgHom.completedDifferentialToDerivation_d`).

## Main definitions

* `TauCeti.CurrentAlgebra.MaurerCartanAction.completedCorrection`: the map `ξ ↦ b (g, ξ)`.

## Main results

* `TauCeti.CurrentAlgebra.MaurerCartanAction.completedCorrection_d`: the value at `dz`.
* `MaurerCartanAction.isInnerCorrection_completedLevelDividedDerivation`: the elements `b (g, ξ)`
  are an inner correction of `D_ξ`.
* `MaurerCartanAction.exists_isInnerCorrection_of_mkQ_eq_completedCotangentToOuterDerivation`:
  every continuous derivation in the class `θ ξ` has an inner correction.
* `MaurerCartanAction.existsUnique_isInnerCorrection_of_mkQ_eq_completedCotangentToOuterDerivation`:
  it is unique for perfect groups.

## References

* E. Frenkel, D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §7.4, for the outer
  derivations obtained by deforming the level.
-/

public section

noncomputable section

open Filter LieAlgebra TauCeti.LaurentCoordinateAlgebra Topology

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

-- Over a field the two freeness conditions are found by instance search.
variable {ι R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Module.Free R L]
  [∀ n : ℕ, Module.Free R (orderSubmodule R L n)]
  {Φ : LinearMap.BilinForm R L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : R}

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a

variable
  {χ : LaurentCoordinateAlgebra ι R →ₐ[R] Subalgebra.center R (CompletedEnveloping Φ hΦ hΦs a)}
  (hχ : Continuous χ)

namespace MaurerCartanAction

variable {Γ : Type*} [Group Γ] (ρ : MaurerCartanAction Γ Φ)
  {x : ι × ℤ → (Subalgebra.center R (CompletedEnveloping Φ hΦ hΦs a)).comap
    (levelSpecialization Φ hΦ hΦs a)}

/-- **The correction `b (g, ξ)`** for an element `g` which fixes the image of the chart `χ` of the
center, and for lifts `x (i,j)` of `χ q_(i,j)` to `A_ℏ` which tend to zero as `j → -∞`, uniformly in
`i`: it sends `∑ f_(i,j) dq_(i,j)` to `∑ χ (f_(i,j)) * ((g x (i,j) - x (i,j)) / ℏ mod ℏ)`. It is an
instance of `AlgHom.completedDividedDifference`, whose general lemmas apply. -/
abbrev completedCorrection {g : Γ} (hg : ∀ f, ρ.completedEnvelopingAut hΦ hΦs a g (χ f) = χ f)
    (hx : Tendsto x (comap Prod.snd atBot) (𝓝 0))
    (hxχ : ∀ p, levelSpecialization Φ hΦ hΦs a (x p) = χ (coord p.1 p.2)) :
    CompletedDifferential ι R →ₛₗ[((Subalgebra.center R Û).val.comp χ :
      LaurentCoordinateAlgebra ι R →+* Û)] Û :=
  (levelSpecialization Φ hΦ hΦs a).completedDividedDifference (levelParameter Φ hΦ hΦs a)
    (isLeftRegular_levelParameter Φ hΦ hΦs a)
    (exists_levelParameter_mul_eq_of_levelSpecialization_eq_zero Φ hΦ hΦs a)
    (isOpenQuotientMap_levelSpecialization Φ hΦ hΦs a).continuous
    (isInducing_levelParameter_mul Φ hΦ hΦs a) χ hχ
    (α := (ρ.levelDeformationAut hΦ hΦs a g).toAlgHom) (ρ.continuous_levelDeformationAut hΦ hΦs a g)
    (x := fun p ↦ ⟨x p, mem_equalizer_levelDeformationAut_iff.2 (by rw [hxχ, hg])⟩)
    (tendsto_subtype_rng.2 ((continuous_subtypeVal.tendsto' (0 : (Subalgebra.center R Û).comap
      (levelSpecialization Φ hΦ hΦs a)) 0 (Subalgebra.coe_zero _)).comp hx))

/-- **The correction at an exact differential.** For the ordered substitution `w` of the lifts
`x (i,j)` in `z`, which is a lift of `χ z`, the correction `b (g, dz)` is `(g w - w) / ℏ mod ℏ`. The
divided commutator with the same `w` is the derivation attached to `dz`, by
`AlgHom.completedDifferentialToDerivation_d`. -/
theorem completedCorrection_d [LinearOrder ι] {g : Γ}
    (hg : ∀ f, ρ.completedEnvelopingAut hΦ hΦs a g (χ f) = χ f)
    (hx : Tendsto x (comap Prod.snd atBot) (𝓝 0))
    (hxχ : ∀ p, levelSpecialization Φ hΦ hΦs a (x p) = χ (coord p.1 p.2))
    (z : LaurentCoordinateAlgebra ι R) :
    ρ.completedCorrection hχ hg hx hxχ (d ι R z) =
      levelDividedDifference (ρ.levelDeformationAut hΦ hΦs a g).toAlgHom
        ⟨orderedLift (fun p ↦ (x p : LevelDeformation Φ hΦ hΦs a))
            ((continuous_subtypeVal.tendsto' 0 0 (Subalgebra.coe_zero _)).comp hx) z,
          mem_equalizer_levelDeformationAut_iff.2 <| by
            rw [AlgHom.map_orderedLift_eq_center _
              (isOpenQuotientMap_levelSpecialization Φ hΦ hΦs a) χ hχ hx hxχ z, hg]⟩ :=
  AlgHom.completedDividedDifference_d _ _ (levelParameter_mem_center Φ hΦ hΦs a) _ _ _ _ χ hχ _ _
    hxχ z rfl

/-- **Inner corrections for continuous differentials.** Let the monoid `M` fix the image of the
chart `χ` of the center pointwise, and let `x (i,j)` be lifts of `χ q_(i,j)` to `A_ℏ` which tend to
zero as `j → -∞`, uniformly in `i`. For `ξ = ∑ f_(i,j) dq_(i,j)` put
`D_ξ = ∑ χ (f_(i,j)) * [x (i,j), -] / ℏ mod ℏ` and
`b (g, ξ) = ∑ χ (f_(i,j)) * ((g x (i,j) - x (i,j)) / ℏ mod ℏ)`. Then
`g ∘ D_ξ ∘ g⁻¹ = D_ξ + ad (b (g, ξ))` and `b (g g', ξ) = b (g, ξ) + g (b (g', ξ))`. -/
theorem isInnerCorrection_completedLevelDividedDerivation {M : Type*} [Monoid M] (f : M →* Γ)
    (hfix : ∀ g y, ρ.completedEnvelopingAut hΦ hΦs a (f g) (χ y) = χ y)
    (hx : Tendsto x (comap Prod.snd atBot) (𝓝 0))
    (hxχ : ∀ p, levelSpecialization Φ hΦ hΦs a (x p) = χ (coord p.1 p.2))
    (ξ : CompletedDifferential ι R) :
    derivationLieAlgebra.IsInnerCorrection ((MulSemiringAction.toRingAut (Û ≃ₐ[R] Û) _).comp
        ((ρ.completedEnvelopingAut hΦ hΦs a).comp f))
      (completedLevelDividedDerivation hχ hx ξ : derivationLieAlgebra R Û)
      fun g ↦ ρ.completedCorrection hχ (hfix g) hx hxχ ξ :=
  AlgHom.isInnerCorrection_completedDifferentialToDerivation _ _ _ _ _ _ _ χ hχ
    (ρ := (ρ.levelDeformationAut hΦ hΦs a).comp f)
    (fun g ↦ ρ.continuous_levelDeformationAut hΦ hΦs a (f g))
    (fun g ↦ ρ.levelDeformationAut_levelParameter hΦ hΦs a (f g))
    (fun g ↦ ρ.levelSpecialization_levelDeformationAut hΦ hΦs a (f g)) hfix hx
    (fun g p ↦ mem_equalizer_levelDeformationAut_iff.2 (by rw [hxχ, hfix])) ξ

variable {P : PoissonBracket R (LaurentCoordinateAlgebra ι R)}
  (hP : Continuous fun y : LaurentCoordinateAlgebra ι R × LaurentCoordinateAlgebra ι R ↦
    P y.1 y.2)
  (hχP : PoissonBracket.IsPoissonHom P (completedCenterPoissonBracket Φ hΦ hΦs a) χ)

/-- **The outer derivations of continuous differentials have inner corrections.** Let the chart
`χ` of the center carry a jointly continuous Poisson bracket `P` on the coordinate algebra to the
bracket defined by the deformation, and let the monoid `M` fix the image of `χ` pointwise. Let `D`
be a continuous derivation of `Û` in the class `θ ξ` of a continuous differential `ξ`, for the
morphism `θ` of `TauCeti.CurrentAlgebra.completedCotangentToOuterDerivation`. Then there are
elements `b g` of `Û` with
`g ∘ D ∘ g⁻¹ = D + ad (b g)` and `b (g h) = b g + g (b h)`. -/
theorem exists_isInnerCorrection_of_mkQ_eq_completedCotangentToOuterDerivation {M : Type*}
    [Monoid M] (f : M →* Γ)
    (hfix : ∀ g y, ρ.completedEnvelopingAut hΦ hΦs a (f g) (χ y) = χ y)
    (ξ : P.CompletedCotangent hP) {D : continuousDerivationLieAlgebra R Û}
    (hD : LieIdeal.mkQ _ D = completedCotangentToOuterDerivation hχ hP hχP ξ) :
    ∃ b : M → Û, derivationLieAlgebra.IsInnerCorrection
      ((MulSemiringAction.toRingAut (Û ≃ₐ[R] Û) _).comp
        ((ρ.completedEnvelopingAut hΦ hΦs a).comp f)) (D : derivationLieAlgebra R Û) b := by
  obtain ⟨x, hx, hxχ⟩ := exists_tendsto_lift_coord hχ
  obtain ⟨c, hc⟩ := (ρ.isInnerCorrection_completedLevelDividedDerivation hχ f hfix hx hxχ
    ((P.ofCompletedDifferential hP).symm ξ)).exists_of_mkQ_eq
      ((completedCotangentToOuterDerivation_eq_mkQ hχ hP hχP hx hxχ ξ).symm.trans hD.symm)
  exact ⟨_, hc⟩

/-- **For a perfect group the inner correction is unique.** Let the chart `χ` of the center
carry a jointly continuous Poisson bracket `P` on the coordinate algebra to the bracket defined by
the deformation, and let the perfect group `M` fix the center of `Û` pointwise. Then every
continuous derivation of `Û` in the class `θ ξ` of a continuous differential `ξ` has exactly one
inner correction, for the morphism `θ` of
`TauCeti.CurrentAlgebra.completedCotangentToOuterDerivation`. -/
theorem existsUnique_isInnerCorrection_of_mkQ_eq_completedCotangentToOuterDerivation {M : Type*}
    [Group M] [Group.IsPerfect M] (f : M →* Γ)
    (hfix : ∀ g, ∀ z ∈ Subalgebra.center R Û, ρ.completedEnvelopingAut hΦ hΦs a (f g) z = z)
    (ξ : P.CompletedCotangent hP) {D : continuousDerivationLieAlgebra R Û}
    (hD : LieIdeal.mkQ _ D = completedCotangentToOuterDerivation hχ hP hχP ξ) :
    ∃! b : M → Û, derivationLieAlgebra.IsInnerCorrection
      ((MulSemiringAction.toRingAut (Û ≃ₐ[R] Û) _).comp
        ((ρ.completedEnvelopingAut hΦ hΦs a).comp f)) (D : derivationLieAlgebra R Û) b :=
  existsUnique_of_exists_of_unique
    (ρ.exists_isInnerCorrection_of_mkQ_eq_completedCotangentToOuterDerivation hχ hP hχP f
      (fun g y ↦ hfix g _ (χ y).property) ξ hD)
    fun _ _ hb hb' ↦ hb.unique hb' (by simpa using hfix)

end MaurerCartanAction

end TauCeti.CurrentAlgebra
