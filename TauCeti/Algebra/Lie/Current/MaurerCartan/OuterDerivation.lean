/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.IsPerfect
public import TauCeti.Algebra.Lie.Current.LevelDeformation.OuterDerivation
public import TauCeti.Algebra.Lie.Current.MaurerCartan.LevelDeformation

/-!
# Conjugating the outer derivations of the level deformation

Let `Φ` be an invariant symmetric bilinear form on a Lie algebra `L` over a commutative ring `R`,
let `Û` be the completed enveloping algebra of the residue central extension of the currents
`L((t))` at the central value `a`, and let `A_ℏ` be its deformation in the level. Suppose that `L`
and the modules of currents of order at least `n` are free, for instance that `R` is a field. The
deformation defines a
morphism `θ` from the differentials of the center of `Û` to the continuous outer derivations of `Û`
(`TauCeti.CurrentAlgebra.centerCotangentToOuterDerivation`): `θ (dz)` is the class of
`δ_x = [x, -] / ℏ mod ℏ` for any lift `x` of `z` to `A_ℏ`.

Let a monoid `M` act on `Û` through a Maurer–Cartan action, for instance by loops, and suppose that
it fixes the center pointwise. Then `M` fixes every class `θ ξ`. This file lifts that statement
from classes to elements. For every continuous derivation `D` in the class `θ ξ` there are elements
`b g` of `Û` with

`g ∘ D ∘ g⁻¹ = D + ad (b g)` and `b (g h) = b g + g (b h)`.

For `D = δ_x` they are the divided changes `(g x - x) / ℏ mod ℏ` of the lift, and the general case
follows as `θ` is linear over the center. The elements `b g` can be changed by a cocycle with values
in the center, which here is a homomorphism from `M` to the additive group of the center. If `M`
is a perfect group this homomorphism is zero, and `D` determines `b`.

## Main results

* `TauCeti.CurrentAlgebra.MaurerCartanAction.isInnerCorrection_levelDividedDerivation`: the
  divided changes of `x` correct `δ_x`.
* `TauCeti.CurrentAlgebra.MaurerCartanAction.exists_isInnerCorrection_of_mkQ_eq`: if `M` fixes the
  center pointwise, every continuous derivation in a class `θ ξ` has a correction.
* `TauCeti.CurrentAlgebra.MaurerCartanAction.existsUnique_isInnerCorrection_of_mkQ_eq`: it is unique
  for perfect groups.

## References

* E. Frenkel, D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §7.4, for the outer
  derivations obtained by deforming the level.
-/

public section

noncomputable section

open LieAlgebra

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra.MaurerCartanAction

-- Over a field the two freeness conditions are found by instance search.
variable {R L Γ : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Module.Free R L]
  [∀ n : ℕ, Module.Free R (orderSubmodule R L n)] [Group Γ]
  {Φ : LinearMap.BilinForm R L} {ρ : MaurerCartanAction Γ Φ}
  {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : R}

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a

/-- **The divided changes of a lift correct its divided commutators.** Let `x` in `A_ℏ` have a
central specialization, which the monoid `M` fixes. Then `g ∘ δ_x ∘ g⁻¹ = δ_x + ad (b g)` for `g` in
`M`, where `b g = (g x - x) / ℏ mod ℏ`, and `b (g h) = b g + g (b h)`. -/
theorem isInnerCorrection_levelDividedDerivation {M : Type*} [Monoid M] (f : M →* Γ)
    (x : (Subalgebra.center R Û).comap (levelSpecialization Φ hΦ hΦs a))
    (hx : ∀ g, ρ.completedEnvelopingAut hΦ hΦs a (f g) (levelSpecialization Φ hΦ hΦs a x) =
      levelSpecialization Φ hΦ hΦs a x) :
    derivationLieAlgebra.IsInnerCorrection ((MulSemiringAction.toRingAut (Û ≃ₐ[R] Û) _).comp
        ((ρ.completedEnvelopingAut hΦ hΦs a).comp f)) (levelDividedDerivation Φ hΦ hΦs a x)
      fun g ↦ levelDividedDifference (ρ.levelDeformationAut hΦ hΦs a (f g)).toAlgHom
        ⟨x, mem_equalizer_levelDeformationAut_iff.2 (hx g)⟩ := by
  refine isInnerCorrection_levelDeformationAut f hx fun y ↦ ?_
  obtain ⟨q, hq⟩ := AlgHom.exists_mul_eq_commutator_of_map_mem_center _ _
    (exists_levelParameter_mul_eq_of_levelSpecialization_eq_zero Φ hΦ hΦs a) x.property y
  exact ⟨q, hq, AlgHom.centerDividedDerivation_apply_of_commutator_eq _ _ _ _ _ _ x hq⟩

/-- **The outer derivations `θ ξ` have inner corrections.** Let the monoid `M` fix the center of `Û`
pointwise, and let `D` be a continuous derivation of `Û` in the class `θ ξ` of a differential `ξ` of
the center. Then there are elements `b g` of `Û` with `g ∘ D ∘ g⁻¹ = D + ad (b g)` and
`b (g h) = b g + g (b h)`. -/
theorem exists_isInnerCorrection_of_mkQ_eq {M : Type*} [Monoid M] (f : M →* Γ)
    (hfix : ∀ g, ∀ z ∈ Subalgebra.center R Û, ρ.completedEnvelopingAut hΦ hΦs a (f g) z = z)
    (ξ : (completedCenterPoissonBracket Φ hΦ hΦs a).Cotangent)
    {D : continuousDerivationLieAlgebra R Û}
    (hD : LieIdeal.mkQ _ D = centerCotangentToOuterDerivation Φ hΦ hΦs a ξ) :
    ∃ b : M → Û, derivationLieAlgebra.IsInnerCorrection
      ((MulSemiringAction.toRingAut (Û ≃ₐ[R] Û) _).comp
        ((ρ.completedEnvelopingAut hΦ hΦs a).comp f)) (D : derivationLieAlgebra R Û) b := by
  obtain ⟨D', hD', b, hb⟩ : ∃ D' : continuousDerivationLieAlgebra R Û,
      LieIdeal.mkQ _ D' = centerCotangentToOuterDerivation Φ hΦ hΦs a ξ ∧
        ∃ b : M → Û, derivationLieAlgebra.IsInnerCorrection
          ((MulSemiringAction.toRingAut (Û ≃ₐ[R] Û) _).comp
            ((ρ.completedEnvelopingAut hΦ hΦs a).comp f)) (D' : derivationLieAlgebra R Û) b := by
    clear hD
    induction ξ using PoissonBracket.Cotangent.inductionOn with
    | d z =>
      obtain ⟨x, hx⟩ := (isOpenQuotientMap_levelSpecialization Φ hΦ hΦs a).surjective (z : Û)
      let x' : (Subalgebra.center R Û).comap (levelSpecialization Φ hΦ hΦs a) :=
        ⟨x, (Subalgebra.mem_comap _ _ _).2 (hx ▸ z.property)⟩
      exact ⟨⟨_, mem_continuousDerivationLieAlgebra.2
          (continuous_levelDividedDerivation Φ hΦ hΦs a x')⟩,
        (centerCotangentToOuterDerivation_d_of_levelDividedDerivation_eq
          (x := x') hx rfl).symm,
        _, isInnerCorrection_levelDividedDerivation f x' fun g ↦ hfix g _ x'.property⟩
    | smul z α ih =>
      obtain ⟨D₁, hD₁, b, hb⟩ := ih
      refine ⟨z • D₁, ?_, fun g ↦ z * b g, ?_⟩
      · rw [ContinuousOuterDerivation.mkQ_center_smul, hD₁]
        exact ((centerCotangentToOuterDerivation Φ hΦ hΦs a).map_smul_apply z α).symm
      · rw [continuousDerivationLieAlgebra.coe_center_smul]
        exact hb.center_smul z fun g ↦ by simpa using hfix g z z.property
    | add α β hα hβ =>
      obtain ⟨D₁, hD₁, b₁, hb₁⟩ := hα
      obtain ⟨D₂, hD₂, b₂, hb₂⟩ := hβ
      exact ⟨D₁ + D₂, by rw [map_add, hD₁, hD₂, map_add], b₁ + b₂, by simpa using hb₁.add hb₂⟩
  -- Another representative of the outer class differs by an inner derivation.
  obtain ⟨u, hu⟩ := hb.exists_of_mkQ_eq (hD'.trans hD.symm)
  exact ⟨_, hu⟩

/-- **For a perfect group the inner correction is unique.** Let the perfect group `M` fix the center
of `Û` pointwise. Then every continuous derivation of `Û` in the class `θ ξ` of a differential `ξ`
of the center has exactly one inner correction. -/
theorem existsUnique_isInnerCorrection_of_mkQ_eq {M : Type*} [Group M] [Group.IsPerfect M]
    (f : M →* Γ)
    (hfix : ∀ g, ∀ z ∈ Subalgebra.center R Û, ρ.completedEnvelopingAut hΦ hΦs a (f g) z = z)
    (ξ : (completedCenterPoissonBracket Φ hΦ hΦs a).Cotangent)
    {D : continuousDerivationLieAlgebra R Û}
    (hD : LieIdeal.mkQ _ D = centerCotangentToOuterDerivation Φ hΦ hΦs a ξ) :
    ∃! b : M → Û, derivationLieAlgebra.IsInnerCorrection
      ((MulSemiringAction.toRingAut (Û ≃ₐ[R] Û) _).comp
        ((ρ.completedEnvelopingAut hΦ hΦs a).comp f)) (D : derivationLieAlgebra R Û) b :=
  existsUnique_of_exists_of_unique (exists_isInnerCorrection_of_mkQ_eq f hfix ξ hD)
    fun _ _ hb hb' ↦ hb.unique hb' (by simpa using hfix)

end TauCeti.CurrentAlgebra.MaurerCartanAction
