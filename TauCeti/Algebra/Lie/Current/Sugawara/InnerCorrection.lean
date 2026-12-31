/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.LinearlyReductive.Basic
public import TauCeti.Algebra.Lie.Current.AdjointLift.SpecialLinear
public import TauCeti.Algebra.Lie.Current.MaurerCartan.OuterDerivation
public import TauCeti.Algebra.Lie.Current.MaurerCartan.VectorField
public import TauCeti.Algebra.Lie.Current.Sugawara.OuterDerivation

/-!
# The change of the deformed Segal--Sugawara modes under loops

Let `L` be a finite-dimensional Lie algebra over a field `K` whose Killing form `κ_L` is
nondegenerate, and let `2 a Φ = κ_L`, the critical level. The Segal--Sugawara modes `Sₙ` are central
in the completed enveloping algebra `Û`, and they lift to the modes `Sₙ(ℏ)` of the deformation `A_ℏ`
in the level. Let a group `M` act through a Maurer–Cartan action `(φ, θ)`, for instance by loops
with `φ = Ad` and `θ = dlog`. Suppose that `M` fixes the center of `Û` pointwise, and that it acts
on currents by automorphisms which commute with multiplication by `t^{n+1}`, as `Ad` does. Then `g`
fixes `Sₙ` but it can move the lift `Sₙ(ℏ)`, by a multiple of `ℏ`. This file computes the change to
first order in `ℏ`:

`(g · Sₙ(ℏ) - Sₙ(ℏ)) / ℏ mod ℏ = a⁻¹ (a / 2 · Res(t^{n+1} Φ(θ g, θ g) dt) - ι(t^{n+1} θ g))`

for `g` in the commutator subgroup of `M`
(`TauCeti.CurrentAlgebra.MaurerCartanAction.levelDividedDifference_deformedSugawaraMode`). If the
loops of a group `G` fix the center and form a perfect group, the formula holds for every loop
(`TauCeti.CurrentAlgebra.levelDividedDifference_deformedSugawaraMode_loop`). This applies to `SLₙ`
in characteristic zero
(`TauCeti.CurrentAlgebra.levelDividedDifference_deformedSugawaraMode_specialLinear`).

No computation with normally ordered products is needed. The divided commutator with `Sₙ(ℏ)` is the
derivation `a⁻¹ t^{n+1} d/dt` of `Û`. Conjugating it by `g` adds an inner derivation, and both sides
of the formula are cocycles of elements which define this inner derivation. So their difference is a
homomorphism from `M` to the additive group of the center, which vanishes on commutators.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, for the action of the loop group, and §8.1.4 for the deformation in the level.
* E. Frenkel, D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §7.4.
-/

public section

noncomputable section

open scoped LaurentSeries
open LieAlgebra Matrix TauCeti.SpecialLinear TauCeti.UniversalEnvelopingAlgebra

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

namespace MaurerCartanAction

variable {K L Γ : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.IsKilling K L] [Group Γ]
  {Φ : LinearMap.BilinForm K L} {ρ : MaurerCartanAction Γ Φ}
  {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a

/-- **The divided changes of `Sₙ(ℏ)` correct a Witt vector field.** At the critical level, let the
monoid `M` fix the mode `Sₙ`. Then the elements `b g = (g · Sₙ(ℏ) - Sₙ(ℏ)) / ℏ mod ℏ` of `Û` satisfy
`g ∘ δ ∘ g⁻¹ = δ + ad (b g)` and `b (g h) = b g + g (b h)` for the derivation
`δ = a⁻¹ t^{n+1} d/dt` of `Û`. -/
theorem isInnerCorrection_deformedSugawaraMode (h : (2 * a) • Φ = killingForm K L)
    {M : Type*} [Monoid M] (f : M →* Γ) (n : ℤ)
    (hfix : ∀ g, ρ.completedEnvelopingAut hΦ hΦs a (f g) (sugawaraMode Φ hΦ hΦs a n) =
      sugawaraMode Φ hΦ hΦs a n) :
    derivationLieAlgebra.IsInnerCorrection ((MulSemiringAction.toRingAut (Û ≃ₐ[K] Û) _).comp
        ((ρ.completedEnvelopingAut hΦ hΦs a).comp f))
      (a⁻¹ • vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a (HahnSeries.single (n + 1) 1))
      fun g ↦ levelDividedDifference (ρ.levelDeformationAut hΦ hΦs a (f g)).toAlgHom
        ⟨deformedSugawaraMode Φ hΦ hΦs a n, mem_equalizer_levelDeformationAut_iff.2 <| by
          simpa using hfix g⟩ := by
  rw [← levelDividedDerivation_deformedSugawaraMode hΦ hΦs h n]
  exact isInnerCorrection_levelDividedDerivation f _ (by simpa using hfix)

/-- **The first-order change of the deformed Segal--Sugawara modes.** At the critical level
`2 a Φ = κ_L`, let the group `M` fix the center of `Û` pointwise and act on currents by
automorphisms which commute with multiplication by `t^{n+1}`. For `g` in the commutator subgroup of
`M`, the element `(g · Sₙ(ℏ) - Sₙ(ℏ)) / ℏ mod ℏ` of `Û` is
`a⁻¹ (a / 2 · Res(t^{n+1} Φ(θ g, θ g) dt) - ι(t^{n+1} θ g))`. -/
theorem levelDividedDifference_deformedSugawaraMode (h : (2 * a) • Φ = killingForm K L)
    {M : Type*} [Group M] (f : M →* Γ) (n : ℤ)
    (hf : ∀ g u, ρ.toMonoidHom (f g) (HahnSeries.single (n + 1) (1 : K) • u) =
      HahnSeries.single (n + 1) (1 : K) • ρ.toMonoidHom (f g) u)
    (hfix : ∀ g, ∀ z ∈ Subalgebra.center K Û, ρ.completedEnvelopingAut hΦ hΦs a (f g) z = z)
    {g : M} (hg : g ∈ commutator M) :
    levelDividedDifference (ρ.levelDeformationAut hΦ hΦs a (f g)).toAlgHom
        ⟨deformedSugawaraMode Φ hΦ hΦs a n, mem_equalizer_levelDeformationAut_iff.2 <| by
          simpa using hfix g _ (sugawaraMode_mem_center h n)⟩ =
      a⁻¹ • ρ.vectorFieldCorrection hΦ hΦs a (a / 2) (HahnSeries.single (n + 1) 1) (f g) := by
  exact (isInnerCorrection_deformedSugawaraMode h f n fun g ↦
    hfix g _ (sugawaraMode_mem_center h n)).apply_eq_of_mem_commutator
      ((isInnerCorrection_vectorFieldCompletedEnvelopingDerivation
        (two_mul_half_smul_eq_of_smul_eq_killingForm h) f hf).smul (by simp) a⁻¹)
      (by simpa using hfix) hg

end MaurerCartanAction

section Loop

variable {K H : Type*} [Field K] [CommRing H] [HopfAlgebra K H]
  [Module.Finite K (Bialgebra.CotangentSpace K H)]
  [LieAlgebra.IsKilling K (Module.Dual K (Bialgebra.CotangentSpace K H))]
  {Φ : LinearMap.BilinForm K (Module.Dual K (Bialgebra.CotangentSpace K H))}
  [Group.IsPerfect (Derivation.adjointFormStabilizer K⸨X⸩ Φ)]
  {hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K H))} {hΦs : Φ.IsSymm} {a : K}

/-- **The first-order change of the deformed Segal--Sugawara modes under loops of a group `G`.** At
the critical level `2 a Φ = κ`, suppose that the loops of `G` which preserve `Φ` form a perfect
group and fix the center of `Û` pointwise. Then every such loop `g` changes the mode `Sₘ(ℏ)` by `ℏ`
times `a⁻¹ (a / 2 · Res(t^{m+1} Φ(dlog g, dlog g) dt) - ι(t^{m+1} dlog g))`, to first order in
`ℏ`. -/
theorem levelDividedDifference_deformedSugawaraMode_loop (h : (2 * a) • Φ = killingForm K _)
    (hfix : ∀ g, ∀ z ∈ Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a),
      (loopMaurerCartanAction K H Φ).completedEnvelopingAut hΦ hΦs a g z = z) (m : ℤ)
    (g : Derivation.adjointFormStabilizer K⸨X⸩ Φ) :
    levelDividedDifference
        ((loopMaurerCartanAction K H Φ).levelDeformationAut hΦ hΦs a g).toAlgHom
        ⟨deformedSugawaraMode Φ hΦ hΦs a m,
          MaurerCartanAction.mem_equalizer_levelDeformationAut_iff.2 <| by
            simpa using hfix g _ (sugawaraMode_mem_center h m)⟩ =
      a⁻¹ • (loopMaurerCartanAction K H Φ).vectorFieldCorrection hΦ hΦs a (a / 2)
        (HahnSeries.single (m + 1) 1) g :=
  MaurerCartanAction.levelDividedDifference_deformedSugawaraMode h (.id _) m
    (fun g u ↦ by simp [loopAdjoint_smul]) hfix Group.IsPerfect.mem_commutator

end Loop

section SpecialLinear

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
  {Φ : LinearMap.BilinForm K
    (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K n)))}
  {hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K n)))}
  {hΦs : Φ.IsSymm} {a : K}

/-- **The first-order change of the deformed Segal--Sugawara modes under loops of `SLₙ`.** At the
critical level `2 a Φ = κ`, every loop `g` changes the mode `Sₘ(ℏ)` by `ℏ` times
`a⁻¹ (a / 2 · Res(t^{m+1} Φ(dlog g, dlog g) dt) - ι(t^{m+1} dlog g))`, to first order in `ℏ`. -/
theorem levelDividedDifference_deformedSugawaraMode_specialLinear
    (h : (2 * a) • Φ = killingForm K _) (m : ℤ)
    (g : Derivation.adjointFormStabilizer K⸨X⸩ Φ) :
    levelDividedDifference
        ((loopMaurerCartanAction K _ Φ).levelDeformationAut hΦ hΦs a g).toAlgHom
        ⟨deformedSugawaraMode Φ hΦ hΦs a m,
          MaurerCartanAction.mem_equalizer_levelDeformationAut_iff.2 <| by
            simpa using completedEnvelopingAut_specialLinear_apply_eq_self_of_mem_center hΦ hΦs a g
              (sugawaraMode_mem_center h m)⟩ =
      a⁻¹ • (loopMaurerCartanAction K _ Φ).vectorFieldCorrection hΦ hΦs a (a / 2)
        (HahnSeries.single (m + 1) 1) g :=
  have := isPerfect_adjointFormStabilizer_specialLinear hΦ K
  levelDividedDifference_deformedSugawaraMode_loop h
    (fun g _ ↦ completedEnvelopingAut_specialLinear_apply_eq_self_of_mem_center hΦ hΦs a g)
    m g

end SpecialLinear

end TauCeti.CurrentAlgebra
