/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.MaurerCartan.CompletedDifferential
public import TauCeti.Algebra.Lie.Current.Sugawara.InnerCorrection
public import TauCeti.Algebra.Lie.Current.Sugawara.Poisson

/-!
# Continuous differentials on opers: derivations and their inner corrections

Let `L` be a finite-dimensional Lie algebra over a field `K` whose Killing form `κ_L` is
nondegenerate, and let `2 a Φ = κ_L`, the critical level. The functions of a Laurent series
`q = ∑ⱼ q_j tʲ`, the coordinate of a `PGL₂`-oper, map to the center of the completed enveloping
algebra `Û` by `ψ q_j = (6 / dim L) S_{-j-2}` (`TauCeti.CurrentAlgebra.sugawaraOperHom`), for the
Segal--Sugawara modes `Sₙ`. The elements `(6 / dim L) S_{-j-2}(ℏ)` of the deformation `A_ℏ` in the
level lift `ψ q_j` and tend to zero as `j → -∞`. For these lifts this file computes the derivation
`D_ξ` of `Û` attached to a continuous differential `ξ = ∑ⱼ f_j dq_j` on opers, and its inner
corrections `b (g, ξ)` for the action of loops. With `λ = 6 / (a dim L)`,

`D_ξ = ∑ⱼ ψ (f_j) λ t^{-j-1} d/dt`,

`b (g, ξ) = ∑ⱼ ψ (f_j) λ (a / 2 · Res(t^{-j-1} Φ(θ g, θ g) dt) - ι(t^{-j-1} θ g))`,

where `θ g` is the logarithmic derivative of `g`. These elements correct `D_ξ` for every group which
fixes the functions `ψ y` on opers and commutes with multiplication by the powers of `t` on
currents. If it fixes the whole center and `g` lies in its commutator subgroup, they are the
first-order changes of the lifts. In particular this holds for all loops of a group whose loops fix
the center and form a perfect group, such as `SLₙ` in characteristic zero.

A function `z` on opers, possibly an infinite series, has the lift `s z` to `A_ℏ` obtained by
substituting the lifts of the `q_j` in decreasing order of `j`. For loops `g` of such a group the
formula for `b (g, dz)` computes the first-order change `(g · s z - s z) / ℏ mod ℏ` of this lift
(`TauCeti.CurrentAlgebra.hasSum_levelDividedDifference_orderedLift_loop`).

## Main definitions

* `TauCeti.CurrentAlgebra.sugawaraOperLift`: the lifts `(6 / dim L) S_{-j-2}(ℏ)`.

## Main results

* `TauCeti.CurrentAlgebra.levelSpecialization_orderedLift_sugawaraOperLift`: the ordered lift of a
  function `z` on opers is a lift of `ψ z`.
* `TauCeti.CurrentAlgebra.hasSum_completedLevelDividedDerivation_sugawaraOperLift`: the formula for
  `D_ξ`.
* `TauCeti.CurrentAlgebra.exists_lie_completedLevelDividedDerivation_sugawaraOperLift_eq_add`:
  `⁅D_ξ, D_η⁆` is the derivation of the Koszul bracket of `ξ` and `η`, up to an inner derivation,
  for `-(6 / (a dim L))` times the Poisson bracket
  `TauCeti.ProjectiveGeneralLinear.completedOperPoisson`.
* `TauCeti.CurrentAlgebra.MaurerCartanAction.hasSum_completedCorrection_sugawaraOperLift`: the
  formula for `b (g, ξ)`, as a sum of changes of the lifts, on commutators.
* `summable_sugawaraOperHom_coeff_mul_vectorFieldCorrection`, in the namespace
  `TauCeti.CurrentAlgebra.MaurerCartanAction`: the series for `b (g, ξ)` converges for every `g`.
* `isInnerCorrection_completedLevelDividedDerivation_sugawaraOperLift`, in the namespace
  `TauCeti.CurrentAlgebra.MaurerCartanAction`: the inner corrections of `D_ξ` for a group which
  fixes the functions `ψ y` on opers.
* `TauCeti.CurrentAlgebra.hasSum_completedCorrection_sugawaraOperLift_loop`: the formula for all
  loops of a group whose loops fix the center and form a perfect group.
* `TauCeti.CurrentAlgebra.isInnerCorrection_completedLevelDividedDerivation_sugawaraOperLift_loop`:
  the inner corrections of `D_ξ` for the loops of a group, if they fix the functions `ψ y` on opers.
* `TauCeti.CurrentAlgebra.hasSum_levelDividedDifference_orderedLift_loop`: the first-order change of
  the ordered lifts under the loops of a group whose loops fix the center and form a perfect group.

The versions of the last three for `SLₙ` have the suffix `_specialLinear` instead of `_loop`.

## References

* E. Frenkel, D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §7.4.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §8.1.4 for the deformation in the level.
-/

public section

noncomputable section

open Filter LieAlgebra TauCeti.LaurentCoordinateAlgebra TauCeti.SpecialLinear Topology
open scoped LaurentSeries

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

section Lift

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.IsKilling K L]
  {Φ : LinearMap.BilinForm K L} (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) {a : K}
  (h : (2 * a) • Φ = killingForm K L)

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a

/-- **The lifts of the oper coordinates to the deformation in the level**: the element
`(6 / dim L) S_{-j-2}(ℏ)` of `A_ℏ`, which lifts the central element `(6 / dim L) S_{-j-2}` of `Û`
attached to the coordinate `q_j` of an oper. -/
def sugawaraOperLift (p : Unit × ℤ) :
    (Subalgebra.center K Û).comap (levelSpecialization Φ hΦ hΦs a) :=
  (6 / Module.finrank K L : K) • ⟨_, deformedSugawaraMode_mem_comap_center hΦ hΦs h (-p.2 - 2)⟩

/-- The underlying element of the lift of `q_j` is `(6 / dim L) S_{-j-2}(ℏ)`. -/
@[simp]
theorem coe_sugawaraOperLift (p : Unit × ℤ) :
    (sugawaraOperLift hΦ hΦs h p : LevelDeformation Φ hΦ hΦs a) =
      (6 / Module.finrank K L : K) • deformedSugawaraMode Φ hΦ hΦs a (-p.2 - 2) :=
  (rfl)

/-- The lift of `q_j` specializes to the central element attached to `q_j`. -/
theorem levelSpecialization_sugawaraOperLift (p : Unit × ℤ) :
    levelSpecialization Φ hΦ hΦs a (sugawaraOperLift hΦ hΦs h p) =
      sugawaraOperHom hΦ hΦs h (coord p.1 p.2) := by
  obtain ⟨⟨⟩, j⟩ := p
  rw [sugawaraOperHom_coord]
  simp

/-- The lifts of the oper coordinates `q_j` tend to zero as `j → -∞`. -/
theorem tendsto_sugawaraOperLift :
    Tendsto (sugawaraOperLift hΦ hΦs h) (comap Prod.snd atBot) (𝓝 0) := by
  refine tendsto_subtype_rng.2 ?_
  have hidx : Tendsto (fun p : Unit × ℤ ↦ -p.2 - 2) (comap Prod.snd atBot) atTop :=
    (tendsto_atTop_add_const_right _ (-2) tendsto_neg_atBot_atTop).comp tendsto_comap
  have hlim := (tendsto_deformedSugawaraMode (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a)).comp hidx
  simpa using hlim.const_smul (6 / Module.finrank K L : K)

/-- **The ordered lift of a function on opers is a lift.** Let `z` be a function on opers. The
element of the deformation obtained by substituting the lifts `(6 / dim L) S_{-j-2}(ℏ)` for the
coordinates `q_j` in `z`, in decreasing order of `j`, specializes to the central element `ψ z`. -/
theorem levelSpecialization_orderedLift_sugawaraOperLift (z : LaurentCoordinateAlgebra Unit K) :
    levelSpecialization Φ hΦ hΦs a
        (orderedLift (fun p ↦ (sugawaraOperLift hΦ hΦs h p : LevelDeformation Φ hΦ hΦs a))
          ((continuous_subtypeVal.tendsto' 0 0 (Subalgebra.coe_zero _)).comp
            (tendsto_sugawaraOperLift hΦ hΦs h)) z) =
      sugawaraOperHom hΦ hΦs h z :=
  AlgHom.map_orderedLift_eq_center _ (isOpenQuotientMap_levelSpecialization Φ hΦ hΦs a) _
    (continuous_sugawaraOperHom hΦ hΦs h) (tendsto_sugawaraOperLift hΦ hΦs h)
    (levelSpecialization_sugawaraOperLift hΦ hΦs h) z

/-- **The derivation of `Û` attached to a continuous differential on opers.** For the lifts
`(6 / dim L) S_{-j-2}(ℏ)` of the coordinates, the differential `∑ⱼ f_j dq_j` gives the derivation
`∑ⱼ ψ (f_j) (6 / dim L) a⁻¹ t^{-j-1} d/dt`. -/
theorem hasSum_completedLevelDividedDerivation_sugawaraOperLift
    (ξ : CompletedDifferential Unit K) (y : Û) :
    HasSum (fun p : Unit × ℤ ↦ (sugawaraOperHom hΦ hΦs h (CompletedDifferential.coeff p ξ) : Û) *
        ((6 / Module.finrank K L * a⁻¹ : K) • (vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a
          (HahnSeries.single (-p.2 - 1) 1) : Module.End K Û) y))
      (((completedLevelDividedDerivation (continuous_sugawaraOperHom hΦ hΦs h)
        (tendsto_sugawaraOperLift hΦ hΦs h) ξ : derivationLieAlgebra K Û) : Module.End K Û) y) := by
  refine (AlgHom.hasSum_completedDifferentialToDerivation_apply _ _ _ _ _ _ _ _
    (continuous_sugawaraOperHom hΦ hΦs h) (tendsto_sugawaraOperLift hΦ hΦs h) ξ y).congr_fun
      fun p ↦ ?_
  have hp : -p.2 - 1 = -p.2 - 2 + 1 := by ring
  rw [hp, sugawaraOperLift, map_smul, levelDividedDerivation_deformedSugawaraMode _ _ h, smul_smul,
    SetLike.val_smul, LinearMap.smul_apply]

section Bracket

open ProjectiveGeneralLinear

variable [Invertible (2 : K)]

local notation "D₀" => completedLevelDividedDerivation (continuous_sugawaraOperHom hΦ hΦs h)
  (tendsto_sugawaraOperLift hΦ hΦs h)
-- The Koszul bracket of continuous differentials on opers, for the Poisson bracket which
-- `sugawaraOperHom` carries to the bracket of the center.
local notation "⟦" ξ ", " η "⟧" => PoissonBracket.completedKoszulBracket
  (-(6 / (a * Module.finrank K L)) • completedOperPoisson K)
  (continuous_smul_completedOperPoisson K (-(6 / (a * Module.finrank K L)))) ξ η

/-- **The bracket of the derivations of two differentials on opers.** At the critical level,
`⁅D_ξ, D_η⁆` is the derivation of the Koszul bracket `⟦ξ, η⟧`, up to an inner derivation `ad c`.
Here `⟦ξ, η⟧` is formed for `-(6 / (a dim L))` times the Poisson bracket
`TauCeti.ProjectiveGeneralLinear.completedOperPoisson`, the multiple which
`TauCeti.CurrentAlgebra.sugawaraOperHom` carries to the bracket of the center. The element `c`
is unique up to the center of `Û`. -/
theorem exists_lie_completedLevelDividedDerivation_sugawaraOperLift_eq_add
    (ξ η : CompletedDifferential Unit K) :
    ∃ c : Û, ⁅(D₀ ξ : derivationLieAlgebra K Û), (D₀ η : derivationLieAlgebra K Û)⁆ =
      (D₀ ⟦ξ, η⟧ : derivationLieAlgebra K Û) + innerDerivation K c := by
  obtain ⟨_, hb⟩ := AlgHom.exists_lie_completedDifferentialToDerivation_eq_add
    (levelSpecialization Φ hΦ hΦs a) (levelParameter Φ hΦ hΦs a)
    (levelParameter_mem_center Φ hΦ hΦs a) (isLeftRegular_levelParameter Φ hΦ hΦs a)
    (exists_levelParameter_mul_eq_of_levelSpecialization_eq_zero Φ hΦ hΦs a)
    (isOpenQuotientMap_levelSpecialization Φ hΦ hΦs a) (isInducing_levelParameter_mul Φ hΦ hΦs a)
    _ (continuous_sugawaraOperHom hΦ hΦs h) (tendsto_sugawaraOperLift hΦ hΦs h)
    (levelSpecialization_sugawaraOperLift hΦ hΦs h) (continuous_smul_completedOperPoisson K _)
    (isPoissonHom_sugawaraOperHom hΦ hΦs h)
  obtain ⟨_, c, -, -, hc⟩ := hb ξ η
  exact ⟨c, by simpa using congrArg (Subtype.val : continuousDerivationLieAlgebra K Û → _) hc⟩

end Bracket

namespace MaurerCartanAction

variable {hΦ hΦs} {Γ : Type*} [Group Γ] {ρ : MaurerCartanAction Γ Φ}

/-- **The inner corrections for continuous differentials on opers.** At the critical level
`2 a Φ = κ_L`, let the group `M` fix the center of `Û` pointwise and act on currents by
automorphisms which commute with multiplication by the powers of `t`. For `g` in the commutator
subgroup of `M` and `ξ = ∑ⱼ f_j dq_j`, the sum `b (g, ξ)` of the divided changes of the lifts
`(6 / dim L) S_{-j-2}(ℏ)` is `∑ⱼ ψ (f_j) (6 / dim L) a⁻¹ c_j(g)`, where
`c_j(g) = a / 2 · Res(t^{-j-1} Φ(θ g, θ g) dt) - ι(t^{-j-1} θ g)`. -/
theorem hasSum_completedCorrection_sugawaraOperLift {M : Type*} [Group M] (f : M →* Γ)
    (hf : ∀ g (m : ℤ) u, ρ.toMonoidHom (f g) (HahnSeries.single m (1 : K) • u) =
      HahnSeries.single m (1 : K) • ρ.toMonoidHom (f g) u)
    (hfix : ∀ g, ∀ z ∈ Subalgebra.center K Û, ρ.completedEnvelopingAut hΦ hΦs a (f g) z = z)
    {g : M} (hg : g ∈ commutator M) (ξ : CompletedDifferential Unit K) :
    HasSum (fun p : Unit × ℤ ↦ (sugawaraOperHom hΦ hΦs h (CompletedDifferential.coeff p ξ) : Û) *
        ((6 / Module.finrank K L * a⁻¹ : K) • ρ.vectorFieldCorrection hΦ hΦs a (a / 2)
          (HahnSeries.single (-p.2 - 1) 1) (f g)))
      (ρ.completedCorrection (continuous_sugawaraOperHom hΦ hΦs h)
        (fun y ↦ hfix g _ (sugawaraOperHom hΦ hΦs h y).property) (tendsto_sugawaraOperLift hΦ hΦs h)
          (levelSpecialization_sugawaraOperLift hΦ hΦs h) ξ) := by
  refine (AlgHom.hasSum_completedDividedDifference _ _ _ _ _ _ _
    (continuous_sugawaraOperHom hΦ hΦs h) _ _ ξ).congr_fun fun p ↦ ?_
  have hp : -p.2 - 1 = -p.2 - 2 + 1 := by ring
  rw [hp, ← smul_smul, ← levelDividedDifference_deformedSugawaraMode h f (-p.2 - 2)
    (fun g ↦ hf g _) hfix hg, ← map_smul]
  -- the two arguments have the same underlying element `(6 / dim L) S_{-j-2}(ℏ)`
  congr 2

/-- **The series for `b (g, ξ)` converges.** For every group element `g` and every continuous
differential `ξ = ∑ⱼ f_j dq_j` on opers, the series `∑ⱼ ψ (f_j) (6 / dim L) a⁻¹ c_j(g)` converges in
`Û`, where `c_j(g) = a / 2 · Res(t^{-j-1} Φ(θ g, θ g) dt) - ι(t^{-j-1} θ g)`. The group need not fix
any central element. -/
theorem summable_sugawaraOperHom_coeff_mul_vectorFieldCorrection (g : Γ)
    (ξ : CompletedDifferential Unit K) :
    Summable fun p : Unit × ℤ ↦ (sugawaraOperHom hΦ hΦs h (CompletedDifferential.coeff p ξ) : Û) *
      ((6 / Module.finrank K L * a⁻¹ : K) • ρ.vectorFieldCorrection hΦ hΦs a (a / 2)
        (HahnSeries.single (-p.2 - 1) 1) g) := by
  have hidx : Tendsto (fun p : Unit × ℤ ↦ -p.2 - 1) (comap Prod.snd atBot) atTop :=
    (tendsto_atTop_add_const_right _ (-1) tendsto_neg_atBot_atTop).comp tendsto_comap
  have hm : Tendsto (fun p : Unit × ℤ ↦ (6 / Module.finrank K L * a⁻¹ : K) •
      ρ.vectorFieldCorrection hΦ hΦs a (a / 2) (HahnSeries.single (-p.2 - 1) 1) g)
        (comap Prod.snd atBot) (𝓝 0) := by
    simpa using ((ρ.tendsto_vectorFieldCorrection_single hΦ hΦs a (a / 2) g).comp
      hidx).const_smul (6 / Module.finrank K L * a⁻¹ : K)
  exact (CompletedDifferential.hasSum_centerLift _ (continuous_sugawaraOperHom hΦ hΦs h) hm
    ξ).summable

/-- **Conjugating the derivations of continuous differentials on opers.** At the critical level
`2 a Φ = κ_L`, let the monoid `M` fix `ψ y` for every function `y` on opers, and let it act on
currents by automorphisms which commute with multiplication by the powers of `t`. The derivation
`D_ξ = ∑ⱼ ψ (f_j) (6 / dim L) a⁻¹ t^{-j-1} d/dt` of `Û` satisfies `g ∘ D_ξ ∘ g⁻¹ = D_ξ + ad (b g)`
for the elements
`b g = ∑ⱼ ψ (f_j) (6 / dim L) a⁻¹ (a / 2 · Res(t^{-j-1} Φ(θ g, θ g) dt) - ι(t^{-j-1} θ g))`,
and `b (g g') = b g + g (b g')`. -/
theorem isInnerCorrection_completedLevelDividedDerivation_sugawaraOperLift {M : Type*} [Monoid M]
    (f : M →* Γ)
    (hf : ∀ g (m : ℤ) u, ρ.toMonoidHom (f g) (HahnSeries.single m (1 : K) • u) =
      HahnSeries.single m (1 : K) • ρ.toMonoidHom (f g) u)
    (hfix : ∀ g y, ρ.completedEnvelopingAut hΦ hΦs a (f g) (sugawaraOperHom hΦ hΦs h y) =
      sugawaraOperHom hΦ hΦs h y) (ξ : CompletedDifferential Unit K) :
    derivationLieAlgebra.IsInnerCorrection ((MulSemiringAction.toRingAut (Û ≃ₐ[K] Û) _).comp
        ((ρ.completedEnvelopingAut hΦ hΦs a).comp f))
      (completedLevelDividedDerivation (continuous_sugawaraOperHom hΦ hΦs h)
        (tendsto_sugawaraOperLift hΦ hΦs h) ξ : derivationLieAlgebra K Û)
      fun g ↦ ∑' p : Unit × ℤ,
        (sugawaraOperHom hΦ hΦs h (CompletedDifferential.coeff p ξ) : Û) *
          ((6 / Module.finrank K L * a⁻¹ : K) • ρ.vectorFieldCorrection hΦ hΦs a (a / 2)
            (HahnSeries.single (-p.2 - 1) 1) (f g)) := by
  refine .of_hasSum (δ := fun p : Unit × ℤ ↦ sugawaraOperHom hΦ hΦs h
      (CompletedDifferential.coeff p ξ) • ((6 / Module.finrank K L * a⁻¹ : K) •
        vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a (HahnSeries.single (-p.2 - 1) 1)))
    (fun g ↦ ρ.continuous_completedEnvelopingAut hΦ hΦs a (f g)) (fun p ↦ ?_) (fun y ↦ ?_)
    fun g ↦ (summable_sugawaraOperHom_coeff_mul_vectorFieldCorrection h (f g) ξ).hasSum
  · have hp := isInnerCorrection_vectorFieldCompletedEnvelopingDerivation (hΦ := hΦ) (hΦs := hΦs)
      (two_mul_half_smul_eq_of_smul_eq_killingForm h) f fun g ↦ hf g (-p.2 - 1)
    exact (hp.smul (by simp) _).center_smul _ fun g ↦ by simpa using hfix g _
  · simpa only [derivationLieAlgebra.center_smul_apply, SetLike.val_smul,
      LinearMap.smul_apply] using
      hasSum_completedLevelDividedDerivation_sugawaraOperLift hΦ hΦs h ξ y

end MaurerCartanAction

end Lift

/-! ### Loops which fix the center -/

section Loop

variable {K H : Type*} [Field K] [CommRing H] [HopfAlgebra K H]
  [Module.Finite K (Bialgebra.CotangentSpace K H)]
  [LieAlgebra.IsKilling K (Module.Dual K (Bialgebra.CotangentSpace K H))]
  {Φ : LinearMap.BilinForm K (Module.Dual K (Bialgebra.CotangentSpace K H))}
  {hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K H))} {hΦs : Φ.IsSymm} {a : K}
  (h : (2 * a) • Φ = killingForm K _)

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a

/-- **Conjugating the derivations of continuous differentials on opers by loops of a group `G`.** At
the critical level `2 a Φ = κ`, suppose that the loops of `G` which preserve `Φ` fix `ψ y` for every
function `y` on opers. The derivation `D_ξ = ∑ⱼ ψ (f_j) (6 / dim) a⁻¹ t^{-j-1} d/dt` of `Û`
satisfies `g ∘ D_ξ ∘ g⁻¹ = D_ξ + ad (b g)` for every such loop `g`, for the elements
`b g = ∑ⱼ ψ (f_j) (6 / dim) a⁻¹ (a / 2 · Res(t^{-j-1} Φ(dlog g, dlog g) dt) - ι(t^{-j-1} dlog g))`,
and `b (g g') = b g + g (b g')`. -/
theorem isInnerCorrection_completedLevelDividedDerivation_sugawaraOperLift_loop
    (hfix : ∀ g y, (loopMaurerCartanAction K H Φ).completedEnvelopingAut hΦ hΦs a g
      (sugawaraOperHom hΦ hΦs h y) = sugawaraOperHom hΦ hΦs h y)
    (ξ : CompletedDifferential Unit K) :
    derivationLieAlgebra.IsInnerCorrection ((MulSemiringAction.toRingAut (Û ≃ₐ[K] Û) _).comp
        ((loopMaurerCartanAction K H Φ).completedEnvelopingAut hΦ hΦs a))
      (completedLevelDividedDerivation (continuous_sugawaraOperHom hΦ hΦs h)
        (tendsto_sugawaraOperLift hΦ hΦs h) ξ : derivationLieAlgebra K Û)
      fun g ↦ ∑' p : Unit × ℤ,
        (sugawaraOperHom hΦ hΦs h (CompletedDifferential.coeff p ξ) : Û) *
          ((6 / Module.finrank K (Module.Dual K (Bialgebra.CotangentSpace K H)) * a⁻¹ : K) •
            (loopMaurerCartanAction K H Φ).vectorFieldCorrection hΦ hΦs a (a / 2)
              (HahnSeries.single (-p.2 - 1) 1) g) := by
  simpa only [MonoidHom.comp_id, MonoidHom.id_apply] using
    MaurerCartanAction.isInnerCorrection_completedLevelDividedDerivation_sugawaraOperLift h (.id _)
      (fun g m u ↦ by simp [loopAdjoint_smul]) hfix ξ

/-! For the divided changes of the lifts, suppose that the loops of `G` which preserve `Φ` form a
perfect group and fix the center of `Û` pointwise. -/

variable [Group.IsPerfect (Derivation.adjointFormStabilizer K⸨X⸩ Φ)]
  (hfix : ∀ g, ∀ z ∈ Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a),
    (loopMaurerCartanAction K H Φ).completedEnvelopingAut hΦ hΦs a g z = z)

/-- **The inner corrections for continuous differentials on opers, for loops of `G`.** At the
critical level `2 a Φ = κ`, for every loop `g` and `ξ = ∑ⱼ f_j dq_j`, the sum `b (g, ξ)` of the
divided changes of the lifts `(6 / dim) S_{-j-2}(ℏ)` is `∑ⱼ ψ (f_j) (6 / dim) a⁻¹ c_j(g)`, where
`c_j(g) = a / 2 · Res(t^{-j-1} Φ(dlog g, dlog g) dt) - ι(t^{-j-1} dlog g)`. -/
theorem hasSum_completedCorrection_sugawaraOperLift_loop
    (g : Derivation.adjointFormStabilizer K⸨X⸩ Φ) (ξ : CompletedDifferential Unit K) :
    HasSum (fun p : Unit × ℤ ↦ (sugawaraOperHom hΦ hΦs h (CompletedDifferential.coeff p ξ) : Û) *
        ((6 / Module.finrank K (Module.Dual K (Bialgebra.CotangentSpace K H)) * a⁻¹ : K) •
          (loopMaurerCartanAction K H Φ).vectorFieldCorrection hΦ hΦs a (a / 2)
            (HahnSeries.single (-p.2 - 1) 1) g))
      ((loopMaurerCartanAction K H Φ).completedCorrection (continuous_sugawaraOperHom hΦ hΦs h)
        (fun y ↦ hfix g _ (sugawaraOperHom hΦ hΦs h y).property) (tendsto_sugawaraOperLift hΦ hΦs h)
          (levelSpecialization_sugawaraOperLift hΦ hΦs h) ξ) :=
  MaurerCartanAction.hasSum_completedCorrection_sugawaraOperLift h (.id _)
    (fun g m u ↦ by simp [loopAdjoint_smul]) hfix Group.IsPerfect.mem_commutator ξ

/-- **The first-order change under loops of `G` of the ordered lift of a function on opers.** Let
`z` be a function on opers and let `w` be the element of `A_ℏ` obtained by substituting the lifts
`(6 / dim) S_{-j-2}(ℏ)` for the coordinates `q_j` in `z`, in decreasing order of `j`. It lifts the
central element `ψ z`. At the critical level a loop `g` changes `w`, to first order in `ℏ`, by `ℏ`
times `∑ⱼ ψ (∂z/∂q_j) (6 / dim) a⁻¹ c_j(g)`, where
`c_j(g) = a / 2 · Res(t^{-j-1} Φ(dlog g, dlog g) dt) - ι(t^{-j-1} dlog g)`. -/
theorem hasSum_levelDividedDifference_orderedLift_loop
    (g : Derivation.adjointFormStabilizer K⸨X⸩ Φ) (z : LaurentCoordinateAlgebra Unit K) :
    HasSum (fun p : Unit × ℤ ↦
        (sugawaraOperHom hΦ hΦs h (CompletedDifferential.coeff p (d Unit K z)) : Û) *
          ((6 / Module.finrank K (Module.Dual K (Bialgebra.CotangentSpace K H)) * a⁻¹ : K) •
            (loopMaurerCartanAction K H Φ).vectorFieldCorrection hΦ hΦs a (a / 2)
              (HahnSeries.single (-p.2 - 1) 1) g))
      (levelDividedDifference
        ((loopMaurerCartanAction K H Φ).levelDeformationAut hΦ hΦs a g).toAlgHom
        ⟨orderedLift (fun p ↦ (sugawaraOperLift hΦ hΦs h p : LevelDeformation Φ hΦ hΦs a))
            ((continuous_subtypeVal.tendsto' 0 0 (Subalgebra.coe_zero _)).comp
              (tendsto_sugawaraOperLift hΦ hΦs h)) z,
          MaurerCartanAction.mem_equalizer_levelDeformationAut_iff.2 <| by
            rw [levelSpecialization_orderedLift_sugawaraOperLift]
            exact hfix g _ (sugawaraOperHom hΦ hΦs h z).property⟩) := by
  rw [← MaurerCartanAction.completedCorrection_d]
  exact hasSum_completedCorrection_sugawaraOperLift_loop h hfix g _

end Loop

/-! ### Loops of the special linear group -/

section SpecialLinear

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
  {Φ : LinearMap.BilinForm K
    (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K n)))}
  {hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K n)))}
  {hΦs : Φ.IsSymm} {a : K} (h : (2 * a) • Φ = killingForm K _)

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a

/-- **The inner corrections for continuous differentials on opers, for loops of `SLₙ`.** At the
critical level `2 a Φ = κ`, for every loop `g` and `ξ = ∑ⱼ f_j dq_j`, the sum `b (g, ξ)` of the
divided changes of the lifts `(6 / dim) S_{-j-2}(ℏ)` is `∑ⱼ ψ (f_j) (6 / dim) a⁻¹ c_j(g)`, where
`c_j(g) = a / 2 · Res(t^{-j-1} Φ(dlog g, dlog g) dt) - ι(t^{-j-1} dlog g)`. -/
theorem hasSum_completedCorrection_sugawaraOperLift_specialLinear
    (g : Derivation.adjointFormStabilizer K⸨X⸩ Φ) (ξ : CompletedDifferential Unit K) :
    HasSum (fun p : Unit × ℤ ↦ (sugawaraOperHom hΦ hΦs h (CompletedDifferential.coeff p ξ) : Û) *
        ((6 / Module.finrank K (Module.Dual K (Bialgebra.CotangentSpace K
          (coordinateHopfAlgebra K n))) * a⁻¹ : K) •
            (loopMaurerCartanAction K _ Φ).vectorFieldCorrection hΦ hΦs a (a / 2)
              (HahnSeries.single (-p.2 - 1) 1) g))
      ((loopMaurerCartanAction K _ Φ).completedCorrection (continuous_sugawaraOperHom hΦ hΦs h)
        (fun y ↦ completedEnvelopingAut_specialLinear_apply_eq_self_of_mem_center hΦ hΦs a g
          (sugawaraOperHom hΦ hΦs h y).property) (tendsto_sugawaraOperLift hΦ hΦs h)
            (levelSpecialization_sugawaraOperLift hΦ hΦs h) ξ) :=
  have := isPerfect_adjointFormStabilizer_specialLinear hΦ K
  hasSum_completedCorrection_sugawaraOperLift_loop h
    (fun g _ ↦ completedEnvelopingAut_specialLinear_apply_eq_self_of_mem_center hΦ hΦs a g) g ξ

/-- **Conjugating the derivations of continuous differentials on opers by loops of `SLₙ`.** At the
critical level the derivation `D_ξ = ∑ⱼ ψ (f_j) (6 / dim) a⁻¹ t^{-j-1} d/dt` of `Û` satisfies
`g ∘ D_ξ ∘ g⁻¹ = D_ξ + ad (b g)` for every loop `g`, for the elements
`b g = ∑ⱼ ψ (f_j) (6 / dim) a⁻¹ (a / 2 · Res(t^{-j-1} Φ(dlog g, dlog g) dt) - ι(t^{-j-1} dlog g))`,
and `b (g g') = b g + g (b g')`. -/
theorem isInnerCorrection_completedLevelDividedDerivation_sugawaraOperLift_specialLinear
    (ξ : CompletedDifferential Unit K) :
    derivationLieAlgebra.IsInnerCorrection ((MulSemiringAction.toRingAut (Û ≃ₐ[K] Û) _).comp
        ((loopMaurerCartanAction K _ Φ).completedEnvelopingAut hΦ hΦs a))
      (completedLevelDividedDerivation (continuous_sugawaraOperHom hΦ hΦs h)
        (tendsto_sugawaraOperLift hΦ hΦs h) ξ : derivationLieAlgebra K Û)
      fun g ↦ ∑' p : Unit × ℤ,
        (sugawaraOperHom hΦ hΦs h (CompletedDifferential.coeff p ξ) : Û) *
          ((6 / Module.finrank K (Module.Dual K (Bialgebra.CotangentSpace K
            (coordinateHopfAlgebra K n))) * a⁻¹ : K) •
              (loopMaurerCartanAction K _ Φ).vectorFieldCorrection hΦ hΦs a (a / 2)
                (HahnSeries.single (-p.2 - 1) 1) g) :=
  isInnerCorrection_completedLevelDividedDerivation_sugawaraOperLift_loop h
    (fun g y ↦ completedEnvelopingAut_specialLinear_apply_eq_self_of_mem_center hΦ hΦs a g
      (sugawaraOperHom hΦ hΦs h y).property) ξ

/-- **The first-order change under loops of `SLₙ` of the ordered lift of a function on opers.** Let
`z` be a function on opers and let `w` be the element of `A_ℏ` obtained by substituting the lifts
`(6 / dim) S_{-j-2}(ℏ)` for the coordinates `q_j` in `z`, in decreasing order of `j`. It lifts the
central element `ψ z`. At the critical level a loop `g` changes `w`, to first order in `ℏ`, by `ℏ`
times `∑ⱼ ψ (∂z/∂q_j) (6 / dim) a⁻¹ c_j(g)`, where
`c_j(g) = a / 2 · Res(t^{-j-1} Φ(dlog g, dlog g) dt) - ι(t^{-j-1} dlog g)`. -/
theorem hasSum_levelDividedDifference_orderedLift_specialLinear
    (g : Derivation.adjointFormStabilizer K⸨X⸩ Φ) (z : LaurentCoordinateAlgebra Unit K) :
    HasSum (fun p : Unit × ℤ ↦
        (sugawaraOperHom hΦ hΦs h (CompletedDifferential.coeff p (d Unit K z)) : Û) *
          ((6 / Module.finrank K (Module.Dual K (Bialgebra.CotangentSpace K
            (coordinateHopfAlgebra K n))) * a⁻¹ : K) •
              (loopMaurerCartanAction K _ Φ).vectorFieldCorrection hΦ hΦs a (a / 2)
                (HahnSeries.single (-p.2 - 1) 1) g))
      (levelDividedDifference
        ((loopMaurerCartanAction K _ Φ).levelDeformationAut hΦ hΦs a g).toAlgHom
        ⟨orderedLift (fun p ↦ (sugawaraOperLift hΦ hΦs h p : LevelDeformation Φ hΦ hΦs a))
            ((continuous_subtypeVal.tendsto' 0 0 (Subalgebra.coe_zero _)).comp
              (tendsto_sugawaraOperLift hΦ hΦs h)) z,
          MaurerCartanAction.mem_equalizer_levelDeformationAut_iff.2 <| by
            rw [levelSpecialization_orderedLift_sugawaraOperLift]
            exact completedEnvelopingAut_specialLinear_apply_eq_self_of_mem_center hΦ hΦs a g
              (sugawaraOperHom hΦ hΦs h z).property⟩) :=
  have := isPerfect_adjointFormStabilizer_specialLinear hΦ K
  hasSum_levelDividedDifference_orderedLift_loop h
    (fun g _ ↦ completedEnvelopingAut_specialLinear_apply_eq_self_of_mem_center hΦ hΦs a g) g z

end SpecialLinear

end TauCeti.CurrentAlgebra
