/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.DerivationExtension.LieRinehart
public import TauCeti.Algebra.Lie.Current.LevelDeformation.CompletedDifferential
public import TauCeti.Algebra.Lie.Current.Sugawara.CompletedDifferential
public import TauCeti.Algebra.Lie.Current.Sugawara.OperCharacter
import TauCeti.Algebra.Module.Basic

/-!
# Continuous differentials on opers and self-extensions at the critical level

Let `L` be a finite-dimensional Lie algebra over a field `K` with nondegenerate Killing form `κ_L`,
and let `Û` be the completed enveloping algebra at the critical level `2 a Φ = κ_L`, with center
`Z`. The homomorphism `ψ` from the functions on `PGL₂`-opers to `Z`
(`TauCeti.CurrentAlgebra.sugawaraOperHom`) is a Poisson map for `-(6 / (a dim L))` times the bracket
of the functions on opers. So the morphism `θ` is defined on all the continuous differentials
`ξ = ∑ f_j dq_j` on the space of opers, with values in the continuous outer derivations of `Û`
(`TauCeti.CurrentAlgebra.sugawaraOuterDerivationHom`), and `θ (dq_j)` is the class of a multiple of
the Witt vector field `t^{-j-1} d/dt`.

**The anchor.** A continuous differential `ξ` has a value `ξ(q)` at the oper with coordinate `q`,
which is a Laurent series. For a continuous character `χ` of `Z`, let `q_χ` be the coordinate of its
oper. If the derivation `D` represents `θ ξ`, then the first-order motion of `χ` along `D` replaces
`q_χ` by `q_χ + ε P_(q_χ)(v)` with `v = -(6 / (a dim L)) ξ(q_χ)`, where
`P_q(v) = v q' + 2 v' q - (1/2) v'''`. These vectors are tangent to the gauge classes of opers. If
`K` has characteristic zero and the Segal--Sugawara modes topologically generate `Z`, the same
formula describes the motion of the character `χ_q` of an oper over any commutative `K`-algebra `S`
along `e D`, for a scalar `e ∈ S` of square zero.

**Self-extensions.** For a discrete `Û`-module `M`, the differential `ξ` has a class in
`Ext¹(M, M)`, the class of the self-extension `E_D(M)`. If `Z` acts on `M ≠ 0` by `χ` and
`P_(q_χ)(v) ≠ 0`, this class is not zero.

## Main definitions

* `TauCeti.CurrentAlgebra.sugawaraOuterDerivationHom`: the morphism `θ` on the continuous
  differentials of the space of opers.

## Main results

* `TauCeti.CurrentAlgebra.sugawaraOuterDerivationHom_ofCompletedDifferential`: a derivation which
  represents `θ ξ`.
* `TauCeti.CurrentAlgebra.mkQ_lie_eq_sugawaraOuterDerivationHom`: a derivation which represents
  `θ [ξ, η]`.
* `TauCeti.CurrentAlgebra.sugawaraOuterDerivationHom_completedD_coord`: the value at `dq_j`.
* `TauCeti.CurrentAlgebra.characterDeformation_comp_sugawaraOperHom_of_mkQ_eq`: the first-order
  motion of a central character along `θ ξ`.
* `TauCeti.CurrentAlgebra.exists_forall_characterDeformation_comp_sugawaraOperHom_eq`: every vector
  `P_(q_χ)(v)` is the motion of `χ` along some `θ ξ`.
* `TauCeti.CurrentAlgebra.exists_pointGauge_operTangent_eq_of_mkQ_eq`: this motion is a gauge
  transformation of the oper.
* `TauCeti.CurrentAlgebra.firstOrderCharacter_operCentralCharacter_of_mkQ_eq`: the motion of the
  character of an oper over a commutative `K`-algebra.
* `TauCeti.CurrentAlgebra.operLieDeriv_eq_zero_of_centralCharacterModules_derivationExtension`: a
  necessary condition for the self-extension `E_D(M)` to have the central character `χ`.
* `TauCeti.CurrentAlgebra.operLieDeriv_eq_zero_of_selfExtClass_eq_zero`: a necessary condition for
  the vanishing of the class of `ξ` in `Ext¹(M, M)`.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §7.4.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §8.3, for the Poisson structures on the center and on opers.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian
open scoped LaurentSeries
open TauCeti.LaurentCoordinateAlgebra TauCeti.ProjectiveGeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] ModuleCat.Algebra.instLinear TauCeti.instLinearCenterDiscreteModules

namespace TauCeti.CurrentAlgebra

universe u v w

variable {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.IsKilling K L] [Invertible (2 : K)]
  {Φ : LinearMap.BilinForm K L} (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) {a : K}
  (h : (2 * a) • Φ = killingForm K L)

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a

-- the bracket on the functions on opers for which `sugawaraOperHom` is a Poisson map
local notation "ρ" => -(6 / (a * Module.finrank K L)) • completedOperPoisson K
local notation "hρ" =>
  continuous_smul_completedOperPoisson K (-(6 / (a * Module.finrank K L)))

/-- **The morphism `θ` at the critical level on the continuous differentials of the space of
opers.** It is the morphism of Lie–Rinehart algebras over
`TauCeti.CurrentAlgebra.sugawaraOperHom` which sends the differential `dq_j` of a coordinate to the
class of `(6 / dim L) a⁻¹ t^{-j-1} d/dt`. -/
def sugawaraOuterDerivationHom :
    LieRinehartAlgebra.Hom (sugawaraOperHom hΦ hΦs h)
      (PoissonBracket.CompletedCotangent ρ hρ) (ContinuousOuterDerivation K Û) :=
  completedCotangentToOuterDerivation (continuous_sugawaraOperHom hΦ hΦs h)
    hρ (isPoissonHom_sugawaraOperHom hΦ hΦs h)

/-- The morphism `θ` on the continuous differentials of the space of opers is continuous. -/
theorem continuous_sugawaraOuterDerivationHom :
    Continuous (sugawaraOuterDerivationHom hΦ hΦs h) :=
  continuous_completedCotangentToOuterDerivation ..

/-- The value of `θ` at the differential of a function `f` on opers is its value on the algebraic
differential of the central element `ψ f`. -/
@[simp]
theorem sugawaraOuterDerivationHom_completedD (f : LaurentCoordinateAlgebra Unit K) :
    sugawaraOuterDerivationHom hΦ hΦs h (PoissonBracket.completedD ρ hρ f) =
      centerCotangentToOuterDerivation Φ hΦ hΦs a
        ((completedCenterPoissonBracket Φ hΦ hΦs a).d (sugawaraOperHom hΦ hΦs h f)) :=
  completedCotangentToOuterDerivation_completedD ..

/-- **A representative of `θ ξ`** for a continuous differential `ξ` on the space of opers: the
derivation attached to `ξ` by the lifts of the normalized Sugawara modes to the level
deformation. -/
theorem sugawaraOuterDerivationHom_ofCompletedDifferential (ξ : CompletedDifferential Unit K) :
    sugawaraOuterDerivationHom hΦ hΦs h (PoissonBracket.ofCompletedDifferential ρ hρ ξ) =
      LieIdeal.mkQ _ (completedLevelDividedDerivation (continuous_sugawaraOperHom hΦ hΦs h)
        (tendsto_sugawaraOperLift hΦ hΦs h) ξ) := by
  rw [sugawaraOuterDerivationHom, completedCotangentToOuterDerivation_eq_mkQ _ _ _ _
    (levelSpecialization_sugawaraOperLift hΦ hΦs h), ContinuousLinearEquiv.symm_apply_apply]

/-- If `D` and `E` represent `θ ξ` and `θ η`, their commutator represents `θ [ξ, η]`. -/
theorem mkQ_lie_eq_sugawaraOuterDerivationHom {ξ η : CompletedDifferential Unit K}
    {D E : continuousDerivationLieAlgebra K Û}
    (hD : (LieIdeal.mkQ _ D : ContinuousOuterDerivation K Û) =
      sugawaraOuterDerivationHom hΦ hΦs h (PoissonBracket.ofCompletedDifferential ρ hρ ξ))
    (hE : (LieIdeal.mkQ _ E : ContinuousOuterDerivation K Û) =
      sugawaraOuterDerivationHom hΦ hΦs h (PoissonBracket.ofCompletedDifferential ρ hρ η)) :
    (LieIdeal.mkQ _ ⁅D, E⁆ : ContinuousOuterDerivation K Û) =
      sugawaraOuterDerivationHom hΦ hΦs h (PoissonBracket.ofCompletedDifferential ρ hρ
        ((ρ).completedKoszulBracket hρ ξ η)) := by
  rw [LieHom.map_lie, hD, hE, ← LieHom.map_lie,
    PoissonBracket.ofCompletedDifferential_lie_ofCompletedDifferential]

/-- **The value of `θ` at `dq_j`** is the class of the completed Witt vector field
`t^{-j-1} d/dt`, up to the scalar `(6 / dim L) a⁻¹`. -/
theorem sugawaraOuterDerivationHom_completedD_coord (j : ℤ) :
    sugawaraOuterDerivationHom hΦ hΦs h (PoissonBracket.completedD ρ hρ (coord () j)) =
      (6 / Module.finrank K L * a⁻¹ : K) •
        LieIdeal.mkQ _ (⟨vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a
          (HahnSeries.single (-j - 1) 1), mem_continuousDerivationLieAlgebra.2
            (continuous_vectorFieldCompletedEnvelopingDerivation ..)⟩ :
              continuousDerivationLieAlgebra K Û) := by
  rw [sugawaraOuterDerivationHom_completedD, sugawaraOperHom_coord, Derivation.map_smul, mul_smul,
    show -j - 1 = -j - 2 + 1 by ring, ← centerCotangentToOuterDerivation_d_criticalSugawaraMode]
  exact map_smul _ _ _

/-! ### The anchor -/

section Anchor

variable [TopologicalSpace K] [DiscreteTopology K]
  (χ : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] K) (hχ : Continuous χ)

/-- The value at the character `χ` of the anchor of `ξ`, on the functions on opers, is the
derivative in the direction of `P_(q_χ)(-(6 / (a dim L)) ξ(q_χ))`. -/
theorem apply_sugawaraOperHom_lie_ofCompletedDifferential (ξ : CompletedDifferential Unit K)
    (g : LaurentCoordinateAlgebra Unit K) :
    χ (sugawaraOperHom hΦ hΦs h ⁅PoissonBracket.ofCompletedDifferential ρ hρ ξ, g⁆) =
      (evalFirstOrder (fun _ ↦ sugawaraOperCoordinate h χ hχ)
        (fun _ ↦ operLieDeriv (-(6 / (a * Module.finrank K L)) •
          ξ.valueAt (fun _ ↦ sugawaraOperCoordinate h χ hχ) (exists_isPoleBound _) ())
            (sugawaraOperCoordinate h χ hχ)) (exists_isPoleBound _) (exists_isPoleBound _)
              g).snd := by
  rw [← AlgHom.comp_apply, comp_sugawaraOperHom hΦ hΦs h χ hχ,
    PoissonBracket.ofCompletedDifferential_lie, eval_completedSharp_smul_completedOperPoisson,
    Algebra.algebraMap_self_apply]

/-- **The anchor of a continuous differential in oper coordinates.** Let `D` be a continuous
derivation of `Û` representing `θ ξ`. The first-order motion of the character `χ` along `D`,
restricted to the functions on opers, is evaluation at `q_χ + ε P_(q_χ)(v)`, where `v` is the
multiple `-(6 / (a dim L)) ξ(q_χ)` of the value of `ξ` at `q_χ`. For `ξ = df` this value is the
gradient of `f` (`CompletedDifferential.valueAt_d`). -/
theorem characterDeformation_comp_sugawaraOperHom_of_mkQ_eq
    {ξ : CompletedDifferential Unit K} {D : continuousDerivationLieAlgebra K Û}
    (hD : (LieIdeal.mkQ _ D : ContinuousOuterDerivation K Û) =
      sugawaraOuterDerivationHom hΦ hΦs h (PoissonBracket.ofCompletedDifferential ρ hρ ξ)) :
    (derivationLieAlgebra.characterDeformation (D : derivationLieAlgebra K Û) χ).comp
        (sugawaraOperHom hΦ hΦs h) =
      evalFirstOrder (fun _ ↦ sugawaraOperCoordinate h χ hχ)
        (fun _ ↦ operLieDeriv (-(6 / (a * Module.finrank K L)) •
          ξ.valueAt (fun _ ↦ sugawaraOperCoordinate h χ hχ) (exists_isPoleBound _) ())
            (sugawaraOperCoordinate h χ hχ)) (exists_isPoleBound _) (exists_isPoleBound _) :=
  characterDeformation_comp_sugawaraOperHom_eq_evalFirstOrder hΦ hΦs h χ hχ fun g ↦ by
    rw [LieRinehartAlgebra.Hom.snd_characterDeformation_of_mkQ_eq hD,
      apply_sugawaraOperHom_lie_ofCompletedDifferential hΦ hΦs h χ hχ]

/-- **Every vector `P_(q_χ)(v)` is a motion of the central character `χ`.** Let `dim L` be nonzero
in `K`. For every Laurent series `v` there is a continuous differential `ξ` on the space of opers
such that the first-order motion of `χ` along every derivation which represents `θ ξ`, restricted to
the functions on opers, is evaluation at `q_χ + ε P_(q_χ)(v)`. -/
theorem exists_forall_characterDeformation_comp_sugawaraOperHom_eq
    (hL : (Module.finrank K L : K) ≠ 0) (v : K⸨X⸩) :
    ∃ ξ : CompletedDifferential Unit K, ∀ D : continuousDerivationLieAlgebra K Û,
      (LieIdeal.mkQ _ D : ContinuousOuterDerivation K Û) =
          sugawaraOuterDerivationHom hΦ hΦs h (PoissonBracket.ofCompletedDifferential ρ hρ ξ) →
        (derivationLieAlgebra.characterDeformation (D : derivationLieAlgebra K Û) χ).comp
            (sugawaraOperHom hΦ hΦs h) =
          evalFirstOrder (fun _ ↦ sugawaraOperCoordinate h χ hχ)
            (fun _ ↦ operLieDeriv v (sugawaraOperCoordinate h χ hχ))
            (exists_isPoleBound _) (exists_isPoleBound _) := by
  obtain ⟨w, hw⟩ : ∃ w : K⸨X⸩,
      operLieDeriv (-(6 / (a * Module.finrank K L)) • w) (sugawaraOperCoordinate h χ hχ) =
        operLieDeriv v (sugawaraOperCoordinate h χ hχ) := by
    by_cases h3 : (3 : K) = 0
    · -- in characteristic three `q_χ` and the third derivative of `v` vanish, so `P_(q_χ)(v) = 0`
      have h6 : (6 : K) = 0 := by linear_combination 2 * h3
      refine ⟨0, ?_⟩
      simp [sugawaraOperCoordinate_eq_zero_of_three_eq_zero h hχ h3, operLieDeriv_def,
        LaurentSeries.lieDerivForm_apply, LaurentSeries.derivative_iterate, Nat.factorial,
        ← Nat.cast_smul_eq_nsmul K, h6]
    · have : Nontrivial L := Module.nontrivial_of_finrank_pos (R := K)
        (Nat.pos_of_ne_zero fun h0 ↦ hL (by rw [h0, Nat.cast_zero]))
      have h2 := two_mul_ne_zero_of_smul_eq_killingForm h
      have h6 : (6 : K) ≠ 0 := by
        rw [show (6 : K) = 2 * 3 by norm_num]
        exact mul_ne_zero (left_ne_zero_of_mul h2) h3
      exact ⟨_, by rw [smul_inv_smul₀ (neg_ne_zero.2 (div_ne_zero h6
        (mul_ne_zero (right_ne_zero_of_mul h2) hL)))]⟩
  obtain ⟨ξ, hξ⟩ := CompletedDifferential.valueAt_surjective
    (exists_isPoleBound fun _ : Unit ↦ sugawaraOperCoordinate h χ hχ) fun _ ↦ w
  refine ⟨ξ, fun D hD ↦ ?_⟩
  rw [characterDeformation_comp_sugawaraOperHom_of_mkQ_eq hΦ hΦs h χ hχ hD]
  simp only [hξ, hw]

/-- **The first-order motion of a central character along `θ ξ` is isomonodromic.** Let `D` be a
continuous derivation of `Û` representing `θ ξ`. The first-order motion of the character `χ` along
`D` is a character with values in the dual numbers. Its oper over the dual numbers is gauge
equivalent to the constant deformation of the oper of `χ`. -/
theorem exists_pointGauge_operTangent_eq_of_mkQ_eq
    {ξ : CompletedDifferential Unit K} {D : continuousDerivationLieAlgebra K Û}
    (hD : (LieIdeal.mkQ _ D : ContinuousOuterDerivation K Û) =
      sugawaraOuterDerivationHom hΦ hΦs h (PoissonBracket.ofCompletedDifferential ρ hρ ξ)) :
    ∃ q : (DualNumber K)⸨X⸩,
      (∀ j, q.coeff j =
        derivationLieAlgebra.characterDeformation (D : derivationLieAlgebra K Û) χ
          (sugawaraOperHom hΦ hΦs h (coord () j))) ∧
      ∃ g : GL (Fin 2) (DualNumber K)⸨X⸩,
        (laurentSeriesAlgebraDerivation (DualNumber K)).pointGauge (pointOfMatrix 2 g)
            (operTangent (DualNumber K) (HahnSeries.mapRingHom (TrivSqZeroExt.inlHom K K)
              (sugawaraOperCoordinate h χ hχ))) =
          operTangent (DualNumber K) q :=
  exists_pointGauge_operTangent_eq_of_characterDeformation_comp_eq hΦ hΦs h χ hχ
    (characterDeformation_comp_sugawaraOperHom_of_mkQ_eq hΦ hΦs h χ hχ hD)

end Anchor

section OperCharacter

variable {hΦ hΦs} [CharZero K] [Nontrivial L]
  (hs : Function.Surjective (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h))
  {S : Type*} [CommRing S] [Algebra K S] (e : S) (he : e * e = 0)

/-- **The motion of the character of an oper.** Let `D` represent `θ ξ`, and let `e` be a scalar of
square zero. The motion `χ_q + e (χ_q ∘ D)` of the central character of the oper `q` is the
character of the oper `q + e P_q(v)`, where `v = -(6 / (a dim L)) ξ(q)`. -/
theorem firstOrderCharacter_operCentralCharacter_of_mkQ_eq [Invertible (2 : S)] (q : S⸨X⸩)
    {ξ : CompletedDifferential Unit K} {D : continuousDerivationLieAlgebra K Û}
    (hD : (LieIdeal.mkQ _ D : ContinuousOuterDerivation K Û) =
      sugawaraOuterDerivationHom hΦ hΦs h (PoissonBracket.ofCompletedDifferential ρ hρ ξ)) :
    (derivationLieAlgebra.restrictCenter K Û D).firstOrderCharacter e he
        (operCentralCharacter h hs q) =
      operCentralCharacter h hs (q + HahnSeries.C e *
        operLieDeriv (algebraMap K S (-(6 / (a * Module.finrank K L))) •
          ξ.valueAt (fun _ ↦ q) (exists_isPoleBound _) ()) q) := by
  ext z
  obtain ⟨x, rfl⟩ := (sugawaraOperEquiv h hs).surjective z
  rw [Derivation.firstOrderCharacter_apply, sugawaraOperEquiv_apply,
    LieRinehartAlgebra.Hom.restrictCenter_of_mkQ_eq hD, operCentralCharacter_sugawaraOperHom,
    operCentralCharacter_sugawaraOperHom, operCentralCharacter_sugawaraOperHom,
    PoissonBracket.ofCompletedDifferential_lie, eval_completedSharp_smul_completedOperPoisson,
    eval_add_C_mul (exists_isPoleBound _) (exists_isPoleBound _) he]

end OperCharacter

/-! ### The extension classes -/

section SelfExtension

variable [TopologicalSpace K] [DiscreteTopology K]
  {χ : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] K} (hχ : Continuous χ)

/-- **A self-extension which keeps the central character.** Let `D` be a continuous
derivation of `Û` representing `θ ξ`, and `M` a nonzero module. If the center of `Û` acts on the
self-extension `E_D(M)`, and hence on its quotient `M`, by the continuous character `χ`, then the
tangent vector `P_(q_χ)(-(6 / (a dim L)) ξ(q_χ))` to the space of opers is zero. -/
theorem operLieDeriv_eq_zero_of_centralCharacterModules_derivationExtension
    {M : ModuleCat.{w} Û} [Nontrivial M] {ξ : CompletedDifferential Unit K}
    {D : continuousDerivationLieAlgebra K Û}
    (hD : (LieIdeal.mkQ _ D : ContinuousOuterDerivation K Û) =
      sugawaraOuterDerivationHom hΦ hΦs h (PoissonBracket.ofCompletedDifferential ρ hρ ξ))
    (hDM : centralCharacterModules χ
      (ModuleCat.of Û (DerivationExtension (D : derivationLieAlgebra K Û) M))) :
    operLieDeriv (-(6 / (a * Module.finrank K L)) •
      ξ.valueAt (fun _ ↦ sugawaraOperCoordinate h χ hχ) (exists_isPoleBound _) ())
        (sugawaraOperCoordinate h χ hχ) = 0 := by
  have : Epi (ModuleCat.ofHom (DerivationExtension.sndHom (D : derivationLieAlgebra K Û) M)) :=
    (ModuleCat.epi_iff_surjective _).2 (DerivationExtension.sndHom_surjective _ _)
  have hM : centralCharacterModules χ M := (centralCharacterModules χ).prop_of_epi
    (ModuleCat.ofHom (DerivationExtension.sndHom (D : derivationLieAlgebra K Û) M)) hDM
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  ext j
  have h0 := (DerivationExtension.centralCharacterModules_derivationExtension_iff hM).1 hDM
    (sugawaraOperHom hΦ hΦs h (coord () j)) m
  rw [LieRinehartAlgebra.Hom.restrictCenter_of_mkQ_eq hD,
    apply_sugawaraOperHom_lie_ofCompletedDifferential hΦ hΦs h χ hχ, evalFirstOrder_coord,
    algebraMap_smul_eq_zero_iff] at h0
  simpa using h0.resolve_right hm

/-- **Nonvanishing of the self-extensions along moving characters.** Let the center of `Û` act on a
nonzero discrete module `M` by the continuous character `χ`. If the class of `ξ` in `Ext¹(M, M)` is
zero, then the tangent vector `P_(q_χ)(-(6 / (a dim L)) ξ(q_χ))` to the space of opers is zero. -/
theorem operLieDeriv_eq_zero_of_selfExtClass_eq_zero
    {M : (discreteModules.{max u v w} Û).FullSubcategory} [Nontrivial M.obj]
    (hM : centralCharacterModules χ M.obj) {ξ : CompletedDifferential Unit K}
    (hξ : (sugawaraOuterDerivationHom hΦ hΦs h).selfExtClass M
      (PoissonBracket.ofCompletedDifferential ρ hρ ξ) = 0) :
    operLieDeriv (-(6 / (a * Module.finrank K L)) •
      ξ.valueAt (fun _ ↦ sugawaraOperCoordinate h χ hχ) (exists_isPoleBound _) ())
        (sugawaraOperCoordinate h χ hχ) = 0 := by
  obtain ⟨D, hD⟩ := LieIdeal.surjective_mkQ _ (sugawaraOuterDerivationHom hΦ hΦs h
    (PoissonBracket.ofCompletedDifferential ρ hρ ξ))
  rw [LieRinehartAlgebra.Hom.selfExtClass_eq_extClass _ hD] at hξ
  exact operLieDeriv_eq_zero_of_centralCharacterModules_derivationExtension hΦ hΦs h hχ hD
    ((DerivationExtension.centralCharacterModules_derivationExtension_iff hM).2
      (DerivationExtension.restrictCenter_smul_eq_zero_of_extClass_eq_zero hM _ hξ))

end SelfExtension

end TauCeti.CurrentAlgebra
