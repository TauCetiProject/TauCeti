/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Sugawara.Anchor.Basic
public import TauCeti.Algebra.Lie.Current.Sugawara.FeiginFrenkel
import TauCeti.Algebra.Module.Basic

/-!
# The anchor and the self-extensions for `sl₂` at the critical level

Let `K` be a field of characteristic zero and let `Û` be the completed enveloping algebra of `sl₂`
at the critical level `2 a Φ = κ`, with center `Z`. By the theorem of Feigin and Frenkel, `Z` is the
algebra of functions on `PGL₂`-opers, and its continuous characters are the characters `χ_q` of the
Laurent series `q`. So the results on the anchor of
`TauCeti.CurrentAlgebra.sugawaraOuterDerivationHom` determine the first-order motions of the central
characters on all of `Z`.

Let `ξ` be a continuous differential on the space of opers, with the value `ξ(q)` at `q`, and let
the derivation `D` represent `θ ξ`. Then `χ_q + ε χ_q ∘ D` is the character of `q + ε P_q(v)` with
`v = -(2 / a) ξ(q)` and `P_q(v) = v q' + 2 v' q - (1/2) v'''`. Every Laurent series `v` occurs, so
the vectors `P_q(v)` are exactly the first-order motions of `χ_q` along `θ`.

Let `Z` act on the nonzero discrete module `M` by `χ_q`. The center acts on the self-extension
`E_D(M)` by `χ_q` exactly when `P_q(ξ(q)) = 0`, and if `P_q(ξ(q)) ≠ 0` then the class of `E_D(M)` in
`Ext¹(M, M)` is not zero.

## Main results

* `TauCeti.CurrentAlgebra.sugawaraOperHom_slTwo_apply`: for `sl₂` the homomorphism `ψ` from the
  functions on opers to the critical center is the inverse of the Feigin--Frenkel isomorphism.
* `TauCeti.CurrentAlgebra.characterDeformation_slTwoCentralCharacterEquiv_of_mkQ_eq`: the
  first-order motion of `χ_q` along `θ ξ`.
* `TauCeti.CurrentAlgebra.exists_characterDeformation_slTwoCentralCharacterEquiv_eq`: every vector
  `P_q(v)` is the motion of `χ_q` along some `θ ξ`.
* `TauCeti.CurrentAlgebra.centralCharacterModules_slTwo_derivationExtension_iff`: the self-extension
  `E_D(M)` has the central character `χ_q` exactly when `P_q(ξ(q)) = 0`.
* `TauCeti.CurrentAlgebra.selfExtClass_slTwo_ne_zero`: if `P_q(ξ(q)) ≠ 0`, the class of `ξ` in
  `Ext¹(M, M)` is not zero.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §7.4.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §4.3 and §8.3.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian LieAlgebra
open scoped LaurentSeries
open LieAlgebra.SpecialLinear (sl)
open TauCeti.LaurentCoordinateAlgebra TauCeti.ProjectiveGeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] ModuleCat.Algebra.instLinear TauCeti.instLinearCenterDiscreteModules

namespace TauCeti.CurrentAlgebra

universe u w

variable {K : Type u} [Field K] [CharZero K] [Invertible (2 : K)]
  {Φ : LinearMap.BilinForm K (sl (Fin 2) K)} (hΦ : Φ.lieInvariant (sl (Fin 2) K)) (hΦs : Φ.IsSymm)
  {a : K} (h : (2 * a) • Φ = killingForm K (sl (Fin 2) K))

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a

local notation "ρ" => -(6 / (a * Module.finrank K (sl (Fin 2) K))) • completedOperPoisson K
local notation "hρ" =>
  continuous_smul_completedOperPoisson K (-(6 / (a * Module.finrank K (sl (Fin 2) K))))

/-! ### Comparison with the Feigin--Frenkel isomorphism -/

omit [Invertible (2 : K)] in
/-- **For `sl₂` the homomorphism from the functions on opers to the critical center is the inverse
of the Feigin--Frenkel isomorphism.** -/
theorem sugawaraOperHom_slTwo_apply (f : LaurentCoordinateAlgebra Unit K) :
    sugawaraOperHom hΦ hΦs h f = (slTwoFeiginFrenkelEquiv h).symm f := by
  refine AlgHom.congr_fun (φ₂ := ((slTwoFeiginFrenkelEquiv h).symm : _ →ₐ[K] _))
    (algHom_ext_of_continuous (continuous_sugawaraOperHom hΦ hΦs h)
      (slTwoFeiginFrenkelEquiv h).symm.continuous fun _ j ↦ Subtype.ext ?_) f
  have hmode : ((slTwoFeiginFrenkelEquiv h).symm (coord () j) : Û) =
      slTwoSugawaraMode Φ hΦ hΦs a (-j - 2) := by rw [slTwoFeiginFrenkelEquiv_symm_coord]
  rw [sugawaraOperHom_coord, SetLike.val_smul, coe_criticalSugawaraMode,
    Module.finrank_eq_card_basis (slFinTwoBasis K), Fintype.card_fin]
  refine Eq.trans ?_ hmode.symm
  rw [slTwoSugawaraMode_eq_two_smul]
  norm_num

/-! ### The motions of the central characters -/

variable [TopologicalSpace K] [DiscreteTopology K] (q : K⸨X⸩)

omit [Invertible (2 : K)] in
/-- The oper of the central character attached to `q` has the coordinate `q`. -/
@[simp]
theorem sugawaraOperCoordinate_slTwoCentralCharacterEquiv :
    sugawaraOperCoordinate h (slTwoCentralCharacterEquiv (hΦ := hΦ) (hΦs := hΦs) h K q).val
      (slTwoCentralCharacterEquiv h K q).property = q := by
  ext j
  have hj := AlgHom.congr_fun (comp_sugawaraOperHom hΦ hΦs h
    (slTwoCentralCharacterEquiv (hΦ := hΦ) (hΦs := hΦs) h K q).val
      (slTwoCentralCharacterEquiv h K q).property) (coord () j)
  rw [AlgHom.comp_apply, sugawaraOperHom_slTwo_apply, slTwoCentralCharacterEquiv_apply_apply,
    ContinuousAlgEquiv.apply_symm_apply, eval_coord, eval_coord] at hj
  exact hj.symm

/-- **The first-order motion of the central characters of `sl₂` along `θ`.** Let `D` be a continuous
derivation of `Û` representing `θ ξ`. The first-order motion of the character `χ_q` along `D` is the
character of `q + ε P_q(-(2 / a) ξ(q))`: on every element of the center it is the evaluation of the
corresponding function on opers. -/
theorem characterDeformation_slTwoCentralCharacterEquiv_of_mkQ_eq
    {ξ : CompletedDifferential Unit K} {D : continuousDerivationLieAlgebra K Û}
    (hD : (LieIdeal.mkQ _ D : ContinuousOuterDerivation K Û) =
      sugawaraOuterDerivationHom hΦ hΦs h (PoissonBracket.ofCompletedDifferential ρ hρ ξ))
    (z : Subalgebra.center K Û) :
    derivationLieAlgebra.characterDeformation (D : derivationLieAlgebra K Û)
        (slTwoCentralCharacterEquiv h K q).val z =
      evalFirstOrder (fun _ ↦ q)
        (fun _ ↦ operLieDeriv (-(2 / a) • ξ.valueAt (fun _ ↦ q) (exists_isPoleBound _) ()) q)
        (exists_isPoleBound _) (exists_isPoleBound _) (slTwoFeiginFrenkelEquiv h z) := by
  have hc : 6 / (a * Module.finrank K (sl (Fin 2) K)) = 2 / a := by
    rw [Module.finrank_eq_card_basis (slFinTwoBasis K), Fintype.card_fin, mul_comm, ← div_div]
    norm_num
  have hz := AlgHom.congr_fun (characterDeformation_comp_sugawaraOperHom_of_mkQ_eq hΦ hΦs h
    (slTwoCentralCharacterEquiv h K q).val (slTwoCentralCharacterEquiv h K q).property hD)
      (slTwoFeiginFrenkelEquiv h z)
  rw [AlgHom.comp_apply, sugawaraOperHom_slTwo_apply, ContinuousAlgEquiv.symm_apply_apply] at hz
  -- the value `ξ.valueAt q` has a type which depends on `q`, so substitute the oper coordinate
  have hq := sugawaraOperCoordinate_slTwoCentralCharacterEquiv hΦ hΦs h q
  generalize sugawaraOperCoordinate h _ _ = q' at hz hq
  obtain rfl := hq
  rwa [hc] at hz

/-- **Every vector `P_q(v)` is a motion of the central character `χ_q`.** For every Laurent series
`v` there is a continuous differential `ξ` on the space of opers such that the first-order motion of
`χ_q` along every derivation which represents `θ ξ` is the character of `q + ε P_q(v)`. -/
theorem exists_characterDeformation_slTwoCentralCharacterEquiv_eq (v : K⸨X⸩) :
    ∃ ξ : CompletedDifferential Unit K, ∀ D : continuousDerivationLieAlgebra K Û,
      (LieIdeal.mkQ _ D : ContinuousOuterDerivation K Û) =
          sugawaraOuterDerivationHom hΦ hΦs h (PoissonBracket.ofCompletedDifferential ρ hρ ξ) →
        ∀ z : Subalgebra.center K Û,
          derivationLieAlgebra.characterDeformation (D : derivationLieAlgebra K Û)
              (slTwoCentralCharacterEquiv h K q).val z =
            evalFirstOrder (fun _ ↦ q) (fun _ ↦ operLieDeriv v q) (exists_isPoleBound _)
              (exists_isPoleBound _) (slTwoFeiginFrenkelEquiv h z) := by
  obtain ⟨ξ, hξ⟩ := CompletedDifferential.valueAt_surjective (exists_isPoleBound fun _ : Unit ↦ q)
    fun _ ↦ (-(2 / a))⁻¹ • v
  have ha : a ≠ 0 := right_ne_zero_of_mul (two_mul_ne_zero_of_smul_eq_killingForm h)
  refine ⟨ξ, fun D hD z ↦ ?_⟩
  rw [characterDeformation_slTwoCentralCharacterEquiv_of_mkQ_eq hΦ hΦs h q hD z]
  simp only [hξ, smul_inv_smul₀ (neg_ne_zero.2 (div_ne_zero two_ne_zero ha))]

/-! ### The self-extensions -/

/-- **The self-extension keeps the central character exactly along the stabilizer of the oper.** Let
the center of `Û` act on the nonzero module `M` by the character `χ_q`, and let `D` be a continuous
derivation of `Û` representing `θ ξ`. The center acts on the self-extension `E_D(M)` by `χ_q`
exactly when `P_q(ξ(q)) = 0`. -/
theorem centralCharacterModules_slTwo_derivationExtension_iff {M : ModuleCat.{w} Û} [Nontrivial M]
    (hM : centralCharacterModules (slTwoCentralCharacterEquiv h K q).val M)
    {ξ : CompletedDifferential Unit K} {D : continuousDerivationLieAlgebra K Û}
    (hD : (LieIdeal.mkQ _ D : ContinuousOuterDerivation K Û) =
      sugawaraOuterDerivationHom hΦ hΦs h (PoissonBracket.ofCompletedDifferential ρ hρ ξ)) :
    centralCharacterModules (slTwoCentralCharacterEquiv h K q).val
        (ModuleCat.of Û (DerivationExtension (D : derivationLieAlgebra K Û) M)) ↔
      operLieDeriv (ξ.valueAt (fun _ ↦ q) (exists_isPoleBound _) ()) q = 0 := by
  rw [DerivationExtension.centralCharacterModules_of_derivationExtension_iff hM]
  simp only [← derivationLieAlgebra.snd_characterDeformation,
    characterDeformation_slTwoCentralCharacterEquiv_of_mkQ_eq hΦ hΦs h q hD, operLieDeriv_smul]
  constructor
  · intro H
    have ha : a ≠ 0 := right_ne_zero_of_mul (two_mul_ne_zero_of_smul_eq_killingForm h)
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    ext j
    have hj := H ((slTwoFeiginFrenkelEquiv h).symm (coord () j)) m
    rw [ContinuousAlgEquiv.apply_symm_apply, evalFirstOrder_coord,
      algebraMap_smul_eq_zero_iff] at hj
    simpa [ha] using hj.resolve_right hm
  · intro H z m
    simp only [H, smul_zero]
    simp [snd_evalFirstOrder_eq_sum_residueProductPairing]

/-- **Nonvanishing of the self-extensions of `sl₂` along moving characters.** Let the center of `Û`
act on the nonzero discrete module `M` by the character `χ_q`. If `P_q(ξ(q)) ≠ 0`, then the class of
`ξ` in `Ext¹(M, M)` is not zero. -/
theorem selfExtClass_slTwo_ne_zero {M : (discreteModules.{max u w} Û).FullSubcategory}
    [Nontrivial M.obj] (hM : centralCharacterModules (slTwoCentralCharacterEquiv h K q).val M.obj)
    {ξ : CompletedDifferential Unit K}
    (hξ : operLieDeriv (ξ.valueAt (fun _ ↦ q) (exists_isPoleBound _) ()) q ≠ 0) :
    (sugawaraOuterDerivationHom hΦ hΦs h).selfExtClass M
      (PoissonBracket.ofCompletedDifferential ρ hρ ξ) ≠ 0 := fun h0 ↦ by
  obtain ⟨D, hD⟩ := LieIdeal.surjective_mkQ _ (sugawaraOuterDerivationHom hΦ hΦs h
    (PoissonBracket.ofCompletedDifferential ρ hρ ξ))
  refine hξ ((centralCharacterModules_slTwo_derivationExtension_iff hΦ hΦs h q hM hD).1 ?_)
  rw [LieRinehartAlgebra.Hom.selfExtClass_eq_extClass _ hD] at h0
  exact (DerivationExtension.centralCharacterModules_of_derivationExtension_iff hM).2
    (DerivationExtension.restrictCenter_smul_eq_zero_of_extClass_eq_zero hM _ h0)

end TauCeti.CurrentAlgebra
