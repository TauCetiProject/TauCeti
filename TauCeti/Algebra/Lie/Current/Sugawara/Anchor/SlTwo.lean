/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Sugawara.Anchor.Basic
public import TauCeti.Algebra.Lie.Current.Sugawara.FeiginFrenkel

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
* `TauCeti.CurrentAlgebra.slTwoCentralCharacter_comp_sugawaraOperHom`: on the functions on opers the
  character `χ_q` is evaluation at `q`.
* `TauCeti.CurrentAlgebra.characterDeformation_slTwoCentralCharacter_of_mkQ_eq`: the
  first-order motion of `χ_q` along `θ ξ`.
* `TauCeti.CurrentAlgebra.exists_characterDeformation_slTwoCentralCharacter_eq`: every vector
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

variable {K : Type u} [Field K] [CharZero K]
  {Φ : LinearMap.BilinForm K (sl (Fin 2) K)} (hΦ : Φ.lieInvariant (sl (Fin 2) K)) (hΦs : Φ.IsSymm)
  {a : K} (h : (2 * a) • Φ = killingForm K (sl (Fin 2) K))

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a

local notation "ρ" => -(6 / (a * Module.finrank K (sl (Fin 2) K))) • completedOperPoisson K
local notation "hρ" =>
  continuous_smul_completedOperPoisson K (-(6 / (a * Module.finrank K (sl (Fin 2) K))))

/-! ### Comparison with the Feigin--Frenkel isomorphism -/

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

variable (q : K⸨X⸩)

/-- **The central character `χ_q` lies over the oper with coordinate `q`**: on the functions on
opers it is evaluation at `q`. -/
theorem slTwoCentralCharacter_comp_sugawaraOperHom :
    (slTwoCentralCharacter h q).comp (sugawaraOperHom hΦ hΦs h) =
      eval (fun _ ↦ q) (exists_isPoleBound _) :=
  AlgHom.ext fun f ↦ by
    rw [AlgHom.comp_apply, sugawaraOperHom_slTwo_apply, slTwoCentralCharacter_apply,
      ContinuousAlgEquiv.apply_symm_apply]

/-- The oper of the central character attached to `q` has the coordinate `q`. -/
@[simp]
theorem sugawaraOperCoordinate_slTwoCentralCharacter [TopologicalSpace K] [DiscreteTopology K] :
    sugawaraOperCoordinate h (slTwoCentralCharacter (hΦ := hΦ) (hΦs := hΦs) h q)
      (continuous_slTwoCentralCharacter h q) = q := by
  ext j
  have hj := AlgHom.congr_fun (comp_sugawaraOperHom hΦ hΦs h
    (slTwoCentralCharacter (hΦ := hΦ) (hΦs := hΦs) h q)
      (continuous_slTwoCentralCharacter h q)) (coord () j)
  rw [slTwoCentralCharacter_comp_sugawaraOperHom, eval_coord, eval_coord] at hj
  exact hj.symm

/-- The Hamiltonian operator for `sl₂` is `v ↦ P_q(-(2 / a) v)`. -/
private theorem hamiltonianOperator_slTwo (v : Unit → K⸨X⸩) :
    PoissonBracket.hamiltonianOperator ρ hρ (fun _ ↦ q) v =
      fun _ ↦ operLieDeriv (-(2 / a) • v ()) q := by
  have hc : 6 / (a * Module.finrank K (sl (Fin 2) K)) = 2 / a := by
    rw [Module.finrank_eq_card_basis (slFinTwoBasis K), Fintype.card_fin, mul_comm, ← div_div]
    norm_num
  rw [hamiltonianOperator_smul_completedOperPoisson, Algebra.algebraMap_self_apply, hc]

/-- **The first-order motion of the central characters of `sl₂` along `θ`.** Let `D` be a continuous
derivation of `Û` representing `θ ξ`. The first-order motion of the character `χ_q` along `D` is the
character of `q + ε P_q(-(2 / a) ξ(q))`: on every element of the center it is the evaluation of the
corresponding function on opers. -/
theorem characterDeformation_slTwoCentralCharacter_of_mkQ_eq
    {ξ : CompletedDifferential Unit K} {D : continuousDerivationLieAlgebra K Û}
    (hD : (LieIdeal.mkQ _ D : ContinuousOuterDerivation K Û) =
      sugawaraOuterDerivationHom hΦ hΦs h (PoissonBracket.ofCompletedDifferential ρ hρ ξ))
    (z : Subalgebra.center K Û) :
    derivationLieAlgebra.characterDeformation (D : derivationLieAlgebra K Û)
        (slTwoCentralCharacter h q) z =
      evalFirstOrder (fun _ ↦ q)
        (fun _ ↦ operLieDeriv (-(2 / a) • ξ.valueAt (fun _ ↦ q) (exists_isPoleBound _) ()) q)
        (exists_isPoleBound _) (exists_isPoleBound _) (slTwoFeiginFrenkelEquiv h z) := by
  have hz := AlgHom.congr_fun (LieRinehartAlgebra.Hom.characterDeformation_comp_of_mkQ_eq hD
    (slTwoCentralCharacter_comp_sugawaraOperHom hΦ hΦs h q)) (slTwoFeiginFrenkelEquiv h z)
  rw [AlgHom.comp_apply, sugawaraOperHom_slTwo_apply, ContinuousAlgEquiv.symm_apply_apply] at hz
  simpa only [hamiltonianOperator_slTwo] using hz

/-- **Every vector `P_q(v)` is a motion of the central character `χ_q`.** For every Laurent series
`v` there is a continuous differential `ξ` on the space of opers such that the first-order motion of
`χ_q` along every derivation which represents `θ ξ` is the character of `q + ε P_q(v)`. -/
theorem exists_characterDeformation_slTwoCentralCharacter_eq (v : K⸨X⸩) :
    ∃ ξ : CompletedDifferential Unit K, ∀ D : continuousDerivationLieAlgebra K Û,
      (LieIdeal.mkQ _ D : ContinuousOuterDerivation K Û) =
          sugawaraOuterDerivationHom hΦ hΦs h (PoissonBracket.ofCompletedDifferential ρ hρ ξ) →
        ∀ z : Subalgebra.center K Û,
          derivationLieAlgebra.characterDeformation (D : derivationLieAlgebra K Û)
              (slTwoCentralCharacter h q) z =
            evalFirstOrder (fun _ ↦ q) (fun _ ↦ operLieDeriv v q) (exists_isPoleBound _)
              (exists_isPoleBound _) (slTwoFeiginFrenkelEquiv h z) := by
  have ha : a ≠ 0 := right_ne_zero_of_mul (two_mul_ne_zero_of_smul_eq_killingForm h)
  have hc : -(2 / a) * -(a / 2) = 1 := by field_simp
  obtain ⟨ξ, hξ⟩ := CompletedDifferential.valueAt_surjective (k := K)
    (exists_isPoleBound fun _ : Unit ↦ q) fun _ ↦ -(a / 2) • v
  refine ⟨ξ, fun D hD z ↦ ?_⟩
  rw [characterDeformation_slTwoCentralCharacter_of_mkQ_eq hΦ hΦs h q hD]
  simp only [hξ, smul_smul, hc, one_smul]

/-! ### The self-extensions -/

include h in
/-- The value of the Hamiltonian operator for `sl₂` at `v` vanishes exactly when `P_q(v)` does. -/
private theorem hamiltonianOperator_slTwo_eq_zero_iff (v : Unit → K⸨X⸩) :
    PoissonBracket.hamiltonianOperator ρ hρ (fun _ ↦ q) v = 0 ↔ operLieDeriv (v ()) q = 0 := by
  have ha : a ≠ 0 := right_ne_zero_of_mul (two_mul_ne_zero_of_smul_eq_killingForm h)
  rw [hamiltonianOperator_slTwo]
  simp [operLieDeriv_smul, funext_iff, ha]

/-- **The self-extension keeps the central character exactly along the stabilizer of the oper.** Let
the center of `Û` act on the nonzero module `M` by the character `χ_q`, and let `D` be a continuous
derivation of `Û` representing `θ ξ`. The center acts on the self-extension `E_D(M)` by `χ_q`
exactly when `P_q(ξ(q)) = 0`. -/
theorem centralCharacterModules_slTwo_derivationExtension_iff {M : ModuleCat.{w} Û} [Nontrivial M]
    (hM : centralCharacterModules (slTwoCentralCharacter h q) M)
    {ξ : CompletedDifferential Unit K} {D : continuousDerivationLieAlgebra K Û}
    (hD : (LieIdeal.mkQ _ D : ContinuousOuterDerivation K Û) =
      sugawaraOuterDerivationHom hΦ hΦs h (PoissonBracket.ofCompletedDifferential ρ hρ ξ)) :
    centralCharacterModules (slTwoCentralCharacter h q)
        (ModuleCat.of Û (DerivationExtension (D : derivationLieAlgebra K Û) M)) ↔
      operLieDeriv (ξ.valueAt (fun _ ↦ q) (exists_isPoleBound _) ()) q = 0 := by
  have hσ : Function.Surjective (sugawaraOperHom hΦ hΦs h) := fun z ↦
    ⟨slTwoFeiginFrenkelEquiv h z, by
      rw [sugawaraOperHom_slTwo_apply, ContinuousAlgEquiv.symm_apply_apply]⟩
  rw [LieRinehartAlgebra.Hom.centralCharacterModules_derivationExtension_iff_of_mkQ_eq
    (slTwoCentralCharacter_comp_sugawaraOperHom hΦ hΦs h q) hσ hD hM,
    hamiltonianOperator_slTwo_eq_zero_iff h]

/-- **Nonvanishing of the self-extensions of `sl₂` along moving characters.** Let the center of `Û`
act on the nonzero discrete module `M` by the character `χ_q`. If `P_q(ξ(q)) ≠ 0`, then the class of
`ξ` in `Ext¹(M, M)` is not zero. -/
theorem selfExtClass_slTwo_ne_zero {M : (discreteModules.{max u w} Û).FullSubcategory}
    [Nontrivial M.obj] (hM : centralCharacterModules (slTwoCentralCharacter h q) M.obj)
    {ξ : CompletedDifferential Unit K}
    (hξ : operLieDeriv (ξ.valueAt (fun _ ↦ q) (exists_isPoleBound _) ()) q ≠ 0) :
    (sugawaraOuterDerivationHom hΦ hΦs h).selfExtClass M
      (PoissonBracket.ofCompletedDifferential ρ hρ ξ) ≠ 0 :=
  LieRinehartAlgebra.Hom.selfExtClass_ne_zero_of_hamiltonianOperator_ne_zero
    (slTwoCentralCharacter_comp_sugawaraOperHom hΦ hΦs h q) hM
    (mt (hamiltonianOperator_slTwo_eq_zero_iff h q _).1 hξ)

end TauCeti.CurrentAlgebra
