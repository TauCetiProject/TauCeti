/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.BaseChange
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Torsion

/-!
# Base change of roots-of-unity cohomology and of Brauer classes

For an arbitrary field extension `L/K`, the Kummer coefficient map
`h2MuToBr n K : H²(G_K, μₙ) → Br K` commutes with base change. On Brauer groups, base change is
`brBaseChange K L`. On `H²(-, μₙ)` it is the pullback along `absoluteGaloisGroupMap τ : G_L → G_K`
and the map `kummerCoeffBaseChange n τ : μₙ(Kˢ) → μₙ(Lˢ)` for an embedding `τ : Kˢ →ₐ[K] Lˢ`. For a
completion `K_v` of a number field this says that the localization of a Brauer class coming from
`H²(G_K, μₙ)` comes from the localization in `H²(G_{K_v}, μₙ)`.

## Main results

* `TauCeti.ClassFieldTheory.kummerCoeffIncl_kummerCoeffBaseChange`: the maps of roots of unity and
  of units along `τ` agree on `μₙ(Kˢ)`.
* `TauCeti.ClassFieldTheory.brBaseChange_h2MuToBr`: `h2MuToBr` commutes with base change.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §5, and
  Chapter VI, §2.
-/

public section

namespace TauCeti.ClassFieldTheory

open ContCohomology

universe u v

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] (n : ℕ)
  (τ : SeparableClosure K →ₐ[K] SeparableClosure L)

/-- The maps of roots of unity and of units along `τ` agree on `μₙ(Kˢ) ⊆ (Kˢ)ˣ`. -/
@[simp]
theorem kummerCoeffIncl_kummerCoeffBaseChange (x : KummerCoeff K n) :
    kummerCoeffIncl L n (kummerCoeffBaseChange n τ x) =
      unitsCoeffBaseChange τ (kummerCoeffIncl K n x) :=
  Additive.toMul.injective (Units.ext (by simp))

/-- **The Kummer coefficient map `H²(-, μₙ) → Br` commutes with base change** along an arbitrary
field extension `L/K`: the base change to `L` of the Brauer class of `x ∈ H²(Gal(Kˢ/K), μₙ)` is
the Brauer class of the pullback of `x` along `absoluteGaloisGroupMap τ : G_L → G_K` and
`μₙ(Kˢ) → μₙ(Lˢ)`, for every embedding `τ : Kˢ →ₐ[K] Lˢ`. No condition on `n` is needed. -/
theorem brBaseChange_h2MuToBr (x : H2 (AbsoluteGaloisGroup K) (KummerCoeff K n)) :
    brBaseChange K L
        (h2MuToBr n K (galRepOfModuleH2Equiv (ZMod n) K (KummerCoeff K n) x)) =
      h2MuToBr n L (galRepOfModuleH2Equiv (ZMod n) L (KummerCoeff L n)
        (explicitMap2 (AbsoluteGaloisGroup K) (KummerCoeff K n) (AbsoluteGaloisGroup L)
          (KummerCoeff L n) (absoluteGaloisGroupMap τ) (kummerCoeffBaseChange n τ)
          continuous_of_discreteTopology (kummerCoeffBaseChange_smul n τ) x)) := by
  rw [h2MuToBr_galRepOfModuleH2Equiv_eq_explicitCoeff2,
    h2MuToBr_galRepOfModuleH2Equiv_eq_explicitCoeff2, brBaseChange_apply K L τ,
    AddEquiv.symm_apply_apply, explicitCoeff2_eq_explicitMap2, explicitCoeff2_eq_explicitMap2]
  refine congrArg (unitsRepH2Equiv L) (DFunLike.congr_fun
    ((explicitMap2_comp (AbsoluteGaloisGroup K) (KummerCoeff K n) (AbsoluteGaloisGroup K)
      (UnitsCoeff K) (ContinuousMonoidHom.id _) (kummerCoeffInclHom K n).toAddMonoidHom
      continuous_of_discreteTopology (fun g m ↦ map_smul (kummerCoeffInclHom K n) g m)
      (AbsoluteGaloisGroup L) (UnitsCoeff L) (absoluteGaloisGroupMap τ) (unitsCoeffBaseChange τ)
      continuous_of_discreteTopology (unitsCoeffBaseChange_smul τ)).symm.trans
    ((explicitMap2_congr_of_eq _ _ _ _ _ _ _ _ ?_ ?_).trans
      (explicitMap2_comp (AbsoluteGaloisGroup K) (KummerCoeff K n) (AbsoluteGaloisGroup L)
        (KummerCoeff L n) (absoluteGaloisGroupMap τ) (kummerCoeffBaseChange n τ)
        continuous_of_discreteTopology (kummerCoeffBaseChange_smul n τ)
        (AbsoluteGaloisGroup L) (UnitsCoeff L) (ContinuousMonoidHom.id _)
        (kummerCoeffInclHom L n).toAddMonoidHom continuous_of_discreteTopology
        (fun g m ↦ map_smul (kummerCoeffInclHom L n) g m)))) x)
  · exact ContinuousMonoidHom.ext fun _ ↦ rfl
  · refine AddMonoidHom.ext fun y ↦ ?_
    rw [kummerCoeffInclHom_toAddMonoidHom, kummerCoeffInclHom_toAddMonoidHom,
      AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, kummerCoeffIncl_kummerCoeffBaseChange]

end TauCeti.ClassFieldTheory
