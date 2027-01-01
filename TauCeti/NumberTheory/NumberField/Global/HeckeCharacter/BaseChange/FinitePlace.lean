/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Artin
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.LocalDegree
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Ramification.Index

/-!
# Base change of Hecke characters at a finite place

Let `L / E` be an extension of number fields and `u` a finite place of `L` over the place `w` of
`E`. The component at `u` of the base change `χ ∘ N_{L/E}` of a Hecke character `χ` of `E` is the
component of `χ` at `w` composed with the local norm `N_{L_u/E_w}`. If `u` is unramified over `w`,
the local norm maps each step of the unit filtration of `L_u` onto the same step for `E_w`, so the
two conductor exponents agree. With local degree `[L_u : E_w] = 1`, the local norm of the image of
`x ∈ E_wˣ` is `x`, so the component at `u` is the component at `w`.

This is the local input for the base change of the `ℓ`-adic character of an algebraic Hecke
character to an auxiliary field in which a self-conjugate place splits.

## Main results

In the namespace `TauCeti.GlobalNumberFields.HeckeCharacter`:

* `finiteComponent_baseChange`: the component at `u` of a base change is the component at `w` of
  the local norm; the finite-place counterpart of `infiniteComponent_baseChange`.
* `conductorExponent_baseChange_of_ramificationIdx_eq_one`: at an unramified `u`, the conductor
  exponent of a base change is the conductor exponent at `w`.
* `finiteComponent_baseChange_of_finrank_eq_one` and
  `conductorExponent_baseChange_of_finrank_eq_one`: with local degree one, the component and the
  conductor exponent at `u` are those at `w`.
* `baseChange_apply_primeIdeleClass`: if `χ` is unramified at `w`, the base change takes the value
  `χ(ϖ_w) ^ f` at the prime idele class at `u`, where `f` is the residue degree of `u` over `w`.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti.ClassFieldTheory
open scoped AdicCompletionExtension

namespace TauCeti.GlobalNumberFields.HeckeCharacter

section

variable {E L : Type*} [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L]
  (χ : HeckeCharacter E) {w : HeightOneSpectrum (𝓞 E)} (u : HeightOneSpectrum (𝓞 L))
  [u.asIdeal.LiesOver w.asIdeal]

/-- The component at `u` of a base change is the component at `w` of the local norm. -/
theorem finiteComponent_baseChange (y : (u.adicCompletion L)ˣ) :
    (baseChange L χ).finiteComponent u y =
      χ.finiteComponent w (Algebra.normUnits (w.adicCompletion E) y) := by
  rw [finiteComponent_apply, finiteComponent_apply, baseChange_apply,
    ideleClassNormMap_ofAdicCompletion w u]

/-- If `u` is unramified over `w`, the conductor exponent at `u` of a base change is the conductor
exponent at `w`: the local norm maps each step of the unit filtration onto the same step. -/
theorem conductorExponent_baseChange_of_ramificationIdx_eq_one
    (he : u.asIdeal.ramificationIdx (𝓞 E) = 1) :
    (baseChange L χ).conductorExponent u = χ.conductorExponent w := by
  have : IsUnramified (w.adicCompletion E) (u.adicCompletion L) :=
    (isUnramified_adicCompletion_iff w u).2 he
  refine eq_of_forall_ge_iff fun n ↦ ?_
  have hN := map_normUnits_unitFiltration (w.adicCompletion E) (u.adicCompletion L) n
  rw [conductorExponent_le_iff, conductorExponent_le_iff]
  refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hN.ge hx
    rw [← finiteComponent_baseChange (w := w)]
    exact h y hy
  · rw [finiteComponent_baseChange (w := w)]
    exact h _ (hN.le ⟨y, hy, rfl⟩)

variable {u} (h1 : Module.finrank (w.adicCompletion E) (u.adicCompletion L) = 1)
include h1

/-- With local degree one, the component at `u` of a base change is the component at `w`. -/
theorem finiteComponent_baseChange_of_finrank_eq_one (x : (w.adicCompletion E)ˣ) :
    (baseChange L χ).finiteComponent u
        (Units.map (adicCompletionExtension E L w u).toMonoidHom x) =
      χ.finiteComponent w x := by
  -- the local norm inverts `E_w → L_u`, the norm of a scalar being its `[L_u : E_w]`-th power
  rw [finiteComponent_baseChange (w := w), ← algebraMap_adicCompletionExtensionAlgebra,
    RingHom.toMonoidHom_eq_coe, Algebra.normUnits_unitsMap_algebraMap, h1, pow_one]

/-- With local degree one, the conductor exponent at `u` of a base change is the conductor exponent
at `w`. -/
theorem conductorExponent_baseChange_of_finrank_eq_one :
    (baseChange L χ).conductorExponent u = χ.conductorExponent w :=
  χ.conductorExponent_baseChange_of_ramificationIdx_eq_one u
    (ramificationIdx_eq_one_of_finrank_eq_one w u h1)

end

/-- **The base change of a Hecke character at the prime idele classes.** Let `u` be a finite place
of `L` over the place `w` of `E`, with residue degree `f`. If `χ` is unramified at `w`, the value of
the base change of `χ` at the prime idele class at `u` is the `f`-th power of the value of `χ` at
the prime idele class at `w`. -/
theorem baseChange_apply_primeIdeleClass {E L : Type} [Field E] [NumberField E] [Field L]
    [NumberField L] [Algebra E L] {χ : HeckeCharacter E} {w : HeightOneSpectrum (𝓞 E)}
    (hw : χ.conductorExponent w = 0) (u : HeightOneSpectrum (𝓞 L)) [u.asIdeal.LiesOver w.asIdeal] :
    baseChange L χ (primeIdeleClass L u) =
      χ (primeIdeleClass E w) ^ u.asIdeal.inertiaDeg (𝓞 E) := by
  obtain ⟨ϖ, hϖ, hu⟩ := exists_isUniformizer_primeIdeleClass_eq L u
  obtain ⟨π, hπ, hπw⟩ := exists_isUniformizer_primeIdeleClass_eq E w
  rw [hu, hπw, ← finiteComponent_apply, ← finiteComponent_apply,
    finiteComponent_baseChange (w := w), ← map_pow]
  -- The norm of `ϖ` and `π ^ f` have the same absolute value `N(u)⁻¹ = N(w) ^ (-f)`.
  refine χ.finiteComponent_eq_of_valued_eq hw <|
    (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal w)).injective <|
      NNReal.coe_injective ?_
  rw [← FinitePlace.norm_def, ← FinitePlace.norm_def, Algebra.coe_normUnits,
    norm_norm_adicCompletion, Units.val_pow_eq_pow_val, norm_pow,
    FinitePlace.norm_adicCompletion_eq_absNorm_zpow u ϖ.ne_zero,
    FinitePlace.norm_adicCompletion_eq_absNorm_zpow w π.ne_zero,
    u.isUniformizer_iff_valued_eq_exp_neg_one.1 hϖ, w.isUniformizer_iff_valued_eq_exp_neg_one.1 hπ,
    WithZero.log_exp, zpow_neg_one, zpow_neg_one, inv_pow, ← Nat.cast_pow,
    Ideal.absNorm_pow_inertiaDeg w.asIdeal]

end TauCeti.GlobalNumberFields.HeckeCharacter
