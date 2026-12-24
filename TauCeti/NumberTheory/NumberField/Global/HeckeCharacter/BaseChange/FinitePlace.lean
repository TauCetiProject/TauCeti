/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.LocalDegree
import TauCeti.NumberTheory.LocalField.Norm.Unramified.Basic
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
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped AdicCompletionExtension

namespace TauCeti.GlobalNumberFields.HeckeCharacter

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
  rw [finiteComponent_baseChange (w := w), ← algebraMap_adicCompletionExtensionAlgebra]
  -- the local norm inverts `E_w → L_u`, the norm of a scalar being its `[L_u : E_w]`-th power
  rw [show Algebra.normUnits (w.adicCompletion E)
      (Units.map (algebraMap (w.adicCompletion E) (u.adicCompletion L)).toMonoidHom x) = x from
    (Algebra.normUnits_unitsMap_algebraMap _ x).trans (by rw [h1, pow_one])]

/-- With local degree one, the conductor exponent at `u` of a base change is the conductor exponent
at `w`. -/
theorem conductorExponent_baseChange_of_finrank_eq_one :
    (baseChange L χ).conductorExponent u = χ.conductorExponent w :=
  χ.conductorExponent_baseChange_of_ramificationIdx_eq_one u
    (ramificationIdx_eq_one_of_finrank_eq_one w u h1)

end TauCeti.GlobalNumberFields.HeckeCharacter
