/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Norm
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Base change of Hecke characters at places of local degree one

Let `L / E` be an extension of number fields and `u` a finite place of `L` over the place `w` of
`E` with local degree `[L_u : E_w] = 1`. Then `E_w → L_u` is an isomorphism of valued fields
(`IsDedekindDomain.HeightOneSpectrum.adicCompletionExtensionEquiv` and
`IsDedekindDomain.HeightOneSpectrum.valued_adicCompletionExtension_of_finrank_eq_one`) whose
inverse is the local norm. Hence the component at `u` of the base change `χ ∘ N_{L/E}` of a Hecke
character `χ` of `E` is the component of `χ` at `w`, and the two conductor exponents agree.

This is the local input for the base change of the `ℓ`-adic character of an algebraic Hecke
character to an auxiliary field in which a self-conjugate place splits.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.finiteComponent_baseChange_of_finrank_eq_one`: the component
  at `u` of a base change is the component at `w`.
* `IsDedekindDomain.HeightOneSpectrum.conductorExponent_baseChange_of_finrank_eq_one`: the
  conductor exponent at `u` of a base change is the conductor exponent at `w`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped AdicCompletionExtension

namespace IsDedekindDomain.HeightOneSpectrum

variable {E L : Type*} [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L]
  {w : HeightOneSpectrum (𝓞 E)} (u : HeightOneSpectrum (𝓞 L)) [u.asIdeal.LiesOver w.asIdeal]
  (h1 : Module.finrank (w.adicCompletion E) (u.adicCompletion L) = 1)
include h1

open TauCeti.GlobalNumberFields in
/-- With local degree one, the component at `u` of a base change is the component at `w`. -/
theorem finiteComponent_baseChange_of_finrank_eq_one (χ : HeckeCharacter E)
    (x : (w.adicCompletion E)ˣ) :
    (HeckeCharacter.baseChange L χ).finiteComponent u
        (Units.map (adicCompletionExtension E L w u).toMonoidHom x) =
      χ.finiteComponent w x := by
  rw [HeckeCharacter.finiteComponent_apply, HeckeCharacter.finiteComponent_apply,
    HeckeCharacter.baseChange_apply, ideleClassNormMap_ofAdicCompletion w u,
    ← algebraMap_adicCompletionExtensionAlgebra]
  -- the local norm inverts `E_w → L_u`, the norm of a scalar being its `[L_u : E_w]`-th power
  rw [show TauCeti.Algebra.normUnits (w.adicCompletion E)
      (Units.map (algebraMap (w.adicCompletion E) (u.adicCompletion L)).toMonoidHom x) = x from
    (TauCeti.Algebra.normUnits_unitsMap_algebraMap _ x).trans (by rw [h1, pow_one])]

/-- With local degree one, `E_w → L_u` matches the steps of the unit filtrations. -/
theorem map_mem_unitFiltration_iff_of_finrank_eq_one (n : ℕ) (x : (w.adicCompletion E)ˣ) :
    Units.map (adicCompletionExtension E L w u).toMonoidHom x ∈
        TauCeti.unitFiltration (u.adicCompletion L) n ↔
      x ∈ TauCeti.unitFiltration (w.adicCompletion E) n := by
  have hsub : adicCompletionExtension E L w u (x : w.adicCompletion E) - 1 =
      adicCompletionExtension E L w u ((x : w.adicCompletion E) - 1) := by
    rw [map_sub, map_one]
  simp only [mem_unitFiltration_adicCompletion_iff, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass]
  rw [hsub,
    valued_adicCompletionExtension_of_finrank_eq_one w u h1,
    valued_adicCompletionExtension_of_finrank_eq_one w u h1]

open TauCeti.GlobalNumberFields in
/-- With local degree one, the conductor exponent at `u` of a base change is the conductor exponent
at `w`. -/
theorem conductorExponent_baseChange_of_finrank_eq_one (χ : HeckeCharacter E) :
    (HeckeCharacter.baseChange L χ).conductorExponent u = χ.conductorExponent w := by
  refine eq_of_forall_ge_iff fun n ↦ ?_
  rw [HeckeCharacter.conductorExponent_le_iff, HeckeCharacter.conductorExponent_le_iff]
  refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · rw [← finiteComponent_baseChange_of_finrank_eq_one u h1]
    exact h _ ((map_mem_unitFiltration_iff_of_finrank_eq_one u h1 n x).2 hx)
  · -- `y` is the image of a unit of `E_w`, since `E_w → L_u` is an isomorphism
    obtain ⟨x, rfl⟩ : ∃ x : (w.adicCompletion E)ˣ,
        Units.map (adicCompletionExtension E L w u).toMonoidHom x = y :=
      ⟨Units.map (adicCompletionExtensionEquiv w u h1).symm.toAlgEquiv.toRingEquiv.toMonoidHom y,
        Units.ext <| (congr_fun (coe_adicCompletionExtensionEquiv w u h1) _).symm.trans
          ((adicCompletionExtensionEquiv w u h1).apply_symm_apply _)⟩
    rw [finiteComponent_baseChange_of_finrank_eq_one u h1]
    exact h x ((map_mem_unitFiltration_iff_of_finrank_eq_one u h1 n x).1 hy)

end IsDedekindDomain.HeightOneSpectrum
