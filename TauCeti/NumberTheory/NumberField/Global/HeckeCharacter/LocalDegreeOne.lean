/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegersExtension
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Base change of Hecke characters at places of local degree one

Let `L / E` be an extension of number fields and `u` a finite place of `L` over the place `w` of
`E` with local degree `[L_u : E_w] = 1`. Then `u` is unramified with residue degree one over `w`,
so the residue fields have the same order and `E_w → L_u` is an isomorphism of valued fields whose
inverse is the local norm. Hence the component at `u` of the base change `χ ∘ N_{L/E}` of a Hecke
character `χ` of `E` is the component of `χ` at `w`, and the base change is unramified at `u` when
`χ` is unramified at `w`.

This is the local input for the base change of the `ℓ`-adic character of an algebraic Hecke
character to an auxiliary field in which a self-conjugate place splits
(`ShortGRH/GaloisRepresentationsOfUnitaryEigenforms` 6.4 (e)).

## Main results

* `IsDedekindDomain.HeightOneSpectrum.natCard_quotient_eq_of_finrank_eq_one`: `q_u = q_w`.
* `IsDedekindDomain.HeightOneSpectrum.valued_adicCompletionExtension_of_finrank_eq_one`:
  `E_w → L_u` preserves the valuation.
* `IsDedekindDomain.HeightOneSpectrum.finiteComponent_baseChange_of_finrank_eq_one`: the component
  at `u` of a base change is the component at `w`.
* `IsDedekindDomain.HeightOneSpectrum.conductorExponent_baseChange_eq_zero_of_finrank_eq_one`:
  base change preserves being unramified.
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped AdicCompletionExtension WithZero

namespace IsDedekindDomain.HeightOneSpectrum

variable {E L : Type*} [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L]
  {w : HeightOneSpectrum (𝓞 E)} (u : HeightOneSpectrum (𝓞 L)) [u.asIdeal.LiesOver w.asIdeal]
  (h1 : Module.finrank (w.adicCompletion E) (u.adicCompletion L) = 1)
include h1

/-- With local degree one, `u` is unramified over `w`. -/
theorem ramificationIdx_eq_one_of_finrank_eq_one : u.asIdeal.ramificationIdx (𝓞 E) = 1 := by
  rw [w.finrank_adicCompletion_of_finite (K := E) (L := L) u] at h1
  exact (mul_eq_one.1 h1).1

/-- With local degree one, the residue degree of `u` over `w` is one. -/
theorem inertiaDeg_eq_one_of_finrank_eq_one : u.asIdeal.inertiaDeg (𝓞 E) = 1 := by
  rw [w.finrank_adicCompletion_of_finite (K := E) (L := L) u] at h1
  exact (mul_eq_one.1 h1).2

/-- With local degree one, the residue fields of `u` and `w` have the same order. -/
theorem natCard_quotient_eq_of_finrank_eq_one :
    Nat.card (𝓞 L ⧸ u.asIdeal) = Nat.card (𝓞 E ⧸ w.asIdeal) := by
  have := Ideal.absNorm_pow_inertiaDeg (R := 𝓞 E) w.asIdeal u.asIdeal
  rw [inertiaDeg_eq_one_of_finrank_eq_one u h1, pow_one, Ideal.absNorm_apply,
    Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply] at this
  exact this.symm

/-- With local degree one, `E_w → L_u` preserves the valuation. -/
theorem valued_adicCompletionExtension_of_finrank_eq_one (x : w.adicCompletion E) :
    Valued.v (adicCompletionExtension E L w u x) = Valued.v x := by
  rw [valued_adicCompletionExtension, ramificationIdx_eq_one_of_finrank_eq_one u h1, pow_one]

/-- With local degree one, the norm `L_u → E_w` inverts `E_w → L_u`. -/
theorem normUnits_map_adicCompletionExtension_of_finrank_eq_one (x : (w.adicCompletion E)ˣ) :
    TauCeti.Algebra.normUnits (w.adicCompletion E)
        (Units.map (adicCompletionExtension E L w u).toMonoidHom x) = x := by
  ext
  rw [TauCeti.Algebra.coe_normUnits]
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  rw [← algebraMap_adicCompletionExtensionAlgebra, Algebra.norm_algebraMap, h1, pow_one]

open TauCeti.GlobalNumberFields in
/-- With local degree one, the component at `u` of a base change is the component at `w`. -/
theorem finiteComponent_baseChange_of_finrank_eq_one (χ : HeckeCharacter E)
    (x : (w.adicCompletion E)ˣ) :
    (HeckeCharacter.baseChange L χ).finiteComponent u
        (Units.map (adicCompletionExtension E L w u).toMonoidHom x) =
      χ.finiteComponent w x := by
  rw [HeckeCharacter.finiteComponent_apply, HeckeCharacter.finiteComponent_apply,
    HeckeCharacter.baseChange_apply]
  congr 1
  change ideleClassNormMap E L (IdeleGroup.ofAdicCompletion (𝓞 L) L u _ :
      IdeleClassGroup (𝓞 L) L) = (IdeleGroup.ofAdicCompletion (𝓞 E) E w x : IdeleClassGroup (𝓞 E) E)
  rw [ideleClassNormMap_mk, ideleNormMap_ofAdicCompletion w u,
    normUnits_map_adicCompletionExtension_of_finrank_eq_one u h1]

omit [NumberField L] h1 in
/-- Depth zero of the unit filtration of `K_v` is the units of `Valued.v`-valuation one. -/
theorem mem_unitFiltration_zero_iff_valued (x : (w.adicCompletion E)ˣ) :
    x ∈ TauCeti.unitFiltration (w.adicCompletion E) 0 ↔ Valued.v (x : w.adicCompletion E) = 1 := by
  rw [TauCeti.mem_unitFiltration_zero]
  exact (ValuativeRel.isEquiv (ValuativeRel.valuation (w.adicCompletion E))
    (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰)).eq_one_iff_eq_one

open TauCeti.GlobalNumberFields in
/-- With local degree one, a base change is unramified at `u` if the character is at `w`. -/
theorem conductorExponent_baseChange_eq_zero_of_finrank_eq_one (χ : HeckeCharacter E)
    (hχ : χ.conductorExponent w = 0) :
    (HeckeCharacter.baseChange L χ).conductorExponent u = 0 := by
  rw [HeckeCharacter.conductorExponent_eq_zero_iff] at hχ ⊢
  intro y hy
  let e := RingEquiv.ofBijective _ (w.adicCompletionExtension_bijective_of_finrank_eq_one u h1)
  obtain ⟨x, rfl⟩ : ∃ x : (w.adicCompletion E)ˣ,
      Units.map (adicCompletionExtension E L w u).toMonoidHom x = y :=
    ⟨Units.map e.symm.toMonoidHom y, Units.ext (e.apply_symm_apply (y : u.adicCompletion L))⟩
  rw [finiteComponent_baseChange_of_finrank_eq_one u h1]
  have hy' := (mem_unitFiltration_zero_iff_valued _).1 hy
  rw [Units.coe_map] at hy'
  refine hχ x ((mem_unitFiltration_zero_iff_valued x).2 ?_)
  rw [← valued_adicCompletionExtension_of_finrank_eq_one u h1]
  exact hy'

end IsDedekindDomain.HeightOneSpectrum
