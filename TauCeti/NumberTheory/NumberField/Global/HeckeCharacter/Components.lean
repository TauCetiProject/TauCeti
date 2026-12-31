/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.QuasiCharacter
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType

import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# A Hecke character and its local components

Let `χ` be a Hecke character of a number field `K`, with components `χ_v` at the finite places and
`χ_w` at the infinite places. This file relates `χ` to all of its components together.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.apply_mk_eq_prod_components`: on every idele, `χ` is
  the product of its local components, only finitely many of which contribute.
* `TauCeti.GlobalNumberFields.HeckeCharacter.isFiniteOrder_iff_infiniteComponent`: `χ` has finite
  order exactly when its infinite components do.
* `TauCeti.GlobalNumberFields.HeckeCharacter.finiteComponent_normPow`: the component of `‖·‖ ^ s`
  at a finite place is the local norm-power character.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory*, §3.1 and §4.
-/

public section
noncomputable section

open IsDedekindDomain NumberField
open scoped NumberField

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

/-! ### The product of the local components -/

/-- **A Hecke character is the product of its local components.** If the coordinate
`x_v` of an idele `x` lies in `U(K_v, a_v(χ))` for every `v` outside a finite set `S` of finite
places, then `χ(x) = ∏_{v ∈ S} χ_v(x_v) ∏_{w ∣ ∞} χ_w(x_w)`. -/
theorem apply_mk_eq_prod_components (χ : HeckeCharacter K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (x : IdeleGroup (𝓞 K) K)
    (hx : ∀ v ∉ S, v.ideleFiniteCoord x ∈
      unitFiltration (v.adicCompletion K) (χ.conductorExponent v)) :
    χ (QuotientGroup.mk x) = (∏ v ∈ S, χ.finiteComponent v (v.ideleFiniteCoord x)) *
      ∏ w, χ.infiniteComponent w (w.ideleInfiniteCoord x) := by
  classical
  let y : IdeleGroup (𝓞 K) K :=
    (∏ v ∈ S, IdeleGroup.ofAdicCompletion (𝓞 K) K v (v.ideleFiniteCoord x))⁻¹ * x
  have hy (v : HeightOneSpectrum (𝓞 K)) :
      v.ideleFiniteCoord y = if v ∈ S then 1 else v.ideleFiniteCoord x := by
    rw [map_mul, map_inv, v.ideleFiniteCoord_prod_ofAdicCompletion]
    split_ifs <;> simp
  have hy' (w : InfinitePlace K) : w.ideleInfiniteCoord y = w.ideleInfiniteCoord x := by
    simp [y]
  have h1 := χ.finitePart_eq_one_of_forall_mem_unitFiltration y fun v ↦ by
    rw [hy]
    split_ifs with hv
    exacts [one_mem _, hx v hv]
  have hxy : x = (∏ v ∈ S, IdeleGroup.ofAdicCompletion (𝓞 K) K v (v.ideleFiniteCoord x)) *
      ((∏ w, IdeleGroup.ofCompletion (𝓞 K) K w (w.ideleInfiniteCoord x)) *
        IdeleGroup.ofFiniteIdele (𝓞 K) K (IdeleGroup.toFiniteIdele (𝓞 K) K y)) := by
    simp_rw [← hy']
    rw [IdeleGroup.prod_ofCompletion_mul_ofFiniteIdele, mul_inv_cancel_left]
  conv_lhs => rw [hxy]
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, map_mul, map_mul, h1, mul_one,
    QuotientGroup.mk_prod, QuotientGroup.mk_prod, map_prod, map_prod]
  simp [IdeleClassGroup.ofAdicCompletion_apply, IdeleClassGroup.ofCompletion_apply]

/-- **A Hecke character has finite order exactly when all its infinite components do.** -/
theorem isFiniteOrder_iff_infiniteComponent (χ : HeckeCharacter K) :
    χ.IsFiniteOrder ↔ ∀ w, IsOfFinOrder (χ.infiniteComponent w) := by
  refine ⟨fun h w ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    exact isOfFinOrder_iff_pow_eq_one.2
      ⟨n, hn, by rw [← infiniteComponent_pow, h, infiniteComponent_one]⟩
  choose n hn h using fun w ↦ isOfFinOrder_iff_pow_eq_one.1 (h w)
  suffices (χ ^ ∏ w, n w).IsFiniteOrder from
    this.of_pow (Finset.prod_ne_zero_iff.2 fun w _ ↦ (hn w).ne')
  have hinf (w : InfinitePlace K) : (χ ^ ∏ w, n w).infiniteComponent w = 1 := by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ w)
    rw [infiniteComponent_pow, hm, pow_mul, h, one_pow]
  obtain ⟨𝔪, h𝔪⟩ := (χ ^ ∏ w, n w).exists_modulus_conductorExponent_le
  obtain ⟨η, hη⟩ := mem_range_ofRayClassCharacter_iff.2 (show raySubgroup 𝔪 ≤ _ from by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_raySubgroup_iff.1 hc
    refine MonoidHom.mem_ker.2 <| (apply_mk_eq_prod_components _ ∅ x fun v _ ↦
      unitFiltration_antitone (h𝔪 v)
        (ideleCongruenceSubgroup.ideleFiniteCoord_mem_unitFiltration hx v)).trans ?_
    simp [hinf, -infiniteComponent_apply])
  rw [← hη]
  exact isFiniteOrder_ofRayClassCharacter η

/-! ### The norm characters -/

/-- **The components of the norm characters**: at a finite place `v`, the component of `‖·‖ ^ s` is
the norm-power character `|·|_v ^ s` of `K_vˣ`. -/
@[simp]
theorem finiteComponent_normPow (s : ℂ) (v : HeightOneSpectrum (𝓞 K)) :
    (normPow K s).finiteComponent v = normalizedAbsCpowCharacter (v.adicCompletion K) s := by
  ext u
  have h : (normalizedAbsoluteValue (v.adicCompletion K) (u : v.adicCompletion K) : ℝ) =
      ‖(u : v.adicCompletion K)‖ :=
    congrArg ((↑) : NNReal → ℝ) (v.normalizedAbsoluteValue_adicCompletion_eq_nnnorm _)
  rw [coe_normalizedAbsCpowCharacter_apply, h]
  simp [IdeleClassGroup.ofAdicCompletion_apply]

end TauCeti.GlobalNumberFields.HeckeCharacter
