/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.QuasiCharacter
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType

/-!
# A Hecke character and its local components

Let `χ` be a Hecke character of a number field `K`, with components `χ_v` at the finite places and
`χ_w` at the infinite places. This file relates `χ` to all of its components together.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.apply_mk_eq_prod_components`: on every idele, `χ` is
  the product of its local components, only finitely many of which contribute.
* `TauCeti.GlobalNumberFields.HeckeCharacter.isFiniteOrder_iff_forall_isOfFinOrder_infiniteComponent`:
  `χ` has finite order exactly when its infinite components do.
* `TauCeti.GlobalNumberFields.HeckeCharacter.finiteComponent_normPow`: the component of `‖·‖ ^ s`
  at a finite place is the local norm-power character.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory*, §3.2, Lemma 3.2.1.
-/

public section
noncomputable section

open IsDedekindDomain NumberField
open scoped NumberField

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

/-! ### The product of the local components -/

/-- **A Hecke character is the product of its local components.** If `χ_v(x_v) = 1` for the
coordinates `x_v` of an idele `x` at all `v` outside a finite set `S` of finite places, then
`χ(x) = ∏_{v ∈ S} χ_v(x_v) ∏_{w ∣ ∞} χ_w(x_w)`. -/
theorem apply_mk_eq_prod_components (χ : HeckeCharacter K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (x : IdeleGroup (𝓞 K) K)
    (hx : ∀ v ∉ S, χ.finiteComponent v (v.ideleFiniteCoord x) = 1) :
    χ (QuotientGroup.mk x) = (∏ v ∈ S, χ.finiteComponent v (v.ideleFiniteCoord x)) *
      ∏ w, χ.infiniteComponent w (w.ideleInfiniteCoord x) := by
  classical
  -- Enlarge `S` to a finite set `T` outside which `χ` is unramified and `x` is a unit.
  obtain ⟨T, hST, hT⟩ : ∃ T, S ⊆ T ∧ ∀ v ∉ T, v.ideleFiniteCoord x ∈
      unitFiltration (v.adicCompletion K) (χ.conductorExponent v) := by
    have h := Filter.eventually_cofinite.1 <|
      χ.eventually_conductorExponent_eq_zero.and (eventually_norm_ideleFiniteCoord_eq_one x)
    refine ⟨S ∪ h.toFinset, Finset.subset_union_left, fun v hv ↦ ?_⟩
    have hv' : χ.conductorExponent v = 0 ∧ ‖(v.ideleFiniteCoord x : v.adicCompletion K)‖ = 1 := by
      simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv
      tauto
    rw [hv'.1, HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff]
    exact Valued.toNormedField.norm_eq_one_iff.1 hv'.2
  rw [Finset.prod_subset hST fun v _ hv ↦ hx v hv]
  let y : IdeleGroup (𝓞 K) K :=
    (∏ v ∈ T, IdeleGroup.ofAdicCompletion (𝓞 K) K v (v.ideleFiniteCoord x))⁻¹ * x
  have hy (v : HeightOneSpectrum (𝓞 K)) :
      v.ideleFiniteCoord y = if v ∈ T then 1 else v.ideleFiniteCoord x := by
    rw [map_mul, map_inv, v.ideleFiniteCoord_prod_ofAdicCompletion]
    split_ifs <;> simp
  have hy' (w : InfinitePlace K) : w.ideleInfiniteCoord y = w.ideleInfiniteCoord x := by
    simp [y]
  have h1 := χ.finitePart_eq_one_of_forall_mem_unitFiltration y fun v ↦ by
    rw [hy]
    split_ifs with hv
    exacts [one_mem _, hT v hv]
  have hxy : x = (∏ v ∈ T, IdeleGroup.ofAdicCompletion (𝓞 K) K v (v.ideleFiniteCoord x)) *
      ((∏ w, IdeleGroup.ofCompletion (𝓞 K) K w (w.ideleInfiniteCoord x)) *
        IdeleGroup.ofFiniteIdele (𝓞 K) K (IdeleGroup.toFiniteIdele (𝓞 K) K y)) := by
    simp_rw [← hy']
    rw [IdeleGroup.prod_ofCompletion_mul_ofFiniteIdele, mul_inv_cancel_left]
  conv_lhs => rw [hxy]
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, map_mul, map_mul, h1, mul_one,
    QuotientGroup.mk_prod, QuotientGroup.mk_prod, map_prod, map_prod]
  simp [IdeleClassGroup.ofAdicCompletion_apply, IdeleClassGroup.ofCompletion_apply]

/-- **A Hecke character has finite order exactly when all its infinite components do.** -/
theorem isFiniteOrder_iff_forall_isOfFinOrder_infiniteComponent (χ : HeckeCharacter K) :
    χ.IsFiniteOrder ↔ ∀ w, IsOfFinOrder (χ.infiniteComponent w) := by
  refine ⟨fun h w ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    exact isOfFinOrder_iff_pow_eq_one.2
      ⟨n, hn, by rw [← infiniteComponent_pow, h, infiniteComponent_one]⟩
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 (IsOfFinOrder.pi h)
  suffices (χ ^ n).IsFiniteOrder from this.of_pow hn.ne'
  have hinf (w : InfinitePlace K) : (χ ^ n).infiniteComponent w = 1 :=
    (infiniteComponent_pow χ n w).trans (congrFun h w)
  obtain ⟨𝔪, h𝔪⟩ := (χ ^ n).exists_modulus_conductorExponent_le
  obtain ⟨η, hη⟩ := mem_range_ofRayClassCharacter_iff.2 (show raySubgroup 𝔪 ≤ _ from by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_raySubgroup_iff.1 hc
    refine MonoidHom.mem_ker.2 <| (apply_mk_eq_prod_components _ ∅ x fun v _ ↦
      (conductorExponent_le_iff _ v _).1 (h𝔪 v) _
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
  rw [finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply, normPow_apply,
    ideleClassNorm_mk, coe_ideleNorm_ofAdicCompletion, coe_normalizedAbsCpowCharacter_apply,
    ← coe_nnNorm, ← v.normalizedAbsoluteValue_adicCompletion_eq_nnnorm]
  norm_cast

end TauCeti.GlobalNumberFields.HeckeCharacter
