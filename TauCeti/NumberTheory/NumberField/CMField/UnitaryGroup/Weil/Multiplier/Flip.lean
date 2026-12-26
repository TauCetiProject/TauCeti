/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Multiplier.Neg
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Multiplier.OrthogonalSum
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Restriction

/-!
# The adelic multiplier under the flip of a dual pair

Let `E` be a CM field with a CM type `Φ` and Weil data `(j, α, υ)`, and `s`, `s′` signs on `n`,
`n′`. For `g ∈ G(s)` and `h ∈ G(s′)`, write `k = (x ↦ h x g⁻¹) ∈ G(s′ s)`
(`TauCeti.adelicUnitaryGroup.onHom`) and `g⁻ ∈ G(-s)` for the element with the matrices of `g`
(`TauCeti.adelicUnitaryGroup.negEquiv`). Then `y ↦ g y h⁻¹`, the image of `(h, g⁻)`, is, after
reindexing `n × n′ ≃ n′ × n`, the transpose of `k⁻¹` with the signs negated. So
`TauCeti.WeilData.weilMultiplier_reindexEquiv`,
`TauCeti.WeilData.weilMultiplier_of_coe_eq_transpose`,
`TauCeti.WeilData.conj_weilMultiplier_negEquiv` and `TauCeti.WeilData.weilMultiplier_inv` give
`Δ(k) = υ(det k⁻¹) · Δ(y ↦ g y h⁻¹)`, using that `υ` has modulus one on the norm-one ideles.

## Main results

* `TauCeti.WeilData.weilMultiplier_onHom_eq_mul_weilMultiplier_onHom_negEquiv`:
  `Δ(x ↦ h x g⁻¹) = υ(det k⁻¹) · Δ(y ↦ g y h⁻¹)`.

## Attribution

Adapted from the `Δ_transpose` and `h_ratio` steps of `New.flipCoords_map_omega` in
`grh/src/Lib/Weil/DualPair/Flip.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain Matrix NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  (s : n → ℤˣ) (s' : n' → ℤˣ)

/-- **The multipliers of `x ↦ h x g⁻¹` and `y ↦ g y h⁻¹`.** For `g ∈ G(s)`, `h ∈ G(s′)` and `g⁻`
the element of `G(-s)` with the matrices of `g`, the multiplier of `k = (x ↦ h x g⁻¹)` is
`υ(det k⁻¹)` times that of `y ↦ g y h⁻¹`, the image of `(h, g⁻)` under `onHom`. -/
theorem weilMultiplier_onHom_eq_mul_weilMultiplier_onHom_negEquiv
    (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s') :
    W.weilMultiplier (adelicUnitaryGroup.onHom E s s' (g, h)) =
      (W.υ (adelicUnitaryGroup.det E (pairSigns s' s)
        (adelicUnitaryGroup.onHom E s s' (g, h))⁻¹ : IdeleGroup (𝓞 E) E) : ℂ) *
        W.weilMultiplier
          (adelicUnitaryGroup.onHom E s' (-s) (h, adelicUnitaryGroup.negEquiv E s g)) := by
  set k := adelicUnitaryGroup.onHom E s s' (g, h)
  set z := (W.υ (adelicUnitaryGroup.det E (pairSigns s' s) k⁻¹ : IdeleGroup (𝓞 E) E) : ℂ)
  -- After reindexing, `y ↦ g y h⁻¹` has the transposed matrices of `k⁻¹`, with the signs negated.
  have h_t : W.weilMultiplier
      (adelicUnitaryGroup.onHom E s' (-s) (h, adelicUnitaryGroup.negEquiv E s g)) =
        W.weilMultiplier (adelicUnitaryGroup.negEquiv E _ k⁻¹) := by
    rw [← W.weilMultiplier_reindexEquiv (Equiv.prodComm n n')]
    have hk : k⁻¹ = adelicUnitaryGroup.onHom E s s' (g⁻¹, h⁻¹) := by rw [← map_inv, Prod.inv_mk]
    have h_sign : pairSigns (-s) s' ∘ (Equiv.prodComm n n').symm = -pairSigns s' s :=
      funext fun ⟨i', i⟩ ↦ by simp [pairSigns_apply, mul_comm]
    refine W.weilMultiplier_of_coe_eq_transpose h_sign ?_ ?_ <;>
    · rw [adelicUnitaryGroup.coe_reindexEquiv, Equiv.coe_reindexGL,
        adelicUnitaryGroup.coe_negEquiv, hk]
      refine Matrix.ext fun ⟨i', i⟩ ⟨j', j⟩ ↦ ?_
      simp only [adelicUnitaryGroup.coe_onHom_fst, adelicUnitaryGroup.coe_onHom_snd,
        adelicUnitaryGroup.coe_negEquiv, coe_units_inv, Equiv.prodComm_symm, Equiv.coe_prodComm,
        submatrix_apply, Prod.swap_prod_mk, kroneckerMap_apply, transpose_apply, mul_comm,
        InvMemClass.coe_inv, Prod.fst_inv, Prod.snd_inv, inv_inv]
  have h_conj : conj (W.weilMultiplier
      (adelicUnitaryGroup.onHom E s' (-s) (h, adelicUnitaryGroup.negEquiv E s g))) =
        z * conj (W.weilMultiplier k) := by
    rw [h_t, conj_weilMultiplier_negEquiv, weilMultiplier_inv]
  -- `υ` has modulus one on norm-one ideles.
  have h_z : conj z * z = 1 := by
    rw [Complex.conj_mul', W.υ.norm_apply_normOneIdeles (adelicUnitaryGroup.det E _ k⁻¹)]
    norm_num
  have := congrArg conj h_conj
  rw [Complex.conj_conj, map_mul, Complex.conj_conj] at this
  rw [this, ← mul_assoc, mul_comm z, h_z, one_mul]

end TauCeti.WeilData
