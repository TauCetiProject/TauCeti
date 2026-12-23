/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseChange
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Map
public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension

/-!
# Integrality of the Galois action and of base change at a place

For CM fields `E'/E`, this file describes the local components of the Galois action of
`Gal(E'/E)` and of base change on the finite adelic unitary group `G_f(E') = U_n(𝔸_{E'}^∞)`,
as far as integrality at a place is concerned.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.proj_galoisAction_mem_range_iff`: `σ` carries the elements
  integral at `σ⁻¹ • u` to the elements integral at `u`.
* `TauCeti.finiteAdelicUnitaryGroup.proj_iterate_galoisAction_mem_range_iff`: the same for `σ ^ i`.
* `TauCeti.finiteAdelicUnitaryGroup.unitarySubgroupUnitsEquiv_galoisAction`: in matrix form, the
  action of `σ` is `Matrix.unitaryMap`.
* `TauCeti.finiteAdelicUnitaryGroup.coe_proj_eq_mapMatrix`: the component at `u` as a matrix.
* `TauCeti.finiteAdelicUnitaryGroup.proj_baseChange_mem_range_iff`: a base change is integral at
  `u` exactly when the element is integral at the place below `u`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti.GlobalNumberFields
open TauCeti Matrix
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E E' : Type*} [Field E] [NumberField E] [IsCMField E] [Field E'] [NumberField E']
  [IsCMField E'] [Algebra E E'] {n : ℕ}

omit [NumberField E] [IsCMField E] in
/-- `σ` carries the elements integral at `σ⁻¹ • u` to the elements integral at `u`. -/
theorem proj_galoisAction_mem_range_iff (σ : E' ≃ₐ[E] E') (u : HeightOneSpectrum (𝓞 E'))
    (g : finiteAdelicUnitaryGroup E' (Fin n)) :
    proj E' (Fin n) u (galoisAction E (Fin n) σ g) ∈
        (GeneralLinearGroup.map (n := Fin n) (u.adicCompletionIntegers E').subtype).range ↔
      proj E' (Fin n) (σ⁻¹ • u) g ∈ (GeneralLinearGroup.map (n := Fin n)
        ((σ⁻¹ • u).adicCompletionIntegers E').subtype).range := by
  have hval (x : E') : u.valuation E' (σ.toRingEquiv x) = (σ⁻¹ • u).valuation E' x :=
    valuation_apply_eq_of_asIdeal_eq_smul σ (by rw [asIdeal_smul, smul_inv_smul]) x
  rw [galoisAction_apply, proj_mapEquiv σ.toRingEquiv hval]
  exact GeneralLinearGroup.map_mem_range_map_subtype_iff
    (r := ((σ⁻¹ • u).adicCompletionIntegers E').toSubring)
    (s := (u.adicCompletionIntegers E').toSubring)
    (fun _ ↦ adicCompletionCongr_mem_adicCompletionIntegers_iff _)

omit [NumberField E] [IsCMField E] in
/-- `σ ^ i` carries the elements integral at `(σ ^ i)⁻¹ • u` to the elements integral at `u`. -/
theorem proj_iterate_galoisAction_mem_range_iff (σ : E' ≃ₐ[E] E') (i : ℕ)
    (u : HeightOneSpectrum (𝓞 E')) (g : finiteAdelicUnitaryGroup E' (Fin n)) :
    proj E' (Fin n) u ((galoisAction E (Fin n) σ)^[i] g) ∈
        (GeneralLinearGroup.map (n := Fin n) (u.adicCompletionIntegers E').subtype).range ↔
      proj E' (Fin n) ((σ ^ i)⁻¹ • u) g ∈ (GeneralLinearGroup.map (n := Fin n)
        (((σ ^ i)⁻¹ • u).adicCompletionIntegers E').subtype).range := by
  induction i generalizing u with
  | zero => rw [Function.iterate_zero_apply, pow_zero, inv_one, one_smul]
  | succ i ih =>
    rw [Function.iterate_succ_apply', proj_galoisAction_mem_range_iff, ih, pow_succ',
      _root_.mul_inv_rev, mul_smul]

omit [NumberField E] [IsCMField E] in
/-- Under `unitarySubgroupUnitsEquiv`, the action of `σ` is `Matrix.unitaryMap`. -/
theorem unitarySubgroupUnitsEquiv_galoisAction (σ : E' ≃ₐ[E] E')
    (g : finiteAdelicUnitaryGroup E' (Fin n)) :
    unitarySubgroupUnitsEquiv (galoisAction E (Fin n) σ g) =
      Matrix.unitaryMap (finiteAdeleEquiv E' E' σ.toRingEquiv : 𝔸ᶠ[E'] →+* 𝔸ᶠ[E'])
        (RingEquiv.finiteAdeleEquiv_star σ.toRingEquiv) (unitarySubgroupUnitsEquiv g) :=
  Subtype.ext <| (Matrix.ext fun i j ↦ by simp [galoisAction_apply] :
    (unitarySubgroupUnitsEquiv (galoisAction E (Fin n) σ g) : Matrix (Fin n) (Fin n) 𝔸ᶠ[E']) =
      (unitarySubgroupUnitsEquiv g : Matrix (Fin n) (Fin n) 𝔸ᶠ[E']).map
        (finiteAdeleEquiv E' E' σ.toRingEquiv : 𝔸ᶠ[E'] →+* 𝔸ᶠ[E'])).trans
    (Matrix.coe_unitaryMap _ _ _).symm

/-- The component at `u` of an element, as a matrix. -/
theorem coe_proj_eq_mapMatrix (u : HeightOneSpectrum (𝓞 E'))
    (g : finiteAdelicUnitaryGroup E' (Fin n)) :
    ((proj E' (Fin n) u g : GL (Fin n) (u.adicCompletion E')) :
        Matrix (Fin n) (Fin n) (u.adicCompletion E')) =
      (FiniteAdeleRing.proj E' u).toRingHom.mapMatrix
        (unitarySubgroupUnitsEquiv g : Matrix (Fin n) (Fin n) 𝔸ᶠ[E']) :=
  Matrix.ext fun i j ↦ by simp [proj_apply]

/-- The base change of `g` is integral at a place `u` of `E'` exactly when `g` is integral at the
place of `E` below `u`. -/
theorem proj_baseChange_mem_range_iff (g : finiteAdelicUnitaryGroup E (Fin n))
    (u : HeightOneSpectrum (𝓞 E')) :
    proj E' (Fin n) u (baseChange E E' (Fin n) g) ∈
        (GeneralLinearGroup.map (n := Fin n) (u.adicCompletionIntegers E').subtype).range ↔
      proj E (Fin n) (u.under (𝓞 E)) g ∈ (GeneralLinearGroup.map (n := Fin n)
        ((u.under (𝓞 E)).adicCompletionIntegers E).subtype).range := by
  rw [proj_baseChange]
  exact GeneralLinearGroup.map_mem_range_map_subtype_iff
    (r := ((u.under (𝓞 E)).adicCompletionIntegers E).toSubring)
    (s := (u.adicCompletionIntegers E').toSubring)
    (f := adicCompletionExtension E E' (u.under (𝓞 E)) u)
    (fun y ↦ adicCompletionExtension_mem_adicCompletionIntegers_iff E E' _ u y)

end TauCeti.finiteAdelicUnitaryGroup
