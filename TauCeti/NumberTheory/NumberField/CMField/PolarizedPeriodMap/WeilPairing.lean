/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap

/-!
# The Weil pairing of a polarized period map, through the adelic character

For PEL data `D` with element `ξ`, the value `ψ_f (ξ wᴴ v)` of the standard character of the
finite adeles is `1` on integral vectors
(`TauCeti.PELData.finiteAdeleAddChar_xi_mul_dotProduct_eq_one`), so `ψ_f (u m ξ zᴴ y)` does not
change when `y` and `z` are moved by integral vectors, as long as `m y`, `m z` and `u` are
integral (`TauCeti.PELData.finiteAdeleAddChar_mul_xi_dotProduct_add`).

For a polarized period map `Y` for `g`, with `g* β_Y g = ε·1`, the phase
`exp (2πi m E_B (Q z, Q y))` of the Riemann form on period points is
`ψ_f (-ε m ξ (g⁻¹ z)ᴴ (g⁻¹ y))`
(`TauCeti.PolarizedPeriodMap.exists_circleExp_riemannForm_periodPoint`). This computes the Weil
pairing of the full level structure of a model on `Y`.

## Main results

* `TauCeti.PELData.finiteAdeleAddChar_mul_xi_dotProduct_add`: change of representatives in the
  pairing `ψ_f (u m ξ zᴴ y)`.
* `TauCeti.PolarizedPeriodMap.exists_circleExp_riemannForm_periodPoint`: the Riemann form on
  period points, through `ψ_f`.

## References

* Compare `New.Variety.fourierChar_polarisationForm` and the proof of
  `New.ThetaObject.TorusModel.fullStructure` in `src/Lib/Shimura/Uniformisation/TorusModel.lean`
  of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
  TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.PELData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] (D : PELData E Φ φ₀ n)

/-- `ψ_f (ξ wᴴ v) = 1` for integral vectors `w` and `v`. -/
theorem finiteAdeleAddChar_xi_mul_dotProduct_eq_one {w v : n → 𝔸ᶠ[E]}
    (hw : ∀ k, w k ∈ integralAdeles (𝓞 E) E) (hv : ∀ k, v k ∈ integralAdeles (𝓞 E) E) :
    finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] D.xi * (star w ⬝ᵥ v)) = 1 := by
  refine (D.mem_dualTorsion_iff v).1 ?_ w hw
  convert D.dualTorsion.zero_mem
  ext k
  exact (Submodule.Quotient.mk_eq_zero _).2 (hv k)

/-- **Changing representatives in the pairing.** For an integral `u`, vectors `y`, `z` with
`m • y` and `m • z` integral, and integral `p`, `q`, the value `ψ_f (u m ξ zᴴ y)` does not change
when `y` and `z` are replaced by `y + p` and `z + q`. -/
theorem finiteAdeleAddChar_mul_xi_dotProduct_add {u : 𝔸ᶠ[E]} (hu : u ∈ integralAdeles (𝓞 E) E)
    (m : ℕ) {y z p q : n → 𝔸ᶠ[E]} (hy : ∀ k, m • y k ∈ integralAdeles (𝓞 E) E)
    (hz : ∀ k, m • z k ∈ integralAdeles (𝓞 E) E) (hp : ∀ k, p k ∈ integralAdeles (𝓞 E) E)
    (hq : ∀ k, q k ∈ integralAdeles (𝓞 E) E) :
    finiteAdeleAddChar E (u * (m * (algebraMap E 𝔸ᶠ[E] D.xi * (star (z + q) ⬝ᵥ (y + p))))) =
      finiteAdeleAddChar E (u * (m * (algebraMap E 𝔸ᶠ[E] D.xi * (star z ⬝ᵥ y)))) := by
  have key : u * (m * (algebraMap E 𝔸ᶠ[E] D.xi * (star (z + q) ⬝ᵥ (y + p)))) =
      u * (m * (algebraMap E 𝔸ᶠ[E] D.xi * (star z ⬝ᵥ y))) +
        algebraMap E 𝔸ᶠ[E] D.xi * (star (m • z) ⬝ᵥ u • p) +
        algebraMap E 𝔸ᶠ[E] D.xi * (star q ⬝ᵥ u • (m • y)) +
        algebraMap E 𝔸ᶠ[E] D.xi * (star q ⬝ᵥ (m • u) • p) := by
    rw [star_nsmul, smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, star_add, add_dotProduct, dotProduct_add, dotProduct_add]
    simp only [nsmul_eq_mul, smul_eq_mul]
    ring
  have hint {u' : 𝔸ᶠ[E]} (hu' : u' ∈ integralAdeles (𝓞 E) E) {w v : n → 𝔸ᶠ[E]}
      (hw : ∀ k, w k ∈ integralAdeles (𝓞 E) E) (hv : ∀ k, v k ∈ integralAdeles (𝓞 E) E) :
      finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] D.xi * (star w ⬝ᵥ u' • v)) = 1 :=
    D.finiteAdeleAddChar_xi_mul_dotProduct_eq_one hw fun k ↦ mul_mem hu' (hv k)
  rw [key, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
    hint hu (w := m • z) hz hp, hint hu (v := m • y) hq hy, hint (nsmul_mem hu m) hq hp,
    mul_one, mul_one, mul_one]

end TauCeti.PELData

namespace TauCeti.PolarizedPeriodMap

open Real

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g : GL n 𝔸ᶠ[E]}
  {ℓ : Matrix n n ℂ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (Y : PolarizedPeriodMap D g ℓ V)

/-- **The Riemann form on period points, through `ψ_f`.** For a unit `ε` of `Ô_ℚ` with
`g* β_Y g = ε·1`, the value `exp (2πi m E_B (Q z, Q y))` is `ψ_f (-ε m ξ (g⁻¹ z)ᴴ (g⁻¹ y))`. -/
theorem exists_circleExp_riemannForm_periodPoint :
    ∃ ε : (integralAdeles ℤ ℚ)ˣ, ∀ (m : ℕ) (y z : n → E),
      Circle.exp (2 * π * (m * Y.form.riemannForm (Y.periodPoint z) (Y.periodPoint y))) =
        finiteAdeleAddChar E (-(zhatUnitsMap E ε * ((m : 𝔸ᶠ[E]) * (algebraMap E 𝔸ᶠ[E] D.xi *
          (star ((↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (z i)) ⬝ᵥ
            (↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (y i)))))) := by
  obtain ⟨ε, hε⟩ := Y.isFrameFor.exists_algebraMap_star_dotProduct_mulVec
  refine ⟨ε, fun m y z ↦ ?_⟩
  have h : -(zhatUnitsMap E ε * ((m : 𝔸ᶠ[E]) * (algebraMap E 𝔸ᶠ[E] D.xi *
      (star ((↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (z i)) ⬝ᵥ
        (↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (y i))))) =
      algebraMap E 𝔸ᶠ[E] (-(m • (D.xi * (star z ⬝ᵥ Y.formMatrix *ᵥ y)))) := by
    rw [map_neg, map_nsmul, map_mul, hε, nsmul_eq_mul]
    ring
  rw [h, finiteAdeleAddChar_algebraMap, numberFieldTraceChar_apply, fourierChar_apply',
    ContinuousLinearMap.riemannForm_swap, periodPoint_apply, periodPoint_apply,
    Y.riemannForm_periodMap_vecEmbedding, map_neg, map_nsmul, nsmul_eq_mul]
  push_cast
  ring_nf

end TauCeti.PolarizedPeriodMap
