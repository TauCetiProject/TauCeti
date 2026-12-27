/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Cusps
public import TauCeti.LinearAlgebra.Projectivization.PSL.Stabilizer

/-!
# Strict periods and the translations at a cusp

Mathlib's `Subgroup.strictPeriods G` is the additive group of the `x` with `!![1, x; 0, 1] ∈ G`,
the translation parameters at `∞` of a subgroup `G` of `GL₂`. This file describes the translations
at any other point in the same terms. For a field `K`, a subgroup `Γ ≤ GL₂(K)` and a point
`c = σ ∞` of `ℙ¹(K)` with `σ ∈ GL₂(K)`, the translations of `Γ` at `c` are the elements
`σ !![1, b; 0, 1] σ⁻¹` of `Γ`
(`Matrix.SpecialLinearGroup.mem_map_toGL_lineStab_iff_exists_conj`), and the parameters `b` are the
strict periods of the conjugate `σ⁻¹ Γ σ`.

## Main definitions

* `Subgroup.strictPeriodsConjEquiv`: for `σ ∞ = c`, the isomorphism from the strict periods of
  `σ⁻¹ Γ σ` to the translations of `Γ` at `c`.

## Main results

* `Subgroup.mem_strictPeriods_conjAct_inv_iff`: `b` is a strict period of `σ⁻¹ Γ σ` iff
  `σ !![1, b; 0, 1] σ⁻¹ ∈ Γ`.
-/

public section

open scoped LinearAlgebra.Projectivization Pointwise

namespace Subgroup

open Matrix Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup

/-- The strict periods of the conjugate `g⁻¹ G g` are the `x` with `g !![1, x; 0, 1] g⁻¹ ∈ G`: they
are the translation parameters of `G` at the point `g ∞`. -/
theorem mem_strictPeriods_conjAct_inv_iff {R : Type*} [Ring R] {G : Subgroup (GL (Fin 2) R)}
    {g : GL (Fin 2) R} {x : R} :
    x ∈ ((ConjAct.toConjAct g)⁻¹ • G).strictPeriods ↔ g * upperRightHom x * g⁻¹ ∈ G := by
  rw [mem_strictPeriods_iff, mem_pointwise_smul_iff_inv_smul_mem]
  simp [ConjAct.smul_def]

variable {K : Type*} [Field K]

/-- **The translations of `Γ` at `c = σ ∞`** are isomorphic to the strict periods of `σ⁻¹ Γ σ`:
the strict period `b` corresponds to the translation `σ !![1, b; 0, 1] σ⁻¹`. -/
noncomputable def strictPeriodsConjEquiv (Γ : Subgroup (GL (Fin 2) K)) {c : ℙ K (Fin 2 → K)}
    (σ : GL (Fin 2) K) (hσ : σ • Projectivization.mk K ![(1 : K), 0] (by simp) = c) :
    Multiplicative ((ConjAct.toConjAct σ)⁻¹ • Γ).strictPeriods ≃*
      ((lineStab c.submodule).map toGL).subgroupOf Γ :=
  MulEquiv.ofBijective (M := Multiplicative ((ConjAct.toConjAct σ)⁻¹ • Γ).strictPeriods)
    (N := ((lineStab c.submodule).map toGL).subgroupOf Γ)
    (F := _ →* _)
    { toFun b := ⟨⟨σ * upperRightHom (b.toAdd : K) * σ⁻¹,
          mem_strictPeriods_conjAct_inv_iff.mp b.toAdd.property⟩,
        (mem_map_toGL_lineStab_iff_exists_conj hσ).mpr ⟨_, rfl⟩⟩
      map_one' := Subtype.ext <| Subtype.ext <| by
        simp only [toAdd_one, ZeroMemClass.coe_zero, AddChar.map_zero_eq_one, mul_one,
          mul_inv_cancel, Subgroup.coe_one]
      map_mul' a b := Subtype.ext <| Subtype.ext <| by
        simp only [toAdd_mul, AddSubgroup.coe_add, AddChar.map_add_eq_mul, Subgroup.coe_mul]
        group }
    ⟨fun a b h ↦ by
      have h' : σ * upperRightHom (a.toAdd : K) * σ⁻¹ = σ * upperRightHom (b.toAdd : K) * σ⁻¹ :=
        congrArg
          (fun x : ((lineStab c.submodule).map toGL).subgroupOf Γ ↦ ((x : Γ) : GL (Fin 2) K)) h
      exact Multiplicative.toAdd.injective <| Subtype.ext <|
        injective_upperRightHom (mul_left_cancel (mul_right_cancel h')),
    fun ⟨⟨g, hgΓ⟩, hg⟩ ↦ by
      obtain ⟨b, rfl⟩ := (mem_map_toGL_lineStab_iff_exists_conj hσ).mp (mem_subgroupOf.mp hg)
      exact ⟨Multiplicative.ofAdd ⟨b, mem_strictPeriods_conjAct_inv_iff.mpr hgΓ⟩, rfl⟩⟩

@[simp]
theorem coe_strictPeriodsConjEquiv_apply (Γ : Subgroup (GL (Fin 2) K)) {c : ℙ K (Fin 2 → K)}
    (σ : GL (Fin 2) K) (hσ : σ • Projectivization.mk K ![(1 : K), 0] (by simp) = c)
    (b : Multiplicative ((ConjAct.toConjAct σ)⁻¹ • Γ).strictPeriods) :
    ((strictPeriodsConjEquiv Γ σ hσ b : Γ) : GL (Fin 2) K) =
      σ * upperRightHom (b.toAdd : K) * σ⁻¹ :=
  (rfl)

end Subgroup
