/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap
public import TauCeti.NumberTheory.NumberField.CMField.Basic
public import TauCeti.NumberTheory.NumberField.CMType.PeriodMap.StdCoordinates

/-!
# An eigenline of the CM action on a polarized period map

Let `Y = (β_Y, Q, B)` be a polarized period map onto `V` for PEL data `D` over a CM field `E`
(`TauCeti.PolarizedPeriodMap`), with `ℓ` a negative reflection. The complex coordinates
`V ≅ (ℂ × ℂⁿ⁻¹) × ∏_{φ ≠ φ₀} ℂⁿ` of `TauCeti.CMType.IsPeriodMap.exists_std_equiv`, in which `c ∈ E`
acts through `Q` (`TauCeti.PolarizedPeriodMap.scalarAction`) by `φ₀ (c)` on the first axis, by
`conj φ₀ (c)` on `ℂⁿ⁻¹`, and by `φ (c)` on the `φ`-block, exhibit the first coordinate axis as a
line `ℂ · Y` on which every `c ∈ E` acts by the base embedding `φ₀ (c)`.

`TauCeti.PolarizedPeriodMap.exists_eigenline` records this line together with the following further
fact, used to pin down the signature of the action when the family is spread out over a scheme: for
an integer `b`, the operator `w ↦ c (w) · (conj β − b)` with `c = conj β − b` acting through `Q`,
minus multiplication by the scalar `φ₀ (β − b)`, maps all of `V` into this line. Away from the first
axis the two agree, because `conj φ₀ (conj β) = φ₀ (β)` on `ℂⁿ⁻¹` and, by the defining property
`φ (β) = φ₀ (conj β)` of the PEL datum (`TauCeti.PELData.map_beta`), also `φ (conj β) = φ₀ (β)` on
each `φ`-block; the integer `b` is a scalar common to all embeddings.

## Main results

* `TauCeti.PolarizedPeriodMap.exists_eigenline`: the eigenline `ℂ · Y` for the action of `E`, and
  the residual-line decomposition of `conj β − b` relative to the scalar `φ₀ (β − b)`.

## Provenance

Adapted from the field `exists_eigenline` of `New.ThetaTori.ThetaTorus` in
`src/Lib/Shimura/ThetaModuli/FamilyFromPoints.lean` of leanprover-community/riemann-hypothesis at
commit `bc0e48a9c6` (lineage: grh-lean, https://github.com/lsernau/grh-lean, commit `72fead1`,
Apache 2.0, Copyright 2026 Anthropic, PBC). There the eigenline is cut out on the data of a theta
torus; here it is built from the standard coordinates of the period map and the PEL datum.
-/

public section

noncomputable section

open Complex Matrix NumberField IsDedekindDomain.FiniteAdeleRing
open scoped NumberField.AdeleRing

namespace TauCeti.PolarizedPeriodMap

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g : GL n 𝔸ᶠ[E]}
  {ℓ : Matrix n n ℂ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (x : PolarizedPeriodMap D g ℓ V)

omit [DecidableEq n] in
/-- Complex conjugation sends `φ₀ (conj β − b)` back to `φ₀ (β − b)`: the base embedding of
`conj β − b` is conjugate to that of `β − b`, since `b` is a real integer. -/
private theorem star_apply_conjBeta_sub_intCast (b : ℤ) :
    star ((φ₀ : E →+* ℂ) (star (D.beta : E) - b)) = (φ₀ : E →+* ℂ) ((D.beta : E) - b) := by
  rw [← _root_.NumberField.IsCMField.complexEmbedding_star]
  congr 1
  rw [star_sub, star_star, star_intCast]

omit [DecidableEq n] in
/-- Away from the base place, the embedding `φ` sends `conj β − b` to `φ₀ (β − b)`: by
`TauCeti.PELData.map_beta` and `conj φ₀ (conj β) = φ₀ (β)`, together with `φ (b) = φ₀ (b) = b`. -/
private theorem apply_conjBeta_sub_intCast {φ : Φ} (hφ : φ ≠ φ₀) (b : ℤ) :
    (φ : E →+* ℂ) (star (D.beta : E) - b) = (φ₀ : E →+* ℂ) ((D.beta : E) - b) := by
  rw [map_sub, map_sub, map_intCast, map_intCast]
  congr 1
  rw [_root_.NumberField.IsCMField.complexEmbedding_star,
    show (φ : E →+* ℂ) (D.beta : E) = (φ₀ : E →+* ℂ) (star (D.beta : E)) by
      rw [D.map_beta φ hφ, ← _root_.NumberField.IsCMField.star_eq_ringOfIntegersComplexConj,
        _root_.NumberField.IsCMField.coe_star_ringOfIntegers],
    ← _root_.NumberField.IsCMField.complexEmbedding_star, star_star]

/-- **An eigenline of the CM action.** If `ℓ` is a negative reflection, then there is a nonzero
`Y ∈ V` on which every `c ∈ E` acts through `Q` by the base embedding `φ₀ (c)`, and, for every
integer `b`, a linear form `ξ` on `V` through which the operator
`w ↦ (conj β − b) · w − φ₀ (β − b) · w` factors as `w ↦ ξ (w) · Y`. In other words, the action of
`conj β − b` differs from the scalar `φ₀ (β − b)` only along the line `ℂ · Y`. -/
theorem exists_eigenline (hℓ : ℓ.IsNegReflection) (b : ℤ) :
    ∃ Y : V, Y ≠ 0 ∧ (∀ c : E, x.scalarAction c Y = (φ₀ : E →+* ℂ) c • Y) ∧
      ∃ ξ : V →ₗ[ℂ] ℂ, ∀ w : V,
        x.scalarAction (star (D.beta : E) - b) w -
            (φ₀ : E →+* ℂ) ((D.beta : E) - b) • w = ξ w • Y := by
  obtain ⟨e, he⟩ := x.isPeriodMap.exists_std_equiv hℓ
  -- The action of `c` in the standard coordinates, bridged through `scalarAction`.
  have hstd (c : E) (v : V) :
      e (x.scalarAction c v) =
        (((φ₀ : E →+* ℂ) c * (e v).1.1, star ((φ₀ : E →+* ℂ) c) • (e v).1.2),
          fun φ : {φ : Φ // φ ≠ φ₀} ↦ ((φ : Φ) : E →+* ℂ) c • (e v).2 φ) := by
    rw [show x.scalarAction c v = x.isPeriodMap.scalarAction c v from
      DFunLike.congr_fun (x.coe_scalarAction c) v]
    exact he c v
  -- `Y` is the first coordinate axis.
  set Y : V := e.symm (((1 : ℂ), 0), 0) with hY
  have heY : e Y = (((1 : ℂ), 0), 0) := by rw [hY, e.apply_symm_apply]
  refine ⟨Y, ?_, ?_, ?_⟩
  · rw [hY, Ne, ← map_zero e.symm, e.symm.injective.eq_iff, Prod.mk_eq_zero, Prod.mk_eq_zero]
    simp
  · intro c
    refine e.injective ?_
    rw [hstd, map_smul, heY]
    simp [Prod.ext_iff, funext_iff]
  · refine ⟨((φ₀ : E →+* ℂ) (star (D.beta : E) - (D.beta : E))) •
      (LinearMap.fst ℂ ℂ (Fin (Fintype.card n - 1) → ℂ) ∘ₗ
        (LinearMap.fst ℂ (ℂ × (Fin (Fintype.card n - 1) → ℂ))
          ({φ : Φ // φ ≠ φ₀} → n → ℂ) ∘ₗ e.toLinearMap)), fun w ↦ ?_⟩
    refine e.injective ?_
    rw [map_sub, hstd, map_smul, map_smul, heY]
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun φ ↦ ?_)
    · -- first axis: the scalar `φ₀ (conj β − β)` times the first coordinate
      have key : (φ₀ : E →+* ℂ) (star (D.beta : E) - b) - (φ₀ : E →+* ℂ) ((D.beta : E) - b)
          = (φ₀ : E →+* ℂ) (star (D.beta : E) - (D.beta : E)) := by
        rw [← map_sub]; congr 1; ring
      simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, mul_one, LinearMap.smul_apply,
        LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply, LinearEquiv.coe_toLinearMap]
      rw [← sub_mul, key]
    · -- second axis: the two scalars agree, so the difference vanishes
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_zero]
      rw [star_apply_conjBeta_sub_intCast b, sub_self]
    · -- `φ`-block: the two scalars agree, so the difference vanishes
      simp only [Prod.snd_sub, Pi.sub_apply, Prod.smul_snd, Pi.smul_apply, Pi.zero_apply, smul_zero]
      rw [apply_conjBeta_sub_intCast φ.property b, sub_self]

end TauCeti.PolarizedPeriodMap
