/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap
import TauCeti.NumberTheory.NumberField.Global.Adeles.Denominator

/-!
# Maps of period lattices are rational matrices

Let `Y` and `Y'` be polarized period maps onto `V` and `V'`. A real linear map `F : V → V'` that
maps the period lattice `Λ_0` of `Y` into that of `Y'` and commutes with multiplication by `𝓞_E`
is a matrix `z` over `E` in the coordinates `(E ⊗ ℝ)ⁿ` of the period maps
(`TauCeti.PolarizedPeriodMap.exists_matrix_of_mapsTo`): a rational vector is torsion modulo
`Λ_0`, so its image is rational, and `Eⁿ` spans `(E ⊗ ℝ)ⁿ` over `ℝ`.

## References

* Adapted from the private lemma `exists_matrix_of_maps_periodLattice` in
  `src/Lib/Shimura/Uniformisation/TorusModel.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField

open scoped NumberField.AdeleRing

namespace TauCeti.PolarizedPeriodMap

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g g' : GL n 𝔸ᶠ[E]}
  {ℓ ℓ' : Matrix n n ℂ} {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V']

/-- **Maps of period lattices are rational matrices.** A real linear map `F : V → V'` that maps
the period lattice `Λ_0` of `Y` into that of `Y'` and commutes with multiplication by `𝓞_E` is
given through the period maps by a matrix `z` over `E`: `F (Q w) = Q' (z w)`. -/
theorem exists_matrix_of_mapsTo (Y : PolarizedPeriodMap D g ℓ V)
    (Y' : PolarizedPeriodMap D g' ℓ' V')
    (F : V →ₗ[ℝ] V') (hF : ∀ l ∈ Y.periodLattice, F l ∈ Y'.periodLattice)
    (hc : ∀ (c : 𝓞 E) (v : V), F (Y.scalarAction (algebraMap (𝓞 E) E c) v) =
      Y'.scalarAction (algebraMap (𝓞 E) E c) (F v)) :
    ∃ z : Matrix n n E, ∀ w, F (Y.periodMap w) = Y'.periodMap (Φ.matrixAction z w) := by
  -- a rational point goes to a rational point, as it is torsion modulo `Λ_0`
  have hrat (y : n → E) : ∃ y', F (Y.periodPoint y) = Y'.periodPoint y' := by
    obtain ⟨k, hk0, hk⟩ :=
      NumberField.FiniteAdeleRing.exists_nsmul_adeleQuotient_eq_zero (g.torsionClass y)
    have hmem : Y.periodPoint (k • y) ∈ Y.periodLattice := by
      rw [periodPoint_mem_latticeOver, map_nsmul, hk]
      exact AddSubgroup.zero_mem _
    obtain ⟨y'', -, hy''⟩ := mem_latticeOver.1 (hF _ hmem)
    refine ⟨(k : E)⁻¹ • y'', smul_right_injective V' (Nat.cast_ne_zero.2 hk0 : (k : ℝ) ≠ 0) ?_⟩
    -- cancel `k` against `k⁻¹` in `Eⁿ`, then compare the multiples by `k`
    have hy : Y'.periodPoint (k • ((k : E)⁻¹ • y'')) = F (Y.periodPoint (k • y)) := by
      rw [← Nat.cast_smul_eq_nsmul E, smul_inv_smul₀ (Nat.cast_ne_zero.2 hk0), hy'']
    simp only [Nat.cast_smul_eq_nsmul, map_nsmul] at hy ⊢
    exact hy.symm
  choose f hf using hrat
  have hf_add (a b : n → E) : f (a + b) = f a + f b := Y'.periodPoint_injective <| by
    rw [← hf, map_add, map_add, map_add, hf, hf]
  have hf_smul (c : 𝓞 E) (a : n → E) : f (c • a) = c • f a := Y'.periodPoint_injective <| by
    rw [← hf, ← algebraMap_smul E c a, ← scalarAction_periodPoint, hc, hf, scalarAction_periodPoint,
      algebraMap_smul]
  let f₀ : (n → E) →ₗ[𝓞 E] n → E := { toFun := f, map_add' := hf_add, map_smul' := hf_smul }
  let f₁ := f₀.extendScalarsOfIsLocalization (nonZeroDivisors (𝓞 E)) E
  refine ⟨LinearMap.toMatrix' f₁, fun w ↦ ?_⟩
  have h : F ∘ₗ Y.periodMap.toLinearMap = Y'.periodMap.toLinearMap ∘ₗ
      (Φ.matrixAction (LinearMap.toMatrix' f₁)).restrictScalars ℝ := by
    refine LinearMap.ext_on_range (CMType.span_range_vecEmbedding Φ) fun y ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_restrictScalars,
      CMType.matrixAction_vecEmbedding, LinearMap.toMatrix'_mulVec]
    rw [← periodPoint_apply, ← periodPoint_apply, hf]
    -- `f₁` agrees with `f` on `Eⁿ` by definition
    rfl
  exact LinearMap.congr_fun h w

end TauCeti.PolarizedPeriodMap
