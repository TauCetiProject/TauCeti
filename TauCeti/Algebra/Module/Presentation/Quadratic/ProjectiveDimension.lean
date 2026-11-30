/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
public import TauCeti.Algebra.Module.Presentation.Quadratic

import Mathlib.Algebra.Module.Shrink
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Projective dimension of quadratically presented modules

If a quadratic presentation `R^m →φ R^m →π N → 0` has a relation determinant that is a
non-zero-divisor (in particular, whenever `Fitt₀(N)` contains a non-zero-divisor), then the
relation map is injective and `N` has projective dimension at most one.

## Main results

* `TauCeti.QuadraticPresentation.hasProjectiveDimensionLE_one_of_det_mem_nonZeroDivisors`: a
  regular relation determinant implies `HasProjectiveDimensionLE (ModuleCat.of R N) 1`.
* `TauCeti.IsQuadraticallyPresented.hasProjectiveDimensionLE_one_of_mem_fittingIdeal`: a
  quadratically presented module whose zeroth Fitting ideal contains a non-zero-divisor has
  projective dimension at most one.
-/

public section

noncomputable section

open CategoryTheory Module

namespace TauCeti

universe u v

namespace QuadraticPresentation

/-- If the determinant of the relation matrix of a quadratic presentation is a non-zero-divisor,
then the presented module has projective dimension at most one. -/
theorem hasProjectiveDimensionLE_one_of_det_mem_nonZeroDivisors {R : Type u} [CommRing R]
    {N : Type v} [AddCommGroup N] [Module R N] [Small.{v} R] (P : QuadraticPresentation R N)
    (hdet : P.rel.det ∈ nonZeroDivisors R) :
    HasProjectiveDimensionLE (ModuleCat.of R N) 1 := by
  let e := Shrink.linearEquiv.{v} R (Fin P.size → R)
  let g : Shrink.{v} (Fin P.size → R) →ₗ[R] N := P.gen.comp e.toLinearMap
  have : Module.Projective R (Shrink.{v} (Fin P.size → R)) := Module.Projective.of_equiv e.symm
  rw [g.hasProjectiveDimensionLE_succ_iff_ker (P.gen_surjective.comp e.surjective) 0,
    ← projective_iff_hasProjectiveDimensionLE_zero, ← IsProjective.iff_projective]
  let φ : (Fin P.size → R) →ₗ[R] Shrink.{v} (Fin P.size → R) :=
    e.symm.toLinearMap.comp (Matrix.toLin' P.rel)
  have hφ_inj : Function.Injective φ :=
    e.symm.injective.comp fun _ _ hvw ↦
      Matrix.mulVec_injective_of_det_mem_nonZeroDivisors hdet
        (by rwa [Matrix.toLin'_apply, Matrix.toLin'_apply] at hvw)
  have hrange : LinearMap.range φ = LinearMap.ker g := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.mem_ker,
      φ, g]
    constructor
    · rintro ⟨y, rfl⟩
      rw [e.apply_symm_apply]
      exact LinearMap.mem_ker.mp (P.range_rel_eq_ker ▸ LinearMap.mem_range_self _ y)
    · intro hx
      obtain ⟨y, hy⟩ := P.range_rel_eq_ker.symm ▸ (LinearMap.mem_ker.mpr hx)
      exact ⟨y, by rw [hy, e.symm_apply_apply]⟩
  exact Module.Projective.of_equiv ((LinearEquiv.ofInjective φ hφ_inj).trans
    (LinearEquiv.ofEq _ _ hrange))

end QuadraticPresentation

/-- A quadratically presented module whose zeroth Fitting ideal contains a non-zero-divisor has
projective dimension at most one. -/
theorem IsQuadraticallyPresented.hasProjectiveDimensionLE_one_of_mem_fittingIdeal {R : Type u}
    [CommRing R] {N : Type v} [AddCommGroup N] [Module R N] [Module.Finite R N] [Small.{v} R]
    (h : IsQuadraticallyPresented R N) {d : R} (hd : d ∈ fittingIdeal R N 0)
    (hreg : d ∈ nonZeroDivisors R) :
    HasProjectiveDimensionLE (ModuleCat.of R N) 1 := by
  obtain ⟨P⟩ := h.nonempty
  exact P.hasProjectiveDimensionLE_one_of_det_mem_nonZeroDivisors
    (P.det_mem_nonZeroDivisors_of_mem_fittingIdeal hd hreg)

end TauCeti
