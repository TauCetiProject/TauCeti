/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.CliffordGroup
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.RingTheory.GradedAlgebra.Basic
import TauCeti.Algebra.Module.GradedModule.Coarsen

/-!
# Local homogeneity of Clifford units is a closed condition

A Clifford element `x` over a commutative ring `R` is locally homogeneous
(`CliffordAlgebra.IsLocallyHomogeneous`) when some idempotent `e` of `R` makes `e x` even and
`(1 - e) x` odd. For a *unit* `x` of the Clifford algebra of a form on a projective module this is
the vanishing of the products of the coordinates of the even part `x₀` with those of the odd part
`x₁`, that is, `f(x₀) • x₁ = 0` for every linear functional `f`
(`CliffordAlgebra.isLocallyHomogeneous_units_iff`). In this form the condition is given by
equations, with no quantifier over idempotents, so it cuts out a closed subscheme of the unit group
scheme of the Clifford algebra.

If `x y = 1`, the even part of this identity is `x₀ y₀ + x₁ y₁ = 1`. For a linear retraction `φ` of
the scalars, `e = φ(x₀ y₀)` and `1 - e = φ(x₁ y₁)`; the first is a linear combination of
coordinates of `x₀` and the second of coordinates of `x₁`, so `e x₁ = 0` and `(1 - e) x₀ = 0`.
-/

public section

namespace CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}

open TauCeti.GradedAlgebra (proj_mem proj_mul_proj_add_of_mul_eq_one proj_of_mem_ne)

/-- **Local homogeneity of a Clifford unit is a closed condition.** A unit `x` of the Clifford
algebra of a form on a projective module is locally homogeneous exactly when every coordinate of
its even part annihilates its odd part. -/
theorem isLocallyHomogeneous_units_iff [Module.Projective R M] (x : (CliffordAlgebra Q)ˣ) :
    IsLocallyHomogeneous (x : CliffordAlgebra Q) ↔
      ∀ f : Module.Dual R (CliffordAlgebra Q),
        f (GradedAlgebra.proj (evenOdd Q) 0 x) • GradedAlgebra.proj (evenOdd Q) 1
          (x : CliffordAlgebra Q) = 0 := by
  set p := GradedAlgebra.proj (evenOdd Q)
  have hmem (i : ZMod 2) (z : CliffordAlgebra Q) : p i z ∈ evenOdd Q i := proj_mem _ i z
  have hsum (z : CliffordAlgebra Q) : p 0 z + p 1 z = z := by
    simpa only [p, GradedAlgebra.proj_apply] using
      TauCeti.coe_decompose_zero_add_coe_decompose_one (evenOdd Q) z
  rw [isLocallyHomogeneous_iff]
  constructor
  · rintro ⟨e, -, h0, h1⟩ f
    have h1' : e • p 1 x = 0 := by rw [← map_smul, proj_of_mem_ne h0 (by decide)]
    have h0' : (1 - e) • p 0 x = 0 := by rw [← map_smul, proj_of_mem_ne h1 (by decide)]
    have hx : p 0 x = e • p 0 x := by rwa [sub_smul, one_smul, sub_eq_zero] at h0'
    rw [hx, map_smul, smul_eq_mul, mul_comm, mul_smul, h1', smul_zero]
  · intro h
    -- the condition is symmetric in the two parts, as the Clifford algebra is projective
    have h' (f : Module.Dual R (CliffordAlgebra Q)) : f (p 1 x) • p 0 x = 0 := by
      refine (Module.forall_dual_apply_eq_zero_iff R _).mp fun g ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, h g, map_zero]
    obtain ⟨φ, hφ⟩ := exists_leftInverse_algebraMap_of_projective Q
    have hφ1 : φ 1 = 1 := by simpa using hφ 1
    set y : CliffordAlgebra Q := ((x⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
    have hone : p 0 x * p 0 y + p 1 x * p 1 y = 1 :=
      proj_mul_proj_add_of_mul_eq_one (Units.mul_inv x)
    set e := φ (p 0 x * p 0 y)
    have he' : 1 - e = φ (p 1 x * p 1 y) := by
      rw [← hφ1, ← hone, map_add, add_sub_cancel_left]
    have h1 : e • p 1 x = 0 := h (φ ∘ₗ LinearMap.mulRight R (p 0 y))
    have h0 : (1 - e) • p 0 x = 0 := by
      rw [he']
      exact h' (φ ∘ₗ LinearMap.mulRight R (p 1 y))
    refine ⟨e, ?_, ?_, ?_⟩
    · have : (1 - e) * e = 0 := by
        rw [← smul_eq_mul, ← map_smul, ← smul_mul_assoc, h0, zero_mul, map_zero]
      rw [sub_mul, one_mul, sub_eq_zero] at this
      exact this.symm
    · rw [← hsum x, smul_add, h1, add_zero]
      exact Submodule.smul_mem _ _ (hmem 0 _)
    · rw [← hsum x, smul_add, h0, zero_add]
      exact Submodule.smul_mem _ _ (hmem 1 _)

end CliffordAlgebra
