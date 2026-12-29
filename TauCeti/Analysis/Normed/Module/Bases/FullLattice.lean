/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Analysis.Normed.Ring.IntegralScalars
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.Analysis.Normed.Module.Bases.CoordinateLattice

/-!
# Determinant bounds for full lattices over the integral scalars of a place

Let `place : 𝕜 →+* K` be a ring homomorphism from a field `𝕜` into an ultrametric normed field `K`,
with valuation ring `𝒪 = place.integralScalarSubring` of elements `a ∈ 𝕜` satisfying
`‖place a‖ ≤ 1`. Every full `𝒪`-lattice `L` in a `𝕜`-vector space `E` is the coordinate-integral
submodule of a finite `𝕜`-basis (`RingHom.exists_basis_coordinateIntegralSubmodule_eq`), bridging
the basis-dependent coordinate-lattice determinant bound to arbitrary full `𝒪`-lattices. Over an
algebraically closed field `𝕜`, the determinant bound also holds for any subset `L` into which
every nonzero vector can be scaled maximally for `place`, without assuming `L` is a full lattice
or `E` is finite-dimensional:

* `RingHom.norm_det_le_inv_of_comp_preserves_fullLattice`: if `Λ` has determinant norm at least
  `c > 0` and `Λ ∘ T` preserves a full `𝒪`-lattice `L` on `Z`, then `‖place (det T)‖ ≤ c⁻¹`.
* `RingHom.norm_det_le_inv_of_comp_preserves_of_exists_smul_mem_maximal`: over an algebraically
  closed field `𝕜`, if every nonzero vector scales maximally into `L` for `place`, `Λ` has
  determinant norm at least `c > 0`, and `Λ ∘ T` preserves `L`, then `‖place (det T)‖ ≤ c⁻¹`.

## Attribution

Adapted from `New.Data.IsComparisonOperator.norm_padic_det_liftCompression_le` in
`src/New/OneLift/LiftVolumeHeight.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from `lsernau/grh-lean`, Copyright 2026 Anthropic, PBC).
-/

public section

open Module TauCeti

namespace RingHom

/-- Over an algebraically closed field `𝕜`, if every nonzero vector can be scaled maximally into a
set `L` for `place`, an auxiliary operator `Λ` has determinant norm at least `c > 0`, and `Λ ∘ T`
preserves `L`, then `‖place (det T)‖ ≤ c⁻¹`. -/
theorem norm_det_le_inv_of_comp_preserves_of_exists_smul_mem_maximal
    {𝕜 E K : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [SeminormedRing K] [NormMulClass K]
    (place : 𝕜 →+* K) (L : Set E)
    (hmax : ∀ x : E, x ≠ 0 → ∃ s : 𝕜, s • x ∈ L ∧ ∀ α : 𝕜, α • s • x ∈ L → ‖place α‖ ≤ 1)
    (T Λ : Module.End 𝕜 E) {c : ℝ} (hc : 0 < c)
    (hdet : c ≤ ‖place (LinearMap.det Λ)‖)
    (hcomp : ∀ x ∈ L, Λ (T x) ∈ L) :
    ‖place (LinearMap.det T)‖ ≤ c⁻¹ := by
  refine place.norm_det_le_inv_of_norm_det_comp_le_one hc hdet ?_
  have hone : ‖(1 : K)‖ ≤ 1 := by
    have hmul : ‖(1 : K)‖ * ‖(1 : K)‖ = ‖(1 : K)‖ := by rw [← norm_mul, mul_one]
    nlinarith [norm_nonneg (1 : K)]
  by_cases hfin : Module.Finite 𝕜 E
  · rw [Module.End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _)]
    have hprod : ∀ s : Multiset 𝕜, (∀ a ∈ s, ‖place a‖ ≤ 1) → ‖place s.prod‖ ≤ 1 := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simpa only [Multiset.prod_zero, map_one] using hone
      | cons a s ih =>
        rw [Multiset.prod_cons, map_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (hs a (Multiset.mem_cons_self a s))).trans
          (ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb))
    refine hprod _ fun a ha ↦ ?_
    have heig : Module.End.HasEigenvalue (Λ ∘ₗ T) a :=
      (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr (Polynomial.isRoot_of_mem_roots ha)
    obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    obtain ⟨s, hs_mem, hs_max⟩ := hmax v hv.2
    refine hs_max a ?_
    simpa only [← LinearMap.comp_apply, map_smul, hv.apply_eq_smul, smul_comm s a] using
      hcomp (s • v) hs_mem
  · rw [LinearMap.det_eq_one_of_not_module_finite hfin, map_one]
    exact hone

variable {𝕜 E K : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [NormedField K] [IsUltrametricDist K]

/-- If an auxiliary operator `Λ` with determinant norm at least `c > 0` clears `T` into a full
`place.integralScalarSubring`-lattice `L` on `Z`, then `‖place (det T)‖ ≤ c⁻¹`. -/
theorem norm_det_le_inv_of_comp_preserves_fullLattice (place : 𝕜 →+* K)
    (L : Submodule place.integralScalarSubring E) [L.IsFullLattice 𝕜]
    (Z : Submodule 𝕜 E) (T Λ : Module.End 𝕜 Z) {c : ℝ} (hc : 0 < c)
    (hdet : c ≤ ‖place (LinearMap.det Λ)‖)
    (hcomp : ∀ z : Z, (z : E) ∈ L → ((Λ (T z) : Z) : E) ∈ L) :
    ‖place (LinearMap.det T)‖ ≤ c⁻¹ := by
  obtain ⟨b, hb⟩ := place.exists_basis_coordinateIntegralSubmodule_eq L
  have : FiniteDimensional 𝕜 E := Module.Finite.of_basis b
  refine place.norm_det_le_inv_of_comp_preserves_coordinateIntegralLattice b Z T Λ hc hdet
    fun z hz ↦ ?_
  rw [mem_coordinateIntegralLattice, ← mem_coordinateIntegralSubmodule, hb] at hz ⊢
  exact hcomp z hz

end RingHom
