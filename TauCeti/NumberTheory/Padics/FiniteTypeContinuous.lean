/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import TauCeti.Topology.Algebra.Module.FiniteTypeContinuous.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.NumberTheory.Padics.Module
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.Huber.Padic.Basic
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.FiniteModule

/-!
# Finite-type continuous functions over `ℤ_p`

Let `M` be a `ℤ_p`-module without a topology. A function from a topological space to `M` is
finite-type continuous (`TauCeti.FiniteTypeContinuous ℤ_[p]`) when it takes values in a finitely
generated `ℤ_p`-submodule and is continuous for the `p`-adic topology of that submodule
(`TauCeti.finiteTypeContinuous_padicInt_iff`). These are the functions that occur as matrix
coefficients of `p`-adic representations with coefficients in an arbitrary `ℤ_p`-algebra.

The two basic cases, for functions on a compact space, are opposite to each other. If a power of
`p` kills `M`, for instance if `M` is an `𝔽_p`-algebra, the finite-type continuous functions are
the locally constant ones (`TauCeti.finiteTypeContinuous_padicInt_iff_isLocallyConstant`). If `M`
is a finite-dimensional vector space over `ℚ_p`, they are all the functions that are continuous for
the `p`-adic topology (`TauCeti.finiteTypeContinuous_padicInt_iff_continuous`), which can have
infinite image.
-/

public section

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {S : Type*} [TopologicalSpace S]

/-- A function to a `ℤ_p`-module is finite-type continuous exactly when it takes values in a
finitely generated submodule and is continuous for the `p`-adic topology of that submodule. -/
theorem finiteTypeContinuous_padicInt_iff {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    {f : S → M} : FiniteTypeContinuous ℤ_[p] f ↔
      ∃ (N : Submodule ℤ_[p] M) (h : ∀ s, f s ∈ N), N.FG ∧
        @Continuous S N _ ((Ideal.span {(p : ℤ_[p])}).adicModuleTopology N) fun s ↦ ⟨f s, h s⟩ := by
  refine finiteTypeContinuous_iff.trans (exists₂_congr fun N _ ↦ and_congr_right fun hN ↦ ?_)
  have : Module.Finite ℤ_[p] N := .of_fg hN
  rw [← PadicInt.maximalIdeal_eq_span_p,
    Huber.PadicInt.isAdic_maximalIdeal.adicModuleTopology_eq_moduleTopology]

variable [CompactSpace S]

/-- On a compact space, the finite-type continuous functions to a `ℤ_p`-module that is killed by a
power of `p`, for instance to an `𝔽_p`-algebra, are the locally constant functions. -/
theorem finiteTypeContinuous_padicInt_iff_isLocallyConstant {M : Type*} [AddCommGroup M]
    [Module ℤ_[p] M] {n : ℕ} (h : ∀ m : M, (p : ℤ_[p]) ^ n • m = 0) {f : S → M} :
    FiniteTypeContinuous ℤ_[p] f ↔ IsLocallyConstant f :=
  finiteTypeContinuous_iff_isLocallyConstant_of_smul_eq_zero (PadicInt.isOpen_span_pow n)
    fun r hr m ↦ by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    rw [mul_smul, h, smul_zero]

/-- On a compact space, the finite-type continuous functions to a finite-dimensional Hausdorff
topological vector space over `ℚ_p` are the continuous functions. -/
theorem finiteTypeContinuous_padicInt_iff_continuous {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℚ_[p] V] [T2Space V] {f : S → V} :
    FiniteTypeContinuous ℤ_[p] f ↔ Continuous f :=
  have : ContinuousSMul ℤ_[p] V := IsScalarTower.continuousSMul ℚ_[p]
  let b := Module.finBasis ℚ_[p] V
  finiteTypeContinuous_iff_continuous_of_isOpen (Submodule.fg_span (Set.finite_range b))
    b.isOpen_span_padicInt

end TauCeti
