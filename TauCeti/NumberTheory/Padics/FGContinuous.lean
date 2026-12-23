/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import TauCeti.Topology.Algebra.Module.FGContinuous.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.NumberTheory.Padics.Module
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.Topology.Algebra.Ring.Compact

/-!
# FG-continuous functions over `ℤ_p`

Let `M` be a `ℤ_p`-module without a topology. A function from a topological space to `M` is
FG-continuous (`TauCeti.FGContinuous ℤ_[p]`) when it takes values in a finitely generated
`ℤ_p`-submodule and is continuous for the `p`-adic topology of that submodule
(`TauCeti.fgContinuous_padicInt_iff`).

The two basic cases, for functions on a compact space, are opposite to each other. If every
element of `M` is killed by a power of `p`, for instance if `M` is an `𝔽_p`-algebra or `ℚ_p / ℤ_p`,
the FG-continuous functions are the locally constant ones
(`TauCeti.fgContinuous_padicInt_iff_isLocallyConstant`). If `M` is a finite-dimensional
vector space over `ℚ_p`, they are all the functions that are continuous for the `p`-adic topology
(`TauCeti.fgContinuous_padicInt_iff_continuous`), which can have infinite image.
-/

public section

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {S : Type*} [TopologicalSpace S]

/-- A function to a `ℤ_p`-module is FG-continuous exactly when it takes values in a finitely
generated submodule and is continuous for the `p`-adic topology of that submodule. -/
theorem fgContinuous_padicInt_iff {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    {f : S → M} : FGContinuous ℤ_[p] f ↔
      ∃ (N : Submodule ℤ_[p] M) (h : ∀ s, f s ∈ N), N.FG ∧
        @Continuous S N _ ((Ideal.span {(p : ℤ_[p])}).adicModuleTopology N) fun s ↦ ⟨f s, h s⟩ := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  exact (IsLocalRing.isAdic_maximalIdeal ℤ_[p]).fgContinuous_iff

variable [CompactSpace S]

/-- On a compact space, the FG-continuous functions to a `ℤ_p`-module in which every element is
killed by a power of `p`, for instance to an `𝔽_p`-algebra or to `ℚ_p / ℤ_p`, are the locally
constant functions. -/
theorem fgContinuous_padicInt_iff_isLocallyConstant {M : Type*} [AddCommGroup M]
    [Module ℤ_[p] M] (h : ∀ m : M, ∃ n : ℕ, (p : ℤ_[p]) ^ n • m = 0) {f : S → M} :
    FGContinuous ℤ_[p] f ↔ IsLocallyConstant f :=
  fgContinuous_iff_isLocallyConstant_of_isOpen_torsionOf fun m ↦ by
    obtain ⟨n, hn⟩ := h m
    exact AddSubgroup.isOpen_mono (H₁ := (Ideal.span {(p : ℤ_[p]) ^ n}).toAddSubgroup)
      (H₂ := (Ideal.torsionOf ℤ_[p] M m).toAddSubgroup)
      ((Ideal.span_singleton_le_iff_mem _).2 ((Ideal.mem_torsionOf_iff _ _).2 hn))
      (PadicInt.isOpen_span_pow n)

/-- On a compact space, the FG-continuous functions to a finite-dimensional Hausdorff topological
vector space over `ℚ_p` are the continuous functions. -/
theorem fgContinuous_padicInt_iff_continuous {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℚ_[p] V] [T2Space V] {f : S → V} :
    FGContinuous ℤ_[p] f ↔ Continuous f :=
  have : ContinuousSMul ℤ_[p] V := IsScalarTower.continuousSMul ℚ_[p]
  let b := Module.finBasis ℚ_[p] V
  fgContinuous_iff_continuous_of_isOpen (Submodule.fg_span (Set.finite_range b))
    b.isOpen_span_padicInt

end TauCeti
