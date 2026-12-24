/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import TauCeti.RepresentationTheory.Continuous.FGContinuous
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

The same dichotomy holds for representations of a locally compact group `W` that are FG-continuous
over `ℤ_p` (`Representation.IsFGContinuous ℤ_[p]`): they are the smooth ones in the first case
(`Representation.isFGContinuous_padicInt_iff_isSmooth`), and those with `p`-adically continuous
orbit maps in the second (`Representation.isFGContinuous_padicInt_iff_forall_continuous`).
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

/-- If an element of a `ℤ_p`-module is killed by a power of `p`, its annihilator is open. -/
theorem isOpen_torsionOf_padicInt {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] {m : M} {n : ℕ}
    (hn : (p : ℤ_[p]) ^ n • m = 0) : IsOpen (Ideal.torsionOf ℤ_[p] M m : Set ℤ_[p]) :=
  Ideal.isOpen_of_isOpen_subideal
    ((Ideal.span_singleton_le_iff_mem _).2 ((Ideal.mem_torsionOf_iff _ _).2 hn))
    (PadicInt.isOpen_span_pow n)

variable [CompactSpace S]

/-- On a compact space, the FG-continuous functions to a `ℤ_p`-module in which every element is
killed by a power of `p`, for instance to an `𝔽_p`-algebra or to `ℚ_p / ℤ_p`, are the locally
constant functions. -/
theorem fgContinuous_padicInt_iff_isLocallyConstant {M : Type*} [AddCommGroup M]
    [Module ℤ_[p] M] (h : ∀ m : M, ∃ n : ℕ, (p : ℤ_[p]) ^ n • m = 0) {f : S → M} :
    FGContinuous ℤ_[p] f ↔ IsLocallyConstant f :=
  fgContinuous_iff_isLocallyConstant_of_isOpen_torsionOf fun m ↦
    let ⟨_, hn⟩ := h m
    isOpen_torsionOf_padicInt hn

/-- On a compact space, the FG-continuous functions to a finite-dimensional Hausdorff topological
vector space over `ℚ_p` are the continuous functions. -/
theorem fgContinuous_padicInt_iff_continuous {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℚ_[p] V] [T2Space V] {f : S → V} :
    FGContinuous ℤ_[p] f ↔ Continuous f :=
  let b := Module.finBasis ℚ_[p] V
  fgContinuous_iff_continuous_of_isOpen (Submodule.fg_span (Set.finite_range b))
    b.isOpen_span_padicInt

end TauCeti

namespace Representation

open TauCeti

variable {p : ℕ} [Fact p.Prime] {Λ W : Type*} [Ring Λ] [Algebra ℤ_[p] Λ] [TopologicalSpace W]
  [CompactlyCoherentSpace W]

/-- Let `V` be a finite-dimensional vector space over `ℚ_p` with its `p`-adic topology, and `Λ` a
`ℤ_p`-algebra over which `V` is a finitely generated module, such as `ℚ_p`. The `Λ`-linear
representations on `V` that are FG-continuous over `ℤ_p` are those with continuous orbit maps. -/
theorem isFGContinuous_padicInt_iff_forall_continuous [Monoid W] {V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    [Module Λ V] [IsScalarTower ℤ_[p] Λ V] [Module.Finite Λ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℚ_[p] V] [T2Space V] {ρ : Representation Λ W V} :
    IsFGContinuous ℤ_[p] ρ ↔ ∀ v, Continuous fun g ↦ ρ g v :=
  let b := Module.finBasis ℚ_[p] V
  isFGContinuous_iff_forall_continuous_of_isOpen (Submodule.fg_span (Set.finite_range b))
    b.isOpen_span_padicInt

/-- If every element of a finitely generated `Λ`-module `M` is killed by a power of `p`, for
instance if `Λ` is an `𝔽_p`-algebra, then the representations on `M` that are FG-continuous over
`ℤ_p` are the smooth ones. -/
theorem isFGContinuous_padicInt_iff_isSmooth [Group W] [SeparatelyContinuousMul W] {M : Type*}
    [AddCommGroup M] [Module ℤ_[p] M] [Module Λ M] [IsScalarTower ℤ_[p] Λ M] [Module.Finite Λ M]
    (h : ∀ m : M, ∃ n : ℕ, (p : ℤ_[p]) ^ n • m = 0) {ρ : Representation Λ W M} :
    IsFGContinuous ℤ_[p] ρ ↔ IsSmooth ρ :=
  isFGContinuous_iff_isSmooth_of_isOpen_torsionOf fun m ↦
    let ⟨_, hn⟩ := h m
    isOpen_torsionOf_padicInt hn

end Representation
