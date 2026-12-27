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
import TauCeti.NumberTheory.Padics.PadicInt.ModuleTopology
import TauCeti.Topology.Algebra.Module.ModuleTopology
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
(`TauCeti.fgContinuous_padicInt_iff_continuous`), which can have infinite image. For functions on a
compact space to an arbitrary vector space over `ℚ_p`, FG-continuity over `ℤ_p` and over `ℚ_p` are
the same (`TauCeti.fgContinuous_padicInt_iff_padic`).

The same dichotomy holds for the `Λ`-linear representations of a locally compact group `W` on `M`,
if `Λ` is a ring that acts `ℤ_p`-linearly on `M` and `M` is finitely generated over `Λ`. Those that
are FG-continuous over `ℤ_p` (`Representation.IsFGContinuous ℤ_[p]`) are the smooth ones in the
first case (`Representation.isFGContinuous_padicInt_iff_isSmooth`), and those with `p`-adically
continuous orbit maps in the second
(`Representation.isFGContinuous_padicInt_iff_forall_continuous`).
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
  fgContinuous_iff_isLocallyConstant_of_isOpen_torsionOf fun m ↦
    let ⟨_, hn⟩ := h m
    PadicInt.isOpen_torsionOf hn

/-- On a compact space, the FG-continuous functions to a finite-dimensional Hausdorff topological
vector space over `ℚ_p` are the continuous functions. -/
theorem fgContinuous_padicInt_iff_continuous {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℚ_[p] V] [T2Space V] {f : S → V} :
    FGContinuous ℤ_[p] f ↔ Continuous f :=
  let b := Module.finBasis ℚ_[p] V
  fgContinuous_iff_continuous_of_isOpen (Submodule.fg_span (Set.finite_range b))
    b.isOpen_span_padicInt

/-- On a compact space, the functions to a vector space over `ℚ_p` that are FG-continuous over `ℤ_p`
are those that are FG-continuous over `ℚ_p`. The space must be compact: the inclusion of `ℚ_p` in
itself is FG-continuous over `ℚ_p` only. -/
theorem fgContinuous_padicInt_iff_padic {M : Type*} [AddCommGroup M] [Module ℚ_[p] M]
    [Module ℤ_[p] M] [IsScalarTower ℤ_[p] ℚ_[p] M] {f : S → M} :
    FGContinuous ℤ_[p] f ↔ FGContinuous ℚ_[p] f := by
  have : ContinuousSMul ℤ_[p] ℚ_[p] :=
    ⟨(continuous_subtypeVal.comp continuous_fst).mul continuous_snd⟩
  refine ⟨.of_isScalarTower, fun hf ↦ ?_⟩
  obtain ⟨N, h, hN, hf⟩ := fgContinuous_iff.1 hf
  let _ : TopologicalSpace N := moduleTopology ℚ_[p] N
  have : IsModuleTopology ℚ_[p] N := ⟨rfl⟩
  have : Module.Finite ℚ_[p] N := .of_fg hN
  have := IsModuleTopology.isTopologicalAddGroup ℚ_[p] N
  have := IsModuleTopology.toContinuousSMul ℚ_[p] N
  have : T2Space N := ModuleTopology.t2Space (Module.finBasis ℚ_[p] N)
  exact (fgContinuous_padicInt_iff_continuous.2 hf).map (N.subtype.restrictScalars ℤ_[p])

end TauCeti

namespace Representation

open TauCeti

variable {p : ℕ} [Fact p.Prime] {Λ W : Type*} [Semiring Λ] [TopologicalSpace W]
  [CompactlyCoherentSpace W]

/-- Let `V` be a finite-dimensional vector space over `ℚ_p` with its `p`-adic topology, and `Λ` a
ring such as `ℚ_p` over which `V` is a finitely generated module, acting `ℤ_p`-linearly. If the
topology of `W` is generated by its compact subsets, for instance if `W` is locally compact, then
the `Λ`-linear representations of `W` on `V` that are FG-continuous over `ℤ_p` are those with
continuous orbit maps. -/
theorem isFGContinuous_padicInt_iff_forall_continuous [Monoid W] {V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    [Module Λ V] [SMulCommClass Λ ℤ_[p] V] [Module.Finite Λ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℚ_[p] V] [T2Space V] {ρ : Representation Λ W V} :
    IsFGContinuous ℤ_[p] ρ ↔ ∀ v, Continuous fun g ↦ ρ g v :=
  let b := Module.finBasis ℚ_[p] V
  isFGContinuous_iff_forall_continuous_of_isOpen (Submodule.fg_span (Set.finite_range b))
    b.isOpen_span_padicInt

/-- Let the topology of `W` be generated by its compact subsets, for instance `W` locally compact.
If every element of a `ℤ_p`-module `M` that is finitely generated over `Λ` is killed by a power
of `p`, for instance if `Λ` is an `𝔽_p`-algebra, then the `Λ`-linear representations of `W` on `M`
that are FG-continuous over `ℤ_p` are the smooth ones. -/
theorem isFGContinuous_padicInt_iff_isSmooth [Group W] [SeparatelyContinuousMul W] {M : Type*}
    [AddCommGroup M] [Module ℤ_[p] M] [Module Λ M] [SMulCommClass Λ ℤ_[p] M]
    [Module.Finite Λ M]
    (h : ∀ m : M, ∃ n : ℕ, (p : ℤ_[p]) ^ n • m = 0) {ρ : Representation Λ W M} :
    IsFGContinuous ℤ_[p] ρ ↔ IsSmooth ρ :=
  isFGContinuous_iff_isSmooth_of_isOpen_torsionOf fun m ↦
    let ⟨_, hn⟩ := h m
    PadicInt.isOpen_torsionOf hn

end Representation
