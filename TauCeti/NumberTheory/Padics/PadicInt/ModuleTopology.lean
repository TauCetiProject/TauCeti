/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Ring.Compact
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# `ℤ_p`-modules and the `p`-adic topology

For a finite `ℤ_p`-module `M` with its module topology, which is the `p`-adic topology, the
multiples `pⁿ M` are open (`PadicInt.isOpen_span_smul_top`), because the ideals `pⁿ ℤ_p` are
open (`PadicInt.isOpen_span_pow`). This is the hypothesis on `M` of the finite-module results
about `TauCeti.latticeTopology` on `ℚ_p ⊗[ℤ_p] M`: `TauCeti.isOpenLattice_range`,
`TauCeti.t2Space_latticeTopology` and `TauCeti.isModuleTopology_latticeTopology`. Their
hypothesis on the powers of `p` is `PadicInt.exists_mem_powers_mem_jacobson`.

In a `ℤ_p`-module without a topology, the annihilator of an element that is killed by a power of `p`
is an open ideal of `ℤ_p` (`PadicInt.isOpen_torsionOf`).

An additive map from a finite `ℤ_p`-module with its module topology to a group killed by a power of
`p` is locally constant (`PadicInt.isLocallyConstant_of_pow_nsmul_eq_zero`).

A closed subgroup of `ℤ_p` is an ideal, so it is open if it is not zero
(`PadicInt.isOpen_of_isClosed_of_ne_bot`). Hence a closed subgroup of a compact group `G` is open if
it contains the kernel of a continuous homomorphism `t : G → ℤ_p` and an element that is not in this
kernel (`PadicInt.isOpen_of_isClosed_of_ker_le`).
-/

public section

namespace PadicInt

variable (p : ℕ) [Fact p.Prime]

/-- For a finite `ℤ_p`-module with its module topology, the multiples `pⁿ M` are open, because
the ideals `pⁿ ℤ_p` are open. -/
theorem isOpen_span_smul_top (M : Type*) [AddCommGroup M] [Module ℤ_[p] M] [TopologicalSpace M]
    [Module.Finite ℤ_[p] M] [IsModuleTopology ℤ_[p] M] (s : Submonoid.powers (p : ℤ_[p])) :
    IsOpen ((Ideal.span {(s : ℤ_[p])} • ⊤ : Submodule ℤ_[p] M) : Set M) := by
  obtain ⟨n, hn⟩ := Submonoid.mem_powers_iff _ _ |>.1 s.property
  refine IsModuleTopology.isOpen_smul_top ?_
  rw [← hn]
  exact isOpen_span_pow n

variable {p} in
/-- If an element of a `ℤ_p`-module is killed by a power of `p`, its annihilator is open. -/
theorem isOpen_torsionOf {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] {m : M} {n : ℕ}
    (hn : (p : ℤ_[p]) ^ n • m = 0) : IsOpen (Ideal.torsionOf ℤ_[p] M m : Set ℤ_[p]) :=
  Ideal.isOpen_of_isOpen_subideal
    ((Ideal.span_singleton_le_iff_mem _).2 ((Ideal.mem_torsionOf_iff _ _).2 hn))
    (isOpen_span_pow n)

variable {p} in
/-- **An additive map from a finite `ℤ_p`-module, with its module topology, to a group killed by
`p ^ r` is locally constant**, since its kernel contains the open subgroup `p ^ r M`. -/
theorem isLocallyConstant_of_pow_nsmul_eq_zero {M D : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    [TopologicalSpace M] [Module.Finite ℤ_[p] M] [IsModuleTopology ℤ_[p] M] [AddCommGroup D]
    {r : ℕ} (hD : ∀ d : D, p ^ r • d = 0) (φ : M →+ D) : IsLocallyConstant φ := by
  have := IsModuleTopology.isTopologicalAddGroup ℤ_[p] M
  refine φ.isLocallyConstant_of_isOpen_ker (φ.isOpen_ker_iff_eventually_eq_zero.2 ?_)
  filter_upwards [(isOpen_span_smul_top p M ⟨(p : ℤ_[p]) ^ r, r, rfl⟩).mem_nhds (zero_mem _)]
    with z hz
  rw [SetLike.mem_coe, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hz
  obtain ⟨w, -, rfl⟩ := hz
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul, hD]

variable {p} in
/-- **A nonzero closed subgroup of `ℤ_p` is open**: it is an ideal, as `ℤ` is dense in `ℤ_p`. -/
theorem isOpen_of_isClosed_of_ne_bot {S : AddSubgroup ℤ_[p]} (hS : IsClosed (S : Set ℤ_[p]))
    (h : S ≠ ⊥) : IsOpen (S : Set ℤ_[p]) := by
  obtain ⟨s, hs, hs0⟩ := S.bot_or_exists_ne_zero.resolve_left h
  have hle (y : ℤ_[p]) : y * s ∈ S :=
    denseRange_intCast.induction_on y (hS.preimage (continuous_mul_const s)) fun n ↦ by
      simpa using S.zsmul_mem hs n
  refine AddSubgroup.isOpen_mono (H₁ := (Ideal.span {s}).toAddSubgroup) (fun x hx ↦ ?_)
    (IsDedekindDomain.isOpen_of_ne_bot (Ideal.span_singleton_eq_bot.not.2 hs0))
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  exact hle y

variable {p} in
/-- Let `t` be a continuous homomorphism from a compact group `G` to `ℤ_p`. A closed subgroup of `G`
that contains the kernel of `t` and an element at which `t` is not trivial is open. -/
theorem isOpen_of_isClosed_of_ker_le {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (t : G →ₜ* Multiplicative ℤ_[p]) {E : Subgroup G} (hE : IsClosed (E : Set G))
    (hker : t.ker ≤ E) {g : G} (hg : g ∈ E) (hg1 : t g ≠ 1) : IsOpen (E : Set G) := by
  -- `E` is the preimage of its image, which is a compact subgroup of `ℤ_p`.
  have hc : IsClosed ((E.map t.toMonoidHom).toAddSubgroup' : Set ℤ_[p]) :=
    (hE.isCompact.image t.continuous).isClosed
  have ho := isOpen_of_isClosed_of_ne_bot hc fun h ↦ hg1 <| by
    have hmem : t g ∈ (E.map t.toMonoidHom).toAddSubgroup' := ⟨g, hg, rfl⟩
    rw [h] at hmem
    exact hmem
  rw [← Subgroup.comap_map_eq_self hker]
  exact ho.preimage t.continuous

end PadicInt
