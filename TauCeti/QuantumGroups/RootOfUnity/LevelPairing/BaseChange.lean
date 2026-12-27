/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Basic
public import TauCeti.QuantumGroups.RootOfUnity.TranslationLattice

/-!
# The lattice `M_ℓ` under extension of scalars

Let `P` be a root pairing over `R` with weight space `M`, let `d` be natural numbers indexed by the
roots and `ℓ` a level, and let `M_ℓ` be the lattice spanned by the `ℓ_β β`, where
`ℓ_β = ℓ / gcd(ℓ, d_β)` (`RootPairing.levelLattice`). For a faithful `R`-algebra `S`, the lattice
`M_ℓ` of the extension of `P` to `S` is the image of `M_ℓ` under `x ↦ 1 ⊗ x`. So the translations of
the level-`ℓ` affine Weyl group of a root datum, which acts on `ℚ ⊗ M`, are those by `1 ⊗ t` for `t`
in the lattice `M_ℓ ⊆ M`.

## Main results

* `RootPairing.levelLattice_baseChange`, `RootPairing.mem_levelLattice_baseChange_iff`: the lattice
  `M_ℓ` of `P.baseChange S` is the image of the lattice `M_ℓ` of `P`.
* `RootPairing.mem_span_rootLevel_smul_root_baseChange_iff`: the same for the `ℤ`-span of the
  `ℓ_β β` in `S ⊗ M`, which is how the translations of the level-`ℓ` affine Weyl group are given.
-/

public section

open Set TauCeti TensorProduct

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) (S : Type*) [CommRing S] [Algebra R S]
  [FaithfulSMul R S] [Module.Free R N] [Module.Finite R N] (d : ι → ℕ) (ℓ : ℕ)

/-- **The lattice `M_ℓ` of the extension of `P`** is the image of the lattice `M_ℓ` of `P`. -/
theorem levelLattice_baseChange : (P.baseChange S).levelLattice d ℓ =
    (P.levelLattice d ℓ).map (TensorProduct.mk R S M 1).toAddMonoidHom := by
  rw [levelLattice_def, levelLattice_def, AddMonoidHom.map_closure, ← range_comp]
  congr 2
  ext i
  simp

variable {S d ℓ} in
/-- The elements of the lattice `M_ℓ` of the extension of `P` are the `1 ⊗ t` for `t` in the lattice
`M_ℓ` of `P`. -/
theorem mem_levelLattice_baseChange_iff {v : S ⊗[R] M} :
    v ∈ (P.baseChange S).levelLattice d ℓ ↔ ∃ t ∈ P.levelLattice d ℓ, 1 ⊗ₜ t = v := by
  rw [levelLattice_baseChange, AddSubgroup.mem_map]
  rfl

variable {S d ℓ} in
/-- The `ℤ`-span in `S ⊗ M` of the `ℓ_β β` consists of the `1 ⊗ t` for `t` in the lattice `M_ℓ` of
`P`. -/
theorem mem_span_rootLevel_smul_root_baseChange_iff {v : S ⊗[R] M} :
    v ∈ Submodule.span ℤ (range fun i ↦ (rootLevel d ℓ i : S) • (P.baseChange S).root i) ↔
      ∃ t ∈ P.levelLattice d ℓ, 1 ⊗ₜ t = v := by
  rw [← P.mem_levelLattice_baseChange_iff, levelLattice_def,
    ← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup]
  simp only [Nat.cast_smul_eq_nsmul]

end RootPairing
