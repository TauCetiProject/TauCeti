/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Basic
public import TauCeti.QuantumGroups.RootOfUnity.TranslationLattice
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# The lattice `M_ℓ` and the canonical form at level `ℓ` under extension of scalars

Let `P` be a root pairing over `R` with weight space `M`, let `d` be natural numbers indexed by the
roots and `ℓ` a level, and let `M_ℓ` be the lattice spanned by the `ℓ_β β`, where
`ℓ_β = ℓ / gcd(ℓ, d_β)` (`RootPairing.levelLattice`). For a faithful `R`-algebra `S`, the lattice
`M_ℓ` of the extension of `P` to `S` is the image of `M_ℓ` under `x ↦ 1 ⊗ x`. So the translations of
the level-`ℓ` affine Weyl group of a root datum, which acts on `ℚ ⊗ M`, are those by `1 ⊗ t` for `t`
in the lattice `M_ℓ ⊆ M`.

Over a field `K` of characteristic zero, the canonical form of the level-`ℓ` pairing on `K ⊗ M` is
given on `M` by the quadratic form `v ↦ ∑_β (⟨v, β^∨⟩ / ℓ_β)²`. It is invariant under the Weyl
group. It vanishes at every weight that is orthogonal to all coroots, so it can be degenerate.

## Main results

* `RootPairing.levelLattice_baseChange`, `RootPairing.mem_levelLattice_baseChange_iff`: the lattice
  `M_ℓ` of `P.baseChange S` is the image of the lattice `M_ℓ` of `P`.
* `RootPairing.mem_span_rootLevel_smul_root_baseChange_iff`: the same for the `ℤ`-span of the
  `ℓ_β β` in `S ⊗ M`, which is how the translations of the level-`ℓ` affine Weyl group are given.
* `RootPairing.corootForm_levelPairing_baseChange_one_tmul`: the canonical form of the level-`ℓ`
  pairing at `1 ⊗ v`.
* `RootPairing.IsSymmetrizer.sum_sq_coroot'_smul_div_rootLevel`: its invariance under the Weyl
  group, as an identity of sums over the roots.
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

section LevelForm

variable {ι R M N K : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic] [Fintype ι]
  [Field K] [Algebra R K] {d : ι → ℕ} {ℓ : ℕ}

/-- The canonical form of the level-`ℓ` pairing over a field `K` of characteristic zero, at the pair
`(1 ⊗ v, 1 ⊗ v)`, is `∑_β (⟨v, β^∨⟩ / ℓ_β)²`. -/
theorem corootForm_levelPairing_baseChange_one_tmul [CharZero K] [FaithfulSMul R K]
    [Module.Free R N] [Module.Finite R N] [(P.baseChange K).IsReduced] [NeZero ℓ]
    (hd : (P.baseChange K).IsSymmetrizer d) (v : M) :
    ((P.baseChange K).levelPairing hd ℓ).CorootForm (1 ⊗ₜ v) (1 ⊗ₜ v) =
      ∑ i, (algebraMap R K (P.coroot' i v) / rootLevel d ℓ i) ^ 2 := by
  simp only [corootForm_apply_apply, root'_levelPairing_eq_div, baseChange_coroot'_tmul, one_mul,
    sq]

/-- The quadratic form `v ↦ ∑_β (⟨v, β^∨⟩ / ℓ_β)²` is invariant under the Weyl group, for a
symmetrizer `d`. -/
theorem IsSymmetrizer.sum_sq_coroot'_smul_div_rootLevel [CharZero R] (hd : P.IsSymmetrizer d)
    (w : P.weylGroup) (v : M) :
    ∑ i, (algebraMap R K (P.coroot' i (w • v)) / rootLevel d ℓ i) ^ 2 =
      ∑ i, (algebraMap R K (P.coroot' i v) / rootLevel d ℓ i) ^ 2 := by
  symm
  refine Fintype.sum_equiv (P.weylGroupToPerm w) _ _ fun i ↦ ?_
  rw [coroot'_weylGroupToPerm_smul, rootLevel_weylGroupToPerm (hd.rootLevel_reflectionPerm ℓ)]

end LevelForm

end RootPairing
