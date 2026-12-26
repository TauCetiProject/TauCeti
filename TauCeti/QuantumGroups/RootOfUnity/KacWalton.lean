/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.TorsionFree
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Base
public import TauCeti.LinearAlgebra.RootSystem.Weyl.KacWalton
public import TauCeti.QuantumGroups.RootOfUnity.ReductiveAlcove.Basic
public import TauCeti.QuantumGroups.RootOfUnity.TranslationLattice
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Symmetrizer
import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction.BaseChange
import TauCeti.QuantumGroups.RootOfUnity.DotOrbit
import TauCeti.QuantumGroups.RootOfUnity.LevelPairing.BaseChange

/-!
# The Kac–Walton formula at level `ℓ`

Let `P` be a finite reduced root datum over `ℤ` with base `b`, weight lattice `M`, Weyl group `W`, a
symmetrizer `d` and a level `ℓ > 0`, and let `ℓ_β = ℓ / gcd(ℓ, d_β)` be the level of the root `β`.
Let `M_ℓ` be the lattice spanned by the `ℓ_β β` (`RootPairing.levelLattice`). The **weights of the
level-`ℓ` alcove** (`RootPairing.Base.levelWeights`) are the dominant `x` in `M` with
`⟨x, β^∨⟩ + ht(β^∨) < ℓ_β` for every positive root `β`, where `ht(β^∨) = ⟨ρ, β^∨⟩` is the height of
the coroot `β^∨`. They are the elements of `M` that lie in the alcove
`RootPairing.Base.rootLevelAlcove` of `ℚ ⊗ M` (`RootPairing.Base.one_tmul_mem_rootLevelAlcove_iff`).

These weights represent, without repetition, the orbits of `W ⋉ M_ℓ` for the dot action on which no
element of sign `-1` has a fixed point
(`RootPairing.IsSymmetrizer.isFreeDotTransversal_levelWeights`). So the classes of their Weyl
characters are a basis of the quotient of `ℤ[M]^W` by the fusion ideal of `M_ℓ`
(`RootPairing.IsSymmetrizer.levelFusionBasis`), and the structure constants of this basis are the
Kac–Walton numbers (`RootPairing.IsSymmetrizer.levelFusionBasis_repr_mul`). They are also the
alternating sums over `W ⋉ M_ℓ` of the coefficients of the `χ(κ)`, for `κ` dominant, in `χ(λ) χ(μ)`
(`RootPairing.IsSymmetrizer.levelFusionBasis_repr_mul_eq_sum_dominant`). These are statements about
characters; tilting modules are not used. Irreducibility of `P` is not assumed.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications 15
  (2006), §2 and §5.
-/

public section

noncomputable section

open TauCeti Set TensorProduct

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {d : ι → ℕ} {ℓ : ℕ}

variable (d ℓ) in
/-- **The weights of the level-`ℓ` alcove**: the dominant weights `x` with
`⟨x, β^∨⟩ + ht(β^∨) < ℓ_β` for every positive root `β`. Here `ht(β^∨)` is the height of the coroot
`β^∨`, which is `⟨ρ, β^∨⟩` when the Weyl vector `ρ` exists. -/
def Base.levelWeights (b : P.Base) : Set M :=
  {x | x ∈ dominantChamber P b ∧
    ∀ i, b.IsPos i → P.coroot' i x + b.flip.height i < rootLevel d ℓ i}

/-- Membership in the weights of the level-`ℓ` alcove, unfolded. -/
@[simp]
theorem Base.mem_levelWeights_iff {b : P.Base} {x : M} :
    x ∈ b.levelWeights d ℓ ↔ x ∈ dominantChamber P b ∧
      ∀ i, b.IsPos i → P.coroot' i x + b.flip.height i < rootLevel d ℓ i :=
  Iff.rfl

/-- **The weights of the level-`ℓ` alcove are the weights in the level-`ℓ` alcove of `ℚ ⊗ M`**, for
a reduced root datum. -/
theorem Base.one_tmul_mem_rootLevelAlcove_iff [Finite ι] [Module.Free ℤ N] [Module.Finite ℤ N]
    [P.IsReduced] {b : P.Base} {x : M} :
    (1 : ℚ) ⊗ₜ[ℤ] x ∈ (b.baseChange ℚ).rootLevelAlcove d ℓ ↔ x ∈ b.levelWeights d ℓ := by
  have h (i : ι) : (∃ n : ℕ, (P.baseChange ℚ).coroot' i (1 ⊗ₜ x) = n) ↔ 0 ≤ P.coroot' i x := by
    rw [baseChange_coroot'_tmul, one_mul, eq_intCast]
    exact ⟨fun ⟨n, hn⟩ ↦ by exact_mod_cast hn ▸ n.cast_nonneg (α := ℚ),
      fun h ↦ ⟨(P.coroot' i x).toNat, by exact_mod_cast (Int.toNat_of_nonneg h).symm⟩⟩
  rw [mem_levelWeights_iff, mem_rootLevelAlcove_iff, mem_dominantChamber]
  simp only [h, support_baseChange, isPos_baseChange_iff,
    coroot'_baseChange_one_tmul_add_weylVector, eq_intCast, Int.cast_id]
  norm_cast

/-- The span in `ℚ ⊗ M` of the `ℓ_β β` is the image of the lattice `M_ℓ` of `P`. -/
private theorem mem_span_rootLevel_smul_root_baseChange_iff [Module.Free ℤ N] [Module.Finite ℤ N]
    {v : ℚ ⊗[ℤ] M} :
    v ∈ Submodule.span ℤ (range fun i ↦ (rootLevel d ℓ i : ℚ) • (P.baseChange ℚ).root i) ↔
      ∃ t ∈ P.levelLattice d ℓ, 1 ⊗ₜ t = v := by
  rw [← P.mem_levelLattice_baseChange_iff, levelLattice_def,
    ← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup]
  simp only [Nat.cast_smul_eq_nsmul]

namespace IsSymmetrizer

variable [Finite ι] [Module.Finite ℤ N] [P.IsReduced] (hd : P.IsSymmetrizer d) [NeZero ℓ]
  (b : P.Base)
include hd

/-- Two weights of the alcove related by `W ⋉ M_ℓ` are related by the identity only. -/
private theorem eq_one_and_eq_of_mem_levelWeights [Module.Free ℤ N] {b : P.Base} {w : P.weylGroup}
    {x y : M} (hx : x ∈ b.levelWeights d ℓ) (hy : y ∈ b.levelWeights d ℓ)
    (h : latticeDotAction P b w x - y ∈ P.levelLattice d ℓ) : w = 1 ∧ x = y := by
  obtain ⟨hw, hxy⟩ := (b.baseChange ℚ).eq_and_eq_of_smul_add_weylVector_add_eq
    ((isSymmetrizer_baseChange_iff P ℚ).mpr hd) (w := weylGroupTensorEquiv P ℚ w) (w' := 1)
    (Base.one_tmul_mem_rootLevelAlcove_iff.mpr hx) (Base.one_tmul_mem_rootLevelAlcove_iff.mpr hy)
    (mem_span_rootLevel_smul_root_baseChange_iff.mpr ⟨_, neg_mem h, rfl⟩) (by
      rw [one_smul, weylGroupTensorEquiv_smul_one_tmul_add_weylVector, add_right_comm, ← tmul_add,
        neg_sub, add_sub_cancel])
  exact ⟨(weylGroupTensorEquiv P ℚ).map_eq_one_iff.mp hw, P.tensorProduct_mk_injective ℚ hxy⟩

/-- **The weights of the level-`ℓ` alcove represent the regular dot orbits of `W ⋉ M_ℓ`**, freely
and without repetition. The root datum need not be irreducible. -/
theorem isFreeDotTransversal_levelWeights :
    IsFreeDotTransversal P b (P.levelLattice d ℓ) (b.levelWeights d ℓ) := by
  have : Module.IsReflexive ℤ N := .of_isPerfPair P.flip.toLinearMap
  have : Module.Free ℤ N := inferInstance
  refine ⟨fun hx hy h ↦ (hd.eq_one_and_eq_of_mem_levelWeights hx hy h).1,
    fun hx hy h ↦ (hd.eq_one_and_eq_of_mem_levelWeights (w := 1) hx hy ?_).2, fun x ↦ ?_⟩
  · rwa [latticeDotAction_one]
  by_cases hreg : ∃ (j : ι) (n : ℤ), P.coroot' j x + b.flip.height j = n * rootLevel d ℓ j
  · -- On a wall of `β`, the reflection in `β` moves `x` by an element of `M_ℓ`.
    obtain ⟨j, n, h⟩ := hreg
    refine .inl ⟨weylGroup.ofIdx P j, weylSign_ofIdx P b j, ?_⟩
    rw [latticeDotAction_ofIdx_eq_sub, Int.cast_id, h, sub_sub_cancel_left, mul_smul, natCast_zsmul]
    exact neg_mem (zsmul_mem (P.rootLevel_smul_root_mem_levelLattice d ℓ j) n)
  push Not at hreg
  obtain ⟨w', z, t', hz, ht', hxz⟩ := (b.baseChange ℚ).exists_eq_smul_add_weylVector_add
    ((isSymmetrizer_baseChange_iff P ℚ).mpr hd) (ℓ := ℓ)
    (y := 1 ⊗ₜ x + weylVector (P.baseChange ℚ) (b.baseChange ℚ))
    (fun i _ ↦ ⟨_, P.coroot'_baseChange_one_tmul_add_weylVector ℚ b i x⟩)
    fun j n h ↦ hreg j n <| by
      rw [coroot'_baseChange_one_tmul_add_weylVector, eq_intCast] at h
      exact_mod_cast h
  obtain ⟨w, rfl⟩ := (weylGroupTensorEquiv P ℚ).surjective w'
  obtain ⟨t, ht, rfl⟩ := mem_span_rootLevel_smul_root_baseChange_iff.mp ht'
  -- So `z = w⁻¹ ⬝ x - t`.
  have hzx : z = 1 ⊗ₜ (latticeDotAction P b w⁻¹ x - t) := by
    rw [← inv_smul_eq_iff, ← map_inv, weylGroupTensorEquiv_smul_one_tmul_add_weylVector,
      add_right_comm, add_left_inj] at hxz
    rw [tmul_sub, hxz, add_sub_cancel_right]
  subst hzx
  exact .inr ⟨w⁻¹, _, Base.one_tmul_mem_rootLevelAlcove_iff.mp
    (Base.mem_rootLevelAlcove_iff.mpr hz), by rwa [sub_sub_cancel]⟩

section FusionBasis

variable [Fintype P.weylGroup]

/-- **The basis of the level-`ℓ` fusion ring** `ℤ[M]^W ⧸ (fusion ideal of M_ℓ)` given by the classes
of the Weyl characters of the weights in the level-`ℓ` alcove. -/
def levelFusionBasis : Module.Basis (b.levelWeights d ℓ) ℤ
    (FixedPoints.subring (AddMonoidAlgebra ℤ M) P.weylGroup ⧸
      fusionIdeal P b (P.levelLattice d ℓ)) :=
  (hd.isFreeDotTransversal_levelWeights b).fusionBasis fun w _ ht ↦
    (weylGroup.smul_mem_iff_of_forall_mapsTo (S := P.levelLattice d ℓ)
      (fun i _ ↦ P.reflection_mem_levelLattice (hd.rootLevel_reflectionPerm ℓ i)) w).mpr ht

/-- The coordinates of the class of `f` in the level-`ℓ` fusion ring are the coefficients of the
folded alternatization of `f`. -/
@[simp]
theorem levelFusionBasis_repr_mk (f : FixedPoints.subring (AddMonoidAlgebra ℤ M) P.weylGroup)
    (ν : b.levelWeights d ℓ) :
    (hd.levelFusionBasis b).repr (Ideal.Quotient.mk _ f) ν =
      (foldedAlternatization P b (P.levelLattice d ℓ) (f : AddMonoidAlgebra ℤ M)).coeff
        ((ν : M) : M ⧸ P.levelLattice d ℓ) :=
  IsFreeDotTransversal.fusionBasis_repr_mk _ _ f ν

/-- The basis vector of the level-`ℓ` fusion ring at `ν` is the class of the Weyl character of
`ν`. -/
theorem levelFusionBasis_apply (ν : b.levelWeights d ℓ) :
    hd.levelFusionBasis b ν =
      Ideal.Quotient.mk _ ⟨weylCharacter P b ν, isWeylInvariant_weylCharacter P b ν⟩ :=
  IsFreeDotTransversal.fusionBasis_apply _ _ ν

/-- **The Kac–Walton formula at level `ℓ`**: the coordinate at `ν` of the product of the basis
vectors at `λ` and `μ` is `∑_{w ∈ W} sgn(w) ∑_{t ∈ M_ℓ} [e^{w ⬝ ν + t - λ}] χ(μ)`. -/
theorem levelFusionBasis_repr_mul (lam μ ν : b.levelWeights d ℓ) :
    (hd.levelFusionBasis b).repr (hd.levelFusionBasis b lam * hd.levelFusionBasis b μ) ν =
      ∑ w : P.weylGroup, (weylSign P b w : ℤ) * ∑ᶠ t : P.levelLattice d ℓ,
        (weylCharacter P b (μ : M)).coeff (latticeDotAction P b w ν + t - lam) :=
  IsFreeDotTransversal.fusionBasis_repr_mul _ _ lam μ ν

open scoped Classical in
/-- **The Kac–Walton formula at level `ℓ` in terms of tensor product multiplicities**: the
coordinate at `ν` of the product of the basis vectors at `λ` and `μ` is
`∑_{w ∈ W} sgn(w) ∑_{t ∈ M_ℓ} N(w ⬝ ν + t)`, the inner sum over the `t` with `w ⬝ ν + t` dominant.
Here `N(κ)` is the coefficient at `κ` of the dot alternatization of `χ(λ) χ(μ)`, which for dominant
`κ` is the coefficient of `χ(κ)` in `χ(λ) χ(μ)`. -/
theorem levelFusionBasis_repr_mul_eq_sum_dominant (lam μ ν : b.levelWeights d ℓ) :
    (hd.levelFusionBasis b).repr (hd.levelFusionBasis b lam * hd.levelFusionBasis b μ) ν =
      ∑ w : P.weylGroup, (weylSign P b w : ℤ) * ∑ᶠ t : P.levelLattice d ℓ,
        if latticeDotAction P b w ν + t ∈ dominantChamber P b then
          (dotAlternatization P b (weylCharacter P b (lam : M) * weylCharacter P b (μ : M))).coeff
            (latticeDotAction P b w ν + t) else 0 :=
  IsFreeDotTransversal.fusionBasis_repr_mul_eq_sum_dominant _ _ lam μ ν

end FusionBasis

end IsSymmetrizer

end RootPairing
