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
import TauCeti.LinearAlgebra.RootSystem.BaseChange.WeylGroup
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.BaseChange
import TauCeti.QuantumGroups.RootOfUnity.DotOrbit

/-!
# The Kac–Walton formula at level `ℓ`

Let `P` be a finite reduced root datum over `ℤ` with base `b`, weight lattice `M`, Weyl group `W`, a
symmetrizer `d` and a level `ℓ > 0`, and let `ℓ_β = ℓ / gcd(ℓ, d_β)` be the level of the root `β`.
Let `M_ℓ` be the lattice spanned by the `ℓ_β β` (`RootPairing.levelLattice`). The **weights of the
level-`ℓ` alcove** (`RootPairing.Base.levelWeights`) are the elements of `M` which lie in the alcove
`RootPairing.Base.rootLevelAlcove` of `ℚ ⊗ M`. They are the dominant weights `x` with
`⟨x + ρ, β^∨⟩ < ℓ_β` for every positive root `β`, where `⟨ρ, β^∨⟩` is the height of the coroot
`β^∨` (`RootPairing.Base.mem_levelWeights_iff`).

These weights represent, without repetition, the orbits of `W ⋉ M_ℓ` for the dot action on which no
element of sign `-1` has a fixed point
(`RootPairing.IsSymmetrizer.isFreeDotTransversal_levelWeights`). So the classes of their Weyl
characters are a basis of the quotient of `ℤ[M]^W` by the fusion ideal of `M_ℓ`
(`RootPairing.IsSymmetrizer.levelFusionBasis`), and the structure constants of this basis are the
Kac–Walton numbers (`RootPairing.IsSymmetrizer.levelFusionBasis_repr_mul`). This is a statement
about characters; tilting modules are not used. Irreducibility of `P` is not assumed.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications 15
  (2006), §2 and §5.
-/

public section

noncomputable section

open TauCeti Set TensorProduct

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} [Finite ι]
  [Module.Free ℤ N] [Module.Finite ℤ N] {d : ι → ℕ} {ℓ : ℕ}

/-- After extension of scalars to `ℚ`, the value of `β^∨` at `x + ρ` is `⟨x, β^∨⟩` plus the height
of `β^∨`. -/
private theorem coroot'_tmul_add_weylVector [P.IsReduced] (b : P.Base) (x : M) (i : ι) :
    (P.baseChange ℚ).coroot' i (1 ⊗ₜ x + weylVector (P.baseChange ℚ) (b.baseChange ℚ)) =
      ((P.coroot' i x + b.flip.height i : ℤ) : ℚ) := by
  rw [map_add, baseChange_coroot'_tmul, weylVector_baseChange, baseChange_coroot'_tmul,
    coroot'_twoWeylVector_eq_two_mul_height_flip]
  simp

variable (d ℓ) in
/-- **The weights of the level-`ℓ` alcove**: the `x` in the weight lattice such that `1 ⊗ x` lies in
the level-`ℓ` alcove of `ℚ ⊗ M`. -/
def Base.levelWeights (b : P.Base) : Set M :=
  {x | (1 : ℚ) ⊗ₜ[ℤ] x ∈ (b.baseChange ℚ).rootLevelAlcove d ℓ}

/-- The weights of the level-`ℓ` alcove are the dominant weights `x` with
`⟨x, β^∨⟩ + ht(β^∨) < ℓ_β` for every positive root `β`. -/
@[simp]
theorem Base.mem_levelWeights_iff [P.IsReduced] {b : P.Base} {x : M} :
    x ∈ b.levelWeights d ℓ ↔ x ∈ dominantChamber P b ∧
      ∀ i, b.IsPos i → P.coroot' i x + b.flip.height i < rootLevel d ℓ i := by
  have h (i : ι) : (∃ n : ℕ, (P.baseChange ℚ).coroot' i (1 ⊗ₜ x) = n) ↔ 0 ≤ P.coroot' i x := by
    rw [baseChange_coroot'_tmul, one_mul, eq_intCast]
    exact ⟨fun ⟨n, hn⟩ ↦ by exact_mod_cast hn ▸ n.cast_nonneg (α := ℚ),
      fun h ↦ ⟨(P.coroot' i x).toNat, by exact_mod_cast (Int.toNat_of_nonneg h).symm⟩⟩
  rw [levelWeights, mem_ofPred_eq, mem_rootLevelAlcove_iff, mem_dominantChamber]
  simp only [h, support_baseChange, isPos_baseChange_iff, coroot'_tmul_add_weylVector]
  norm_cast

/-- The dot action on `M`, after extension of scalars to `ℚ`, is the linear action shifted by
`ρ`. -/
private theorem weylGroupTensorEquiv_smul_tmul_add_weylVector (b : P.Base) (w : P.weylGroup)
    (x : M) :
    weylGroupTensorEquiv P ℚ w • (1 ⊗ₜ x + weylVector (P.baseChange ℚ) (b.baseChange ℚ)) =
      1 ⊗ₜ latticeDotAction P b w x + weylVector (P.baseChange ℚ) (b.baseChange ℚ) := by
  have h (y : M) : (1 : ℚ) ⊗ₜ[ℤ] y + weylVector (P.baseChange ℚ) (b.baseChange ℚ) =
      ⅟(2 : ℚ) ⊗ₜ ((2 : ℤ) • y + twoWeylVector P b) := by
    rw [weylVector_baseChange, tmul_add, ← smul_tmul]
    simp
  rw [h, h, weylGroupTensorEquiv_smul_tmul, two_smul_latticeDotAction_add]

omit [Finite ι] in
/-- The lattice `M_ℓ` of the extension of `P` to `ℚ` is the image of the lattice `M_ℓ` of `P`. -/
private theorem mem_span_rootLevel_smul_root_baseChange_iff {v : ℚ ⊗[ℤ] M} :
    v ∈ Submodule.span ℤ (range fun i ↦ (rootLevel d ℓ i : ℚ) • (P.baseChange ℚ).root i) ↔
      ∃ t ∈ P.levelLattice d ℓ, 1 ⊗ₜ t = v := by
  have h : (range fun i ↦ (rootLevel d ℓ i : ℚ) • (P.baseChange ℚ).root i) =
      TensorProduct.mk ℤ ℚ M 1 '' range fun i ↦ rootLevel d ℓ i • P.root i := by
    rw [← range_comp]
    congr 1
    ext i
    simp [← Nat.cast_smul_eq_nsmul ℚ]
  have h2 : P.levelLattice d ℓ =
      (Submodule.span ℤ (range fun i ↦ rootLevel d ℓ i • P.root i)).toAddSubgroup := by
    rw [Submodule.span_int_eq_addSubgroupClosure, levelLattice_def]
  rw [h, Submodule.span_image, Submodule.mem_map, h2]
  simp only [Submodule.mem_toAddSubgroup, TensorProduct.mk_apply]

namespace IsSymmetrizer

variable [P.IsReduced] (hd : P.IsSymmetrizer d) [NeZero ℓ] (b : P.Base)
include hd

/-- Two weights of the alcove related by `W ⋉ M_ℓ` are related by the identity only. -/
private theorem eq_one_and_eq_of_mem_levelWeights {b : P.Base} {w : P.weylGroup} {x y : M}
    (hx : x ∈ b.levelWeights d ℓ) (hy : y ∈ b.levelWeights d ℓ)
    (h : latticeDotAction P b w x - y ∈ P.levelLattice d ℓ) : w = 1 ∧ x = y := by
  have hd' := (isSymmetrizer_baseChange_iff P ℚ).mpr hd
  set ρ := weylVector (P.baseChange ℚ) (b.baseChange ℚ)
  obtain ⟨t, ht⟩ : ∃ t, t = y - latticeDotAction P b w x := ⟨_, rfl⟩
  have htm : t ∈ P.levelLattice d ℓ := by rw [ht, ← neg_sub]; exact neg_mem h
  -- `f` is the map `v ↦ w v + t`, which sends `x + ρ` to `y + ρ`.
  obtain ⟨f, hf, -, hfv⟩ :=
    (P.baseChange ℚ).exists_mem_affineWeylGroup_levelPairing_apply_eq_smul_add hd' ℓ
      (weylGroupTensorEquiv P ℚ w) (mem_span_rootLevel_smul_root_baseChange_iff.mpr ⟨t, htm, rfl⟩)
  have hfx : f (1 ⊗ₜ x + ρ) = 1 ⊗ₜ y + ρ := by
    rw [hfv, weylGroupTensorEquiv_smul_tmul_add_weylVector, add_right_comm, ← tmul_add, ht,
      add_sub_cancel]
  have hA {z : M} (hz : z ∈ b.levelWeights d ℓ) (j : ι) (hj : (b.baseChange ℚ).IsPos j) :
      0 < (P.baseChange ℚ).coroot' j (1 ⊗ₜ z + ρ) ∧
        (P.baseChange ℚ).coroot' j (1 ⊗ₜ z + ρ) < rootLevel d ℓ j :=
    have h := Base.mem_rootLevelAlcove_iff.mp hz
    ⟨coroot'_add_weylVector_pos (mem_dominantChamber_of_forall_exists_natCast h.1) hj, h.2 j hj⟩
  have hf1 : f = 1 :=
    (b.baseChange ℚ).eq_one_of_mem_affineWeylGroup_levelPairing_of_forall_coroot'_lt hd' hf
      (hA hx) (hfx ▸ hA hy)
  have h1 (v : ℚ ⊗[ℤ] M) : weylGroupTensorEquiv P ℚ w • v + 1 ⊗ₜ t = v := by
    rw [← hfv, hf1, AffineEquiv.coe_one, id]
  have ht0 : (1 : ℚ) ⊗ₜ[ℤ] t = 0 := by simpa using h1 0
  have hw : w = 1 := (weylGroupTensorEquiv P ℚ).map_eq_one_iff.mp <|
    weylGroup.eq_one_of_smul_eq_self fun v ↦ by simpa [ht0] using h1 v
  refine ⟨hw, P.tensorProduct_mk_injective ℚ (add_right_cancel (b := ρ) ?_)⟩
  rw [TensorProduct.mk_apply, TensorProduct.mk_apply, ← hfx, hf1, AffineEquiv.coe_one, id]

/-- **The weights of the level-`ℓ` alcove represent the regular dot orbits of `W ⋉ M_ℓ`**, freely
and without repetition. The root datum need not be irreducible. -/
theorem isFreeDotTransversal_levelWeights :
    IsFreeDotTransversal P b (P.levelLattice d ℓ) (b.levelWeights d ℓ) := by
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
    (fun i _ ↦ ⟨_, coroot'_tmul_add_weylVector b x i⟩)
    fun j n h ↦ hreg j n (by rw [coroot'_tmul_add_weylVector] at h; exact_mod_cast h)
  obtain ⟨w, rfl⟩ := (weylGroupTensorEquiv P ℚ).surjective w'
  obtain ⟨t, ht, rfl⟩ := mem_span_rootLevel_smul_root_baseChange_iff.mp ht'
  -- So `z = w⁻¹ ⬝ x - t`.
  have hzx : z = 1 ⊗ₜ (latticeDotAction P b w⁻¹ x - t) := by
    rw [← inv_smul_eq_iff, ← map_inv, weylGroupTensorEquiv_smul_tmul_add_weylVector,
      add_right_comm, add_left_inj] at hxz
    rw [tmul_sub, hxz, add_sub_cancel_right]
  subst hzx
  exact .inr ⟨w⁻¹, _, Base.mem_rootLevelAlcove_iff.mpr hz, by rwa [sub_sub_cancel]⟩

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

end FusionBasis

end IsSymmetrizer

end RootPairing
