/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.DirectSum.BaseChange
public import Mathlib.Algebra.Lie.Graded
public import TauCeti.Algebra.PositiveDegrees.BaseChange
public import TauCeti.Algebra.Lie.Graded.Truncation
public import TauCeti.Algebra.Lie.BaseChange.Quotient
public import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import TauCeti.LinearAlgebra.End.DiagonalAction

/-!
# Extension of scalars for graded Lie algebras

Extending each homogeneous piece gives a Lie grading on the scalar extension,
and extending the pieces of a graded representation preserves its graded action.
The decomposition is Mathlib's `DirectSum.Decomposition.baseChange`; homogeneous
projections commute with pure tensors by
`DirectSum.coe_decompose_baseChange_tmul`. No flatness, freeness, or dimension
hypothesis is imposed on the pieces or the coefficient algebra. For positive gradings,
the degree ideals extend to the degree ideals of the scalar extension. The resulting
finite-truncation Lie equivalence preserves homogeneous pieces and commutes with
quotient projections and transitions between cutoffs. Its construction transports
`LieIdeal.quotientBaseChangeEquiv` along the equality of degree ideals.

The material above is adapted from `Mei/Algebra/Lie/Graded/BaseChange.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `a79c57178cc83666fc244ca6e6eeaa722e9b8bc7` (Apache 2.0).

The last section is not from that source. For a decomposition `L = ⨁ W μ` that need not be a Lie
grading, `TauCeti.exists_linearEquiv_lie_sum_tmul` rescales homogeneous elements: after extension of
scalars, the bracket with a sum of homogeneous elements `gⱼ` is conjugate to the bracket with
`∑ⱼ ψⱼ gⱼ` for suitable units `ψⱼ`, by an automorphism that preserves the decomposition.
-/

public section

open TensorProduct

variable {N R S L M ι κ : Type*} [CommRing R] [CommRing S]
  [Algebra R S] [LieRing L] [LieAlgebra R L]

/-- Scalar extension preserves a graded bracket action, independently of any decomposition. -/
instance SetLike.GradedBracket.baseChange [AddCommGroup M] [Module R M]
    [LieRingModule L M] [LieModule R L M] [VAdd ι κ]
    (ℒ : ι → Submodule R L) (ℳ : κ → Submodule R M)
    [SetLike.GradedBracket ℒ ℳ] :
    SetLike.GradedBracket (fun i => (ℒ i).baseChange S)
      (fun j => (ℳ j).baseChange S) where
  bracket_mem := by
    intro i j x y hx hy
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    induction x using TensorProduct.inductionOn with
    | tmul s x =>
      induction y using TensorProduct.inductionOn with
      | tmul t y =>
        simpa only [LinearMap.baseChange_tmul, Submodule.subtype_apply,
          LieAlgebra.ExtendScalars.bracket_tmul] using
          Submodule.tmul_mem_baseChange_of_mem (s * t)
            (SetLike.GradedBracket.bracket_mem x.property y.property)
      | add y z hy hz =>
        rw [map_add, lie_add]
        exact Submodule.add_mem _ hy hz
    | add x z hx hz =>
      rw [map_add, add_lie ((ℒ i).subtype.baseChange S x)
        ((ℒ i).subtype.baseChange S z) ((ℳ j).subtype.baseChange S y)]
      exact Submodule.add_mem _ hx hz

variable [AddCommMonoid N] [DecidableEq N] (ℒ : N → Submodule R L) [GradedLieAlgebra ℒ]

/-- The extended homogeneous pieces form a Lie grading on the scalar extension. -/
instance GradedLieAlgebra.baseChange :
    GradedLieAlgebra (fun n => (ℒ n).baseChange S) where
  toDecomposition := inferInstance
  toGradedBracket := inferInstance

/-- Scalar extension preserves the grading of a representation of a graded Lie algebra. -/
instance GradedLieModule.baseChange [DecidableEq ι] [AddCommMonoid ι]
    [DecidableEq κ] [VAdd ι κ] [AddCommGroup M] [Module R M]
    [LieRingModule L M] [LieModule R L M]
    (ℒ : ι → Submodule R L) [GradedLieAlgebra ℒ]
    (ℳ : κ → Submodule R M) [DirectSum.Decomposition ℳ] [GradedLieModule ℒ ℳ] :
    GradedLieModule (fun i => (ℒ i).baseChange S) (fun j => (ℳ j).baseChange S) where
  toGradedBracket := inferInstance

namespace TauCeti.PositiveDegrees

variable {N : Type*} [AddCommMonoid N] [DecidableEq N]
  (ℒ : N → Submodule R L) [GradedLieAlgebra ℒ] (d : PositiveDegrees N) [IsPositiveGrading d ℒ]

/-- Extending scalars commutes with the Lie ideal above a degree cutoff. -/
@[simp]
theorem degreeIdeal_baseChange (k : ℕ) :
    (d.degreeIdeal ℒ k).baseChange S =
      d.degreeIdeal (fun n => (ℒ n).baseChange S) k := by
  apply LieSubmodule.toSubmodule_injective
  simp only [LieSubmodule.coe_baseChange, degreeIdeal_toSubmodule, degreeSubmodule_baseChange]

/-- Truncation and extension of scalars commute as Lie algebras. -/
noncomputable def truncatedBaseChangeEquiv (k : ℕ) :
    d.truncatedLie (fun n => (ℒ n).baseChange S) k ≃ₗ⁅S⁆
      S ⊗[R] d.truncatedLie ℒ k :=
  (LieIdeal.quotEquivOfEq _ _ (d.degreeIdeal_baseChange ℒ k).symm).trans
    (LieIdeal.quotientBaseChangeEquiv S (d.degreeIdeal ℒ k))

/-- The comparison commutes with the scalar extension of the quotient projection. -/
@[simp]
theorem truncatedBaseChangeEquiv_mk (k : ℕ) (z : S ⊗[R] L) :
    d.truncatedBaseChangeEquiv ℒ k (LieSubmodule.Quotient.mk z) =
      LieHom.baseChange S (d.degreeIdeal ℒ k).mkQ z := by
  simp [truncatedBaseChangeEquiv]

/-- The comparison sends the class of a pure tensor to the tensor of the class. -/
theorem truncatedBaseChangeEquiv_mk_tmul (k : ℕ) (s : S) (x : L) :
    d.truncatedBaseChangeEquiv ℒ k (LieSubmodule.Quotient.mk (s ⊗ₜ[R] x)) =
      s ⊗ₜ[R] (LieSubmodule.Quotient.mk x : d.truncatedLie ℒ k) := by
  simp only [truncatedBaseChangeEquiv_mk, LieHom.baseChange_tmul, LieIdeal.mkQ_apply]

/-- The inverse comparison sends a tensor of a class to the class of the tensor. -/
@[simp]
theorem truncatedBaseChangeEquiv_symm_tmul (k : ℕ) (s : S) (x : L) :
    (d.truncatedBaseChangeEquiv ℒ k).symm
        (s ⊗ₜ[R] (LieSubmodule.Quotient.mk x : d.truncatedLie ℒ k)) =
      LieSubmodule.Quotient.mk (s ⊗ₜ[R] x) :=
  (d.truncatedBaseChangeEquiv ℒ k).symm_apply_eq.mpr
    (d.truncatedBaseChangeEquiv_mk_tmul ℒ k s x).symm

/-- Extending scalars intertwines the transitions between finite degree quotients. -/
@[simp]
theorem truncatedBaseChangeEquiv_truncationMap {k l : ℕ} (hkl : k ≤ l)
    (x : d.truncatedLie (fun n => (ℒ n).baseChange S) l) :
    d.truncatedBaseChangeEquiv ℒ k
        (d.truncationMap (fun n => (ℒ n).baseChange S) hkl x) =
      LieHom.baseChange S (d.truncationMap ℒ hkl) (d.truncatedBaseChangeEquiv ℒ l x) := by
  obtain ⟨x, rfl⟩ := (d.degreeIdeal (fun n => (ℒ n).baseChange S) l).surjective_mkQ x
  simp only [LieIdeal.mkQ_apply, truncationMap_mk, truncatedBaseChangeEquiv_mk]
  induction x using TensorProduct.inductionOn with
  | tmul s x => simp [LieIdeal.mkQ_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The truncation comparison identifies each extended homogeneous piece. -/
theorem map_truncatedGrading_baseChange (k : ℕ) (n : N) :
    (d.truncatedGrading (fun n => (ℒ n).baseChange S) k n).map
        (d.truncatedBaseChangeEquiv ℒ k).toLinearMap =
      (d.truncatedGrading ℒ k n).baseChange S := by
  have square : (d.truncatedBaseChangeEquiv ℒ k).toLinearMap.comp
      (d.degreeIdeal (fun n => (ℒ n).baseChange S) k).toSubmodule.mkQ =
        (d.degreeIdeal ℒ k).toSubmodule.mkQ.baseChange S := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro s x
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul,
      LieHom.coe_toLinearMap, LieEquiv.coe_coe]
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply]
    exact d.truncatedBaseChangeEquiv_mk_tmul ℒ k s x
  rw [truncatedGrading_eq, ← Submodule.map_comp, square, truncatedGrading_eq,
    Submodule.baseChange_map]

end TauCeti.PositiveDegrees

/-! ### Rescaling homogeneous elements -/

namespace TauCeti

/-- **Rescaling a sum of homogeneous elements.** Let `𝔤 = ⨁ W μ`, and let `g j` be homogeneous: the
bracket with `g j` maps `W μ` to `W (τ j μ)`. If there are units `s μ` of `B` with
`s (τ j μ) = s μ * ψ j`, then some `B`-linear automorphism of `B ⊗ 𝔤` preserves the extensions of
all sums of the `W μ` and carries the bracket with `∑ⱼ gⱼ` to the bracket with `∑ⱼ ψⱼ gⱼ`. -/
theorem exists_linearEquiv_lie_sum_tmul {K 𝔤 : Type*} [CommRing K] [LieRing 𝔤] [LieAlgebra K 𝔤]
    {Λ J : Type*} [DecidableEq Λ] [Fintype J]
    {W : Λ → Submodule K 𝔤} (hW : DirectSum.IsInternal W) {g : J → 𝔤} {τ : J → Λ → Λ}
    (hg : ∀ j μ, ∀ y ∈ W μ, ⁅y, g j⁆ ∈ W (τ j μ)) {B : Type*} [CommRing B] [Algebra K B]
    {ψ : J → B} {s : Λ → Bˣ} (hs : ∀ j μ, (s (τ j μ) : B) = s μ * ψ j) :
    ∃ σ : (B ⊗[K] 𝔤) ≃ₗ[B] B ⊗[K] 𝔤,
      (∀ (V : Set Λ) (x : B ⊗[K] 𝔤),
        σ x ∈ (⨆ μ ∈ V, W μ).baseChange B ↔ x ∈ (⨆ μ ∈ V, W μ).baseChange B) ∧
      ∀ y : B ⊗[K] 𝔤, σ ⁅y, 1 ⊗ₜ[K] ∑ j, g j⁆ = ⁅σ y, ∑ j, ψ j ⊗ₜ[K] g j⁆ := by
  -- `δ u` multiplies the extension of `W μ` by `u μ`.
  let δ := (hW.baseChange (S := B)).diagonalAlgHom
  have hδ (u : Λ → B) {μ} {z} (hz : z ∈ (W μ).baseChange B) : δ u z = u μ • z :=
    (hW.baseChange (S := B)).diagonalAlgHom_apply_of_mem u hz
  have hmem (u : Λ → B) (V : Set Λ) {z} (hz : z ∈ (⨆ μ ∈ V, W μ).baseChange B) :
      δ u z ∈ (⨆ μ ∈ V, W μ).baseChange B := by
    suffices (⨆ μ ∈ V, W μ).baseChange B ≤ ((⨆ μ ∈ V, W μ).baseChange B).comap (δ u) from this hz
    simp only [Submodule.baseChange_iSup]
    refine iSup₂_le fun μ hμ z hz ↦ ?_
    rw [Submodule.mem_comap, hδ u hz]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hz))
  have hinv {u v : Λ → B} (huv : u * v = 1) : δ u ∘ₗ δ v = LinearMap.id := by
    rw [← Module.End.mul_eq_comp, ← map_mul, huv, map_one, Module.End.one_eq_id]
  let σ : (B ⊗[K] 𝔤) ≃ₗ[B] B ⊗[K] 𝔤 := .ofLinearMap (δ fun μ ↦ s μ) (δ fun μ ↦ ↑(s μ)⁻¹)
    (hinv (funext fun μ ↦ (s μ).mul_inv)) (hinv (funext fun μ ↦ (s μ).inv_mul))
  refine ⟨σ, fun V x ↦ ⟨fun h ↦ ?_, hmem _ V⟩, fun y ↦ ?_⟩
  · rw [← σ.symm_apply_apply x]
    exact hmem _ V h
  simp only [σ, LinearEquiv.coe_ofLinearMap]
  induction y with
  | add y z hy hz => rw [add_lie, map_add, map_add, add_lie, hy, hz]
  | tmul c y =>
    induction y using hW.induction with
    | zero => simp
    | add y z hy hz => rw [TensorProduct.tmul_add, add_lie, map_add, map_add, add_lie, hy, hz]
    | mem μ y hy =>
      simp only [hδ _ (Submodule.tmul_mem_baseChange_of_mem c hy), TensorProduct.tmul_sum,
        lie_sum, map_sum, LieAlgebra.ExtendScalars.bracket_tmul, mul_one,
        hδ _ (Submodule.tmul_mem_baseChange_of_mem c (hg _ μ y hy)), hs,
        TensorProduct.smul_tmul', smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_right_comm, mul_assoc _ c]

end TauCeti
