/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.PeriodMap
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TorsionClass
public import Mathlib.NumberTheory.NumberField.FiniteAdeleRing
import TauCeti.NumberTheory.NumberField.Embeddings
import TauCeti.NumberTheory.NumberField.Global.Adeles.FrameLatticeIndex
import TauCeti.NumberTheory.NumberField.TotallyPositive

/-!
# The solutions of `P ≡ 2 β z P` modulo a frame lattice

Let `E` be a number field with a CM type `Φ`, let `x ∈ GL_n(𝔸_f)`, and let `Λ` be the image of
`Eⁿ ∩ x Ôⁿ` in `(E ⊗ ℝ)ⁿ`, written in the coordinates `Φ → n → ℂ`. For `z ∈ Mₙ(E)` and
`β ∈ 𝓞_E` the vectors `P` with `(1 - 2 β z) P ∈ Λ` form a group. If `x⁻¹ z x` is integral, this
group contains `Λ` with index `∏ σ(det (1 - 2 β z))`, over the complex embeddings `σ` of `E`. For
separable characteristic polynomial this is the value at `1` of the factor of the local term of `z`
at `2 β` (`TauCeti.eval_one_localTerm_charpoly`).

## Main definitions

* `TauCeti.CMType.solutionLattice`: the group of the `P` with `(1 - 2 β z) P ∈ Λ`.

## Main results

* `TauCeti.CMType.matrixAction_mem_map_frameLattice`,
  `TauCeti.CMType.matrixAction_mem_solutionLattice`: `w ∈ GL_n(E)` with `x'⁻¹ w x` integral carries
  the lattice and the solutions for `x` to those for `x'`.
* `TauCeti.CMType.card_solutionLattice_quotient`: the number of solutions modulo `Λ`.

## Provenance

Adapted from `New.Variety.relIndex_comap_one_sub_two_smul`, `New.Variety.solutionLattice` and
`New.Variety.frameLattice_le_solutionLattice_and_card` in
`src/Lib/Shimura/Transfer/Lefschetz.lean` of the community repository
`https://github.com/leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0),
which descends from `https://github.com/lsernau/grh-lean`, Copyright 2026 Anthropic, PBC. The index
is that of `Matrix.GeneralLinearGroup.relIndex_comap_one_sub_two_mul_smul_eq_abs_norm_det`.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField Polynomial
open scoped NumberField.AdeleRing

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] (Φ : CMType E) {n : Type*} [Fintype n]
  [DecidableEq n]

/-- The group of the vectors `P` with `(1 - 2 β z) P` in the image of `Eⁿ ∩ x Ôⁿ`: the solutions of
`P ≡ 2 β z P` modulo this lattice. -/
def solutionLattice (x : GL n 𝔸ᶠ[E]) (z : Matrix n n E) (β : 𝓞 E) : AddSubgroup (Φ → n → ℂ) :=
  (x.frameLattice.toAddSubgroup.map Φ.vecEmbedding).comap
    (Φ.matrixAction (1 - (2 * (β : E)) • z)).toAddMonoidHom

variable {Φ} {x : GL n 𝔸ᶠ[E]} {z : Matrix n n E} {β : 𝓞 E}

/-- If `x'⁻¹ z x` is integral, then `z` carries the image of `Eⁿ ∩ x Ôⁿ` into that of
`Eⁿ ∩ x' Ôⁿ`. -/
theorem matrixAction_mem_map_frameLattice {x' : GL n 𝔸ᶠ[E]}
    (hz : ∀ i j, ((↑x'⁻¹ : Matrix n n 𝔸ᶠ[E]) *
      z.map (algebraMap E 𝔸ᶠ[E]) * (↑x : Matrix n n 𝔸ᶠ[E])) i j ∈
        FiniteAdeleRing.integralAdeles (𝓞 E) E)
    {P : Φ → n → ℂ} (hP : P ∈ x.frameLattice.toAddSubgroup.map Φ.vecEmbedding) :
    Φ.matrixAction z P ∈ x'.frameLattice.toAddSubgroup.map Φ.vecEmbedding := by
  obtain ⟨y, hy, rfl⟩ := AddSubgroup.mem_map.1 hP
  rw [Submodule.mem_toAddSubgroup] at hy
  rw [matrixAction_vecEmbedding]
  exact AddSubgroup.mem_map_of_mem _
    ((Submodule.mem_toAddSubgroup _).2 (GeneralLinearGroup.mulVec_mem_frameLattice hz hy))

/-- `P` is a solution when `(1 - 2 β z) P` lies in the image of `Eⁿ ∩ x Ôⁿ`. -/
theorem mem_solutionLattice_iff {P : Φ → n → ℂ} :
    P ∈ Φ.solutionLattice x z β ↔ Φ.matrixAction (1 - (2 * (β : E)) • z) P ∈
      x.frameLattice.toAddSubgroup.map Φ.vecEmbedding :=
  Iff.rfl

/-- **Solutions under a change of basis**: if `w ∈ GL_n(E)` and `x'⁻¹ w x` is integral, then `w`
carries the solutions for `(x, z)` to solutions for `(x', w z w⁻¹)`. -/
theorem matrixAction_mem_solutionLattice {x' : GL n 𝔸ᶠ[E]} {w : GL n E}
    (hw : ∀ i j, ((↑x'⁻¹ : Matrix n n 𝔸ᶠ[E]) * (w : Matrix n n E).map (algebraMap E 𝔸ᶠ[E]) *
      (↑x : Matrix n n 𝔸ᶠ[E])) i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
    {P : Φ → n → ℂ} (hP : P ∈ Φ.solutionLattice x z β) :
    Φ.matrixAction w P ∈
      Φ.solutionLattice x' ((w : Matrix n n E) * z * (↑w⁻¹ : Matrix n n E)) β := by
  have h : (1 - (2 * (β : E)) • ((w : Matrix n n E) * z * (↑w⁻¹ : Matrix n n E))) * w =
      w * (1 - (2 * (β : E)) • z) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc,
      Units.inv_mul]
  rw [mem_solutionLattice_iff, ← matrixAction_mul_apply, h, matrixAction_mul_apply]
  exact matrixAction_mem_map_frameLattice hw (mem_solutionLattice_iff.1 hP)

section Integral

variable (hz : ∀ i j, ((↑x⁻¹ : Matrix n n 𝔸ᶠ[E]) *
  z.map (algebraMap E 𝔸ᶠ[E]) * (↑x : Matrix n n 𝔸ᶠ[E])) i j ∈
    FiniteAdeleRing.integralAdeles (𝓞 E) E)
include hz

/-- The lattice of `x` consists of solutions, when `x⁻¹ z x` is integral. -/
theorem map_frameLattice_le_solutionLattice (Φ : CMType E) (β : 𝓞 E) :
    x.frameLattice.toAddSubgroup.map Φ.vecEmbedding ≤ Φ.solutionLattice x z β := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨_, GeneralLinearGroup.one_sub_two_mul_smul_mulVec_mem_frameLattice hz β hy,
    (Φ.matrixAction_vecEmbedding _ _).symm⟩

/-- The solutions are the images of the `y ∈ Eⁿ` with `(1 - 2 β z) y ∈ Eⁿ ∩ x Ôⁿ`. -/
private theorem solutionLattice_eq_map (Φ : CMType E) (β : 𝓞 E) :
    Φ.solutionLattice x z β = (x.frameLattice.toAddSubgroup.comap
      (1 - (2 * (β : E)) • z).mulVecLin.toAddMonoidHom).map Φ.vecEmbedding := by
  have h_det := GeneralLinearGroup.det_one_sub_two_mul_smul_ne_zero hz β
  ext P
  rw [mem_solutionLattice_iff, AddSubgroup.mem_map, AddSubgroup.mem_map]
  set B := 1 - (2 * (β : E)) • z
  have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr h_det
  constructor
  · rintro ⟨y, hy, hyP⟩
    refine ⟨B⁻¹ *ᵥ y, ?_, ?_⟩
    · rw [AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe, mulVecLin_apply, mulVec_mulVec,
        mul_nonsing_inv B hB, one_mulVec]
      exact hy
    · rw [← Φ.matrixAction_vecEmbedding, hyP, ← matrixAction_mul_apply, nonsing_inv_mul B hB,
        matrixAction_one, LinearMap.id_apply]
  · rintro ⟨y, hy, rfl⟩
    rw [AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe, mulVecLin_apply] at hy
    exact ⟨B *ᵥ y, hy, (Φ.matrixAction_vecEmbedding _ _).symm⟩

/-- **The number of solutions** of `P ≡ 2 β z P` modulo the lattice of `x` is the product of the
`σ (det (1 - 2 β z))` over the complex embeddings `σ`, when `x⁻¹ z x` is integral. -/
theorem card_solutionLattice_quotient (Φ : CMType E) (β : 𝓞 E) :
    (Nat.card (Φ.solutionLattice x z β ⧸ (x.frameLattice.toAddSubgroup.map
      Φ.vecEmbedding).addSubgroupOf (Φ.solutionLattice x z β)) : ℂ) =
        ∏ σ : E →+* ℂ, σ (1 - (2 * (β : E)) • z).det := by
  -- `relIndex` is by definition the order of this quotient
  have h_index : Nat.card (Φ.solutionLattice x z β ⧸ (x.frameLattice.toAddSubgroup.map
      Φ.vecEmbedding).addSubgroupOf (Φ.solutionLattice x z β)) =
        (x.frameLattice.toAddSubgroup.map Φ.vecEmbedding).relIndex
          (Φ.solutionLattice x z β) := rfl
  have h := GeneralLinearGroup.relIndex_comap_one_sub_two_mul_smul_eq_abs_norm_det hz β
  have := nonempty_iff_isTotallyComplex.mp ⟨Φ⟩
  rw [abs_of_nonneg (norm_nonneg_of_isTotallyPositive (by simp [isTotallyPositive_iff]))] at h
  rw [h_index, solutionLattice_eq_map hz, AddSubgroup.relIndex_map_map_of_injective _ _
    Φ.vecEmbedding_injective, ← TauCeti.NumberField.algebraMap_norm_eq_prod_embeddings, ← h,
    eq_ratCast, Rat.cast_natCast]

end Integral

end TauCeti.CMType
