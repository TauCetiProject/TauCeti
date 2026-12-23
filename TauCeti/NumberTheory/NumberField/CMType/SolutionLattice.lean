/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.LocalTerm
public import TauCeti.NumberTheory.NumberField.CMType.PeriodMap
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TorsionClass
public import Mathlib.NumberTheory.NumberField.FiniteAdeleRing
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.NumberTheory.NumberField.Embeddings
import TauCeti.NumberTheory.NumberField.Global.Adeles.FrameLatticeIndex

/-!
# The solutions of `P ≡ 2 β z P` modulo a frame lattice

Let `E` be a number field with a CM type `Φ`, let `x ∈ GL_n(𝔸_f)`, and let `Λ` be the image of
`Eⁿ ∩ x Ôⁿ` in `(E ⊗ ℝ)ⁿ`, written in the coordinates `Φ → n → ℂ`. For `z ∈ GL_n(E)` and
`β ∈ 𝓞_E` the vectors `P` with `(1 - 2 β z) P ∈ Λ` form a group. If `x⁻¹ z x` is integral, this
group contains `Λ` with index `∏ σ(det (1 - 2 β z))`, over the complex embeddings `σ` of `E`. For
separable characteristic polynomial this is the value at `1` of the factor of the local term of `z`
at `2 β`.

## Main definitions

* `TauCeti.CMType.solutionLattice`: the group of the `P` with `(1 - 2 β z) P ∈ Λ`.

## Main results

* `TauCeti.CMType.norm_nonneg`: norms to `ℚ` from a number field with a CM type are not negative.
* `TauCeti.CMType.card_solutionLattice_quotient`: the number of solutions modulo `Λ`.
* `TauCeti.CMType.eval_one_localTerm_charpoly`: the value at `1` of the local term of a matrix.

## Provenance

Adapted from `New.Variety.relIndex_comap_one_sub_two_smul`, `New.Variety.solutionLattice`,
`New.Variety.frameLattice_le_solutionLattice_and_card` and `New.Variety.eval_one_localTerm` in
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

include Φ in
/-- Norms to `ℚ` from a number field with a CM type are not negative: the complex embeddings come
in conjugate pairs. -/
theorem norm_nonneg (y : E) : 0 ≤ Algebra.norm ℚ y := by
  classical
  have h_conj : ∏ φ : E →+* ℂ with φ ∉ Φ, φ y = star (∏ φ : E →+* ℂ with φ ∈ Φ, φ y) := by
    rw [star_prod]
    refine Finset.prod_nbij' star star (fun φ hφ ↦ ?_) (fun φ hφ ↦ ?_) (fun φ _ ↦ star_star φ)
      (fun φ _ ↦ star_star φ) fun φ _ ↦ ?_
    · simpa [Φ.star_mem_iff] using hφ
    · simpa [Φ.star_mem_iff] using hφ
    · simp [RingHom.star_apply]
  have h := TauCeti.NumberField.algebraMap_norm_eq_prod_embeddings y
  rw [← Finset.prod_filter_mul_prod_filter_not _ (· ∈ Φ), h_conj, Complex.star_def,
    Complex.mul_conj, eq_ratCast, ← Complex.ofReal_ratCast, Complex.ofReal_inj] at h
  exact_mod_cast h ▸ Complex.normSq_nonneg _

/-- The group of the vectors `P` with `(1 - 2 β z) P` in the image of `Eⁿ ∩ x Ôⁿ`: the solutions of
`P ≡ 2 β z P` modulo this lattice. -/
def solutionLattice (x : GL n 𝔸ᶠ[E]) (z : GL n E) (β : 𝓞 E) : AddSubgroup (Φ → n → ℂ) :=
  (x.frameLattice.toAddSubgroup.map Φ.vecEmbedding).comap
    (Φ.matrixAction (1 - (2 * (β : E)) • (z : Matrix n n E))).toAddMonoidHom

variable {Φ} {x : GL n 𝔸ᶠ[E]} {z : GL n E} {β : 𝓞 E}

/-- `P` is a solution when `(1 - 2 β z) P` lies in the image of `Eⁿ ∩ x Ôⁿ`. -/
theorem mem_solutionLattice_iff {P : Φ → n → ℂ} :
    P ∈ Φ.solutionLattice x z β ↔ Φ.matrixAction (1 - (2 * (β : E)) • (z : Matrix n n E)) P ∈
      x.frameLattice.toAddSubgroup.map Φ.vecEmbedding :=
  Iff.rfl

section Integral

variable (hz : ∀ i j, ((↑x⁻¹ : Matrix n n 𝔸ᶠ[E]) *
  (z : Matrix n n E).map (algebraMap E 𝔸ᶠ[E]) * (↑x : Matrix n n 𝔸ᶠ[E])) i j ∈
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
      (1 - (2 * (β : E)) • (z : Matrix n n E)).mulVecLin.toAddMonoidHom).map Φ.vecEmbedding := by
  have h_det := GeneralLinearGroup.det_one_sub_two_mul_smul_ne_zero hz β
  set B := 1 - (2 * (β : E)) • (z : Matrix n n E)
  let B' := GeneralLinearGroup.mkOfDetNeZero B h_det
  ext P
  constructor
  · rintro ⟨y, hy, hyP⟩
    refine ⟨((B' : Matrix n n E)⁻¹) *ᵥ y, ?_, ?_⟩
    · have h : B *ᵥ ((B' : Matrix n n E)⁻¹ *ᵥ y) = y := by
        rw [mulVec_mulVec, ← coe_units_inv]
        exact (congrArg (· *ᵥ y) (Units.mul_inv B')).trans (one_mulVec y)
      exact (congrArg (· ∈ x.frameLattice) h).mpr hy
    · rw [← Φ.matrixAction_vecEmbedding, hyP]
      exact CMType.matrixAction_inv_matrixAction B' P
  · rintro ⟨y, hy, rfl⟩
    exact ⟨B *ᵥ y, hy, (Φ.matrixAction_vecEmbedding _ _).symm⟩

/-- **The number of solutions** of `P ≡ 2 β z P` modulo the lattice of `x` is the product of the
`σ (det (1 - 2 β z))` over the complex embeddings `σ`, when `x⁻¹ z x` is integral. -/
theorem card_solutionLattice_quotient (Φ : CMType E) (β : 𝓞 E) :
    (Nat.card (Φ.solutionLattice x z β ⧸ (x.frameLattice.toAddSubgroup.map
      Φ.vecEmbedding).addSubgroupOf (Φ.solutionLattice x z β)) : ℂ) =
        ∏ σ : E →+* ℂ, σ (1 - (2 * (β : E)) • (z : Matrix n n E)).det := by
  -- `relIndex` is by definition the order of this quotient
  have h_index : Nat.card (Φ.solutionLattice x z β ⧸ (x.frameLattice.toAddSubgroup.map
      Φ.vecEmbedding).addSubgroupOf (Φ.solutionLattice x z β)) =
        (x.frameLattice.toAddSubgroup.map Φ.vecEmbedding).relIndex
          (Φ.solutionLattice x z β) := rfl
  have h := GeneralLinearGroup.relIndex_comap_one_sub_two_mul_smul_eq_abs_norm_det hz β
  rw [abs_of_nonneg (Φ.norm_nonneg _)] at h
  rw [h_index, solutionLattice_eq_map hz, AddSubgroup.relIndex_map_map_of_injective _ _
    Φ.vecEmbedding_injective, ← TauCeti.NumberField.algebraMap_norm_eq_prod_embeddings, ← h,
    eq_ratCast, Rat.cast_natCast]

end Integral

/-- **The local term of a matrix at `1`**: for `z` with separable characteristic polynomial, the
value at `1` of the local term is `∏ i, ∏ σ, σ (det (1 - α_i z))`. -/
theorem eval_one_localTerm_charpoly {φ₀ : Φ} {ι : Type*} [Fintype ι] (α : ι → 𝓞 E)
    (hz : (z : Matrix n n E).charpoly.Separable) (j : n) :
    (localTerm Φ φ₀ α (z : Matrix n n E).charpoly j).eval 1 =
      ∏ i, ∏ σ : E →+* ℂ, σ (1 - (α i : E) • (z : Matrix n n E)).det := by
  rw [eval_one_localTerm α _ (injective_rootEnumeration_charpoly_map (IsAlgClosed.splits _)
    (hz.map (f := (φ₀ : E →+* ℂ)))) j]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun σ _ ↦ ?_
  have h : σ.mapMatrix (1 - (α i : E) • (z : Matrix n n E)) =
      1 - σ (α i) • (z : Matrix n n E).map σ := by
    rw [map_sub, map_one]
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  -- `det (1 - c M)` is the product of `1 - c r` over the characteristic roots `r` of `M`
  have h_det (M : Matrix n n ℂ) (c : ℂ) :
      (M.charpoly.roots.map fun r ↦ 1 - c * r).prod = (1 - c • M).det := by
    have h_aeval : aeval M (1 - C c * X) = 1 - c • M := by
      simp [Algebra.smul_def]
    rw [← h_aeval, det_aeval_eq_prod_roots_charpoly]
    simp
  rw [← charpoly_map, h_det, RingHom.map_det, h]

end TauCeti.CMType
