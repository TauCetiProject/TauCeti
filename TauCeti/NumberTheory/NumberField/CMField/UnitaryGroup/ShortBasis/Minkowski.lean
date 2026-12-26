/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.Second
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.LinearAlgebra.LinearIndependent.Update
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Determinant
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FrameFor.FramedHermitianSpace

/-!
# Lattice bases with a bounded product of lengths

Let `V` be a hermitian space of dimension `n` over a CM field `E`, with an adelic frame of any
signs, `Λ_V` its lattice and `λ(V)` its first minimum (truncated at one). The determinant of the
frame has idele norm one, so Minkowski's second theorem over the adeles gives a basis of `E^n` in
`Λ_V`, ordered by length, the product of whose lengths is bounded in terms of `E` and `n` alone.
A shortest vector of `Λ_V` can be exchanged into this basis without increasing the product.

## Main results

* `TauCeti.FramedHermitianSpace.frameLength_adelicFrame`: the lengths of rational vectors in `V`
  are their lengths at the frame, as one matrix in `GL_n(𝔸)`.
* `TauCeti.FramedHermitianSpace.exists_basis_mem_lattice_prod_vectorLength_sq_le`: the basis with
  bounded product of lengths, starting with a shortest vector.

## Attribution

Adapted from `New.Space.exists_basis_prod_norm_le` in
`src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean). There the shortest vector is kept apart from
the basis; here it is exchanged into the basis.
-/

public section

open IsDedekindDomain Matrix Module NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing NNReal

namespace TauCeti.FramedHermitianSpace

/-- The length of a rational vector at the adelic frame, as one matrix in `GL_n(𝔸)`, is its length
in `V`. -/
@[simp]
theorem frameLength_adelicFrame {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι]
    [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) (ξ : ι → E) :
    GeneralLinearGroup.frameLength V.adelicFrame ξ = V.vectorLength ξ := by
  have hfst (i : ι) : (((↑V.adelicFrame⁻¹ : Matrix ι ι 𝔸[E]) *ᵥ (algebraMap E 𝔸[E] ∘ ξ)) i).1 =
      ((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ
        (algebraMap E (InfiniteAdeleRing E) ∘ ξ)) i := by
    rw [← map_fst_adelicFrame, ← map_inv, ← RingHom.coe_fst, RingHom.map_mulVec]
    simp only [mulVec, dotProduct, Matrix.map_apply, GeneralLinearGroup.map_apply,
      Function.comp_apply, RingHom.coe_fst, AdeleRing.algebraMap_fst_def]
  rw [GeneralLinearGroup.frameLength_def, vectorLength_def, EuclideanSpace.norm_eq,
    Fintype.sum_prod_type]
  simp only [archCoords_apply, InfinitePlace.Completion.norm_extensionEmbedding, hfst]

variable {E : Type} {ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- Minkowski's second theorem for the lattice of `V`, with the vectors indexed by `Fin (m + 1)`. -/
private theorem exists_linearIndependent_mem_lattice_prod_vectorLength_sq_le {m : ℕ}
    (hm : Fintype.card ι = m + 1) :
    ∃ v : Fin (m + 1) → ι → E, LinearIndependent E v ∧ (∀ j, v j ∈ V.lattice) ∧
      (∏ j, V.vectorLength (v j)) ^ 2 ≤
        (Fintype.card (InfinitePlace E) * Fintype.card ι * rootDiscr E) ^ Fintype.card ι := by
  have hrd : 0 ≤ rootDiscr E := by
    rw [rootDiscr_def]
    positivity
  obtain ⟨v, hv, hmem, -, hprod⟩ :=
    GeneralLinearGroup.exists_linearIndependent_ideleNorm_det_mul_prod_frameLength_le_rootDiscr
      V.adelicFrame
  let e : Fin (m + 1) ≃ Fin (Fintype.card ι) := finCongr hm.symm
  refine ⟨v ∘ e, hv.comp e e.injective,
    fun j ↦ V.frameLattice_map_snd_adelicFrame.le (hmem (e j)), ?_⟩
  simp only [ideleNorm_det_adelicFrame, Units.val_one, NNReal.coe_one, one_mul,
    frameLength_adelicFrame, Finset.prod_pow] at hprod
  rw [← e.prod_comp, pow_mul, mul_comm (Fintype.card (InfinitePlace E)) (Fintype.card ι),
    pow_mul] at hprod
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) Fintype.card_ne_zero).1 hprod

/-- **A lattice basis with bounded product of lengths.** Let `n = m + 1` be the dimension of `V`
and `f` the number of infinite places of `E`. The lattice of `V` contains a basis of `E^n` over
`E`, ordered by length, such that the square of the product of the lengths is at most
`(f n rd_E) ^ n`. If `λ(V) < 1`, its first member has length `λ(V)`. -/
theorem exists_basis_mem_lattice_prod_vectorLength_sq_le {m : ℕ} (hm : Fintype.card ι = m + 1) :
    ∃ b : Basis (Fin (m + 1)) E (ι → E), (∀ j, b j ∈ V.lattice) ∧
      Monotone (V.vectorLength ∘ b) ∧
      (V.firstMinimum < 1 → V.vectorLength (b 0) = V.firstMinimum) ∧
      (∏ j, V.vectorLength (b j)) ^ 2 ≤
        (Fintype.card (InfinitePlace E) * Fintype.card ι * rootDiscr E) ^ Fintype.card ι := by
  have hfin : Fintype.card (Fin (m + 1)) = finrank E (ι → E) := by simp [hm]
  obtain ⟨v, hv, hmem, hprod⟩ :=
    V.exists_linearIndependent_mem_lattice_prod_vectorLength_sq_le hm
  -- exchange a shortest vector into the basis
  obtain ⟨u, hu, hu_mem, hu_min, hu_prod⟩ : ∃ u : Fin (m + 1) → ι → E, LinearIndependent E u ∧
      (∀ j, u j ∈ V.lattice) ∧
      (V.firstMinimum < 1 → ∃ i, V.vectorLength (u i) = V.firstMinimum) ∧
      ∏ j, V.vectorLength (u j) ≤ ∏ j, V.vectorLength (v j) := by
    by_cases hlt : V.firstMinimum < 1
    · obtain ⟨ξ, hξ, hξ_ne, hξ_len⟩ := V.exists_vectorLength_eq_firstMinimum hlt
      obtain ⟨i, hi⟩ := hv.exists_update_of_mem_span
        (hv.span_eq_top_of_card_eq_finrank' hfin ▸ Submodule.mem_top) hξ_ne
      refine ⟨_, hi, fun j ↦ ?_, fun _ ↦ ⟨i, by rw [Function.update_self, hξ_len]⟩,
        Finset.prod_le_prod₀ (fun _ _ ↦ V.vectorLength_nonneg _) fun j _ ↦ ?_⟩ <;>
      rcases eq_or_ne j i with rfl | hj
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hj]
        exact hmem j
      · rw [Function.update_self, hξ_len]
        exact V.firstMinimum_le_vectorLength (hmem j) (hv.ne_zero j)
      · rw [Function.update_of_ne hj]
    · exact ⟨v, hv, hmem, fun h ↦ (hlt h).elim, le_rfl⟩
  -- sort by length
  let σ := Tuple.sort (V.vectorLength ∘ u)
  have hσ : Monotone ((V.vectorLength ∘ u) ∘ σ) := Tuple.monotone_sort _
  let b := basisOfLinearIndependentOfCardEqFinrank (hu.comp σ σ.injective) hfin
  have hb : ⇑b = u ∘ σ := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine ⟨b, fun j ↦ ?_, by rwa [hb], fun hlt ↦ ?_, ?_⟩
  · rw [hb]
    exact hu_mem _
  · obtain ⟨i, hi⟩ := hu_min hlt
    refine le_antisymm ?_ (V.firstMinimum_le_vectorLength (hb ▸ hu_mem _) (b.ne_zero 0))
    have h := hσ (Fin.zero_le (σ.symm i))
    rw [hb, ← hi]
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h
  · have h : ∏ j, V.vectorLength (b j) = ∏ j, V.vectorLength (u j) := by
      rw [hb]
      exact Equiv.prod_comp σ fun j ↦ V.vectorLength (u j)
    rw [h]
    exact (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ V.vectorLength_nonneg _) hu_prod
      2).trans hprod

end TauCeti.FramedHermitianSpace
