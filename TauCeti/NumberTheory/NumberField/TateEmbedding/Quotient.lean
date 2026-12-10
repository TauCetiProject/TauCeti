/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.TateLine
public import TauCeti.NumberTheory.NumberField.TateEmbedding.Trace
import TauCeti.NumberTheory.NumberField.ComplexEmbedding.Extension

/-!
# The quotient model of the embedding Tate space

Let `F` be a field and `k` a natural number, and put `n = k + 1`. The real Deligne cohomology
`H¹_D(Spec ℂ, ℝ(n))` of a complex point is `ℂ / ℝ(n)`, and that of `Spec (F ⊗_ℚ ℝ)` is the
real vector space

  `Dₙ(F) = (∏_{σ : F →+* ℂ} ℂ / ℝ(n))^conj`

of functions `v` on the complex embeddings of `F` with values in `ℂ / ℝ(n)` such that
`v (conj σ) = conj (v σ)`, where conjugation acts on both the embeddings and the coefficients
(Burgos, Examples 10.4 and 10.5 and Remark 10.6). This file defines that space as
`tateEmbeddingQuotientSpace F k` and identifies it with the embedding Tate space
`Vₙ(F) = tateEmbeddingSpace F k` of `TauCeti.NumberTheory.NumberField.TateEmbedding.Basic`.

The identification applies at every embedding the projection
`P_k(z) = (z + (-1)^k conj z) / 2` of `ℂ` onto `ℝ(k)` along `ℝ(n)`
(`Complex.coe_quotientEquivOfIsCompl_realTateLine_succ_mk`): the class of `z` goes to `P_k(z)`,
whatever the representative, and the inverse sends a value in `ℝ(k)` to its class modulo `ℝ(n)`.
In the coordinates of the embedding Tate space, the class of `z` at `σ` has coordinate
`Re (z / (2πi)^k)`.

The integral structure `tateEmbeddingQuotientLattice F k` is the conjugation-equivariant product of
the images of `ℤ(k) = (2πi)^k ℤ` in `ℂ / ℝ(n)`. The identification carries it onto the
embedding Tate lattice `Cₙ(F)`, sending the class of `(2πi)^k` to coordinate `1`. Finally, the
restriction and the trace of the quotient model, defined by the same formulas as on the embedding
Tate space (pulling back along restriction of embeddings, and summing over the embeddings above a
given one), correspond to the restriction and the trace of
`TauCeti.NumberTheory.NumberField.TateEmbedding.Trace`.

## Main definitions

* `TauCeti.NumberField.tateEmbeddingQuotientSpace F k`: the conjugation-equivariant functions on
  the complex embeddings of `F` with values in `ℂ / ℝ(k + 1)`.
* `TauCeti.NumberField.tateEmbeddingQuotientEquiv F k`: its real linear equivalence with
  `tateEmbeddingSpace F k`.
* `TauCeti.NumberField.tateEmbeddingQuotientLattice F k`: the elements with values in the image of
  `ℤ(k)`.
* `TauCeti.NumberField.tateEmbeddingQuotientRestrict f k`,
  `TauCeti.NumberField.tateEmbeddingQuotientTrace F E k`: restriction and trace.

## Main results

* `TauCeti.NumberField.tateEmbeddingQuotientEquiv_apply_of_eq_mk`: the identification is the
  projection `[z] ↦ (z + (-1)^k conj z) / 2` at every embedding.
* `TauCeti.NumberField.tateEmbeddingCoord_tateEmbeddingQuotientEquiv_of_eq_mk`: in coordinates it
  is `[z] ↦ Re (z / (2πi)^k)`.
* `TauCeti.NumberField.tateEmbeddingQuotientEquiv_mem_tateEmbeddingLattice_iff`: the
  identification carries the quotient lattice onto the embedding Tate lattice.
* `TauCeti.NumberField.tateEmbeddingQuotientEquiv_tateEmbeddingQuotientRestrict`,
  `TauCeti.NumberField.tateEmbeddingQuotientEquiv_tateEmbeddingQuotientTrace`: the identification
  intertwines restriction and trace.

## References

* J. I. Burgos Gil, *The regulators of Beilinson and Borel*, CRM Monograph Series 15, American
  Mathematical Society, 2002, Examples 10.4 and 10.5, Remark 10.6 and Definition 10.8.
-/

public section

noncomputable section

open NumberField ComplexConjugate Complex

namespace TauCeti.NumberField

variable (F : Type*) [Field F] (k : ℕ)

/-- The conjugation-equivariant functions on the complex embeddings of `F` with values in
`ℂ / ℝ(k + 1)`, where `ℝ(k + 1) = (2πi)^(k + 1) ℝ`: conjugation acts on both the embeddings and the
coefficients. For `k = n - 1` this is the real vector space `Dₙ(F)` modelling the real Deligne
cohomology `H¹_D(Spec (F ⊗_ℚ ℝ), ℝ(n))`. -/
def tateEmbeddingQuotientSpace :
    Submodule ℝ ((F →+* ℂ) → ℂ ⧸ realTateLine (k + 1)) where
  carrier := {v | ∀ σ, v (ComplexEmbedding.conjugate σ) = realTateLineQuotientConj (k + 1) (v σ)}
  add_mem' hv hv' σ := by simp [hv σ, hv' σ]
  zero_mem' _ := by simp
  smul_mem' c v hv σ := by simp [hv σ]

variable {F k}

@[simp]
theorem mem_tateEmbeddingQuotientSpace_iff {v : (F →+* ℂ) → ℂ ⧸ realTateLine (k + 1)} :
    v ∈ tateEmbeddingQuotientSpace F k ↔
      ∀ σ, v (ComplexEmbedding.conjugate σ) = realTateLineQuotientConj (k + 1) (v σ) :=
  Iff.rfl

/-- The projection `ℂ / ℝ(k + 1) ≃ ℝ(k)`, followed by the inclusion of `ℝ(k)` into `ℂ`. -/
private def proj (k : ℕ) : (ℂ ⧸ realTateLine (k + 1)) →ₗ[ℝ] ℂ :=
  (realTateLine k).subtype ∘ₗ ((realTateLine (k + 1)).quotientEquivOfIsCompl (realTateLine k)
    (isCompl_realTateLine_succ k).symm).toLinearMap

private theorem proj_apply (k : ℕ) (x : ℂ ⧸ realTateLine (k + 1)) :
    proj k x = (realTateLine (k + 1)).quotientEquivOfIsCompl (realTateLine k)
      (isCompl_realTateLine_succ k).symm x :=
  (rfl)

private theorem proj_mem_tateEmbeddingSpace (v : tateEmbeddingQuotientSpace F k) :
    (fun σ ↦ proj k ((v : (F →+* ℂ) → ℂ ⧸ realTateLine (k + 1)) σ)) ∈
      tateEmbeddingSpace F k := by
  refine mem_tateEmbeddingSpace_iff.mpr ⟨fun σ ↦ (mem_realTateLine_iff k _).mp
    (by rw [proj_apply]; exact Submodule.coe_mem _), fun σ ↦ ?_⟩
  rw [v.property σ, proj_apply, proj_apply,
    coe_quotientEquivOfIsCompl_realTateLine_succ_realTateLineQuotientConj]

private theorem mk_mem_tateEmbeddingQuotientSpace (w : tateEmbeddingSpace F k) :
    (fun σ ↦ (Submodule.Quotient.mk ((w : (F →+* ℂ) → ℂ) σ) : ℂ ⧸ realTateLine (k + 1))) ∈
      tateEmbeddingQuotientSpace F k := fun σ ↦ by
  beta_reduce
  rw [(mem_tateEmbeddingSpace_iff.mp w.property).2 σ, realTateLineQuotientConj_mk]

variable (F k)

/-- The identification of the quotient model `Dₙ(F)` with the embedding Tate space `Vₙ(F)`, for
`k = n - 1`: at every embedding, the class of `z` modulo `ℝ(k + 1)` goes to its projection
`(z + (-1)^k conj z) / 2` onto `ℝ(k)`. The inverse sends a value in `ℝ(k)` to its class. -/
def tateEmbeddingQuotientEquiv : tateEmbeddingQuotientSpace F k ≃ₗ[ℝ] tateEmbeddingSpace F k where
  toFun v := ⟨_, proj_mem_tateEmbeddingSpace v⟩
  map_add' v v' := by
    ext σ
    simp
  map_smul' c v := by
    ext σ
    simp
  invFun w := ⟨_, mk_mem_tateEmbeddingQuotientSpace w⟩
  left_inv v := by
    ext σ
    simp [proj_apply]
  right_inv w := by
    ext σ
    obtain ⟨r, hr⟩ := (mem_tateEmbeddingSpace_iff.mp w.property).1 σ
    have hw : (w : (F →+* ℂ) → ℂ) σ ∈ realTateLine k := (mem_realTateLine_iff k _).mpr ⟨r, hr⟩
    dsimp only
    rw [proj_apply]
    exact congr_arg Subtype.val
      (Submodule.quotientEquivOfIsCompl_apply_mk_right (isCompl_realTateLine_succ k).symm ⟨_, hw⟩)

variable {F k}

theorem tateEmbeddingQuotientEquiv_apply (v : tateEmbeddingQuotientSpace F k) (σ : F →+* ℂ) :
    (tateEmbeddingQuotientEquiv F k v : (F →+* ℂ) → ℂ) σ =
      (realTateLine (k + 1)).quotientEquivOfIsCompl (realTateLine k)
        (isCompl_realTateLine_succ k).symm ((v : (F →+* ℂ) → ℂ ⧸ realTateLine (k + 1)) σ) :=
  proj_apply k _

/-- At an embedding where `v` is the class of `z`, the identification takes the value
`(z + (-1)^k conj z) / 2`. -/
theorem tateEmbeddingQuotientEquiv_apply_of_eq_mk {v : tateEmbeddingQuotientSpace F k}
    {σ : F →+* ℂ} {z : ℂ}
    (h : (v : (F →+* ℂ) → ℂ ⧸ realTateLine (k + 1)) σ = Submodule.Quotient.mk z) :
    (tateEmbeddingQuotientEquiv F k v : (F →+* ℂ) → ℂ) σ = (z + (-1) ^ k * conj z) / 2 := by
  rw [tateEmbeddingQuotientEquiv_apply, h, coe_quotientEquivOfIsCompl_realTateLine_succ_mk]

@[simp]
theorem tateEmbeddingQuotientEquiv_symm_apply (w : tateEmbeddingSpace F k) (σ : F →+* ℂ) :
    ((tateEmbeddingQuotientEquiv F k).symm w : (F →+* ℂ) → ℂ ⧸ realTateLine (k + 1)) σ =
      Submodule.Quotient.mk ((w : (F →+* ℂ) → ℂ) σ) :=
  (rfl)

/-- At an embedding where `v` is the class of `z`, the identification has coordinate
`Re (z / (2πi)^k)`. -/
theorem tateEmbeddingCoord_tateEmbeddingQuotientEquiv_of_eq_mk
    {v : tateEmbeddingQuotientSpace F k} {σ : F →+* ℂ} {z : ℂ}
    (h : (v : (F →+* ℂ) → ℂ ⧸ realTateLine (k + 1)) σ = Submodule.Quotient.mk z) :
    tateEmbeddingCoord F k σ (tateEmbeddingQuotientEquiv F k v) =
      (z / (2 * Real.pi * I) ^ k).re := by
  rw [tateEmbeddingCoord_eq_iff, tateEmbeddingQuotientEquiv_apply, h,
    Submodule.quotientEquivOfIsCompl_apply_mk, Submodule.coe_projectionOnto_apply,
    projection_realTateLine_succ_apply_eq_re_mul]

section Lattice

variable (F k)

/-- The integral structure of the quotient model: the elements whose value at every embedding is
the class of an element of `ℤ(k) = (2πi)^k ℤ`. For `k = n - 1` it corresponds to the coordinate
lattice `Cₙ(F)` under `tateEmbeddingQuotientEquiv`. -/
def tateEmbeddingQuotientLattice : Submodule ℤ (tateEmbeddingQuotientSpace F k) where
  carrier := {v | ∀ σ, ∃ m : ℤ, (v : (F →+* ℂ) → ℂ ⧸ realTateLine (k + 1)) σ =
    Submodule.Quotient.mk ((m : ℂ) * (2 * Real.pi * I) ^ k)}
  add_mem' := by
    rintro v v' hv hv' σ
    obtain ⟨m, hm⟩ := hv σ
    obtain ⟨m', hm'⟩ := hv' σ
    exact ⟨m + m', by simp [hm, hm', add_mul]⟩
  zero_mem' _ := ⟨0, by simp⟩
  smul_mem' := by
    rintro c v hv σ
    obtain ⟨m, hm⟩ := hv σ
    refine ⟨c * m, ?_⟩
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, hm, ← Submodule.Quotient.mk_smul]
    congr 1
    push_cast
    ring

variable {F k}

@[simp]
theorem mem_tateEmbeddingQuotientLattice_iff {v : tateEmbeddingQuotientSpace F k} :
    v ∈ tateEmbeddingQuotientLattice F k ↔
      ∀ σ, ∃ m : ℤ, (v : (F →+* ℂ) → ℂ ⧸ realTateLine (k + 1)) σ =
        Submodule.Quotient.mk ((m : ℂ) * (2 * Real.pi * I) ^ k) :=
  Iff.rfl

/-- The identification carries the integral structure of the quotient model onto the embedding
Tate lattice. -/
theorem tateEmbeddingQuotientEquiv_mem_tateEmbeddingLattice_iff
    {v : tateEmbeddingQuotientSpace F k} :
    tateEmbeddingQuotientEquiv F k v ∈ tateEmbeddingLattice F k ↔
      v ∈ tateEmbeddingQuotientLattice F k := by
  rw [mem_tateEmbeddingLattice_iff, mem_tateEmbeddingQuotientLattice_iff]
  refine forall_congr' fun σ ↦ exists_congr fun m ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, tateEmbeddingQuotientEquiv_apply, Submodule.mk_quotientEquivOfIsCompl_apply]
  · rw [← ofReal_intCast, ← tateEmbeddingCoord_eq_iff,
      tateEmbeddingCoord_tateEmbeddingQuotientEquiv_of_eq_mk h,
      mul_div_cancel_right₀ _ (pow_ne_zero k two_pi_I_ne_zero), intCast_re]

/-- The inverse identification carries the embedding Tate lattice onto the integral structure of
the quotient model. -/
theorem tateEmbeddingQuotientEquiv_symm_mem_tateEmbeddingQuotientLattice_iff
    {w : tateEmbeddingSpace F k} :
    (tateEmbeddingQuotientEquiv F k).symm w ∈ tateEmbeddingQuotientLattice F k ↔
      w ∈ tateEmbeddingLattice F k := by
  rw [← tateEmbeddingQuotientEquiv_mem_tateEmbeddingLattice_iff, LinearEquiv.apply_symm_apply]

/-- The class of the Tate generator `(2πi)^k` at an embedding has coordinate `1` there. -/
theorem tateEmbeddingCoord_tateEmbeddingQuotientEquiv_of_eq_mk_two_pi_I_pow
    {v : tateEmbeddingQuotientSpace F k} {σ : F →+* ℂ}
    (h : (v : (F →+* ℂ) → ℂ ⧸ realTateLine (k + 1)) σ =
      Submodule.Quotient.mk ((2 * Real.pi * I) ^ k)) :
    tateEmbeddingCoord F k σ (tateEmbeddingQuotientEquiv F k v) = 1 := by
  rw [tateEmbeddingCoord_tateEmbeddingQuotientEquiv_of_eq_mk h,
    div_self (pow_ne_zero k two_pi_I_ne_zero), one_re]

end Lattice

section Restrict

variable {E L : Type*} [Field E] [Field L]

/-- Restriction of the quotient model along a ring homomorphism `f : F →+* E`: the value at a
complex embedding `τ` of `E` is the value at `τ ∘ f`. -/
def tateEmbeddingQuotientRestrict (f : F →+* E) (k : ℕ) :
    tateEmbeddingQuotientSpace F k →ₗ[ℝ] tateEmbeddingQuotientSpace E k where
  toFun v := ⟨fun τ ↦ (v : (F →+* ℂ) → ℂ ⧸ realTateLine (k + 1)) (τ.comp f), fun τ ↦ by
    simpa only [ComplexEmbedding.conjugate_comp] using v.property (τ.comp f)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (f : F →+* E) (g : E →+* L)

@[simp]
theorem tateEmbeddingQuotientRestrict_apply (v : tateEmbeddingQuotientSpace F k) (τ : E →+* ℂ) :
    (tateEmbeddingQuotientRestrict f k v : (E →+* ℂ) → ℂ ⧸ realTateLine (k + 1)) τ =
      (v : (F →+* ℂ) → ℂ ⧸ realTateLine (k + 1)) (τ.comp f) :=
  (rfl)

/-- The identification of the quotient model with the embedding Tate space intertwines the two
restrictions. -/
@[simp]
theorem tateEmbeddingQuotientEquiv_tateEmbeddingQuotientRestrict
    (v : tateEmbeddingQuotientSpace F k) :
    tateEmbeddingQuotientEquiv E k (tateEmbeddingQuotientRestrict f k v) =
      tateEmbeddingRestrict f k (tateEmbeddingQuotientEquiv F k v) := by
  ext τ
  simp [tateEmbeddingQuotientEquiv_apply]

variable (k) in
/-- Restriction of the quotient model along the identity is the identity. -/
@[simp]
theorem tateEmbeddingQuotientRestrict_id :
    tateEmbeddingQuotientRestrict (RingHom.id F) k = LinearMap.id := by
  ext v τ
  simp

@[simp]
theorem tateEmbeddingQuotientRestrict_tateEmbeddingQuotientRestrict
    (v : tateEmbeddingQuotientSpace F k) :
    tateEmbeddingQuotientRestrict g k (tateEmbeddingQuotientRestrict f k v) =
      tateEmbeddingQuotientRestrict (g.comp f) k v :=
  (rfl)

end Restrict

section Trace

variable {E : Type*} [Field E] [Algebra F E] [NumberField E]

variable (F E) in
open scoped Classical in
/-- The trace from the quotient model of a number field `E` to that of `F`: its value at a complex
embedding `σ` of `F` is the sum of the values at all complex embeddings of `E` extending `σ`. -/
def tateEmbeddingQuotientTrace (k : ℕ) :
    tateEmbeddingQuotientSpace E k →ₗ[ℝ] tateEmbeddingQuotientSpace F k where
  toFun w := ⟨fun σ ↦ ∑ τ with τ.comp (algebraMap F E) = σ,
      (w : (E →+* ℂ) → ℂ ⧸ realTateLine (k + 1)) τ, fun σ ↦ by
    simp only [ComplexEmbedding.sum_filter_comp_algebraMap_eq_conjugate,
      mem_tateEmbeddingQuotientSpace_iff.mp w.property, map_sum]⟩
  map_add' w w' := by
    ext σ
    simp [Finset.sum_add_distrib]
  map_smul' c w := by
    ext σ
    simp [Finset.smul_sum]

open scoped Classical in
@[simp]
theorem tateEmbeddingQuotientTrace_apply (w : tateEmbeddingQuotientSpace E k) (σ : F →+* ℂ) :
    (tateEmbeddingQuotientTrace F E k w : (F →+* ℂ) → ℂ ⧸ realTateLine (k + 1)) σ =
      ∑ τ with τ.comp (algebraMap F E) = σ, (w : (E →+* ℂ) → ℂ ⧸ realTateLine (k + 1)) τ :=
  (rfl)

/-- The identification of the quotient model with the embedding Tate space intertwines the two
traces. -/
@[simp]
theorem tateEmbeddingQuotientEquiv_tateEmbeddingQuotientTrace
    (w : tateEmbeddingQuotientSpace E k) :
    tateEmbeddingQuotientEquiv F k (tateEmbeddingQuotientTrace F E k w) =
      tateEmbeddingTrace F E k (tateEmbeddingQuotientEquiv E k w) := by
  classical
  ext σ
  simp [tateEmbeddingQuotientEquiv_apply]

end Trace

end TauCeti.NumberField
