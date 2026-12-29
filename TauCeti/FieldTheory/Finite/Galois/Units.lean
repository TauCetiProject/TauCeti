/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.FieldTheory.Galois.FixedField

/-!
# The Galois group of a finite field acting on its units

Let `L` be a finite extension of a finite field `k`. The Galois group `Gal(L/k)` acts on `Lˣ`.

* A unit fixed by a subgroup `H` of `Gal(L/k)` is a product `∏ σ ∈ H, σ v`, because the norm of
  the extension `L / L^H` of finite fields is onto.
* A unit whose orbit has `[L : k]` elements generates `L` over `k`.

## Main results

* `TauCeti.FiniteField.exists_prod_smul_eq_of_forall_smul_eq`: a unit fixed by `H` is a norm
  from `H`.
* `TauCeti.FiniteField.natDegree_minpoly_eq_finrank_of_le_index_stabilizer`: if the stabilizer of
  `u` has index at least `[L : k]`, then the minimal polynomial of `u` has degree `[L : k]`.
-/

public section

open Module MulAction

namespace TauCeti.FiniteField

variable {k L : Type*} [Field k] [Field L] [Finite L] [Algebra k L]

/-- An element of `Lˣ` fixed by a subgroup `H` of the Galois group of the extension `L / k` of
finite fields is a norm from `H`, since the norm of the extension `L / L^H` of finite fields is
onto. -/
theorem exists_prod_smul_eq_of_forall_smul_eq {H : Subgroup Gal(L/k)} [Fintype H] {u : Lˣ}
    (hu : ∀ σ ∈ H, σ • u = u) : ∃ v : Lˣ, ∏ σ : H, (σ : Gal(L/k)) • v = u := by
  let E := IntermediateField.fixedField H
  have hu_mem : (u : L) ∈ E := (IntermediateField.mem_fixedField_iff H _).2 fun σ hσ ↦ by
    simpa only [AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass] using
      congrArg Units.val (hu σ hσ)
  let u' : E := ⟨u, hu_mem⟩
  have hu' : u' ≠ 0 := fun h ↦ u.ne_zero (congrArg Subtype.val h)
  obtain ⟨v, hv⟩ := FiniteField.unitsMap_norm_surjective E L (Units.mk0 u' hu')
  refine ⟨v, Units.ext ?_⟩
  have h₁ : algebraMap E L (Algebra.norm E (v : L)) = u := by
    have h := congrArg Units.val hv
    rw [Units.coe_map, Units.val_mk0] at h
    rw [h, IntermediateField.algebraMap_apply]
  rw [Algebra.norm_eq_prod_automorphisms] at h₁
  rw [← h₁, Units.coe_prod]
  refine Fintype.prod_equiv (IntermediateField.subgroupEquivAlgEquiv H).toEquiv
    (fun σ : H ↦ (((σ : Gal(L/k)) • v : Lˣ) : L)) (fun σ : Gal(L/E) ↦ σ (v : L)) fun σ ↦ ?_
  rw [AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass, MulEquiv.toEquiv_eq_coe,
    MulEquiv.coe_toEquiv, IntermediateField.coe_subgroupEquivAlgEquiv_apply]

/-- An element of `Lˣ` with at least `[L : k]` Galois conjugates generates the extension `L / k`
of finite fields: its minimal polynomial has degree `[L : k]`. -/
theorem natDegree_minpoly_eq_finrank_of_le_index_stabilizer {u : Lˣ}
    (hu : finrank k L ≤ (stabilizer Gal(L/k) u).index) :
    (minpoly k (u : L)).natDegree = finrank k L := by
  have h_card := (stabilizer Gal(L/k) u).card_mul_index
  rw [IsGalois.card_aut_eq_finrank] at h_card
  have h_pos : 0 < finrank k L := finrank_pos
  have h_stab : stabilizer Gal(L/k) u = ⊥ := by
    refine Subgroup.eq_bot_of_card_le _ ?_
    by_contra! h
    nlinarith
  have h_stab' : stabilizer Gal(L/k) (u : L) = ⊥ := by
    rw [← h_stab]
    ext σ
    rw [mem_stabilizer_iff, mem_stabilizer_iff, Units.ext_iff, AlgEquiv.smul_units_def,
      Units.coe_map, MonoidHom.coe_ofClass, AlgEquiv.smul_def]
  have h_top : IntermediateField.adjoin k {(u : L)} = ⊤ := by
    rw [← IntermediateField.fixedField_stabilizer_eq_adjoin_simple, h_stab',
      IntermediateField.fixedField_bot]
  rw [← IntermediateField.adjoin.finrank (.of_finite k _), h_top, IntermediateField.finrank_top']

end TauCeti.FiniteField
