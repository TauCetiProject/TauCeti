/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Abelian.Maximal
public import TauCeti.Topology.Algebra.Group.LowerCentralSeries.Quotient
import TauCeti.GroupTheory.Nilpotent.LowerCentralSeries

/-!
# The maximal nilpotent extension of class at most `n`

For an extension `Ω/K`, the **maximal nilpotent extension of class at most `n`** of `K` in `Ω` is
the compositum `K^(n)` of the finite Galois subextensions of `Ω/K` whose Galois group is nilpotent
of class at most `n`. Its Galois group again has class at most `n`, so a Galois subextension, finite
or not, lies in `K^(n)` exactly when its Galois group has class at most `n`. For `n = 1` it is the
maximal abelian extension.

When `Ω/K` is normal, the Galois correspondence identifies `K^(n)` with the term `γ_n` of the closed
lower central series of `Gal(Ω/K)`: this is the subgroup fixing `K^(n)`, and restriction induces an
isomorphism of topological groups from `Gal(Ω/K) ⧸ γ_n` to `Gal(K^(n)/K)`. For `n = 2` and `Ω` an
algebraic closure of a number field these are the two-step nilpotent Galois groups `G_K²`.

As for the maximal abelian extension, `K^(n)` is the fixed field of `γ_n` when `Ω/K` is Galois, and
in general the separable part of that fixed field, which also contains the purely inseparable
elements of `Ω`.

A group `H` has class at most `n` when `(⊤ : Subgroup H).lowerCentralSeries n = ⊥`.

## Main definitions

* `TauCeti.maximalNilpotentExtension n K Ω`: the compositum of the finite Galois subextensions of
  `Ω/K` with group of class at most `n`.
* `TauCeti.maximalNilpotentQuotientEquivMaximalNilpotentExtension`: for `Ω/K` normal, the
  isomorphism `Gal(Ω/K) ⧸ γ_n ≃ₜ* Gal(K^(n)/K)` induced by restriction.

## Main results

* `TauCeti.lowerCentralSeries_gal_eq_bot_of_algHom`: class at most `n` passes from the Galois group
  of a normal extension to that of a normal extension embedded in it.
* `TauCeti.lowerCentralSeries_gal_maximalNilpotentExtension_eq_bot`: `Gal(K^(n)/K)` has class at
  most `n`.
* `TauCeti.le_maximalNilpotentExtension_iff`: a Galois subextension lies in `K^(n)` exactly when its
  group has class at most `n`.
* `TauCeti.fixingSubgroup_maximalNilpotentExtension`: for `Ω/K` normal, the subgroup of `Gal(Ω/K)`
  fixing `K^(n)` is `γ_n`.
* `TauCeti.maximalNilpotentExtension_eq_fixedField`: for `Ω/K` Galois, `K^(n)` is the fixed field of
  `γ_n`.
* `TauCeti.maximalNilpotentExtension_one`: `K^(1)` is the maximal abelian extension.

## References

* P. Koymans and C. Pagano, *Two-step nilpotent extensions are not anabelian*, Math. Z. **306**
  (2024), art. 31, Section 1.
-/

public section

noncomputable section

open IntermediateField

namespace TauCeti

variable (n : ℕ) (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]

/-- The **maximal nilpotent extension of class at most `n`** of `K` in `Ω`: the compositum of all
finite Galois subextensions of `Ω/K` whose Galois group is nilpotent of class at most `n`. -/
def maximalNilpotentExtension : IntermediateField K Ω :=
  ⨆ L : {L : FiniteGaloisIntermediateField K Ω //
      (⊤ : Subgroup Gal(L/K)).lowerCentralSeries n = ⊥},
    (L : FiniteGaloisIntermediateField K Ω).toIntermediateField

/-- The maximal nilpotent extension of class at most `n` is the compositum of the finite Galois
subextensions with group of class at most `n`. -/
theorem maximalNilpotentExtension_def :
    maximalNilpotentExtension n K Ω =
      ⨆ L : {L : FiniteGaloisIntermediateField K Ω //
          (⊤ : Subgroup Gal(L/K)).lowerCentralSeries n = ⊥},
        (L : FiniteGaloisIntermediateField K Ω).toIntermediateField :=
  -- `(rfl)`, not `rfl`: keep the body opaque while exporting this equation across modules.
  (rfl)

/-- The maximal nilpotent extension of class at most `n` is a Galois extension of the base field. -/
instance isGalois_maximalNilpotentExtension : IsGalois K (maximalNilpotentExtension n K Ω) := by
  rw [maximalNilpotentExtension_def]
  exact ⟨⟩

variable {n K Ω}

/-- The Galois group of a normal subextension `E` of a normal extension `Ω/K` has class at most `n`
exactly when the automorphisms in `γ_n(Gal(Ω/K))` fix `E`. -/
theorem lowerCentralSeries_gal_eq_bot_iff [Normal K Ω] (E : IntermediateField K Ω) [Normal K E] :
    (⊤ : Subgroup Gal(E/K)).lowerCentralSeries n = ⊥ ↔
      closedLowerCentralSeries Gal(Ω/K) n ≤ E.fixingSubgroup := by
  rw [lowerCentralSeries_eq_bot_iff_closedLowerCentralSeries_le_ker
    (AlgEquiv.restrictNormalHom_surjective (K₁ := E) Ω), E.restrictNormalHom_ker]
  rw [E.restrictNormalHom_ker]
  exact fixingSubgroup_isClosed_of_isAlgebraic _

/-- Nilpotency of class at most `n` passes from the Galois group of an extension to that of a
normal extension embedded in it. -/
theorem lowerCentralSeries_gal_eq_bot_of_algHom {L M : Type*} [Field L] [Algebra K L]
    [Field M] [Algebra K M] [Normal K L] [Normal K M] (f : M →ₐ[K] L)
    (hL : (⊤ : Subgroup Gal(L/K)).lowerCentralSeries n = ⊥) :
    (⊤ : Subgroup Gal(M/K)).lowerCentralSeries n = ⊥ :=
  Subgroup.lowerCentralSeries_eq_bot_of_surjective f.restrictNormalHom_surjective hL

/-- The automorphisms in `γ_n(Gal(L/K))` fix the image of every normal extension of class at most
`n` embedded in `L`. -/
private theorem apply_eq_of_mem_closedLowerCentralSeries {L M : Type*} [Field L] [Algebra K L]
    [Field M] [Algebra K M] [Normal K L] [Normal K M] (f : M →ₐ[K] L)
    (hM : (⊤ : Subgroup Gal(M/K)).lowerCentralSeries n = ⊥) {σ : Gal(L/K)}
    (hσ : σ ∈ closedLowerCentralSeries Gal(L/K) n) (x : M) : σ (f x) = f x := by
  have hker : IsClosed (f.restrictNormalHom.ker : Set Gal(L/K)) := by
    rw [f.ker_restrictNormalHom]
    exact fixingSubgroup_isClosed_of_isAlgebraic _
  have h : f.restrictNormalHom σ = 1 :=
    (lowerCentralSeries_eq_bot_iff_closedLowerCentralSeries_le_ker f.restrictNormalHom_surjective
      hker).mp hM hσ
  rw [← f.restrictNormalHom_commutes, h, AlgEquiv.one_apply]

/-- An element of a Galois subextension of class at most `n` lies in a finite one. -/
private theorem exists_finiteGaloisIntermediateField_mem (L : IntermediateField K Ω) [IsGalois K L]
    (hL : (⊤ : Subgroup Gal(L/K)).lowerCentralSeries n = ⊥) {x : Ω} (hx : x ∈ L) :
    ∃ M : FiniteGaloisIntermediateField K Ω,
      (⊤ : Subgroup Gal(M/K)).lowerCentralSeries n = ⊥ ∧ x ∈ M.toIntermediateField := by
  let M := FiniteGaloisIntermediateField.adjoin K {(⟨x, hx⟩ : L)}
  let e : M ≃ₐ[K] IntermediateField.lift M.toIntermediateField :=
    liftAlgEquiv M.toIntermediateField
  have : IsGalois K (IntermediateField.lift M.toIntermediateField) := .of_algEquiv e
  have : FiniteDimensional K (IntermediateField.lift M.toIntermediateField) :=
    e.toLinearEquiv.finiteDimensional
  exact ⟨.mk (IntermediateField.lift M.toIntermediateField),
    lowerCentralSeries_gal_eq_bot_of_algHom (M.toIntermediateField.val.comp e.symm.toAlgHom) hL,
    (mem_lift (⟨x, hx⟩ : L)).mpr (FiniteGaloisIntermediateField.subset_adjoin K _ rfl)⟩

/-- **A Galois subextension with group of class at most `n`, finite or not, lies in the maximal
nilpotent extension of class at most `n`.** -/
theorem _root_.IntermediateField.le_maximalNilpotentExtension (L : IntermediateField K Ω)
    [IsGalois K L] (hL : (⊤ : Subgroup Gal(L/K)).lowerCentralSeries n = ⊥) :
    L ≤ maximalNilpotentExtension n K Ω := fun x hx ↦ by
  obtain ⟨M, hM, hxM⟩ := exists_finiteGaloisIntermediateField_mem L hL hx
  rw [maximalNilpotentExtension_def]
  exact le_iSup (fun L : {L : FiniteGaloisIntermediateField K Ω //
    (⊤ : Subgroup Gal(L/K)).lowerCentralSeries n = ⊥} ↦
      (L : FiniteGaloisIntermediateField K Ω).toIntermediateField) ⟨M, hM⟩ hxM

variable (n K Ω) in
/-- **The Galois group of the maximal nilpotent extension of class at most `n` has class at most
`n`.** -/
theorem lowerCentralSeries_gal_maximalNilpotentExtension_eq_bot :
    (⊤ : Subgroup Gal(maximalNilpotentExtension n K Ω/K)).lowerCentralSeries n = ⊥ := by
  set M := maximalNilpotentExtension n K Ω
  have : T2Space Gal(M/K) := krullTopology_t2
  -- It suffices that every `σ` in `γ_n(Gal(M/K))` fixes each of the fields generating `M`.
  rw [← closedLowerCentralSeries_eq_bot_iff, eq_bot_iff]
  suffices h : M ≤ IntermediateField.lift (fixedField (closedLowerCentralSeries Gal(M/K) n)) from
    fun σ hσ ↦ AlgEquiv.ext fun x ↦
      (mem_fixedField_iff _ _).mp ((mem_lift x).mp (h x.property)) σ hσ
  refine (maximalNilpotentExtension_def n K Ω).trans_le (iSup_le fun ⟨L, hL⟩ x hx ↦ ?_)
  have hLM : L.toIntermediateField ≤ M := L.toIntermediateField.le_maximalNilpotentExtension hL
  exact (mem_lift (⟨x, hLM hx⟩ : M)).mpr ((mem_fixedField_iff _ _).mpr fun σ hσ ↦
    apply_eq_of_mem_closedLowerCentralSeries (inclusion hLM) hL hσ ⟨x, hx⟩)

/-- **A Galois subextension lies in the maximal nilpotent extension of class at most `n` exactly
when its Galois group has class at most `n`.** -/
theorem le_maximalNilpotentExtension_iff {L : IntermediateField K Ω} [IsGalois K L] :
    L ≤ maximalNilpotentExtension n K Ω ↔ (⊤ : Subgroup Gal(L/K)).lowerCentralSeries n = ⊥ :=
  ⟨fun h ↦ lowerCentralSeries_gal_eq_bot_of_algHom (inclusion h)
    (lowerCentralSeries_gal_maximalNilpotentExtension_eq_bot n K Ω),
    L.le_maximalNilpotentExtension⟩

/-- An element lies in the maximal nilpotent extension of class at most `n` exactly when it lies in
a finite Galois subextension with group of class at most `n`. -/
theorem mem_maximalNilpotentExtension_iff {x : Ω} :
    x ∈ maximalNilpotentExtension n K Ω ↔ ∃ L : FiniteGaloisIntermediateField K Ω,
      (⊤ : Subgroup Gal(L/K)).lowerCentralSeries n = ⊥ ∧ x ∈ L.toIntermediateField :=
  ⟨exists_finiteGaloisIntermediateField_mem _
    (lowerCentralSeries_gal_maximalNilpotentExtension_eq_bot n K Ω),
    fun ⟨L, hL, hx⟩ ↦ L.toIntermediateField.le_maximalNilpotentExtension hL hx⟩

variable (K Ω) in
/-- The maximal nilpotent extension of class at most `1` is the maximal abelian extension. -/
theorem maximalNilpotentExtension_one :
    maximalNilpotentExtension 1 K Ω = maximalAbelianExtension K Ω := by
  have h := lowerCentralSeries_gal_maximalNilpotentExtension_eq_bot 1 K Ω
  rw [Subgroup.lowerCentralSeries_one_eq_bot_iff] at h
  have : IsAbelianGalois K (maximalNilpotentExtension 1 K Ω) := { is_comm := h.is_comm }
  exact le_antisymm (le_maximalAbelianExtension _)
    (le_maximalNilpotentExtension _ (Subgroup.lowerCentralSeries_one_eq_bot_iff.mpr inferInstance))

/-! ### The Galois correspondence -/

section Normal

variable [Normal K Ω]

variable (n K Ω) in
/-- **The maximal nilpotent extension of class at most `n` is the separable part of the fixed field
of `γ_n`**, for `Ω/K` normal. -/
theorem maximalNilpotentExtension_eq_fixedField_inf_separableClosure :
    maximalNilpotentExtension n K Ω =
      fixedField (closedLowerCentralSeries Gal(Ω/K) n) ⊓ separableClosure K Ω := by
  set M := fixedField (closedLowerCentralSeries Gal(Ω/K) n) ⊓ separableClosure K Ω
  refine le_antisymm (le_inf ?_ (le_separableClosure K Ω _)) ?_
  · exact (le_fixedField_iff_le_fixingSubgroup _ _).mpr ((lowerCentralSeries_gal_eq_bot_iff _).mp
      (lowerCentralSeries_gal_maximalNilpotentExtension_eq_bot n K Ω))
  · have : Algebra.IsSeparable K M := (le_separableClosure_iff K Ω M).mp inf_le_right
    have : Normal K M := normal_inf (F := K) (K := Ω) _ _
    have : IsGalois K M := ⟨⟩
    refine M.le_maximalNilpotentExtension ((lowerCentralSeries_gal_eq_bot_iff M).mpr ?_)
    exact (le_fixedField_iff_le_fixingSubgroup _ _).mp inf_le_left

variable (n K Ω) in
/-- **The maximal nilpotent extension of class at most `n` corresponds to `γ_n`**: for `Ω/K` normal,
the subgroup of `Gal(Ω/K)` fixing it is the `n`-th term of the closed lower central series. -/
theorem fixingSubgroup_maximalNilpotentExtension :
    (maximalNilpotentExtension n K Ω).fixingSubgroup = closedLowerCentralSeries Gal(Ω/K) n := by
  rw [maximalNilpotentExtension_eq_fixedField_inf_separableClosure,
    fixingSubgroup_inf_separableClosure,
    fixingSubgroup_fixedField (isClosed_closedLowerCentralSeries n)]

variable (n K Ω) in
/-- **The Galois group of the maximal nilpotent extension of class at most `n` is the maximal
quotient of class at most `n`**: for `Ω/K` normal, restriction induces an isomorphism of topological
groups `Gal(Ω/K) ⧸ γ_n ≃ₜ* Gal(K^(n)/K)`. -/
def maximalNilpotentQuotientEquivMaximalNilpotentExtension :
    maximalNilpotentQuotient n Gal(Ω/K) ≃ₜ* Gal(maximalNilpotentExtension n K Ω/K) :=
  ((ContinuousMulEquiv.refl Gal(Ω/K)).quotientCongr _ _ (by
      rw [fixingSubgroup_maximalNilpotentExtension]
      exact Subgroup.map_id _)).trans
    (quotientFixingSubgroupEquiv K Ω (maximalNilpotentExtension n K Ω))

/-- The isomorphism `Gal(Ω/K) ⧸ γ_n ≃ₜ* Gal(K^(n)/K)` sends the class of `σ` to its restriction. -/
@[simp]
theorem _root_.AlgEquiv.maximalNilpotentQuotientEquivMaximalNilpotentExtension_mk (σ : Gal(Ω/K)) :
    maximalNilpotentQuotientEquivMaximalNilpotentExtension n K Ω
        (σ : maximalNilpotentQuotient n Gal(Ω/K)) =
      AlgEquiv.restrictNormalHom (maximalNilpotentExtension n K Ω) σ := by
  rw [maximalNilpotentQuotientEquivMaximalNilpotentExtension, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.quotientCongr_mk, ContinuousMulEquiv.refl_apply,
    quotientFixingSubgroupEquiv_mk]

/-- The inverse isomorphism `Gal(K^(n)/K) ≃ₜ* Gal(Ω/K) ⧸ γ_n` sends the restriction of `σ` to the
class of `σ`; with `AlgEquiv.restrictNormalHom_surjective` this computes it on every element. -/
@[simp]
theorem
    _root_.AlgEquiv.maximalNilpotentQuotientEquivMaximalNilpotentExtension_symm_restrictNormalHom
    (σ : Gal(Ω/K)) :
    (maximalNilpotentQuotientEquivMaximalNilpotentExtension n K Ω).symm
        (AlgEquiv.restrictNormalHom (maximalNilpotentExtension n K Ω) σ) =
      (σ : maximalNilpotentQuotient n Gal(Ω/K)) := by
  rw [ContinuousMulEquiv.symm_apply_eq,
    AlgEquiv.maximalNilpotentQuotientEquivMaximalNilpotentExtension_mk]

end Normal

variable (n K Ω) in
/-- **The maximal nilpotent extension of class at most `n` is the fixed field of `γ_n`**, for `Ω/K`
Galois. -/
theorem maximalNilpotentExtension_eq_fixedField [IsGalois K Ω] :
    maximalNilpotentExtension n K Ω = fixedField (closedLowerCentralSeries Gal(Ω/K) n) := by
  rw [maximalNilpotentExtension_eq_fixedField_inf_separableClosure,
    (separableClosure.eq_top_iff K Ω).mpr inferInstance, inf_top_eq]

end TauCeti
