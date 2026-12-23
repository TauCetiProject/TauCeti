/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.Field
public import TauCeti.NumberTheory.NumberField.Cyclotomic.InfinitePlace.Basic
public import TauCeti.NumberTheory.NumberField.CMType.Basic

import TauCeti.Data.ZMod.Pow
import TauCeti.NumberTheory.Cyclotomic.TightFrame.Basic

/-!
# Cyclotomic labels of the places of the prime-sum host

The fixed complex inclusion of the host labels its infinite places by the units modulo
the tower level. A label also determines the representative embedding that extends the
fixed inclusion of the imaginary quadratic base. Thus a subset of the labels can specify
infinite places and their embeddings without an extra choice of basepoint. Every complex
embedding of the host carries a CM sign `hostEmbeddingSign` (`1` when it agrees with the fixed
inclusion on `P.baseRoot`, and `-1` otherwise), which determines both its value on `P.hostRoot s`
and whether it equals `P.hostEmbedding s u` or its complex conjugate.
The embeddings of CM sign `1` form the CM type `hostCMType`, whose member above each place is
the embedding of the place label (`embedding_hostCMType`), so its members are indexed by the
labels (`hostCMTypeEquiv`). For every primitive `q₁`-th root of unity `z` of the host, the powers
`z ^ k`, `k < q₁`, form a tight frame of bound `q₁` for the embeddings of this CM type
(`sum_embedding_pow_mul_conj_of_isPrimitiveRoot`, and `sum_embedding_hostRoot_pow_mul_conj` for
`z = ζ`).

The normalization follows `New.Parameters.placeMulEquiv` in
`New/Reduction/Data/FieldsAndPlaces.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
at `72fead1`, including the composition convention for the representative embeddings. We use
`NumberField.InfinitePlace.equivUnitsZMod` to label the places relative to the inclusion.
The identification of the chosen embeddings of `hostCMType` and the equivalence
`hostCMTypeEquiv` with the labels follow the approach of TauCetiProject/TauCeti#48932 by
sqrt-of-2. The tight frame of the powers of a primitive root is adapted from
`New.Parameters.isTightFrame_zeta_pow` in `src/New/Derivatives/Vacuum/TightFrames.lean` of
https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0,
descended from lsernau/grh-lean).
-/

public noncomputable section

open IsCyclotomicExtension NumberField
open scoped BigOperators

namespace TauCeti.OneSidedBound.Parameters

variable (P : Parameters) (s : ℕ)

/-- The infinite places of the host, labeled relative to the fixed inclusion into `ℂ`. -/
def hostPlaceEquiv : InfinitePlace (P.hostField s) ≃ (ZMod (P.q₁ s))ˣ :=
  (InfinitePlace.mk (P.hostField s).val.toRingHom).equivUnitsZMod
    (InfinitePlace.isUnramified_iff.mpr (.inr (IsTotallyComplex.isComplex _)))
    (P.irreducible_cyclotomic_baseField s)

/-- The left Galois action on host places multiplies the label by the inverse cyclotomic unit. -/
@[simp] theorem hostPlaceEquiv_smul (σ : Gal(P.hostField s/P.baseField))
    (w : InfinitePlace (P.hostField s)) :
    P.hostPlaceEquiv s (σ • w) = P.hostPlaceEquiv s w *
      (autEquivPow (P.hostField s) (P.irreducible_cyclotomic_baseField s) σ)⁻¹ := by
  rw [hostPlaceEquiv, InfinitePlace.equivUnitsZMod_smul]

/-- The complex embedding for a cyclotomic place label, extending the inclusion of the
quadratic base. -/
def hostEmbedding (u : (ZMod (P.q₁ s))ˣ) : P.hostField s →ₐ[P.baseField] ℂ :=
  (P.hostField s).val.comp
    ((autEquivPow (P.hostField s) (P.irreducible_cyclotomic_baseField s)).symm u).toAlgHom

/-- The embedding for a label is the fixed inclusion after the automorphism with that label. -/
theorem hostEmbedding_apply (u : (ZMod (P.q₁ s))ˣ) (x : P.hostField s) :
    P.hostEmbedding s u x =
      ((autEquivPow (P.hostField s) (P.irreducible_cyclotomic_baseField s)).symm u x : ℂ) :=
  (rfl)

/-- The representative embedding of a Galois translate is the original representative
precomposed with the inverse automorphism. -/
theorem hostEmbedding_hostPlaceEquiv_smul (σ : Gal(P.hostField s/P.baseField))
    (w : InfinitePlace (P.hostField s)) :
    P.hostEmbedding s (P.hostPlaceEquiv s (σ • w)) =
      (P.hostEmbedding s (P.hostPlaceEquiv s w)).comp σ.symm.toAlgHom := by
  apply AlgHom.ext
  intro x
  simp only [hostPlaceEquiv_smul, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    hostEmbedding, IntermediateField.coe_val, map_mul, map_inv, MulEquiv.symm_apply_apply,
    AlgEquiv.mul_apply, AlgEquiv.aut_inv]

/-- The labels parametrize all complex embeddings over the fixed quadratic base. -/
theorem hostEmbedding_bijective : Function.Bijective (P.hostEmbedding s) :=
  ((autEquivPow (P.hostField s) (P.irreducible_cyclotomic_baseField s)).symm.toEquiv.trans
    (Normal.algHomEquivAut P.baseField ℂ (P.hostField s)).symm).bijective

/-- The embedding for a label induces precisely the infinite place assigned to that label. -/
@[simp] theorem mk_hostEmbedding (u : (ZMod (P.q₁ s))ˣ) :
    InfinitePlace.mk (P.hostEmbedding s u) = (P.hostPlaceEquiv s).symm u := by
  rw [hostPlaceEquiv, InfinitePlace.equivUnitsZMod_symm_apply_mk, hostEmbedding]
  -- both sides are the place of the inclusion after the same automorphism
  rfl

/-- The reference inclusion is the embedding for the unit label `1`. -/
@[simp] theorem hostEmbedding_one : P.hostEmbedding s 1 = (P.hostField s).val := by
  apply AlgHom.ext
  intro x
  simp [hostEmbedding]

/-- The embedding for a label raises the image of the cyclotomic generator to that power. -/
@[simp] theorem hostEmbedding_hostRoot (u : (ZMod (P.q₁ s))ˣ) :
    P.hostEmbedding s u (P.hostRoot s) = (P.hostRoot s : ℂ) ^ (u : ZMod (P.q₁ s)).val := by
  simp only [hostEmbedding, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    autEquivPow_apply_of_pow_eq_one _ (P.irreducible_cyclotomic_baseField s) _
      (P.isPrimitiveRoot_hostRoot s).pow_eq_one, MulEquiv.apply_symm_apply, map_pow]
  -- the inclusion of the intermediate field into `ℂ` is the coercion
  rfl

/-- The sum over the chosen complex place representatives is the relative trace to the
quadratic base, evaluated in its fixed complex embedding. -/
theorem sum_hostEmbedding_eq_trace (x : P.hostField s) :
    ∑ τ : (ZMod (P.q₁ s))ˣ, P.hostEmbedding s τ x =
      algebraMap P.baseField ℂ (Algebra.trace P.baseField (P.hostField s) x) := by
  classical
  rw [IsScalarTower.algebraMap_apply P.baseField (P.hostField s) ℂ,
    trace_eq_sum_automorphisms, map_sum]
  refine Fintype.sum_equiv
    (autEquivPow (P.hostField s) (P.irreducible_cyclotomic_baseField s)).symm.toEquiv _ _
    fun _ ↦ ?_
  simp only [hostEmbedding, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, IntermediateField.coe_val,
    IntermediateField.algebraMap_apply]

/-- The CM sign of a complex embedding `σ : P.hostField s →+* ℂ`: `1` if `σ` agrees with the fixed
complex inclusion on `P.baseRoot`, and `-1` otherwise. -/
def hostEmbeddingSign (σ : P.hostField s →+* ℂ) : ℤˣ :=
  if σ (algebraMap P.baseField (P.hostField s) P.baseRoot) = (P.baseRoot : ℂ) then 1 else -1

/-- Definitional unfolding of `hostEmbeddingSign`. -/
theorem hostEmbeddingSign_def (σ : P.hostField s →+* ℂ) :
    P.hostEmbeddingSign s σ =
      if σ (algebraMap P.baseField (P.hostField s) P.baseRoot) = (P.baseRoot : ℂ) then 1
      else -1 := by
  simp [hostEmbeddingSign]

/-- A complex embedding has CM sign `1` iff it agrees with the fixed inclusion on `P.baseRoot`. -/
theorem hostEmbeddingSign_eq_one_iff (σ : P.hostField s →+* ℂ) :
    P.hostEmbeddingSign s σ = 1 ↔
      σ (algebraMap P.baseField (P.hostField s) P.baseRoot) = (P.baseRoot : ℂ) := by
  rw [hostEmbeddingSign_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h1 ↦ absurd h1 (by decide), fun h' ↦ absurd h' h⟩

/-- Every complex embedding of `P.hostField s` scales `P.baseRoot` by its CM sign. -/
theorem apply_baseRoot_eq_hostEmbeddingSign_mul (σ : P.hostField s →+* ℂ) :
    σ (algebraMap P.baseField (P.hostField s) P.baseRoot) =
      ((P.hostEmbeddingSign s σ : ℤ) : ℂ) * (P.baseRoot : ℂ) := by
  have hsq : σ (algebraMap P.baseField (P.hostField s) P.baseRoot) ^ 2 = (P.baseRoot : ℂ) ^ 2 := by
    rw [← map_pow, ← map_pow, P.baseRoot_sq, P.coe_baseRoot_sq]
    simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · simp only [hostEmbeddingSign_def, h, ite_true, Units.val_one, Int.cast_one, one_mul]
  · have hne : σ (algebraMap P.baseField (P.hostField s) P.baseRoot) ≠ (P.baseRoot : ℂ) := by
      rw [h]
      intro heq
      exact P.coe_baseRoot_ne_zero (neg_eq_self.mp heq)
    simp only [hostEmbeddingSign_def, hne, ite_false]
    simp [h]

/-- A complex embedding scaling `P.baseRoot` by `ε : ℤˣ` has CM sign `ε`. -/
theorem hostEmbeddingSign_eq_of_apply_baseRoot (σ : P.hostField s →+* ℂ) {ε : ℤˣ}
    (h : σ (algebraMap P.baseField (P.hostField s) P.baseRoot) =
      ((ε : ℤ) : ℂ) * (P.baseRoot : ℂ)) :
    P.hostEmbeddingSign s σ = ε :=
  Units.ext (Int.cast_injective
    (mul_right_cancel₀ P.coe_baseRoot_ne_zero
      ((P.apply_baseRoot_eq_hostEmbeddingSign_mul s σ).symm.trans h)))

/-- A complex embedding has CM sign `-1` iff it negates `P.baseRoot`. -/
theorem hostEmbeddingSign_eq_neg_one_iff (σ : P.hostField s →+* ℂ) :
    P.hostEmbeddingSign s σ = -1 ↔
      σ (algebraMap P.baseField (P.hostField s) P.baseRoot) = -(P.baseRoot : ℂ) := by
  constructor
  · intro h
    rw [P.apply_baseRoot_eq_hostEmbeddingSign_mul s σ, h]
    simp
  · intro h
    exact P.hostEmbeddingSign_eq_of_apply_baseRoot s σ (by simpa using h)

/-- The reference embeddings `P.hostEmbedding s u` all have CM sign `1`. -/
@[simp] theorem hostEmbeddingSign_hostEmbedding (u : (ZMod (P.q₁ s))ˣ) :
    P.hostEmbeddingSign s (P.hostEmbedding s u) = 1 :=
  (P.hostEmbeddingSign_eq_one_iff s _).mpr ((P.hostEmbedding s u).commutes P.baseRoot)

/-- Complex conjugation negates the CM sign of a complex embedding. -/
@[simp] theorem hostEmbeddingSign_conjugate (σ : P.hostField s →+* ℂ) :
    P.hostEmbeddingSign s (ComplexEmbedding.conjugate σ) = -P.hostEmbeddingSign s σ := by
  have h1 := congrArg (starRingEnd ℂ) (P.apply_baseRoot_eq_hostEmbeddingSign_mul s σ)
  rw [map_mul, map_intCast, P.conj_baseRoot] at h1
  exact P.hostEmbeddingSign_eq_of_apply_baseRoot s (ComplexEmbedding.conjugate σ)
    (by simpa [ComplexEmbedding.conjugate_coe_eq, mul_neg, neg_mul] using h1)

/-- Distinct CM signs are negatives of each other, so their product is `-1`. -/
theorem hostEmbeddingSign_mul_eq_neg_one_of_ne {σ σ' : P.hostField s →+* ℂ}
    (hne : P.hostEmbeddingSign s σ ≠ P.hostEmbeddingSign s σ') :
    P.hostEmbeddingSign s σ * P.hostEmbeddingSign s σ' = -1 := by
  rw [Int.units_ne_iff_eq_neg.mp hne, neg_mul, Int.units_mul_self]

/-- Two complex embeddings with distinct CM signs send `P.baseRoot` to negatives of each other. -/
theorem apply_baseRoot_eq_neg_of_hostEmbeddingSign_ne {σ σ' : P.hostField s →+* ℂ}
    (hne : P.hostEmbeddingSign s σ ≠ P.hostEmbeddingSign s σ') :
    σ (algebraMap P.baseField (P.hostField s) P.baseRoot) =
      -σ' (algebraMap P.baseField (P.hostField s) P.baseRoot) := by
  rw [P.apply_baseRoot_eq_hostEmbeddingSign_mul s σ,
    P.apply_baseRoot_eq_hostEmbeddingSign_mul s σ',
    Int.units_ne_iff_eq_neg.mp hne, Units.val_neg, Int.cast_neg, neg_mul]

/-- A complex embedding `σ` of `P.hostField s` with CM sign `1` equals `P.hostEmbedding s u` for
its place label `u = P.hostPlaceEquiv s (InfinitePlace.mk σ)`. -/
theorem eq_hostEmbedding_of_hostEmbeddingSign_eq_one (σ : P.hostField s →+* ℂ)
    (hσ : P.hostEmbeddingSign s σ = 1) :
    σ = (P.hostEmbedding s (P.hostPlaceEquiv s (InfinitePlace.mk σ))) := by
  let u := P.hostPlaceEquiv s (InfinitePlace.mk σ)
  have hmk : InfinitePlace.mk σ = InfinitePlace.mk (P.hostEmbedding s u) := by
    rw [P.mk_hostEmbedding s u, Equiv.symm_apply_apply]
  rcases InfinitePlace.mk_eq_iff.mp hmk with h | h
  · exact h
  · exfalso
    have hsign := congrArg (P.hostEmbeddingSign s) h
    rw [P.hostEmbeddingSign_conjugate, P.hostEmbeddingSign_hostEmbedding, hσ] at hsign
    exact (by decide : (1 : ℤˣ) ≠ -1) hsign.symm

/-- A complex embedding `σ` of `P.hostField s` with CM sign `-1` equals the complex conjugate of
`P.hostEmbedding s u` for its place label `u = P.hostPlaceEquiv s (InfinitePlace.mk σ)`. -/
theorem eq_conjugate_hostEmbedding_of_hostEmbeddingSign_eq_neg_one (σ : P.hostField s →+* ℂ)
    (hσ : P.hostEmbeddingSign s σ = -1) :
    σ = ComplexEmbedding.conjugate
      (P.hostEmbedding s (P.hostPlaceEquiv s (InfinitePlace.mk σ))) := by
  have hconj : P.hostEmbeddingSign s (ComplexEmbedding.conjugate σ) = 1 := by simp [hσ]
  have h := P.eq_hostEmbedding_of_hostEmbeddingSign_eq_one s (ComplexEmbedding.conjugate σ) hconj
  rw [InfinitePlace.mk_conjugate_eq] at h
  ext x
  have hx := congrArg (fun f : P.hostField s →+* ℂ ↦ starRingEnd ℂ (f x)) h
  simpa [ComplexEmbedding.conjugate_coe_eq] using hx

/-- Evaluating a complex embedding `σ : P.hostField s →+* ℂ` on `P.hostRoot s` raises
`(P.hostRoot s : ℂ)` to the power `ε(σ) · u(σ)` in `ZMod (P.q₁ s)`, where `ε(σ)` is the CM sign
and `u(σ)` is the place label of `σ`. -/
theorem apply_hostRoot_eq_pow (σ : P.hostField s →+* ℂ) :
    σ (P.hostRoot s) =
      (P.hostRoot s : ℂ) ^
        (((P.hostEmbeddingSign s σ : ℤ) : ZMod (P.q₁ s)) *
          (P.hostPlaceEquiv s (InfinitePlace.mk σ) : ZMod (P.q₁ s))).val := by
  let u := P.hostPlaceEquiv s (InfinitePlace.mk σ)
  rcases Int.units_eq_one_or (P.hostEmbeddingSign s σ) with hε | hε
  · have hσ := P.eq_hostEmbedding_of_hostEmbeddingSign_eq_one s σ hε
    rw [hε]
    conv_lhs => rw [hσ]
    simp
  · have hσ := P.eq_conjugate_hostEmbedding_of_hostEmbeddingSign_eq_neg_one s σ hε
    have heval : σ (P.hostRoot s) = ((P.hostRoot s : ℂ) ^ (u : ZMod (P.q₁ s)).val)⁻¹ := by
      conv_lhs => rw [hσ]
      simp only [ComplexEmbedding.conjugate_coe_eq, AlgHom.coe_toRingHom,
        P.hostEmbedding_hostRoot, map_pow, P.conj_hostRoot s, inv_pow, u]
    rw [heval, hε]
    simpa [Units.val_neg, Units.val_one, u] using
      (TauCeti.pow_val_neg (P.isPrimitiveRoot_coe_hostRoot s).pow_eq_one
        (u : ZMod (P.q₁ s))).symm

/-! ### The CM type of the host -/

/-- The CM type of the host: the complex embeddings of CM sign `1`, that is, the embeddings that
agree with the fixed inclusion on `P.baseRoot`. -/
def hostCMType : CMType (P.hostField s) where
  carrier := {σ | P.hostEmbeddingSign s σ = 1}
  star_mem_iff' σ := by
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← ComplexEmbedding.conjugate,
      hostEmbeddingSign_conjugate]
    rcases Int.units_eq_one_or (P.hostEmbeddingSign s σ) with h | h <;> simp [h]

/-- An embedding lies in the host CM type iff its CM sign is `1`. -/
@[simp] theorem mem_hostCMType {σ : P.hostField s →+* ℂ} :
    σ ∈ P.hostCMType s ↔ P.hostEmbeddingSign s σ = 1 :=
  Iff.rfl

/-- An embedding lies in the host CM type iff it extends the fixed inclusion of the base. -/
theorem mem_hostCMType_iff_comp_algebraMap {σ : P.hostField s →+* ℂ} :
    σ ∈ P.hostCMType s ↔
      σ.comp (algebraMap P.baseField (P.hostField s)) = algebraMap P.baseField ℂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [P.eq_hostEmbedding_of_hostEmbeddingSign_eq_one s σ h]
    exact RingHom.ext (P.hostEmbedding s _).commutes
  · have hb := RingHom.congr_fun h P.baseRoot
    rw [RingHom.comp_apply, IntermediateField.algebraMap_apply] at hb
    exact (P.hostEmbeddingSign_eq_one_iff s σ).mpr hb

/-- Above each infinite place, the host CM type chooses the embedding of its label. -/
@[simp] theorem embedding_hostCMType (w : InfinitePlace (P.hostField s)) :
    (P.hostCMType s).embedding w = P.hostEmbedding s (P.hostPlaceEquiv s w) :=
  (P.hostCMType s).embedding_eq_iff.mpr ⟨by simp, by simp⟩

open Classical ComplexConjugate in
/-- The powers `z ^ k`, `k < q₁`, of any primitive `q₁`-th root of unity `z` of the host form a
tight frame for the embeddings of the host CM type: their Gram sums are `q₁` on the diagonal and
`0` off it. -/
theorem sum_embedding_pow_mul_conj_of_isPrimitiveRoot
    {z : P.hostField s} (hz : IsPrimitiveRoot z (P.q₁ s)) (w₁ w₂ : InfinitePlace (P.hostField s)) :
    ∑ k : Fin (P.q₁ s), (P.hostCMType s).embedding w₁ (z ^ (k : ℕ)) *
        conj ((P.hostCMType s).embedding w₂ (z ^ (k : ℕ))) =
      if w₁ = w₂ then (P.q₁ s : ℂ) else 0 := by
  have h := (hz.powerBasis P.baseField).sum_conj_mul_apply_gen_pow
    (by rw [IsPrimitiveRoot.powerBasis_gen]; exact hz.pow_eq_one)
    (P.hostEmbedding s (P.hostPlaceEquiv s w₂)) (P.hostEmbedding s (P.hostPlaceEquiv s w₁))
  simp only [IsPrimitiveRoot.powerBasis_gen, (P.hostEmbedding_bijective s).injective.eq_iff,
    (P.hostPlaceEquiv s).injective.eq_iff] at h
  simp only [embedding_hostCMType, RingHom.coe_coe]
  rw [eq_comm (a := w₁), ← h]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

open Classical ComplexConjugate in
/-- The powers `ζ ^ k`, `k < q₁`, of the root of unity of the host form a tight frame for the
embeddings of the host CM type. -/
theorem sum_embedding_hostRoot_pow_mul_conj (w₁ w₂ : InfinitePlace (P.hostField s)) :
    ∑ k : Fin (P.q₁ s), (P.hostCMType s).embedding w₁ (P.hostRoot s ^ (k : ℕ)) *
        conj ((P.hostCMType s).embedding w₂ (P.hostRoot s ^ (k : ℕ))) =
      if w₁ = w₂ then (P.q₁ s : ℂ) else 0 :=
  P.sum_embedding_pow_mul_conj_of_isPrimitiveRoot s (P.isPrimitiveRoot_hostRoot s) w₁ w₂

/-- The members of the host CM type, indexed by the labels of the places they induce. -/
def hostCMTypeEquiv : P.hostCMType s ≃ (ZMod (P.q₁ s))ˣ :=
  (P.hostCMType s).equivInfinitePlace.trans (P.hostPlaceEquiv s)

/-- The label of a member of the host CM type is the label of its place. -/
@[simp] theorem hostCMTypeEquiv_apply (σ : P.hostCMType s) :
    P.hostCMTypeEquiv s σ = P.hostPlaceEquiv s (InfinitePlace.mk σ.val) := by
  simp [hostCMTypeEquiv]

/-- The member of the host CM type with a given label is the embedding of that label. -/
@[simp] theorem coe_hostCMTypeEquiv_symm_apply (u : (ZMod (P.q₁ s))ˣ) :
    ((P.hostCMTypeEquiv s).symm u).val = P.hostEmbedding s u := by
  simp [hostCMTypeEquiv]

end TauCeti.OneSidedBound.Parameters
