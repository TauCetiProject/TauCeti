/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
import TauCeti.Topology.Algebra.RestrictedProduct.ProductLevel

/-!
# Fractional ideals of ideles

This file relates the fractional ideal of an idele's finite component to its valuations at
finite places. It also gives a norm-one idele representative of every ideal class.

Let `T` be a set of finite places whose classes generate the ideal class group, for instance a
finite set when the class group is finite
(`ClassGroup.exists_finite_closure_classGroupMk_image_eq_top`).
Write `I_{K,T}` for the ideles that are local units at every finite place outside `T`, and `U_T`
for the `T`-units `T.unit K`. Then every idele is a principal idele times an element of `I_{K,T}`,
and the principal ideles in `I_{K,T}` are exactly those of the `T`-units:

`I_K = Kˣ · I_{K,T}`,  `Kˣ ∩ I_{K,T} = U_T`,

so the idele class group is `C_K = I_{K,T} / U_T`. This is the form in which the cohomology of
the idele classes of a Galois extension is computed from that of the `T`-ideles and the `T`-units,
for `T` stable under the Galois group.

## Main results

* `NumberField.IdeleGroup.toClassGroup_comp_toFiniteIdele_surjective`:
  every ideal class has an idele representative.

* `NumberField.IdeleGroup.exists_valued_ideleFiniteCoord_mul_unitEmbedding_eq_one`:
  `I_K = Kˣ · I_{K,T}`.
* `NumberField.IdeleGroup.mem_principalSubgroup_iff_exists_mem_unit`: `Kˣ ∩ I_{K,T} = U_T`.
* `NumberField.IdeleClassGroup.exists_valued_ideleFiniteCoord_eq_one_and_mk_eq`: every idele class
  is the class of an element of `I_{K,T}`.
* `NumberField.IdeleGroup.mem_of_forall_ofCompletion_mem_of_forall_ofAdicCompletion_mem`: a closed
  subgroup of the idele group contains an idele if it contains the local components of the idele.

## References

* J. S. Milne, *Class Field Theory*, Chapter VII, §4.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  IsDedekindDomain.FiniteAdeleRing NumberField NumberField.InfinitePlace
open scoped NumberField

namespace TauCeti.GlobalNumberFields

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The fractional ideal of an idele's finite component is trivial exactly when the idele is a
unit at every finite place. -/
-- The finite-adele and coordinate simp lemmas already prove this equivalence.
theorem toFractionalIdeal_toFiniteIdele_eq_one_iff {x : IdeleGroup R K} :
    toFractionalIdeal (IdeleGroup.toFiniteIdele R K x) = 1 ↔
      ∀ v : HeightOneSpectrum R, Valued.v (v.ideleFiniteCoord x : v.adicCompletion K) = 1 := by
  simp only [toFractionalIdeal_eq_one_iff, adicOrd_eq_zero_iff, IdeleGroup.coe_toFiniteIdele,
    HeightOneSpectrum.coe_ideleFiniteCoord]

end TauCeti.GlobalNumberFields

namespace NumberField.IdeleGroup

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Every ideal class is represented by the finite component of an idele. -/
theorem toClassGroup_comp_toFiniteIdele_surjective :
    Function.Surjective ((FiniteAdeleRing.toClassGroup R K).comp (toFiniteIdele R K)) := by
  intro a
  obtain ⟨u, hu⟩ := FiniteAdeleRing.toClassGroup_surjective (R := R) (K := K) a
  exact ⟨ofFiniteIdele R K u, by simpa only [MonoidHom.comp_apply,
    toFiniteIdele_ofFiniteIdele] using hu⟩

/-- The finite component of the idele concentrated at a finite place `v` is the finite idele
concentrated at `v`. Through this, the divisor of an idele concentrated at one finite place is
`IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal_unitsOfAdicCompletion`. -/
@[simp]
theorem toFiniteIdele_ofAdicCompletion (v : HeightOneSpectrum R) (u : (v.adicCompletion K)ˣ) :
    IdeleGroup.toFiniteIdele R K (IdeleGroup.ofAdicCompletion R K v u) =
      unitsOfAdicCompletion K v u :=
  Units.ext (by
    simp only [coe_toFiniteIdele, val_ofAdicCompletion_apply, coe_unitsOfAdicCompletion_apply])

/-- The idele concentrated at a finite place `v` is the finite idele concentrated at `v`,
extended by `1` at the infinite places. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.ofAdicCompletion_eq_ofFiniteIdele
    (v : HeightOneSpectrum R) (u : (v.adicCompletion K)ˣ) :
    IdeleGroup.ofAdicCompletion R K v u = ofFiniteIdele R K (unitsOfAdicCompletion K v u) :=
  Units.ext (by
    rw [val_ofAdicCompletion_apply, coe_ofFiniteIdele, coe_unitsOfAdicCompletion_apply])

/-- A closed subgroup of the idele group contains an idele if it contains the local components of
that idele, each extended by `1` at the other places. -/
theorem mem_of_forall_ofCompletion_mem_of_forall_ofAdicCompletion_mem [NumberField K]
    {U : Subgroup (IdeleGroup R K)} (hU : IsClosed (U : Set (IdeleGroup R K))) {x : IdeleGroup R K}
    (hinf : ∀ w : InfinitePlace K, ofCompletion R K w (w.ideleInfiniteCoord x) ∈ U)
    (hfin : ∀ v : HeightOneSpectrum R, ofAdicCompletion R K v (v.ideleFiniteCoord x) ∈ U) :
    x ∈ U := by
  classical
  rw [← prod_ofCompletion_mul_ofFiniteIdele x]
  refine U.mul_mem (U.prod_mem fun w _ ↦ hinf w) ?_
  -- the finite part, in the restricted product of the groups `K_vˣ`
  let f := (ofFiniteIdele R K).comp
    (FiniteAdeleRing.unitsContinuousMulEquiv R K).symm.toMulEquiv.toMonoidHom
  have hf : Continuous f := (continuous_ofFiniteIdele R K).comp
    (FiniteAdeleRing.unitsContinuousMulEquiv R K).symm.continuous
  have hfe (a : (FiniteAdeleRing R K)ˣ) :
      f (FiniteAdeleRing.unitsContinuousMulEquiv R K a) = ofFiniteIdele R K a :=
    congrArg (ofFiniteIdele R K)
      ((FiniteAdeleRing.unitsContinuousMulEquiv R K).symm_apply_apply a)
  rw [← hfe]
  refine Subgroup.mem_comap.1 <|
    (U.comap f).mem_of_forall_mulSingle_mem (hU.preimage hf) fun v ↦ ?_
  have hv : RestrictedProduct.mulSingle
      (fun v : HeightOneSpectrum R ↦ (Submonoid.ofClass (v.adicCompletionIntegers K)).units) v
      (FiniteAdeleRing.unitsContinuousMulEquiv R K (toFiniteIdele R K x) v) =
      FiniteAdeleRing.unitsContinuousMulEquiv R K
        (FiniteAdeleRing.unitsOfAdicCompletion K v (v.ideleFiniteCoord x)) := by
    refine RestrictedProduct.ext _ _ fun v' ↦ ?_
    obtain rfl | h := eq_or_ne v' v
    · rw [RestrictedProduct.mulSingle_eq_same,
        FiniteAdeleRing.unitsContinuousMulEquiv_unitsOfAdicCompletion]
      exact Units.ext <| by
        rw [FiniteAdeleRing.coe_unitsContinuousMulEquiv_apply, coe_toFiniteIdele,
          HeightOneSpectrum.coe_ideleFiniteCoord]
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h,
        FiniteAdeleRing.unitsContinuousMulEquiv_unitsOfAdicCompletion_of_ne h]
  have hfv := ((congrArg f hv).trans (hfe _)).trans (v.ofAdicCompletion_eq_ofFiniteIdele _).symm
  exact Subgroup.mem_comap.2 ((congrArg (· ∈ U) hfv).mpr (hfin v))

end NumberField.IdeleGroup

namespace ClassGroup

open TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- Every ideal class is the class of the finite part of an idele of norm one. -/
theorem exists_ideleNorm_eq_one_and_toClassGroup_eq (c : ClassGroup (𝓞 K)) :
    ∃ b : IdeleGroup (𝓞 K) K, ideleNorm b = 1 ∧
      FiniteAdeleRing.toClassGroup (𝓞 K) K (IdeleGroup.toFiniteIdele (𝓞 K) K b) = c := by
  obtain ⟨f, hf⟩ := FiniteAdeleRing.toClassGroup_surjective (R := 𝓞 K) (K := K) c
  -- Correct the norm at one infinite place, which does not change the finite part.
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  obtain ⟨x, hx⟩ := exists_completionNormalizedAbsValue_eq w
    ((ideleNorm (IdeleGroup.ofFiniteIdele (𝓞 K) K f))⁻¹ : NNReal).coe_nonneg
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact Units.ne_zero _ (by exact_mod_cast hx.symm)
  refine ⟨IdeleGroup.ofFiniteIdele (𝓞 K) K f * IdeleGroup.ofCompletion (𝓞 K) K w (Units.mk0 x hx0),
    ?_, ?_⟩
  · ext
    rw [map_mul, Units.val_mul, NNReal.coe_mul, coe_ideleNorm_ofCompletion, Units.val_mk0, hx]
    simp
  · rw [map_mul, map_mul, IdeleGroup.toFiniteIdele_ofFiniteIdele,
      IdeleGroup.toFiniteIdele_ofCompletion, map_one, mul_one, hf]

end ClassGroup

/-! ### Ideles that are units outside a set of places -/

namespace NumberField.IdeleGroup

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable {T : Set (HeightOneSpectrum R)}

/-- **Every idele is a principal idele times an idele that is a unit at the finite places outside
`T`**, when the classes of the primes in `T` generate the ideal class group:
`I_K = Kˣ · I_{K,T}`. -/
theorem exists_valued_ideleFiniteCoord_mul_unitEmbedding_eq_one
    (hT : Subgroup.closure (HeightOneSpectrum.classGroupMk '' T) = ⊤) (x : IdeleGroup R K) :
    ∃ a : Kˣ, ∀ v ∉ T,
      Valued.v (v.ideleFiniteCoord (x * unitEmbedding R K a) : v.adicCompletion K) = 1 := by
  obtain ⟨a, ha⟩ := FiniteAdeleRing.exists_valued_mul_unitEmbedding_eq_one hT (toFiniteIdele R K x)
  refine ⟨a, fun v hv ↦ ?_⟩
  rw [HeightOneSpectrum.coe_ideleFiniteCoord, ← coe_toFiniteIdele, map_mul,
    toFiniteIdele_unitEmbedding]
  exact ha v hv

/-- A principal idele is a unit at every finite place outside `T` exactly when it comes from a
`T`-unit. -/
theorem forall_valued_ideleFiniteCoord_unitEmbedding_eq_one_iff (a : Kˣ) :
    (∀ v ∉ T,
      Valued.v (v.ideleFiniteCoord (unitEmbedding R K a) : v.adicCompletion K) = 1) ↔
      a ∈ T.unit K := by
  rw [← FiniteAdeleRing.forall_valued_unitEmbedding_eq_one_iff]
  refine forall₂_congr fun v _ ↦ ?_
  rw [HeightOneSpectrum.coe_ideleFiniteCoord, ← coe_toFiniteIdele, toFiniteIdele_unitEmbedding]

/-- **The principal ideles that are units outside `T` are those of the `T`-units**:
`Kˣ ∩ I_{K,T} = U_T`. -/
theorem mem_principalSubgroup_iff_exists_mem_unit {x : IdeleGroup R K}
    (hx : ∀ v ∉ T, Valued.v (v.ideleFiniteCoord x : v.adicCompletion K) = 1) :
    x ∈ principalSubgroup R K ↔ ∃ a ∈ T.unit K, unitEmbedding R K a = x := by
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, ?_, ha⟩, fun ⟨a, _, ha⟩ ↦ ⟨a, ha⟩⟩
  rw [← forall_valued_ideleFiniteCoord_unitEmbedding_eq_one_iff (R := R)]
  exact ha ▸ hx

end NumberField.IdeleGroup

namespace NumberField.IdeleClassGroup

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable {T : Set (HeightOneSpectrum R)}

/-- **Every idele class is represented by an idele that is a unit at the finite places outside
`T`**, when the classes of the primes in `T` generate the ideal class group. With
`NumberField.IdeleGroup.mem_principalSubgroup_iff_exists_mem_unit`, this identifies `C_K` with
`I_{K,T} / U_T`. -/
theorem exists_valued_ideleFiniteCoord_eq_one_and_mk_eq
    (hT : Subgroup.closure (HeightOneSpectrum.classGroupMk '' T) = ⊤) (c : IdeleClassGroup R K) :
    ∃ x : IdeleGroup R K,
      (∀ v ∉ T, Valued.v (v.ideleFiniteCoord x : v.adicCompletion K) = 1) ∧
        (x : IdeleClassGroup R K) = c := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨a, ha⟩ := IdeleGroup.exists_valued_ideleFiniteCoord_mul_unitEmbedding_eq_one hT x
  exact ⟨x * IdeleGroup.unitEmbedding R K a, ha,
    QuotientGroup.mk_mul_of_mem x ⟨a, rfl⟩⟩

end NumberField.IdeleClassGroup
