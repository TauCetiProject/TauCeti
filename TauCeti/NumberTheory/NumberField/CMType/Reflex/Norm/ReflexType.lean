/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Basic
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Type
import TauCeti.FieldTheory.IsAlgClosed.AlgebraicEmbedding
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Embedding
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Quotient
import TauCeti.RingTheory.Norm.Embeddings

/-!
# The reflex norm as a product over the reflex type

Let `Φ` be a CM type on a number field `E`, with reflex field `E*` and reflex type `Φ*` with
respect to an embedding `τ : E → ℂ` (`TauCeti.CMType.reflexType`). The reflex norm
`N_Φ : E* → E` is the product over the reflex type:

`τ (N_Φ(a)) = ∏_{ψ ∈ Φ*} ψ(a)`

(Milne, *Complex Multiplication*, Example 1.28). In particular the product on the right lies in
`τ(E)`. More generally `τ (N_{k,Φ}(a))` is the product of `ρ(a)` over the embeddings `ρ : k → ℂ`
whose restriction to `E*` lies in `Φ*`, for every finite extension `k ⊆ ℂ` of `E*`.

When `k` contains all conjugates of `E`, the second formula regroups
`N_{k,Φ}(a) = ∏_{φ ∈ Φ} φ⁻¹(Nm_{k/φ(E)}(a))`: the image of the factor at `φ` under `τ` is the
product of `ρ(a)` over the `ρ` with `ρ ∘ φ = τ`, and such a `ρ` exists for some `φ ∈ Φ` exactly when
`ρ|_{E*} ∈ Φ*`. For `a ∈ E*` this is the first formula raised to the power `[k : E*]`. Applied to
`t - a` for all `t ∈ ℚ`, it shows that the characteristic polynomial of `a` on the representation of
`E` defining `N_Φ` and `∏_{ψ ∈ Φ*} (X - ψ(a))` have the same `[k : E*]`-th power. Both are monic, so
they are equal, and their constant coefficients give the first formula.

Both formulas hold more generally for a finite-dimensional formally unramified `ℚ`-algebra
`E` with `TauCeti.CMType.StarCompCommute E`, such as a finite product of CM fields: `τ` factors
through a quotient field `F` of `E`, and the image of `N_{k,Φ}(a)` in `F` is the reflex norm of the
CM type that `Φ` induces on `F` (`TauCeti.CMType.map_reflexNorm`).

## Main results

* `TauCeti.CMType.apply_reflexNorm_eq_finprod_mem_reflexType`: `τ (N_Φ(a)) = ∏_{ψ ∈ Φ*} ψ(a)`, for
  every finite-dimensional formally unramified `ℚ`-algebra `E` with
  `TauCeti.CMType.StarCompCommute E`.
* `TauCeti.CMType.apply_reflexNorm_eq_finprod_comp_mem_reflexType`: `τ (N_{k,Φ}(a))` is the product
  of `ρ(a)` over the embeddings `ρ` of `k` with `ρ|_{E*} ∈ Φ*`, for the same `E` and `k` of finite
  degree.

## References

* J. S. Milne, *Complex Multiplication*, §1, Example 1.28, p.18.
-/

public section

open Polynomial

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [StarCompCommute E]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- The product formula over a field `k` containing all `φ(E)`: regroup the product of relative
norms `N_{k,Φ}(a) = ∏_{φ ∈ Φ} φ⁻¹(Nm_{k/φ(E)}(a))`. -/
private theorem apply_reflexNorm_eq_finprod_of_fieldRange_le (Φ : CMType E) (τ : E →+* ℂ)
    {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k]
    (hk : ∀ φ ∈ Φ, φ.toRatAlgHom.fieldRange ≤ k) (a : k) :
    τ (Φ.reflexNorm (reflexField_le_of_forall_fieldRange_le hk) a) =
      ∏ᶠ (ρ : k →+* ℂ) (_ : ρ.comp (IntermediateField.inclusion
        (reflexField_le_of_forall_fieldRange_le hk)) ∈ Φ.reflexType τ), ρ a := by
  let S (φ : Φ) : Set (k →+* ℂ) :=
    {ρ | ∀ c : E, ρ ⟨φ.val c, hk φ.val φ.property ⟨c, rfl⟩⟩ = τ c}
  have hS : Pairwise (Function.onFun Disjoint S) := fun φ φ' hne ↦
    Set.disjoint_left.mpr fun ρ h h' ↦ hne <| Subtype.ext <| RingHom.ext fun c ↦
      congrArg Subtype.val (ρ.injective ((h c).trans (h' c).symm))
  have hfactor (φ : Φ) :
      letI := (IntermediateField.inclusion (hk φ.val φ.property)).toRingHom.toAlgebra
      τ (φ.val.toRatAlgHom.equivFieldRange.symm
        (Algebra.norm φ.val.toRatAlgHom.fieldRange a)) = ∏ᶠ ρ ∈ S φ, ρ a := by
    let := (IntermediateField.inclusion (hk φ.val φ.property)).toRingHom.toAlgebra
    have : IsScalarTower ℚ φ.val.toRatAlgHom.fieldRange k := .of_algebraMap_eq fun _ ↦ rfl
    have : FiniteDimensional φ.val.toRatAlgHom.fieldRange k := .right ℚ _ _
    let e := φ.val.toRatAlgHom.equivFieldRange
    have he (c : E) : algebraMap φ.val.toRatAlgHom.fieldRange k (e c) =
      ⟨φ.val c, hk φ.val φ.property ⟨c, rfl⟩⟩ :=
      Subtype.ext (by simp [e, RingHom.algebraMap_toAlgebra])
    refine (RingHom.apply_norm_eq_finprod_comp_algebraMap_eq
      (τ.comp (e.symm : φ.val.toRatAlgHom.fieldRange →+* E)) a).trans
      (finprod_congr fun ρ ↦ finprod_congr_Prop (propext ?_) fun _ ↦ rfl)
    constructor
    · intro h c
      simpa [he] using RingHom.congr_fun h (e c)
    · intro h
      ext x
      obtain ⟨c, rfl⟩ := e.surjective x
      simpa [he] using h c
  rw [reflexNorm_apply_eq_finprod_norm Φ hk a, map_finprod τ (Set.toFinite _),
    finprod_congr hfactor, ← finprod_mem_iUnion hS fun _ ↦ Set.toFinite _]
  refine finprod_congr fun ρ ↦ finprod_congr_Prop (propext ?_) fun _ ↦ rfl
  rw [Set.mem_iUnion, comp_inclusion_mem_reflexType_iff hk]
  simp [S]

/-- The formula `τ (N_Φ(x)) = ∏_{ψ ∈ Φ*} ψ(x)` holds up to a common nonzero power, namely the
degree over `E*` of a field containing all conjugates of `E`. -/
private theorem exists_apply_reflexNorm_pow_eq (Φ : CMType E) (τ : E →+* ℂ) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ x : Φ.reflexField,
      τ (Φ.reflexNorm le_rfl x) ^ m = (∏ᶠ ψ ∈ Φ.reflexType τ, ψ x) ^ m := by
  let k := IntermediateField.normalClosure ℚ E ℂ
  have hk : ∀ φ ∈ Φ, φ.toRatAlgHom.fieldRange ≤ k :=
    fun φ _ ↦ φ.toRatAlgHom.fieldRange_le_normalClosure
  have hle := reflexField_le_of_forall_fieldRange_le hk
  let := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower ℚ Φ.reflexField k := .of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional Φ.reflexField k := .right ℚ _ _
  have hfin : (Φ.reflexType τ : Set (Φ.reflexField →+* ℂ)).Finite := Set.toFinite _
  refine ⟨Module.finrank Φ.reflexField k, Module.finrank_pos.ne', fun x ↦ ?_⟩
  -- Both sides are the values at `x`, viewed in `k`, of the formula over `k`.
  have h := apply_reflexNorm_eq_finprod_of_fieldRange_le Φ τ hk (algebraMap Φ.reflexField k x)
  rw [reflexNorm_apply_eq_reflexNorm_norm, Algebra.norm_algebraMap, map_pow, map_pow] at h
  have h' : ∏ᶠ ψ ∈ Φ.reflexType τ, ψ (Algebra.norm Φ.reflexField (algebraMap _ k x)) = _ :=
    Set.finprod_mem_ringHom_apply_norm_eq (Φ.reflexType τ : Set (Φ.reflexField →+* ℂ)) _
  simp only [Algebra.norm_algebraMap, map_pow] at h'
  exact (h.trans h'.symm).trans ((powMonoidHom _).map_finprod_mem _ hfin).symm

/-- `apply_reflexNorm_eq_finprod_mem_reflexType` for a number field `E`. -/
private theorem apply_reflexNorm_eq_finprod_mem_reflexType_of_field (Φ : CMType E) (τ : E →+* ℂ)
    (a : Φ.reflexField) : τ (Φ.reflexNorm le_rfl a) = ∏ᶠ ψ ∈ Φ.reflexType τ, ψ a := by
  obtain ⟨m, hm, hpow⟩ := Φ.exists_apply_reflexNorm_pow_eq τ
  have hfin : (Φ.reflexType τ : Set (Φ.reflexField →+* ℂ)).Finite := Set.toFinite _
  have hprod (f : (Φ.reflexField →+* ℂ) → ℂ) :
      ∏ᶠ ψ ∈ Φ.reflexType τ, f ψ = ∏ ψ ∈ hfin.toFinset, f ψ :=
    finprod_mem_eq_finite_toFinset_prod f hfin
  simp only [hprod] at hpow ⊢
  suffices h : ∀ a : Φ.reflexField,
      τ (Φ.reflexNorm le_rfl (-a)) = ∏ ψ ∈ hfin.toFinset, ψ (-a) by simpa using h (-a)
  intro a
  -- The characteristic polynomial `P` of `a` on the representation defining `N_Φ` is
  -- `Q = ∏ (X - ψ a)`: the formula for the `m`-th powers at `t - a` gives `P ^ m = Q ^ m`.
  obtain ⟨V, _, _, _, _, _, _, _, -, hV, hN⟩ := Φ.exists_reflexNorm_eq_smulDet le_rfl
  have : Module.Finite E V := hV.mpr inferInstance
  have : SMulCommClass Φ.reflexField E V := .symm E Φ.reflexField V
  let P : ℂ[X] := (DistribSMul.toLinearMap E V a).charpoly.map τ
  let Q : ℂ[X] := ∏ ψ ∈ hfin.toFinset, (X - C (ψ a))
  have hP (t : ℚ) : P.eval (t : ℂ) = τ (Φ.reflexNorm le_rfl (t - a)) := by
    rw [← map_ratCast τ t, eval_map_apply, LinearMap.eval_charpoly, hN, smulDet_apply]
    congr 2
    ext v
    simp [sub_smul, Rat.cast_smul_eq_qsmul]
  have hQ (t : ℚ) : Q.eval (t : ℂ) = ∏ ψ ∈ hfin.toFinset, ψ (t - a) := by
    simp [Q, eval_prod]
  have hPQ : P = Q := by
    refine eq_of_monic_of_associated ((LinearMap.charpoly_monic _).map τ)
      (monic_prod_of_monic _ _ fun ψ _ ↦ monic_X_sub_C _) ((Associated.pow_iff hm).mp ?_)
    rw [eq_of_infinite_eval_eq (P ^ m) (Q ^ m) ((Set.infinite_range_of_injective
      (Rat.cast_injective (α := ℂ))).mono ?_)]
    rintro _ ⟨t, rfl⟩
    rw [Set.mem_ofPred_eq, eval_pow, eval_pow, hP, hQ, hpow]
  have h0 := congrArg (eval ((0 : ℚ) : ℂ)) hPQ
  rwa [hP, hQ, Rat.cast_zero, zero_sub] at h0

/-- `apply_reflexNorm_eq_finprod_comp_mem_reflexType` for a number field `E`. -/
private theorem apply_reflexNorm_eq_finprod_comp_mem_reflexType_of_field (Φ : CMType E)
    (τ : E →+* ℂ) {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k] (hk : Φ.reflexField ≤ k)
    (a : k) :
    τ (Φ.reflexNorm hk a) =
      ∏ᶠ (ρ : k →+* ℂ) (_ : ρ.comp (IntermediateField.inclusion hk) ∈ Φ.reflexType τ), ρ a := by
  let := (IntermediateField.inclusion hk).toRingHom.toAlgebra
  have : IsScalarTower ℚ Φ.reflexField k := .of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional Φ.reflexField k := .right ℚ _ _
  rw [reflexNorm_apply_eq_reflexNorm_norm, apply_reflexNorm_eq_finprod_mem_reflexType_of_field]
  exact Set.finprod_mem_ringHom_apply_norm_eq (Φ.reflexType τ : Set (Φ.reflexField →+* ℂ)) a

section FormallyUnramified

variable {E : Type*} [CommRing E] [Algebra ℚ E] [Module.Finite ℚ E]
  [Algebra.FormallyUnramified ℚ E] [StarCompCommute E]

/-- `apply_reflexNorm_eq_finprod_comp_mem_reflexType` for an embedding that factors through a
surjection `f : E → F` onto a field. -/
private theorem comp_apply_reflexNorm_eq_finprod {F : Type*} [Field F] {f : E →+* F}
    (hf : Function.Surjective f) (Φ : CMType E) (τ : F →+* ℂ) {k : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ k] (hk : Φ.reflexField ≤ k) (a : k) :
    τ (f (Φ.reflexNorm hk a)) = ∏ᶠ (ρ : k →+* ℂ)
      (_ : ρ.comp (IntermediateField.inclusion hk) ∈ Φ.reflexType (τ.comp f)), ρ a := by
  have : CharZero F := τ.charZero
  have : NumberField F := { to_finiteDimensional := .of_surjective f.toRatAlgHom.toLinearMap hf }
  have : StarCompCommute F := .of_surjective f hf
  rw [Φ.map_reflexNorm hk hf, apply_reflexNorm_eq_finprod_comp_mem_reflexType_of_field]
  refine finprod_congr fun ρ ↦ finprod_congr_Prop (propext ?_) fun _ ↦ rfl
  -- Both conditions say that `σ⁻¹ ∘ τ ∘ f ∈ Φ` for an automorphism `σ` of `ℂ` that extends `ρ`.
  obtain ⟨σ, hσ⟩ := k.exists_ringEquiv_apply_eq_of_isAlgebraic ρ
  rw [comp_inclusion_mem_reflexType_iff_symm_comp_mem _ hσ,
    comp_inclusion_mem_reflexType_iff_symm_comp_mem _ hσ, mem_induced, RingHom.comp_assoc]

/-- **The reflex norm of a finite extension `k` of `E*`, on embeddings.** Let `E` be a
finite-dimensional formally unramified `ℚ`-algebra such that every endomorphism of `ℂ` commutes with
complex conjugation on the embeddings of `E` (`TauCeti.CMType.StarCompCommute`), such as a finite
product of CM fields, and `τ` an embedding of `E`. Then `τ (N_{k,Φ}(a))` is the product of `ρ(a)`
over the embeddings `ρ` of `k` whose restriction to `E*` lies in the reflex type of `Φ` with respect
to `τ`. -/
theorem apply_reflexNorm_eq_finprod_comp_mem_reflexType (Φ : CMType E) (τ : E →+* ℂ)
    {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k] (hk : Φ.reflexField ≤ k) (a : k) :
    τ (Φ.reflexNorm hk a) =
      ∏ᶠ (ρ : k →+* ℂ) (_ : ρ.comp (IntermediateField.inclusion hk) ∈ Φ.reflexType τ), ρ a := by
  -- `τ` factors through the field `E / ker τ`.
  have : IsArtinianRing E := .of_finite ℚ E
  have := RingHom.ker_isPrime τ
  let := Ideal.Quotient.field (RingHom.ker τ)
  have hτ : (RingHom.kerLift τ).comp (Ideal.Quotient.mk (RingHom.ker τ)) = τ :=
    RingHom.ext (RingHom.kerLift_mk τ)
  simpa only [hτ, RingHom.kerLift_mk] using
    comp_apply_reflexNorm_eq_finprod Ideal.Quotient.mk_surjective Φ (RingHom.kerLift τ) hk a

/-- **The reflex norm is the product over the reflex type**: `τ (N_Φ(a)) = ∏_{ψ ∈ Φ*} ψ(a)`. So
the product on the right lies in `τ(E)`. Here `E` is a finite-dimensional formally unramified
`ℚ`-algebra with `TauCeti.CMType.StarCompCommute E`, such as a finite product of CM fields. -/
theorem apply_reflexNorm_eq_finprod_mem_reflexType (Φ : CMType E) (τ : E →+* ℂ)
    (a : Φ.reflexField) : τ (Φ.reflexNorm le_rfl a) = ∏ᶠ ψ ∈ Φ.reflexType τ, ψ a := by
  simpa only [IntermediateField.inclusion_self, AlgHom.id_toRingHom, RingHom.comp_id] using
    Φ.apply_reflexNorm_eq_finprod_comp_mem_reflexType τ le_rfl a

end FormallyUnramified

end TauCeti.CMType
