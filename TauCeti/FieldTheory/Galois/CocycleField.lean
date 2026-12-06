/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Quotient
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle

/-!
# The field cut out by a cohomology class trivial over a subextension

Let `Ω / F` be a normal extension, `K` an intermediate field and `V` a topological
`Gal(Ω/F)`-module on which `Gal(Ω/K)` acts trivially. The restriction of a class
`x ∈ H¹(Gal(Ω/F), V)` to `Gal(Ω/K)` is then a homomorphism `Gal(Ω/K) → V`
(`IntermediateField.restrictH1Hom`), and its kernel cuts out the **cocycle field**
`K_x = IntermediateField.cocycleField K hV x`, an extension of `K` inside `Ω`. It depends only
on the class, so changing a cocycle by a coboundary does not change it; for a cocycle `z` one
takes the field of its class `(z : H¹(Gal(Ω/F), V))`, and `restrictH1Hom_mk` evaluates the
homomorphism on `z` itself.

Cocycle fields are the fields in which Galois cohomology classes are detected by Frobenius
elements: for a Galois `Ω / F` and a finite discrete `V`, `K_x / K` is a finite abelian extension
whose Galois group is the image of `x` on `Gal(Ω/K)`, and conjugation by `Gal(Ω/F)` acts on the
values of `x` through the module action on `V`. Prescribing the Frobenius of a prime in `K_x`
thus prescribes the value of `x` at it, which is how classes are separated in Galois-theoretic
lifting arguments.

## Main definitions

* `IntermediateField.restrictH1Hom K hV x`: the restriction of `x` to `Gal(Ω/K)`, a homomorphism
  `Gal(Ω/K) →* Multiplicative V`.
* `IntermediateField.cocycleField K hV x`: the fixed field of its kernel, an intermediate field of
  `Ω / K`.
* `IntermediateField.cocycleFieldGalEquiv K hV x`: the isomorphism
  `Gal(K_x/K) ≃* (restrictH1Hom K hV x).range`.

## Main results

* `IntermediateField.coe_fixingSubgroupEquiv_symm`,
  `IntermediateField.restrictScalars_fixingSubgroupEquiv`: `Gal(Ω/K)` and the fixing subgroup of
  `K` in `Gal(Ω/F)` are matched by restriction of scalars.
* `IntermediateField.restrictH1Hom_mk`: on the class of a cocycle `z`, the homomorphism is
  `τ ↦ z τ`.
* `IntermediateField.restrictH1Hom_eq_one_iff`: it is trivial exactly when the restriction of `x`
  to `Gal(Ω/K)` vanishes.
* `IntermediateField.restrictH1Hom_apply_eq_smul`, `IntermediateField.smul_mem_range_restrictH1Hom`:
  conjugation by `σ ∈ Gal(Ω/F)` acts on the values as `σ` acts on `V`; when `K / F` is normal the
  image is therefore a `Gal(Ω/F)`-stable subgroup of `V`.
* `IntermediateField.fixingSubgroup_cocycleField`: for `V` a `T1Space`, `Gal(Ω/K_x)` is exactly the
  kernel. `K_x / K` is normal (`IntermediateField.normal_cocycleField`), and Galois when `Ω / F`
  is (`IntermediateField.isGalois_cocycleField`).
* `IntermediateField.cocycleField_le_iff`: for a Galois `Ω / F`, `K_x` is the smallest extension
  of `K` over which `x` restricts to zero; in particular `K_x = K` exactly when `x` vanishes on
  `Gal(Ω/K)` (`IntermediateField.cocycleField_eq_bot_iff`).
* `IntermediateField.finrank_cocycleField`: for a Galois `Ω / F` and a finite `V`, the degree of
  `K_x / K` is the order of the image.

## References

* N. Fakhruddin, C. Khare, S. Patrikis, *Lifting and automorphy of reducible mod `p` Galois
  representations over global fields*, Invent. Math. 228 (2022), 415–492, §1.3 and the proof of
  Lemma 3.7.
-/

public section

open TauCeti TauCeti.ContCohomology

namespace IntermediateField

section FixingSubgroupEquiv

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] (K : IntermediateField F Ω)

/-- Under `IntermediateField.fixingSubgroupEquiv`, an automorphism of `Ω / K` corresponds to
itself, viewed as an automorphism of `Ω / F`. -/
@[simp]
theorem coe_fixingSubgroupEquiv_symm (τ : Gal(Ω/K)) :
    (K.fixingSubgroupEquiv.symm τ : Gal(Ω/F)) = τ.restrictScalars F :=
  AlgEquiv.ext fun y ↦ congrFun (coe_fixingSubgroupEquiv_symm_apply K τ) y

/-- An element of the fixing subgroup of `K` is recovered from the automorphism of `Ω / K` it
defines by restricting scalars to `F`. -/
@[simp]
theorem restrictScalars_fixingSubgroupEquiv (σ : K.fixingSubgroup) :
    (K.fixingSubgroupEquiv σ).restrictScalars F = σ :=
  AlgEquiv.ext fun y ↦ congrFun (coe_fixingSubgroupEquiv_apply K σ) y

end FixingSubgroupEquiv

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
  {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [DistribMulAction Gal(Ω/F) V] [ContinuousSMul Gal(Ω/F) V]
  (K : IntermediateField F Ω) (hV : ∀ (σ : K.fixingSubgroup) (v : V), σ • v = v)

/-! ### The restriction of a class to `Gal(Ω/K)` -/

/-- The restriction of a class `x ∈ H¹(Gal(Ω/F), V)` to `Gal(Ω/K)`, which acts trivially on `V`,
as a homomorphism `Gal(Ω/K) →* Multiplicative V`: on the class of a cocycle `z` it is
`τ ↦ z τ` (`IntermediateField.restrictH1Hom_mk`). -/
noncomputable def restrictH1Hom (x : H1 Gal(Ω/F) V) : Gal(Ω/K) →* Multiplicative V :=
  (Additive.toMul (H1EquivOfSmulEqSelf hV (explicitRes1 Gal(Ω/F) V K.fixingSubgroup x))
    ).toMonoidHom.comp K.fixingSubgroupEquiv.symm.toMonoidHom

/-- On the class of a cocycle `z`, the restriction homomorphism evaluates `z`. -/
@[simp]
theorem restrictH1Hom_mk (z : Z1 Gal(Ω/F) V) (τ : Gal(Ω/K)) :
    K.restrictH1Hom hV (z : H1 Gal(Ω/F) V) τ =
      Multiplicative.ofAdd ((z : Gal(Ω/F) → V) (τ.restrictScalars F)) := by
  simp [restrictH1Hom, cocyclesMap1_apply, ContinuousMonoidHom.subgroupSubtype_apply]

/-- The restriction homomorphism is trivial exactly when the class restricts to zero on
`Gal(Ω/K)`. -/
theorem restrictH1Hom_eq_one_iff (x : H1 Gal(Ω/F) V) :
    K.restrictH1Hom hV x = 1 ↔ explicitRes1 Gal(Ω/F) V K.fixingSubgroup x = 0 := by
  rw [← (H1EquivOfSmulEqSelf hV).map_eq_zero_iff, restrictH1Hom]
  refine ⟨fun h ↦ ?_, fun h ↦ by ext; simp [h]⟩
  apply Additive.toMul.injective
  ext σ
  simpa using DFunLike.congr_fun h (K.fixingSubgroupEquiv σ)

/-- The zero class restricts to the trivial homomorphism. -/
@[simp]
theorem restrictH1Hom_zero : K.restrictH1Hom hV (0 : H1 Gal(Ω/F) V) = 1 :=
  (K.restrictH1Hom_eq_one_iff hV 0).2 (map_zero _)

/-- **Conjugation acts on the values through the module action.** If `τ'` restricts on `Ω` to
the conjugate `σ τ σ⁻¹` of `τ` by `σ ∈ Gal(Ω/F)`, then the value of the restriction of `x` at
`τ'` is `σ` applied to its value at `τ`. -/
theorem restrictH1Hom_apply_eq_smul (x : H1 Gal(Ω/F) V) (σ : Gal(Ω/F)) {τ τ' : Gal(Ω/K)}
    (h : τ'.restrictScalars F = σ * τ.restrictScalars F * σ⁻¹) :
    K.restrictH1Hom hV x τ' =
      Multiplicative.ofAdd (σ • Multiplicative.toAdd (K.restrictH1Hom hV x τ)) := by
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    rw [restrictH1Hom_mk, restrictH1Hom_mk, h, toAdd_ofAdd]
    congr 1
    have hc := groupCohomology.smul_apply_inv_mul_mul_of_isCocycle₁
      (mem_Z1_iff.1 z.property).2 σ⁻¹ (τ.restrictScalars F)
    -- `τ` acts trivially on `V`, so the coboundary correction vanishes.
    have hτ (v : V) : τ.restrictScalars F • v = v := by
      simpa [Subgroup.smul_def] using hV (K.fixingSubgroupEquiv.symm τ) v
    rw [inv_inv, hτ, sub_self, zero_add] at hc
    rw [← hc, smul_inv_smul]

/-- **The image of a class on `Gal(Ω/K)` is stable under `Gal(Ω/F)`** when `K / F` is normal:
conjugation by `σ` maps `Gal(Ω/K)` to itself and acts on the values as `σ` acts on `V`. -/
theorem smul_mem_range_restrictH1Hom [Normal F K] (x : H1 Gal(Ω/F) V) (σ : Gal(Ω/F))
    {v : Multiplicative V} (hv : v ∈ (K.restrictH1Hom hV x).range) :
    Multiplicative.ofAdd (σ • Multiplicative.toAdd v) ∈ (K.restrictH1Hom hV x).range := by
  obtain ⟨τ, rfl⟩ := hv
  have hτ : τ.restrictScalars F ∈ K.fixingSubgroup :=
    K.coe_fixingSubgroupEquiv_symm τ ▸ (K.fixingSubgroupEquiv.symm τ).property
  have hn : σ * τ.restrictScalars F * σ⁻¹ ∈ K.fixingSubgroup :=
    K.fixingSubgroup_normal.conj_mem _ hτ σ
  exact ⟨K.fixingSubgroupEquiv ⟨_, hn⟩, K.restrictH1Hom_apply_eq_smul hV x σ
    (K.restrictScalars_fixingSubgroupEquiv ⟨_, hn⟩)⟩

/-! ### The cocycle field -/

/-- The **cocycle field** `K_x` of a class `x ∈ H¹(Gal(Ω/F), V)` on which `Gal(Ω/K)` acts
trivially: the fixed field in `Ω` of the kernel of the restriction of `x` to `Gal(Ω/K)`. -/
noncomputable def cocycleField (x : H1 Gal(Ω/F) V) : IntermediateField K Ω :=
  fixedField (K.restrictH1Hom hV x).ker

/-- An element of `Ω` lies in the cocycle field exactly when it is fixed by every automorphism of
`Ω / K` at which the restriction of `x` vanishes. -/
theorem mem_cocycleField_iff (x : H1 Gal(Ω/F) V) (y : Ω) :
    y ∈ K.cocycleField hV x ↔ ∀ τ : Gal(Ω/K), K.restrictH1Hom hV x τ = 1 → τ y = y := by
  simp [cocycleField, mem_fixedField_iff]

/-- **The cocycle field is cut out by the kernel**: for a normal extension `Ω / F` and a
`T1Space` `V`, the automorphisms of `Ω / K` fixing `K_x` are exactly those at which the
restriction of `x` vanishes. The kernel is closed, being cut out by a continuous cocycle in the
closed subgroup `Gal(Ω/K)` of `Gal(Ω/F)`. -/
theorem fixingSubgroup_cocycleField [Normal F Ω] [T1Space V] (x : H1 Gal(Ω/F) V) :
    (K.cocycleField hV x).fixingSubgroup = (K.restrictH1Hom hV x).ker := by
  set χ : K.fixingSubgroup →ₜ* Multiplicative V :=
    Additive.toMul (H1EquivOfSmulEqSelf hV (explicitRes1 Gal(Ω/F) V K.fixingSubgroup x))
  -- The kernel, viewed as a subgroup of `Gal(Ω/F)`, is closed.
  set H : Subgroup Gal(Ω/F) := (χ : K.fixingSubgroup →* Multiplicative V).ker.map
    K.fixingSubgroup.subtype
  have hK : IsClosed (K.fixingSubgroup : Set Gal(Ω/F)) :=
    have : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.tower_bot F K Ω
    fixingSubgroup_isClosed_of_isAlgebraic K
  have hH : IsClosed (H : Set Gal(Ω/F)) := by
    have : T1Space (Multiplicative V) := ‹T1Space V›
    simp only [H, Subgroup.coe_map, Subgroup.coe_subtype, MonoidHom.coe_ker]
    exact hK.isClosedMap_subtypeVal _ (isClosed_singleton.preimage χ.continuous)
  -- An element of `Ω` lies in `K_x` exactly when it is fixed by `H`.
  have hfix : ∀ y : Ω, y ∈ K.cocycleField hV x ↔ y ∈ fixedField H := by
    intro y
    simp only [mem_cocycleField_iff, mem_fixedField_iff, H, Subgroup.mem_map, MonoidHom.mem_ker,
      Subgroup.coe_subtype, forall_exists_index, and_imp]
    refine ⟨fun h σ n hn hσ ↦ ?_, fun h τ hτ ↦ by simpa using h _ _ hτ rfl⟩
    rw [← hσ, ← coe_fixingSubgroupEquiv_apply]
    exact h _ (by simpa [restrictH1Hom] using hn)
  ext τ
  rw [mem_fixingSubgroup_iff, MonoidHom.mem_ker]
  have hτ : τ.restrictScalars F ∈ H ↔ K.restrictH1Hom hV x τ = 1 := by
    simp only [H, Subgroup.mem_map, MonoidHom.mem_ker]
    refine ⟨fun ⟨n, hn, h⟩ ↦ ?_, fun h ↦ ⟨K.fixingSubgroupEquiv.symm τ, by
      simpa [restrictH1Hom] using h, K.coe_fixingSubgroupEquiv_symm τ⟩⟩
    obtain rfl : n = K.fixingSubgroupEquiv.symm τ :=
      Subtype.ext (h.trans (K.coe_fixingSubgroupEquiv_symm τ).symm)
    simpa [restrictH1Hom] using hn
  rw [← hτ, ← TauCeti.fixingSubgroup_fixedField hH, mem_fixingSubgroup_iff]
  exact ⟨fun h y hy ↦ h y ((hfix y).2 hy), fun h y hy ↦ h y ((hfix y).1 hy)⟩

/-- `K_x / K` is normal when `Ω / F` is normal. -/
instance normal_cocycleField [Normal F Ω] (x : H1 Gal(Ω/F) V) :
    Normal K (K.cocycleField hV x) :=
  have : Normal K Ω := Normal.tower_top_of_normal F K Ω
  normal_fixedField (K.restrictH1Hom hV x).ker

/-- `K_x / K` is Galois when `Ω / F` is. -/
instance isGalois_cocycleField [IsGalois F Ω] (x : H1 Gal(Ω/F) V) :
    IsGalois K (K.cocycleField hV x) :=
  have : IsGalois K Ω := IsGalois.tower_top_of_isGalois F K Ω
  { }

/-- **The Galois group of the cocycle field is the image of the class**: for a normal extension
`Ω / F` and a `T1Space` `V`, restriction of automorphisms identifies `Gal(K_x/K)` with the image
of `x` on `Gal(Ω/K)`. -/
noncomputable def cocycleFieldGalEquiv [Normal F Ω] [T1Space V] (x : H1 Gal(Ω/F) V) :
    Gal(K.cocycleField hV x / K) ≃* (K.restrictH1Hom hV x).range :=
  have : Normal K Ω := Normal.tower_top_of_normal F K Ω
  (quotientFixingSubgroupEquiv K Ω (K.cocycleField hV x)).symm.toMulEquiv.trans <|
    (QuotientGroup.quotientMulEquivOfEq (K.fixingSubgroup_cocycleField hV x)).trans
      (QuotientGroup.quotientKerEquivRange _)

/-- `IntermediateField.cocycleFieldGalEquiv` sends the restriction of `τ ∈ Gal(Ω/K)` to the value
of `x` at `τ`. -/
@[simp]
theorem coe_cocycleFieldGalEquiv_restrictNormalHom [Normal F Ω] [T1Space V]
    (x : H1 Gal(Ω/F) V) (τ : Gal(Ω/K)) :
    (K.cocycleFieldGalEquiv hV x (AlgEquiv.restrictNormalHom _ τ) : Multiplicative V) =
      K.restrictH1Hom hV x τ := by
  have : Normal K Ω := Normal.tower_top_of_normal F K Ω
  have h : (quotientFixingSubgroupEquiv K Ω (K.cocycleField hV x)).symm
      (AlgEquiv.restrictNormalHom _ τ) = (τ : Gal(Ω/K) ⧸ (K.cocycleField hV x).fixingSubgroup) := by
    rw [← quotientFixingSubgroupEquiv_mk τ, ContinuousMulEquiv.symm_apply_apply]
  simp only [cocycleFieldGalEquiv, MulEquiv.trans_apply, ContinuousMulEquiv.toMulEquiv_eq_coe,
    ContinuousMulEquiv.coe_toMulEquiv, h, QuotientGroup.quotientMulEquivOfEq_mk]
  -- Mathlib has no evaluation lemma for `QuotientGroup.quotientKerEquivRange`; on the class of
  -- `τ` it is `QuotientGroup.rangeKerLift`, which evaluates the homomorphism at `τ` by definition.
  rfl

/-- **The universal property of the cocycle field**: for a Galois extension `Ω / F` and a
`T1Space` `V`, an extension `L` of `K` in `Ω` contains `K_x` exactly when the restriction of `x`
vanishes on `Gal(Ω/L)`. -/
theorem cocycleField_le_iff [IsGalois F Ω] [T1Space V] (x : H1 Gal(Ω/F) V)
    {L : IntermediateField K Ω} :
    K.cocycleField hV x ≤ L ↔ ∀ τ ∈ L.fixingSubgroup, K.restrictH1Hom hV x τ = 1 := by
  have : IsGalois K Ω := IsGalois.tower_top_of_isGalois F K Ω
  refine ⟨fun h τ hτ ↦ ?_, fun h ↦ ?_⟩
  · rw [← MonoidHom.mem_ker, ← K.fixingSubgroup_cocycleField hV x]
    exact fixingSubgroup_antitone h hτ
  · rw [← InfiniteGalois.fixedField_fixingSubgroup L]
    exact fixedField_antitone h

/-- For a Galois extension `Ω / F` and a `T1Space` `V`, the cocycle field is `K` itself exactly
when the class restricts to zero on `Gal(Ω/K)`. -/
theorem cocycleField_eq_bot_iff [IsGalois F Ω] [T1Space V] (x : H1 Gal(Ω/F) V) :
    K.cocycleField hV x = ⊥ ↔ explicitRes1 Gal(Ω/F) V K.fixingSubgroup x = 0 := by
  rw [← K.restrictH1Hom_eq_one_iff hV, ← le_bot_iff, cocycleField_le_iff, fixingSubgroup_bot]
  exact ⟨fun h ↦ MonoidHom.ext fun τ ↦ h τ trivial, fun h τ _ ↦ by simp [h]⟩

/-- The zero class cuts out `K` itself, for a Galois extension `Ω / F` and a `T1Space` `V`. -/
@[simp]
theorem cocycleField_zero [IsGalois F Ω] [T1Space V] :
    K.cocycleField hV (0 : H1 Gal(Ω/F) V) = ⊥ :=
  (K.cocycleField_eq_bot_iff hV 0).2 (map_zero _)

/-- For a Galois extension `Ω / F` and a finite `T1Space` `V`, the cocycle field is a finite
extension of `K`. -/
instance finiteDimensional_cocycleField [IsGalois F Ω] [T1Space V] [Finite V]
    (x : H1 Gal(Ω/F) V) : FiniteDimensional K (K.cocycleField hV x) :=
  have : Finite Gal(K.cocycleField hV x / K) :=
    .of_equiv _ (K.cocycleFieldGalEquiv hV x).symm.toEquiv
  IsGalois.finiteDimensional_of_finite K _

/-- **The degree of the cocycle field is the order of the image**: for a Galois extension
`Ω / F` and a finite `T1Space` `V`, `[K_x : K]` is the number of values of `x` on `Gal(Ω/K)`. -/
theorem finrank_cocycleField [IsGalois F Ω] [T1Space V] [Finite V] (x : H1 Gal(Ω/F) V) :
    Module.finrank K (K.cocycleField hV x) = Nat.card (K.restrictH1Hom hV x).range := by
  rw [← IsGalois.card_aut_eq_finrank]
  exact Nat.card_congr (K.cocycleFieldGalEquiv hV x).toEquiv

end IntermediateField
