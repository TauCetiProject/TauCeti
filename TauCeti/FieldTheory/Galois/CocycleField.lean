/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Quotient
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import TauCeti.FieldTheory.Galois.Abelian.Compositum
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.GroupTheory.QuotientGroup.KerEquiv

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
* `IntermediateField.pow_mem_fixingSubgroup_cocycleField`: if `n` kills `V`, then `τ ^ n` fixes
  `K_x` for every `τ ∈ Gal(Ω/K)`.
* `IntermediateField.cocycleField_inf_extendScalars_sup_eq_bot`: for `K / F` normal and an abelian
  normal extension `A / F` (such as the `p`-power cyclotomic extension), if the image of `x` on
  `Gal(Ω/K)` has no nonzero quotient on which `Gal(Ω/F)` acts trivially, then `K_x` meets the
  compositum `K ⊔ A` only in `K`. More generally
  (`IntermediateField.mem_fixingSubgroup_of_le_cocycleField_of_le_sup`), restriction to any
  common subextension of `K_x` and `K ⊔ A` factors through the largest such trivial quotient.

## References

* N. Fakhruddin, C. Khare, S. Patrikis, *Lifting and automorphy of reducible mod `p` Galois
  representations over global fields*, Invent. Math. 228 (2022), 415–492, §1.3, §3 and the proof
  of Lemma 3.7.
-/

public section

open TauCeti TauCeti.ContCohomology
open scoped commutatorElement

namespace IntermediateField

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

/-- On `Gal(Ω/K)` viewed as the fixing subgroup of `K`, the restriction homomorphism is the
continuous homomorphism attached to the restricted class. -/
@[simp]
theorem restrictH1Hom_fixingSubgroupEquiv (x : H1 Gal(Ω/F) V) (σ : K.fixingSubgroup) :
    K.restrictH1Hom hV x (K.fixingSubgroupEquiv σ) =
      Additive.toMul (H1EquivOfSmulEqSelf hV (explicitRes1 Gal(Ω/F) V K.fixingSubgroup x)) σ := by
  simp [restrictH1Hom]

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
  rw [← (H1EquivOfSmulEqSelf hV).map_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ MonoidHom.ext fun τ ↦ ?_⟩
  · apply Additive.toMul.injective
    ext σ
    simpa using DFunLike.congr_fun h (K.fixingSubgroupEquiv σ)
  · obtain ⟨σ, rfl⟩ := K.fixingSubgroupEquiv.surjective τ
    simp [h]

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
    have hτ (v : V) : τ.restrictScalars F • v = v :=
      hV ⟨_, K.restrictScalars_mem_fixingSubgroup τ⟩ v
    rw [inv_inv, hτ, sub_self, zero_add] at hc
    rw [← hc, smul_inv_smul]

/-- **The image of a class on `Gal(Ω/K)` is stable under `Gal(Ω/F)`** when `K / F` is normal:
conjugation by `σ` maps `Gal(Ω/K)` to itself and acts on the values as `σ` acts on `V`. -/
theorem smul_mem_range_restrictH1Hom [Normal F K] (x : H1 Gal(Ω/F) V) (σ : Gal(Ω/F))
    {v : Multiplicative V} (hv : v ∈ (K.restrictH1Hom hV x).range) :
    Multiplicative.ofAdd (σ • Multiplicative.toAdd v) ∈ (K.restrictH1Hom hV x).range := by
  obtain ⟨τ, rfl⟩ := hv
  have hn : σ * τ.restrictScalars F * σ⁻¹ ∈ K.fixingSubgroup :=
    K.fixingSubgroup_normal.conj_mem _ (K.restrictScalars_mem_fixingSubgroup τ) σ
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

/-- An automorphism of `Ω / K`, viewed in `Gal(Ω/F)`, lies in the image of the kernel of the
restriction homomorphism exactly when the restriction of `x` vanishes at it. -/
theorem restrictScalars_mem_map_ker_iff (x : H1 Gal(Ω/F) V) (τ : Gal(Ω/K)) :
    τ.restrictScalars F ∈ (K.restrictH1Hom hV x).ker.map (AlgEquiv.restrictScalarsHom F) ↔
      K.restrictH1Hom hV x τ = 1 :=
  (Subgroup.mem_map_iff_mem (AlgEquiv.restrictScalarsHom_injective F)).trans MonoidHom.mem_ker

/-- For an algebraic extension `Ω / F` and a `T1Space` `V`, the kernel of the restriction
homomorphism, viewed as a subgroup of `Gal(Ω/F)`, is closed: it is cut out by a continuous cocycle
in the closed subgroup `Gal(Ω/K)`. -/
theorem isClosed_map_ker_restrictH1Hom [Algebra.IsAlgebraic F Ω] [T1Space V]
    (x : H1 Gal(Ω/F) V) :
    IsClosed ((K.restrictH1Hom hV x).ker.map (AlgEquiv.restrictScalarsHom F) : Set Gal(Ω/F)) := by
  set χ : K.fixingSubgroup →ₜ* Multiplicative V :=
    Additive.toMul (H1EquivOfSmulEqSelf hV (explicitRes1 Gal(Ω/F) V K.fixingSubgroup x))
  have hK : IsClosed (K.fixingSubgroup : Set Gal(Ω/F)) :=
    have : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.tower_bot F K Ω
    fixingSubgroup_isClosed_of_isAlgebraic K
  -- Mathlib has no `T1Space (Multiplicative _)` instance; `Multiplicative V` is
  -- definitionally `V` as a topological space.
  have : T1Space (Multiplicative V) := ‹T1Space V›
  convert hK.isClosedMap_subtypeVal _ ((isClosed_singleton (x := 1)).preimage χ.continuous) using 1
  ext σ
  refine ⟨fun ⟨τ, hτ, h⟩ ↦ ⟨K.fixingSubgroupEquiv.symm τ, ?_, ?_⟩, fun ⟨n, hn, h⟩ ↦ ?_⟩
  · simpa [χ, ← K.restrictH1Hom_fixingSubgroupEquiv hV x] using hτ
  · simpa using h
  · subst h
    refine ⟨K.fixingSubgroupEquiv n, ?_, K.restrictScalars_fixingSubgroupEquiv n⟩
    simpa [χ] using hn

/-- **The cocycle field is cut out by the kernel**: for a normal extension `Ω / F` and a
`T1Space` `V`, the automorphisms of `Ω / K` fixing `K_x` are exactly those at which the
restriction of `x` vanishes. -/
theorem fixingSubgroup_cocycleField [Normal F Ω] [T1Space V] (x : H1 Gal(Ω/F) V) :
    (K.cocycleField hV x).fixingSubgroup = (K.restrictH1Hom hV x).ker := by
  set H := (K.restrictH1Hom hV x).ker.map (AlgEquiv.restrictScalarsHom F)
  -- An element of `Ω` lies in `K_x` exactly when it is fixed by `H`.
  have hfix (y : Ω) : y ∈ K.cocycleField hV x ↔ y ∈ fixedField H := by
    simp [H, mem_cocycleField_iff, mem_fixedField_iff]
  ext τ
  rw [mem_fixingSubgroup_iff, MonoidHom.mem_ker, ← K.restrictScalars_mem_map_ker_iff hV x,
    ← TauCeti.fixingSubgroup_fixedField (K.isClosed_map_ker_restrictH1Hom hV x),
    mem_fixingSubgroup_iff]
  exact forall_congr' fun y ↦ imp_congr (hfix y) Iff.rfl

/-- `K_x / K` is normal when `Ω / K` is normal. -/
instance normal_cocycleField [Normal K Ω] (x : H1 Gal(Ω/F) V) :
    Normal K (K.cocycleField hV x) :=
  normal_fixedField (K.restrictH1Hom hV x).ker

/-- `K_x / K` is Galois when `Ω / K` is. -/
instance isGalois_cocycleField [IsGalois K Ω] (x : H1 Gal(Ω/F) V) :
    IsGalois K (K.cocycleField hV x) :=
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
  simp only [cocycleFieldGalEquiv, MulEquiv.trans_apply, ContinuousMulEquiv.toMulEquiv_eq_coe,
    ContinuousMulEquiv.coe_toMulEquiv, quotientFixingSubgroupEquiv_symm_restrictNormalHom,
    QuotientGroup.quotientMulEquivOfEq_mk, TauCeti.QuotientGroup.quotientKerEquivRange_apply_mk]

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

/-- The zero class cuts out `K` itself, for a Galois extension `Ω / K`. -/
@[simp]
theorem cocycleField_zero [IsGalois K Ω] :
    K.cocycleField hV (0 : H1 Gal(Ω/F) V) = ⊥ := by
  rw [cocycleField, restrictH1Hom_zero, MonoidHom.ker_one, InfiniteGalois.fixedField_bot]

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

/-- Automorphisms of `Ω / K` at which the restriction of `x` vanishes fix the cocycle field. -/
theorem ker_restrictH1Hom_le_fixingSubgroup_cocycleField (x : H1 Gal(Ω/F) V) :
    (K.restrictH1Hom hV x).ker ≤ (K.cocycleField hV x).fixingSubgroup :=
  (le_fixedField_iff_le_fixingSubgroup _ _).1 le_rfl

/-- **The Galois group of the cocycle field is killed by an exponent of `V`**: if `n • v = 0` for
every `v ∈ V`, then `τ ^ n` fixes `K_x` for every automorphism `τ` of `Ω / K`. -/
theorem pow_mem_fixingSubgroup_cocycleField {n : ℕ} (hn : ∀ v : V, n • v = 0)
    (x : H1 Gal(Ω/F) V) (τ : Gal(Ω/K)) : τ ^ n ∈ (K.cocycleField hV x).fixingSubgroup := by
  refine K.ker_restrictH1Hom_le_fixingSubgroup_cocycleField hV x ?_
  rw [MonoidHom.mem_ker, map_pow, ← ofAdd_toAdd (K.restrictH1Hom hV x τ), ← ofAdd_nsmul, hn,
    ofAdd_zero]

/-! ### Intersection with an abelian compositum -/

variable (A : IntermediateField F Ω)

/-- **Restriction to a common subextension of `K_x` and an abelian compositum factors through the
trivial quotient.** Let `K / F` and `A / F` be normal with `Gal(A/F)` commutative, and let `L` be
an extension of `K` inside both `K_x` and `K ⊔ A`. Then an automorphism `τ` of `Ω / K` fixes `L`
as soon as the value of `x` at `τ` lies in the subgroup generated by the differences
`σ • v - v`, for `σ ∈ Gal(Ω/F)` and `v` a value of `x` on `Gal(Ω/K)`. The quotient of the image by
this subgroup is the largest quotient of the image on which `Gal(Ω/F)` acts trivially. -/
theorem mem_fixingSubgroup_of_le_cocycleField_of_le_sup [Normal F K] [Normal F A]
    [IsMulCommutative Gal(A/F)] (x : H1 Gal(Ω/F) V) {L : IntermediateField K Ω}
    (hLx : L ≤ K.cocycleField hV x) (hLA : L.restrictScalars F ≤ K ⊔ A) {τ : Gal(Ω/K)}
    (hτ : (K.restrictH1Hom hV x τ).toAdd ∈ AddSubgroup.closure (Set.range
      fun p : Gal(Ω/F) × Gal(Ω/K) ↦
        p.1 • (K.restrictH1Hom hV x p.2).toAdd - (K.restrictH1Hom hV x p.2).toAdd)) :
    τ ∈ L.fixingSubgroup := by
  set χ := K.restrictH1Hom hV x
  have hker : χ.ker ≤ L.fixingSubgroup :=
    (K.ker_restrictH1Hom_le_fixingSubgroup_cocycleField hV x).trans (fixingSubgroup_antitone hLx)
  rw [← Subgroup.comap_map_eq_self hker, Subgroup.mem_comap, ← ofAdd_toAdd (χ τ),
    ← Subgroup.mem_toAddSubgroup']
  refine (AddSubgroup.closure_le _).2 ?_ hτ
  rintro _ ⟨⟨σ, τ'⟩, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_toAddSubgroup']
  -- The conjugate `σ τ' σ⁻¹` lies in `Gal(Ω/K)`; its quotient by `τ'` is the commutator
  -- `⁅σ, τ'⁆`, which fixes `K ⊔ A` and hence `L`, and at which `x` takes the value
  -- `σ • x(τ') - x(τ')`.
  have hn : σ * τ'.restrictScalars F * σ⁻¹ ∈ K.fixingSubgroup :=
    K.fixingSubgroup_normal.conj_mem _ (K.restrictScalars_mem_fixingSubgroup τ') σ
  set τ'' := K.fixingSubgroupEquiv ⟨_, hn⟩
  have hτ'' : τ''.restrictScalars F = σ * τ'.restrictScalars F * σ⁻¹ :=
    K.restrictScalars_fixingSubgroupEquiv ⟨_, hn⟩
  refine Subgroup.mem_map.2 ⟨τ'' * τ'⁻¹, fun y ↦ ?_, ?_⟩
  · have hc := (mem_fixingSubgroup_iff _ _).1
      (K.commutatorElement_restrictScalars_mem_fixingSubgroup_sup A σ τ') y (hLA y.property)
    rw [commutatorElement_def, ← hτ''] at hc
    simpa using hc
  · simp [χ, K.restrictH1Hom_apply_eq_smul hV x σ hτ'', sub_eq_add_neg]

/-- **A cocycle field without trivial quotients meets an abelian compositum only in the base.**
Let `K / F` and `A / F` be normal with `Gal(A/F)` commutative (for instance `A` the `p`-power
cyclotomic extension of `F`), and `Ω / K` Galois. If the image of `x` on `Gal(Ω/K)` is generated
by the differences `σ • v - v`, for `σ ∈ Gal(Ω/F)` and `v` in the image, i.e. the image has no
nonzero quotient on which `Gal(Ω/F)` acts trivially, then every extension of `K` inside both `K_x`
and `K ⊔ A` is `K` itself. -/
theorem eq_bot_of_le_cocycleField_of_le_sup [IsGalois K Ω] [Normal F K] [Normal F A]
    [IsMulCommutative Gal(A/F)] (x : H1 Gal(Ω/F) V)
    (hx : ∀ τ : Gal(Ω/K), (K.restrictH1Hom hV x τ).toAdd ∈ AddSubgroup.closure (Set.range
      fun p : Gal(Ω/F) × Gal(Ω/K) ↦
        p.1 • (K.restrictH1Hom hV x p.2).toAdd - (K.restrictH1Hom hV x p.2).toAdd))
    {L : IntermediateField K Ω} (hLx : L ≤ K.cocycleField hV x)
    (hLA : L.restrictScalars F ≤ K ⊔ A) : L = ⊥ := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup L, ← InfiniteGalois.fixedField_bot]
  congr 1
  exact eq_top_iff.2 fun τ _ ↦ K.mem_fixingSubgroup_of_le_cocycleField_of_le_sup hV A x hLx hLA
    (hx τ)

/-- **The intersection of a cocycle field with an abelian compositum.** Let `K / F` and `A / F` be
normal with `Gal(A/F)` commutative, and `Ω / K` Galois. If the image of `x` on `Gal(Ω/K)` has no
nonzero quotient on which `Gal(Ω/F)` acts trivially, then `K_x ∩ (K ⊔ A) = K`. For `A` the
`p`-power cyclotomic extension of `F`, this says that `K_x` meets `K(μ_{p^∞})` only in `K`. -/
theorem cocycleField_inf_extendScalars_sup_eq_bot [IsGalois K Ω] [Normal F K] [Normal F A]
    [IsMulCommutative Gal(A/F)] (x : H1 Gal(Ω/F) V)
    (hx : ∀ τ : Gal(Ω/K), (K.restrictH1Hom hV x τ).toAdd ∈ AddSubgroup.closure (Set.range
      fun p : Gal(Ω/F) × Gal(Ω/K) ↦
        p.1 • (K.restrictH1Hom hV x p.2).toAdd - (K.restrictH1Hom hV x p.2).toAdd)) :
    K.cocycleField hV x ⊓ extendScalars (le_sup_left : K ≤ K ⊔ A) = ⊥ :=
  K.eq_bot_of_le_cocycleField_of_le_sup hV A x hx inf_le_left
    ((le_extendScalars_iff _ _).1 inf_le_right)

end IntermediateField
