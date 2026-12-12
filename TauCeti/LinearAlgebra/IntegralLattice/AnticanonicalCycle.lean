/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.RadicalQuotient
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.BilinearForm.Modular
import TauCeti.LinearAlgebra.IntegralLattice.Gram
import TauCeti.LinearAlgebra.IntegralLattice.Index
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isometry
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Anticanonical cycles in unimodular integral lattices

For a cycle `D : ZMod n → L` (`n ≥ 1`) with `D_i · D_j = -2 [i = j] + [j = i + 1] + [j = i - 1]`
and primitive sum `δ = ∑ i, D_i`, this module proves `ℤ`-linear independence (`M`), identifies
`Mbar ≅ -A_{n-1}` inside `E = δ^⊥ / ℤδ` (unimodular of rank `rank L - 2` when `L` is unimodular),
shows `R = K / ℤδ = Mbar^⊥` is nondegenerate, and proves `disc(Mbar^sat) · s² = n`, `s² ∣ n`, and
`s = #Tor(L / M)` (under unimodularity).
-/

public section

open Module Submodule TensorProduct

namespace TauCeti.IntegralLattice

universe u

section Unbundled

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

private theorem exists_zsmul_eq_tmul (N : IntegralLattice V) (S : Submodule ℤ N) (a : ℚ ⊗[ℤ] S) :
    ∃ k : ℤ, k ≠ 0 ∧ ∃ s : S, (k : ℚ) • N.restrictMap S a = (s : N).val := by
  obtain ⟨k, hk, hka⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem ℚ
    (N.restrict S).carrier Submodule.IsFullLattice.span_eq_top a
  obtain ⟨s, hs⟩ := (mem_restrict_carrier_iff _ _ _).mp hka
  exact ⟨k, hk, s, by
    rw [← LinearMap.map_smul, Int.cast_smul_eq_zsmul, ← hs, restrictMap_tmul, one_smul]⟩

private theorem sum_zmod_eq_add_last {M : Type*} [AddCommMonoid M] {n : ℕ} [NeZero n]
    (f : ZMod n → M) :
    ∑ i : ZMod n, f i =
      (∑ k : Fin (n - 1), f (k.val : ZMod n)) + f ((n - 1 : ℕ) : ZMod n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    rw [← Equiv.sum_comp (ZMod.finEquiv (m + 1)).toEquiv f, Fin.sum_univ_castSucc]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦
        congrArg f (ZMod.natCast_zmod_val (ZMod.finEquiv (m + 1) k.castSucc)).symm
    · exact congrArg f (ZMod.natCast_zmod_val (ZMod.finEquiv (m + 1) (Fin.last m))).symm

/-- The quadratic form of a cycle with `D_i · D_j = -2 [i = j] + [j = i + 1] + [j = i - 1]`
is `-∑ i, (c i - c (i + 1)) ^ 2`. -/
theorem integralForm_sum_cycle_eq_neg_sum_sq (L : IntegralLattice V) {n : ℕ} [NeZero n]
    {D : ZMod n → L}
    (hD : ∀ i j : ZMod n, L.integralForm (D i) (D j) =
      -2 * (if i = j then 1 else 0) + (if j = i + 1 then 1 else 0) +
        (if j = i - 1 then 1 else 0))
    (c : ZMod n → ℤ) :
    L.integralForm (∑ i, c i • D i) (∑ i, c i • D i) =
      -∑ i : ZMod n, (c i - c (i + 1)) ^ 2 := by
  classical
  have hL : L.integralForm (∑ i, c i • D i) (∑ j, c j • D j) =
      ∑ i : ZMod n, (-2 * c i ^ 2 + c i * c (i + 1) + c i * c (i - 1)) := by
    rw [map_sum L.integralForm, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul L.integralForm, LinearMap.smul_apply, smul_eq_mul, map_sum]
    simp only [map_zsmul, smul_eq_mul, hD, mul_add, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  have hshift : ∑ i : ZMod n, c i * c (i - 1) = ∑ i : ZMod n, c (i + 1) * c i := by
    simpa [add_sub_cancel_right] using
      (Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun i : ZMod n ↦ c i * c (i - 1)).symm
  have hsq : ∑ i : ZMod n, c (i + 1) ^ 2 = ∑ i : ZMod n, c i ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun i : ZMod n ↦ c i ^ 2
  have hcomm : ∑ i : ZMod n, c (i + 1) * c i = ∑ i : ZMod n, c i * c (i + 1) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp only [hL, Finset.sum_add_distrib, sub_sq, Finset.sum_sub_distrib, hshift, hcomm, hsq,
    ← Finset.mul_sum, mul_assoc]; ring

/-- A cycle of vectors with `D_i · D_j = -2 [i = j] + [j = i + 1] + [j = i - 1]` and nonzero sum
is linearly independent over `ℤ`. -/
theorem linearIndependent_of_cycle_integralForm (L : IntegralLattice V) {n : ℕ} [NeZero n]
    {D : ZMod n → L}
    (hD : ∀ i j : ZMod n, L.integralForm (D i) (D j) =
      -2 * (if i = j then 1 else 0) + (if j = i + 1 then 1 else 0) +
        (if j = i - 1 then 1 else 0))
    (hsum : ∑ i : ZMod n, D i ≠ 0) : LinearIndependent ℤ D := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  have hq := L.integralForm_sum_cycle_eq_neg_sum_sq hD c
  rw [hc, map_zero, eq_comm, neg_eq_zero] at hq
  have hstep : ∀ i : ZMod n, c i = c (i + 1) := fun i ↦ sub_eq_zero.mp <| sq_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hq i (Finset.mem_univ i)
  have hconst : ∀ k : ℕ, c k = c 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => simpa [Nat.cast_add, Nat.cast_one] using (hstep k).symm.trans ih
  have hall : ∀ i : ZMod n, c i = c 0 := fun i ↦ by
    simpa only [ZMod.natCast_zmod_val] using hconst i.val
  have hsmul : c 0 • ∑ i : ZMod n, D i = 0 := by
    rw [Finset.smul_sum, ← hc]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hall i]
  intro i; rw [hall i, (smul_eq_zero.mp hsmul).resolve_right hsum]

end Unbundled

/-! ## The bundled anticanonical cycle structure -/

/-- A cycle of `n ≥ 1` vectors `D_i` in an integral lattice `L` with
`D_i · D_j = -2 [i = j] + [j = i + 1] + [j = i - 1]` and primitive sum `δ = ∑ i, D_i`. -/
@[ext]
structure AnticanonicalCycle {V : Type u} [AddCommGroup V] [Module ℚ V]
    (L : IntegralLattice V) (n : ℕ) [NeZero n] where
  /-- The components `D_i` indexed cyclically by `ZMod n`. -/
  comp : ZMod n → L
  /-- The cycle intersection pairing. -/
  integralForm_comp : ∀ i j : ZMod n, L.integralForm (comp i) (comp j) =
    -2 * (if i = j then 1 else 0) + (if j = i + 1 then 1 else 0) +
      (if j = i - 1 then 1 else 0)
  /-- The sum of the cycle components is primitive in `L`. -/
  isPrimitive_sum : IsPrimitive (∑ i : ZMod n, comp i)

namespace AnticanonicalCycle

variable {V : Type u} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V} {n : ℕ} [NeZero n]

/-- Construct an `AnticanonicalCycle` from the rational pairing formula and primitivity. -/
def ofRationalForm (D : ZMod n → L)
    (hD : ∀ i j : ZMod n, L (D i) (D j) = (-2 : ℚ) * (if i = j then 1 else 0) +
      (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0))
    (hprim : ∀ (k : ℤ) (y : L), (∑ i : ZMod n, D i) = k • y → IsUnit k) :
    AnticanonicalCycle L n where
  comp := D
  integralForm_comp i j := Int.cast_injective (α := ℚ) <| by
    rw [L.integralForm_cast]; simpa [coe_form_apply] using hD i j
  isPrimitive_sum := by
    have hne : (∑ i : ZMod n, D i) ≠ 0 := fun h0 ↦ by simpa using hprim 0 0 (by simp [h0])
    obtain ⟨d, p, _, hp, hdp⟩ := exists_eq_zsmul_isPrimitive hne
    simpa [hdp, (Int.isUnit_iff.mp (hprim d p hdp)).resolve_right (by omega)] using hp

variable (C : AnticanonicalCycle L n)

/-- The null vector `δ = ∑ i, D_i` of the cycle. -/
def nullVector : L := ∑ i : ZMod n, C.comp i
/-- The sublattice `M = ∑ ℤ D_i` spanned by the cycle components. -/
def cycleSubmodule : Submodule ℤ L := Submodule.span ℤ (Set.range C.comp)
/-- The orthogonal complement `K = M^⊥` of the cycle sublattice in `L`. -/
noncomputable def orthogonalSubmodule : Submodule ℤ L := L.integralForm.orthogonal C.cycleSubmodule
/-- The orthogonal complement `δ^⊥` of the null vector in `L`. -/
noncomputable def nullOrthogonal : Submodule ℤ L := L.integralForm.orthogonal (ℤ ∙ C.nullVector)

@[simp] theorem mem_nullOrthogonal_iff (x : L) :
    x ∈ C.nullOrthogonal ↔ L.integralForm C.nullVector x = 0 := by
  rw [nullOrthogonal, LinearMap.BilinForm.orthogonal, Submodule.orthogonalBilin_span_singleton,
    LinearMap.mem_ker]

@[simp] theorem mem_orthogonalSubmodule_iff (x : L) :
    x ∈ C.orthogonalSubmodule ↔ ∀ i : ZMod n, L.integralForm (C.comp i) x = 0 := by
  rw [orthogonalSubmodule, cycleSubmodule, LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun h i ↦ h (C.comp i) (Submodule.subset_span ⟨i, rfl⟩), fun h y hy ↦ ?_⟩
  refine Submodule.span_induction (fun z ⟨i, hi⟩ ↦ hi ▸ h i) (by simp)
    (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun r a _ ha ↦ by simp [ha]) hy

@[simp] theorem integralForm_comp_nullVector (i : ZMod n) :
    L.integralForm (C.comp i) C.nullVector = 0 := by
  rw [nullVector, map_sum]
  simp only [C.integralForm_comp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

@[simp] theorem integralForm_nullVector_comp (i : ZMod n) :
    L.integralForm C.nullVector (C.comp i) = 0 := by
  rw [L.isSymm_integralForm.eq, C.integralForm_comp_nullVector]

@[simp] theorem integralForm_nullVector_self : L.integralForm C.nullVector C.nullVector = 0 := by
  rw [nullVector, LinearMap.map_sum₂]
  exact Finset.sum_eq_zero fun _ _ ↦ C.integralForm_comp_nullVector _

@[simp] theorem integralNorm_nullVector : L.integralNorm C.nullVector = 0 := by
  rw [integralNorm_apply, C.integralForm_nullVector_self]

@[simp] theorem nullVector_mem_cycleSubmodule : C.nullVector ∈ C.cycleSubmodule :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩

theorem comp_mem_nullOrthogonal (i : ZMod n) : C.comp i ∈ C.nullOrthogonal :=
  (C.mem_nullOrthogonal_iff _).mpr (C.integralForm_nullVector_comp i)

/-- `M ≤ δ^⊥`. -/
theorem cycleSubmodule_le_nullOrthogonal : C.cycleSubmodule ≤ C.nullOrthogonal :=
  Submodule.span_le.mpr (Set.range_subset_iff.mpr C.comp_mem_nullOrthogonal)

theorem nullVector_mem_orthogonalSubmodule : C.nullVector ∈ C.orthogonalSubmodule :=
  (C.mem_orthogonalSubmodule_iff _).mpr C.integralForm_comp_nullVector

theorem nullVector_mem_nullOrthogonal : C.nullVector ∈ C.nullOrthogonal :=
  C.cycleSubmodule_le_nullOrthogonal C.nullVector_mem_cycleSubmodule

/-- `K ≤ δ^⊥`. -/
theorem orthogonalSubmodule_le_nullOrthogonal : C.orthogonalSubmodule ≤ C.nullOrthogonal :=
  fun x hx ↦ (C.mem_nullOrthogonal_iff x).mpr <| by
    rw [nullVector, LinearMap.map_sum₂]
    exact Finset.sum_eq_zero fun i _ ↦ (C.mem_orthogonalSubmodule_iff x).mp hx i

/-- The components `D_i` are linearly independent over `ℤ`. -/
theorem linearIndependent_comp : LinearIndependent ℤ C.comp :=
  L.linearIndependent_of_cycle_integralForm C.integralForm_comp C.isPrimitive_sum.ne_zero

/-- The cycle sublattice `M` has rank `n`. -/
@[simp] theorem finrank_cycleSubmodule : Module.finrank ℤ C.cycleSubmodule = n := by
  have hb := Basis.span C.linearIndependent_comp
  rw [← show C.cycleSubmodule = Submodule.span ℤ (Set.range C.comp) from rfl] at hb
  rw [Module.finrank_eq_card_basis hb, ZMod.card]

/-! ## The quotient lattice `E = δ^⊥ / ℤδ` -/

/-- The quotient lattice `E = δ^⊥ / ℤδ`, the radical quotient of the restriction to `δ^⊥`. -/
noncomputable abbrev quotientLattice :
    IntegralLattice ((ℚ ⊗[ℤ] C.nullOrthogonal) ⧸ (L.restrict C.nullOrthogonal).radical) :=
  (L.restrict C.nullOrthogonal).radicalQuotient

/-- The quotient map `δ^⊥ →ₗ[ℤ] E`. -/
noncomputable def quotientMap : C.nullOrthogonal →ₗ[ℤ] C.quotientLattice :=
  (L.restrict C.nullOrthogonal).radicalQuotientMap.comp
    (L.restrictCarrierEquiv C.nullOrthogonal).toLinearMap

theorem quotientMap_surjective : Function.Surjective C.quotientMap :=
  (L.restrict C.nullOrthogonal).radicalQuotientMap_surjective.comp
    (L.restrictCarrierEquiv C.nullOrthogonal).surjective

@[simp] theorem integralForm_quotientMap (x y : C.nullOrthogonal) :
    C.quotientLattice.integralForm (C.quotientMap x) (C.quotientMap y) = L.integralForm x y := by
  rw [quotientMap, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    integralForm_radicalQuotientMap, integralForm_restrictCarrierEquiv]

@[simp] theorem integralNorm_quotientMap (x : C.nullOrthogonal) :
    C.quotientLattice.integralNorm (C.quotientMap x) = L.integralNorm x := by
  simp only [integralNorm_apply, integralForm_quotientMap]

@[simp] theorem quotientMap_nullVector :
    C.quotientMap ⟨C.nullVector, C.nullVector_mem_nullOrthogonal⟩ = 0 := by
  rw [quotientMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    radicalQuotientMap_eq_zero_iff, mem_radical_iff]
  intro y; refine TensorProduct.inductionOn y (fun q z ↦ ?_)
    (fun a b ha hb ↦ by rw [map_add, ha, hb, add_zero])
  rw [coe_restrictCarrierEquiv_apply, L.restrict_form, LinearMap.BilinForm.baseChange_tmul,
    LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
    (C.mem_nullOrthogonal_iff z).mp z.property, zero_smul]

instance instIsNondegenerateQuotientLattice : C.quotientLattice.IsNondegenerate :=
  ⟨(L.restrict C.nullOrthogonal).nondegenerate_radicalQuotient⟩

/-- If every vector in `δ^⊥` has even norm in `L`, then `E` is even. -/
theorem isEven_quotientLattice (heven : ∀ x ∈ C.nullOrthogonal, Even (L.integralNorm x)) :
    C.quotientLattice.IsEven :=
  ((L.isEven_restrict_iff C.nullOrthogonal).mpr fun x ↦ heven x x.property).radicalQuotient

private theorem pair_gram {e : L} (he : L.integralForm C.nullVector e = 1) (i j : Fin 2) :
    L.integralForm (![C.nullVector, e] i) (![C.nullVector, e] j) =
      1 * !![0, 1; 1, L.integralForm e e] i j := by
  have hsymm : L.integralForm e C.nullVector = 1 := (L.isSymm_integralForm.eq _ _).trans he
  fin_cases i <;> fin_cases j <;>
    simp [C.integralForm_nullVector_self, show L.integralForm C.nullVector e = 1 from he, hsymm]

private theorem bijective_restrict_span_pair {e : L} (he : L.integralForm C.nullVector e = 1) :
    Function.Bijective (L.integralForm.restrict (span ℤ (Set.range ![C.nullVector, e]))) :=
  (LinearMap.BilinForm.isModular_one_iff.mp
    (LinearMap.BilinForm.isModular_restrict_span_range (one_mem _) (C.pair_gram he)
      (by simp [Matrix.det_fin_two_of]))).bijective_left

private theorem orthogonal_pair_le_nullOrthogonal (e : L) :
    L.integralForm.orthogonal (span ℤ (Set.range ![C.nullVector, e])) ≤ C.nullOrthogonal :=
  fun x hx ↦ (C.mem_nullOrthogonal_iff x).mpr
    ((LinearMap.BilinForm.mem_orthogonal_iff.mp hx) _ (subset_span ⟨0, rfl⟩))

private theorem sub_smul_nullVector_mem_orthogonal_pair {e : L}
    (he : L.integralForm C.nullVector e = 1) {x : L} (hx : x ∈ C.nullOrthogonal) :
    x - L.integralForm e x • C.nullVector ∈
      L.integralForm.orthogonal (span ℤ (Set.range ![C.nullVector, e])) := by
  refine (LinearMap.BilinForm.mem_orthogonal_iff).mpr fun z hz ↦ ?_
  have h_pair : ∀ i : Fin 2,
      L.integralForm (![C.nullVector, e] i) (x - L.integralForm e x • C.nullVector) = 0 := by
    intro i; fin_cases i
    · simp [(C.mem_nullOrthogonal_iff x).mp hx, C.integralForm_nullVector_self]
    · simp [L.isSymm_integralForm.eq e C.nullVector, he]
  exact Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ h_pair i) (by simp)
    (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hz

private theorem injective_quotientMap_perp (hL : L.IsUnimodular) {e : L}
    (he : L.integralForm C.nullVector e = 1) :
    Function.Injective
      (C.quotientMap.comp (Submodule.inclusion (C.orthogonal_pair_le_nullOrthogonal e))) := by
  refine (LinearMap.ker_eq_bot).mp (eq_bot_iff.mpr fun ⟨x, hxP⟩ hfx ↦ ?_)
  have hrad : (L.restrictCarrierEquiv C.nullOrthogonal
      ⟨x, C.orthogonal_pair_le_nullOrthogonal e hxP⟩ :
      ℚ ⊗[ℤ] C.nullOrthogonal) ∈ (L.restrict C.nullOrthogonal).radical :=
    (radicalQuotientMap_eq_zero_iff _ _).mp hfx
  have hx_pair : L.integralForm x e = 0 := (L.isSymm_integralForm.eq _ _).trans
    ((LinearMap.BilinForm.mem_orthogonal_iff.mp hxP) _ (subset_span ⟨1, rfl⟩))
  exact Subtype.ext <| ((nondegenerate_integralForm_iff L).mpr hL.nondegenerate).1 x fun y ↦
    Int.cast_injective (α := ℚ) <| by
      have hy' : y - L.integralForm C.nullVector y • e ∈ C.nullOrthogonal :=
        (C.mem_nullOrthogonal_iff _).mpr <| by simp [he]
      have hmem := (mem_radical_iff (L.restrict C.nullOrthogonal) _).mp hrad
        (L.restrictCarrierEquiv C.nullOrthogonal ⟨_, hy'⟩)
      rw [← integralForm_cast, integralForm_restrictCarrierEquiv] at hmem
      rw [integralForm_cast, Int.cast_zero]; simpa [hx_pair] using hmem

private noncomputable def perpQuotientEquiv (hL : L.IsUnimodular) {e : L}
    (he : L.integralForm C.nullVector e = 1) :
    L.integralForm.orthogonal (span ℤ (Set.range ![C.nullVector, e])) ≃ₗ[ℤ] C.quotientLattice := by
  refine LinearEquiv.ofBijective
    (C.quotientMap.comp (Submodule.inclusion (C.orthogonal_pair_le_nullOrthogonal e)))
    ⟨C.injective_quotientMap_perp hL he, fun q ↦ ?_⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := C.quotientMap_surjective q
  refine ⟨⟨_, C.sub_smul_nullVector_mem_orthogonal_pair he hx⟩, ?_⟩
  change C.quotientMap (⟨x, hx⟩ -
    L.integralForm e x • ⟨C.nullVector, C.nullVector_mem_nullOrthogonal⟩) = _
  rw [map_sub, map_zsmul, C.quotientMap_nullVector, smul_zero, sub_zero]

private noncomputable def perpQuotientIsometry (hL : L.IsUnimodular) {e : L}
    (he : L.integralForm C.nullVector e = 1) :
    Isometry
      (ofIntegralForm (L.integralForm.restrict (L.integralForm.orthogonal
        (span ℤ (Set.range ![C.nullVector, e])))) (L.isSymm_integralForm.restrict _))
      C.quotientLattice := by
  refine Isometry.ofCarrierEquiv
    ((ofIntegralForm.carrierEquiv _ _).symm.trans (C.perpQuotientEquiv hL he)) fun x y ↦ ?_
  obtain ⟨x', rfl⟩ := (ofIntegralForm.carrierEquiv _ _).surjective x
  obtain ⟨y', rfl⟩ := (ofIntegralForm.carrierEquiv _ _).surjective y
  rw [ofIntegralForm.integralForm_carrierEquiv, LinearMap.BilinForm.restrict_apply,
    LinearMap.domRestrict_apply]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact C.integralForm_quotientMap ⟨x'.val, C.orthogonal_pair_le_nullOrthogonal e x'.property⟩
    ⟨y'.val, C.orthogonal_pair_le_nullOrthogonal e y'.property⟩

/-- When `L` is unimodular, the kernel of `quotientMap : δ^⊥ → E` is `ℤ δ`. -/
theorem ker_quotientMap (hL : L.IsUnimodular) :
    LinearMap.ker C.quotientMap = (ℤ ∙ C.nullVector).comap C.nullOrthogonal.subtype := by
  obtain ⟨e, he⟩ := hL.exists_integralForm_eq_one C.isPrimitive_sum
  ext ⟨x, hx⟩
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.mem_span_singleton]
  refine ⟨fun hqx ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · have hfy : C.perpQuotientEquiv hL he
        ⟨x - L.integralForm e x • C.nullVector,
          C.sub_smul_nullVector_mem_orthogonal_pair he hx⟩ = 0 := by
      change C.quotientMap (⟨x, hx⟩ -
        L.integralForm e x • ⟨C.nullVector, C.nullVector_mem_nullOrthogonal⟩) = 0
      rw [map_sub, map_zsmul, hqx, C.quotientMap_nullVector, smul_zero, sub_zero]
    have hy0 := Subtype.ext_iff.mp
      ((C.perpQuotientEquiv hL he).injective (hfy.trans (map_zero _).symm))
    exact ⟨L.integralForm e x, (sub_eq_zero.mp hy0).symm⟩
  · rw [show (⟨x, hx⟩ : C.nullOrthogonal) = k • ⟨C.nullVector, C.nullVector_mem_nullOrthogonal⟩
      from Subtype.ext hk.symm, map_zsmul, C.quotientMap_nullVector, smul_zero]

/-- A vector of `δ^⊥` maps to zero in `E` if and only if it is an integer multiple of `δ`. -/
theorem quotientMap_eq_zero_iff (hL : L.IsUnimodular) (x : C.nullOrthogonal) :
    C.quotientMap x = 0 ↔ (x : L) ∈ ℤ ∙ C.nullVector := by
  simpa only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype] using
    SetLike.ext_iff.mp (C.ker_quotientMap hL) x

/-- When `L` is unimodular, the quotient lattice `E = δ^⊥ / ℤδ` is unimodular. -/
theorem isUnimodular_quotientLattice (hL : L.IsUnimodular) : C.quotientLattice.IsUnimodular := by
  obtain ⟨e, he⟩ := hL.exists_integralForm_eq_one C.isPrimitive_sum
  have hsplit := L.orthogonalSplittingIsometry (span ℤ (Set.range ![C.nullVector, e]))
    (C.bijective_restrict_span_pair he)
  exact (C.perpQuotientIsometry hL he).isUnimodular_iff.mp
    ((isUnimodular_orthogonalSum_iff _ _).mp (hsplit.isUnimodular_iff.mpr hL)).2

/-- When `L` is unimodular, `rank E + 2 = rank L`. -/
theorem finrank_quotientLattice_add_two (hL : L.IsUnimodular) :
    Module.finrank ℤ C.quotientLattice + 2 = Module.finrank ℤ L := by
  obtain ⟨e, he⟩ := hL.exists_integralForm_eq_one C.isPrimitive_sum
  let P := span ℤ (Set.range ![C.nullVector, e])
  have hsum :=
    (L.orthogonalSplittingIsometry P (C.bijective_restrict_span_pair he)).finrank_carrier_eq
  rw [finrank_orthogonalSum, ← (C.perpQuotientIsometry hL he).symm.finrank_carrier_eq] at hsum
  have hlin := LinearMap.BilinForm.linearIndependent_of_isUnit_det (one_mem _) (C.pair_gram he)
    (by simp [Matrix.det_fin_two_of])
  have hP_rank : Module.finrank ℤ (ofIntegralForm (L.integralForm.restrict P)
      (L.isSymm_integralForm.restrict P)) = 2 := by
    rw [← (ofIntegralForm.carrierEquiv _ _).finrank_eq,
      Module.finrank_eq_card_basis (Basis.span hlin), Fintype.card_fin]
  omega

/-! ## The cycle sublattice `Mbar ≅ A_{n-1}(-1)` and its orthogonal complement `R = K / ℤδ` -/

/-- The image `Dbar_i` of the `i`-th cycle component in `E`. -/
noncomputable def quotientComp (i : ZMod n) : C.quotientLattice :=
  C.quotientMap ⟨C.comp i, C.comp_mem_nullOrthogonal i⟩

@[simp] theorem sum_quotientComp : ∑ i : ZMod n, C.quotientComp i = 0 := by
  have hsum : (∑ i : ZMod n, (⟨C.comp i, C.comp_mem_nullOrthogonal i⟩ : C.nullOrthogonal)) =
      ⟨C.nullVector, C.nullVector_mem_nullOrthogonal⟩ := Subtype.ext (by simp [nullVector])
  rw [show (∑ i : ZMod n, C.quotientComp i) =
    C.quotientMap (∑ i : ZMod n, ⟨C.comp i, C.comp_mem_nullOrthogonal i⟩) from
      (map_sum C.quotientMap _ _).symm, hsum, C.quotientMap_nullVector]

@[simp] theorem integralForm_quotientComp (i j : ZMod n) :
    C.quotientLattice.integralForm (C.quotientComp i) (C.quotientComp j) =
      L.integralForm (C.comp i) (C.comp j) := C.integralForm_quotientMap _ _

/-- The sublattice `Mbar = ∑ ℤ Dbar_i` inside `E`. -/
noncomputable def quotientCycle : Submodule ℤ C.quotientLattice :=
  Submodule.span ℤ (Set.range C.quotientComp)

/-- `Mbar` is the image of `M` under `quotientMap`. -/
theorem quotientCycle_eq_map :
    C.quotientCycle = (C.cycleSubmodule.comap C.nullOrthogonal.subtype).map C.quotientMap := by
  apply le_antisymm
  · rw [quotientCycle, Submodule.span_le]; rintro _ ⟨i, rfl⟩
    exact ⟨⟨C.comp i, C.comp_mem_nullOrthogonal i⟩, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  · rintro _ ⟨⟨x, hx⟩, hxm, rfl⟩
    change x ∈ C.cycleSubmodule at hxm
    rw [cycleSubmodule, Submodule.mem_span_range_iff_exists_fun] at hxm; obtain ⟨c, rfl⟩ := hxm
    rw [show (⟨∑ i : ZMod n, c i • C.comp i, hx⟩ : C.nullOrthogonal) =
        ∑ i : ZMod n, c i • ⟨C.comp i, C.comp_mem_nullOrthogonal i⟩ from Subtype.ext (by simp),
      map_sum]
    exact Submodule.sum_mem _ fun i _ ↦ by
      rw [map_zsmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private noncomputable def quotientCycleVec (k : Fin (n - 1)) : C.quotientCycle :=
  ⟨C.quotientComp (k.val : ZMod n), Submodule.subset_span ⟨_, rfl⟩⟩

private theorem gram_quotientCycleVec (i j : Fin (n - 1)) :
    (C.quotientLattice.restrict C.quotientCycle).integralForm
        ((C.quotientLattice.restrictCarrierEquiv C.quotientCycle) (C.quotientCycleVec i))
        ((C.quotientLattice.restrictCarrierEquiv C.quotientCycle) (C.quotientCycleVec j)) =
      (-CartanMatrix.A (n - 1)) i j := by
  rw [integralForm_restrictCarrierEquiv, quotientCycleVec, quotientCycleVec,
    C.integralForm_quotientComp, C.integralForm_comp]
  have heq : ((i.val : ZMod n) = (j.val : ZMod n)) ↔ i = j := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Fin.ext_iff]
  have hsucc : ((j.val : ZMod n) = (i.val : ZMod n) + 1) ↔ i.val + 1 = j.val := by
    rw [show (i.val : ZMod n) + 1 = ((i.val + 1 : ℕ) : ZMod n) by push_cast; rfl,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      eq_comm]
  have hpred : ((j.val : ZMod n) = (i.val : ZMod n) - 1) ↔ j.val + 1 = i.val := by
    rw [eq_sub_iff_add_eq, show (j.val : ZMod n) + 1 = ((j.val + 1 : ℕ) : ZMod n) by push_cast; rfl,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [Matrix.neg_apply, CartanMatrix.A, Matrix.of_apply, heq, hsucc, hpred]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases h1 : i.val + 1 = j.val
    · simp [hij, h1, show ¬ j.val + 1 = i.val by omega]
    · by_cases h2 : j.val + 1 = i.val <;> simp [hij, h1, h2]

private theorem linearIndependent_quotientCycleVec :
    LinearIndependent ℤ (fun k : Fin (n - 1) ↦
      (C.quotientLattice.restrictCarrierEquiv C.quotientCycle) (C.quotientCycleVec k)) := by
  classical
  refine (C.quotientLattice.restrict C.quotientCycle).integralForm.linearIndependent_of_det_ne_zero
    ?_
  have hmat : (Matrix.of fun x y : Fin (n - 1) ↦
      (C.quotientLattice.restrict C.quotientCycle).integralForm
        ((C.quotientLattice.restrictCarrierEquiv C.quotientCycle) (C.quotientCycleVec x))
        ((C.quotientLattice.restrictCarrierEquiv C.quotientCycle) (C.quotientCycleVec y))) =
      -CartanMatrix.A (n - 1) := by ext i j; exact C.gram_quotientCycleVec i j
  rw [hmat, Matrix.det_neg, CartanMatrix.A_det, Fintype.card_fin,
    show ((n - 1 : ℕ) : ℤ) + 1 = n by exact_mod_cast Nat.sub_add_cancel (NeZero.pos n)]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast NeZero.ne n)

private theorem span_quotientCycleVec_eq_top :
    Submodule.span ℤ (Set.range C.quotientCycleVec) = ⊤ := by
  have hcomp : ∀ i : ZMod n,
      (⟨C.quotientComp i, Submodule.subset_span ⟨i, rfl⟩⟩ : C.quotientCycle) ∈
        Submodule.span ℤ (Set.range C.quotientCycleVec) := fun i ↦ by
    by_cases hi : i.val < n - 1
    · exact Submodule.subset_span ⟨⟨i.val, hi⟩, Subtype.ext (by simp [quotientCycleVec])⟩
    · have hlast : i = ((n - 1 : ℕ) : ZMod n) := by
        have hlt : i.val < n := ZMod.val_lt i
        rw [← ZMod.natCast_zmod_val i, show i.val = n - 1 by omega]
      have hsplit := sum_zmod_eq_add_last C.quotientComp
      rw [C.sum_quotientComp] at hsplit
      rw [show (⟨C.quotientComp i, Submodule.subset_span ⟨i, rfl⟩⟩ : C.quotientCycle) =
          -∑ k : Fin (n - 1), C.quotientCycleVec k from Subtype.ext <| by
        simpa [quotientCycleVec, hlast] using eq_neg_of_add_eq_zero_right hsplit.symm]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span ⟨k, rfl⟩)
  rw [eq_top_iff']; rintro ⟨x, hx⟩
  rw [quotientCycle, Submodule.mem_span_range_iff_exists_fun] at hx; obtain ⟨c, rfl⟩ := hx
  rw [show (⟨∑ i : ZMod n, c i • C.quotientComp i, Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ : C.quotientCycle) =
      ∑ i : ZMod n, c i • ⟨C.quotientComp i, Submodule.subset_span ⟨i, rfl⟩⟩ from
    Subtype.ext (by simp)]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hcomp i)

/-- The `ℤ`-basis `Dbar_0, …, Dbar_{n-2}` of the restricted lattice `Mbar`. -/
noncomputable def quotientCycleBasis :
    Basis (Fin (n - 1)) ℤ (C.quotientLattice.restrict C.quotientCycle) :=
  Basis.mk C.linearIndependent_quotientCycleVec <| by
    rw [top_le_iff, eq_top_iff']; intro x
    obtain ⟨y, rfl⟩ := (C.quotientLattice.restrictCarrierEquiv C.quotientCycle).surjective x
    have hy := C.span_quotientCycleVec_eq_top ▸ Submodule.mem_top (x := y)
    rw [Submodule.mem_span_range_iff_exists_fun] at hy ⊢; obtain ⟨c, hc⟩ := hy
    let e := (C.quotientLattice.restrictCarrierEquiv C.quotientCycle).toLinearMap
    exact ⟨c, by change ∑ i, c i • e (C.quotientCycleVec i) = e y; rw [← hc, map_sum]; simp⟩

theorem coe_quotientCycleBasis (k : Fin (n - 1)) :
    ((C.quotientCycleBasis k : C.quotientLattice.restrict C.quotientCycle) :
      ℚ ⊗[ℤ] C.quotientCycle) =
      1 ⊗ₜ[ℤ] (⟨C.quotientComp (k.val : ZMod n),
        by exact Submodule.subset_span ⟨_, rfl⟩⟩ : C.quotientCycle) := by
  rw [show C.quotientCycleBasis k =
      (C.quotientLattice.restrictCarrierEquiv C.quotientCycle) (C.quotientCycleVec k) from
    congrFun (Basis.coe_mk C.linearIndependent_quotientCycleVec _) k,
    coe_restrictCarrierEquiv_apply]; rfl

/-- **Isometry `Mbar ≅ A_{n-1}(-1)`.** The cycle image `Mbar` in `E` is isometric to `-A_{n-1}`. -/
noncomputable def quotientCycleIsometry :
    Isometry (-typeARootLattice (n - 1)) (C.quotientLattice.restrict C.quotientCycle) := by
  refine Isometry.ofGramMatrixEq
    ((typeASimpleRootBasis (n - 1)).map (LinearEquiv.ofEq _ _ (neg_carrier _).symm))
    C.quotientCycleBasis ?_
  have hcb (k : Fin (n - 1)) : C.quotientCycleBasis k =
      (C.quotientLattice.restrictCarrierEquiv C.quotientCycle) (C.quotientCycleVec k) :=
    congrFun (Basis.coe_mk C.linearIndependent_quotientCycleVec _) k
  ext i j
  rw [gramMatrix_apply, gramMatrix_apply, integralForm_neg_apply (typeARootLattice (n - 1)),
    show (C.quotientLattice.restrict C.quotientCycle).integralForm (C.quotientCycleBasis i)
      (C.quotientCycleBasis j) = -(CartanMatrix.A (n - 1) i j) by
      rw [hcb i, hcb j]; exact C.gram_quotientCycleVec i j,
    ← show (typeARootLattice (n - 1)).integralForm (typeASimpleRootBasis (n - 1) i)
      (typeASimpleRootBasis (n - 1) j) = CartanMatrix.A (n - 1) i j by
      rw [← gramMatrix_apply, gramMatrix_typeASimpleRootBasis]]
  rfl

/-- The cycle image `Mbar` in `E` is negative definite. -/
theorem isNegDef_restrict_quotientCycle :
    (C.quotientLattice.restrict C.quotientCycle).IsNegDef :=
  C.quotientCycleIsometry.isNegDef_iff.mp
    ((isNegDef_neg_iff _).mpr (isPosDef_typeARootLattice (n - 1)))

@[simp] theorem finrank_quotientCycle : Module.finrank ℤ C.quotientCycle = n - 1 := by
  rw [(C.quotientLattice.restrictCarrierEquiv C.quotientCycle).finrank_eq,
    ← C.quotientCycleIsometry.finrank_carrier_eq, finrank_neg,
    Module.finrank_eq_card_basis (typeASimpleRootBasis (n - 1)), Fintype.card_fin]

@[simp] theorem discriminant_restrict_quotientCycle :
    (C.quotientLattice.restrict C.quotientCycle).discriminant = n := by
  rw [← C.quotientCycleIsometry.discriminant_eq, discriminant_neg,
    discriminant_typeARootLattice, Nat.sub_add_cancel (NeZero.pos n)]

instance instIsNondegenerateRestrictQuotientCycle :
    (C.quotientLattice.restrict C.quotientCycle).IsNondegenerate :=
  ⟨((C.quotientLattice.restrict C.quotientCycle).isNegDef_iff_isNegSemidef_and_nondegenerate.mp
    C.isNegDef_restrict_quotientCycle).2⟩

/-- The image `R = K / ℤδ` of `K = M^⊥` in `E`. -/
noncomputable def quotientOrthogonal : Submodule ℤ C.quotientLattice :=
  (C.orthogonalSubmodule.comap C.nullOrthogonal.subtype).map C.quotientMap

/-- `R = K / ℤδ` equals the orthogonal complement `Mbar^⊥` of `Mbar` in `E`. -/
theorem quotientOrthogonal_eq_orthogonal :
    C.quotientOrthogonal = C.quotientLattice.integralForm.orthogonal C.quotientCycle := by
  ext w; rw [quotientOrthogonal, LinearMap.BilinForm.mem_orthogonal_iff]; constructor
  · rintro ⟨⟨x, hx⟩, hxk, rfl⟩ m hm
    rw [quotientCycle_eq_map] at hm; obtain ⟨⟨y, hy⟩, hym, rfl⟩ := hm
    rw [C.quotientLattice.isSymm_integralForm.eq, C.integralForm_quotientMap]
    exact (L.isSymm_integralForm.eq x y).trans (hxk y hym)
  · intro hw; obtain ⟨⟨x, hx⟩, rfl⟩ := C.quotientMap_surjective w
    refine ⟨⟨x, hx⟩, (C.mem_orthogonalSubmodule_iff x).mpr fun i ↦ ?_, rfl⟩
    rw [← C.integralForm_quotientMap ⟨C.comp i, C.comp_mem_nullOrthogonal i⟩ ⟨x, hx⟩]
    exact hw (C.quotientComp i) (Submodule.subset_span ⟨i, rfl⟩)

@[simp] theorem mem_quotientOrthogonal_iff (w : C.quotientLattice) :
    w ∈ C.quotientOrthogonal ↔
      ∀ i : ZMod n, C.quotientLattice.integralForm (C.quotientComp i) w = 0 := by
  rw [C.quotientOrthogonal_eq_orthogonal, quotientCycle, LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun h i ↦ h (C.quotientComp i) (Submodule.subset_span ⟨i, rfl⟩), fun h y hy ↦ ?_⟩
  refine Submodule.span_induction (fun z ⟨i, hi⟩ ↦ hi ▸ h i) (by simp)
    (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun r a _ ha ↦ by simp [ha]) hy

/-- `Mbar` and `R` are disjoint in `E` because `Mbar` is negative definite. -/
theorem disjoint_quotientCycle_quotientOrthogonal :
    Disjoint C.quotientCycle C.quotientOrthogonal := by
  rw [disjoint_iff]; refine eq_bot_iff.mpr fun w ⟨hwM, hwR⟩ ↦ ?_
  have hwR' : w ∈ C.quotientLattice.integralForm.orthogonal C.quotientCycle :=
    C.quotientOrthogonal_eq_orthogonal ▸ hwR
  let wM := (C.quotientLattice.restrictCarrierEquiv C.quotientCycle) ⟨w, hwM⟩
  have hnorm : (C.quotientLattice.restrict C.quotientCycle).form (wM : ℚ ⊗[ℤ] C.quotientCycle)
      (wM : ℚ ⊗[ℤ] C.quotientCycle) = 0 := by
    rw [← integralForm_cast, integralForm_restrictCarrierEquiv]
    simp [(LinearMap.BilinForm.mem_orthogonal_iff.mp hwR') w hwM]
  have hwM0 : (wM : ℚ ⊗[ℤ] C.quotientCycle) = 0 := by_contra fun hne ↦ absurd hnorm
    ((C.quotientLattice.restrict C.quotientCycle).isNegDef_iff.mp
      C.isNegDef_restrict_quotientCycle _ hne).ne
  exact Subtype.ext_iff.mp <| (C.quotientLattice.restrictCarrierEquiv C.quotientCycle).injective <|
    Subtype.ext <| hwM0.trans (congrArg Subtype.val
      ((C.quotientLattice.restrictCarrierEquiv C.quotientCycle).toLinearMap.map_zero).symm)

private theorem range_restrictMap_quotientOrthogonal :
    LinearMap.range (C.quotientLattice.restrictMap C.quotientOrthogonal) =
      C.quotientLattice.form.orthogonal
        (LinearMap.range (C.quotientLattice.restrictMap C.quotientCycle)) := by
  ext v; simp only [LinearMap.mem_range, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · rintro ⟨a, rfl⟩ u ⟨b, rfl⟩
    obtain ⟨k, hk, r, hr⟩ := exists_zsmul_eq_tmul C.quotientLattice C.quotientOrthogonal a
    obtain ⟨l, hl, m, hm⟩ := exists_zsmul_eq_tmul C.quotientLattice C.quotientCycle b
    have hmul : (l : ℚ) * (k : ℚ) *
        C.quotientLattice.form (C.quotientLattice.restrictMap C.quotientCycle b)
          (C.quotientLattice.restrictMap C.quotientOrthogonal a) = 0 := by
      rw [← smul_eq_mul, mul_smul, ← map_smul, ← LinearMap.map_smul₂, hr, hm,
        ← C.quotientLattice.integralForm_cast m.val r.val,
        LinearMap.BilinForm.mem_orthogonal_iff.mp
          (C.quotientOrthogonal_eq_orthogonal ▸ r.property) m.val m.property, Int.cast_zero]
    exact (mul_eq_zero.mp hmul).resolve_left
      (mul_ne_zero (Int.cast_ne_zero.mpr hl) (Int.cast_ne_zero.mpr hk))
  · intro hv
    obtain ⟨k, hk, hkv⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem ℚ
      C.quotientLattice.carrier Submodule.IsFullLattice.span_eq_top v
    have hkvR : (⟨(k : ℤ) • v, hkv⟩ : C.quotientLattice) ∈ C.quotientOrthogonal := by
      rw [C.quotientOrthogonal_eq_orthogonal, LinearMap.BilinForm.mem_orthogonal_iff]
      intro m hm; apply Int.cast_injective (α := ℚ)
      rw [integralForm_cast, Int.cast_zero, C.quotientLattice.isSymm.eq]
      change C.quotientLattice.form ((k : ℤ) • v) m.val = 0
      rw [← Int.cast_smul_eq_zsmul ℚ, LinearMap.map_smul₂, smul_eq_mul,
        C.quotientLattice.isSymm.eq v m.val,
        hv m.val ⟨1 ⊗ₜ[ℤ] ⟨m, hm⟩, by simp [restrictMap_tmul]⟩, mul_zero]
    refine ⟨(k : ℚ)⁻¹ ⊗ₜ[ℤ] ⟨⟨(k : ℤ) • v, hkv⟩, hkvR⟩, ?_⟩
    rw [restrictMap_tmul, Subtype.coe_mk, ← Int.cast_smul_eq_zsmul ℚ,
      inv_smul_smul₀ (Int.cast_ne_zero.mpr hk)]

private theorem isCompl_range_restrictMap :
    IsCompl (LinearMap.range (C.quotientLattice.restrictMap C.quotientCycle))
      (LinearMap.range (C.quotientLattice.restrictMap C.quotientOrthogonal)) := by
  rw [C.range_restrictMap_quotientOrthogonal]
  refine C.quotientLattice.form.isCompl_orthogonal_of_restrict_nondegenerate
    C.quotientLattice.isSymm.isRefl ?_
  have hnd := (C.quotientLattice.restrict C.quotientCycle).form_nondegenerate
  refine ⟨?_, ?_⟩ <;> rintro ⟨x, a, rfl⟩ hx <;> apply Subtype.ext <;>
    change C.quotientLattice.restrictMap C.quotientCycle a = 0
  · have ha : a = 0 := hnd.1 a fun b ↦ by
      have h := hx ⟨C.quotientLattice.restrictMap C.quotientCycle b, ⟨b, rfl⟩⟩
      rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] at h
      rw [← form_restrictMap]; exact h
    rw [ha, map_zero]
  · have ha : a = 0 := hnd.2 a fun b ↦ by
      have h := hx ⟨C.quotientLattice.restrictMap C.quotientCycle b, ⟨b, rfl⟩⟩
      rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] at h
      rw [← form_restrictMap]; exact h
    rw [ha, map_zero]

/-- `R = Mbar^⊥` is nondegenerate. -/
instance instIsNondegenerateRestrictQuotientOrthogonal :
    (C.quotientLattice.restrict C.quotientOrthogonal).IsNondegenerate := by
  have hnd := C.quotientLattice.form.nondegenerate_restrict_orthogonal_of_isCompl
    C.quotientLattice.isSymm.isRefl C.quotientLattice.form_nondegenerate
    (C.range_restrictMap_quotientOrthogonal ▸ C.isCompl_range_restrictMap)
  rw [← C.range_restrictMap_quotientOrthogonal] at hnd
  have hleft : ∀ x, (∀ y, (C.quotientLattice.restrict C.quotientOrthogonal).form x y = 0) →
      x = 0 := fun x hx ↦ C.quotientLattice.restrictMap_injective C.quotientOrthogonal <| by
    have h0 := hnd.1 ⟨C.quotientLattice.restrictMap C.quotientOrthogonal x, ⟨x, rfl⟩⟩ fun y ↦ by
      obtain ⟨y', hy'⟩ := LinearMap.mem_range.mp y.property
      rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply]
      change C.quotientLattice.form (C.quotientLattice.restrictMap C.quotientOrthogonal x) y.val = 0
      rw [← hy', form_restrictMap]; exact hx y'
    rw [map_zero]; exact Subtype.ext_iff.mp h0
  exact ⟨⟨hleft, fun y hy ↦ hleft y fun x ↦
    ((C.quotientLattice.restrict C.quotientOrthogonal).isSymm.eq y x).trans (hy x)⟩⟩

/-! ## Saturation and saturation index divisibility -/

/-- The saturation `Mbar^sat = R^⊥` of `Mbar` inside `E`. -/
noncomputable def saturation : Submodule ℤ C.quotientLattice :=
  C.quotientLattice.integralForm.orthogonal C.quotientOrthogonal

/-- `Mbar ≤ Mbar^sat`. -/
theorem quotientCycle_le_saturation : C.quotientCycle ≤ C.saturation := fun m hm r hr ↦
  (C.quotientLattice.isSymm_integralForm.eq r m).trans <|
    (LinearMap.BilinForm.mem_orthogonal_iff.mp (C.quotientOrthogonal_eq_orthogonal ▸ hr)) m hm

/-- `w ∈ Mbar^sat` if and only if some nonzero integer multiple of `w` lies in `Mbar`. -/
theorem mem_saturation_iff (w : C.quotientLattice) :
    w ∈ C.saturation ↔ ∃ k : ℤ, k ≠ 0 ∧ k • w ∈ C.quotientCycle := by
  constructor
  · intro hw
    have hw_orth : w.val ∈ C.quotientLattice.form.orthogonal
        (LinearMap.range (C.quotientLattice.restrictMap C.quotientOrthogonal)) := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro u hu; rw [LinearMap.mem_range] at hu; obtain ⟨a, ha⟩ := hu
      obtain ⟨k, hk, r, hr⟩ := exists_zsmul_eq_tmul C.quotientLattice C.quotientOrthogonal a
      have hmul : (k : ℚ) * C.quotientLattice.form u w.val = 0 := by
        rw [← smul_eq_mul, (LinearMap.map_smul₂ C.quotientLattice.form (k : ℚ) u w.val).symm,
          ← ha, hr, ← C.quotientLattice.integralForm_cast r.val w]
        rw [saturation, LinearMap.BilinForm.mem_orthogonal_iff] at hw
        rw [hw r.val r.property, Int.cast_zero]
      exact (mul_eq_zero.mp hmul).resolve_left (Int.cast_ne_zero.mpr hk)
    rw [C.range_restrictMap_quotientOrthogonal,
      C.quotientLattice.form.orthogonal_orthogonal_of_isCompl
        C.quotientLattice.isSymm.isRefl C.quotientLattice.form_nondegenerate.2 _
        (C.range_restrictMap_quotientOrthogonal ▸ C.isCompl_range_restrictMap),
      LinearMap.mem_range] at hw_orth
    obtain ⟨b, hb⟩ := hw_orth
    obtain ⟨k, hk, m, hm⟩ := exists_zsmul_eq_tmul C.quotientLattice C.quotientCycle b
    have hkw : k • w = m.val := Subtype.ext <| by
      rw [SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℚ k w.val, ← hb, hm]
    exact ⟨k, hk, hkw.symm ▸ m.property⟩
  · rintro ⟨k, hk, hkm⟩
    rw [saturation, LinearMap.BilinForm.mem_orthogonal_iff]; intro r hr
    have hmul : k * C.quotientLattice.integralForm r w = 0 := by
      rw [← smul_eq_mul, ← map_zsmul, C.quotientLattice.isSymm_integralForm.eq,
        (LinearMap.BilinForm.mem_orthogonal_iff.mp
          (C.quotientOrthogonal_eq_orthogonal ▸ hr)) (k • w) hkm]
    exact (mul_eq_zero.mp hmul).resolve_left hk

/-- The saturation index `s = [Mbar^sat : Mbar] = #(Mbar^sat / Mbar)`. -/
noncomputable def saturationIndex : ℕ :=
  Nat.card (C.saturation ⧸ C.quotientCycle.submoduleOf C.saturation)

private noncomputable def quotientNullOrthogonalEquivInt (hL : L.IsUnimodular) :
    (L ⧸ C.nullOrthogonal) ≃ₗ[ℤ] ℤ := by
  have hker : LinearMap.ker (L.integralForm C.nullVector) = C.nullOrthogonal := by
    ext x; simp [LinearMap.mem_ker, C.mem_nullOrthogonal_iff]
  have hsurj : Function.Surjective (L.integralForm C.nullVector) := by
    obtain ⟨e, he⟩ := hL.exists_integralForm_eq_one C.isPrimitive_sum
    exact fun k ↦ ⟨k • e, by rw [map_zsmul, show (L.integralForm C.nullVector) e = 1 from he,
      smul_eq_mul, mul_one]⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective _ hsurj)

private noncomputable def nullOrthogonalQuotEquiv (hL : L.IsUnimodular) :
    (C.nullOrthogonal ⧸ C.cycleSubmodule.submoduleOf C.nullOrthogonal) ≃ₗ[ℤ]
      (C.quotientLattice ⧸ C.quotientCycle) := by
  let M_in_perp := C.cycleSubmodule.submoduleOf C.nullOrthogonal
  refine LinearEquiv.ofBijective (Submodule.mapQ M_in_perp C.quotientCycle C.quotientMap
    (C.quotientCycle_eq_map ▸ Submodule.le_comap_map C.quotientMap M_in_perp))
    ⟨(LinearMap.ker_eq_bot).mp (eq_bot_iff.mpr fun x hx ↦ ?_), fun y ↦ ?_⟩
  · induction x using Submodule.Quotient.induction_on with | H x =>
    rw [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero,
      C.quotientCycle_eq_map, Submodule.mem_map] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have hker : x - y ∈ LinearMap.ker C.quotientMap := by
      rw [LinearMap.mem_ker, map_sub, hyx, sub_self]
    rw [C.ker_quotientMap hL] at hker; obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hker
    have hxy := M_in_perp.add_mem (Submodule.mem_comap.mpr
      (hk ▸ C.cycleSubmodule.smul_mem k C.nullVector_mem_cycleSubmodule)) hy
    rw [sub_add_cancel] at hxy; exact (Submodule.Quotient.mk_eq_zero _).mpr hxy
  · induction y using Submodule.Quotient.induction_on with | H y =>
    obtain ⟨x, rfl⟩ := C.quotientMap_surjective y; exact ⟨Submodule.Quotient.mk x, rfl⟩

private noncomputable def torsionQuotientEquiv (hL : L.IsUnimodular) :
    Submodule.torsion ℤ (L ⧸ C.cycleSubmodule) ≃ₗ[ℤ]
      Submodule.torsion ℤ (C.nullOrthogonal ⧸ C.cycleSubmodule.submoduleOf C.nullOrthogonal) := by
  let M_in_perp := C.cycleSubmodule.submoduleOf C.nullOrthogonal
  have hfree : Module.IsTorsionFree ℤ (L ⧸ C.nullOrthogonal) :=
    (C.quotientNullOrthogonalEquivInt hL).injective.moduleIsTorsionFree _ (map_smul _)
  let qmap := Submodule.mapQ C.cycleSubmodule C.nullOrthogonal LinearMap.id
    C.cycleSubmodule_le_nullOrthogonal
  let inclQ := Submodule.mapQ M_in_perp C.cycleSubmodule C.nullOrthogonal.subtype le_rfl
  have hinclQ_inj : Function.Injective inclQ :=
    (Submodule.mapQ_injective_iff _ _ C.nullOrthogonal.subtype le_rfl).mpr le_rfl
  have htor_le : Submodule.torsion ℤ (L ⧸ C.cycleSubmodule) ≤ LinearMap.range inclQ := by
    intro x hx; obtain ⟨k, hk⟩ := (Submodule.mem_torsion_iff x).mp hx
    have h0 : qmap x = 0 := (smul_eq_zero.mp (show (k : ℤ) • qmap x = 0 by
      rw [← map_zsmul, ← Submonoid.smul_def, hk, map_zero])).resolve_left
      (nonZeroDivisors.coe_ne_zero k)
    induction x using Submodule.Quotient.induction_on with | H x =>
    exact ⟨Submodule.Quotient.mk ⟨x, (Submodule.Quotient.mk_eq_zero _).mp h0⟩, rfl⟩
  have hmap : (Submodule.torsion ℤ (C.nullOrthogonal ⧸ M_in_perp)).map inclQ =
      Submodule.torsion ℤ (L ⧸ C.cycleSubmodule) := by
    rw [← show (Submodule.torsion ℤ (L ⧸ C.cycleSubmodule)).comap inclQ =
        Submodule.torsion ℤ (C.nullOrthogonal ⧸ M_in_perp) from by
      ext x; simp only [Submodule.mem_comap, Submodule.mem_torsion_iff, Submonoid.smul_def]
      exact exists_congr fun k ↦
        ⟨fun h ↦ hinclQ_inj (by rw [map_zsmul, h, map_zero]),
          fun h ↦ by rw [← map_zsmul, h, map_zero]⟩,
      Submodule.map_comap_eq_self htor_le]
  exact ((Submodule.equivMapOfInjective inclQ hinclQ_inj _).trans
    (LinearEquiv.ofEq _ _ hmap)).symm

private theorem mapQ_saturation_range :
    LinearMap.range (Submodule.mapQ (C.quotientCycle.submoduleOf C.saturation) C.quotientCycle
        C.saturation.subtype le_rfl) =
      Submodule.torsion ℤ (C.quotientLattice ⧸ C.quotientCycle) := by
  ext y; induction y using Submodule.Quotient.induction_on with | H y =>
  rw [LinearMap.mem_range, Submodule.mem_torsion_iff]; constructor
  · rintro ⟨x, hx⟩; induction x using Submodule.Quotient.induction_on with | H x =>
    obtain ⟨k, hk, hkm⟩ := (C.mem_saturation_iff x.val).mp x.property
    change Submodule.Quotient.mk x.val = Submodule.Quotient.mk y at hx
    exact ⟨⟨k, mem_nonZeroDivisors_of_ne_zero hk⟩, by
      rw [← hx, Submonoid.smul_def, ← Submodule.Quotient.mk_smul]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hkm⟩
  · rintro ⟨⟨k, hk⟩, hky⟩
    have hyk : k • y ∈ C.quotientCycle := by
      rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul] at hky
      exact (Submodule.Quotient.mk_eq_zero _).mp hky
    have hy_sat : y ∈ C.saturation :=
      (C.mem_saturation_iff y).mpr ⟨k, nonZeroDivisors.ne_zero hk, hyk⟩
    exact ⟨Submodule.Quotient.mk ⟨y, hy_sat⟩, rfl⟩

/-- When `L` is unimodular, `s` equals the order of the torsion subgroup of `L / M`. -/
theorem saturationIndex_eq_natCard_torsion (hL : L.IsUnimodular) :
    C.saturationIndex = Nat.card (Submodule.torsion ℤ (L ⧸ C.cycleSubmodule)) := by
  let satQ := Submodule.mapQ (C.quotientCycle.submoduleOf C.saturation) C.quotientCycle
    C.saturation.subtype le_rfl
  let e1 := C.nullOrthogonalQuotEquiv hL
  have hmap_e1 : (Submodule.torsion ℤ
      (C.nullOrthogonal ⧸ C.cycleSubmodule.submoduleOf C.nullOrthogonal)).map e1.toLinearMap =
      Submodule.torsion ℤ (C.quotientLattice ⧸ C.quotientCycle) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; obtain ⟨k, hk⟩ := (Submodule.mem_torsion_iff x).mp hx
      refine (Submodule.mem_torsion_iff _).mpr ⟨k, ?_⟩
      change (k : ℤ) • e1 x = 0; rw [← map_zsmul, ← Submonoid.smul_def, hk, map_zero]
    · intro hy; obtain ⟨k, hk⟩ := (Submodule.mem_torsion_iff y).mp hy
      refine ⟨e1.symm y, (Submodule.mem_torsion_iff _).mpr ⟨k, e1.injective ?_⟩,
        e1.apply_symm_apply y⟩
      rw [Submonoid.smul_def, map_zsmul, e1.apply_symm_apply, ← Submonoid.smul_def, hk, map_zero]
  have hsatQ_inj : Function.Injective satQ :=
    (Submodule.mapQ_injective_iff _ _ C.saturation.subtype le_rfl).mpr le_rfl
  exact ((Nat.card_congr (LinearEquiv.ofInjective satQ hsatQ_inj).toEquiv).trans
      (congrArg (fun S : Submodule ℤ _ ↦ Nat.card S) C.mapQ_saturation_range)).trans
    ((Nat.card_congr (C.torsionQuotientEquiv hL).toEquiv).trans
      ((Nat.card_congr (e1.submoduleMap _).toEquiv).trans
        (congrArg (fun S : Submodule ℤ _ ↦ Nat.card S) hmap_e1))).symm

private noncomputable def satEmb : C.saturation →ₗ[ℤ] ℚ ⊗[ℤ] C.saturation :=
  (C.quotientLattice.restrict C.saturation).carrier.subtype.comp
    (C.quotientLattice.restrictCarrierEquiv C.saturation).toLinearMap

private theorem isFullLattice_quotientCycleInSaturation :
    ((C.quotientCycle.submoduleOf C.saturation).map C.satEmb).IsFullLattice ℚ := by
  let Lsat := C.quotientLattice.restrict C.saturation
  let N := (C.quotientCycle.submoduleOf C.saturation).map C.satEmb
  have hN_span : Submodule.span ℚ (N : Set (ℚ ⊗[ℤ] C.saturation)) = ⊤ := by
    rw [eq_top_iff']; intro x
    obtain ⟨k, hk, hkx⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem ℚ
      Lsat.carrier Submodule.IsFullLattice.span_eq_top x
    obtain ⟨w, hw⟩ := (mem_restrict_carrier_iff _ _ _).mp hkx
    obtain ⟨l, hl, hlw⟩ := (C.mem_saturation_iff w.val).mp w.property
    have heq : ((l * k : ℤ) : ℚ) • x =
        C.satEmb ⟨l • w.val, C.saturation.smul_mem l w.property⟩ := by
      rw [Int.cast_mul, mul_smul, Int.cast_smul_eq_zsmul ℚ k x, ← hw, Int.cast_smul_eq_zsmul ℚ l]
      dsimp only [satEmb, Lsat, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [Submodule.coe_subtype, coe_restrictCarrierEquiv_apply]
      exact (TensorProduct.tmul_smul l (1 : ℚ) w).symm
    rw [← Submodule.smul_mem_iff (Submodule.span ℚ (N : Set (ℚ ⊗[ℤ] C.saturation)))
      ((Int.cast_ne_zero (α := ℚ)).mpr (mul_ne_zero hl hk)), heq]
    exact Submodule.subset_span (Submodule.mem_map_of_mem hlw)
  exact { toIsLattice := Submodule.IsLattice.of_fg ℚ ((_root_.IsNoetherian.noetherian _).map _)
          span_eq_top := hN_span }

private noncomputable def saturationCycleEquiv
    [((C.quotientCycle.submoduleOf C.saturation).map C.satEmb).IsFullLattice ℚ]
    (hN_le : (C.quotientCycle.submoduleOf C.saturation).map C.satEmb ≤
      (C.quotientLattice.restrict C.saturation).carrier) :
    C.quotientLattice.restrict C.quotientCycle ≃ₗ[ℤ]
      ((C.quotientLattice.restrict C.saturation).restrictFull
        ((C.quotientCycle.submoduleOf C.saturation).map C.satEmb) hN_le) :=
  ((C.quotientLattice.restrictCarrierEquiv C.quotientCycle).symm.trans
    (Submodule.submoduleOfEquivOfLe C.quotientCycle_le_saturation).symm).trans
      ((Submodule.equivMapOfInjective C.satEmb
          (Subtype.val_injective.comp
            (C.quotientLattice.restrictCarrierEquiv C.saturation).injective)
          (C.quotientCycle.submoduleOf C.saturation)).trans
        (LinearEquiv.ofEq _ _
          (restrictFull_carrier (C.quotientLattice.restrict C.saturation) _ hN_le).symm))

private noncomputable def isometry_saturationCycleEquiv
    [((C.quotientCycle.submoduleOf C.saturation).map C.satEmb).IsFullLattice ℚ]
    (hN_le : (C.quotientCycle.submoduleOf C.saturation).map C.satEmb ≤
      (C.quotientLattice.restrict C.saturation).carrier) :
    Isometry (C.quotientLattice.restrict C.quotientCycle)
      ((C.quotientLattice.restrict C.saturation).restrictFull
        ((C.quotientCycle.submoduleOf C.saturation).map C.satEmb) hN_le) := by
  let Lsat := C.quotientLattice.restrict C.saturation
  let Lcyc := Lsat.restrictFull ((C.quotientCycle.submoduleOf C.saturation).map C.satEmb) hN_le
  refine Isometry.ofCarrierEquiv (C.saturationCycleEquiv hN_le) fun a b ↦ ?_
  obtain ⟨a', rfl⟩ := (C.quotientLattice.restrictCarrierEquiv C.quotientCycle).surjective a
  obtain ⟨b', rfl⟩ := (C.quotientLattice.restrictCarrierEquiv C.quotientCycle).surjective b
  have he_val (z : C.quotientCycle) :
      ((C.saturationCycleEquiv hN_le
        ((C.quotientLattice.restrictCarrierEquiv C.quotientCycle) z) : Lcyc) :
        ℚ ⊗[ℤ] C.saturation) =
        (C.quotientLattice.restrictCarrierEquiv C.saturation)
          ⟨z.val, C.quotientCycle_le_saturation z.property⟩ := by
    let e1 := (C.quotientLattice.restrictCarrierEquiv C.quotientCycle).symm
    let e2 := (Submodule.submoduleOfEquivOfLe C.quotientCycle_le_saturation).symm
    let e3 := Submodule.equivMapOfInjective C.satEmb
      (Subtype.val_injective.comp (C.quotientLattice.restrictCarrierEquiv C.saturation).injective)
      (C.quotientCycle.submoduleOf C.saturation)
    change (e3 (e2 (e1 ((C.quotientLattice.restrictCarrierEquiv C.quotientCycle) z)))).val = _
    rw [show e1 ((C.quotientLattice.restrictCarrierEquiv C.quotientCycle) z) = z from
      (C.quotientLattice.restrictCarrierEquiv C.quotientCycle).symm_apply_apply z]; rfl
  apply Int.cast_injective (α := ℚ)
  have h1 := Lcyc.integralForm_cast
    (C.saturationCycleEquiv hN_le ((C.quotientLattice.restrictCarrierEquiv C.quotientCycle) a'))
    (C.saturationCycleEquiv hN_le ((C.quotientLattice.restrictCarrierEquiv C.quotientCycle) b'))
  rw [restrictFull_form, he_val a', he_val b'] at h1
  have h2 := (C.quotientLattice.restrict C.saturation).integralForm_cast
    ((C.quotientLattice.restrictCarrierEquiv C.saturation)
      ⟨a'.val, C.quotientCycle_le_saturation a'.property⟩)
    ((C.quotientLattice.restrictCarrierEquiv C.saturation)
      ⟨b'.val, C.quotientCycle_le_saturation b'.property⟩)
  rw [h1, ← h2, integralForm_restrictCarrierEquiv, integralForm_restrictCarrierEquiv]

/-- **`disc(Mbar^sat) · s² = n`.** Index scaling along `Mbar ≤ Mbar^sat` in `ℚ ⊗ Mbar^sat`. -/
theorem discriminant_restrict_saturation_mul_sq :
    (C.quotientLattice.restrict C.saturation).discriminant * C.saturationIndex ^ 2 = n := by
  let Lsat := C.quotientLattice.restrict C.saturation
  let N := (C.quotientCycle.submoduleOf C.saturation).map C.satEmb
  have hN_le : N ≤ Lsat.carrier := by rintro _ ⟨x, _, rfl⟩; exact Subtype.property _
  have : ((C.quotientCycle.submoduleOf C.saturation).map C.satEmb).IsFullLattice ℚ :=
    C.isFullLattice_quotientCycleInSaturation
  let Lcyc := Lsat.restrictFull N hN_le
  have hdisc := Lcyc.discriminant_eq_mul_relIndex_sq Lsat (restrictFull_form Lsat N hN_le)
    ((restrictFull_carrier Lsat N hN_le).symm ▸ hN_le)
  have hidx : Lcyc.carrier.toAddSubgroup.relIndex Lsat.carrier.toAddSubgroup =
      C.saturationIndex := by
    rw [saturationIndex, AddSubgroup.relIndex, AddSubgroup.index_eq_card]
    let e_sat := (C.quotientLattice.restrictCarrierEquiv C.saturation).symm
    have hmap : (Lcyc.carrier.submoduleOf Lsat.carrier).map e_sat.toLinearMap =
        C.quotientCycle.submoduleOf C.saturation := by
      ext z; rw [Submodule.mem_map]; constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨w, hw, hyw⟩ := show y.val ∈ N by
          simpa [Lcyc, restrictFull_carrier] using Submodule.mem_comap.mp hy
        have hwy : e_sat y = w := (C.quotientLattice.restrictCarrierEquiv _).injective <| by
          rw [LinearEquiv.apply_symm_apply]; exact Subtype.ext (Eq.symm (hyw : _ = y.val))
        exact hwy ▸ hw
      · exact fun hz ↦ ⟨(C.quotientLattice.restrictCarrierEquiv C.saturation) z,
          Submodule.mem_comap.mpr (by rw [restrictFull_carrier]; exact ⟨z, hz, rfl⟩),
          LinearEquiv.symm_apply_apply _ z⟩
    exact Nat.card_congr (Submodule.Quotient.equiv _ _ e_sat hmap).toEquiv
  rw [← (C.isometry_saturationCycleEquiv hN_le).discriminant_eq,
    C.discriminant_restrict_quotientCycle, hidx] at hdisc
  exact hdisc.symm

/-- **`s² ∣ n`.** The square of the saturation index divides the cycle length `n`. -/
theorem saturationIndex_sq_dvd : C.saturationIndex ^ 2 ∣ n :=
  ⟨(C.quotientLattice.restrict C.saturation).discriminant,
    by rw [mul_comm]; exact C.discriminant_restrict_saturation_mul_sq.symm⟩

/-- **`s ∣ n`.** The saturation index divides the cycle length `n`. -/
theorem saturationIndex_dvd : C.saturationIndex ∣ n :=
  dvd_trans ⟨C.saturationIndex, sq _⟩ C.saturationIndex_sq_dvd

end AnticanonicalCycle

/-! ## Concrete witnesses -/

/-- A single vector `e₁` in `U` forms an anticanonical cycle of length `1` (`D_1² = 0`). -/
noncomputable def hyperbolicPlaneCycle : AnticanonicalCycle hyperbolicPlane 1 where
  comp _ := hyperbolicPlaneBasis 0
  integralForm_comp i j := by
    fin_cases i; fin_cases j; rw [← gramMatrix_apply, gramMatrix_hyperbolicPlaneBasis]; decide
  isPrimitive_sum := by simpa using (hyperbolicPlaneBasis.isPrimitive 0)

private theorem doubleHyperbolicPlanePair (a b : Fin 2) :
    hyperbolicPlane.integralForm (hyperbolicPlaneBasis a) (hyperbolicPlaneBasis b) =
      !![0, 1; 1, 0] a b := by
  rw [← gramMatrix_apply, gramMatrix_hyperbolicPlaneBasis]

/-- In `U ⊕ U`, `(0, e₂ - f₂)` and `(e₁, f₂ - e₂)` form an anticanonical cycle of length `2`. -/
noncomputable def doubleHyperbolicPlaneCycle :
    AnticanonicalCycle (hyperbolicPlane.orthogonalSum hyperbolicPlane) 2 :=
  let e := hyperbolicPlaneBasis 0; let f := hyperbolicPlaneBasis 1
  let v0 := orthogonalSumInr hyperbolicPlane hyperbolicPlane (e - f)
  let v1 := orthogonalSumInl hyperbolicPlane hyperbolicPlane e +
    orthogonalSumInr hyperbolicPlane hyperbolicPlane (f - e)
  have hc0 : (if (0 : ZMod 2) = 0 then v0 else v1) = v0 := by simp
  have hc1 : (if (1 : ZMod 2) = 0 then v0 else v1) = v1 := by
    simp [show (1 : ZMod 2) ≠ 0 by decide]
  { comp := fun i ↦ if i = 0 then v0 else v1
    integralForm_comp := fun i j ↦ by
      have h01 : (0 : ZMod 2) + 1 = 1 := rfl; have h11 : (1 : ZMod 2) + 1 = 0 := rfl
      have h0m : (0 : ZMod 2) - 1 = 1 := rfl; have hZ2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases hZ2 i with rfl | rfl <;> rcases hZ2 j with rfl | rfl <;>
        simp [v0, v1, e, f, h01, h11, h0m, integralForm_orthogonalSum, doubleHyperbolicPlanePair]
    isPrimitive_sum := by
      have hsum : (∑ i : ZMod 2, if i = 0 then v0 else v1) =
          orthogonalSumInl hyperbolicPlane hyperbolicPlane e := by
        rw [sum_zmod_eq_add_last]; simp only [Nat.reduceSub, Fin.sum_univ_one]
        rw [show ((0 : Fin 1).val : ZMod 2) = 0 from rfl,
          show ((2 - 1 : ℕ) : ZMod 2) = 1 from rfl, hc0, hc1]
        dsimp only [v0, v1]
        rw [add_left_comm, ← map_add, show (e - f) + (f - e) = 0 by abel, map_zero, add_zero]
      rw [hsum]
      exact isPrimitive_def.mpr
        ⟨(hyperbolicPlaneBasis.coord 0).comp (orthogonalSumFst hyperbolicPlane hyperbolicPlane), by
          simp [e, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]⟩ }

end TauCeti.IntegralLattice
