/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.Module.Primitive.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Examples
public import TauCeti.LinearAlgebra.IntegralLattice.Index
public import TauCeti.LinearAlgebra.IntegralLattice.RadicalQuotient
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Scaling
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Null cycles of (-2)-vectors in unimodular integral lattices

Let `L` be an integral symmetric lattice and `n ≥ 1`. A *null cycle* of length `n` in `L` is a
family `D : ZMod n → L` with intersection matrix of type `Ã_{n-1}` (so `Dᵢ · Dᵢ = -2`,
`Dᵢ · D_{i+1} = 1`, and `Dᵢ · Dⱼ = 0` otherwise for `n ≥ 3`; `D₀² = 0` for `n = 1`;
`D₀² = D₁² = -2` and `D₀ · D₁ = 2` for `n = 2`) such that the cycle sum `δ = ∑ i, Dᵢ` is
primitive in `L`.

The cycle classes `Dᵢ` are linearly independent over `ℤ`, and `δ` spans the radical of
`M = ∑ ℤ Dᵢ`. When `L` is unimodular, choosing `e ∈ L` with `e · δ = 1` splits off
`Eₑ = (ℤe + ℤδ)^⊥`, identifying `E = δ^⊥ / ℤδ` with `Eₑ` (unimodular, and even whenever `L` is
even on `δ^⊥`) and `M / ℤδ` with `-A_{n-1}`.

If `s` is the index of `M / ℤδ` in its saturation inside `E` (equivalently the order of the
torsion subgroup of `L / M`), then `s² ∣ n`.

## Main definitions

* `TauCeti.IntegralLattice.NullCycle`: a primitive null cycle `D : ZMod n → L`.
* `TauCeti.IntegralLattice.NullCycle.delta`, `span`, `orth`, `deltaOrth`: `δ = ∑ Dᵢ`, `M`,
  `K = M^⊥`, and `δ^⊥`.
* `TauCeti.IntegralLattice.NullCycle.ambientQuot`, `spanQuot`: the nondegenerate quotient lattices
  `E = δ^⊥ / ℤδ` and `M / ℤδ`.
* `TauCeti.IntegralLattice.NullCycle.saturationIndex`: the saturation index `s = |(L / M)_tors|`.
* `TauCeti.IntegralLattice.NullCycle.Splitting`: a splitting vector `e ∈ L` with `e · δ = 1`.

## Main results

* `TauCeti.IntegralLattice.NullCycle.linearIndependent`: the cycle classes `Dᵢ` are `ℤ`-linearly
  independent.
* `TauCeti.IntegralLattice.NullCycle.spanQuotIsometryNegTypeA`: `M / ℤδ ≅ -A_{n-1}`.
* `TauCeti.IntegralLattice.NullCycle.saturationIndex_sq_dvd`: `s² ∣ n`.
* `TauCeti.IntegralLattice.cycle_classes_independent_and_saturation_index_sq_dvd`: standalone
  theorem for `LinearIndependent ℤ D ∧ s² ∣ n`.

## References

* E. Looijenga, *Rational surfaces with an anti-canonical cycle*, Ann. of Math. 114 (1981).
* R. Friedman, *On the geometry of anticanonical pairs*, arXiv:1502.02560.
-/

public section

open Finset Module Submodule
open scoped TensorProduct

namespace TauCeti

namespace IntegralLattice

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- A vector in a free `ℤ`-module whose only integer divisors in the module are units is
primitive. -/
private theorem isPrimitive_of_forall_eq_zsmul {M : Type*} [AddCommGroup M] [Module.Free ℤ M]
    {v : M} (hv : ∀ (k : ℤ) (y : M), v = k • y → IsUnit k) : IsPrimitive v := by
  have hne : v ≠ 0 := fun h0 ↦ by simpa using hv 0 0 (by simp [h0])
  obtain ⟨d, w, _, hw, hdw⟩ := exists_eq_zsmul_isPrimitive hne
  rcases Int.isUnit_iff.mp (hv d w hdw) with rfl | rfl
  · simpa [hdw] using hw
  · rw [hdw, neg_one_zsmul]
    exact hw.neg

/-- **A null cycle of length `n` in an integral lattice `L`**: a family `D : ZMod n → L` whose
pairing matrix is that of a cycle of `(-2)`-curves (with `D₀² = 0` for `n = 1` and `D₀ · D₁ = 2`
for `n = 2`) and whose sum `δ = ∑ i, Dᵢ` is primitive in `L`. -/
@[ext]
structure NullCycle (L : IntegralLattice V) (n : ℕ) [NeZero n] where
  /-- The underlying indexed family of cycle classes in `L`. -/
  toFun : ZMod n → L
  /-- The cycle pairing formula `Dᵢ · Dⱼ = -2[i = j] + [j = i + 1] + [j = i - 1]`. -/
  integralForm_apply : ∀ i j : ZMod n,
    L.integralForm (toFun i) (toFun j) =
      -2 * (if i = j then 1 else 0) + (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0)
  /-- Primitivity of the cycle sum `δ = ∑ i, Dᵢ` in `L`. -/
  isPrimitive_sum : IsPrimitive (∑ i : ZMod n, toFun i)

namespace NullCycle

variable {L : IntegralLattice V} {n : ℕ} [NeZero n]

instance : CoeFun (NullCycle L n) (fun _ ↦ ZMod n → L) where
  coe := NullCycle.toFun

@[simp]
theorem coe_mk (f : ZMod n → L) (hf hprim) : (mk f hf hprim : ZMod n → L) = f := rfl

/-- Construct a `NullCycle` from the pairing condition on `L.form` and non-divisibility of the
cycle sum. -/
noncomputable def ofFormEq (L : IntegralLattice V) (n : ℕ) [NeZero n] (D : ZMod n → L)
    (hD : ∀ i j : ZMod n, L.form (D i) (D j) = (-2 : ℚ) * (if i = j then 1 else 0) +
      (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0))
    (hprim : ∀ (k : ℤ) (y : L), (∑ i, D i) = k • y → IsUnit k) : NullCycle L n where
  toFun := D
  integralForm_apply i j := by
    apply Int.cast_injective (α := ℚ)
    rw [L.integralForm_cast, hD i j]
    push_cast; split_ifs <;> norm_num
  isPrimitive_sum := isPrimitive_of_forall_eq_zsmul hprim

variable (C : NullCycle L n)

/-- The canonical cycle sum `δ = ∑ i, C i` in `L`. -/
def delta : L := ∑ i : ZMod n, C i

theorem delta_def : C.delta = ∑ i : ZMod n, C i := (rfl)

/-- Every cycle component pairs to zero with `δ`. -/
@[simp]
theorem integralForm_apply_delta (j : ZMod n) : L.integralForm (C j) C.delta = 0 := by
  rw [delta_def, map_sum]
  simp only [C.integralForm_apply, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte,
    mul_ite, mul_one, mul_zero, sum_ite_eq']
  ring

/-- `δ` pairs to zero with every cycle component. -/
@[simp]
theorem integralForm_delta_apply (j : ZMod n) : L.integralForm C.delta (C j) = 0 := by
  rw [L.isSymm_integralForm.eq, C.integralForm_apply_delta]

/-- The cycle sum `δ` is isotropic: `δ² = 0`. -/
@[simp]
theorem integralNorm_delta : L.integralNorm C.delta = 0 := by
  rw [integralNorm_apply, delta_def, map_sum]
  simp_rw [← delta_def, C.integralForm_delta_apply, sum_const_zero]

/-- The cycle sum `δ` is nonzero. -/
theorem delta_ne_zero : C.delta ≠ 0 := C.isPrimitive_sum.ne_zero

private theorem integralForm_apply_sum_cycle (t : ZMod n → ℤ) (i : ZMod n) :
    L.integralForm (C i) (∑ j : ZMod n, t j • C j) =
      (t (i + 1) - t i) - (t i - t (i - 1)) := by
  rw [map_sum]
  simp only [map_zsmul, smul_eq_mul, C.integralForm_apply, mul_add, mul_neg, mul_ite,
    mul_one, mul_zero, sum_add_distrib, sum_ite_eq, sum_ite_eq', mem_univ, ↓reduceIte]
  ring

/-- The norm of a linear combination of cycle classes is `-∑ i, (tᵢ - t_{i+1})²`. -/
theorem integralNorm_sum (t : ZMod n → ℤ) :
    L.integralNorm (∑ i : ZMod n, t i • C i) = - ∑ i : ZMod n, (t i - t (i + 1)) ^ 2 := by
  rw [integralNorm_apply, map_sum (L.integralForm) (fun i ↦ t i • C i), LinearMap.sum_apply]
  simp_rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, C.integralForm_apply_sum_cycle,
    mul_sub, sum_sub_distrib]
  have hshift : (∑ i : ZMod n, t i * t (i - 1)) = ∑ i : ZMod n, t (i + 1) * t i :=
    Fintype.sum_equiv (Equiv.subRight (1 : ZMod n)) _ _ fun i ↦ by simp
  have hsq : (∑ i : ZMod n, t (i + 1) * t (i + 1)) = ∑ i : ZMod n, t i * t i :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ _ fun _ ↦ rfl
  rw [hshift]
  nth_rw 1 [← hsq]
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

private theorem eq_const_of_sum_sub_sq_eq_zero (t : ZMod n → ℤ)
    (hnorm : L.integralNorm (∑ i : ZMod n, t i • C i) = 0) : ∀ i : ZMod n, t i = t 0 := by
  rw [C.integralNorm_sum, neg_eq_zero] at hnorm
  have hconst : ∀ i : ZMod n, t i = t (i + 1) := fun i ↦ sub_eq_zero.mp <| sq_eq_zero_iff.mp <|
    (sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hnorm i (mem_univ i)
  intro i
  have hval : ∀ k : ℕ, t (k : ZMod n) = t 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_add, Nat.cast_one, ← hconst _, ih]
  simpa [ZMod.natCast_zmod_val] using hval i.val

/-- A `ℤ`-linear combination of cycle classes vanishes iff all its coefficients vanish. -/
theorem sum_smul_eq_zero_iff (t : ZMod n → ℤ) :
    (∑ i : ZMod n, t i • C i) = 0 ↔ ∀ i : ZMod n, t i = 0 := by
  refine ⟨fun h ↦ ?_, fun ht ↦ by simp [ht]⟩
  have hall := C.eq_const_of_sum_sub_sq_eq_zero t (by simp [h])
  have hdelta : t 0 • C.delta = 0 := by rw [delta_def, smul_sum]; simpa [hall] using h
  have ht0 : t 0 = 0 := by
    by_contra hc
    have h0 : (t 0 : ℚ) • (C.delta : V) = 0 := by
      have h' := congrArg ((↑) : L → V) hdelta
      simpa only [Submodule.coe_smul_of_tower, Int.cast_smul_eq_zsmul, ZeroMemClass.coe_zero]
        using h'
    exact C.delta_ne_zero
      (Subtype.ext ((smul_eq_zero.mp h0).resolve_left (Int.cast_ne_zero.mpr hc)))
  exact fun i ↦ (hall i).trans ht0

/-- **The cycle classes `C i` are linearly independent over `ℤ`.** -/
theorem linearIndependent : LinearIndependent ℤ C :=
  Fintype.linearIndependent_iff.mpr fun t ht ↦ (C.sum_smul_eq_zero_iff t).mp ht

/-- **The cycle map `ZMod n → L` is injective.** -/
theorem injective : Function.Injective C :=
  C.linearIndependent.injective

/-! ## Canonical submodules and radical quotients -/

/-- The sublattice `M = ∑ ℤ Dᵢ` spanned by the cycle classes. -/
def span : Submodule ℤ L :=
  Submodule.span ℤ (Set.range C)

theorem span_def : C.span = Submodule.span ℤ (Set.range C) :=
  (rfl)

/-- The orthogonal complement `K = M^⊥` of the cycle span in `L`. -/
noncomputable def orth : Submodule ℤ L :=
  L.integralForm.orthogonal C.span

/-- The orthogonal complement `δ^⊥` of `δ` in `L`. -/
noncomputable def deltaOrth : Submodule ℤ L :=
  L.integralForm.orthogonal (ℤ ∙ C.delta)

@[simp]
theorem mem_orth_iff {x : L} : x ∈ C.orth ↔ ∀ i : ZMod n, L.integralForm (C i) x = 0 := by
  rw [orth, LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun hx i ↦ hx _ (subset_span ⟨i, rfl⟩), fun hx y hy ↦ ?_⟩
  induction hy using Submodule.span_induction with
  | mem _ h => obtain ⟨i, rfl⟩ := h; exact hx i
  | zero => simp
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul c _ _ ha => simp [ha]

@[simp]
theorem mem_deltaOrth_iff {x : L} : x ∈ C.deltaOrth ↔ L.integralForm C.delta x = 0 := by
  rw [deltaOrth, LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun hx ↦ hx _ (mem_span_singleton_self _), fun hx y hy ↦ ?_⟩
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp hy
  rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, hx, mul_zero]

theorem mem_span_cycle (i : ZMod n) : C i ∈ C.span := subset_span ⟨i, rfl⟩
theorem delta_mem_span : C.delta ∈ C.span := sum_mem fun i _ ↦ C.mem_span_cycle i

theorem span_le_deltaOrth : C.span ≤ C.deltaOrth := fun x hx ↦ C.mem_deltaOrth_iff.mpr <| by
  induction hx using Submodule.span_induction with
  | mem _ h => obtain ⟨i, rfl⟩ := h; exact C.integralForm_delta_apply i
  | zero => simp
  | add _ _ _ _ ha hb => simp only [map_add, ha, hb, add_zero]
  | smul c _ _ ha => simp only [map_zsmul, smul_eq_mul, ha, mul_zero]

theorem delta_mem_orth : C.delta ∈ C.orth := C.mem_orth_iff.mpr C.integralForm_apply_delta

theorem orth_le_deltaOrth : C.orth ≤ C.deltaOrth :=
  LinearMap.BilinForm.orthogonal_le
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr C.delta_mem_span))

/-- The nondegenerate quotient lattice `E = δ^⊥ / ℤδ`. -/
noncomputable abbrev ambientQuot :
    IntegralLattice ((ℚ ⊗[ℤ] C.deltaOrth) ⧸ (L.restrict C.deltaOrth).radical) :=
  (L.restrict C.deltaOrth).radicalQuotient

/-- The nondegenerate quotient lattice `M / ℤδ`. -/
noncomputable abbrev spanQuot : IntegralLattice ((ℚ ⊗[ℤ] C.span) ⧸ (L.restrict C.span).radical) :=
  (L.restrict C.span).radicalQuotient

/-- The canonical projection `δ^⊥ → E`. -/
noncomputable def toAmbientQuot : C.deltaOrth →ₗ[ℤ] C.ambientQuot :=
  (L.restrict C.deltaOrth).radicalQuotientMap.comp (L.restrictCarrierEquiv C.deltaOrth).toLinearMap

/-- The canonical projection `M → M / ℤδ`. -/
noncomputable def toSpanQuot : C.span →ₗ[ℤ] C.spanQuot :=
  (L.restrict C.span).radicalQuotientMap.comp (L.restrictCarrierEquiv C.span).toLinearMap

theorem toAmbientQuot_surjective : Function.Surjective C.toAmbientQuot :=
  (radicalQuotientMap_surjective _).comp (L.restrictCarrierEquiv C.deltaOrth).surjective

theorem toSpanQuot_surjective : Function.Surjective C.toSpanQuot :=
  (radicalQuotientMap_surjective _).comp (L.restrictCarrierEquiv C.span).surjective

@[simp]
theorem integralForm_toAmbientQuot (x y : C.deltaOrth) :
    C.ambientQuot.integralForm (C.toAmbientQuot x) (C.toAmbientQuot y) = L.integralForm x y := by
  simp only [toAmbientQuot, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    integralForm_radicalQuotientMap, L.integralForm_restrictCarrierEquiv]

@[simp]
theorem integralForm_toSpanQuot (x y : C.span) :
    C.spanQuot.integralForm (C.toSpanQuot x) (C.toSpanQuot y) = L.integralForm x y := by
  simp only [toSpanQuot, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    integralForm_radicalQuotientMap, L.integralForm_restrictCarrierEquiv]

private theorem restrict_delta_mem_radical (S : Submodule ℤ L) (hS : S ≤ C.deltaOrth)
    (hd : C.delta ∈ S) :
    ((L.restrictCarrierEquiv S ⟨C.delta, hd⟩ : L.restrict S) : ℚ ⊗[ℤ] S) ∈
      (L.restrict S).radical := by
  rw [mem_radical_iff]
  intro y
  induction y using TensorProduct.inductionOn with
  | tmul q s =>
    rw [coe_restrictCarrierEquiv_apply, ← L.form_restrictMap, restrictMap_tmul,
      restrictMap_tmul, one_smul, map_smul, ← L.integralForm_cast,
      C.mem_deltaOrth_iff.mp (hS s.property)]
    simp
  | add a b ha hb => rw [map_add, ha, hb, add_zero]

@[simp]
theorem toAmbientQuot_delta :
    C.toAmbientQuot ⟨C.delta, C.mem_deltaOrth_iff.mpr
      ((integralNorm_apply L C.delta).symm.trans C.integralNorm_delta)⟩ = 0 := by
  rw [toAmbientQuot, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    radicalQuotientMap_eq_zero_iff]
  exact C.restrict_delta_mem_radical C.deltaOrth le_rfl _

@[simp]
theorem toSpanQuot_delta : C.toSpanQuot ⟨C.delta, C.delta_mem_span⟩ = 0 := by
  rw [toSpanQuot, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    radicalQuotientMap_eq_zero_iff]
  exact C.restrict_delta_mem_radical C.span C.span_le_deltaOrth _

/-- The kernel of `M → M / ℤδ` is `ℤδ`. -/
theorem toSpanQuot_eq_zero_iff (x : C.span) : C.toSpanQuot x = 0 ↔ (x : L) ∈ ℤ ∙ C.delta := by
  constructor
  · intro hx
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℤ) (v := (C : ZMod n → L))).mp
      (by rw [← span_def]; exact x.property)
    have hnorm : L.integralNorm (∑ i : ZMod n, t i • C i) = 0 := by
      have h0 : L.integralForm (x : L) (x : L) = 0 := by
        simpa [hx] using (C.integralForm_toSpanQuot x x).symm
      rw [ht, integralNorm_apply, h0]
    have hall := C.eq_const_of_sum_sub_sq_eq_zero t hnorm
    refine mem_span_singleton.mpr ⟨t 0, ?_⟩
    rw [← ht, delta_def, smul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [hall i]
  · intro hx
    obtain ⟨k, hk⟩ := mem_span_singleton.mp hx
    have : x = k • ⟨C.delta, C.delta_mem_span⟩ := Subtype.ext hk.symm
    rw [this, map_zsmul, C.toSpanQuot_delta, smul_zero]

/-- The saturation index `s = |(L / M)_tors|` of the cycle span in `L`. -/
noncomputable def saturationIndex : ℕ :=
  Nat.card (Submodule.torsion ℤ (L ⧸ C.span))

/-! ## Type `-A_{n-1}` identification of `M / ℤδ` -/

private theorem sum_zmod_eq_sum_fin {M : Type*} [AddCommMonoid M] (f : ZMod n → M) :
    ∑ j : ZMod n, f j = ∑ k : Fin n, f (k : ZMod n) := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne n) with ⟨m, rfl⟩
  refine sum_congr rfl fun k _ ↦ ?_
  have hk : ((k : Fin (m + 1)).val : ZMod (m + 1)) = k := ZMod.natCast_zmod_val k
  exact congrArg f hk.symm

private theorem sum_zmod_sub_one {M : Type*} [AddCommMonoid M] (f : ZMod n → M)
    (hlast : f ((n - 1 : ℕ) : ZMod n) = 0) :
    ∑ j : ZMod n, f j = ∑ k : Fin (n - 1), f (k : ZMod n) := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne n) with ⟨m, rfl⟩
  rw [sum_zmod_eq_sum_fin, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hlast' : f (m : ZMod m.succ) = 0 := by simpa using hlast
  rw [hlast', add_zero]
  exact rfl

private theorem linearIndependent_toSpanQuot_fin :
    LinearIndependent ℤ
      (fun k : Fin (n - 1) ↦ C.toSpanQuot ⟨C (k : ZMod n), C.mem_span_cycle _⟩) := by
  refine Fintype.linearIndependent_iff.mpr fun t ht k ↦ ?_
  let s : ZMod n → ℤ := fun j ↦ if hj : j.val < n - 1 then t ⟨j.val, hj⟩ else 0
  have hs_last : s ((n - 1 : ℕ) : ZMod n) = 0 := by
    have hlt : ¬ ((n - 1 : ℕ) : ZMod n).val < n - 1 := by
      rw [ZMod.val_natCast_of_lt (Nat.sub_lt (NeZero.pos n) one_pos)]; exact lt_irrefl _
    dsimp [s]; split_ifs; exact rfl
  have hs_fin : ∀ m : Fin (n - 1), s (m : ZMod n) = t m := fun m ↦ by
    have hm : ((m : ZMod n)).val < n - 1 := by
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le m.isLt (Nat.sub_le n 1))]; exact m.isLt
    dsimp [s]; split_ifs
    congr 1; ext; exact ZMod.val_natCast_of_lt (lt_of_lt_of_le m.isLt (Nat.sub_le n 1))
  have hsum : (⟨∑ j : ZMod n, s j • C j,
      sum_mem fun j _ ↦ smul_mem _ _ (C.mem_span_cycle j)⟩ : C.span) =
      ∑ m : Fin (n - 1), t m • ⟨C (m : ZMod n), C.mem_span_cycle _⟩ := by
    have h1 : (⟨∑ j : ZMod n, s j • C j,
        sum_mem fun j _ ↦ smul_mem _ _ (C.mem_span_cycle j)⟩ : C.span) =
        ∑ j : ZMod n, s j • ⟨C j, C.mem_span_cycle j⟩ := by ext; simp
    rw [h1, sum_zmod_sub_one _ (by ext; simp [hs_last])]
    exact sum_congr rfl fun m _ ↦ by rw [hs_fin m]
  have hs : ∑ j : ZMod n, s j • C j ∈ ℤ ∙ C.delta := by
    rw [← C.toSpanQuot_eq_zero_iff ⟨_, sum_mem fun j _ ↦ smul_mem _ _ (C.mem_span_cycle j)⟩,
      hsum, map_sum]
    simpa only [map_zsmul] using ht
  obtain ⟨c, hc⟩ := mem_span_singleton.mp hs
  have hcoeff : ∀ j, s j = c := fun j ↦ sub_eq_zero.mp <|
    (C.sum_smul_eq_zero_iff (fun i ↦ s i - c)).mp (by
      simp_rw [sub_smul, sum_sub_distrib, ← smul_sum, ← C.delta_def, hc]
      exact sub_self _) j
  rw [← hs_fin k, hcoeff _, ← hcoeff ((n - 1 : ℕ) : ZMod n), hs_last]

private theorem span_toSpanQuot_fin_eq_top :
    ⊤ ≤ Submodule.span ℤ
      (Set.range fun k : Fin (n - 1) ↦ C.toSpanQuot ⟨C (k : ZMod n), C.mem_span_cycle _⟩) := by
  rintro x _
  obtain ⟨u, rfl⟩ := C.toSpanQuot_surjective x
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℤ) (v := (C : ZMod n → L))).mp
    (by rw [← span_def]; exact u.property)
  let d := c ((n - 1 : ℕ) : ZMod n)
  have heq : u - d • ⟨C.delta, C.delta_mem_span⟩ =
      ∑ j : ZMod n, (c j - d) • ⟨C j, C.mem_span_cycle j⟩ := by
    apply Subtype.ext
    simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, Submodule.coe_sum]
    rw [← hc, C.delta_def, smul_sum]
    simp only [sub_smul, sum_sub_distrib]
  have h1 : C.toSpanQuot u = C.toSpanQuot (u - d • ⟨C.delta, C.delta_mem_span⟩) := by
    rw [map_sub, map_zsmul, C.toSpanQuot_delta, smul_zero, sub_zero]
  rw [h1, heq, sum_zmod_sub_one _ (by rw [sub_self, zero_smul]), map_sum]
  exact sum_mem fun k _ ↦ by rw [map_zsmul]; exact smul_mem _ _ (subset_span ⟨k, rfl⟩)

/-- The standard `ℤ`-basis of `M / ℤδ` given by the classes of `D₀, …, D_{n-2}`. -/
noncomputable def spanQuotBasis : Basis (Fin (n - 1)) ℤ C.spanQuot :=
  Basis.mk C.linearIndependent_toSpanQuot_fin C.span_toSpanQuot_fin_eq_top

@[simp]
theorem spanQuotBasis_apply (k : Fin (n - 1)) :
    C.spanQuotBasis k = C.toSpanQuot ⟨C (k : ZMod n), C.mem_span_cycle _⟩ := by
  simp [spanQuotBasis]

/-- **The quotient `M / ℤδ` has Gram matrix `-A_{n-1}` in the basis `D₀, …, D_{n-2}`.** -/
@[simp]
theorem gramMatrix_spanQuotBasis :
    C.spanQuot.gramMatrix C.spanQuotBasis = -CartanMatrix.A (n - 1) := by
  ext i j
  rw [gramMatrix_apply, spanQuotBasis_apply, spanQuotBasis_apply, C.integralForm_toSpanQuot,
    C.integralForm_apply, Matrix.neg_apply, CartanMatrix.A]
  have hi : i.val < n - 1 := i.isLt
  have hj : j.val < n - 1 := j.isLt
  have hcast : ((i : ZMod n) = (j : ZMod n)) ↔ i = j := by
    rw [← (ZMod.val_injective (n := n)).eq_iff, ZMod.val_natCast_of_lt (by omega : i.val < n),
      ZMod.val_natCast_of_lt (by omega : j.val < n), Fin.val_inj]
  have hplus : ((j : ZMod n) = (i : ZMod n) + 1) ↔ (j.val : ℤ) = i.val + 1 := by
    rw [← Nat.cast_add_one, ← (ZMod.val_injective (n := n)).eq_iff,
      ZMod.val_natCast_of_lt (by omega : j.val < n),
      ZMod.val_natCast_of_lt (by omega : i.val + 1 < n)]
    omega
  have hminus : ((j : ZMod n) = (i : ZMod n) - 1) ↔ (i.val : ℤ) = j.val + 1 := by
    rw [eq_sub_iff_add_eq, eq_comm, ← Nat.cast_add_one, ← (ZMod.val_injective (n := n)).eq_iff,
      ZMod.val_natCast_of_lt (by omega : i.val < n),
      ZMod.val_natCast_of_lt (by omega : j.val + 1 < n)]
    omega
  simp only [hcast, hplus, hminus]
  split_ifs with h1 h2 h3 <;> simp <;> omega

/-- **The quotient `M / ℤδ` is isometric to `-A_{n-1}`.** -/
noncomputable def spanQuotIsometryNegTypeA :
    Isometry C.spanQuot (-typeARootLattice (n - 1)) :=
  let M := -typeARootLattice (n - 1)
  let e : ↥(typeARootLattice (n - 1)) ≃ₗ[ℤ] ↥M :=
    LinearEquiv.ofEq (typeARootLattice (n - 1)).carrier M.carrier
      (neg_carrier (typeARootLattice (n - 1))).symm
  Isometry.ofGramMatrixEq C.spanQuotBasis ((typeASimpleRootBasis (n - 1)).map e) (by
    ext i j
    rw [C.gramMatrix_spanQuotBasis, Matrix.neg_apply, gramMatrix_apply]
    simp_rw [Basis.map_apply]
    have h := intCast_gramMatrix_apply (typeARootLattice (n - 1))
      (typeASimpleRootBasis (n - 1)) i j
    rw [gramMatrix_typeASimpleRootBasis] at h
    have hcoe : ∀ k : Fin (n - 1),
        ((e (typeASimpleRootBasis (n - 1) k) : M) : Fin (n - 1) → ℚ) =
        (typeASimpleRootBasis (n - 1) k : Fin (n - 1) → ℚ) := fun _ ↦ rfl
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_neg, integralForm_cast, neg_form, LinearMap.neg_apply]
    rw [hcoe i, hcoe j]
    exact congrArg Neg.neg h)

/-- **`M / ℤδ` is negative definite.** -/
theorem spanQuot_isNegDef : C.spanQuot.IsNegDef :=
  (C.spanQuotIsometryNegTypeA).isNegDef_iff.mpr
    ((isNegDef_neg_iff _).mpr (isPosDef_typeARootLattice (n - 1)))

/-- **`M / ℤδ` has rank `n - 1`.** -/
theorem finrank_spanQuot : Module.finrank ℤ C.spanQuot = n - 1 := by
  simpa using Module.finrank_eq_card_basis C.spanQuotBasis

/-- **`M / ℤδ` has discriminant `n`.** -/
@[simp]
theorem discriminant_spanQuot : C.spanQuot.discriminant = n := by
  rw [C.spanQuotIsometryNegTypeA.discriminant_eq, discriminant_neg, discriminant_def,
    determinant_typeARootLattice, ← Int.natCast_one, ← Int.natCast_add,
    Int.natAbs_natCast, Nat.sub_add_cancel (NeZero.pos n)]

/-! ## Splitting vector `e` and orthogonal complement `Eₑ` -/

/-- A splitting vector `e ∈ L` for a null cycle `C`, satisfying `δ · e = 1`. -/
structure Splitting (C : NullCycle L n) where
  /-- The splitting vector `e ∈ L`. -/
  e : L
  /-- The normalization `δ · e = 1`. -/
  integralForm_delta_e : L.integralForm C.delta e = 1

/-- Every null cycle in a unimodular lattice admits a splitting vector `e ∈ L` with
`δ · e = 1`. -/
theorem exists_splitting (hL : L.IsUnimodular) : Nonempty C.Splitting := by
  obtain ⟨e, he⟩ := hL.exists_integralForm_eq_one C.isPrimitive_sum
  exact ⟨⟨e, he⟩⟩

namespace Splitting

variable {C : NullCycle L n} (S : C.Splitting)

theorem integralForm_e_delta : L.integralForm S.e C.delta = 1 :=
  (L.isSymm_integralForm.eq _ _).trans S.integralForm_delta_e

/-- The orthogonal complement `Eₑ = (ℤe + ℤδ)^⊥` inside `L`. -/
noncomputable def perp : Submodule ℤ L :=
  L.integralForm.orthogonal (Submodule.span ℤ {C.delta, S.e})

@[simp]
theorem mem_perp_iff {x : L} :
    x ∈ S.perp ↔ L.integralForm C.delta x = 0 ∧ L.integralForm S.e x = 0 := by
  rw [perp, LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun hx ↦ ⟨hx _ (subset_span (by simp)), hx _ (subset_span (by simp))⟩,
    fun ⟨h1, h2⟩ y hy ↦ ?_⟩
  induction hy using Submodule.span_induction with
  | mem _ hz => rcases hz with rfl | rfl <;> assumption
  | zero => simp
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul c _ _ ha => simp [ha]

theorem perp_le_deltaOrth : S.perp ≤ C.deltaOrth :=
  fun _ hx ↦ C.mem_deltaOrth_iff.mpr (S.mem_perp_iff.mp hx).1

private theorem mem_perp_projFun (x : L) :
    x - L.integralForm C.delta x • S.e -
      (L.integralForm S.e x - L.integralNorm S.e * L.integralForm C.delta x) • C.delta ∈
        S.perp := by
  rw [S.mem_perp_iff]
  have hn : L.integralForm C.delta C.delta = 0 := by
    rw [← integralNorm_apply, C.integralNorm_delta]
  constructor
  · simp [S.integralForm_delta_e, hn]
  · simp only [map_sub, map_zsmul, smul_eq_mul, S.integralForm_e_delta, ← integralNorm_apply]
    ring

/-- The canonical projection `L → Eₑ` along `ℤe + ℤδ`. -/
noncomputable def projPerp : L →ₗ[ℤ] S.perp where
  toFun x := ⟨x - L.integralForm C.delta x • S.e -
    (L.integralForm S.e x - L.integralNorm S.e * L.integralForm C.delta x) • C.delta,
    S.mem_perp_projFun x⟩
  map_add' x y := Subtype.ext <| by
    simp only [Submodule.coe_add, map_add, sub_smul, add_smul, mul_add]; abel
  map_smul' c x := Subtype.ext <| by
    simp only [RingHom.id_apply, SetLike.val_smul, map_zsmul, smul_eq_mul, smul_sub, ← mul_smul]
    module

theorem coe_projPerp (x : L) :
    (S.projPerp x : L) = x - L.integralForm C.delta x • S.e -
      (L.integralForm S.e x - L.integralNorm S.e * L.integralForm C.delta x) • C.delta := by
  exact rfl

@[simp]
theorem projPerp_of_mem_perp (y : S.perp) : S.projPerp y = y := by
  have hy := S.mem_perp_iff.mp y.property
  exact Subtype.ext (by simp [S.coe_projPerp, hy.1, hy.2])

theorem projPerp_of_mem_deltaOrth (x : C.deltaOrth) :
    (S.projPerp x : L) = x - L.integralForm S.e x • C.delta := by
  simp only [S.coe_projPerp, C.mem_deltaOrth_iff.mp x.property, zero_smul, sub_zero, mul_zero]

@[simp]
theorem projPerp_delta : S.projPerp C.delta = 0 := by
  have hn : L.integralForm C.delta C.delta = 0 :=
    (integralNorm_apply L C.delta).symm.trans C.integralNorm_delta
  exact Subtype.ext (by simp [S.coe_projPerp, hn, S.integralForm_e_delta])

@[simp]
theorem projPerp_e : S.projPerp S.e = 0 :=
  Subtype.ext (by simp [S.coe_projPerp, S.integralForm_delta_e, ← integralNorm_apply])

private theorem integralForm_restrict_perp_injective (hL : L.IsUnimodular) :
    Function.Injective (L.restrict S.perp).integralForm := by
  have _ : L.IsNondegenerate := ⟨hL.nondegenerate⟩
  have hL_inj := (L.isUnimodular_iff_integralForm_bijective.mp hL).1
  intro x y hxy
  have hzero : ∀ z : S.perp, L.integralForm ((L.restrictCarrierEquiv S.perp).symm x -
      (L.restrictCarrierEquiv S.perp).symm y : S.perp) z = 0 := fun z ↦ by
    have hz := LinearMap.congr_fun hxy (L.restrictCarrierEquiv S.perp z)
    simp only [Submodule.coe_sub, map_sub, LinearMap.sub_apply, sub_eq_zero,
      ← L.integralForm_restrictCarrierEquiv, LinearEquiv.apply_symm_apply]
    exact hz
  have hall : ∀ w : L, L.integralForm ((L.restrictCarrierEquiv S.perp).symm x -
      (L.restrictCarrierEquiv S.perp).symm y : S.perp) w = 0 := fun w ↦ by
    have hw := S.mem_perp_iff.mp ((L.restrictCarrierEquiv S.perp).symm x -
      (L.restrictCarrierEquiv S.perp).symm y).property
    have hdecomp : w = L.integralForm C.delta w • S.e +
        (L.integralForm S.e w - L.integralNorm S.e * L.integralForm C.delta w) • C.delta +
        S.projPerp w := by rw [S.coe_projPerp]; abel
    rw [hdecomp, map_add, map_add, map_zsmul, map_zsmul, L.isSymm_integralForm.eq _ S.e,
      hw.2, L.isSymm_integralForm.eq _ C.delta, hw.1, hzero (S.projPerp w)]
    simp
  exact (L.restrictCarrierEquiv S.perp).symm.injective
    (sub_eq_zero.mp (Subtype.ext (hL_inj (LinearMap.ext fun w ↦ by simpa using hall w))))

theorem isUnimodular_restrict_perp (hL : L.IsUnimodular) : (L.restrict S.perp).IsUnimodular := by
  have _ : L.IsNondegenerate := ⟨hL.nondegenerate⟩
  have hinj := S.integralForm_restrict_perp_injective hL
  have _ : (L.restrict S.perp).IsNondegenerate :=
    ⟨(L.restrict S.perp).nondegenerate_integralForm_iff.mp ⟨fun x hx ↦ hinj <| by
        rw [map_zero]; exact LinearMap.ext hx,
      fun x hx ↦ hinj <| by
        rw [map_zero]; exact LinearMap.ext fun y ↦
          ((L.restrict S.perp).isSymm_integralForm.eq x y).trans (hx y)⟩⟩
  rw [isUnimodular_iff_integralForm_bijective]
  refine ⟨hinj, fun φ ↦ ?_⟩
  let ψ : L →ₗ[ℤ] ℤ := (φ.comp (L.restrictCarrierEquiv S.perp).toLinearMap).comp S.projPerp
  obtain ⟨v, hv⟩ := (L.isUnimodular_iff_integralForm_bijective.mp hL).2 ψ
  have hvmem : v ∈ S.perp := S.mem_perp_iff.mpr
    ⟨by simpa [ψ, S.projPerp_delta] using
        (L.isSymm_integralForm.eq C.delta v).trans (LinearMap.congr_fun hv C.delta),
      by simpa [ψ, S.projPerp_e] using
        (L.isSymm_integralForm.eq S.e v).trans (LinearMap.congr_fun hv S.e)⟩
  refine ⟨L.restrictCarrierEquiv S.perp ⟨v, hvmem⟩, LinearMap.ext fun z ↦ ?_⟩
  obtain ⟨z', rfl⟩ := (L.restrictCarrierEquiv S.perp).surjective z
  rw [L.integralForm_restrictCarrierEquiv]
  simpa [ψ, S.projPerp_of_mem_perp] using LinearMap.congr_fun hv z'

private noncomputable def toAmbientPerp : S.perp →ₗ[ℤ] C.ambientQuot :=
  C.toAmbientQuot.comp (Submodule.inclusion S.perp_le_deltaOrth)

private theorem toAmbientPerp_injective (hL : L.IsUnimodular) :
    Function.Injective S.toAmbientPerp := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply (L.restrictCarrierEquiv S.perp).injective
  rw [map_zero]
  refine S.integralForm_restrict_perp_injective hL (LinearMap.ext fun y ↦ ?_)
  obtain ⟨y', rfl⟩ := (L.restrictCarrierEquiv S.perp).surjective y
  have h := C.integralForm_toAmbientQuot (Submodule.inclusion S.perp_le_deltaOrth x)
    (Submodule.inclusion S.perp_le_deltaOrth y')
  rw [toAmbientPerp, LinearMap.comp_apply] at hx
  rw [hx, map_zero, LinearMap.zero_apply] at h
  simpa [L.integralForm_restrictCarrierEquiv] using h.symm

private theorem toAmbientQuot_eq_toAmbientPerp_projPerp (x : C.deltaOrth) :
    C.toAmbientQuot x = S.toAmbientPerp (S.projPerp x) := by
  have hsub : (Submodule.inclusion S.perp_le_deltaOrth (S.projPerp x) : C.deltaOrth) =
      x - L.integralForm S.e x • ⟨C.delta, C.mem_deltaOrth_iff.mpr
        ((integralNorm_apply L C.delta).symm.trans C.integralNorm_delta)⟩ :=
    Subtype.ext (S.projPerp_of_mem_deltaOrth x)
  rw [toAmbientPerp, LinearMap.comp_apply, hsub, map_sub, map_zsmul, C.toAmbientQuot_delta,
    smul_zero, sub_zero]

/-- The canonical isometry `E = δ^⊥ / ℤδ ≅ Eₑ` induced by a splitting `e · δ = 1`. -/
noncomputable def ambientIsometry (hL : L.IsUnimodular) :
    Isometry C.ambientQuot (L.restrict S.perp) := by
  let f : L.restrict S.perp →ₗ[ℤ] C.ambientQuot :=
    S.toAmbientPerp.comp (L.restrictCarrierEquiv S.perp).symm.toLinearMap
  have hbij : Function.Bijective f :=
    ⟨(S.toAmbientPerp_injective hL).comp (L.restrictCarrierEquiv S.perp).symm.injective,
      fun z ↦ by
        obtain ⟨x, rfl⟩ := C.toAmbientQuot_surjective z
        exact ⟨L.restrictCarrierEquiv S.perp (S.projPerp x), by
          simp [f, S.toAmbientQuot_eq_toAmbientPerp_projPerp]⟩⟩
  refine (Isometry.ofCarrierEquiv (LinearEquiv.ofBijective f hbij) fun x y ↦ ?_).symm
  obtain ⟨x', rfl⟩ := (L.restrictCarrierEquiv S.perp).surjective x
  obtain ⟨y', rfl⟩ := (L.restrictCarrierEquiv S.perp).surjective y
  simp [f, toAmbientPerp, C.integralForm_toAmbientQuot, L.integralForm_restrictCarrierEquiv]

/-- The intersection `M₀ = M ∩ Eₑ` inside `Eₑ`. -/
noncomputable def spanPerp : Submodule ℤ S.perp :=
  C.span.comap S.perp.subtype

/-- The saturation `M₀^sat` of `M₀ = M ∩ Eₑ` inside `Eₑ`. -/
noncomputable def spanSat : Submodule ℤ S.perp :=
  (Submodule.torsion ℤ (S.perp ⧸ S.spanPerp)).comap S.spanPerp.mkQ

theorem spanPerp_le_spanSat : S.spanPerp ≤ S.spanSat := fun x hx ↦ by
  simp only [spanSat, Submodule.mem_comap, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero _).mpr hx, zero_mem]

/-- The splitting decomposes `L / M` as `(Eₑ / M₀) × ℤ`. -/
noncomputable def quotEquivProd : (L ⧸ C.span) ≃ₗ[ℤ] (S.perp ⧸ S.spanPerp) × ℤ :=
  let toRaw : L →ₗ[ℤ] (S.perp ⧸ S.spanPerp) × ℤ :=
    { toFun x := (S.spanPerp.mkQ (S.projPerp x), L.integralForm C.delta x)
      map_add' x y := by simp
      map_smul' c x := by simp }
  let toHom : (L ⧸ C.span) →ₗ[ℤ] (S.perp ⧸ S.spanPerp) × ℤ :=
    C.span.liftQ toRaw fun x hx ↦ by
      simp only [LinearMap.mem_ker, toRaw, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨?_, C.mem_deltaOrth_iff.mp (C.span_le_deltaOrth hx)⟩
      rw [spanPerp, Submodule.mem_comap, Submodule.coe_subtype,
        S.projPerp_of_mem_deltaOrth ⟨x, C.span_le_deltaOrth hx⟩]
      exact sub_mem hx (smul_mem _ _ C.delta_mem_span)
  let invHom : (S.perp ⧸ S.spanPerp) × ℤ →ₗ[ℤ] (L ⧸ C.span) :=
    (S.spanPerp.liftQ (C.span.mkQ.comp S.perp.subtype) fun y hy ↦ by
      rw [spanPerp, Submodule.mem_comap] at hy
      simpa [LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero] using hy).comp
        (LinearMap.fst ℤ (S.perp ⧸ S.spanPerp) ℤ) +
    (LinearMap.toSpanSingleton ℤ (L ⧸ C.span) (C.span.mkQ S.e)).comp
      (LinearMap.snd ℤ (S.perp ⧸ S.spanPerp) ℤ)
  LinearEquiv.ofLinearMap toHom invHom
    (LinearMap.ext fun ⟨u, a⟩ ↦ by
      induction u using Submodule.Quotient.induction_on with | _ y =>
      dsimp only [toHom, toRaw, invHom]
      simp only [LinearMap.comp_apply, LinearMap.add_apply, Submodule.liftQ_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, Submodule.mkQ_apply, Submodule.coe_subtype,
        LinearMap.toSpanSingleton_apply, LinearMap.id_apply]
      ext <;> simp [S.projPerp_of_mem_perp, (S.mem_perp_iff.mp y.property).1,
        S.integralForm_delta_e])
    (LinearMap.ext fun z ↦ by
      induction z using Submodule.Quotient.induction_on with | _ x =>
      have hdiff : (S.projPerp x : L) + L.integralForm C.delta x • S.e - x =
          -(L.integralForm S.e x - L.integralNorm S.e * L.integralForm C.delta x) • C.delta := by
        rw [S.coe_projPerp]; module
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toHom, invHom, Submodule.liftQ_apply,
        LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply,
        LinearMap.toSpanSingleton_apply]
      have hto1 : (toRaw x).1 = S.spanPerp.mkQ (S.projPerp x) := rfl
      have hto2 : (toRaw x).2 = L.integralForm C.delta x := rfl
      rw [hto1, hto2, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply,
        Submodule.coe_subtype, ← map_zsmul C.span.mkQ, ← map_add C.span.mkQ,
        Submodule.mkQ_apply, Submodule.Quotient.eq, hdiff]
      exact smul_mem _ _ C.delta_mem_span)

/-- The saturation index `s = |(L / M)_tors|` equals `|(Eₑ / M₀)_tors|`. -/
theorem saturationIndex_eq :
    C.saturationIndex = Nat.card (Submodule.torsion ℤ (S.perp ⧸ S.spanPerp)) := by
  have heq : Nonempty (Submodule.torsion ℤ (L ⧸ C.span) ≃ₗ[ℤ]
      Submodule.torsion ℤ (S.perp ⧸ S.spanPerp)) := ⟨{
    toFun z := ⟨(S.quotEquivProd (z : L ⧸ C.span)).1, by
      obtain ⟨c, hc⟩ := (Submodule.mem_torsion_iff _).mp z.property
      refine (Submodule.mem_torsion_iff _).mpr ⟨c, ?_⟩
      have hz0 : (c : ℤ) • S.quotEquivProd (z : L ⧸ C.span) = 0 := by
        rw [← map_zsmul S.quotEquivProd (c : ℤ) (z : L ⧸ C.span), ← Submonoid.smul_def, hc,
          map_zero]
      simpa [Submonoid.smul_def] using congrArg Prod.fst hz0⟩
    invFun u := ⟨S.quotEquivProd.symm ((u : S.perp ⧸ S.spanPerp), 0), by
      obtain ⟨c, hc⟩ := (Submodule.mem_torsion_iff _).mp u.property
      refine (Submodule.mem_torsion_iff _).mpr ⟨c, ?_⟩
      rw [Submonoid.smul_def, ← map_smul S.quotEquivProd.symm (c : ℤ), Prod.smul_mk, smul_zero,
        ← Submonoid.smul_def, hc]; simp⟩
    map_add' _ _ := Subtype.ext (by simp)
    map_smul' _ _ := Subtype.ext (by simp)
    left_inv z := Subtype.ext <| by
      obtain ⟨c, hc⟩ := (Submodule.mem_torsion_iff _).mp z.property
      have hz0 : (c : ℤ) • S.quotEquivProd (z : L ⧸ C.span) = 0 := by
        rw [← map_zsmul S.quotEquivProd (c : ℤ) (z : L ⧸ C.span), ← Submonoid.smul_def, hc,
          map_zero]
      have h2 := (smul_eq_zero.mp (congrArg Prod.snd hz0)).resolve_left
        (nonZeroDivisors.ne_zero c.property)
      exact S.quotEquivProd.injective (Prod.ext (by simp) (by simp [h2]))
    right_inv u := Subtype.ext (by simp) }⟩
  exact Nat.card_congr heq.some.toEquiv

/-- The canonical isometry `M / ℤδ ≅ M₀ = M ∩ Eₑ`. -/
noncomputable def spanPerpIsometry :
    Isometry C.spanQuot (L.restrict (S.spanPerp.map S.perp.subtype)) := by
  let M₀ := S.spanPerp.map S.perp.subtype
  have hle : M₀ ≤ C.span := Submodule.map_le_iff_le_comap.mpr le_rfl
  let f : L.restrict M₀ →ₗ[ℤ] C.spanQuot :=
    (C.toSpanQuot.comp (Submodule.inclusion hle)).comp
      (L.restrictCarrierEquiv M₀).symm.toLinearMap
  have hbij : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨x', rfl⟩ := (L.restrictCarrierEquiv M₀).surjective x
      obtain ⟨y, _, hyx⟩ := Submodule.mem_map.mp x'.property
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
        LinearMap.comp_apply, C.toSpanQuot_eq_zero_iff, Submodule.coe_inclusion] at hx
      obtain ⟨k, hk⟩ := mem_span_singleton.mp hx
      have hk0 : k = 0 := by
        have h1 := (S.mem_perp_iff.mp y.property).2
        rw [show (y : L) = k • C.delta from hyx.trans hk.symm, map_zsmul, smul_eq_mul,
          S.integralForm_e_delta, mul_one] at h1
        exact h1
      rw [hk0, zero_smul] at hk
      exact (L.restrictCarrierEquiv M₀).symm.injective (Subtype.ext (by simpa using hk.symm))
    · obtain ⟨u, rfl⟩ := C.toSpanQuot_surjective z
      let w : C.deltaOrth := ⟨u, C.span_le_deltaOrth u.property⟩
      have hv_span : (S.projPerp w : L) ∈ C.span :=
        S.projPerp_of_mem_deltaOrth w ▸ sub_mem u.property (smul_mem _ _ C.delta_mem_span)
      refine ⟨L.restrictCarrierEquiv M₀ ⟨(S.projPerp w : L), ⟨S.projPerp w, hv_span, rfl⟩⟩, ?_⟩
      have huv : Submodule.inclusion hle ⟨(S.projPerp w : L), ⟨S.projPerp w, hv_span, rfl⟩⟩ =
          u - L.integralForm S.e u • ⟨C.delta, C.delta_mem_span⟩ :=
        Subtype.ext (S.projPerp_of_mem_deltaOrth w)
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
        LinearMap.comp_apply, huv, map_sub, map_zsmul, C.toSpanQuot_delta, smul_zero, sub_zero]
  refine (Isometry.ofCarrierEquiv (LinearEquiv.ofBijective f hbij) fun x y ↦ ?_).symm
  obtain ⟨x', rfl⟩ := (L.restrictCarrierEquiv M₀).surjective x
  obtain ⟨y', rfl⟩ := (L.restrictCarrierEquiv M₀).surjective y
  simp [f, C.integralForm_toSpanQuot, L.integralForm_restrictCarrierEquiv]

end Splitting

/-- **`E = δ^⊥ / ℤδ` is unimodular when `L` is unimodular.** -/
theorem ambientQuot_isUnimodular (hL : L.IsUnimodular) : C.ambientQuot.IsUnimodular := by
  obtain ⟨S⟩ := C.exists_splitting hL
  exact (S.ambientIsometry hL).isUnimodular_iff.mpr (S.isUnimodular_restrict_perp hL)

/-- **`E = δ^⊥ / ℤδ` is even whenever `L` has even norm on `δ^⊥`.** -/
theorem ambientQuot_isEven (heven : ∀ x : C.deltaOrth, Even (L.integralNorm x)) :
    C.ambientQuot.IsEven :=
  ((isEven_restrict_iff L C.deltaOrth).mpr heven).radicalQuotient

/-- When `L` is unimodular, the kernel of `δ^⊥ → E` is `ℤδ`. -/
theorem toAmbientQuot_eq_zero_iff (hL : L.IsUnimodular) (x : C.deltaOrth) :
    C.toAmbientQuot x = 0 ↔ (x : L) ∈ ℤ ∙ C.delta := by
  constructor
  · intro hx
    obtain ⟨S⟩ := C.exists_splitting hL
    have hy0 : S.projPerp x = 0 := S.toAmbientPerp_injective hL <| by
      rw [← S.toAmbientQuot_eq_toAmbientPerp_projPerp, hx, map_zero]
    have hxe := S.projPerp_of_mem_deltaOrth x
    rw [hy0, ZeroMemClass.coe_zero] at hxe
    exact mem_span_singleton.mpr ⟨L.integralForm S.e x, (sub_eq_zero.mp hxe.symm).symm⟩
  · intro hx
    obtain ⟨k, hk⟩ := mem_span_singleton.mp hx
    have hsub : x = k • ⟨C.delta, C.mem_deltaOrth_iff.mpr
        ((integralNorm_apply L C.delta).symm.trans C.integralNorm_delta)⟩ := Subtype.ext hk.symm
    rw [hsub, map_zsmul, C.toAmbientQuot_delta, smul_zero]

private noncomputable def tmulOne (L : IntegralLattice V) (M : Submodule ℤ L) : M →ₗ[ℤ] ℚ ⊗[ℤ] M :=
  { toFun s := (1 : ℚ) ⊗ₜ[ℤ] s
    map_add' _ _ := TensorProduct.tmul_add _ _ _
    map_smul' c s := by simp [TensorProduct.tmul_smul] }

private noncomputable def satSubLattice (S : C.Splitting) : Submodule ℤ
    (ℚ ⊗[ℤ] ↥(S.spanSat.map S.perp.subtype)) :=
  ((S.spanPerp.map S.perp.subtype).comap (S.spanSat.map S.perp.subtype).subtype).map
    (tmulOne L (S.spanSat.map S.perp.subtype))

private theorem isFullLattice_satSubLattice (S : C.Splitting) :
    (C.satSubLattice S).IsFullLattice ℚ := by
  let M_sat := S.spanSat.map S.perp.subtype
  let L_sat := L.restrict M_sat
  have _ : Module.Finite ℤ L_sat.carrier :=
    Module.Finite.iff_fg.mpr (Submodule.IsLattice.fg ℚ L_sat.carrier)
  have hfg : (C.satSubLattice S).FG := (IsNoetherian.noetherian _).map (tmulOne L M_sat)
  refine { toIsLattice := Submodule.IsLattice.of_fg ℚ hfg, span_eq_top := top_unique ?_ }
  rw [← L_sat.isFullLattice.span_eq_top, Submodule.span_le]
  intro x hx
  obtain ⟨s, rfl⟩ := (mem_restrict_carrier_iff L M_sat x).mp hx
  obtain ⟨y, hy, hys⟩ := Submodule.mem_map.mp s.property
  obtain ⟨c, hc⟩ := (Submodule.mem_torsion_iff _).mp hy
  have hcy : (c : ℤ) • y ∈ S.spanPerp := by
    rw [← Submodule.Quotient.mk_eq_zero S.spanPerp, ← S.spanPerp.mkQ_apply, map_zsmul,
      ← Submonoid.smul_def, hc]
  have hcx : (c : ℤ) • ((1 : ℚ) ⊗ₜ[ℤ] s) ∈ C.satSubLattice S :=
    ⟨(c : ℤ) • s, ⟨(c : ℤ) • y, hcy, by simp [hys]⟩, by simp [tmulOne]⟩
  have hmem := (Submodule.span ℚ (C.satSubLattice S : Set (ℚ ⊗[ℤ] M_sat))).smul_mem
    ((c : ℤ) : ℚ)⁻¹ (Submodule.subset_span hcx)
  rwa [← Int.cast_smul_eq_zsmul ℚ, smul_smul,
    inv_mul_cancel₀ (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero c.property)), one_smul] at hmem

private theorem satSubLattice_le (S : C.Splitting) :
    C.satSubLattice S ≤ (L.restrict (S.spanSat.map S.perp.subtype)).carrier := by
  rintro _ ⟨y, _, rfl⟩
  exact (mem_restrict_carrier_iff L _ _).mpr ⟨y, rfl⟩

private theorem mk_tmul_injective (L : IntegralLattice V) (M_sat : Submodule ℤ L) :
    Function.Injective (fun s : M_sat ↦ (1 : ℚ) ⊗ₜ[ℤ] s) := fun s₁ s₂ h ↦ by
  have h' := congrArg (L.restrictMap M_sat) h
  rw [restrictMap_tmul, restrictMap_tmul, one_smul, one_smul] at h'
  exact Subtype.ext (Subtype.ext h')

private theorem discriminant_satSubLattice_eq (S : C.Splitting) :
    let M_sat := S.spanSat.map S.perp.subtype
    let _ : (C.satSubLattice S).IsFullLattice ℚ := C.isFullLattice_satSubLattice S
    ((L.restrict M_sat).restrictFull (C.satSubLattice S) (C.satSubLattice_le S)).discriminant =
      n := by
  intro M_sat _
  let M₀ := S.spanPerp.map S.perp.subtype
  let L_sat := L.restrict M_sat
  let L_sub := L_sat.restrictFull (C.satSubLattice S) (C.satSubLattice_le S)
  have h0_le : M₀ ≤ M_sat := Submodule.map_mono S.spanPerp_le_spanSat
  let f : L.restrict M₀ →ₗ[ℤ] L_sub :=
    { toFun x :=
        ⟨1 ⊗ₜ[ℤ] Submodule.inclusion h0_le ((L.restrictCarrierEquiv M₀).symm x), by
          rw [L_sat.restrictFull_carrier]
          exact ⟨Submodule.inclusion h0_le ((L.restrictCarrierEquiv M₀).symm x),
            ((L.restrictCarrierEquiv M₀).symm x).property, rfl⟩⟩
      map_add' _ _ := Subtype.ext (by simp [TensorProduct.tmul_add])
      map_smul' _ _ := Subtype.ext (by simp [TensorProduct.tmul_smul]) }
  have hf_val (w) : (f w : ℚ ⊗[ℤ] M_sat) =
      (1 : ℚ) ⊗ₜ[ℤ] Submodule.inclusion h0_le ((L.restrictCarrierEquiv M₀).symm w) := rfl
  have hbij : Function.Bijective f := ⟨fun x y hxy ↦
      (L.restrictCarrierEquiv M₀).symm.injective
        (Subtype.ext (congrArg (Subtype.val : M_sat → L)
          (mk_tmul_injective L M_sat (Subtype.ext_iff.mp hxy)))),
    fun z ↦ by
      have hz : (z : ℚ ⊗[ℤ] M_sat) ∈ C.satSubLattice S := by
        simpa [L_sub, L_sat.restrictFull_carrier] using z.property
      obtain ⟨s, hs, hsz⟩ := hz
      refine ⟨L.restrictCarrierEquiv M₀ ⟨s.val, hs⟩, Subtype.ext ?_⟩
      rw [hf_val, LinearEquiv.symm_apply_apply]; exact hsz⟩
  have hform : ∀ x y : L.restrict M₀, L_sub.integralForm (f x) (f y) =
      (L.restrict M₀).integralForm x y := fun x y ↦ by
    obtain ⟨x', rfl⟩ := (L.restrictCarrierEquiv M₀).surjective x
    obtain ⟨y', rfl⟩ := (L.restrictCarrierEquiv M₀).surjective y
    have hval (w : M₀) : L.restrictMap M_sat (f (L.restrictCarrierEquiv M₀ w) : ℚ ⊗[ℤ] M_sat) =
        ((w : L) : V) := by
      rw [hf_val, LinearEquiv.symm_apply_apply, restrictMap_tmul, one_smul]; rfl
    apply Int.cast_injective (α := ℚ)
    rw [L_sub.integralForm_cast, L_sat.restrictFull_form, ← L.form_restrictMap, hval x', hval y',
      L.integralForm_restrictCarrierEquiv, L.integralForm_cast]
  rw [← (Isometry.ofCarrierEquiv (LinearEquiv.ofBijective f hbij) hform).discriminant_eq,
    ← S.spanPerpIsometry.discriminant_eq, C.discriminant_spanQuot]

private theorem relIndex_satSubLattice_eq (S : C.Splitting) :
    let M_sat := S.spanSat.map S.perp.subtype
    let L_sat := L.restrict M_sat
    let _ : (C.satSubLattice S).IsFullLattice ℚ := C.isFullLattice_satSubLattice S
    (L_sat.restrictFull (C.satSubLattice S) (C.satSubLattice_le S)).carrier.toAddSubgroup.relIndex
      L_sat.carrier.toAddSubgroup = C.saturationIndex := by
  intro M_sat L_sat _
  let L_sub := L_sat.restrictFull (C.satSubLattice S) (C.satSubLattice_le S)
  let hsat : M_sat ≤ S.perp := Submodule.map_subtype_le S.perp S.spanSat
  let toSat : M_sat →ₗ[ℤ] S.spanSat :=
    { toFun y := ⟨⟨y.val, hsat y.property⟩, by
        obtain ⟨z, hz, hzy⟩ := Submodule.mem_map.mp y.property
        exact (Subtype.ext hzy : z = ⟨y.val, hsat y.property⟩) ▸ hz⟩
      map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let ψ : L_sat →ₗ[ℤ] Submodule.torsion ℤ (S.perp ⧸ S.spanPerp) :=
    ((S.spanPerp.mkQ.domRestrict S.spanSat).codRestrict _ fun z ↦ z.property).comp
      (toSat.comp (L.restrictCarrierEquiv M_sat).symm.toLinearMap)
  have hψ_surj : Function.Surjective ψ := fun ⟨u, hu⟩ ↦ by
    obtain ⟨y, rfl⟩ := S.spanPerp.mkQ_surjective u
    refine ⟨L.restrictCarrierEquiv M_sat ⟨y.val, ⟨y, hu, rfl⟩⟩, Subtype.ext ?_⟩
    dsimp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [LinearEquiv.symm_apply_apply]; rfl
  have hsub_ker : L_sub.carrier.toAddSubgroup.addSubgroupOf L_sat.carrier.toAddSubgroup =
      (LinearMap.ker ψ).toAddSubgroup := by
    ext x
    rw [AddSubgroup.mem_addSubgroupOf, Submodule.mem_toAddSubgroup, L_sat.restrictFull_carrier,
      Submodule.mem_toAddSubgroup, LinearMap.mem_ker, Subtype.ext_iff]
    constructor
    · rintro ⟨s, ⟨z, hz, hzs⟩, hsx⟩
      have hsr : s = (L.restrictCarrierEquiv M_sat).symm x := mk_tmul_injective L M_sat <|
        hsx.trans ((congrArg Subtype.val
          ((L.restrictCarrierEquiv M_sat).apply_symm_apply x)).symm.trans
            (L.coe_restrictCarrierEquiv_apply M_sat _))
      have hz_eq : z = (toSat ((L.restrictCarrierEquiv M_sat).symm x) : S.perp) :=
        Subtype.ext (hzs.trans (congrArg Subtype.val hsr))
      have h0 : (toSat ((L.restrictCarrierEquiv M_sat).symm x) : S.perp) ∈ S.spanPerp :=
        hz_eq ▸ hz
      exact (Submodule.Quotient.mk_eq_zero S.spanPerp).mpr h0
    · intro hx
      have h0 : (toSat ((L.restrictCarrierEquiv M_sat).symm x) : S.perp) ∈ S.spanPerp :=
        (Submodule.Quotient.mk_eq_zero S.spanPerp).mp hx
      refine ⟨(L.restrictCarrierEquiv M_sat).symm x, ⟨toSat _, h0, rfl⟩,
        (L.coe_restrictCarrierEquiv_apply M_sat _).symm.trans
          (congrArg Subtype.val ((L.restrictCarrierEquiv M_sat).apply_symm_apply x))⟩
  rw [AddSubgroup.relIndex, hsub_ker]
  exact (Nat.card_congr (ψ.quotKerEquivOfSurjective hψ_surj).toEquiv).trans
    (S.saturationIndex_eq).symm

/-- **Divisibility of the cycle length by the square of the saturation index**: `s² ∣ n`. -/
theorem saturationIndex_sq_dvd (hL : L.IsUnimodular) : C.saturationIndex ^ 2 ∣ n := by
  obtain ⟨S⟩ := C.exists_splitting hL
  let M_sat := S.spanSat.map S.perp.subtype
  let L_sat := L.restrict M_sat
  have _ : (C.satSubLattice S).IsFullLattice ℚ := C.isFullLattice_satSubLattice S
  let L_sub := L_sat.restrictFull (C.satSubLattice S) (C.satSubLattice_le S)
  have hmul := L_sub.discriminant_eq_mul_relIndex_sq L_sat (L_sat.restrictFull_form _ _)
    (by rw [L_sat.restrictFull_carrier]; exact C.satSubLattice_le S)
  rw [C.discriminant_satSubLattice_eq S, C.relIndex_satSubLattice_eq S] at hmul
  exact ⟨L_sat.discriminant, hmul.trans (mul_comm _ _)⟩

/-- The saturation index divides the cycle length: `s ∣ n`. -/
theorem saturationIndex_dvd (hL : L.IsUnimodular) : C.saturationIndex ∣ n :=
  dvd_trans (dvd_pow_self _ (by norm_num)) (C.saturationIndex_sq_dvd hL)

end NullCycle

/-- **Linear independence and `s² ∣ n` for a primitive null cycle in a unimodular lattice.** -/
theorem cycle_classes_independent_and_saturation_index_sq_dvd
    (L : IntegralLattice V) (hL : L.IsUnimodular)
    (n : ℕ) [NeZero n] (D : ZMod n → L)
    (hD : ∀ i j, L (D i) (D j) = (-2 : ℚ) * (if i = j then 1 else 0)
      + (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0))
    (hprim : ∀ (k : ℤ) (y : L), (∑ i, D i) = k • y → IsUnit k) :
    let M := Submodule.span ℤ (Set.range D)
    let s := Nat.card (Submodule.torsion ℤ (L ⧸ M))
    LinearIndependent ℤ D ∧ s ^ 2 ∣ n :=
  let C := NullCycle.ofFormEq L n D hD hprim
  ⟨C.linearIndependent, C.saturationIndex_sq_dvd hL⟩

/-- Nontrivial `1`-cycle witness in the hyperbolic plane `U`. -/
noncomputable def hyperbolicPlaneNullCycleOne : NullCycle hyperbolicPlane 1 where
  toFun _ := hyperbolicPlaneBasis 0
  integralForm_apply i j := by
    have h0 := congrFun (congrFun gramMatrix_hyperbolicPlaneBasis 0) 0
    simp only [gramMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero] at h0
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [Subsingleton.elim (0 + 1 : ZMod 1) 0, Subsingleton.elim (0 - 1 : ZMod 1) 0]; simp [h0]
  isPrimitive_sum := by simpa using hyperbolicPlaneBasis.isPrimitive 0

end IntegralLattice

end TauCeti
