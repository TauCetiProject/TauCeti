/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.Module.Primitive.Basic
public import TauCeti.Algebra.Module.Submodule.Saturation
public import TauCeti.LinearAlgebra.IntegralLattice.Examples
public import TauCeti.LinearAlgebra.IntegralLattice.Index
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isotropic
public import TauCeti.LinearAlgebra.IntegralLattice.RadicalQuotient
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.Affine
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Scaling
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Data.ZMod.Induction
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.Quotient.Prod
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Null cycles of (-2)-vectors in integral lattices

Let `L` be an integral symmetric lattice and `n ≥ 1`. A *null cycle* of length `n` in `L` is a
family `D : ZMod n → L` with intersection matrix of type `Ã_{n-1}` (so `Dᵢ · Dᵢ = -2`,
`Dᵢ · D_{i+1} = 1`, and `Dᵢ · Dⱼ = 0` otherwise for `n ≥ 3`; `D₀² = 0` for `n = 1`;
`D₀² = D₁² = -2` and `D₀ · D₁ = 2` for `n = 2`) such that the cycle sum `δ = ∑ i, Dᵢ` is
primitive in `L`.

The cycle classes `Dᵢ` are linearly independent over `ℤ`, `δ` spans the radical of
`M = ∑ ℤ Dᵢ`, and `M / ℤδ ≅ -A_{n-1}` (of discriminant `n`). When `L` is nondegenerate, the
nondegenerate quotient `E` of `δ^⊥` by its radical identifies with `δ^⊥ / ℤδ`. Choosing `e ∈ L`
with `e · δ = 1` (possible whenever `L` is unimodular) splits off `Eₑ = (ℤe + ℤδ)^⊥`,
identifying `E` with `Eₑ` when `L` is nondegenerate; `Eₑ` is unimodular when `L` is unimodular, and
`E` is even whenever `L` has even norm on `δ^⊥`.

For any integral lattice `L` and primitive null cycle, the saturation index `s = |(L / M)_tors|`
satisfies `s² ∣ n`. Given a splitting vector `e`, `s` equals the relative index of `M ∩ Eₑ` in
its saturation inside `Eₑ`.

## Main definitions

* `TauCeti.IntegralLattice.NullCycle`: a primitive null cycle `D : ZMod n → L`.
* `TauCeti.IntegralLattice.NullCycle.delta`, `span`, `orth`, `deltaOrth`: `δ = ∑ Dᵢ`, `M`,
  `K = M^⊥`, and `δ^⊥`.
* `TauCeti.IntegralLattice.NullCycle.ambientQuot`, `spanQuot`: the nondegenerate quotients of
  `δ^⊥` by its radical (which is `ℤδ` when `L` is nondegenerate; see `toAmbientQuot_eq_zero_iff`)
  and `M / ℤδ`.
* `TauCeti.IntegralLattice.NullCycle.saturationIndex`: the saturation index `s = |(L / M)_tors|`.
* `TauCeti.IntegralLattice.NullCycle.Splitting`: a splitting vector `e ∈ L` with `e · δ = 1`.

## Main results

* `TauCeti.IntegralLattice.NullCycle.integralForm_apply_sum_cycle`: pairing with a linear
  combination of cycle classes.
* `TauCeti.IntegralLattice.NullCycle.linearIndependent`: the cycle classes `Dᵢ` are `ℤ`-linearly
  independent.
* `TauCeti.IntegralLattice.NullCycle.spanQuotIsometryNegTypeA`: `M / ℤδ ≅ -A_{n-1}`.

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

/-- **A null cycle of length `n` in an integral lattice `L`**: a family `D : ZMod n → L` whose
pairing matrix is that of a cycle of `(-2)`-curves (with `D₀² = 0` for `n = 1` and `D₀ · D₁ = 2`
for `n = 2`) and whose sum `δ = ∑ i, Dᵢ` is primitive in `L`. -/
structure NullCycle (L : IntegralLattice V) (n : ℕ) [NeZero n] where
  /-- The underlying indexed family of cycle classes in `L`. -/
  toFun : ZMod n → L
  /-- The cycle pairing formula `Dᵢ · Dⱼ = -2[i = j] + [j = i + 1] + [j = i - 1]`. -/
  integralForm_toFun : ∀ i j : ZMod n,
    L.integralForm (toFun i) (toFun j) =
      -2 * (if i = j then 1 else 0) + (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0)
  /-- Primitivity of the cycle sum `δ = ∑ i, Dᵢ` in `L`. -/
  isPrimitive_sum : IsPrimitive (∑ i : ZMod n, toFun i)

namespace NullCycle

variable {L : IntegralLattice V} {n : ℕ} [NeZero n]

instance : FunLike (NullCycle L n) (ZMod n) L where
  coe := NullCycle.toFun
  coe_injective := by
    intro C D h
    cases C
    cases D
    cases h
    rfl

@[ext]
theorem ext {C D : NullCycle L n} (h : ∀ i, C i = D i) : C = D := DFunLike.ext _ _ h

/-- Pairing of two cycle components, in function notation. -/
theorem integralForm_apply (C : NullCycle L n) (i j : ZMod n) :
    L.integralForm (C i) (C j) =
      -2 * (if i = j then 1 else 0) + (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0) :=
  C.integralForm_toFun i j

@[simp]
theorem coe_mk (f : ZMod n → L) (hf hprim) : (mk f hf hprim : ZMod n → L) = f := rfl

/-- Construct a `NullCycle` from the pairing condition on `L.form` and non-divisibility of the
cycle sum. -/
noncomputable def ofFormEq (L : IntegralLattice V) (n : ℕ) [NeZero n] (D : ZMod n → L)
    (hD : ∀ i j : ZMod n, L.form (D i) (D j) = (-2 : ℚ) * (if i = j then 1 else 0) +
      (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0))
    (hprim : ∀ (k : ℤ) (y : L), (∑ i, D i) = k • y → IsUnit k) : NullCycle L n where
  toFun := D
  integralForm_toFun i j := by
    apply Int.cast_injective (α := ℚ)
    rw [L.integralForm_cast, hD i j]
    push_cast; split_ifs <;> norm_num
  isPrimitive_sum := isPrimitive_iff_forall_eq_zsmul_isUnit.mpr hprim

/-- The cycle constructed by `ofFormEq` has the prescribed components. -/
@[simp]
theorem ofFormEq_apply (D : ZMod n → L) (hD hprim) (i : ZMod n) :
    ofFormEq L n D hD hprim i = D i :=
  (rfl)

variable (C : NullCycle L n)

/-- The canonical cycle sum `δ = ∑ i, C i` in `L`. -/
def delta : L := ∑ i : ZMod n, C i

theorem delta_def : C.delta = ∑ i : ZMod n, C i := (rfl)

/-- The distinguished null class is primitive. -/
theorem isPrimitive_delta : IsPrimitive C.delta := by
  rw [delta_def]
  exact C.isPrimitive_sum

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

/-- Self-pairing of the cycle sum vanishes: `δ · δ = 0`. -/
@[simp]
theorem integralForm_delta_delta : L.integralForm C.delta C.delta = 0 :=
  (integralNorm_apply L C.delta).symm.trans C.integralNorm_delta

/-- The cycle sum `δ` is nonzero. -/
theorem delta_ne_zero : C.delta ≠ 0 := C.isPrimitive_sum.ne_zero

/-- Pairing a cycle component `C i` with a linear combination `∑ j, t j • C j` computes the
cyclic second difference `(t (i + 1) - t i) - (t i - t (i - 1))`. -/
theorem integralForm_apply_sum_cycle (t : ZMod n → ℤ) (i : ZMod n) :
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
  exact fun i ↦ i.induction_on rfl fun j ih ↦ (hconst j).symm.trans ih

/-- **The cycle classes `C i` are linearly independent over `ℤ`.** -/
theorem linearIndependent : LinearIndependent ℤ C := by
  refine Fintype.linearIndependent_iff.mpr fun t ht i ↦ ?_
  have hall := C.eq_const_of_sum_sub_sq_eq_zero t (by simp [ht])
  have hdelta : t 0 • C.delta = 0 := by
    rw [delta_def, smul_sum]
    simpa [hall] using ht
  have ht0 : t 0 = 0 := C.isPrimitive_sum.zsmul_left_injective (hdelta.trans (zero_zsmul _).symm)
  exact (hall i).trans ht0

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

/-- `orth` is the orthogonal complement of `C.span` under `L.integralForm`. -/
theorem orth_def : C.orth = L.integralForm.orthogonal C.span := (rfl)

/-- The orthogonal complement `δ^⊥` of `δ` in `L`. -/
noncomputable abbrev deltaOrth : Submodule ℤ L :=
  L.integralForm.orthogonal (ℤ ∙ C.delta)

/-- `deltaOrth` is the orthogonal complement of `ℤ ∙ C.delta` under `L.integralForm`. -/
theorem deltaOrth_def : C.deltaOrth = L.integralForm.orthogonal (ℤ ∙ C.delta) := (rfl)

@[simp]
theorem mem_orth_iff {x : L} : x ∈ C.orth ↔ ∀ i : ZMod n, L.integralForm (C i) x = 0 := by
  simp [orth, span, LinearMap.BilinForm.orthogonal, Submodule.mem_orthogonalBilin_span]

@[simp↓]
theorem mem_deltaOrth_iff {x : L} : x ∈ C.deltaOrth ↔ L.integralForm C.delta x = 0 := by
  simp [deltaOrth, LinearMap.BilinForm.orthogonal, Submodule.orthogonalBilin_span_singleton]

theorem mem_span_cycle (i : ZMod n) : C i ∈ C.span := subset_span ⟨i, rfl⟩
theorem delta_mem_span : C.delta ∈ C.span := sum_mem fun i _ ↦ C.mem_span_cycle i

theorem span_le_deltaOrth : C.span ≤ C.deltaOrth := Submodule.span_le.mpr <| by
  rintro _ ⟨i, rfl⟩
  exact C.mem_deltaOrth_iff.mpr (C.integralForm_delta_apply i)

/-- The cycle sum `δ` lies in its own orthogonal complement `δ^⊥`. -/
theorem delta_mem_deltaOrth : C.delta ∈ C.deltaOrth :=
  C.span_le_deltaOrth C.delta_mem_span

theorem delta_mem_orth : C.delta ∈ C.orth := C.mem_orth_iff.mpr C.integralForm_apply_delta

theorem orth_le_deltaOrth : C.orth ≤ C.deltaOrth :=
  LinearMap.BilinForm.orthogonal_le
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr C.delta_mem_span))

/-- The nondegenerate quotient of `δ^⊥` by its radical, which is `ℤδ` when `L` is nondegenerate
(see `toAmbientQuot_eq_zero_iff`). -/
noncomputable abbrev ambientQuot :
    IntegralLattice ((ℚ ⊗[ℤ] C.deltaOrth) ⧸ (L.restrict C.deltaOrth).radical) :=
  (L.restrict C.deltaOrth).radicalQuotient

/-- The nondegenerate quotient lattice `M / ℤδ`. -/
noncomputable abbrev spanQuot : IntegralLattice ((ℚ ⊗[ℤ] C.span) ⧸ (L.restrict C.span).radical) :=
  (L.restrict C.span).radicalQuotient

/-- The canonical projection from `δ^⊥` onto its radical quotient `ambientQuot` (identifying with
`δ^⊥ / ℤδ` when `L` is nondegenerate). -/
noncomputable def toAmbientQuot : C.deltaOrth →ₗ[ℤ] C.ambientQuot :=
  L.restrictRadicalQuotientMap C.deltaOrth

/-- The canonical projection `M → M / ℤδ`. -/
noncomputable def toSpanQuot : C.span →ₗ[ℤ] C.spanQuot :=
  L.restrictRadicalQuotientMap C.span

/-- `toAmbientQuot` is the radical-quotient projection of the restriction of `L` to `δ^⊥`. -/
theorem toAmbientQuot_def : C.toAmbientQuot = L.restrictRadicalQuotientMap C.deltaOrth := (rfl)

/-- `toSpanQuot` is the radical-quotient projection of the restriction of `L` to `M`. -/
theorem toSpanQuot_def : C.toSpanQuot = L.restrictRadicalQuotientMap C.span := (rfl)

/-- Coercion of `toAmbientQuot` evaluates to the quotient class of the unit pure tensor. -/
@[simp]
theorem coe_toAmbientQuot (x : C.deltaOrth) :
    (C.toAmbientQuot x : (ℚ ⊗[ℤ] C.deltaOrth) ⧸ (L.restrict C.deltaOrth).radical) =
      Submodule.Quotient.mk (1 ⊗ₜ[ℤ] x) := by
  rw [toAmbientQuot_def, coe_restrictRadicalQuotientMap]

/-- Coercion of `toSpanQuot` evaluates to the quotient class of the unit pure tensor. -/
@[simp]
theorem coe_toSpanQuot (x : C.span) :
    (C.toSpanQuot x : (ℚ ⊗[ℤ] C.span) ⧸ (L.restrict C.span).radical) =
      Submodule.Quotient.mk (1 ⊗ₜ[ℤ] x) := by
  rw [toSpanQuot_def, coe_restrictRadicalQuotientMap]

theorem toAmbientQuot_surjective : Function.Surjective C.toAmbientQuot := by
  rw [toAmbientQuot_def]
  exact L.restrictRadicalQuotientMap_surjective C.deltaOrth

theorem toSpanQuot_surjective : Function.Surjective C.toSpanQuot := by
  rw [toSpanQuot_def]
  exact L.restrictRadicalQuotientMap_surjective C.span

@[simp]
theorem integralForm_toAmbientQuot (x y : C.deltaOrth) :
    C.ambientQuot.integralForm (C.toAmbientQuot x) (C.toAmbientQuot y) = L.integralForm x y := by
  rw [toAmbientQuot_def, integralForm_restrictRadicalQuotientMap]

@[simp]
theorem integralForm_toSpanQuot (x y : C.span) :
    C.spanQuot.integralForm (C.toSpanQuot x) (C.toSpanQuot y) = L.integralForm x y := by
  rw [toSpanQuot_def, integralForm_restrictRadicalQuotientMap]

@[simp]
theorem toAmbientQuot_delta :
    C.toAmbientQuot ⟨C.delta, C.delta_mem_deltaOrth⟩ = 0 := by
  rw [toAmbientQuot_def, restrictRadicalQuotientMap_eq_zero_iff]
  intro y
  exact C.mem_deltaOrth_iff.mp y.property

@[simp]
theorem toSpanQuot_delta : C.toSpanQuot ⟨C.delta, C.delta_mem_span⟩ = 0 := by
  rw [toSpanQuot_def, restrictRadicalQuotientMap_eq_zero_iff]
  intro y
  exact C.mem_deltaOrth_iff.mp (C.span_le_deltaOrth y.property)

/-- Every element of the cycle span is an integral combination of the cycle classes. -/
theorem exists_eq_sum_of_mem_span (x : C.span) :
    ∃ t : ZMod n → ℤ, ∑ i, t i • C i = (x : L) :=
  (Submodule.mem_span_range_iff_exists_fun (R := ℤ) (v := (C : ZMod n → L))).mp
    (by rw [← span_def]; exact x.property)

/-- The kernel of `M → M / ℤδ` is `ℤδ`. -/
@[simp]
theorem toSpanQuot_eq_zero_iff (x : C.span) : C.toSpanQuot x = 0 ↔ (x : L) ∈ ℤ ∙ C.delta := by
  constructor
  · intro hx
    obtain ⟨t, ht⟩ := C.exists_eq_sum_of_mem_span x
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

theorem saturationIndex_def :
    C.saturationIndex = Nat.card (Submodule.torsion ℤ (L ⧸ C.span)) :=
  (rfl)

/-! ## Type `-A_{n-1}` identification of `M / ℤδ` -/

private noncomputable def affineRelabel (n : ℕ) [NeZero n] :
    Fin (AffineDynkinType.A (n - 1)).nodes ≃ ZMod n :=
  (finCongr (Nat.sub_add_cancel (NeZero.pos n))).trans
    ((ZMod.finEquiv n).toEquiv.trans (Equiv.subRight (1 : ZMod n)))

private theorem affineRelabel_apply (i : Fin (AffineDynkinType.A (n - 1)).nodes) :
    affineRelabel n i = ((i : ℕ) : ZMod n) - 1 := by
  -- Evaluate the composite equivalence to expose the `ZMod.finEquiv` application.
  change (ZMod.finEquiv n (finCongr (Nat.sub_add_cancel (NeZero.pos n)) i) : ZMod n) - 1 = _
  dsimp only [finCongr]
  rw [ZMod.finEquiv_apply]
  congr 2

private theorem affineRelabel_bourbakiNode (k : Fin (n - 1)) :
    affineRelabel n ((AffineDynkinType.A (n - 1)).bourbakiNode k) = (k : ZMod n) := by
  rw [affineRelabel_apply, AffineDynkinType.bourbakiNode_A_val (n - 1) k, Nat.cast_add,
    Nat.cast_one, add_sub_cancel_right]

private noncomputable def spanCycleBasis (C : NullCycle L n) :
    Basis (Fin (AffineDynkinType.A (n - 1)).nodes) ℤ (L.restrict C.span) :=
  (((Basis.span C.linearIndependent).map
    (LinearEquiv.ofEq _ _ C.span_def.symm)).reindex (affineRelabel n).symm).map
      (L.restrictCarrierEquiv C.span)

private theorem spanCycleBasis_apply (C : NullCycle L n)
    (k : Fin (AffineDynkinType.A (n - 1)).nodes) :
    C.spanCycleBasis k =
      L.restrictCarrierEquiv C.span ⟨C (affineRelabel n k), C.mem_span_cycle _⟩ := by
  rw [spanCycleBasis, Basis.map_apply, Basis.reindex_apply, Equiv.symm_symm, Basis.map_apply]
  congr 1; apply Subtype.ext
  exact congrArg Subtype.val (Basis.span_apply C.linearIndependent (affineRelabel n k))

private theorem graph_A_adj_iff_affineRelabel (hm : 2 ≤ n)
    (i j : Fin (AffineDynkinType.A (n - 1)).nodes) :
    (AffineDynkinType.A (n - 1)).graph.Adj i j ↔
      affineRelabel n j = affineRelabel n i + 1 ∨
        affineRelabel n j = affineRelabel n i - 1 := by
  have hm1 : 1 ≤ n - 1 := by omega
  rw [AffineDynkinType.graph_A_adj hm1, affineRelabel_apply, affineRelabel_apply]
  have hstep (u v : Fin (AffineDynkinType.A (n - 1)).nodes) :
      (u : ℕ) + 1 = (v : ℕ) ∨ ((v : ℕ) = 0 ∧ (u : ℕ) = n - 1) ↔
        ((v : ℕ) : ZMod n) - 1 = (((u : ℕ) : ZMod n) - 1) + 1 := by
    rw [sub_add_cancel, sub_eq_iff_eq_add]
    have hu : (u : ℕ) < n := lt_of_lt_of_eq u.isLt (Nat.sub_add_cancel (by omega))
    have hv : (v : ℕ) < n := lt_of_lt_of_eq v.isLt (Nat.sub_add_cancel (by omega))
    constructor
    · rintro (h | ⟨hv0, hu1⟩)
      · rw [← h, Nat.cast_add, Nat.cast_one]
      · rw [hv0, hu1, Nat.cast_zero, ← Nat.cast_one (R := ZMod n), ← Nat.cast_add,
          Nat.sub_add_cancel (by omega), ZMod.natCast_self]
    · intro h
      have hval := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hv, ← Nat.cast_one (R := ZMod n), ← Nat.cast_add,
        ZMod.val_natCast] at hval
      rcases lt_or_ge ((u : ℕ) + 1) n with hlt | hge
      · left; exact (hval.trans (Nat.mod_eq_of_lt hlt)).symm
      · have hun : (u : ℕ) + 1 = n := by omega
        right
        refine ⟨?_, by omega⟩
        rw [hval, hun, Nat.mod_self]
  have hplus := hstep i j
  have hminus := hstep j i
  have heqv : (((i : ℕ) : ZMod n) - 1 = ((j : ℕ) : ZMod n) - 1 + 1) ↔
      (((j : ℕ) : ZMod n) - 1 = ((i : ℕ) : ZMod n) - 1 - 1) := by
    constructor <;> intro h <;> linear_combination -h
  rw [← hplus, ← heqv, ← hminus]
  tauto

private theorem neg_cartanMatrix_A_eq_cycleForm {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (i j : Fin (AffineDynkinType.A (n - 1)).nodes) :
    -2 * (if affineRelabel n i = affineRelabel n j then 1 else 0) +
        (if affineRelabel n j = affineRelabel n i + 1 then 1 else 0) +
        (if affineRelabel n j = affineRelabel n i - 1 then 1 else 0) =
      -(AffineDynkinType.A (n - 1)).cartanMatrix i j := by
  let t := AffineDynkinType.A (n - 1)
  have hgr : t.IsGraphical := AffineDynkinType.isGraphical_A.mpr (by omega)
  rw [AffineDynkinType.cartanMatrix_apply hgr i j]
  have hi_eq : (affineRelabel n i = affineRelabel n j) ↔ i = j :=
    (affineRelabel n).injective.eq_iff
  have hadj := graph_A_adj_iff_affineRelabel (by omega) i j
  have h10 : (1 : ZMod n) ≠ 0 := fun h ↦ by
    have h' := congrArg ZMod.val h
    rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega : 1 < n), ZMod.val_zero] at h'; omega
  have h20 : (2 : ZMod n) ≠ 0 := fun h ↦ by
    have h' := congrArg ZMod.val h
    rw [← Nat.cast_two, ZMod.val_natCast_of_lt (by omega : 2 < n), ZMod.val_zero] at h'; omega
  by_cases hij : i = j
  · subst hij
    have hp : affineRelabel n i ≠ affineRelabel n i + 1 := fun h ↦ h10 (left_eq_add.mp h)
    have hm' : affineRelabel n i ≠ affineRelabel n i - 1 :=
      fun h ↦ h10 (add_eq_left.mp (eq_sub_iff_add_eq.mp h))
    rw [ite_eq_right_iff.mpr (fun h ↦ (hp h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hm' h).elim)]
    simp
  · simp only [hi_eq, hij, ↓reduceIte, mul_zero, zero_add]
    by_cases h1 : affineRelabel n j = affineRelabel n i + 1
    · have h2 : affineRelabel n j ≠ affineRelabel n i - 1 := fun h2 ↦
        h20 (by rw [h1] at h2; linear_combination h2)
      have h2' : affineRelabel n i + 1 ≠ affineRelabel n i - 1 := h1 ▸ h2
      have hadj' : t.graph.Adj i j := hadj.mpr (Or.inl h1)
      simp only [h1, h2', hadj', ↓reduceIte]; norm_num
    · by_cases h2 : affineRelabel n j = affineRelabel n i - 1
      · have h1' : affineRelabel n i - 1 ≠ affineRelabel n i + 1 := fun h ↦ h1 (h2.trans h)
        have hadj' : t.graph.Adj i j := hadj.mpr (Or.inr h2)
        simp only [h2, h1', hadj', ↓reduceIte]; norm_num
      · have hadj' : ¬ t.graph.Adj i j := fun h ↦ (hadj.mp h).elim h1 h2
        simp only [h1, h2, hadj', ↓reduceIte]; norm_num

private noncomputable def negSimpleRootBasis (m : ℕ) :=
  let t := AffineDynkinType.A m
  t.simpleRootBasis.map (LinearEquiv.ofEq t.rootLattice.carrier (-t.rootLattice).carrier
    (neg_carrier t.rootLattice).symm)

private theorem gramMatrix_affineRelabel (hn : 2 ≤ n) :
    let m := n - 1
    let t := AffineDynkinType.A m
    let b' := negSimpleRootBasis m
    (L.restrict C.span).gramMatrix C.spanCycleBasis = (-t.rootLattice).gramMatrix b' := by
  intro m t b'
  ext i j
  have hb_eq : (L.restrict C.span).gramMatrix C.spanCycleBasis i j =
      L.integralForm (C (affineRelabel n i)) (C (affineRelabel n j)) := by
    rw [gramMatrix_apply, C.spanCycleBasis_apply i, C.spanCycleBasis_apply j,
      L.integralForm_restrictCarrierEquiv]
  have hb'_eq : (-t.rootLattice).gramMatrix b' i j = -t.cartanMatrix i j := by
    have hb' : b' = t.simpleRootBasis := basis_map_ofEq_neg_carrier t.rootLattice t.simpleRootBasis
    rw [hb', gramMatrix_neg, Matrix.neg_apply, AffineDynkinType.gramMatrix_simpleRootBasis]
  rw [hb_eq, hb'_eq, C.integralForm_apply]
  by_cases hm : m = 1
  · have hn2 : n = 2 := by omega
    subst hn2
    have hcm : t.cartanMatrix i j = if i = j then 2 else -2 := by simp [t, m]
    rw [hcm, affineRelabel_apply, affineRelabel_apply]
    fin_cases i <;> fin_cases j <;> decide
  · exact neg_cartanMatrix_A_eq_cycleForm (by omega) i j

private theorem subsingleton_spanQuot_of_eq_one (hn : n = 1) :
    Subsingleton ((ℚ ⊗[ℤ] C.span) ⧸ (L.restrict C.span).radical) := by
  subst hn
  rw [Submodule.Quotient.subsingleton_iff]
  refine top_le_iff.mp fun x _ ↦ (mem_radical_iff _ _).mpr fun y ↦ ?_
  have hform : ∀ u v : C.span, L.integralForm u v = 0 := fun u v ↦ by
    obtain ⟨a, ha⟩ := C.exists_eq_sum_of_mem_span u
    obtain ⟨b, hb⟩ := C.exists_eq_sum_of_mem_span v
    rw [← ha, ← hb]
    simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      C.integralForm_apply, Fintype.sum_subsingleton _ (0 : ZMod 1)]
    rw [Subsingleton.elim (0 + 1 : ZMod 1) 0, Subsingleton.elim (0 - 1 : ZMod 1) 0]
    simp
  have hzero : (L.restrict C.span).form = 0 := by
    have hres : L.integralForm.restrict C.span = 0 := by ext u v; exact hform u v
    simp [restrict_form, hres]
  rw [hzero, LinearMap.zero_apply, LinearMap.zero_apply]

private noncomputable def cycleGramIsometry (hn : 2 ≤ n) :=
  Isometry.ofGramMatrixEq C.spanCycleBasis (negSimpleRootBasis (n - 1))
    (C.gramMatrix_affineRelabel hn)

private noncomputable def spanQuotIsometryNegTypeAAux (hn : 2 ≤ n) :
    Isometry C.spanQuot (-typeARootLattice (n - 1)) :=
  let t := AffineDynkinType.A (n - 1)
  let e := C.cycleGramIsometry hn
  let hvalid : t.Valid := AffineDynkinType.valid_A.mpr (by omega)
  let e' := (e.radicalQuotient).trans (AffineDynkinType.negRadicalQuotientIsometry hvalid)
  e'.trans (Isometry.ofEq (congrArg Neg.neg
    (DynkinType.rootLattice_A (n - 1) (DynkinType.isSimplyLaced_A (n - 1)))))

/-- **The quotient `M / ℤδ` is isometric to `-A_{n-1}`.** -/
noncomputable def spanQuotIsometryNegTypeA :
    Isometry C.spanQuot (-typeARootLattice (n - 1)) :=
  if hn : 2 ≤ n then
    C.spanQuotIsometryNegTypeAAux hn
  else
    have hn1 : n = 1 := by have := NeZero.pos n; omega
    haveI : Subsingleton ((ℚ ⊗[ℤ] C.span) ⧸ (L.restrict C.span).radical) :=
      C.subsingleton_spanQuot_of_eq_one hn1
    haveI : Subsingleton (Fin (n - 1) → ℚ) := by
      have : n - 1 = 0 := by omega
      rw [this]; infer_instance
    { toLinearEquiv :=
        { toFun := 0, invFun := 0
          left_inv x := Subsingleton.elim _ _
          right_inv y := Subsingleton.elim _ _
          map_add' _ _ := Subsingleton.elim _ _
          map_smul' _ _ := Subsingleton.elim _ _ }
      map_app' x y := by
        have hx : x = 0 := Subsingleton.elim x 0
        have hy : y = 0 := Subsingleton.elim y 0
        subst hx; subst hy
        simp
      map_carrier := Submodule.ext fun y ↦ by
        simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
        exact ⟨fun _ ↦ by rw [Subsingleton.elim y 0]; exact zero_mem _,
          fun _ ↦ ⟨0, zero_mem _, Subsingleton.elim _ _⟩⟩ }

/-- Evaluation of `spanQuotIsometryNegTypeA` on the quotient class of a cycle component `C k`
for `k : Fin (n - 1)`. -/
@[simp]
theorem spanQuotIsometryNegTypeA_carrierEquiv_toSpanQuot (k : Fin (n - 1)) :
    C.spanQuotIsometryNegTypeA.carrierEquiv (C.toSpanQuot ⟨C (k : ZMod n), C.mem_span_cycle _⟩) =
      LinearEquiv.ofEq (typeARootLattice (n - 1)).carrier (-typeARootLattice (n - 1)).carrier
        (neg_carrier (typeARootLattice (n - 1))).symm (typeASimpleRootBasis (n - 1) k) := by
  have hn : 2 ≤ n := by have := k.isLt; omega
  apply Subtype.ext
  have hcoe : ((C.spanQuotIsometryNegTypeA.carrierEquiv
        (C.toSpanQuot ⟨C (k : ZMod n), C.mem_span_cycle _⟩) : ↥(-typeARootLattice (n - 1))) :
        Fin (n - 1) → ℚ) =
      C.spanQuotIsometryNegTypeA
        (Submodule.Quotient.mk (1 ⊗ₜ[ℤ] ⟨C (k : ZMod n), C.mem_span_cycle _⟩)) := by
    rw [Isometry.coe_carrierEquiv_apply, C.coe_toSpanQuot]
  let t := AffineDynkinType.A (n - 1)
  let b' := negSimpleRootBasis (n - 1)
  let e := C.cycleGramIsometry hn
  have harg : C.spanCycleBasis (t.bourbakiNode k) =
      L.restrictCarrierEquiv C.span ⟨C (k : ZMod n), C.mem_span_cycle _⟩ := by
    rw [C.spanCycleBasis_apply]
    exact congrArg (L.restrictCarrierEquiv C.span)
      (Subtype.ext (congrArg C (affineRelabel_bourbakiNode k)))
  have he : e (1 ⊗ₜ[ℤ] (⟨C (k : ZMod n), C.mem_span_cycle _⟩ : C.span)) =
      Pi.single (t.bourbakiNode k) 1 := by
    have hbas := Isometry.ofGramMatrixEq_apply_basis C.spanCycleBasis b'
      (C.gramMatrix_affineRelabel hn) (t.bourbakiNode k)
    dsimp only [b', negSimpleRootBasis] at hbas
    rwa [harg, L.coe_restrictCarrierEquiv_apply, Basis.map_apply,
      LinearEquiv.coe_ofEq_apply, AffineDynkinType.coe_simpleRootBasis] at hbas
  rw [hcoe]
  simp only [spanQuotIsometryNegTypeA, hn, ↓reduceDIte, spanQuotIsometryNegTypeAAux]
  -- The quotient carrier must reduce the affine node count and the type-A rank together.
  erw [Isometry.trans_apply, Isometry.ofEq_apply, Isometry.trans_apply, Isometry.radicalQuotient_mk,
    he, AffineDynkinType.negRadicalQuotientIsometry_mk]
  refine funext fun (j : Fin (n - 1)) ↦ ?_
  have hvalid : (AffineDynkinType.A (n - 1)).Valid := AffineDynkinType.valid_A.mpr (by omega)
  have hne := (AffineDynkinType.bourbakiNode_ne_affineNode hvalid k).symm
  dsimp only [t]
  rw [Pi.single_apply, Pi.single_apply]
  simp only [LinearEquiv.coe_ofEq_apply, coe_typeASimpleRootBasis_apply, hne, ↓reduceIte,
    zero_mul, sub_zero, Fin.ext_iff, AffineDynkinType.bourbakiNode_A_val (n - 1) j,
    AffineDynkinType.bourbakiNode_A_val (n - 1) k, typeASimpleRoot_apply, Nat.add_right_cancel_iff]

/-- The standard `ℤ`-basis of `M / ℤδ` given by the classes of `D₀, …, D_{n-2}`. -/
noncomputable def spanQuotBasis : Basis (Fin (n - 1)) ℤ C.spanQuot :=
  ((typeASimpleRootBasis (n - 1)).map
    (LinearEquiv.ofEq (typeARootLattice (n - 1)).carrier (-typeARootLattice (n - 1)).carrier
      (neg_carrier (typeARootLattice (n - 1))).symm)).map
    C.spanQuotIsometryNegTypeA.carrierEquiv.symm

@[simp]
theorem spanQuotBasis_apply (k : Fin (n - 1)) :
    C.spanQuotBasis k = C.toSpanQuot ⟨C (k : ZMod n), C.mem_span_cycle _⟩ := by
  apply C.spanQuotIsometryNegTypeA.carrierEquiv.injective
  simp [spanQuotBasis]

/-- **The quotient `M / ℤδ` has Gram matrix `-A_{n-1}` in the basis `D₀, …, D_{n-2}`.** -/
@[simp]
theorem gramMatrix_spanQuotBasis :
    C.spanQuot.gramMatrix C.spanQuotBasis = -CartanMatrix.A (n - 1) := by
  have hbas : C.spanQuotBasis =
      C.spanQuotIsometryNegTypeA.symm.carrierBasisEquiv (Fin (n - 1))
        (typeASimpleRootBasis (n - 1)) := by
    rw [spanQuotBasis, basis_map_ofEq_neg_carrier (typeARootLattice (n - 1)),
      Isometry.carrierBasisEquiv_apply, Isometry.carrierEquiv_symm]
  rw [hbas, C.spanQuotIsometryNegTypeA.symm.gramMatrix_carrierBasisEquiv, gramMatrix_neg,
    gramMatrix_typeASimpleRootBasis]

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

end NullCycle

end IntegralLattice

end TauCeti
