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
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isotropic
public import TauCeti.LinearAlgebra.IntegralLattice.RadicalQuotient
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.Affine
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Scaling
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
public import TauCeti.Algebra.Module.Submodule.Saturation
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
* `TauCeti.IntegralLattice.NullCycle.saturationIndex_sq_dvd`: `s² ∣ n` for any primitive null
  cycle in an integral lattice.
* `TauCeti.IntegralLattice.NullCycle.Splitting.saturationIndex_eq_relIndex`: `s` equals the
  relative index of `M ∩ Eₑ` in its saturation inside `Eₑ`.
* `TauCeti.IntegralLattice.cycle_classes_independent_and_saturation_index_sq_dvd`: standalone
  theorem for `LinearIndependent ℤ D ∧ s² ∣ n` in a unimodular lattice.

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

/-- The orthogonal complement `δ^⊥` of `δ` in `L`. -/
noncomputable def deltaOrth : Submodule ℤ L :=
  L.integralForm.orthogonal (ℤ ∙ C.delta)

@[simp]
theorem mem_orth_iff {x : L} : x ∈ C.orth ↔ ∀ i : ZMod n, L.integralForm (C i) x = 0 := by
  simp [orth, span, LinearMap.BilinForm.orthogonal, Submodule.mem_orthogonalBilin_span]

@[simp]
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
  (L.restrict C.deltaOrth).radicalQuotientMap.comp (L.restrictCarrierEquiv C.deltaOrth).toLinearMap

/-- The canonical projection `M → M / ℤδ`. -/
noncomputable def toSpanQuot : C.span →ₗ[ℤ] C.spanQuot :=
  (L.restrict C.span).radicalQuotientMap.comp (L.restrictCarrierEquiv C.span).toLinearMap

/-- Coercion of `toAmbientQuot` evaluates to the quotient class of the unit pure tensor. -/
@[simp]
theorem coe_toAmbientQuot (x : C.deltaOrth) :
    (C.toAmbientQuot x : (ℚ ⊗[ℤ] C.deltaOrth) ⧸ (L.restrict C.deltaOrth).radical) =
      Submodule.Quotient.mk (1 ⊗ₜ[ℤ] x) := by
  rw [toAmbientQuot, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    radicalQuotientMap_apply, L.coe_restrictCarrierEquiv_apply]

/-- Coercion of `toSpanQuot` evaluates to the quotient class of the unit pure tensor. -/
@[simp]
theorem coe_toSpanQuot (x : C.span) :
    (C.toSpanQuot x : (ℚ ⊗[ℤ] C.span) ⧸ (L.restrict C.span).radical) =
      Submodule.Quotient.mk (1 ⊗ₜ[ℤ] x) := by
  rw [toSpanQuot, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    radicalQuotientMap_apply, L.coe_restrictCarrierEquiv_apply]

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

@[simp]
theorem toAmbientQuot_delta :
    C.toAmbientQuot ⟨C.delta, C.delta_mem_deltaOrth⟩ = 0 := by
  rw [toAmbientQuot, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    radicalQuotientMap_eq_zero_iff, coe_restrictCarrierEquiv_mem_radical_iff]
  intro y
  exact C.mem_deltaOrth_iff.mp y.property

@[simp]
theorem toSpanQuot_delta : C.toSpanQuot ⟨C.delta, C.delta_mem_span⟩ = 0 := by
  rw [toSpanQuot, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    radicalQuotientMap_eq_zero_iff, coe_restrictCarrierEquiv_mem_radical_iff]
  intro y
  exact C.mem_deltaOrth_iff.mp (C.span_le_deltaOrth y.property)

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

private theorem basis_map_ofEq_neg_carrier {V : Type u} [AddCommGroup V] [Module ℚ V]
    {ι : Type*} (L : IntegralLattice V) (b : Basis ι ℤ L) :
    b.map (LinearEquiv.ofEq L.carrier (-L).carrier (neg_carrier L).symm) = b := by
  ext i
  simp

private theorem gramMatrix_affineRelabel (hn : 2 ≤ n) :
    let m := n - 1
    let t := AffineDynkinType.A m
    let b' : Basis (Fin t.nodes) ℤ ↥(-t.rootLattice) :=
      t.simpleRootBasis.map (LinearEquiv.ofEq t.rootLattice.carrier (-t.rootLattice).carrier
        (neg_carrier t.rootLattice).symm)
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
    fin_cases i <;> fin_cases j <;>
      (simp only [Int.reduceNeg, Nat.cast_zero, zero_sub, ZMod.neg_eq_self_mod_two,
        Nat.cast_one, sub_self, one_ne_zero, ↓reduceIte, mul_zero, zero_add, Nat.add_one_sub_one,
        AffineDynkinType.nodes_A, Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Fin.mk_one, zero_ne_one,
        neg_neg]; decide)
  · exact neg_cartanMatrix_A_eq_cycleForm (by omega) i j

private theorem subsingleton_spanQuot_of_eq_one (hn : n = 1) :
    Subsingleton ((ℚ ⊗[ℤ] C.span) ⧸ (L.restrict C.span).radical) := by
  subst hn
  rw [Submodule.Quotient.subsingleton_iff]
  refine top_le_iff.mp fun x _ ↦ (mem_radical_iff _ _).mpr fun y ↦ ?_
  have hform : ∀ u v : C.span, L.integralForm u v = 0 := fun u v ↦ by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℤ) (v := (C : ZMod 1 → L))).mp
      (by rw [← span_def]; exact u.property)
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℤ) (v := (C : ZMod 1 → L))).mp
      (by rw [← span_def]; exact v.property)
    rw [← ha, ← hb]
    simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      C.integralForm_apply, Fintype.sum_subsingleton _ (0 : ZMod 1)]
    rw [Subsingleton.elim (0 + 1 : ZMod 1) 0, Subsingleton.elim (0 - 1 : ZMod 1) 0]
    simp
  have hzero : (L.restrict C.span).form = 0 := by
    have hres : L.integralForm.restrict C.span = 0 := by ext u v; exact hform u v
    simp [restrict_form, hres]
  rw [hzero, LinearMap.zero_apply, LinearMap.zero_apply]

/-- **The quotient `M / ℤδ` is isometric to `-A_{n-1}`.** -/
noncomputable def spanQuotIsometryNegTypeA :
    Isometry C.spanQuot (-typeARootLattice (n - 1)) :=
  if hn : 2 ≤ n then
    let t := AffineDynkinType.A (n - 1)
    let b' : Basis (Fin t.nodes) ℤ ↥(-t.rootLattice) :=
      t.simpleRootBasis.map (LinearEquiv.ofEq t.rootLattice.carrier (-t.rootLattice).carrier
        (neg_carrier t.rootLattice).symm)
    let e := Isometry.ofGramMatrixEq C.spanCycleBasis b' (C.gramMatrix_affineRelabel hn)
    let hvalid : t.Valid := AffineDynkinType.valid_A.mpr (by omega)
    let e' := (e.radicalQuotient).trans (AffineDynkinType.negRadicalQuotientIsometry hvalid)
    e'.trans (Isometry.ofEq (congrArg Neg.neg
      (DynkinType.rootLattice_A (n - 1) (DynkinType.isSimplyLaced_A (n - 1)))))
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
  let b' : Basis (Fin t.nodes) ℤ ↥(-t.rootLattice) :=
    t.simpleRootBasis.map (LinearEquiv.ofEq t.rootLattice.carrier (-t.rootLattice).carrier
      (neg_carrier t.rootLattice).symm)
  let e := Isometry.ofGramMatrixEq C.spanCycleBasis b' (C.gramMatrix_affineRelabel hn)
  have harg : C.spanCycleBasis (t.bourbakiNode k) =
      L.restrictCarrierEquiv C.span ⟨C (k : ZMod n), C.mem_span_cycle _⟩ := by
    rw [C.spanCycleBasis_apply]
    exact congrArg (L.restrictCarrierEquiv C.span)
      (Subtype.ext (congrArg C (affineRelabel_bourbakiNode k)))
  have he : e (1 ⊗ₜ[ℤ] (⟨C (k : ZMod n), C.mem_span_cycle _⟩ : C.span)) =
      Pi.single (t.bourbakiNode k) 1 := by
    have hbas := Isometry.ofGramMatrixEq_apply_basis C.spanCycleBasis b'
      (C.gramMatrix_affineRelabel hn) (t.bourbakiNode k)
    dsimp only [b', e] at hbas
    rwa [harg, L.coe_restrictCarrierEquiv_apply, Basis.map_apply,
      LinearEquiv.coe_ofEq_apply, AffineDynkinType.coe_simpleRootBasis] at hbas
  rw [hcoe]
  simp only [spanQuotIsometryNegTypeA, hn, ↓reduceDIte]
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

/-! ## Splitting vector `e` and orthogonal complement `Eₑ` -/

/-- A splitting vector `e ∈ L` for a null cycle `C`, satisfying `δ · e = 1`. -/
structure Splitting (C : NullCycle L n) where
  /-- The splitting vector `e ∈ L`. -/
  e : L
  /-- The normalization `δ · e = 1`. -/
  integralForm_delta_e : L.integralForm C.delta e = 1

attribute [simp] Splitting.integralForm_delta_e

/-- Every null cycle in a unimodular lattice admits a splitting vector `e ∈ L` with
`δ · e = 1`. -/
theorem exists_splitting (hL : L.IsUnimodular) : Nonempty C.Splitting := by
  obtain ⟨e, he⟩ := hL.exists_integralForm_eq_one C.isPrimitive_sum
  exact ⟨⟨e, he⟩⟩

private noncomputable def saturationQuotEquivTorsion {X : Type*} [AddCommGroup X]
    (P : Submodule ℤ X) :
    (↥(Submodule.saturation (nonZeroDivisors ℤ) P) ⧸
      P.comap (Submodule.saturation (nonZeroDivisors ℤ) P).subtype) ≃ₗ[ℤ]
      Submodule.torsion ℤ (X ⧸ P) :=
  let sat := Submodule.saturation (nonZeroDivisors ℤ) P
  let f : ↥sat →ₗ[ℤ] Submodule.torsion ℤ (X ⧸ P) :=
    { toFun x := ⟨P.mkQ x,
        by
          have hx : (x : X) ∈ Submodule.saturation (nonZeroDivisors ℤ) P := x.property
          rw [Submodule.saturation_eq_comap_torsion'] at hx
          exact hx⟩
      map_add' _ _ := Subtype.ext (map_add _ _ _)
      map_smul' _ _ := Subtype.ext (map_smul _ _ _) }
  have hker : LinearMap.ker f = P.comap sat.subtype := by
    ext x
    exact Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero P)
  have hsurj : Function.Surjective f := by
    rintro ⟨q, hq⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective P q
    refine ⟨⟨x, ?_⟩, Subtype.ext rfl⟩
    dsimp only [sat]
    rw [Submodule.saturation_eq_comap_torsion']
    exact hq
  (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)

private theorem coe_saturationQuotEquivTorsion_mk {X : Type*} [AddCommGroup X]
    (P : Submodule ℤ X) (x : Submodule.saturation (nonZeroDivisors ℤ) P) :
    (saturationQuotEquivTorsion P (Submodule.Quotient.mk x) : X ⧸ P) =
      Submodule.Quotient.mk (x : X) := by
  dsimp only [saturationQuotEquivTorsion]
  rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  erw [LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

private theorem isometry_restrict_spanQuot_aux (C : NullCycle L n)
    (P : Submodule ℤ L) (hle : P ≤ C.span) (φ : L →ₗ[ℤ] ℤ) (hφ : φ C.delta = 1)
    (hker : P ≤ LinearMap.ker φ) (hproj : ∀ u : C.span, (u : L) - φ u • C.delta ∈ P) :
    let f : L.restrict P →ₗ[ℤ] C.spanQuot :=
      (C.toSpanQuot.comp (Submodule.inclusion hle)).comp
        (L.restrictCarrierEquiv P).symm.toLinearMap
    Function.Bijective f ∧
      ∀ x y : L.restrict P,
        C.spanQuot.integralForm (f x) (f y) = (L.restrict P).integralForm x y := by
  intro f
  have hbij : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨x', rfl⟩ := (L.restrictCarrierEquiv P).surjective x
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
        LinearMap.comp_apply, C.toSpanQuot_eq_zero_iff, Submodule.coe_inclusion] at hx
      obtain ⟨k, hk⟩ := mem_span_singleton.mp hx
      have hk0 : k = 0 := by
        have h0 : φ (x' : L) = 0 := hker x'.property
        rw [← hk, map_zsmul, smul_eq_mul, hφ, mul_one] at h0
        exact h0
      rw [hk0, zero_smul] at hk
      exact (L.restrictCarrierEquiv P).symm.injective (Subtype.ext (by simpa using hk.symm))
    · obtain ⟨u, rfl⟩ := C.toSpanQuot_surjective z
      refine ⟨L.restrictCarrierEquiv P ⟨(u : L) - φ u • C.delta, hproj u⟩, ?_⟩
      have huv : Submodule.inclusion hle ⟨(u : L) - φ u • C.delta, hproj u⟩ =
          u - φ u • ⟨C.delta, C.delta_mem_span⟩ := Subtype.ext rfl
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
        LinearMap.comp_apply, huv, map_sub, map_zsmul, C.toSpanQuot_delta, smul_zero, sub_zero]
  refine ⟨hbij, fun x y ↦ ?_⟩
  obtain ⟨x', rfl⟩ := (L.restrictCarrierEquiv P).surjective x
  obtain ⟨y', rfl⟩ := (L.restrictCarrierEquiv P).surjective y
  simp [f, C.integralForm_toSpanQuot, L.integralForm_restrictCarrierEquiv]

namespace Splitting

variable {C : NullCycle L n} (S : C.Splitting)

/-- Normalization `e · δ = 1` of a splitting vector. -/
@[simp]
theorem integralForm_e_delta : L.integralForm S.e C.delta = 1 :=
  (L.isSymm_integralForm.eq _ _).trans S.integralForm_delta_e

/-- The orthogonal complement `Eₑ = (ℤe + ℤδ)^⊥` inside `L`. -/
noncomputable def perp : Submodule ℤ L :=
  L.integralForm.orthogonal (Submodule.span ℤ {C.delta, S.e})

@[simp]
theorem mem_perp_iff {x : L} :
    x ∈ S.perp ↔ L.integralForm C.delta x = 0 ∧ L.integralForm S.e x = 0 :=
  LinearMap.BilinForm.mem_orthogonal_span_pair_iff

theorem perp_le_deltaOrth : S.perp ≤ C.deltaOrth :=
  fun _ hx ↦ C.mem_deltaOrth_iff.mpr (S.mem_perp_iff.mp hx).1

/-- The plane `ℤδ + ℤe` is complementary to its orthogonal complement `Eₑ`. -/
theorem isCompl_span_pair_perp : IsCompl (Submodule.span ℤ {C.delta, S.e}) S.perp :=
  L.isCompl_span_pair_orthogonal C.integralForm_delta_delta S.integralForm_delta_e

/-- The canonical projection `L → Eₑ` along `ℤe + ℤδ`. -/
noncomputable def projPerp : L →ₗ[ℤ] S.perp :=
  S.perp.projectionOnto (Submodule.span ℤ {C.delta, S.e}) S.isCompl_span_pair_perp.symm

theorem coe_projPerp (x : L) :
    (S.projPerp x : L) = x - L.integralForm C.delta x • S.e -
      (L.integralForm S.e x - L.integralNorm S.e * L.integralForm C.delta x) • C.delta :=
  L.coe_projectionOnto_orthogonal_span_pair C.integralForm_delta_delta S.integralForm_delta_e x

/-- Decomposition of any vector `x ∈ L` along `e`, `δ`, and `Eₑ`. -/
theorem eq_add_projPerp (x : L) :
    x = L.integralForm C.delta x • S.e +
      (L.integralForm S.e x - L.integralNorm S.e * L.integralForm C.delta x) • C.delta +
      S.projPerp x := by
  rw [S.coe_projPerp]; abel

@[simp]
theorem projPerp_of_mem_perp (y : S.perp) : S.projPerp y = y :=
  Submodule.projectionOnto_apply_left S.isCompl_span_pair_perp.symm y

theorem projPerp_of_mem_deltaOrth (x : C.deltaOrth) :
    (S.projPerp x : L) = x - L.integralForm S.e x • C.delta := by
  simp only [S.coe_projPerp, C.mem_deltaOrth_iff.mp x.property, zero_smul, sub_zero, mul_zero]

@[simp]
theorem projPerp_delta : S.projPerp C.delta = 0 :=
  Submodule.projectionOnto_apply_of_mem_right S.isCompl_span_pair_perp.symm
    (subset_span (by simp))

@[simp]
theorem projPerp_e : S.projPerp S.e = 0 :=
  Submodule.projectionOnto_apply_of_mem_right S.isCompl_span_pair_perp.symm
    (subset_span (by simp))

theorem isUnimodular_restrict_perp (hL : L.IsUnimodular) : (L.restrict S.perp).IsUnimodular :=
  L.isUnimodular_restrict_orthogonal_span_pair C.integralForm_delta_delta S.integralForm_delta_e hL

/-- The canonical isometry from the radical quotient `ambientQuot` of `δ^⊥` onto `Eₑ` induced by
a splitting `e · δ = 1` when `L` is nondegenerate. -/
noncomputable def ambientIsometry [L.IsNondegenerate] :
    Isometry C.ambientQuot (L.restrict S.perp) :=
  L.isotropicRadicalQuotientIsometry C.integralForm_delta_delta S.integralForm_delta_e

@[simp]
theorem ambientIsometry_carrierEquiv_symm_apply [L.IsNondegenerate] (y : S.perp) :
    (S.ambientIsometry).carrierEquiv.symm (L.restrictCarrierEquiv S.perp y) =
      C.toAmbientQuot ⟨y, S.perp_le_deltaOrth y.property⟩ :=
  L.isotropicRadicalQuotientIsometry_carrierEquiv_symm_apply
    C.integralForm_delta_delta S.integralForm_delta_e y

@[simp]
theorem ambientIsometry_carrierEquiv_toAmbientQuot [L.IsNondegenerate] (x : C.deltaOrth) :
    (S.ambientIsometry).carrierEquiv (C.toAmbientQuot x) =
      L.restrictCarrierEquiv S.perp (S.projPerp x) :=
  L.isotropicRadicalQuotientIsometry_carrierEquiv_apply
    C.integralForm_delta_delta S.integralForm_delta_e x

/-- The intersection `M₀ = M ∩ Eₑ` inside `Eₑ`. -/
noncomputable def spanPerp : Submodule ℤ S.perp :=
  C.span.comap S.perp.subtype

@[simp]
theorem mem_spanPerp_iff {x : S.perp} : x ∈ S.spanPerp ↔ (x : L) ∈ C.span :=
  Iff.rfl

/-- Projecting a vector of the cycle span `M` onto `Eₑ` lands in `M₀ = M ∩ Eₑ`. -/
theorem projPerp_mem_spanPerp {u : L} (hu : u ∈ C.span) : S.projPerp u ∈ S.spanPerp := by
  rw [mem_spanPerp_iff, S.projPerp_of_mem_deltaOrth ⟨u, C.span_le_deltaOrth hu⟩]
  exact sub_mem hu (smul_mem _ _ C.delta_mem_span)

private theorem mem_span_delta_iff_of_mem_span_pair {z : L}
    (hz : z ∈ Submodule.span ℤ {C.delta, S.e}) :
    L.integralForm C.delta z = 0 ↔ z ∈ ℤ ∙ C.delta := by
  constructor
  · intro hfz
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hz
    have hb0 : b = 0 := by
      have := congrArg (L.integralForm C.delta) hab
      simpa [hfz] using this
    exact Submodule.mem_span_singleton.mpr ⟨a, by simpa [hb0] using hab⟩
  · intro hzd
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hzd
    simp [← ha]

private noncomputable def planeDeltaEquiv :
    (Submodule.span ℤ {C.delta, S.e} ⧸
      (ℤ ∙ (⟨C.delta, subset_span (by simp)⟩ : Submodule.span ℤ {C.delta, S.e}))) ≃ₗ[ℤ] ℤ :=
  let P := Submodule.span ℤ {C.delta, S.e}
  let d : P := ⟨C.delta, subset_span (by simp)⟩
  let fP : P →ₗ[ℤ] ℤ := (L.integralForm C.delta).comp P.subtype
  have hker : LinearMap.ker fP = ℤ ∙ d := by
    ext ⟨z, hz⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
      S.mem_span_delta_iff_of_mem_span_pair hz]
    simp only [Submodule.mem_span_singleton, Subtype.ext_iff, Submodule.coe_smul]
    rfl
  have hsurj : Function.Surjective fP := fun a ↦
    ⟨a • ⟨S.e, subset_span (by simp)⟩, by simp [fP]⟩
  (Submodule.quotEquivOfEq (ℤ ∙ d) (LinearMap.ker fP) hker.symm).trans
    (fP.quotKerEquivOfSurjective hsurj)

private theorem span_map_prodEquivOfIsCompl_symm :
    let P := Submodule.span ℤ {C.delta, S.e}
    let e : (S.perp × P) ≃ₗ[ℤ] L :=
      Submodule.prodEquivOfIsCompl S.perp P S.isCompl_span_pair_perp.symm
    C.span.map e.symm.toLinearMap =
      S.spanPerp.prod (ℤ ∙ (⟨C.delta, subset_span (by simp)⟩ : P)) := by
  intro P e
  ext ⟨y, z⟩
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, Submodule.mem_prod, mem_spanPerp_iff,
    Submodule.mem_span_singleton]
  have he : (e (y, z) : L) = (y : L) + (z : L) :=
    Submodule.coe_prodEquivOfIsCompl' S.perp P S.isCompl_span_pair_perp.symm (y, z)
  rw [he]
  constructor
  · intro hyz
    have hfz : L.integralForm C.delta (z : L) = 0 := by
      have hy0 : L.integralForm C.delta (y : L) = 0 := (S.mem_perp_iff.mp y.property).1
      have hyz0 := C.mem_deltaOrth_iff.mp (C.span_le_deltaOrth hyz)
      rwa [map_add, hy0, zero_add] at hyz0
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
      ((S.mem_span_delta_iff_of_mem_span_pair z.property).mp hfz)
    refine ⟨?_, a, Subtype.ext ha⟩
    have hy : (y : L) = ((y : L) + (z : L)) - a • C.delta := by rw [← ha]; abel
    rw [hy]
    exact sub_mem hyz (smul_mem _ _ C.delta_mem_span)
  · rintro ⟨hy, a, ha⟩
    have hza : (z : L) = a • C.delta := congrArg Subtype.val ha.symm
    rw [hza]
    exact add_mem hy (smul_mem _ _ C.delta_mem_span)

/-- The splitting decomposes `L / M` as `(Eₑ / M₀) × ℤ`. -/
noncomputable def quotEquivProd : (L ⧸ C.span) ≃ₗ[ℤ] (S.perp ⧸ S.spanPerp) × ℤ :=
  let P := Submodule.span ℤ {C.delta, S.e}
  let e : (S.perp × P) ≃ₗ[ℤ] L :=
    Submodule.prodEquivOfIsCompl S.perp P S.isCompl_span_pair_perp.symm
  ((Submodule.Quotient.equiv C.span _ e.symm S.span_map_prodEquivOfIsCompl_symm).trans
    (Submodule.quotientProdEquiv S.spanPerp _)).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl ℤ _) S.planeDeltaEquiv)

@[simp]
theorem quotEquivProd_mk (x : L) :
    S.quotEquivProd (Submodule.Quotient.mk x) =
      (S.spanPerp.mkQ (S.projPerp x), L.integralForm C.delta x) := by
  let P := Submodule.span ℤ {C.delta, S.e}
  let e : (S.perp × P) ≃ₗ[ℤ] L :=
    Submodule.prodEquivOfIsCompl S.perp P S.isCompl_span_pair_perp.symm
  have h1 : (e.symm x).1 = S.projPerp x := by
    simpa only [e, P, projPerp] using
      congrArg Prod.fst (Submodule.prodEquivOfIsCompl_symm_apply S.isCompl_span_pair_perp.symm x)
  have h2 : L.integralForm C.delta (e.symm x).2 = L.integralForm C.delta x := by
    have hx : (x : L) = ((e.symm x).1 : L) + ((e.symm x).2 : L) := by
      rw [← Submodule.coe_prodEquivOfIsCompl' S.perp P S.isCompl_span_pair_perp.symm (e.symm x)]
      exact (e.apply_symm_apply x).symm
    have hy0 : L.integralForm C.delta ((e.symm x).1 : L) = 0 :=
      (S.mem_perp_iff.mp (e.symm x).1.property).1
    conv_rhs => rw [hx, map_add, hy0, zero_add]
  dsimp only [quotEquivProd]
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, Submodule.Quotient.equiv_apply,
    Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap, Submodule.quotientProdEquiv_apply_mk,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, h1]
  refine Prod.ext rfl ?_
  dsimp only [planeDeltaEquiv]
  rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  erw [LinearMap.quotKerEquivOfSurjective_apply_mk]
  exact h2

@[simp]
theorem quotEquivProd_symm_apply (y : S.perp) (a : ℤ) :
    S.quotEquivProd.symm (Submodule.Quotient.mk y, a) =
      Submodule.Quotient.mk ((y : L) + a • S.e) := by
  apply S.quotEquivProd.injective
  rw [S.quotEquivProd.apply_symm_apply, S.quotEquivProd_mk]
  ext
  · simp [S.projPerp_of_mem_perp]
  · simp [(S.mem_perp_iff.mp y.property).1]

/-- The torsion submodule of `L / M` is isomorphic to that of `Eₑ / M₀`. -/
noncomputable def torsionQuotEquiv :
    Submodule.torsion ℤ (L ⧸ C.span) ≃ₗ[ℤ] Submodule.torsion ℤ (S.perp ⧸ S.spanPerp) :=
  haveI : Subsingleton (Submodule.torsion ℤ ℤ) :=
    Submodule.subsingleton_iff_eq_bot.mpr
      (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  haveI : Unique (Submodule.torsion ℤ ℤ) := uniqueOfSubsingleton 0
  ((S.quotEquivProd.toLinearMap.torsionEquivOfInjective S.quotEquivProd.injective
    (by rw [LinearMap.range_eq_top.mpr S.quotEquivProd.surjective]; exact le_top)).trans
    (TauCeti.Submodule.torsionProdEquiv ℤ (S.perp ⧸ S.spanPerp) ℤ)).trans
    LinearEquiv.prodUnique

/-- `torsionQuotEquiv` takes a torsion class in `L / M` to the first component of
`quotEquivProd`. -/
@[simp]
theorem coe_torsionQuotEquiv_apply (x : Submodule.torsion ℤ (L ⧸ C.span)) :
    (S.torsionQuotEquiv x : S.perp ⧸ S.spanPerp) = (S.quotEquivProd x).1 := by
  simp [torsionQuotEquiv]

/-- The inverse of `torsionQuotEquiv` embeds a torsion class of `Eₑ / M₀` into `L / M` via
`quotEquivProd.symm (y, 0)`. -/
@[simp]
theorem coe_torsionQuotEquiv_symm_apply (y : Submodule.torsion ℤ (S.perp ⧸ S.spanPerp)) :
    (S.torsionQuotEquiv.symm y : L ⧸ C.span) = S.quotEquivProd.symm (y, 0) := by
  apply S.quotEquivProd.injective
  rw [S.quotEquivProd.apply_symm_apply]
  refine Prod.ext ?_ ?_
  · simpa only [LinearEquiv.apply_symm_apply] using
      (S.coe_torsionQuotEquiv_apply (S.torsionQuotEquiv.symm y)).symm
  · exact LinearMap.torsion_le_ker ((LinearMap.snd ℤ _ _).comp S.quotEquivProd.toLinearMap)
      (S.torsionQuotEquiv.symm y).property

/-- The saturation index `s = |(L / M)_tors|` equals `|(Eₑ / M₀)_tors|`. -/
theorem saturationIndex_eq :
    C.saturationIndex = Nat.card (Submodule.torsion ℤ (S.perp ⧸ S.spanPerp)) :=
  Nat.card_congr S.torsionQuotEquiv.toEquiv

/-- The quotient of the saturation of `M₀ = M ∩ Eₑ` by `M₀` is canonically isomorphic to the
torsion submodule of `Eₑ / M₀`. -/
noncomputable def saturationQuotEquiv :
    (↥(Submodule.saturation (nonZeroDivisors ℤ) S.spanPerp) ⧸
      S.spanPerp.comap (Submodule.saturation (nonZeroDivisors ℤ) S.spanPerp).subtype) ≃ₗ[ℤ]
      Submodule.torsion ℤ (S.perp ⧸ S.spanPerp) :=
  saturationQuotEquivTorsion S.spanPerp

/-- `Splitting.saturationQuotEquiv` sends a class in `sat(M₀) / M₀` to the corresponding torsion
class in `Eₑ / M₀`. -/
@[simp]
theorem coe_saturationQuotEquiv_mk
    (x : Submodule.saturation (nonZeroDivisors ℤ) S.spanPerp) :
    (S.saturationQuotEquiv (Submodule.Quotient.mk x) : S.perp ⧸ S.spanPerp) =
      Submodule.Quotient.mk (x : S.perp) :=
  coe_saturationQuotEquivTorsion_mk S.spanPerp x

/-- The saturation index `s = |(L / M)_tors|` equals the relative index of `M₀ = M ∩ Eₑ` in its
saturation inside `Eₑ`. -/
theorem saturationIndex_eq_relIndex :
    C.saturationIndex =
      S.spanPerp.toAddSubgroup.relIndex
        (Submodule.saturation (nonZeroDivisors ℤ) S.spanPerp).toAddSubgroup := by
  rw [S.saturationIndex_eq, ← Submodule.cardQuot_comap_subtype, Submodule.cardQuot_apply]
  exact (Nat.card_congr S.saturationQuotEquiv.toEquiv).symm

private theorem spanPerpIsometry_aux (S : C.Splitting) :
    let M₀ := S.spanPerp.map S.perp.subtype
    let hle : M₀ ≤ C.span := Submodule.map_le_iff_le_comap.mpr le_rfl
    let f : L.restrict M₀ →ₗ[ℤ] C.spanQuot :=
      (C.toSpanQuot.comp (Submodule.inclusion hle)).comp
        (L.restrictCarrierEquiv M₀).symm.toLinearMap
    Function.Bijective f ∧
      ∀ x y : L.restrict M₀,
        C.spanQuot.integralForm (f x) (f y) = (L.restrict M₀).integralForm x y :=
  C.isometry_restrict_spanQuot_aux (S.spanPerp.map S.perp.subtype)
    (Submodule.map_le_iff_le_comap.mpr le_rfl) (L.integralForm S.e) S.integralForm_e_delta
    (fun _ ⟨y, _, hyx⟩ ↦ hyx ▸ (S.mem_perp_iff.mp y.property).2)
    (fun u ↦ ⟨S.projPerp u, S.projPerp_mem_spanPerp u.property,
      S.projPerp_of_mem_deltaOrth ⟨u, C.span_le_deltaOrth u.property⟩⟩)

/-- The canonical isometry `M / ℤδ ≅ M₀ = M ∩ Eₑ`. -/
noncomputable def spanPerpIsometry :
    Isometry C.spanQuot (L.restrict (S.spanPerp.map S.perp.subtype)) :=
  let h := S.spanPerpIsometry_aux
  (Isometry.ofCarrierEquiv (LinearEquiv.ofBijective _ h.1) fun x y ↦ by
    simpa only [LinearEquiv.ofBijective_apply] using h.2 x y).symm

@[simp]
theorem spanPerpIsometry_carrierEquiv_symm_apply (y : S.spanPerp) :
    S.spanPerpIsometry.carrierEquiv.symm
        (L.restrictCarrierEquiv (S.spanPerp.map S.perp.subtype)
          ⟨(y : L), Submodule.mem_map_of_mem y.property⟩) =
      C.toSpanQuot ⟨(y : L), S.mem_spanPerp_iff.mp y.property⟩ := by
  dsimp only [spanPerpIsometry]
  rw [Isometry.carrierEquiv_symm, LinearEquiv.symm_symm, Isometry.carrierEquiv_ofCarrierEquiv,
    LinearEquiv.ofBijective_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rfl

@[simp]
theorem spanPerpIsometry_carrierEquiv_toSpanQuot (u : C.span) :
    S.spanPerpIsometry.carrierEquiv (C.toSpanQuot u) =
      L.restrictCarrierEquiv (S.spanPerp.map S.perp.subtype)
        ⟨(S.projPerp u : L), S.projPerp u, S.projPerp_mem_spanPerp u.property, rfl⟩ := by
  have hu_span : (S.projPerp u : L) ∈ C.span := S.projPerp_mem_spanPerp u.property
  apply S.spanPerpIsometry.carrierEquiv.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  have hsymm := S.spanPerpIsometry_carrierEquiv_symm_apply
    ⟨S.projPerp u, hu_span⟩
  rw [hsymm]
  have huv : (⟨(S.projPerp u : L), hu_span⟩ : C.span) =
      u - L.integralForm S.e u • ⟨C.delta, C.delta_mem_span⟩ :=
    Subtype.ext (S.projPerp_of_mem_deltaOrth ⟨u, C.span_le_deltaOrth u.property⟩)
  rw [huv, map_sub, map_zsmul, C.toSpanQuot_delta, smul_zero, sub_zero]

end Splitting

/-- **The radical quotient `ambientQuot` of `δ^⊥` is unimodular when `L` is unimodular.** -/
theorem ambientQuot_isUnimodular (hL : L.IsUnimodular) : C.ambientQuot.IsUnimodular :=
  L.isUnimodular_radicalQuotient_restrict_orthogonal hL C.integralForm_delta_delta C.isPrimitive_sum

/-- **The radical quotient `ambientQuot` of `δ^⊥` is even whenever `L` has even norm on `δ^⊥`.** -/
theorem ambientQuot_isEven (heven : ∀ x : C.deltaOrth, Even (L.integralNorm x)) :
    C.ambientQuot.IsEven :=
  ((isEven_restrict_iff L C.deltaOrth).mpr heven).radicalQuotient

/-- When `L` is nondegenerate, the kernel of `δ^⊥ → ambientQuot` is `ℤδ` (so `ambientQuot`
identifies with `δ^⊥ / ℤδ`). -/
theorem toAmbientQuot_eq_zero_iff [L.IsNondegenerate] (x : C.deltaOrth) :
    C.toAmbientQuot x = 0 ↔ (x : L) ∈ ℤ ∙ C.delta :=
  L.radicalQuotientMap_restrict_orthogonal_eq_zero_iff C.isPrimitive_sum x

private noncomputable def satSubLattice (L : IntegralLattice V) (P : Submodule ℤ L) :
    Submodule ℤ (ℚ ⊗[ℤ] ↥(Submodule.saturation (nonZeroDivisors ℤ) P)) :=
  let sat := Submodule.saturation (nonZeroDivisors ℤ) P
  (P.comap sat.subtype).map (TensorProduct.mk ℤ ℚ sat 1)

private theorem isFullLattice_satSubLattice (L : IntegralLattice V) (P : Submodule ℤ L) :
    (satSubLattice L P).IsFullLattice ℚ := by
  let sat := Submodule.saturation (nonZeroDivisors ℤ) P
  let L_sat := L.restrict sat
  have _ : Module.Finite ℤ L_sat.carrier :=
    Module.Finite.iff_fg.mpr (Submodule.IsLattice.fg ℚ L_sat.carrier)
  have hfg : (satSubLattice L P).FG :=
    (IsNoetherian.noetherian _).map (TensorProduct.mk ℤ ℚ sat 1)
  refine { toIsLattice := Submodule.IsLattice.of_fg ℚ hfg, span_eq_top := top_unique ?_ }
  rw [← L_sat.isFullLattice.span_eq_top, Submodule.span_le]
  intro x hx
  obtain ⟨s, rfl⟩ := (mem_restrict_carrier_iff L sat x).mp hx
  obtain ⟨c, hc, hcs⟩ := Submodule.mem_saturation_iff.mp s.property
  have hcx : (c : ℤ) • ((1 : ℚ) ⊗ₜ[ℤ] s) ∈ satSubLattice L P := by
    refine ⟨(c : ℤ) • s, hcs, ?_⟩
    -- Evaluate the unit tensor map so the tensor scalar-action lemma can rewrite the goal.
    change (1 : ℚ) ⊗ₜ[ℤ] ((c : ℤ) • s) = (c : ℤ) • ((1 : ℚ) ⊗ₜ[ℤ] s)
    rw [TensorProduct.tmul_smul]
  have hmem := (Submodule.span ℚ (satSubLattice L P : Set (ℚ ⊗[ℤ] sat))).smul_mem
    ((c : ℤ) : ℚ)⁻¹ (Submodule.subset_span hcx)
  rwa [← Int.cast_smul_eq_zsmul ℚ, smul_smul,
    inv_mul_cancel₀ (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hc)), one_smul] at hmem

private theorem satSubLattice_le (L : IntegralLattice V) (P : Submodule ℤ L) :
    satSubLattice L P ≤
      (L.restrict (Submodule.saturation (nonZeroDivisors ℤ) P)).carrier := by
  rintro _ ⟨y, _, rfl⟩
  exact (mem_restrict_carrier_iff L _ _).mpr ⟨y, rfl⟩

private theorem discriminant_satSubLattice_eq (L : IntegralLattice V) (P : Submodule ℤ L) :
    let sat := Submodule.saturation (nonZeroDivisors ℤ) P
    let _ : (satSubLattice L P).IsFullLattice ℚ := isFullLattice_satSubLattice L P
    ((L.restrict sat).restrictFull (satSubLattice L P) (satSubLattice_le L P)).discriminant =
      (L.restrict P).discriminant := by
  intro sat _
  let L_sat := L.restrict sat
  let L_sub := L_sat.restrictFull (satSubLattice L P) (satSubLattice_le L P)
  have h0_le : P ≤ sat := (Submodule.saturation (nonZeroDivisors ℤ)).le_closure P
  let f : L.restrict P →ₗ[ℤ] L_sub :=
    { toFun x :=
        ⟨1 ⊗ₜ[ℤ] Submodule.inclusion h0_le ((L.restrictCarrierEquiv P).symm x), by
          rw [L_sat.restrictFull_carrier]
          exact ⟨Submodule.inclusion h0_le ((L.restrictCarrierEquiv P).symm x),
            ((L.restrictCarrierEquiv P).symm x).property, rfl⟩⟩
      map_add' _ _ := Subtype.ext (by simp [TensorProduct.tmul_add])
      map_smul' _ _ := Subtype.ext (by simp [TensorProduct.tmul_smul]) }
  have hf_val (w) : (f w : ℚ ⊗[ℤ] sat) =
      (1 : ℚ) ⊗ₜ[ℤ] Submodule.inclusion h0_le ((L.restrictCarrierEquiv P).symm w) := rfl
  have hbij : Function.Bijective f := ⟨fun x y hxy ↦
      (L.restrictCarrierEquiv P).symm.injective (Subtype.ext (congrArg (fun a : sat ↦ (a : L))
        (Module.Flat.tensorProduct_mk_injective ℤ sat ℚ (Subtype.ext_iff.mp hxy)))),
    fun z ↦ by
      have hz : (z : ℚ ⊗[ℤ] sat) ∈ satSubLattice L P := by
        simpa [L_sub, L_sat.restrictFull_carrier] using z.property
      obtain ⟨s, hs, hsz⟩ := hz
      refine ⟨L.restrictCarrierEquiv P ⟨s.val, hs⟩, Subtype.ext ?_⟩
      rw [hf_val, LinearEquiv.symm_apply_apply]; exact hsz⟩
  have hform : ∀ x y : L.restrict P, L_sub.integralForm (f x) (f y) =
      (L.restrict P).integralForm x y := fun x y ↦ by
    obtain ⟨x', rfl⟩ := (L.restrictCarrierEquiv P).surjective x
    obtain ⟨y', rfl⟩ := (L.restrictCarrierEquiv P).surjective y
    have hval (w : P) : L.restrictMap sat (f (L.restrictCarrierEquiv P w) : ℚ ⊗[ℤ] sat) =
        ((w : L) : V) := by
      rw [hf_val, LinearEquiv.symm_apply_apply, restrictMap_tmul, one_smul,
        Submodule.coe_inclusion]
    apply Int.cast_injective (α := ℚ)
    rw [L_sub.integralForm_cast, L_sat.restrictFull_form, ← L.form_restrictMap, hval x', hval y',
      L.integralForm_restrictCarrierEquiv, L.integralForm_cast]
  exact (Isometry.ofCarrierEquiv (LinearEquiv.ofBijective f hbij) hform).discriminant_eq.symm

private theorem relIndex_satSubLattice_eq (L : IntegralLattice V) (P : Submodule ℤ L) :
    let sat := Submodule.saturation (nonZeroDivisors ℤ) P
    let L_sat := L.restrict sat
    let _ : (satSubLattice L P).IsFullLattice ℚ := isFullLattice_satSubLattice L P
    (L_sat.restrictFull (satSubLattice L P) (satSubLattice_le L P)).carrier.toAddSubgroup.relIndex
      L_sat.carrier.toAddSubgroup = Nat.card (Submodule.torsion ℤ (L ⧸ P)) := by
  intro sat L_sat _
  let ι₁ : sat →ₗ[ℤ] ℚ ⊗[ℤ] sat := TensorProduct.mk ℤ ℚ sat 1
  have hι₁ : Function.Injective ι₁ := Module.Flat.tensorProduct_mk_injective ℤ sat ℚ
  have hcarrier : L_sat.carrier = (⊤ : Submodule ℤ sat).map ι₁ := by
    rw [L.restrict_carrier, Submodule.map_top]; rfl
  let e₁ : (↥L_sat.carrier ⧸ (satSubLattice L P).comap L_sat.carrier.subtype) ≃ₗ[ℤ]
      (↥(⊤ : Submodule ℤ sat) ⧸
        Submodule.comap (⊤ : Submodule ℤ sat).subtype (P.comap sat.subtype)) :=
    (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hcarrier)
      (by ext ⟨x, hx⟩; simp [Submodule.mem_map_equiv, satSubLattice, ι₁, sat])).trans
      (ι₁.mapSubquotientEquivOfInjective hι₁ (P.comap sat.subtype) ⊤)
  let e₂ : (↥(⊤ : Submodule ℤ sat) ⧸
        Submodule.comap (⊤ : Submodule ℤ sat).subtype (P.comap sat.subtype)) ≃ₗ[ℤ]
      (↥sat ⧸ P.comap sat.subtype) :=
    Submodule.Quotient.equiv _ _ Submodule.topEquiv (by ext x; simp [Submodule.mem_map_equiv])
  rw [L_sat.restrictFull_carrier,
    ← Submodule.cardQuot_comap_subtype L_sat.carrier (satSubLattice L P), Submodule.cardQuot_apply]
  exact Nat.card_congr ((e₁.trans e₂).trans (saturationQuotEquivTorsion P)).toEquiv

private theorem card_torsion_sq_dvd_discriminant_restrict (L : IntegralLattice V)
    (P : Submodule ℤ L) :
    Nat.card (Submodule.torsion ℤ (L ⧸ P)) ^ 2 ∣ (L.restrict P).discriminant := by
  let sat := Submodule.saturation (nonZeroDivisors ℤ) P
  let L_sat := L.restrict sat
  have _ : (satSubLattice L P).IsFullLattice ℚ := isFullLattice_satSubLattice L P
  let L_sub := L_sat.restrictFull (satSubLattice L P) (satSubLattice_le L P)
  have hmul := L_sub.discriminant_eq_mul_relIndex_sq L_sat (L_sat.restrictFull_form _ _)
    (by rw [L_sat.restrictFull_carrier]; exact satSubLattice_le L P)
  rw [discriminant_satSubLattice_eq L P, relIndex_satSubLattice_eq L P] at hmul
  exact ⟨L_sat.discriminant, hmul.trans (mul_comm _ _)⟩

private theorem card_torsion_inf_ker_eq (φ : L →ₗ[ℤ] ℤ) (hφ : φ C.delta = 1) :
    Nat.card (Submodule.torsion ℤ (L ⧸ (C.span ⊓ LinearMap.ker φ))) = C.saturationIndex := by
  let g : L →ₗ[ℤ] (L ⧸ C.span) × ℤ := C.span.mkQ.prod φ
  have hker : LinearMap.ker g = C.span ⊓ LinearMap.ker φ := by
    rw [LinearMap.ker_prod, Submodule.ker_mkQ]
  have hsurj : Function.Surjective g := by
    rintro ⟨q, a⟩
    obtain ⟨x, rfl⟩ := C.span.mkQ_surjective q
    refine ⟨x + (a - φ x) • C.delta, Prod.ext ?_ ?_⟩
    · simp [g, (Submodule.Quotient.mk_eq_zero C.span).mpr (smul_mem _ _ C.delta_mem_span)]
    · simp [g, hφ]
  let e : (L ⧸ (C.span ⊓ LinearMap.ker φ)) ≃ₗ[ℤ] (L ⧸ C.span) × ℤ :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (g.quotKerEquivOfSurjective hsurj)
  have : Subsingleton (Submodule.torsion ℤ ℤ) :=
    Submodule.subsingleton_iff_eq_bot.mpr
      (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  have : Unique (Submodule.torsion ℤ ℤ) := uniqueOfSubsingleton 0
  let etors := ((e.toLinearMap.torsionEquivOfInjective e.injective
    (by rw [LinearMap.range_eq_top.mpr e.surjective]; exact le_top)).trans
    (TauCeti.Submodule.torsionProdEquiv ℤ (L ⧸ C.span) ℤ)).trans
    LinearEquiv.prodUnique
  exact (Nat.card_congr etors.toEquiv).trans C.saturationIndex_def.symm

private theorem discriminant_restrict_inf_ker_eq (φ : L →ₗ[ℤ] ℤ) (hφ : φ C.delta = 1) :
    (L.restrict (C.span ⊓ LinearMap.ker φ)).discriminant = n := by
  have h := C.isometry_restrict_spanQuot_aux (C.span ⊓ LinearMap.ker φ) inf_le_left φ hφ
    inf_le_right fun u ↦ ⟨sub_mem u.property (smul_mem _ _ C.delta_mem_span), by simp [hφ]⟩
  rw [(Isometry.ofCarrierEquiv (LinearEquiv.ofBijective _ h.1) h.2).discriminant_eq,
    C.discriminant_spanQuot]

/-- For any primitive null cycle, the square of the saturation index divides the cycle length. -/
theorem saturationIndex_sq_dvd : C.saturationIndex ^ 2 ∣ n := by
  obtain ⟨φ, hφ⟩ := isPrimitive_def.mp C.isPrimitive_sum
  have hcard := C.card_torsion_inf_ker_eq φ hφ
  have hdisc := C.discriminant_restrict_inf_ker_eq φ hφ
  have hdvd := card_torsion_sq_dvd_discriminant_restrict L (C.span ⊓ LinearMap.ker φ)
  rwa [hcard, hdisc] at hdvd

/-- For any primitive null cycle, the saturation index divides the cycle length. -/
theorem saturationIndex_dvd : C.saturationIndex ∣ n :=
  dvd_trans (dvd_pow_self _ (by norm_num)) C.saturationIndex_sq_dvd

end NullCycle

/-- **Linear independence and `s² ∣ n` for a primitive null cycle in a unimodular lattice.** -/
theorem cycle_classes_independent_and_saturation_index_sq_dvd
    (L : IntegralLattice V) (_hL : L.IsUnimodular)
    (n : ℕ) [NeZero n] (D : ZMod n → L)
    (hD : ∀ i j, L (D i) (D j) = (-2 : ℚ) * (if i = j then 1 else 0)
      + (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0))
    (hprim : ∀ (k : ℤ) (y : L), (∑ i, D i) = k • y → IsUnit k) :
    let M := Submodule.span ℤ (Set.range D)
    let s := Nat.card (Submodule.torsion ℤ (L ⧸ M))
    LinearIndependent ℤ D ∧ s ^ 2 ∣ n :=
  let C := NullCycle.ofFormEq L n D hD hprim
  ⟨C.linearIndependent, C.saturationIndex_sq_dvd⟩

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

/-- The single component of the hyperbolic plane cycle is its first basis vector. -/
@[simp]
theorem hyperbolicPlaneNullCycleOne_apply (i : ZMod 1) :
    hyperbolicPlaneNullCycleOne i = hyperbolicPlaneBasis 0 :=
  (rfl)

end IntegralLattice

end TauCeti
