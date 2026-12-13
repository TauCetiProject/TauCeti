/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.Module.Primitive.Basic
public import TauCeti.Algebra.Module.Submodule.Saturation
public import TauCeti.LinearAlgebra.IntegralLattice.RadicalQuotient
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.ZeroSum
public import TauCeti.LinearAlgebra.IntegralLattice.Scaling
import TauCeti.LinearAlgebra.IntegralLattice.Index
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Data.ZMod.Periodic
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.Affine

/-!
# Cycle sublattices of square zero in integral lattices

Let `L` be an integral lattice and `D : ZMod n → L` (`n ≥ 1`) be a cycle of classes
satisfying `D_i · D_j = -2[i = j] + [j = i + 1] + [j = i - 1]` with `δ = ∑ i, D_i` primitive in
`L`. Write `M = span ℤ (range D)` for the cycle sublattice, `δ^⊥` and `K = M^⊥` for the
orthogonal complements in `L`, `M^sat` for the saturation of `M` in `L`, `Mbar = M / ℤδ` and
`Mbar^sat = M^sat / ℤδ` for their radical quotients, and `s = #(torsion ℤ (L / M))` for the
saturation index.

Without any unimodularity assumption on `L`, the classes `D_i` are `ℤ`-linearly independent,
`Mbar` is isometric to the negated root lattice `A_{n-1}` (negative definite of rank `n - 1` and
discriminant `n`), `disc(Mbar^sat) * s ^ 2 = n`, and hence `s ^ 2 ∣ n`.
For two or more components, the isometry uses the radical quotient of the negated affine
root lattice via `TauCeti.AffineDynkinType.negRadicalQuotientIsometry`.

## Main definitions

* `TauCeti.IntegralLattice.SquareZeroCycle`: a cycle of classes `D : ZMod n → L` with intersection
  matrix `-2[i = j] + [j = i + 1] + [j = i - 1]` and primitive sum `δ = ∑ i, D_i`.
* `TauCeti.IntegralLattice.SquareZeroCycle.ofForallIsUnit`: constructor from the rational pairing
  and the divisibility criterion for primitivity of `δ`.
* `TauCeti.IntegralLattice.SquareZeroCycle.nullClass`, `spanSubmodule`, `nullOrthogonal`,
  `cycleOrthogonal`, `saturationSubmodule`, `saturationIndex`: `δ`, `M`, `δ^⊥`, `K`, `M^sat`, and
  `s`.
* `TauCeti.IntegralLattice.SquareZeroCycle.cycleQuotientLattice`, `toCycleQuotient`,
  `saturatedCycleQuotientLattice`, `toSaturatedCycleQuotient`: the radical quotients `Mbar` and
  `Mbar^sat` and their canonical surjections from `M` and `M^sat`.
* `TauCeti.IntegralLattice.SquareZeroCycle.cycleQuotientIsometryNegZeroSum`: the explicit
  isometry `Mbar ≅ -zeroSumLattice (n - 1)`.

## Main results

* `TauCeti.IntegralLattice.SquareZeroCycle.linearIndependent`: the classes `D_i` are `ℤ`-linearly
  independent.
* `TauCeti.IntegralLattice.SquareZeroCycle.saturationIndex_eq_relIndex`: `s = [M^sat : M]`.
* `TauCeti.IntegralLattice.SquareZeroCycle.isNegDef_cycleQuotientLattice`,
  `finrank_cycleQuotientLattice`, `discriminant_cycleQuotientLattice`: `Mbar` is negative definite
  of rank `n - 1` and discriminant `n`.
* `SquareZeroCycle.discriminant_saturatedCycleQuotientLattice_mul_saturationIndex_sq`:
  `disc(Mbar^sat) * s ^ 2 = n`.
* `TauCeti.IntegralLattice.SquareZeroCycle.saturationIndex_sq_dvd`: `s ^ 2 ∣ n`.

## References

* E. Looijenga, *Rational surfaces with an anti-canonical cycle*, Ann. of Math. 114 (1981),
  Chapter I, Proposition (5.2).
-/

public section

open Module TensorProduct

namespace TauCeti.IntegralLattice

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-! ## Cycle data and sublattices -/

/-- A cycle of classes `D : ZMod n → L` (`n ≥ 1`) in an integral lattice `L` with cyclic
intersection pairing `D_i · D_j = -2[i = j] + [j = i + 1] + [j = i - 1]` and primitive sum
`δ = ∑ i, D_i`. -/
@[ext]
structure SquareZeroCycle (L : IntegralLattice V) (n : ℕ) [NeZero n] where
  /-- The `n` cycle classes indexed cyclically by `ZMod n`. -/
  comp : ZMod n → L
  /-- The cyclic intersection pairing `D_i · D_j = -2[i = j] + [j = i + 1] + [j = i - 1]`. -/
  integralForm_comp : ∀ i j : ZMod n, L.integralForm (comp i) (comp j) =
    -2 * (if i = j then 1 else 0) + (if j = i + 1 then 1 else 0) +
      (if j = i - 1 then 1 else 0)
  /-- Primitivity of the sum `δ = ∑ i, D_i` in `L`. -/
  isPrimitive_sum : IsPrimitive (∑ i, comp i)

namespace SquareZeroCycle

variable {L : IntegralLattice V} {n : ℕ} [NeZero n]

/-- Construct a `SquareZeroCycle` from the rational pairing `L (D i) (D j)` and the divisibility
form of primitivity `∀ k y, ∑ i, D i = k • y → IsUnit k`. -/
noncomputable def ofForallIsUnit (D : ZMod n → L)
    (hD : ∀ i j, L (D i) (D j) = (-2 : ℚ) * (if i = j then 1 else 0) +
      (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0))
    (hprim : ∀ (k : ℤ) (y : L), (∑ i, D i) = k • y → IsUnit k) : SquareZeroCycle L n where
  comp := D
  integralForm_comp i j := by
    apply Int.cast_injective (α := ℚ)
    rw [L.integralForm_cast, ← L.coe_form_apply, hD i j]
    push_cast
    ring
  isPrimitive_sum := by
    have hne : (∑ i, D i) ≠ 0 := fun h0 ↦ by
      rcases Int.isUnit_iff.mp (hprim 2 0 (by simpa using h0)) with h | h <;> omega
    obtain ⟨d, w, hd, hw, hdw⟩ := exists_eq_zsmul_isPrimitive hne
    have hd1 : d = 1 := by
      rcases Int.isUnit_iff.mp (hprim d w hdw) with rfl | rfl <;> omega
    rwa [hdw, hd1, one_smul]

/-- The components of `ofForallIsUnit D hD hprim` are `D`. -/
@[simp]
theorem ofForallIsUnit_comp (D : ZMod n → L)
    (hD : ∀ i j, L (D i) (D j) = (-2 : ℚ) * (if i = j then 1 else 0) +
      (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0))
    (hprim : ∀ (k : ℤ) (y : L), (∑ i, D i) = k • y → IsUnit k) :
    (ofForallIsUnit D hD hprim).comp = D :=
  (rfl)

section Basic

variable (C : SquareZeroCycle L n)

/-- The null class `δ = ∑ i, D_i` of the cycle. -/
def nullClass : L :=
  ∑ i, C.comp i

/-- Unfolding the null class as the sum of the cycle components. -/
theorem nullClass_def : C.nullClass = ∑ i, C.comp i :=
  (rfl)

/-- The null class is primitive in `L`. -/
theorem isPrimitive_nullClass : IsPrimitive C.nullClass :=
  C.isPrimitive_sum

/-- The null class is nonzero. -/
theorem nullClass_ne_zero : C.nullClass ≠ 0 :=
  C.isPrimitive_nullClass.ne_zero

/-- Every cycle component pairs to zero with the null class. -/
@[simp]
theorem integralForm_comp_nullClass (i : ZMod n) :
    L.integralForm (C.comp i) C.nullClass = 0 := by
  rw [nullClass_def, map_sum]
  have h0 : (∑ j : ZMod n, if i = j then (1 : ℤ) else 0) = 1 := by simp
  have h1 : (∑ j : ZMod n, if j = i + 1 then (1 : ℤ) else 0) = 1 := by simp
  have h2 : (∑ j : ZMod n, if j = i - 1 then (1 : ℤ) else 0) = 1 := by simp
  simp only [C.integralForm_comp, Finset.sum_add_distrib, ← Finset.mul_sum, h0, h1, h2]
  ring

/-- The null class pairs to zero with every cycle component. -/
@[simp]
theorem integralForm_nullClass_comp (i : ZMod n) :
    L.integralForm C.nullClass (C.comp i) = 0 := by
  rw [L.isSymm_integralForm.eq, C.integralForm_comp_nullClass]

/-- The null class has self-pairing zero. -/
@[simp]
theorem integralForm_nullClass_self :
    L.integralForm C.nullClass C.nullClass = 0 := by
  conv_lhs => arg 1; rw [nullClass_def]
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ C.integralForm_comp_nullClass i

/-- The null class is isotropic. -/
@[simp]
theorem integralNorm_nullClass : L.integralNorm C.nullClass = 0 := by
  rw [integralNorm_apply, C.integralForm_nullClass_self]

/-- The self-pairing of a rational linear combination of the cycle components is
`-∑ k, (x k - x (k - 1)) ^ 2`. -/
theorem form_sum_smul_comp_self (x : ZMod n → ℚ) :
    L.form (∑ i, x i • (C.comp i : V)) (∑ i, x i • (C.comp i : V)) =
      -∑ k : ZMod n, (x k - x (k - 1)) ^ 2 := by
  have hshift : ∀ f : ZMod n → ℚ, ∑ k : ZMod n, f (k - 1) = ∑ k : ZMod n, f k :=
    fun f ↦ Fintype.sum_equiv (Equiv.subRight 1) _ _ fun _ ↦ rfl
  have h1 : (∑ i : ZMod n, x i * x (i + 1)) = ∑ k : ZMod n, x (k - 1) * x k := by
    simpa [sub_add_cancel] using (hshift fun k ↦ x k * x (k + 1)).symm
  have hrow : ∀ i : ZMod n, L.form (C.comp i) (∑ j : ZMod n, x j • (C.comp j : V)) =
      -2 * x i + x (i + 1) + x (i - 1) := fun i ↦ by
    rw [map_sum]
    have hcomp : ∀ j : ZMod n, L.form (C.comp i) (x j • (C.comp j : V)) =
        (if i = j then -2 * x j else 0) + (if j = i + 1 then x j else 0) +
          (if j = i - 1 then x j else 0) := fun j ↦ by
      rw [map_smul, smul_eq_mul, ← L.integralForm_cast, C.integralForm_comp]
      push_cast; split_ifs <;> ring
    simp only [hcomp, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hlin : L.form (∑ i, x i • (C.comp i : V)) (∑ i, x i • (C.comp i : V)) =
      -2 * ∑ i : ZMod n, x i * x i + ∑ i : ZMod n, x i * x (i + 1) +
        ∑ i : ZMod n, x i * x (i - 1) := by
    have hL : L.form (∑ i, x i • (C.comp i : V)) = ∑ i, x i • L.form (C.comp i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul L.form _ _
    rw [hL, LinearMap.sum_apply]
    simp_rw [LinearMap.smul_apply, smul_eq_mul, hrow, mul_add, Finset.sum_add_distrib]
    congr 2
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsq : ∑ k : ZMod n, (x k - x (k - 1)) ^ 2 =
      ∑ k : ZMod n, (x k * x k + x (k - 1) * x (k - 1) - 2 * (x k * x (k - 1))) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlin, h1, hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hshift (fun k ↦ x k * x k)]
  have hcomm_sum : ∑ k : ZMod n, x (k - 1) * x k = ∑ k : ZMod n, x k * x (k - 1) :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  linarith [hcomm_sum]

/-- The self-pairing of an integral linear combination of the cycle components is
`-∑ k, (x k - x (k - 1)) ^ 2`. -/
theorem integralForm_sum_smul_comp_self (x : ZMod n → ℤ) :
    L.integralForm (∑ i, x i • C.comp i) (∑ i, x i • C.comp i) =
      -∑ k : ZMod n, (x k - x (k - 1)) ^ 2 := by
  apply Int.cast_injective (α := ℚ)
  rw [L.integralForm_cast]
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℚ,
    Int.cast_neg, Int.cast_sum, Int.cast_pow, Int.cast_sub] using
    C.form_sum_smul_comp_self (fun i ↦ (x i : ℚ))

/-- **The cycle classes are `ℤ`-linearly independent.** -/
theorem linearIndependent : LinearIndependent ℤ C.comp := by
  rw [Fintype.linearIndependent_iff]
  intro x hx
  have hzero : ∑ k : ZMod n, (x k - x (k - 1)) ^ 2 = 0 := by
    have h := congrArg (fun v ↦ L.integralForm v v) hx
    rw [C.integralForm_sum_smul_comp_self] at h
    simp only [map_zero] at h
    exact neg_eq_zero.mp h
  have hdiff : ∀ k : ZMod n, x k = x (k - 1) := fun k ↦ by
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hzero k
      (Finset.mem_univ k)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hper : Function.Periodic x 1 := fun k ↦ by
    simpa only [add_sub_cancel_right] using hdiff (k + 1)
  have hconst (i : ZMod n) : x i = x 0 :=
    hper.apply_eq_apply_zmod_of_isUnit isUnit_one i 0
  have hsmul : x 0 • C.nullClass = 0 := by
    rw [nullClass_def, Finset.smul_sum]
    simpa [hconst] using hx
  have hx0 : x 0 = 0 := C.isPrimitive_nullClass.zsmul_left_injective (by simpa using hsmul)
  intro i
  rw [hconst i, hx0]

/-- The cycle sublattice `M = span ℤ (range D)` inside `L`. -/
def spanSubmodule : Submodule ℤ L :=
  Submodule.span ℤ (Set.range C.comp)

/-- The cycle span is generated by the components of the cycle. -/
theorem spanSubmodule_def : C.spanSubmodule = Submodule.span ℤ (Set.range C.comp) :=
  (rfl)

/-- A submodule contains the cycle span exactly when it contains every component. -/
theorem spanSubmodule_le_iff {N : Submodule ℤ L} :
    C.spanSubmodule ≤ N ↔ ∀ i, C.comp i ∈ N := by
  rw [spanSubmodule_def, Submodule.span_le, Set.range_subset_iff]
  rfl

/-- The orthogonal complement `δ^⊥` of the null class inside `L`. -/
noncomputable def nullOrthogonal : Submodule ℤ L :=
  L.integralForm.orthogonal (ℤ ∙ C.nullClass)

/-- The orthogonal complement `K = M^⊥` of the cycle sublattice inside `L`. -/
noncomputable def cycleOrthogonal : Submodule ℤ L :=
  L.integralForm.orthogonal C.spanSubmodule

/-- The saturation `M^sat` of the cycle sublattice `M` inside `L`. -/
def saturationSubmodule : Submodule ℤ L :=
  Submodule.saturation (nonZeroDivisors ℤ) C.spanSubmodule

/-- The saturation index `s = #(torsion ℤ (L / M))` of `M` in `L`. -/
noncomputable def saturationIndex : ℕ :=
  Nat.card (Submodule.torsion ℤ (L ⧸ C.spanSubmodule))

/-- The saturation index counts the torsion classes in the quotient by the cycle span. -/
theorem saturationIndex_def :
    C.saturationIndex = Nat.card (Submodule.torsion ℤ (L ⧸ C.spanSubmodule)) :=
  (rfl)

/-- A vector lies in `δ^⊥` iff it pairs to zero with `δ`. -/
@[simp]
theorem mem_nullOrthogonal_iff (x : L) :
    x ∈ C.nullOrthogonal ↔ L.integralForm x C.nullClass = 0 := by
  rw [nullOrthogonal, LinearMap.BilinForm.orthogonal, Submodule.orthogonalBilin_span_singleton,
    LinearMap.mem_ker, L.isSymm_integralForm.eq]

/-- A vector lies in `K = M^⊥` iff it pairs to zero with every cycle component `D_i`. -/
@[simp]
theorem mem_cycleOrthogonal_iff (x : L) :
    x ∈ C.cycleOrthogonal ↔ ∀ i : ZMod n, L.integralForm (C.comp i) x = 0 := by
  rw [cycleOrthogonal, spanSubmodule_def, LinearMap.BilinForm.orthogonal,
    Submodule.mem_orthogonalBilin_span]
  simp only [Set.forall_mem_range]

/-- A vector lies in `M^sat` iff some nonzero integer multiple of it lies in `M`. -/
@[simp]
theorem mem_saturationSubmodule_iff (x : L) :
    x ∈ C.saturationSubmodule ↔ ∃ k : ℤ, k ≠ 0 ∧ k • x ∈ C.spanSubmodule := by
  simp only [saturationSubmodule, Submodule.mem_saturation_iff, mem_nonZeroDivisors_iff_ne_zero]

/-- Each cycle component lies in `M`. -/
theorem comp_mem_spanSubmodule (i : ZMod n) : C.comp i ∈ C.spanSubmodule :=
  Submodule.subset_span (Set.mem_range_self i)

/-- The null class lies in `M`. -/
theorem nullClass_mem_spanSubmodule : C.nullClass ∈ C.spanSubmodule :=
  Submodule.sum_mem _ fun i _ ↦ C.comp_mem_spanSubmodule i

/-- Each cycle component lies in `δ^⊥`. -/
theorem comp_mem_nullOrthogonal (i : ZMod n) : C.comp i ∈ C.nullOrthogonal :=
  (C.mem_nullOrthogonal_iff _).mpr (C.integralForm_comp_nullClass i)

/-- The cycle sublattice `M` lies in `δ^⊥`. -/
theorem spanSubmodule_le_nullOrthogonal : C.spanSubmodule ≤ C.nullOrthogonal :=
  C.spanSubmodule_le_iff.mpr C.comp_mem_nullOrthogonal

/-- `M ≤ M^sat`. -/
theorem spanSubmodule_le_saturationSubmodule : C.spanSubmodule ≤ C.saturationSubmodule :=
  (Submodule.saturation (nonZeroDivisors ℤ)).le_closure C.spanSubmodule

/-- `M^sat ≤ δ^⊥`. -/
theorem saturationSubmodule_le_nullOrthogonal : C.saturationSubmodule ≤ C.nullOrthogonal := by
  intro x hx
  obtain ⟨k, hk, hkx⟩ := (C.mem_saturationSubmodule_iff x).mp hx
  have horth : L.integralForm (k • x) C.nullClass = 0 :=
    (C.mem_nullOrthogonal_iff _).mp (C.spanSubmodule_le_nullOrthogonal hkx)
  rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero] at horth
  exact (C.mem_nullOrthogonal_iff x).mpr (horth.resolve_left hk)

/-- `K ≤ δ^⊥`. -/
theorem cycleOrthogonal_le_nullOrthogonal : C.cycleOrthogonal ≤ C.nullOrthogonal :=
  L.integralForm.orthogonal_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
    C.nullClass_mem_spanSubmodule)

/-- The null class lies in `K = M^⊥`. -/
theorem nullClass_mem_cycleOrthogonal : C.nullClass ∈ C.cycleOrthogonal :=
  (C.mem_cycleOrthogonal_iff _).mpr C.integralForm_comp_nullClass

/-- The saturation index `s` equals `[M^sat : M]`. -/
theorem saturationIndex_eq_relIndex :
    C.saturationIndex =
      C.spanSubmodule.toAddSubgroup.relIndex C.saturationSubmodule.toAddSubgroup :=
  (C.spanSubmodule.relIndex_saturation (nonZeroDivisors ℤ)).symm

end Basic

/-! ## The cycle quotient `Mbar ≅ -A_{n-1}` and `s ^ 2 ∣ n` -/

section CycleQuotient

/-- The radical quotient `Mbar` of the cycle sublattice `M`. -/
noncomputable abbrev cycleQuotientLattice (C : SquareZeroCycle L n) :
    IntegralLattice ((ℚ ⊗[ℤ] C.spanSubmodule) ⧸ (L.restrict C.spanSubmodule).radical) :=
  (L.restrict C.spanSubmodule).radicalQuotient

/-- The radical quotient `Mbar^sat` of the saturated cycle sublattice `M^sat`. -/
noncomputable abbrev saturatedCycleQuotientLattice (C : SquareZeroCycle L n) :
    IntegralLattice ((ℚ ⊗[ℤ] C.saturationSubmodule) ⧸
      (L.restrict C.saturationSubmodule).radical) :=
  (L.restrict C.saturationSubmodule).radicalQuotient

/-- The canonical surjection `M →ₗ[ℤ] Mbar`. -/
noncomputable def toCycleQuotient (C : SquareZeroCycle L n) :
    C.spanSubmodule →ₗ[ℤ] C.cycleQuotientLattice :=
  (L.restrict C.spanSubmodule).radicalQuotientMap.comp
    (L.restrictCarrierEquiv C.spanSubmodule).toLinearMap

/-- The canonical surjection `M^sat →ₗ[ℤ] Mbar^sat`. -/
noncomputable def toSaturatedCycleQuotient (C : SquareZeroCycle L n) :
    C.saturationSubmodule →ₗ[ℤ] C.saturatedCycleQuotientLattice :=
  (L.restrict C.saturationSubmodule).radicalQuotientMap.comp
    (L.restrictCarrierEquiv C.saturationSubmodule).toLinearMap

variable (C : SquareZeroCycle L n)

/-- The canonical map `M →ₗ[ℤ] Mbar` is surjective. -/
theorem toCycleQuotient_surjective : Function.Surjective C.toCycleQuotient :=
  (L.restrict C.spanSubmodule).radicalQuotientMap_surjective.comp
    (L.restrictCarrierEquiv C.spanSubmodule).surjective

/-- The canonical map `M^sat →ₗ[ℤ] Mbar^sat` is surjective. -/
theorem toSaturatedCycleQuotient_surjective :
    Function.Surjective C.toSaturatedCycleQuotient :=
  (L.restrict C.saturationSubmodule).radicalQuotientMap_surjective.comp
    (L.restrictCarrierEquiv C.saturationSubmodule).surjective

/-- The map `M →ₗ[ℤ] Mbar` preserves the integral bilinear form. -/
@[simp]
theorem integralForm_toCycleQuotient (x y : C.spanSubmodule) :
    C.cycleQuotientLattice.integralForm (C.toCycleQuotient x) (C.toCycleQuotient y) =
      L.integralForm x y := by
  simp [toCycleQuotient]

/-- The map `M^sat →ₗ[ℤ] Mbar^sat` preserves the integral bilinear form. -/
@[simp]
theorem integralForm_toSaturatedCycleQuotient (x y : C.saturationSubmodule) :
    C.saturatedCycleQuotientLattice.integralForm
        (C.toSaturatedCycleQuotient x) (C.toSaturatedCycleQuotient y) =
      L.integralForm x y := by
  simp [toSaturatedCycleQuotient]

private noncomputable def spanBasis : Basis (ZMod n) ℤ C.spanSubmodule :=
  Basis.span C.linearIndependent

private theorem coe_spanBasis (i : ZMod n) : (C.spanBasis i : L) = C.comp i :=
  Basis.coe_span_apply C.linearIndependent i

private theorem sum_spanBasis :
    ∑ i, C.spanBasis i = (⟨C.nullClass, C.nullClass_mem_spanSubmodule⟩ : C.spanSubmodule) := by
  apply Subtype.ext
  simp only [Submodule.coe_sum, coe_spanBasis, nullClass_def]

open Fin.CommRing in
private theorem neg_cartanMatrix_affineA_apply {m : ℕ} (hm : 1 ≤ m) (i j : Fin (m + 1)) :
    -(AffineDynkinType.A m).cartanMatrix i j =
      -2 * (if i = j then 1 else 0) +
        (if ZMod.finEquiv (m + 1) j = ZMod.finEquiv (m + 1) i + 1 then 1 else 0) +
        (if ZMod.finEquiv (m + 1) j = ZMod.finEquiv (m + 1) i - 1 then 1 else 0) := by
  rcases m with _ | _ | m
  · omega
  · -- The two-component graph counts the two neighbours with multiplicity.
    change -((AffineDynkinType.A 1).cartanMatrix i j) = _
    erw [AffineDynkinType.cartanMatrix_A_one_apply (i := i) (j := j)]
    fin_cases i <;> fin_cases j <;> decide
  · have hg : (AffineDynkinType.A (m + 1 + 1)).IsGraphical := by
      simp [AffineDynkinType.isGraphical_iff_ne_A_one]
    erw [AffineDynkinType.cartanMatrix_apply hg i j]
    let e := ZMod.finEquiv (m + 1 + 1 + 1)
    have hnext : j - i = 1 ↔ e j = e i + 1 := by
      rw [← e.injective.eq_iff, map_sub, map_one, sub_eq_iff_eq_add, add_comm 1 (e i)]
    have hprev : i - j = 1 ↔ e j = e i - 1 := by
      rw [← e.injective.eq_iff, map_sub, map_one, sub_eq_iff_eq_add, eq_sub_iff_add_eq,
        add_comm 1 (e j), eq_comm]
    have hadj : (AffineDynkinType.A (m + 1 + 1)).graph.Adj i j ↔
        e j = e i + 1 ∨ e j = e i - 1 := by
      erw [AffineDynkinType.graph_A, SimpleGraph.cycleGraph_adj, hnext, hprev, or_comm]
    have hne : (-1 : ZMod (m + 1 + 1 + 1)) ≠ 1 := by simp [ZMod.neg_one_eq_one_iff]
    have hone : (1 : ZMod (m + 1 + 1 + 1)) ≠ 0 := by
      intro h
      have hh := (ZMod.natCast_eq_zero_iff 1 _).mp (by simpa only [Nat.cast_one] using h)
      have := Nat.dvd_one.mp hh
      omega
    -- The adjacency test has a dependent decidability instance. Normalize its proposition
    -- together with the two cyclic-neighbour tests.
    change -(if i = j then (2 : ℤ)
      else @ite ℤ ((AffineDynkinType.A (m + 1 + 1)).graph.Adj i j)
        ((AffineDynkinType.A (m + 1 + 1)).instDecidableRelFinNodesAdjGraph i j) (-1) 0) =
        -2 * (if i = j then 1 else 0) + (if e j = e i + 1 then 1 else 0) +
          (if e j = e i - 1 then 1 else 0)
    by_cases hij : i = j
    · subst j
      have hn : e i ≠ e i + 1 := fun h ↦ hone (add_left_cancel (h.symm.trans (add_zero _).symm))
      have hp : e i ≠ e i - 1 := fun h ↦ hn ((eq_sub_iff_add_eq.mp h).symm)
      simp [hn, hp]
    have hsep : e i + 1 ≠ e i - 1 := fun h ↦
      hne (add_left_cancel (by simpa only [sub_eq_add_neg] using h.symm))
    by_cases hn : e j = e i + 1
    · simp [hadj, hij, hn, hsep, -AffineDynkinType.graph_A, -ZMod.finEquiv_apply]
    · by_cases hp : e j = e i - 1
      · simp [hadj, hij, hp, Ne.symm hsep, -AffineDynkinType.graph_A, -ZMod.finEquiv_apply]
      · simp [hadj, hij, hn, hp, -AffineDynkinType.graph_A, -ZMod.finEquiv_apply]

-- Node zero represents the last component, so the remaining nodes are in the order of the
-- simple roots of the finite type-A lattice.
private noncomputable def affineBasis {m : ℕ} (C : SquareZeroCycle L (m + 1)) :
    Basis (Fin (m + 1)) ℤ (L.restrict C.spanSubmodule) :=
  (C.spanBasis.map (L.restrictCarrierEquiv C.spanSubmodule)).reindex
    (((ZMod.finEquiv (m + 1)).toEquiv.trans (Equiv.subRight 1)).symm)

private theorem affineBasis_apply {m : ℕ} (C : SquareZeroCycle L (m + 1)) (i : Fin (m + 1)) :
    C.affineBasis i = L.restrictCarrierEquiv C.spanSubmodule
      ⟨C.comp (ZMod.finEquiv (m + 1) i - 1), C.comp_mem_spanSubmodule _⟩ := by
  rw [affineBasis, Basis.reindex_apply, Basis.map_apply]
  congr 1
  exact Subtype.ext (C.coe_spanBasis _)

private noncomputable def affineIsometry {m : ℕ} (C : SquareZeroCycle L (m + 1)) (hm : 1 ≤ m) :
    Isometry (L.restrict C.spanSubmodule) (-(AffineDynkinType.A m).rootLattice) :=
  Isometry.ofGramMatrixEq C.affineBasis (AffineDynkinType.A m).simpleRootBasis (by
    ext i j
    have hneg := (AffineDynkinType.A m).rootLattice.gramMatrix_neg
      (AffineDynkinType.A m).simpleRootBasis
    rw [AffineDynkinType.gramMatrix_simpleRootBasis] at hneg
    rw [gramMatrix_apply, C.affineBasis_apply, C.affineBasis_apply,
      integralForm_restrictCarrierEquiv, C.integralForm_comp]
    -- Only the pairings on the cycle basis need comparing with the Cartan entries.
    refine Eq.trans ?_ (congrFun (congrFun hneg i) j).symm
    -- The matrix is indexed by the affine nodes, definitionally `Fin (m + 1)`.
    change _ = -(AffineDynkinType.A m).cartanMatrix i j
    rw [neg_cartanMatrix_affineA_apply hm]
    have heq : ZMod.finEquiv (m + 1) i - 1 = ZMod.finEquiv (m + 1) j - 1 ↔ i = j :=
      sub_left_inj.trans (ZMod.finEquiv (m + 1)).injective.eq_iff
    have hnext (x y : ZMod (m + 1)) : y - 1 = x - 1 + 1 ↔ y = x + 1 := by
      rw [sub_add_cancel, sub_eq_iff_eq_add]
    have hprev (x y : ZMod (m + 1)) : y - 1 = x - 1 - 1 ↔ y = x - 1 := sub_left_inj
    simp only [heq, hnext, hprev])

private theorem affineIsometry_apply_basis {m : ℕ} (C : SquareZeroCycle L (m + 1))
    (hm : 1 ≤ m) (i : Fin (m + 1)) : C.affineIsometry hm (C.affineBasis i) = Pi.single i 1 :=
  (Isometry.ofGramMatrixEq_apply_basis _ _ _ i).trans
    (AffineDynkinType.coe_simpleRootBasis (t := .A m) i)

private theorem span_nullClass_eq_top_one (C : SquareZeroCycle L 1) :
    ℚ ∙ ((1 : ℚ) ⊗ₜ[ℤ] (⟨C.nullClass, C.nullClass_mem_spanSubmodule⟩ : C.spanSubmodule)) = ⊤ := by
  let b := (C.spanBasis.map (L.restrictCarrierEquiv C.spanSubmodule)).extendOfIsFullLattice ℚ
  have hb : b 0 = (1 : ℚ) ⊗ₜ[ℤ] ⟨C.nullClass, C.nullClass_mem_spanSubmodule⟩ := by
    have hsum := C.sum_spanBasis
    rw [Fintype.sum_unique] at hsum
    have hzero : C.spanBasis 0 = _ :=
      (congrArg C.spanBasis (Subsingleton.elim 0 _)).trans hsum
    simp [b, hzero]
  rw [← hb, ← b.span_eq]
  congr 1
  ext x
  simp only [Set.mem_singleton_iff, Set.mem_range]
  exact ⟨fun h ↦ ⟨0, h.symm⟩, fun ⟨i, hi⟩ ↦ by rwa [Subsingleton.elim i 0, eq_comm] at hi⟩

private theorem nullClass_tmul_mem_radical :
    (1 : ℚ) ⊗ₜ[ℤ] ⟨C.nullClass, C.nullClass_mem_spanSubmodule⟩ ∈
      (L.restrict C.spanSubmodule).radical := by
  rw [mem_radical_iff]
  let b := (C.spanBasis.map (L.restrictCarrierEquiv C.spanSubmodule)).extendOfIsFullLattice ℚ
  intro y
  rw [← b.sum_repr y, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [b, C.coe_spanBasis]

private theorem radical_restrict_spanSubmodule :
    (L.restrict C.spanSubmodule).radical =
      ℚ ∙ ((1 : ℚ) ⊗ₜ[ℤ] ⟨C.nullClass, C.nullClass_mem_spanSubmodule⟩) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  by_cases hm : m = 0
  · subst m
    rw [C.span_nullClass_eq_top_one, ← top_le_iff, ← C.span_nullClass_eq_top_one,
      Submodule.span_singleton_le_iff_mem]
    exact C.nullClass_tmul_mem_radical
  have hmpos : 1 ≤ m := by omega
  have hvalid := AffineDynkinType.valid_A.mpr hmpos
  have hsum : ∑ i, C.affineBasis i =
      L.restrictCarrierEquiv C.spanSubmodule ⟨C.nullClass, C.nullClass_mem_spanSubmodule⟩ := by
    simp only [affineBasis, Basis.reindex_apply, Equiv.symm_symm, Basis.map_apply]
    have h := (((ZMod.finEquiv (m + 1)).toEquiv.trans (Equiv.subRight 1))).sum_comp
      ((L.restrictCarrierEquiv C.spanSubmodule) ∘ C.spanBasis)
    refine h.trans ?_
    simp only [Function.comp_apply, ← map_sum, C.sum_spanBasis]
  have hnull : C.affineIsometry hmpos ((1 : ℚ) ⊗ₜ[ℤ] ⟨C.nullClass, C.nullClass_mem_spanSubmodule⟩) =
      fun _ ↦ (1 : ℚ) := by
    rw [← coe_restrictCarrierEquiv_apply, ← hsum, Submodule.coe_sum, map_sum]
    simp only [affineIsometry_apply_basis]
    ext i
    erw [Finset.sum_apply]
    exact Fintype.sum_pi_single i (fun _ ↦ (1 : ℚ))
  apply (Submodule.map_injective_of_injective (C.affineIsometry hmpos).toLinearEquiv.injective)
  rw [(C.affineIsometry hmpos).map_radical, radical_neg,
    AffineDynkinType.radical_rootLattice hvalid,
    Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap,
    Isometry.coe_toLinearEquiv, hnull]
  have hmarks :
      (fun i ↦ ((AffineDynkinType.A m).marks i : ℚ)) = fun _ ↦ 1 := by
    funext i
    simp only [AffineDynkinType.marks_A_apply, Int.cast_one]
  rw [hmarks]

/-- The null class maps to zero in `Mbar`. -/
@[simp]
theorem toCycleQuotient_nullClass :
    C.toCycleQuotient ⟨C.nullClass, C.nullClass_mem_spanSubmodule⟩ = 0 := by
  simpa only [toCycleQuotient, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    radicalQuotientMap_eq_zero_iff, coe_restrictCarrierEquiv_apply]
    using C.nullClass_tmul_mem_radical

private noncomputable def cycleQuotientIsometryNegZeroSumOne (C : SquareZeroCycle L 1) :
    Isometry C.cycleQuotientLattice (-zeroSumLattice 0) := by
  letI : Subsingleton ((ℚ ⊗[ℤ] C.spanSubmodule) ⧸ (L.restrict C.spanSubmodule).radical) :=
    Submodule.Quotient.subsingleton_iff.mpr
      (C.radical_restrict_spanSubmodule.trans C.span_nullClass_eq_top_one)
  letI : Subsingleton C.cycleQuotientLattice := inferInstance
  exact Isometry.ofGramMatrixEq (Basis.empty (ι := Fin 0) _) (zeroSumSimpleRootBasis 0)
    (Subsingleton.elim _ _)

private noncomputable def cycleQuotientIsometryNegAffineQuotient {m : ℕ}
    (C : SquareZeroCycle L (m + 1)) (hm : 1 ≤ m) :
    Isometry C.cycleQuotientLattice (-(AffineDynkinType.A m).rootLattice).radicalQuotient where
  toIsometryEquiv := (L.restrict C.spanSubmodule).radicalQuotientIsometryEquiv
    (C.affineIsometry hm).toIsometryEquiv
  map_carrier := by
    let e := C.affineIsometry hm
    ext z
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply,
      radicalQuotient_carrier, mem_radicalQuotientCarrier_iff]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e x, (e.apply_mem_carrier_iff x).2 hx,
        (radicalQuotientIsometryEquiv_mk _ _ _).symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, rfl⟩ := e.toLinearEquiv.surjective y
      exact ⟨_, ⟨x, (e.apply_mem_carrier_iff x).1 hy, rfl⟩,
        radicalQuotientIsometryEquiv_mk _ _ _⟩

private theorem cycleQuotientIsometryNegAffineQuotient_mk {m : ℕ}
    (C : SquareZeroCycle L (m + 1)) (hm : 1 ≤ m) (x : ℚ ⊗[ℤ] C.spanSubmodule) :
    C.cycleQuotientIsometryNegAffineQuotient hm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (C.affineIsometry hm x) :=
  radicalQuotientIsometryEquiv_mk _ _ _

-- Both finite type-A lattice models use the same simple-root coordinates.
private theorem neg_rootLattice_finiteTypeA (m : ℕ) :
    -(show IntegralLattice (Fin m → ℚ) from
      (AffineDynkinType.A m).finiteType.rootLattice
        (AffineDynkinType.A m).isSimplyLaced_finiteType) =
      -typeARootLattice m :=
  congrArg (fun L : IntegralLattice (Fin m → ℚ) ↦ -L)
    (DynkinType.rootLattice_A m (DynkinType.isSimplyLaced_A m))

private noncomputable def negFiniteTypeAIsometry (m : ℕ) :
    Isometry (-(AffineDynkinType.A m).finiteType.rootLattice
      (AffineDynkinType.A m).isSimplyLaced_finiteType) (-zeroSumLattice m) :=
  (Isometry.ofEq (neg_rootLattice_finiteTypeA m)).trans
    ((typeAIsometryZeroSumLattice m).smul (-1))

private theorem negFiniteTypeAIsometry_apply (m : ℕ) (x : Fin m → ℚ) :
    negFiniteTypeAIsometry m x = typeAIsometryZeroSumLattice m x := by
  -- Apply the composition in finite type-A coordinates.
  change ((Isometry.ofEq (neg_rootLattice_finiteTypeA m)).trans
    ((typeAIsometryZeroSumLattice m).smul (-1))) x = _
  rw [Isometry.trans_apply, Isometry.ofEq_apply, Isometry.smul_apply]

/-- **The radical quotient `Mbar` is isometric to the negated `A_{n-1}` root lattice.** -/
noncomputable def cycleQuotientIsometryNegZeroSum :
    Isometry C.cycleQuotientLattice (-zeroSumLattice (n - 1)) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    cases m with
    | zero => exact C.cycleQuotientIsometryNegZeroSumOne
    | succ k =>
      exact (C.cycleQuotientIsometryNegAffineQuotient (by omega)).trans
        (((AffineDynkinType.A (k + 1)).negRadicalQuotientIsometry
          (AffineDynkinType.valid_A.mpr (by omega))).trans (negFiniteTypeAIsometry (k + 1)))

/-- The cycle quotient isometry sends component `i < n - 1` to the simple root
`eᵢ - eᵢ₊₁`. -/
@[simp]
theorem cycleQuotientIsometryNegZeroSum_apply_comp (i : Fin (n - 1)) :
    C.cycleQuotientIsometryNegZeroSum
      (C.toCycleQuotient ⟨C.comp (i : ℕ), C.comp_mem_spanSubmodule _⟩ : _) =
        zeroSumSimpleRoot (n - 1) i := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    cases m with
    | zero => exact i.elim0
    | succ k =>
      have hi : C.affineBasis i.succ = L.restrictCarrierEquiv C.spanSubmodule
          ⟨C.comp (i : ℕ), C.comp_mem_spanSubmodule _⟩ := by
        rw [affineBasis_apply, ZMod.finEquiv_apply, Fin.val_succ, Nat.cast_add, Nat.cast_one,
          add_sub_cancel_right]
      rw [cycleQuotientIsometryNegZeroSum, Isometry.trans_apply]
      simp only [toCycleQuotient, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        radicalQuotientMap_apply, ← hi, cycleQuotientIsometryNegAffineQuotient_mk,
        affineIsometry_apply_basis]
      have hroot :
          AffineDynkinType.negRadicalQuotientIsometry (t := .A (k + 1))
            (AffineDynkinType.valid_A.mpr (by omega))
            (Submodule.Quotient.mk (Pi.single i.succ 1)) = typeASimpleRoot (k + 1) i := by
        rw [AffineDynkinType.negRadicalQuotientIsometry_mk]
        ext j
        have hne : (0 : Fin (k + 1 + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
        erw [AffineDynkinType.bourbakiNode_A, AffineDynkinType.affineNode_A]
        -- The remaining nodes are `Fin (k + 1)` and their affine labels are successors.
        change Fin (k + 1) at j
        change (Pi.single i.succ (1 : ℚ) : Fin (k + 1 + 1) → ℚ) j.succ -
            (Pi.single i.succ (1 : ℚ) : Fin (k + 1 + 1) → ℚ) 0 *
              ((AffineDynkinType.A (k + 1)).marks j.succ : ℚ) = typeASimpleRoot (k + 1) i j
        simp [Pi.single_apply, hne]
      erw [Isometry.trans_apply]
      exact (congrArg Subtype.val ((congrArg (negFiniteTypeAIsometry (k + 1)) hroot).trans
        (negFiniteTypeAIsometry_apply _ _))).trans (typeAIsometryZeroSumLattice_typeASimpleRoot _ _)

/-- `Mbar` is negative definite. -/
theorem isNegDef_cycleQuotientLattice : C.cycleQuotientLattice.IsNegDef :=
  C.cycleQuotientIsometryNegZeroSum.isNegDef_iff.mpr
    ((isNegDef_neg_iff _).mpr (isPosDef_zeroSumLattice (n - 1)))

/-- `Mbar` has rank `n - 1`. -/
theorem finrank_cycleQuotientLattice :
    Module.finrank ℤ C.cycleQuotientLattice = n - 1 := by
  rw [C.cycleQuotientIsometryNegZeroSum.finrank_carrier_eq, finrank_neg,
    Module.finrank_eq_card_basis (zeroSumSimpleRootBasis (n - 1)), Fintype.card_fin]

/-- `Mbar` has discriminant `n`. -/
@[simp]
theorem discriminant_cycleQuotientLattice : C.cycleQuotientLattice.discriminant = n := by
  rw [C.cycleQuotientIsometryNegZeroSum.discriminant_eq, discriminant_neg,
    discriminant_def, determinant_zeroSumLattice]
  have hn : 1 ≤ n := NeZero.one_le
  omega

/-- The kernel of `toCycleQuotient : M →ₗ[ℤ] Mbar` is the `ℤ`-span of `δ`. -/
theorem ker_toCycleQuotient :
    LinearMap.ker C.toCycleQuotient = (ℤ ∙ C.nullClass).comap C.spanSubmodule.subtype := by
  ext x
  rw [LinearMap.mem_ker]
  dsimp only [toCycleQuotient, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [radicalQuotientMap_eq_zero_iff, coe_restrictCarrierEquiv_apply,
    C.radical_restrict_spanSubmodule, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨q, hq⟩
    have hq' := congrArg (L.restrictMap C.spanSubmodule) hq
    rw [L.restrictMap_tmul, one_smul, map_smul, L.restrictMap_tmul, one_smul] at hq'
    let d : ℤ := q.den
    have hmul : d • x.val = q.num • C.nullClass := by
      apply L.carrier.injective_subtype
      simp only [Submodule.coe_subtype, Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℚ]
      have hrat : (q : ℚ) = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      conv_lhs =>
        rw [← hq', hrat, div_eq_inv_mul, mul_smul]
        dsimp only [d]
        rw [Int.cast_natCast, ← mul_smul, mul_inv_cancel₀ hd0, one_smul]
    exact C.isPrimitive_nullClass.mem_span_singleton_of_zsmul_mem
      (Int.natCast_ne_zero.mpr q.den_nz)
      (hmul.symm ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  · intro hx
    rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_span_singleton] at hx
    obtain ⟨k, hk⟩ := hx
    refine ⟨(k : ℚ), ?_⟩
    rw [Int.cast_smul_eq_zsmul ℚ, ← TensorProduct.tmul_smul]
    congr 2
    exact Subtype.ext hk

private noncomputable def cycleToSaturatedIsometry :
    C.cycleQuotientLattice.form.IsometryEquiv C.saturatedCycleQuotientLattice.form :=
  (L.restrict C.spanSubmodule).radicalQuotientIsometryEquiv
    (L.restrictIsometryEquivOfLeSaturation C.spanSubmodule_le_saturationSubmodule le_rfl)

private theorem cycleToSaturatedIsometry_apply_toCycleQuotient (x : C.spanSubmodule) :
    (C.cycleToSaturatedIsometry (C.toCycleQuotient x : _) : _) =
      (C.toSaturatedCycleQuotient
        (Submodule.inclusion C.spanSubmodule_le_saturationSubmodule x) : _) := by
  simp only [cycleToSaturatedIsometry, toCycleQuotient, toSaturatedCycleQuotient,
    LinearMap.comp_apply, radicalQuotientMap_apply, coe_restrictCarrierEquiv_apply,
    radicalQuotientIsometryEquiv_mk, LinearEquiv.coe_toLinearMap]
  exact congrArg Submodule.Quotient.mk
    (L.restrictIsometryEquivOfLeSaturation_tmul C.spanSubmodule_le_saturationSubmodule le_rfl 1 x)

/-- The kernel of `toSaturatedCycleQuotient : M^sat →ₗ[ℤ] Mbar^sat` is the `ℤ`-span of `δ`. -/
theorem ker_toSaturatedCycleQuotient :
    LinearMap.ker C.toSaturatedCycleQuotient =
      (ℤ ∙ C.nullClass).comap C.saturationSubmodule.subtype := by
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk, hkx⟩ := (C.mem_saturationSubmodule_iff x.val).mp x.property
    have hkx' : C.toCycleQuotient ⟨k • x.val, hkx⟩ = 0 := by
      have h0 : (C.toSaturatedCycleQuotient (k • x) : _) = 0 := by
        simp [LinearMap.mem_ker.mp hx]
      have heq : (C.cycleToSaturatedIsometry
          (C.toCycleQuotient ⟨k • x.val, hkx⟩ : _) : _) =
          (C.toSaturatedCycleQuotient (k • x) : _) :=
        C.cycleToSaturatedIsometry_apply_toCycleQuotient ⟨k • x.val, hkx⟩
      rw [h0] at heq
      exact Subtype.ext (C.cycleToSaturatedIsometry.injective (by simpa using heq))
    exact C.isPrimitive_nullClass.mem_span_singleton_of_zsmul_mem hk
      (C.ker_toCycleQuotient.le (LinearMap.mem_ker.mpr hkx'))
  · intro hx
    rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_span_singleton] at hx
    obtain ⟨m, hm⟩ := hx
    have h1 := congrArg (fun z : C.cycleQuotientLattice ↦
      C.cycleToSaturatedIsometry (z : _)) C.toCycleQuotient_nullClass
    simp only [cycleToSaturatedIsometry_apply_toCycleQuotient, ZeroMemClass.coe_zero,
      map_zero] at h1
    have hnull : C.toSaturatedCycleQuotient
        ⟨C.nullClass, C.spanSubmodule_le_saturationSubmodule C.nullClass_mem_spanSubmodule⟩ = 0 :=
      Subtype.ext h1
    have hx' : x = m •
        ⟨C.nullClass, C.spanSubmodule_le_saturationSubmodule C.nullClass_mem_spanSubmodule⟩ :=
      Subtype.ext hm.symm
    rw [LinearMap.mem_ker, hx', map_zsmul, hnull, smul_zero]

private theorem map_spanSubmodule_toSaturatedCycleQuotient :
    (C.spanSubmodule.submoduleOf C.saturationSubmodule).map C.toSaturatedCycleQuotient =
      ((C.cycleQuotientLattice.transport C.cycleToSaturatedIsometry.toLinearEquiv).carrier
        ).submoduleOf C.saturatedCycleQuotientLattice.carrier := by
  ext ⟨z, hz⟩
  simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap,
    Submodule.coe_subtype, transport_carrier]
  constructor
  · rintro ⟨⟨x, hx⟩, hxs, hxz⟩
    refine ⟨(C.toCycleQuotient ⟨x, hxs⟩ : _), Subtype.property _, ?_⟩
    rw [LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply,
      LinearMap.BilinForm.IsometryEquiv.coe_toLinearEquiv,
      C.cycleToSaturatedIsometry_apply_toCycleQuotient ⟨x, hxs⟩]
    exact congrArg Subtype.val hxz
  · rintro ⟨y, hy, hyz⟩
    obtain ⟨⟨x, hxs⟩, hx⟩ := C.toCycleQuotient_surjective ⟨y, hy⟩
    have hx' : (C.toCycleQuotient ⟨x, hxs⟩ : _) = y := congrArg Subtype.val hx
    refine ⟨⟨x, C.spanSubmodule_le_saturationSubmodule hxs⟩, hxs, Subtype.ext ?_⟩
    dsimp only
    rw [← hyz, ← hx', LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply]
    exact (C.cycleToSaturatedIsometry_apply_toCycleQuotient ⟨x, hxs⟩).symm

private theorem relIndex_cycleQuotient_eq_saturationIndex :
    AddSubgroup.relIndex
        (C.cycleQuotientLattice.transport
          C.cycleToSaturatedIsometry.toLinearEquiv).carrier.toAddSubgroup
        C.saturatedCycleQuotientLattice.carrier.toAddSubgroup = C.saturationIndex := by
  have hkerle : LinearMap.ker C.toSaturatedCycleQuotient ≤
      C.spanSubmodule.submoduleOf C.saturationSubmodule := by
    intro ⟨x, hx⟩ hker
    have hmem := C.ker_toSaturatedCycleQuotient.le hker
    rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_span_singleton] at hmem
    obtain ⟨m, hm⟩ := hmem
    rw [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype, ← hm]
    exact Submodule.smul_mem _ m C.nullClass_mem_spanSubmodule
  rw [C.saturationIndex_eq_relIndex, AddSubgroup.relIndex, AddSubgroup.relIndex,
    ← Submodule.toAddSubgroup_submoduleOf, ← Submodule.toAddSubgroup_submoduleOf,
    ← C.map_spanSubmodule_toSaturatedCycleQuotient, Submodule.map_toAddSubgroup]
  exact AddSubgroup.index_map_eq _ (f := C.toSaturatedCycleQuotient.toAddMonoidHom)
    C.toSaturatedCycleQuotient_surjective (by
      rw [← LinearMap.ker_toAddSubgroup]
      exact hkerle)

/-- **Product formula for the discriminant of `Mbar^sat`:** `disc(Mbar^sat) * s^2 = n`. -/
theorem discriminant_saturatedCycleQuotientLattice_mul_saturationIndex_sq :
    C.saturatedCycleQuotientLattice.discriminant * C.saturationIndex ^ 2 = n := by
  let M_sat := C.saturatedCycleQuotientLattice
  let M_in := C.cycleQuotientLattice.transport C.cycleToSaturatedIsometry.toLinearEquiv
  have hform : M_in.form = M_sat.form := LinearMap.ext₂ fun x y ↦ by
    dsimp only [M_in, M_sat]
    rw [transport_form, LinearMap.BilinForm.comp_apply, LinearEquiv.coe_toLinearMap]
    exact C.cycleToSaturatedIsometry.symm.map_app y x
  have hle : M_in.carrier ≤ M_sat.carrier := by
    dsimp only [M_in, M_sat]
    rw [transport_carrier]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx⟩ := C.toCycleQuotient_surjective ⟨y, hy⟩
    have hx' : (C.toCycleQuotient x : _) = y := congrArg Subtype.val hx
    rw [← hx']
    rw [LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply,
      LinearMap.BilinForm.IsometryEquiv.coe_toLinearEquiv,
      cycleToSaturatedIsometry_apply_toCycleQuotient]
    exact
      (C.toSaturatedCycleQuotient
        (Submodule.inclusion C.spanSubmodule_le_saturationSubmodule x)).property
  have hdisc := M_in.discriminant_eq_mul_relIndex_sq M_sat hform hle
  rw [C.relIndex_cycleQuotient_eq_saturationIndex,
    ← (C.cycleQuotientLattice.transportIsometry
      C.cycleToSaturatedIsometry.toLinearEquiv).discriminant_eq,
    C.discriminant_cycleQuotientLattice] at hdisc
  exact hdisc.symm

/-- **`s ^ 2` divides `n`.** -/
theorem saturationIndex_sq_dvd : C.saturationIndex ^ 2 ∣ n :=
  ⟨C.saturatedCycleQuotientLattice.discriminant, by
    rw [mul_comm, C.discriminant_saturatedCycleQuotientLattice_mul_saturationIndex_sq]⟩

/-- `s` divides `n`. -/
theorem saturationIndex_dvd : C.saturationIndex ∣ n :=
  dvd_trans (dvd_pow_self _ (by norm_num)) C.saturationIndex_sq_dvd

/-- `0 < s`. -/
theorem saturationIndex_pos : 0 < C.saturationIndex :=
  Nat.pos_of_dvd_of_pos C.saturationIndex_dvd (NeZero.pos n)

end CycleQuotient

end SquareZeroCycle

end TauCeti.IntegralLattice
