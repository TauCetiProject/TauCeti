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
import TauCeti.LinearAlgebra.Quotient.Basic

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
* `TauCeti.IntegralLattice.SquareZeroCycle.discriminant_saturatedCycleQuotient_mul_sq`:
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
@[expose] noncomputable def ofForallIsUnit (D : ZMod n → L)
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
  rfl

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
theorem form_linearCombination_self (x : ZMod n → ℚ) :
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
theorem integralForm_linearCombination_self (x : ZMod n → ℤ) :
    L.integralForm (∑ i, x i • C.comp i) (∑ i, x i • C.comp i) =
      -∑ k : ZMod n, (x k - x (k - 1)) ^ 2 := by
  apply Int.cast_injective (α := ℚ)
  rw [L.integralForm_cast]
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℚ,
    Int.cast_neg, Int.cast_sum, Int.cast_pow, Int.cast_sub] using
    C.form_linearCombination_self (fun i ↦ (x i : ℚ))

/-- **The cycle classes are `ℤ`-linearly independent.** -/
theorem linearIndependent : LinearIndependent ℤ C.comp := by
  rw [Fintype.linearIndependent_iff]
  intro x hx
  have hzero : ∑ k : ZMod n, (x k - x (k - 1)) ^ 2 = 0 := by
    have h := congrArg (fun v ↦ L.integralForm v v) hx
    rw [C.integralForm_linearCombination_self] at h
    simp only [map_zero] at h
    exact neg_eq_zero.mp h
  have hdiff : ∀ k : ZMod n, x k = x (k - 1) := fun k ↦ by
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hzero k
      (Finset.mem_univ k)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hnat : ∀ m : ℕ, x (m : ZMod n) = x 0 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hsub : ((m + 1 : ℕ) : ZMod n) - 1 = (m : ZMod n) := by push_cast; ring
      exact (hdiff (m + 1 : ℕ)).trans (hsub ▸ ih)
  have hconst : ∀ i : ZMod n, x i = x 0 := fun i ↦ by
    simpa [ZMod.natCast_zmod_val] using hnat i.val
  have hsmul : x 0 • C.nullClass = 0 := by
    rw [nullClass_def, Finset.smul_sum]
    simpa [hconst] using hx
  have hx0 : x 0 = 0 := C.isPrimitive_nullClass.zsmul_left_injective (by simpa using hsmul)
  intro i
  rw [hconst i, hx0]

/-- The cycle sublattice `M = span ℤ (range D)` inside `L`. -/
def spanSubmodule : Submodule ℤ L :=
  Submodule.span ℤ (Set.range C.comp)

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

/-- A vector lies in `δ^⊥` iff it pairs to zero with `δ`. -/
@[simp]
theorem mem_nullOrthogonal_iff (x : L) :
    x ∈ C.nullOrthogonal ↔ L.integralForm x C.nullClass = 0 := by
  rw [nullOrthogonal, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h
    exact (L.isSymm_integralForm.eq _ _).trans (h C.nullClass (Submodule.mem_span_singleton_self _))
  · intro h y hy
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, L.isSymm_integralForm.eq, h, mul_zero]

/-- A vector lies in `K = M^⊥` iff it pairs to zero with every cycle component `D_i`. -/
@[simp]
theorem mem_cycleOrthogonal_iff (x : L) :
    x ∈ C.cycleOrthogonal ↔ ∀ i : ZMod n, L.integralForm (C.comp i) x = 0 := by
  rw [cycleOrthogonal, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h i
    exact h (C.comp i) (Submodule.subset_span (Set.mem_range_self i))
  · intro h y hy
    induction hy using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨i, rfl⟩ := hmem
      exact h i
    | zero => simp
    | add _ _ _ _ hu hv => simp [hu, hv]
    | smul c _ _ hu => simp [hu]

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
  Submodule.span_le.mpr <| by rintro _ ⟨i, rfl⟩; exact C.comp_mem_nullOrthogonal i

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
theorem cycleOrthogonal_le_nullOrthogonal : C.cycleOrthogonal ≤ C.nullOrthogonal := by
  intro x hx
  rw [C.mem_nullOrthogonal_iff, nullClass_def, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦
    (L.isSymm_integralForm.eq _ _).trans ((C.mem_cycleOrthogonal_iff x).mp hx i)

/-- The null class lies in `K = M^⊥`. -/
theorem nullClass_mem_cycleOrthogonal : C.nullClass ∈ C.cycleOrthogonal :=
  (C.mem_cycleOrthogonal_iff _).mpr C.integralForm_comp_nullClass

/-- The saturation index `s` equals `[M^sat : M]`. -/
theorem saturationIndex_eq_relIndex :
    C.saturationIndex =
      C.spanSubmodule.toAddSubgroup.relIndex C.saturationSubmodule.toAddSubgroup := by
  rw [saturationIndex, AddSubgroup.relIndex, AddSubgroup.index_eq_card]
  have hcard :
      Nat.card (↥C.saturationSubmodule ⧸ C.spanSubmodule.submoduleOf C.saturationSubmodule) =
      Nat.card (C.saturationSubmodule.toAddSubgroup ⧸
        C.spanSubmodule.toAddSubgroup.addSubgroupOf C.saturationSubmodule.toAddSubgroup) :=
    Nat.card_congr (AddSubgroup.quotientEquivOfEq
      (Submodule.toAddSubgroup_submoduleOf C.spanSubmodule C.saturationSubmodule).symm)
  rw [← hcard]
  let f : C.saturationSubmodule →ₗ[ℤ] L ⧸ C.spanSubmodule :=
    C.spanSubmodule.mkQ.domRestrict C.saturationSubmodule
  have hker : LinearMap.ker f = C.spanSubmodule.submoduleOf C.saturationSubmodule := by
    ext ⟨x, hx⟩
    simp [f, Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf]
  have hrange : LinearMap.range f = Submodule.torsion ℤ (L ⧸ C.spanSubmodule) := by
    ext y
    rw [LinearMap.mem_range, Submodule.mem_torsion_iff]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨k, hk, hkx⟩ := (C.mem_saturationSubmodule_iff x).mp hx
      refine ⟨⟨k, mem_nonZeroDivisors_of_ne_zero hk⟩, ?_⟩
      dsimp only [f, LinearMap.domRestrict_apply, Submodule.mkQ_apply]
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact hkx
    · rintro ⟨⟨k, hk⟩, hky⟩
      obtain ⟨x, rfl⟩ := C.spanSubmodule.mkQ_surjective y
      rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hky
      have hx : x ∈ C.saturationSubmodule :=
        (C.mem_saturationSubmodule_iff x).mpr ⟨k, mem_nonZeroDivisors_iff_ne_zero.mp hk, hky⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  exact Nat.card_congr ((Submodule.quotEquivOfEq _ _ hker).symm.trans
    (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))).toEquiv.symm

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
  (Basis.span C.linearIndependent).map
    (LinearEquiv.ofEq _ _ (by simp [spanSubmodule]))

@[simp]
private theorem spanBasis_apply (i : ZMod n) :
    (C.spanBasis i : L) = C.comp i := by
  simp [spanBasis, Basis.span_apply]; rfl

private noncomputable def restrictSpanRationalBasis :
    Basis (ZMod n) ℚ (ℚ ⊗[ℤ] C.spanSubmodule) :=
  (C.spanBasis.map (L.restrictCarrierEquiv C.spanSubmodule)).extendOfIsFullLattice ℚ

@[simp]
private theorem restrictSpanRationalBasis_apply (i : ZMod n) :
    C.restrictSpanRationalBasis i =
      (1 : ℚ) ⊗ₜ[ℤ] ⟨C.comp i, C.comp_mem_spanSubmodule i⟩ := by
  simp [restrictSpanRationalBasis, spanBasis, Basis.span_apply]
  rfl

private theorem form_restrict_spanSubmodule_repr (x : ℚ ⊗[ℤ] C.spanSubmodule) :
    (L.restrict C.spanSubmodule).form x x =
      -∑ k : ZMod n, (C.restrictSpanRationalBasis.repr x k -
        C.restrictSpanRationalBasis.repr x (k - 1)) ^ 2 := by
  let c := C.restrictSpanRationalBasis.repr x
  have hx : x = ∑ i : ZMod n, c i • C.restrictSpanRationalBasis i :=
    (C.restrictSpanRationalBasis.sum_repr x).symm
  have h1 : (L.restrict C.spanSubmodule).form x x =
      L.form (∑ i : ZMod n, c i • (C.comp i : V)) (∑ i : ZMod n, c i • (C.comp i : V)) := by
    rw [← L.form_restrictMap]
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, restrictSpanRationalBasis_apply, L.restrictMap_tmul, one_smul]
  rw [h1, C.form_linearCombination_self]

/-- The radical of `L.restrict C.spanSubmodule` is spanned over `ℚ` by `1 ⊗ₜ δ`. -/
private theorem radical_restrict_spanSubmodule :
    (L.restrict C.spanSubmodule).radical =
      ℚ ∙ ((1 : ℚ) ⊗ₜ[ℤ] ⟨C.nullClass, C.nullClass_mem_spanSubmodule⟩) := by
  apply le_antisymm
  · intro x hx
    let c := C.restrictSpanRationalBasis.repr x
    have hform0 : ∑ k : ZMod n, (c k - c (k - 1)) ^ 2 = 0 := by
      have h := (mem_radical_iff _ _).mp hx x
      rwa [C.form_restrict_spanSubmodule_repr, neg_eq_zero] at h
    have hdiff : ∀ k : ZMod n, c k = c (k - 1) := fun k ↦ by
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hform0 k
        (Finset.mem_univ k)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hnat : ∀ m : ℕ, c (m : ZMod n) = c 0 := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hsub : ((m + 1 : ℕ) : ZMod n) - 1 = (m : ZMod n) := by push_cast; ring
        exact (hdiff (m + 1 : ℕ)).trans (hsub ▸ ih)
    have hconst : ∀ i : ZMod n, c i = c 0 := fun i ↦ by
      simpa [ZMod.natCast_zmod_val] using hnat i.val
    refine Submodule.mem_span_singleton.mpr ⟨c 0, ?_⟩
    conv_rhs => rw [← C.restrictSpanRationalBasis.sum_repr x]
    simp_rw [show ∀ i, C.restrictSpanRationalBasis.repr x i = c 0 from hconst,
      ← Finset.smul_sum, restrictSpanRationalBasis_apply, ← TensorProduct.tmul_sum]
    congr 2; ext1; simp [nullClass_def]
  · rw [Submodule.span_singleton_le_iff_mem, mem_radical_iff]
    intro y
    refine (C.restrictSpanRationalBasis.sum_repr y).symm ▸ ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, restrictSpanRationalBasis_apply, ← L.form_restrictMap, L.restrictMap_tmul,
      L.restrictMap_tmul, one_smul, one_smul, ← L.integralForm_cast,
      C.integralForm_nullClass_comp, Int.cast_zero, smul_zero]

/-- The null class maps to zero in `Mbar`. -/
@[simp]
theorem toCycleQuotient_nullClass :
    C.toCycleQuotient ⟨C.nullClass, C.nullClass_mem_spanSubmodule⟩ = 0 := by
  dsimp only [toCycleQuotient, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [radicalQuotientMap_eq_zero_iff, coe_restrictCarrierEquiv_apply,
    C.radical_restrict_spanSubmodule]
  exact Submodule.mem_span_singleton_self _

private theorem linearIndependent_fin_sub_one {c : Fin (n - 1) → ℤ}
    (h0 : ∑ i : Fin (n - 1), c i • C.comp (i : ℕ) = 0) : ∀ i, c i = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  have hlin := (Fintype.linearIndependent_iff.mp C.linearIndependent)
    (fun j : ZMod (m + 1) ↦ if hj : j.val < m then c ⟨j.val, hj⟩ else 0)
  have hsum0 : ∑ j : ZMod (m + 1),
      (if hj : j.val < m then c ⟨j.val, hj⟩ else 0) • C.comp j = 0 := by
    have hsum_eq : (∑ j : ZMod (m + 1),
        (if hj : j.val < m then c ⟨j.val, hj⟩ else 0) • C.comp j) =
        ∑ k : Fin (m + 1),
          (if hj : ((ZMod.finEquiv (m + 1) k : ZMod (m + 1))).val < m then
            c ⟨((ZMod.finEquiv (m + 1) k : ZMod (m + 1))).val, hj⟩ else 0) •
            C.comp (ZMod.finEquiv (m + 1) k) :=
      (Fintype.sum_equiv (ZMod.finEquiv (m + 1)).toEquiv _ _ fun _ ↦ rfl).symm
    rw [hsum_eq, Fin.sum_univ_castSucc]
    have hlast : ((ZMod.finEquiv (m + 1)) (Fin.last m)).val < m ↔ False := by
      have hv : ((ZMod.finEquiv (m + 1)) (Fin.last m)).val = m := rfl
      simp [hv]
    simp only [hlast, ↓reduceDIte, zero_smul, add_zero]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h0
    have hiv : ((ZMod.finEquiv (m + 1)) i.castSucc).val = i.val := rfl
    have hic : (ZMod.finEquiv (m + 1)) i.castSucc = ((i : ℕ) : ZMod (m + 1)) := by
      apply ZMod.val_injective (m + 1)
      simpa [hiv] using (ZMod.val_natCast_of_lt (by omega : (i : ℕ) < m + 1)).symm
    rw [hic, show (((i : ℕ) : ZMod (m + 1))).val = i.val from ZMod.val_natCast_of_lt (by omega)]
    simp only [i.isLt, ↓reduceDIte, Fin.eta]
  intro i
  have hci := hlin hsum0 ((i : ℕ) : ZMod (m + 1))
  simpa [ZMod.val_natCast_of_lt (by omega : i.val < m + 1), i.isLt] using hci

private theorem linearIndependent_toCycleQuotient_fin :
    LinearIndependent ℤ (fun i : Fin (n - 1) ↦
      C.toCycleQuotient ⟨C.comp (i : ℕ), C.comp_mem_spanSubmodule _⟩) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hrad : (1 : ℚ) ⊗ₜ[ℤ] (∑ i : Fin (n - 1),
      c i • (⟨C.comp (i : ℕ), C.comp_mem_spanSubmodule _⟩ : C.spanSubmodule)) ∈
      (L.restrict C.spanSubmodule).radical := by
    have h0 : (L.restrict C.spanSubmodule).radicalQuotientMap
        ((L.restrictCarrierEquiv C.spanSubmodule) (∑ i : Fin (n - 1),
          c i • ⟨C.comp (i : ℕ), C.comp_mem_spanSubmodule _⟩)) = 0 := by
      simpa only [map_sum, map_smul, toCycleQuotient, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap] using hc
    rwa [radicalQuotientMap_eq_zero_iff, coe_restrictCarrierEquiv_apply] at h0
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp (C.radical_restrict_spanSubmodule.le hrad)
  have hsum : ((1 : ℚ) ⊗ₜ[ℤ] (⟨C.nullClass, C.nullClass_mem_spanSubmodule⟩ :
      C.spanSubmodule)) = ∑ j : ZMod n, C.restrictSpanRationalBasis j := by
    simp_rw [restrictSpanRationalBasis_apply, ← TensorProduct.tmul_sum]
    congr 1; ext1; simp [nullClass_def]
  have hlhs : C.restrictSpanRationalBasis.coord ((n - 1 : ℕ) : ZMod n)
      (q • (1 : ℚ) ⊗ₜ[ℤ] ⟨C.nullClass, C.nullClass_mem_spanSubmodule⟩) = q := by
    rw [map_smul, hsum, map_sum]
    simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, smul_eq_mul, mul_one]
  have hrhs : C.restrictSpanRationalBasis.coord ((n - 1 : ℕ) : ZMod n)
      ((1 : ℚ) ⊗ₜ[ℤ] ∑ i : Fin (n - 1),
        c i • (⟨C.comp (i : ℕ), C.comp_mem_spanSubmodule _⟩ : C.spanSubmodule)) = 0 := by
    simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ,
      ← C.restrictSpanRationalBasis_apply, map_sum, map_smul, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hn : (n - 1) + 1 = n := Nat.sub_add_cancel (NeZero.one_le (n := n))
    have hne : ((i : ℕ) : ZMod n) ≠ ((n - 1 : ℕ) : ZMod n) := fun heq ↦ by
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
    simp [hne]
  have hq0 : q = 0 := hlhs ▸ hrhs ▸
    congrArg (C.restrictSpanRationalBasis.coord ((n - 1 : ℕ) : ZMod n)) hq
  rw [hq0, zero_smul] at hq
  have h1 := congrArg (L.restrictMap C.spanSubmodule) hq.symm
  rw [map_zero, TensorProduct.tmul_sum, map_sum] at h1
  simp only [TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ, map_smul,
    L.restrictMap_tmul, one_smul] at h1
  exact C.linearIndependent_fin_sub_one
    (L.carrier.injective_subtype (by simpa [← Int.cast_smul_eq_zsmul ℚ] using h1))

private theorem span_toCycleQuotient_fin_eq_top :
    Submodule.span ℤ (Set.range fun i : Fin (n - 1) ↦
      C.toCycleQuotient ⟨C.comp (i : ℕ), C.comp_mem_spanSubmodule _⟩) = ⊤ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := C.toCycleQuotient_surjective y
  let c₀ : ℤ := C.spanBasis.repr x (m : ZMod (m + 1))
  have hdiff : C.toCycleQuotient x =
      C.toCycleQuotient (x - c₀ • ⟨C.nullClass, C.nullClass_mem_spanSubmodule⟩) := by
    rw [map_sub, map_smul, C.toCycleQuotient_nullClass, smul_zero, sub_zero]
  rw [hdiff, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun i ↦ C.spanBasis.repr x (i : ℕ) - c₀, ?_⟩
  have hnull : (⟨C.nullClass, C.nullClass_mem_spanSubmodule⟩ : C.spanSubmodule) =
      ∑ j : ZMod (m + 1), C.spanBasis j := Subtype.ext (by simp [nullClass_def])
  have hxsum : x - c₀ • ⟨C.nullClass, C.nullClass_mem_spanSubmodule⟩ =
      ∑ j : ZMod (m + 1), (C.spanBasis.repr x j - c₀) • C.spanBasis j := by
    conv_lhs => rw [← C.spanBasis.sum_repr x, hnull, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
  have hfin : ∑ j : ZMod (m + 1), (C.spanBasis.repr x j - c₀) • C.spanBasis j =
      ∑ i : Fin (m + 1 - 1), (C.spanBasis.repr x (i : ℕ) - c₀) •
        ⟨C.comp (i : ℕ), C.comp_mem_spanSubmodule _⟩ := by
    have hsum_eq : (∑ j : ZMod (m + 1), (C.spanBasis.repr x j - c₀) • C.spanBasis j) =
        ∑ k : Fin (m + 1),
          (C.spanBasis.repr x (ZMod.finEquiv (m + 1) k) - c₀) •
            C.spanBasis (ZMod.finEquiv (m + 1) k) :=
      (Fintype.sum_equiv (ZMod.finEquiv (m + 1)).toEquiv _ _ fun _ ↦ rfl).symm
    rw [hsum_eq, Fin.sum_univ_castSucc]
    have hlast : (ZMod.finEquiv (m + 1)) (Fin.last m) = (m : ZMod (m + 1)) := by
      apply ZMod.val_injective (m + 1)
      have hv : ((ZMod.finEquiv (m + 1)) (Fin.last m)).val = m := rfl
      rw [hv, ZMod.val_natCast_of_lt (by omega)]
    rw [hlast, sub_self, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (ZMod.finEquiv (m + 1)) i.castSucc = ((i : ℕ) : ZMod (m + 1)) := by
      apply ZMod.val_injective (m + 1)
      have hv : ((ZMod.finEquiv (m + 1)) i.castSucc).val = i.val := rfl
      rw [hv, ZMod.val_natCast_of_lt (by omega)]
    rw [hi]
    congr 1
    exact Subtype.ext (by simp)
  rw [hxsum, hfin, map_sum]
  simp_rw [map_smul]

/-- The basis of `Mbar` given by the images of `D_0, …, D_{n-2}`. -/
private noncomputable def cycleQuotientBasis :
    Basis (Fin (n - 1)) ℤ C.cycleQuotientLattice :=
  Basis.mk C.linearIndependent_toCycleQuotient_fin C.span_toCycleQuotient_fin_eq_top.ge

@[simp]
private theorem gramMatrix_cycleQuotientBasis :
    C.cycleQuotientLattice.gramMatrix C.cycleQuotientBasis = -CartanMatrix.A (n - 1) := by
  ext i j
  have hb : ∀ k : Fin (n - 1), C.cycleQuotientBasis k =
      C.toCycleQuotient ⟨C.comp (k : ℕ), C.comp_mem_spanSubmodule _⟩ :=
    fun k ↦ by simp [cycleQuotientBasis]
  rw [gramMatrix_apply, hb i, hb j, C.integralForm_toCycleQuotient, C.integralForm_comp,
    Matrix.neg_apply, CartanMatrix.A, Matrix.of_apply]
  have hn : 0 < n := NeZero.pos n
  have hij : ((i : ℕ) : ZMod n) = ((j : ℕ) : ZMod n) ↔ i = j := by
    rw [Fin.ext_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  have hsucc : ((j : ℕ) : ZMod n) = ((i : ℕ) : ZMod n) + 1 ↔ i.val + 1 = j.val := by
    have hi1 : ((i : ℕ) : ZMod n) + 1 = ((i.val + 1 : ℕ) : ZMod n) := by push_cast; rfl
    rw [hi1]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact hv.symm
  have hpred : ((j : ℕ) : ZMod n) = ((i : ℕ) : ZMod n) - 1 ↔ j.val + 1 = i.val := by
    have hj1 : ((j : ℕ) : ZMod n) + 1 = ((j.val + 1 : ℕ) : ZMod n) := by push_cast; rfl
    rw [eq_sub_iff_add_eq, hj1]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact hv
  simp only [hij, hsucc, hpred]
  split_ifs <;> omega

/-- **The radical quotient `Mbar` is isometric to the negated `A_{n-1}` root lattice.** -/
noncomputable def cycleQuotientIsometryNegZeroSum :
    Isometry C.cycleQuotientLattice (-zeroSumLattice (n - 1)) :=
  Isometry.ofGramMatrixEq C.cycleQuotientBasis
    ((zeroSumSimpleRootBasis (n - 1)).map (LinearEquiv.ofEq _ _ (neg_carrier _).symm))
    (by
      ext i j
      rw [gramMatrix_cycleQuotientBasis]
      have hneg := (zeroSumLattice (n - 1)).gramMatrix_neg (zeroSumSimpleRootBasis (n - 1))
      rw [gramMatrix_zeroSumSimpleRootBasis] at hneg
      rw [← hneg]
      simp only [gramMatrix_apply, Basis.map_apply, integralForm_neg_apply]
      rfl)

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

/-- `Mbar` is nondegenerate. -/
theorem nondegenerate_cycleQuotientLattice : C.cycleQuotientLattice.form.Nondegenerate := by
  rw [radicalQuotient_form]
  exact (L.restrict C.spanSubmodule).nondegenerate_radicalQuotientForm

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
    obtain ⟨f, hf⟩ := isPrimitive_def.mp C.isPrimitive_nullClass
    have hfx : d • x.val = d • (f x.val • C.nullClass) := by
      have hkf : q.num = d * f x.val := by simpa [hf] using (congrArg f hmul).symm
      rw [hmul, hkf, mul_smul]
    have hxmem : x.val = f x.val • C.nullClass :=
      smul_right_injective L (Int.natCast_ne_zero.mpr q.den_nz) hfx
    rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_span_singleton]
    exact ⟨f x.val, hxmem.symm⟩
  · intro hx
    rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_span_singleton] at hx
    obtain ⟨k, hk⟩ := hx
    refine ⟨(k : ℚ), ?_⟩
    rw [Int.cast_smul_eq_zsmul ℚ, ← TensorProduct.tmul_smul]
    congr 2
    exact Subtype.ext hk

private noncomputable def spanSaturationRationalEquiv :
    (ℚ ⊗[ℤ] C.spanSubmodule) ≃ₗ[ℚ] (ℚ ⊗[ℤ] C.saturationSubmodule) :=
  LinearEquiv.ofBijective
    ((Submodule.inclusion C.spanSubmodule_le_saturationSubmodule).baseChange ℚ)
    ⟨fun x y hxy ↦ by
      apply L.restrictMap_injective C.spanSubmodule
      have hcomm : ∀ z : ℚ ⊗[ℤ] C.spanSubmodule, L.restrictMap C.saturationSubmodule
          ((Submodule.inclusion C.spanSubmodule_le_saturationSubmodule).baseChange ℚ z) =
          L.restrictMap C.spanSubmodule z := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul q s => simp
        | add a b ha hb => simp [ha, hb]
      rw [← hcomm x, ← hcomm y, hxy],
     fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul q s =>
        obtain ⟨k, hk, hkx⟩ := (C.mem_saturationSubmodule_iff s.val).mp s.property
        have hinc : Submodule.inclusion C.spanSubmodule_le_saturationSubmodule ⟨k • s.val, hkx⟩ =
            k • s := Subtype.ext rfl
        refine ⟨(q / k) ⊗ₜ[ℤ] ⟨k • s.val, hkx⟩, ?_⟩
        rw [LinearMap.baseChange_tmul, hinc, TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ,
          TensorProduct.smul_tmul', smul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hk)]
      | add a b ha hb =>
        obtain ⟨x, rfl⟩ := ha
        obtain ⟨y, rfl⟩ := hb
        exact ⟨x + y, map_add _ x y⟩⟩

@[simp]
private theorem spanSaturationRationalEquiv_apply (x : ℚ ⊗[ℤ] C.spanSubmodule) :
    C.spanSaturationRationalEquiv x =
      (Submodule.inclusion C.spanSubmodule_le_saturationSubmodule).baseChange ℚ x :=
  (rfl)

private theorem form_spanSaturationRationalEquiv (x y : ℚ ⊗[ℤ] C.spanSubmodule) :
    (L.restrict C.saturationSubmodule).form (C.spanSaturationRationalEquiv x)
      (C.spanSaturationRationalEquiv y) = (L.restrict C.spanSubmodule).form x y := by
  rw [← L.form_restrictMap, ← L.form_restrictMap]
  have hcomm : ∀ z : ℚ ⊗[ℤ] C.spanSubmodule,
      L.restrictMap C.saturationSubmodule (C.spanSaturationRationalEquiv z) =
        L.restrictMap C.spanSubmodule z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul q s => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  rw [hcomm x, hcomm y]

private noncomputable def cycleToSaturatedAmbientEquiv :
    ((ℚ ⊗[ℤ] C.spanSubmodule) ⧸ (L.restrict C.spanSubmodule).radical) ≃ₗ[ℚ]
      ((ℚ ⊗[ℤ] C.saturationSubmodule) ⧸ (L.restrict C.saturationSubmodule).radical) := by
  have hrad : (L.restrict C.spanSubmodule).radical =
      (L.restrict C.saturationSubmodule).radical.comap
        C.spanSaturationRationalEquiv.toLinearMap := by
    ext x
    simp only [mem_radical_iff, Submodule.mem_comap, LinearEquiv.coe_toLinearMap]
    constructor
    · intro hx y
      obtain ⟨y', rfl⟩ := C.spanSaturationRationalEquiv.surjective y
      rw [C.form_spanSaturationRationalEquiv, hx y']
    · intro hx y
      rw [← C.form_spanSaturationRationalEquiv, hx (C.spanSaturationRationalEquiv y)]
  exact (Submodule.quotEquivOfEq _ _ hrad).trans
    (C.spanSaturationRationalEquiv.toLinearMap.quotientComapEquivOfSupEqTop _
      (by rw [LinearMap.range_eq_top.mpr C.spanSaturationRationalEquiv.surjective, top_sup_eq]))

private theorem cycleToSaturatedAmbientEquiv_apply_toCycleQuotient (x : C.spanSubmodule) :
    (C.cycleToSaturatedAmbientEquiv (C.toCycleQuotient x : _) : _) =
      (C.toSaturatedCycleQuotient
        (Submodule.inclusion C.spanSubmodule_le_saturationSubmodule x) : _) := by
  simp only [cycleToSaturatedAmbientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotientComapEquivOfSupEqTop_mk, LinearEquiv.coe_toLinearMap,
    spanSaturationRationalEquiv_apply, toCycleQuotient, toSaturatedCycleQuotient,
    LinearMap.comp_apply, radicalQuotientMap_apply, coe_restrictCarrierEquiv_apply,
    LinearMap.baseChange_tmul]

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
      have heq : (C.cycleToSaturatedAmbientEquiv
          (C.toCycleQuotient ⟨k • x.val, hkx⟩ : _) : _) =
          (C.toSaturatedCycleQuotient (k • x) : _) :=
        C.cycleToSaturatedAmbientEquiv_apply_toCycleQuotient ⟨k • x.val, hkx⟩
      rw [h0] at heq
      exact Subtype.ext (C.cycleToSaturatedAmbientEquiv.injective (by simpa using heq))
    have hmem := C.ker_toCycleQuotient.le (LinearMap.mem_ker.mpr hkx')
    rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_span_singleton] at hmem
    obtain ⟨m, hm⟩ := hmem
    have hm' : m • C.nullClass = k • x.val := hm
    obtain ⟨f, hf⟩ := isPrimitive_def.mp C.isPrimitive_nullClass
    have hfx : k • x.val = k • (f x.val • C.nullClass) := by
      have hkf : m = k * f x.val := by simpa [hf] using congrArg f hm'
      rw [← hm', hkf, mul_smul]
    have hxmem : x.val = f x.val • C.nullClass := smul_right_injective L hk hfx
    rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_span_singleton]
    exact ⟨f x.val, hxmem.symm⟩
  · intro hx
    rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_span_singleton] at hx
    obtain ⟨m, hm⟩ := hx
    have h1 := congrArg (fun z : C.cycleQuotientLattice ↦
      C.cycleToSaturatedAmbientEquiv (z : _)) C.toCycleQuotient_nullClass
    simp only [cycleToSaturatedAmbientEquiv_apply_toCycleQuotient, ZeroMemClass.coe_zero,
      map_zero] at h1
    have hnull : C.toSaturatedCycleQuotient
        ⟨C.nullClass, C.spanSubmodule_le_saturationSubmodule C.nullClass_mem_spanSubmodule⟩ = 0 :=
      Subtype.ext h1
    have hx' : x = m •
        ⟨C.nullClass, C.spanSubmodule_le_saturationSubmodule C.nullClass_mem_spanSubmodule⟩ :=
      Subtype.ext hm.symm
    rw [LinearMap.mem_ker, hx', map_zsmul, hnull, smul_zero]

private theorem form_cycleToSaturatedAmbientEquiv (x y) :
    C.saturatedCycleQuotientLattice.form (C.cycleToSaturatedAmbientEquiv x)
      (C.cycleToSaturatedAmbientEquiv y) = C.cycleQuotientLattice.form x y := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  simp only [radicalQuotient_form]
  have h1 : C.cycleToSaturatedAmbientEquiv (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (C.spanSaturationRationalEquiv x) := by
    simp [cycleToSaturatedAmbientEquiv]
  have h2 : C.cycleToSaturatedAmbientEquiv (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (C.spanSaturationRationalEquiv y) := by
    simp [cycleToSaturatedAmbientEquiv]
  rw [h1, h2, radicalQuotientForm_mk, radicalQuotientForm_mk, C.form_spanSaturationRationalEquiv]

private theorem map_spanSubmodule_toSaturatedCycleQuotient :
    (C.spanSubmodule.submoduleOf C.saturationSubmodule).map C.toSaturatedCycleQuotient =
      (C.cycleQuotientLattice.transport C.cycleToSaturatedAmbientEquiv).carrier.submoduleOf
        C.saturatedCycleQuotientLattice.carrier := by
  ext ⟨z, hz⟩
  simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap,
    Submodule.coe_subtype, transport_carrier]
  constructor
  · rintro ⟨⟨x, hx⟩, hxs, hxz⟩
    refine ⟨(C.toCycleQuotient ⟨x, hxs⟩ : _), Subtype.property _, ?_⟩
    rw [LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply,
      C.cycleToSaturatedAmbientEquiv_apply_toCycleQuotient ⟨x, hxs⟩]
    exact congrArg Subtype.val hxz
  · rintro ⟨y, hy, hyz⟩
    obtain ⟨⟨x, hxs⟩, hx⟩ := C.toCycleQuotient_surjective ⟨y, hy⟩
    have hx' : (C.toCycleQuotient ⟨x, hxs⟩ : _) = y := congrArg Subtype.val hx
    refine ⟨⟨x, C.spanSubmodule_le_saturationSubmodule hxs⟩, hxs, Subtype.ext ?_⟩
    dsimp only
    rw [← hyz, ← hx', LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply]
    exact (C.cycleToSaturatedAmbientEquiv_apply_toCycleQuotient ⟨x, hxs⟩).symm

private theorem relIndex_cycleQuotient_eq_saturationIndex :
    (C.cycleQuotientLattice.transport C.cycleToSaturatedAmbientEquiv).carrier.toAddSubgroup.relIndex
        C.saturatedCycleQuotientLattice.carrier.toAddSubgroup = C.saturationIndex := by
  let M_sat := C.saturatedCycleQuotientLattice
  let M_in := C.cycleQuotientLattice.transport C.cycleToSaturatedAmbientEquiv
  have hkerle : LinearMap.ker C.toSaturatedCycleQuotient ≤
      C.spanSubmodule.submoduleOf C.saturationSubmodule := by
    intro ⟨x, hx⟩ hker
    have hmem := C.ker_toSaturatedCycleQuotient.le hker
    rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_span_singleton] at hmem
    obtain ⟨m, hm⟩ := hmem
    rw [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype, ← hm]
    exact Submodule.smul_mem _ m C.nullClass_mem_spanSubmodule
  have hquot : (↥C.saturationSubmodule ⧸ C.spanSubmodule.submoduleOf C.saturationSubmodule) ≃ₗ[ℤ]
      (↥M_sat ⧸ M_in.carrier.submoduleOf M_sat.carrier) :=
    (Submodule.quotEquivOfEq _ _ (by
      rw [← C.map_spanSubmodule_toSaturatedCycleQuotient,
        Submodule.comap_map_eq_self hkerle])).trans
      (C.toSaturatedCycleQuotient.quotientComapEquivOfSupEqTop
        (M_in.carrier.submoduleOf M_sat.carrier)
        (by rw [LinearMap.range_eq_top.mpr C.toSaturatedCycleQuotient_surjective, top_sup_eq]))
  rw [C.saturationIndex_eq_relIndex, AddSubgroup.relIndex, AddSubgroup.relIndex,
    AddSubgroup.index_eq_card, AddSubgroup.index_eq_card]
  have h1 := Nat.card_congr (AddSubgroup.quotientEquivOfEq
    (Submodule.toAddSubgroup_submoduleOf M_in.carrier M_sat.carrier).symm)
  have h2 := Nat.card_congr (AddSubgroup.quotientEquivOfEq
    (Submodule.toAddSubgroup_submoduleOf C.spanSubmodule C.saturationSubmodule).symm)
  exact h1.symm.trans ((Nat.card_congr hquot.toEquiv).symm.trans h2)

/-- **Product formula for the discriminant of `Mbar^sat`:** `disc(Mbar^sat) * s^2 = n`. -/
theorem discriminant_saturatedCycleQuotient_mul_sq :
    C.saturatedCycleQuotientLattice.discriminant * C.saturationIndex ^ 2 = n := by
  let M_sat := C.saturatedCycleQuotientLattice
  let M_in := C.cycleQuotientLattice.transport C.cycleToSaturatedAmbientEquiv
  have hform : M_in.form = M_sat.form := LinearMap.ext₂ fun x y ↦ by
    dsimp only [M_in, M_sat]
    rw [transport_form, LinearMap.BilinForm.comp_apply, LinearEquiv.coe_toLinearMap,
      ← C.form_cycleToSaturatedAmbientEquiv]
    simp only [LinearEquiv.apply_symm_apply]
  have hle : M_in.carrier ≤ M_sat.carrier := by
    dsimp only [M_in, M_sat]
    rw [transport_carrier]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx⟩ := C.toCycleQuotient_surjective ⟨y, hy⟩
    have hx' : (C.toCycleQuotient x : _) = y := congrArg Subtype.val hx
    rw [← hx']
    simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply,
      cycleToSaturatedAmbientEquiv_apply_toCycleQuotient] using
      (C.toSaturatedCycleQuotient
        (Submodule.inclusion C.spanSubmodule_le_saturationSubmodule x)).property
  have hdisc := M_in.discriminant_eq_mul_relIndex_sq M_sat hform hle
  rw [C.relIndex_cycleQuotient_eq_saturationIndex,
    ← (C.cycleQuotientLattice.transportIsometry C.cycleToSaturatedAmbientEquiv).discriminant_eq,
    C.discriminant_cycleQuotientLattice] at hdisc
  exact hdisc.symm

/-- **`s ^ 2` divides `n`.** -/
theorem saturationIndex_sq_dvd : C.saturationIndex ^ 2 ∣ n :=
  ⟨C.saturatedCycleQuotientLattice.discriminant, by
    rw [mul_comm, C.discriminant_saturatedCycleQuotient_mul_sq]⟩

/-- `s` divides `n`. -/
theorem saturationIndex_dvd : C.saturationIndex ∣ n :=
  dvd_trans (dvd_pow_self _ (by norm_num)) C.saturationIndex_sq_dvd

/-- `0 < s`. -/
theorem saturationIndex_pos : 0 < C.saturationIndex :=
  Nat.pos_of_dvd_of_pos C.saturationIndex_dvd (NeZero.pos n)

end CycleQuotient

end SquareZeroCycle

end TauCeti.IntegralLattice
