/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Stabilizer
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ToLin
import TauCeti.LinearAlgebra.Projectivization.Reduction
import TauCeti.NumberTheory.NumberField.Units.SUnit.IntegralClosure
import TauCeti.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

/-!
# Stabilizers of lines in `SL(2, A)` are finitely generated

Let `A` be a domain with fraction field `K`, of the form `A = R[1/s]` for a commutative ring `R`
that is finitely generated as an additive group. Then the stabilizer in `SL(2, A)` of each line in
`K²` is finitely generated. When `A` is not a principal ideal domain, the vectors of `A²` on the
line need not form a free module, and the stabilizer need not be conjugate to the group of upper
triangular matrices.

Choose `v = (x, y) ∈ A²` on the line, with `x ≠ 0`. A matrix `g` in the stabilizer multiplies `v` by
a unit of the integral closure of `A` in `K`, and these units form a finitely generated group by
Dirichlet's theorem for `S`-units. The kernel of this character, the group of matrices fixing `v`,
is identified with an ideal `I` of `A` by the upper right entry. The group `I` is not finitely
generated in general: for `A = ℤ[1/p]` it is isomorphic to `ℤ[1/p]`. It is however contained in a
finitely generated subgroup of the stabilizer. Some power `c = s ^ m`, `m > 0`, is
congruent to `1` modulo `x`, and then `v` is an eigenvector with eigenvalue `c` of a lower
triangular matrix `h`. Conjugation by `h` acts on `I` as multiplication by `c ^ 2`, so `h` and
finitely many elements of `I` generate a group containing `I`.

## Main results

* `Matrix.SpecialLinearGroup.isMulFG_comap_stabilizer`: stabilizers of lines in `SL(2, A)` are
  finitely generated.
-/

public section

open MulAction
open scoped LinearAlgebra.Projectivization MatrixGroups

namespace Matrix.SpecialLinearGroup

section Unipotent

variable {A : Type*} [CommRing A] {v : Fin 2 → A}

private theorem smul_apply_zero (g : SL(2, A)) (v : Fin 2 → A) :
    (g • v) 0 = g 0 0 * v 0 + g 0 1 * v 1 := by
  simp [SpecialLinearGroup.smul_def, mulVec, dotProduct, Fin.sum_univ_two]

private theorem smul_apply_one (g : SL(2, A)) (v : Fin 2 → A) :
    (g • v) 1 = g 1 0 * v 0 + g 1 1 * v 1 := by
  simp [SpecialLinearGroup.smul_def, mulVec, dotProduct, Fin.sum_univ_two]

private theorem mul_apply_fin_two (g k : SL(2, A)) (i j : Fin 2) :
    (g * k) i j = g i 0 * k 0 j + g i 1 * k 1 j := by
  rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

variable [NoZeroDivisors A]

/-- The entries of a matrix fixing a vector `(x, y)` with `x ≠ 0`, multiplied by powers of `x`, in
terms of the upper right entry. -/
private theorem entries_of_smul_eq_self (hv : v 0 ≠ 0) {g : SL(2, A)} (hg : g • v = v) :
    v 0 * g 0 0 = v 0 - v 1 * g 0 1 ∧ v 0 * g 1 1 = v 0 + v 1 * g 0 1 ∧
      v 0 * (v 0 * g 1 0) = -(v 1 * (v 1 * g 0 1)) := by
  have h₀ := (smul_apply_zero g v).symm.trans (congrFun hg 0)
  have h₁ := (smul_apply_one g v).symm.trans (congrFun hg 1)
  have ht := trace_eq_two_of_smul_eq_self (fun h ↦ hv (congrFun h 0)) hg
  rw [trace_fin_two] at ht
  refine ⟨by linear_combination h₀, by linear_combination v 0 * ht - h₀, ?_⟩
  linear_combination v 0 * h₁ - v 1 * (v 0 * ht - h₀)

/-- A matrix fixing `(x, y)` with `x ≠ 0` is determined by its upper right entry. -/
private theorem eq_of_smul_eq_self (hv : v 0 ≠ 0) {g k : SL(2, A)} (hg : g • v = v)
    (hk : k • v = v) (h : g 0 1 = k 0 1) : g = k := by
  obtain ⟨g₁, g₂, g₃⟩ := entries_of_smul_eq_self hv hg
  obtain ⟨k₁, k₂, k₃⟩ := entries_of_smul_eq_self hv hk
  ext i j
  fin_cases i <;> fin_cases j
  · refine mul_left_cancel₀ hv (?_ : v 0 * g 0 0 = v 0 * k 0 0)
    linear_combination g₁ - k₁ - v 1 * h
  · exact h
  · refine mul_left_cancel₀ hv (mul_left_cancel₀ hv ?_)
    change v 0 * (v 0 * g 1 0) = v 0 * (v 0 * k 1 0)
    linear_combination g₃ - k₃ - v 1 * v 1 * h
  · refine mul_left_cancel₀ hv (?_ : v 0 * g 1 1 = v 0 * k 1 1)
    linear_combination g₂ - k₂ + v 1 * h

/-- On the matrices fixing `(x, y)` with `x ≠ 0`, the upper right entry is additive. -/
private theorem mul_apply_zero_one (hv : v 0 ≠ 0) {g k : SL(2, A)} (hg : g • v = v)
    (hk : k • v = v) : (g * k) 0 1 = g 0 1 + k 0 1 := by
  obtain ⟨g₁, -, -⟩ := entries_of_smul_eq_self hv hg
  obtain ⟨-, k₂, -⟩ := entries_of_smul_eq_self hv hk
  refine mul_left_cancel₀ hv ?_
  rw [mul_apply_fin_two]
  linear_combination k 0 1 * g₁ + g 0 1 * k₂

omit [NoZeroDivisors A] in
private theorem inv_apply_zero_one (g : SL(2, A)) : g⁻¹ 0 1 = -g 0 1 := by
  simp [coe_inv, adjugate_fin_two]

/-- The upper right entries of the matrices in `H` that fix a vector `(x, y)` with `x ≠ 0` form an
additive group. -/
private def fixedEntryAddSubgroup (hv : v 0 ≠ 0) (H : Subgroup SL(2, A)) : AddSubgroup A where
  carrier := {b | ∃ g ∈ H, g • v = v ∧ g 0 1 = b}
  zero_mem' := ⟨1, H.one_mem, one_smul _ _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨g, hgH, hg, rfl⟩ ⟨k, hkH, hk, rfl⟩
    exact ⟨g * k, mul_mem hgH hkH, by rw [mul_smul, hk, hg], mul_apply_zero_one hv hg hk⟩
  neg_mem' := by
    rintro _ ⟨g, hgH, hg, rfl⟩
    exact ⟨g⁻¹, inv_mem hgH, inv_smul_eq_iff.2 hg.symm, inv_apply_zero_one g⟩

/-- The upper right entries of all the matrices of `SL(2, A)` fixing a vector `(x, y)` with `x ≠ 0`
form an ideal. -/
private def fixedEntryIdeal (hv : v 0 ≠ 0) : Ideal A where
  __ := fixedEntryAddSubgroup hv ⊤
  smul_mem' := by
    rintro r _ ⟨g, -, hg, rfl⟩
    -- the matrix `1 + r (g - 1)`
    have ht := trace_eq_two_of_smul_eq_self (fun h ↦ hv (congrFun h 0)) hg
    rw [trace_fin_two] at ht
    have hd := g.det_coe
    rw [det_fin_two] at hd
    have h₀ := (smul_apply_zero g v).symm.trans (congrFun hg 0)
    have h₁ := (smul_apply_one g v).symm.trans (congrFun hg 1)
    let k : SL(2, A) := ⟨!![1 + r * (g 0 0 - 1), r * g 0 1; r * g 1 0, 1 + r * (g 1 1 - 1)], by
      rw [det_fin_two_of]
      linear_combination (r - r ^ 2) * ht + r ^ 2 * hd⟩
    -- below, `change` evaluates the entries of the explicit matrix `k`
    refine ⟨k, Subgroup.mem_top _, funext fun i ↦ ?_, rfl⟩
    fin_cases i
    · refine (smul_apply_zero k v).trans ?_
      change (1 + r * (g 0 0 - 1)) * v 0 + r * g 0 1 * v 1 = v 0
      linear_combination r * h₀
    · refine (smul_apply_one k v).trans ?_
      change r * g 1 0 * v 0 + (1 + r * (g 1 1 - 1)) * v 1 = v 1
      linear_combination r * h₁

end Unipotent

section Torus

variable {A : Type*} [CommRing A]

/-- Conjugation by a lower triangular matrix with diagonal `(c, c⁻¹)` multiplies the upper right
entry by `c ^ 2`. -/
private theorem conj_apply_zero_one {h : SL(2, A)} (hh : h 0 1 = 0) (g : SL(2, A)) :
    (h * g * h⁻¹) 0 1 = h 0 0 ^ 2 * g 0 1 := by
  have h₁ : h⁻¹ 1 1 = h 0 0 := by simp [coe_inv, adjugate_fin_two]
  have h₀ : h⁻¹ 0 1 = 0 := by simp [coe_inv, adjugate_fin_two, hh]
  rw [mul_apply_fin_two, mul_apply_fin_two, mul_apply_fin_two, h₀, h₁, hh]
  ring

/-- If a unit `c` is congruent to `1` modulo `x`, then `(x, y)` is an eigenvector, with eigenvalue
`c`, of a lower triangular matrix of determinant one. -/
private theorem exists_smul_eq_units_smul {v : Fin 2 → A} {c : Aˣ} (hc : v 0 ∣ (c : A) - 1) :
    ∃ h : SL(2, A), h • v = c • v ∧ h 0 1 = 0 ∧ h 0 0 = c := by
  obtain ⟨e, he⟩ := hc
  have hcc : (c : A) * ↑c⁻¹ = 1 := c.mul_inv
  let h : SL(2, A) := ⟨!![(c : A), 0; ↑c⁻¹ * (c + 1) * e * v 1, ↑c⁻¹], by
    rw [det_fin_two_of]; linear_combination hcc⟩
  -- below, `change` evaluates the entries of the explicit matrix `h`
  refine ⟨h, funext fun i ↦ ?_, rfl, rfl⟩
  fin_cases i
  · refine (smul_apply_zero h v).trans ?_
    change (c : A) * v 0 + 0 * v 1 = c * v 0
    ring
  · refine (smul_apply_one h v).trans ?_
    change ↑c⁻¹ * (c + 1) * e * v 1 * v 0 + ↑c⁻¹ * v 1 = c * v 1
    linear_combination -(↑c⁻¹ * (c + 1) * v 1 : A) * he + (c * v 1 : A) * hcc

/-- Let `h ∈ H` be lower triangular with eigenvector `v` and upper left entry the eigenvalue `c`.
The upper right entries of the matrices in `H` fixing `v` are stable under division by `c ^ 2`. -/
private theorem mem_fixedEntryAddSubgroup_of_sq_mul_mem [NoZeroDivisors A] {v : Fin 2 → A}
    (hv : v 0 ≠ 0) {H : Subgroup SL(2, A)} {h : SL(2, A)} (hH : h ∈ H) {c : Aˣ}
    (hhv : h • v = c • v) (h₀₁ : h 0 1 = 0) (h₀₀ : h 0 0 = c) {a : A}
    (ha : (c : A) ^ 2 * a ∈ fixedEntryAddSubgroup hv H) : a ∈ fixedEntryAddSubgroup hv H := by
  obtain ⟨g, hgH, hg, hga⟩ := ha
  refine ⟨h⁻¹ * g * h, mul_mem (mul_mem (inv_mem hH) hgH) hH, ?_, (c ^ 2).isUnit.mul_left_cancel ?_⟩
  · rw [mul_smul, mul_smul, hhv, smul_comm g, hg, ← hhv, inv_smul_smul]
  · rw [Units.val_pow_eq_pow_val, ← hga, ← h₀₀, ← conj_apply_zero_one h₀₁]
    group

end Torus

section FinitelyGenerated

variable {A : Type*} [CommRing A] [IsDomain A] {v : Fin 2 → A}

variable (R : Type*) [CommRing R] [Algebra R A] (s : R) [IsLocalization.Away s A]

include s in
/-- If `R` is finitely generated as an additive group, then the domain `R[1/s]` has finite
quotients. -/
private theorem hasFiniteQuotients_of_away [IsAddFG R] : Ring.HasFiniteQuotients A := by
  -- `A` is also a localization of the image of `R`, a domain that is finite over `ℤ`.
  let R' := (algebraMap R A).range
  let f : R →+* R' := (algebraMap R A).rangeRestrict
  have hf : Function.Surjective f := (algebraMap R A).rangeRestrict_surjective
  have : IsAddFG R' := .of_surjective f hf
  have : Ring.HasFiniteQuotients R' := .of_module_finite ℤ R'
  have := IsLocalization.of_surjective (Submonoid.powers s) A f hf (RingHom.id A)
    Function.surjective_id rfl
    (((RingHom.injective_iff_ker_eq_bot _).1 Function.injective_id).trans_le bot_le)
  exact .of_isLocalization A ((Submonoid.powers s).map f)

omit [IsDomain A] in
include s in
/-- Some power, with positive exponent, of the unit `s` is congruent to `1` modulo a given nonzero
element. -/
private theorem exists_pow_sub_one_dvd [Ring.HasFiniteQuotients A] {x : A} (hx : x ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ x ∣ algebraMap R A s ^ m - 1 := by
  have : Finite (A ⧸ Ideal.span {x}) :=
    Ring.HasFiniteQuotients.finiteQuotient (by simpa using hx)
  have hu := (IsLocalization.Away.algebraMap_isUnit (S := A) s).map
    (Ideal.Quotient.mk (Ideal.span {x}))
  obtain ⟨m, hm, h⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite hu.unit)
  refine ⟨m, hm, ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  have := congrArg Units.val h
  simpa [sub_eq_zero] using this

omit [IsDomain A] in
/-- An additive subgroup of `A = R[1/s]` that contains `R b` and is stable under division by
`(s ^ m) ^ 2`, for some `m > 0`, contains `A b`. -/
private theorem mul_mem_of_forall_smul_mem {W : AddSubgroup A} {m : ℕ} (hm : 0 < m)
    (hW : ∀ a, (algebraMap R A s ^ m) ^ 2 * a ∈ W → a ∈ W) {b : A} (hb : ∀ r : R, r • b ∈ W)
    (a : A) : a * b ∈ W := by
  have hpow (n : ℕ) : ∀ a, ((algebraMap R A s ^ m) ^ 2) ^ n * a ∈ W → a ∈ W := by
    induction n with
    | zero => simp
    | succ n ih => exact fun a ha ↦ hW a (ih _ (by rwa [← mul_assoc, ← pow_succ]))
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj s a
  refine hpow n _ ?_
  convert hb (s ^ (n * (2 * m - 1)) * r) using 1
  have h2 : m * 2 * n = n * (2 * m - 1) + n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm
    simp only [zero_add]
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    ring
  rw [Algebra.smul_def, map_mul, ← hr, map_pow, ← pow_mul, ← pow_mul, ← mul_assoc m, h2, pow_add]
  ring

omit [IsDomain A] in
/-- A group generated by matrices with eigenvector `v`, with unit eigenvalues, consists of such
matrices. -/
private theorem exists_smul_eq_units_smul_of_mem_closure {E : Set SL(2, A)}
    (hE : ∀ g ∈ E, ∃ c : Aˣ, g • v = c • v) {g : SL(2, A)} (hg : g ∈ Subgroup.closure E) :
    ∃ c : Aˣ, g • v = c • v := by
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact hE g hg
  | one => exact ⟨1, by simp⟩
  | mul g k _ _ hg hk =>
    obtain ⟨⟨c, hc⟩, d, hd⟩ := hg, hk
    exact ⟨d * c, by rw [mul_smul, hd, smul_comm, hc, mul_smul]⟩
  | inv g _ hg =>
    obtain ⟨c, hc⟩ := hg
    exact ⟨c⁻¹, by rw [inv_smul_eq_iff, smul_comm, hc, inv_smul_smul]⟩

include R s in
/-- Let `A = R[1/s]` with `R` finitely generated as an additive group, and let `v = (x, y)` be a
vector of `A²` with `x ≠ 0`. Some finitely generated group of matrices of `SL(2, A)` with
eigenvector `v` contains every matrix fixing `v`. -/
private theorem exists_isMulFG_subgroup [IsAddFG R] (hv : v 0 ≠ 0) :
    ∃ H : Subgroup SL(2, A), IsMulFG H ∧ (∀ g ∈ H, ∃ c : Aˣ, g • v = c • v) ∧
      ∀ g : SL(2, A), g • v = v → g ∈ H := by
  have := hasFiniteQuotients_of_away (A := A) R s
  obtain ⟨m, hm, hdvd⟩ := exists_pow_sub_one_dvd R s hv
  have hu := (IsLocalization.Away.algebraMap_isUnit (S := A) s).pow m
  obtain ⟨h, hhv, hh₀₁, hh₀₀⟩ := exists_smul_eq_units_smul (c := hu.unit) hdvd
  obtain ⟨T, hT⟩ := (fixedEntryIdeal hv).fg_of_isNoetherianRing
  obtain ⟨S, hS⟩ := AddGroup.exists_of_isAddFG R
  have hTI (r : R) {b : A} (hb : b ∈ T) : r • b ∈ fixedEntryIdeal hv :=
    Submodule.smul_of_tower_mem _ r (hT ▸ Submodule.subset_span hb)
  -- `f b` is a matrix fixing `v` with upper right entry `b`
  have hf (b : A) (hb : b ∈ fixedEntryIdeal hv) : ∃ g : SL(2, A), g • v = v ∧ g 0 1 = b := by
    obtain ⟨g, -, hg⟩ := hb
    exact ⟨g, hg⟩
  choose! f hfv hfb using hf
  let E : Set SL(2, A) := insert h (f '' Set.image2 (fun (r : R) b ↦ r • b) S T)
  have : Finite E :=
    (((S.finite_toSet.image2 _ T.finite_toSet).image f).insert h).to_subtype
  let W := fixedEntryAddSubgroup hv (Subgroup.closure E)
  have hR {b : A} (hb : b ∈ T) (r : R) : r • b ∈ W := by
    have hr : r ∈ AddSubgroup.closure (S : Set R) := hS ▸ AddSubgroup.mem_top r
    induction hr using AddSubgroup.closure_induction with
    | mem r hr =>
      exact ⟨f (r • b), Subgroup.subset_closure (Set.mem_insert_of_mem _
        ⟨_, Set.mem_image2_of_mem hr hb, rfl⟩), hfv _ (hTI r hb), hfb _ (hTI r hb)⟩
    | zero => simp
    | add r r' _ _ hr hr' => rw [add_smul]; exact add_mem hr hr'
    | neg r _ hr => rw [neg_smul]; exact neg_mem hr
  have hW : ∀ b ∈ fixedEntryIdeal hv, b ∈ W := fun b hb ↦ by
    rw [← hT] at hb
    induction hb using Submodule.closure_induction with
    | zero => exact zero_mem W
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul_mem a b hb =>
      exact mul_mem_of_forall_smul_mem R s hm (fun _ ↦ mem_fixedEntryAddSubgroup_of_sq_mul_mem hv
        (Subgroup.subset_closure (Set.mem_insert _ _)) hhv hh₀₁ hh₀₀) (hR hb) a
  refine ⟨.closure E, inferInstance, fun g ↦ exists_smul_eq_units_smul_of_mem_closure ?_,
    fun g hg ↦ ?_⟩
  · rintro _ (rfl | ⟨_, ⟨r, -, b, hb, rfl⟩, rfl⟩)
    · exact ⟨_, hhv⟩
    · exact ⟨1, by rw [hfv _ (hTI r hb), one_smul]⟩
  · obtain ⟨k, hkH, hk, hkg⟩ := hW _ ⟨g, Subgroup.mem_top g, hg, rfl⟩
    exact eq_of_smul_eq_self hv hk hg hkg ▸ hkH

end FinitelyGenerated

section Line

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- A matrix of `SL(2, A)` preserves the line through a nonzero vector `v` of `A²` exactly when `v`
is an eigenvector over the fraction field `K`, whose eigenvalue is then a unit of the integral
closure of `A` in `K`. -/
private theorem mem_comap_stabilizer_iff {v : Fin 2 → A} (hv : algebraMap A K ∘ v ≠ 0)
    {g : SL(2, A)} :
    g ∈ (stabilizer SL(2, K) (Projectivization.mk K _ hv)).comap
        (SpecialLinearGroup.map (algebraMap A K)) ↔
      ∃ c : (integralClosure A K)ˣ,
        algebraMap A K ∘ (g • v) = (c : integralClosure A K).val • (algebraMap A K ∘ v) := by
  set P := (stabilizer SL(2, K) (Projectivization.mk K _ hv)).comap
    (SpecialLinearGroup.map (algebraMap A K))
  have hP {g : SL(2, A)} :
      g ∈ P ↔ ∃ c : K, c • (algebraMap A K ∘ v) = algebraMap A K ∘ (g • v) := by
    rw [Subgroup.mem_comap, mem_stabilizer_iff, Projectivization.smul_mk,
      Projectivization.mk_eq_mk_iff']
    simp only [map_smul_comp]
  refine ⟨fun hg ↦ ?_, fun ⟨c, hc⟩ ↦ hP.2 ⟨_, hc.symm⟩⟩
  have : IsDomain A := IsDomain.of_faithfulSMul A K
  have aux {g : SL(2, A)} (hg : g ∈ P) :
      ∃ c : integralClosure A K, algebraMap A K ∘ (g • v) = c.val • (algebraMap A K ∘ v) := by
    obtain ⟨c, hc⟩ := hP.1 hg
    exact ⟨⟨c, isIntegral_of_hasEigenvalue_map (M := g.val)
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2
        ((map_smul_comp (algebraMap A K) g v).trans hc.symm), hv⟩)⟩, hc.symm⟩
  obtain ⟨⟨c, hc⟩, d, hd⟩ := aux hg, aux (inv_mem hg)
  refine ⟨.mkOfMulEqOne c d (Subtype.ext (smul_left_injective K hv ?_)), hc⟩
  calc (c.val * d.val) • (algebraMap A K ∘ v)
      = SpecialLinearGroup.map (algebraMap A K) g⁻¹ • c.val • (algebraMap A K ∘ v) := by
        rw [smul_comm, map_smul_comp, hd, mul_smul]
    _ = (1 : K) • (algebraMap A K ∘ v) := by
        rw [← hc, map_smul_comp, inv_smul_smul, one_smul]

variable {R : Type*} [CommRing R] [IsAddFG R] [Algebra R A] (s : R) [IsLocalization.Away s A]

include s in
/-- The case of a line through `(x, y)` with `x ≠ 0` of
`Matrix.SpecialLinearGroup.isMulFG_comap_stabilizer`. -/
private theorem isMulFG_comap_stabilizer_mk {v : Fin 2 → A} (h0 : v 0 ≠ 0)
    (hv : algebraMap A K ∘ v ≠ 0) :
    IsMulFG ((stabilizer SL(2, K) (Projectivization.mk K _ hv)).comap
      (SpecialLinearGroup.map (algebraMap A K))) := by
  have : IsDomain A := IsDomain.of_faithfulSMul A K
  have : IsMulFG (integralClosure A K)ˣ := IsLocalization.Away.isMulFG_units_integralClosure s
  obtain ⟨H, hH, hHv, hvH⟩ := exists_isMulFG_subgroup R s h0
  set P := (stabilizer SL(2, K) (Projectivization.mk K _ hv)).comap
    (SpecialLinearGroup.map (algebraMap A K))
  have hHP : H ≤ P := fun g hg ↦ by
    obtain ⟨c, hc⟩ := hHv g hg
    refine (mem_comap_stabilizer_iff hv).2 ⟨Units.map (algebraMap A (integralClosure A K)) c, ?_⟩
    rw [hc]
    exact funext fun i ↦ map_mul (algebraMap A K) (c : A) (v i)
  -- the eigenvalue of `v`, as a character of the stabilizer of its line
  choose χ hχ using fun g : P ↦ (mem_comap_stabilizer_iff hv).1 g.property
  let χ' : P →* (integralClosure A K)ˣ := .mk' χ fun g k ↦
    Units.ext <| Subtype.ext <| smul_left_injective K hv <| by
      calc (χ (g * k)).val.val • (algebraMap A K ∘ v)
          = SpecialLinearGroup.map (algebraMap A K) g • (χ k).val.val • (algebraMap A K ∘ v) := by
            rw [← hχ, ← hχ, map_smul_comp, Subgroup.coe_mul, mul_smul]
        _ = ((χ g).val.val * (χ k).val.val) • (algebraMap A K ∘ v) := by
            rw [smul_comm, map_smul_comp, hχ, smul_smul, mul_comm]
  have : IsMulFG (H.subgroupOf P) :=
    .of_surjective (Subgroup.subgroupOfEquivOfLe hHP).symm (MulEquiv.surjective _)
  refine IsMulFG.of_ker_le (H := H.subgroupOf P) χ' fun g hg ↦ hvH _ ?_
  refine (IsFractionRing.injective A K).comp_left ((hχ g).trans ?_)
  rw [show χ g = 1 from hg, Units.val_one, OneMemClass.coe_one, one_smul]

include s in
/-- **Stabilizers of lines in `SL(2, A)` are finitely generated**, for a domain `A = R[1/s]` with
fraction field `K`, where `R` is a commutative ring that is finitely generated as an additive group.
Here the line is a point of `ℙ(K²)`, on which `SL(2, A)` acts through `SL(2, K)`. For instance, `A`
can be a ring of `S`-integers of a number field, with `S` finite. -/
theorem isMulFG_comap_stabilizer (x : ℙ K (Fin 2 → K)) :
    IsMulFG ((stabilizer SL(2, K) x).comap (SpecialLinearGroup.map (algebraMap A K))) := by
  have : IsDomain A := IsDomain.of_faithfulSMul A K
  obtain ⟨v, hv, rfl⟩ := Projectivization.exists_mk_algebraMap_comp_eq A x
  by_cases h0 : v 0 = 0
  · -- move `(0, y)` to `(y, y)` by a transvection
    let γ : SL(2, A) := transvection zero_ne_one 1
    have hγv : γ • v = fun _ ↦ v 1 := by
      ext i
      fin_cases i <;> simp [γ, SpecialLinearGroup.smul_def, transvection_coe, add_mulVec,
        single_mulVec_eq, h0]
    have h1 : v 1 ≠ 0 := fun h1 ↦ hv (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
    have hw : algebraMap A K ∘ (γ • v) ≠ 0 := by
      rw [← map_smul_comp]; exact (smul_ne_zero_iff_ne _).2 hv
    have := isMulFG_comap_stabilizer_mk s (by rwa [hγv]) hw
    have hx : Projectivization.mk K _ hw =
        SpecialLinearGroup.map (algebraMap A K) γ • Projectivization.mk K _ hv := by
      simp only [Projectivization.smul_mk, map_smul_comp]
    have hconj : (stabilizer SL(2, K) (Projectivization.mk K _ hv)).comap
          (SpecialLinearGroup.map (algebraMap A K)) =
        ((stabilizer SL(2, K) (Projectivization.mk K _ hw)).comap
          (SpecialLinearGroup.map (algebraMap A K))).map (MulAut.conj γ⁻¹).toMonoidHom := by
      ext g
      rw [Subgroup.mem_map_equiv, Subgroup.mem_comap, Subgroup.mem_comap, mem_stabilizer_iff,
        mem_stabilizer_iff, hx, ← mul_smul, ← map_mul, MulAut.conj_symm_apply, inv_inv,
        inv_mul_cancel_right, map_mul, mul_smul, smul_left_cancel_iff]
    rw [hconj]
    infer_instance
  · exact isMulFG_comap_stabilizer_mk s h0 hv

end Line

end Matrix.SpecialLinearGroup
