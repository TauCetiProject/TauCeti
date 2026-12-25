/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.LaurentSeries
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.RingTheory.LaurentSeries.Lattice

/-!
# Congruence subgroups of `SL_ι` over Laurent series

For a commutative ring `R` and a finite index type `ι`, the congruence subgroup
`TauCeti.SpecialLinearGroup.congruenceLoopSubgroup R ι N` of `SL_ι(R⸨t⸩)` is the image under the
coefficient inclusion `R⟦t⟧ → R⸨t⸩` of the matrices of `SL_ι(R⟦t⟧)` congruent to `1` modulo
`t ^ N`. These are the congruence subgroups `K_N(R)` of the loop group of `SL_ι`, inside the group
`SL_ι(R⸨t⸩)` of its loops; they form a decreasing family `ℕ → Subgroup SL_ι(R⸨t⸩)` of subgroups
of the group itself.

Concretely, a Laurent matrix `M` lies in `K_N(R)` exactly when every coefficient of `M - 1` of
degree below `N` vanishes (`TauCeti.SpecialLinearGroup.mem_congruenceLoopSubgroup_iff`): the
entries of `M` are power series, and `M ≡ 1` modulo `t ^ N`. For `N = 0` this is the group
`SL_ι(R⟦t⟧)` of positive loops (`TauCeti.SpecialLinearGroup.congruenceLoopSubgroup_zero`). The
family decreases with `N` (`TauCeti.SpecialLinearGroup.congruenceLoopSubgroup_antitone`) and has
trivial intersection (`TauCeti.SpecialLinearGroup.iInf_congruenceLoopSubgroup`).

The comparison with the congruence subgroups of the positive loop group of `SLₙ`, defined through
its coordinate Hopf algebra, is in
`TauCeti.Algebra.AlgebraicGroup.LoopGroup.SpecialLinear.CongruenceSubgroup`.

## Main definitions

* `TauCeti.SpecialLinearGroup.congruenceLoopSubgroup R ι N`: the congruence subgroup `K_N(R)` as a
  subgroup of `SL_ι(R⸨t⸩)`.

## References

* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.1, (1.3-1), p. 19, and §1.3.4, pp. 26–27.
-/

public section

open PowerSeries LaurentSeries

universe w

namespace TauCeti.SpecialLinearGroup

variable (R : Type w) [CommRing R] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The **congruence subgroup** `K_N(R)` of the loop group of `SL_ι`, as a subgroup of
`SL_ι(R⸨t⸩)`: the image under the coefficient inclusion of the matrices of `SL_ι(R⟦t⟧)` congruent
to `1` modulo `t ^ N` (`congruenceLoopSubgroup_def`). Its matrices are characterized by
`mem_congruenceLoopSubgroup_iff`. For `ι = Fin n` it is the image of the congruence subgroup of
the positive loop group of `SLₙ`
(`TauCeti.SpecialLinear.map_positiveLoopMatrixHom_congruenceSubgroup`). -/
noncomputable def congruenceLoopSubgroup (N : ℕ) :
    Subgroup (Matrix.SpecialLinearGroup ι R⸨X⸩) :=
  (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ N}))).ker.map
    (Matrix.SpecialLinearGroup.map (HahnSeries.ofPowerSeries ℤ R))

/-- The congruence subgroup `K_N(R)` of `SL_ι(R⸨t⸩)` is the image under the coefficient inclusion
of the kernel of the reduction `SL_ι(R⟦t⟧) → SL_ι(R⟦t⟧ ⧸ tᴺ)`. -/
theorem congruenceLoopSubgroup_def (N : ℕ) :
    congruenceLoopSubgroup R ι N =
      (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ N}))).ker.map
        (Matrix.SpecialLinearGroup.map (HahnSeries.ofPowerSeries ℤ R)) :=
  (rfl)

variable {R ι}

/-- A matrix of `SL_ι(R⟦t⟧)` lies in the congruence subgroup `K_N(R)` of `SL_ι(R⸨t⸩)` exactly when
it is congruent to `1` modulo `t ^ N`. -/
@[simp]
theorem map_mem_congruenceLoopSubgroup_iff {N : ℕ} {P : Matrix.SpecialLinearGroup ι R⟦X⟧} :
    Matrix.SpecialLinearGroup.map (HahnSeries.ofPowerSeries ℤ R) P ∈
        congruenceLoopSubgroup R ι N ↔
      P ∈ (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ N}))).ker :=
  Subgroup.mem_map_iff_mem
    (Matrix.SpecialLinearGroup.map_injective (HahnSeries.ofPowerSeries_injective (Γ := ℤ)))

/-- **Matrices of the congruence subgroups.** A matrix `M` of `SL_ι(R⸨t⸩)` lies in the
congruence subgroup `K_N(R)` exactly when every coefficient of degree below `N` of every entry of
`M - 1` vanishes: the entries of `M` are power series, and `M` is congruent to `1` modulo
`t ^ N`. -/
theorem mem_congruenceLoopSubgroup_iff {N : ℕ} {M : Matrix.SpecialLinearGroup ι R⸨X⸩} :
    M ∈ congruenceLoopSubgroup R ι N ↔
      ∀ i j, ∀ m : ℤ, m < N →
        ((M : Matrix ι ι R⸨X⸩) i j - (1 : Matrix ι ι R⸨X⸩) i j).coeff m = 0 := by
  simp_rw [← TauCeti.LaurentSeries.mem_lattice_iff (R := R),
    ← TauCeti.LaurentSeries.mem_image_ofPowerSeries_span_X_pow_iff]
  constructor
  · rintro ⟨P, hP, rfl⟩ i j
    refine ⟨((P : Matrix ι ι R⟦X⟧) - 1) i j,
      (Matrix.sub_apply (P : Matrix ι ι R⟦X⟧) 1 i j).symm ▸
        Matrix.SpecialLinearGroup.mem_ker_map_quotientMk_iff.1 hP i j, ?_⟩
    -- The coefficient inclusion commutes with subtracting the identity matrix.
    have h : (HahnSeries.ofPowerSeries ℤ R).mapMatrix ((P : Matrix ι ι R⟦X⟧) - 1) =
        (Matrix.SpecialLinearGroup.map (HahnSeries.ofPowerSeries ℤ R) P : Matrix _ _ R⸨X⸩) - 1 := by
      rw [map_sub, map_one, Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply]
    exact (congrFun (congrFun h i) j).trans (Matrix.sub_apply _ _ i j)
  · intro hM
    choose φ hφ hφM using hM
    -- `M` is the image of the matrix `φ + 1` over `R⟦t⟧`.
    have hQ : (Matrix.of φ + 1).map (HahnSeries.ofPowerSeries ℤ R) = M := by
      rw [← RingHom.mapMatrix_apply, map_add, map_one, ← eq_sub_iff_add_eq]
      exact Matrix.ext fun i j ↦ (hφM i j).trans (Matrix.sub_apply _ _ i j).symm
    obtain ⟨P, rfl⟩ := (Matrix.SpecialLinearGroup.mem_range_map_iff
      (HahnSeries.ofPowerSeries_injective (Γ := ℤ)) M).2
        fun i j ↦ ⟨(Matrix.of φ + 1) i j, by rw [← hQ, Matrix.map_apply]⟩
    rw [Matrix.SpecialLinearGroup.map_apply_coe] at hQ
    have hP : Matrix.of φ + 1 = (P : Matrix ι ι R⟦X⟧) :=
      Matrix.map_injective (HahnSeries.ofPowerSeries_injective (Γ := ℤ)) hQ
    refine ⟨P, Matrix.SpecialLinearGroup.mem_ker_map_quotientMk_iff.2 fun i j ↦ ?_, rfl⟩
    rw [← hP, Matrix.add_apply, add_sub_cancel_right, Matrix.of_apply]
    exact hφ i j

/-- The congruence subgroup of level `0` is the group `SL_ι(R⟦t⟧)` of positive loops, embedded in
`SL_ι(R⸨t⸩)` by the coefficient inclusion. -/
@[simp]
theorem congruenceLoopSubgroup_zero :
    congruenceLoopSubgroup R ι 0 =
      (Matrix.SpecialLinearGroup.map (n := ι) (HahnSeries.ofPowerSeries ℤ R)).range := by
  rw [congruenceLoopSubgroup_def, pow_zero, Ideal.span_singleton_one,
    Matrix.SpecialLinearGroup.ker_map_quotientMk_top, ← MonoidHom.range_eq_map]

variable (R ι) in
/-- The congruence subgroups `K_N(R)` of `SL_ι(R⸨t⸩)` decrease with `N`. -/
theorem congruenceLoopSubgroup_antitone : Antitone (congruenceLoopSubgroup R ι) :=
  fun _ _ hNM _ hM ↦ mem_congruenceLoopSubgroup_iff.2 fun i j m hm ↦
    mem_congruenceLoopSubgroup_iff.1 hM i j m (hm.trans_le (by exact_mod_cast hNM))

variable (R ι) in
/-- **Separation of the congruence filtration.** The congruence subgroups `K_N(R)` of
`SL_ι(R⸨t⸩)` intersect trivially. -/
theorem iInf_congruenceLoopSubgroup : ⨅ N : ℕ, congruenceLoopSubgroup R ι N = ⊥ := by
  refine eq_bot_iff.2 fun M hM ↦ Subgroup.mem_bot.2 <| Subtype.ext <| Matrix.ext fun i j ↦ ?_
  rw [Matrix.SpecialLinearGroup.coe_one, ← sub_eq_zero]
  ext m
  rw [HahnSeries.coeff_zero]
  exact mem_congruenceLoopSubgroup_iff.1 (Subgroup.mem_iInf.1 hM (m.toNat + 1)) i j m (by omega)

end TauCeti.SpecialLinearGroup
