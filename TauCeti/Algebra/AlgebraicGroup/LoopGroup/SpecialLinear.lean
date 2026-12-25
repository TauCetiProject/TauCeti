/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.CongruenceSubgroup
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.RingTheory.HahnSeries.PowerSeries
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Congruence subgroups of the loop group of `SLₙ` as Laurent matrices

For the special linear group `SLₙ` over a commutative ring `k`, with coordinate Hopf algebra
`TauCeti.SpecialLinear.coordinateHopfAlgebra k n`, the identification
`TauCeti.SpecialLinear.pointsMulEquiv` of points with determinant-one matrices gives
`LG(R) = SLₙ(R⸨t⸩)` and `L⁺G(R) = SLₙ(R⟦t⟧)` for a commutative `k`-algebra `R`. This file
transports the positive loops and their congruence subgroups `K_N(R)` into the group of Laurent
matrices `SLₙ(R⸨t⸩)`. There they form a decreasing family `ℕ → Subgroup SLₙ(R⸨t⸩)` of subgroups of
the group itself, the shape of family for which objectwise congruence invariance
(`TauCeti.IsObjectwiseCongruenceInvariant`) of a categorical action of `SLₙ(R⸨t⸩)` is stated.

The positive loop `g` goes to the matrix `TauCeti.SpecialLinear.positiveLoopMatrixHom k R n g`
of `SLₙ(R⸨t⸩)`, the coefficient inclusion `R⟦t⟧ → R⸨t⸩` applied to the entries of the matrix of
`g`. This is the composite of the inclusion `L⁺G → LG` of positive loops into loops with the
identification of loops with matrices (`TauCeti.SpecialLinear.pointsMulEquiv_positiveLoopToLoop`),
and it is injective (`TauCeti.SpecialLinear.positiveLoopMatrixHom_injective`).

The congruence subgroup `TauCeti.SpecialLinear.congruenceLoopSubgroup R n N` of `SLₙ(R⸨t⸩)` is
the image of `K_N(R)`, for any base ring `k` over which `R` is an algebra
(`TauCeti.SpecialLinear.map_positiveLoopMatrixHom_congruenceSubgroup`). Concretely, a Laurent
matrix `M` lies in it exactly when every coefficient of `M - 1` of degree below `N` vanishes
(`TauCeti.SpecialLinear.mem_congruenceLoopSubgroup_iff`): the entries of `M` are power series,
and `M ≡ 1` modulo `t ^ N`. For `N = 0` this is the group `SLₙ(R⟦t⟧)` of positive loops
(`TauCeti.SpecialLinear.congruenceLoopSubgroup_zero`). The family decreases with `N`
(`TauCeti.SpecialLinear.congruenceLoopSubgroup_antitone`) and has trivial intersection
(`TauCeti.SpecialLinear.iInf_congruenceLoopSubgroup`).

## Main definitions

* `TauCeti.SpecialLinear.positiveLoopMatrixHom k R n`: the injective homomorphism
  `L⁺SLₙ(R) → SLₙ(R⸨t⸩)`.
* `TauCeti.SpecialLinear.congruenceLoopSubgroup R n N`: the congruence subgroup `K_N(R)` as a
  subgroup of `SLₙ(R⸨t⸩)`.
* `TauCeti.SpecialLinear.congruenceLoopEquiv k R n N`: the isomorphism of `K_N(R)` with
  `congruenceLoopSubgroup R n N`.

## References

* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.1, (1.3-1), p. 19, and §1.3.4, pp. 26–27.
-/

public section

open PowerSeries LaurentSeries WithConv

universe u w

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti

namespace SpecialLinear

section PositiveLoops

variable (k : Type u) [CommRing k] (R : Type w) [CommRing R] [Algebra k R] (n : ℕ)

/-- The **matrix of a positive loop** of `SLₙ`: the positive loop `g ∈ SLₙ(R⟦t⟧)` as a matrix of
`SLₙ(R⸨t⸩)`, by the coefficient inclusion `R⟦t⟧ → R⸨t⸩` applied to the entries of its matrix
`pointsMulEquiv g`. It is also the image of `g` in the loop group, read as a matrix
(`pointsMulEquiv_positiveLoopToLoop`). -/
noncomputable def positiveLoopMatrixHom :
    WithConv (coordinateHopfAlgebra k n →ₐ[k] R⟦X⟧) →*
      Matrix.SpecialLinearGroup (Fin n) R⸨X⸩ :=
  (Matrix.SpecialLinearGroup.map (HahnSeries.ofPowerSeries ℤ R)).comp
    (pointsMulEquiv (R := k) (A := R⟦X⟧) n).toMonoidHom

variable {k R n}

/-- The matrix of a positive loop is the image of its matrix over `R⟦t⟧` under the coefficient
inclusion. -/
theorem positiveLoopMatrixHom_apply (g : WithConv (coordinateHopfAlgebra k n →ₐ[k] R⟦X⟧)) :
    positiveLoopMatrixHom k R n g =
      Matrix.SpecialLinearGroup.map (HahnSeries.ofPowerSeries ℤ R)
        (pointsMulEquiv (R := k) (A := R⟦X⟧) n g) :=
  (rfl)

/-- The entries of the matrix of a positive loop are the power series entries of its matrix over
`R⟦t⟧`. -/
@[simp]
theorem coe_positiveLoopMatrixHom_apply (g : WithConv (coordinateHopfAlgebra k n →ₐ[k] R⟦X⟧))
    (i j : Fin n) :
    (positiveLoopMatrixHom k R n g : Matrix (Fin n) (Fin n) R⸨X⸩) i j =
      HahnSeries.ofPowerSeries ℤ R
        ((pointsMulEquiv (R := k) (A := R⟦X⟧) n g : Matrix (Fin n) (Fin n) R⟦X⟧) i j) :=
  (rfl)

/-- The matrix of a positive loop is the matrix of the loop it defines: `positiveLoopMatrixHom`
is the inclusion `TauCeti.HopfAlgebra.positiveLoopToLoop` of positive loops into loops, followed
by the identification `pointsMulEquiv` of loops of `SLₙ` with matrices over `R⸨t⸩`. -/
theorem pointsMulEquiv_positiveLoopToLoop (R : CommAlgCat.{w} k)
    (g : (HopfAlgebra.positiveLoopGroup k (coordinateHopfAlgebra k n)).obj R) :
    pointsMulEquiv (R := k) (A := R⸨X⸩) n
        ((HopfAlgebra.positiveLoopToLoop k (coordinateHopfAlgebra k n)).app R g) =
      positiveLoopMatrixHom k R n g := by
  rw [HopfAlgebra.positiveLoopToLoop_app_apply]
  exact pointsMulEquiv_mapValue k n (HahnSeries.ofPowerSeriesAlg ℤ k) g

variable (k R n) in
/-- A positive loop of `SLₙ` is determined by its matrix over `R⸨t⸩`. -/
theorem positiveLoopMatrixHom_injective : Function.Injective (positiveLoopMatrixHom k R n) :=
  (Matrix.SpecialLinearGroup.map_injective (HahnSeries.ofPowerSeries_injective (Γ := ℤ))).comp
    (pointsMulEquiv (R := k) (A := R⟦X⟧) n).injective

variable (k) in
/-- The matrices of the positive loops of `SLₙ` are the matrices of `SLₙ(R⸨t⸩)` with power series
entries, the image of `SLₙ(R⟦t⟧)`. -/
theorem range_positiveLoopMatrixHom :
    (positiveLoopMatrixHom k R n).range =
      (Matrix.SpecialLinearGroup.map (n := Fin n) (HahnSeries.ofPowerSeries ℤ R)).range := by
  rw [positiveLoopMatrixHom, MonoidHom.range_comp,
    MonoidHom.range_eq_top.2 (pointsMulEquiv (R := k) (A := R⟦X⟧) n).surjective,
    ← MonoidHom.range_eq_map]

end PositiveLoops

section CongruenceSubgroups

variable (R : Type w) [CommRing R] (n : ℕ)

/-- The **congruence subgroup** `K_N(R)` of the loop group of `SLₙ`, as a subgroup of
`SLₙ(R⸨t⸩)`: the image under the coefficient inclusion of the matrices of `SLₙ(R⟦t⟧)` congruent
to `1` modulo `t ^ N`. It is the image of the congruence subgroup of the positive loop group under
`positiveLoopMatrixHom` (`map_positiveLoopMatrixHom_congruenceSubgroup`), and its matrices are
characterized by `mem_congruenceLoopSubgroup_iff`. -/
noncomputable def congruenceLoopSubgroup (N : ℕ) :
    Subgroup (Matrix.SpecialLinearGroup (Fin n) R⸨X⸩) :=
  (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ N}))).ker.map
    (Matrix.SpecialLinearGroup.map (HahnSeries.ofPowerSeries ℤ R))

variable {R n}

/-- **Matrices of the congruence subgroups.** A matrix `M` of `SLₙ(R⸨t⸩)` lies in the congruence
subgroup `K_N(R)` exactly when every coefficient of degree below `N` of every entry of `M - 1`
vanishes: the entries of `M` are power series, and `M` is congruent to `1` modulo `t ^ N`. -/
theorem mem_congruenceLoopSubgroup_iff {N : ℕ} {M : Matrix.SpecialLinearGroup (Fin n) R⸨X⸩} :
    M ∈ congruenceLoopSubgroup R n N ↔
      ∀ i j, ∀ m : ℤ, m < N →
        ((M : Matrix (Fin n) (Fin n) R⸨X⸩) i j - (1 : Matrix (Fin n) (Fin n) R⸨X⸩) i j).coeff m =
          0 := by
  simp_rw [← TauCeti.LaurentSeries.mem_image_ofPowerSeries_span_X_pow_iff]
  constructor
  · rintro ⟨P, hP, rfl⟩ i j
    refine ⟨((P : Matrix (Fin n) (Fin n) R⟦X⟧) - 1) i j,
      (Matrix.sub_apply (P : Matrix (Fin n) (Fin n) R⟦X⟧) 1 i j).symm ▸
        Matrix.SpecialLinearGroup.mem_ker_map_quotientMk_iff.1 hP i j, ?_⟩
    -- The coefficient inclusion commutes with subtracting the identity matrix.
    have h : (HahnSeries.ofPowerSeries ℤ R).mapMatrix ((P : Matrix (Fin n) (Fin n) R⟦X⟧) - 1) =
        (Matrix.SpecialLinearGroup.map (HahnSeries.ofPowerSeries ℤ R) P : Matrix _ _ R⸨X⸩) - 1 := by
      rw [map_sub, map_one, Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply]
    exact (congrFun (congrFun h i) j).trans (Matrix.sub_apply _ _ i j)
  · intro hM
    choose φ hφ hφM using hM
    -- `M` is the image of the matrix `φ + 1` over `R⟦t⟧`.
    have hQ : (HahnSeries.ofPowerSeries ℤ R).mapMatrix (Matrix.of φ + 1) = M := by
      rw [map_add, map_one, ← eq_sub_iff_add_eq]
      exact Matrix.ext fun i j ↦ (hφM i j).trans (Matrix.sub_apply _ _ i j).symm
    obtain ⟨P, rfl⟩ := (Matrix.SpecialLinearGroup.mem_range_map_iff
      (HahnSeries.ofPowerSeries_injective (Γ := ℤ)) M).2
        fun i j ↦ ⟨(Matrix.of φ + 1) i j, congrFun (congrFun hQ i) j⟩
    have hP : Matrix.of φ + 1 = (P : Matrix (Fin n) (Fin n) R⟦X⟧) :=
      Matrix.map_injective (HahnSeries.ofPowerSeries_injective (Γ := ℤ)) hQ
    refine ⟨P, Matrix.SpecialLinearGroup.mem_ker_map_quotientMk_iff.2 fun i j ↦ ?_, rfl⟩
    rw [← hP, Matrix.add_apply, add_sub_cancel_right, Matrix.of_apply]
    exact hφ i j

/-- The congruence subgroup of level `0` is the group `SLₙ(R⟦t⟧)` of positive loops, embedded in
`SLₙ(R⸨t⸩)` by the coefficient inclusion. -/
theorem congruenceLoopSubgroup_zero :
    congruenceLoopSubgroup R n 0 =
      (Matrix.SpecialLinearGroup.map (n := Fin n) (HahnSeries.ofPowerSeries ℤ R)).range := by
  have : (Matrix.SpecialLinearGroup.map (n := Fin n)
      (Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ 0}))).ker = ⊤ := by
    rw [eq_top_iff]
    intro g _
    rw [Matrix.SpecialLinearGroup.mem_ker_map_quotientMk_iff]
    simp
  rw [congruenceLoopSubgroup, this, ← MonoidHom.range_eq_map]

variable (R n) in
/-- The congruence subgroups `K_N(R)` of `SLₙ(R⸨t⸩)` decrease with `N`. -/
theorem congruenceLoopSubgroup_antitone : Antitone (congruenceLoopSubgroup R n) :=
  fun _ _ hNM _ hM ↦ mem_congruenceLoopSubgroup_iff.2 fun i j m hm ↦
    mem_congruenceLoopSubgroup_iff.1 hM i j m (hm.trans_le (by exact_mod_cast hNM))

variable (R n) in
/-- **Separation of the congruence filtration.** The congruence subgroups `K_N(R)` of
`SLₙ(R⸨t⸩)` intersect trivially. -/
theorem iInf_congruenceLoopSubgroup : ⨅ N : ℕ, congruenceLoopSubgroup R n N = ⊥ := by
  refine eq_bot_iff.2 fun M hM ↦ Subgroup.mem_bot.2 <| Subtype.ext <| Matrix.ext fun i j ↦ ?_
  rw [← sub_eq_zero]
  ext m
  exact mem_congruenceLoopSubgroup_iff.1 (Subgroup.mem_iInf.1 hM (m.toNat + 1)) i j m (by omega)

end CongruenceSubgroups

section Comparison

variable (k : Type u) [CommRing k] (R : Type w) [CommRing R] [Algebra k R] (n : ℕ)

/-- **The congruence subgroups of the positive loop group as Laurent matrices.** The image of the
congruence subgroup `K_N(R)` of `L⁺SLₙ(R)` under `positiveLoopMatrixHom` is
`congruenceLoopSubgroup R n N`, whatever the base ring `k`. -/
theorem map_positiveLoopMatrixHom_congruenceSubgroup (N : ℕ) :
    (HopfAlgebra.congruenceSubgroup k (coordinateHopfAlgebra k n)
        (Ideal.span {(X : R⟦X⟧) ^ N})).map (positiveLoopMatrixHom k R n) =
      congruenceLoopSubgroup R n N := by
  rw [positiveLoopMatrixHom, ← Subgroup.map_map, map_congruenceSubgroup, congruenceLoopSubgroup]

/-- The congruence subgroup `K_N(R)` of the positive loop group of `SLₙ` is isomorphic to its
image `congruenceLoopSubgroup R n N` in `SLₙ(R⸨t⸩)`, by `positiveLoopMatrixHom`. -/
noncomputable def congruenceLoopEquiv (N : ℕ) :
    HopfAlgebra.congruenceSubgroup k (coordinateHopfAlgebra k n) (Ideal.span {(X : R⟦X⟧) ^ N}) ≃*
      congruenceLoopSubgroup R n N :=
  (Subgroup.equivMapOfInjective _ _ (positiveLoopMatrixHom_injective k R n)).trans
    (MulEquiv.subgroupCongr (map_positiveLoopMatrixHom_congruenceSubgroup k R n N))

variable {k R n} in
/-- The isomorphism `congruenceLoopEquiv` sends a positive loop to its matrix. -/
@[simp]
theorem coe_congruenceLoopEquiv_apply {N : ℕ}
    (g : HopfAlgebra.congruenceSubgroup k (coordinateHopfAlgebra k n)
      (Ideal.span {(X : R⟦X⟧) ^ N})) :
    (congruenceLoopEquiv k R n N g : Matrix.SpecialLinearGroup (Fin n) R⸨X⸩) =
      positiveLoopMatrixHom k R n g :=
  (rfl)

end Comparison

end SpecialLinear

end TauCeti
