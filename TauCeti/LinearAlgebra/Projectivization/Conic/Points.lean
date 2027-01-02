/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.LinearAlgebra.Projectivization.GeneralPosition
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Projectivization.Constructions
import TauCeti.LinearAlgebra.QuadraticForm.FinThree
import TauCeti.LinearAlgebra.SesquilinearForm.Separating

/-!
# Points of a conic

A conic of a projective plane over a field `K` is the zero set of a nonzero quadratic form in three
variables. It can be degenerate, for example a union of two lines.

This file gives two facts on the points of a conic. Two collinear sets of points of
`ℙ K (Fin 3 → K)` lie on a common conic, the union of two lines. If `K` is finite with `q`
elements, then a conic has at most `max 4 (q + 1)` points in general position, that is, of which no
three are collinear. For a union of two lines the bound `4` is clear, and the conic `y² = xz` has
`q + 1` points, no three of them collinear. Over a field with four elements there are six points in
general position, so they lie on no conic.

## Main statements

* `Projectivization.IsCollinear.exists_quadraticForm`: two collinear sets of points lie on a conic.
* `Projectivization.IsGeneralPosition.natCard_le_max_of_quadraticForm`: the bound on the number of
  points of a conic in general position.
-/

public section

open Module QuadraticMap
open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {K : Type*} [Field K]

/-- Two collinear sets of points of the projective plane lie on the zero set of one nonzero
quadratic form, the product of two linear forms. -/
theorem IsCollinear.exists_quadraticForm {S T : Set (ℙ K (Fin 3 → K))} (hS : IsCollinear S)
    (hT : IsCollinear T) :
    ∃ Q : QuadraticForm K (Fin 3 → K), Q ≠ 0 ∧ ∀ x ∈ S ∪ T, Q x.rep = 0 := by
  obtain ⟨a, ha⟩ := isCollinear_iff_exists_orthogonal.1 hS
  obtain ⟨b, hb⟩ := isCollinear_iff_exists_orthogonal.1 hT
  have horth {x c : ℙ K (Fin 3 → K)} (h : x.orthogonal c) :
      dotProductBilin K K c.rep x.rep = 0 := by
    rw [← x.mk_rep, ← c.mk_rep, orthogonal_mk] at h
    rwa [dotProductBilin_apply_apply, dotProduct_comm]
  refine ⟨linMulLin (dotProductBilin K K a.rep) (dotProductBilin K K b.rep), fun h => ?_, ?_⟩
  · have hsep : (dotProductBilin K K : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] K).SeparatingLeft :=
      fun v hv => dotProduct_eq_zero v hv
    obtain ⟨w, hwa, hwb⟩ :=
      hsep.exists_apply_ne_zero_and_apply_ne_zero a.rep_ne_zero b.rep_ne_zero
    exact mul_ne_zero hwa hwb (by simpa using congr($h w))
  · rintro x (hx | hx)
    · rw [linMulLin_apply, horth (ha x hx), zero_mul]
    · rw [linMulLin_apply, horth (hb x hx), mul_zero]

variable {V ι : Type*} [AddCommGroup V] [Module K V]

/-- In a three-dimensional space, a linear form that vanishes at three points in general position is
zero. -/
private theorem IsGeneralPosition.eq_zero_of_apply_rep (hV : finrank K V = 3) {x : ι → ℙ K V}
    (hx : IsGeneralPosition x) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {f : V →ₗ[K] K} (hi : f (x i).rep = 0) (hj : f (x j).rep = 0) (hk : f (x k).rep = 0) :
    f = 0 := by
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  have he : Function.Injective ![i, j, k] := by
    simp [Function.Injective, Fin.forall_fin_succ, hij, hik, hjk, hij.symm, hik.symm, hjk.symm]
  have hli := independent_iff.1 (hx.independent_comp (by simp [← finrank_eq_rank, hV]) he)
  refine LinearMap.ext_on (hli.span_eq_top_of_card_eq_finrank (by simp [hV])) ?_
  rintro _ ⟨l, rfl⟩
  fin_cases l <;> simpa

/-- Let the quadratic form `Q ≠ 0` vanish at the vectors of a basis `B` and at two vectors `v`, `w`
with nonzero coordinates, such that a linear form vanishing at `v`, `w` and a vector of `B` is zero.
Then `Q` is `α xy + β xz + γ yz` in coordinates, with nonzero coefficients. -/
private theorem exists_coeff_ne_zero {Q : QuadraticForm K V} (hQ : Q ≠ 0)
    (B : Basis (Fin 3) K V) (hB : ∀ k, Q (B k) = 0) {v w : V} (hv : Q v = 0) (hw : Q w = 0)
    (hcv : ∀ k, B.coord k v ≠ 0) (hcw : ∀ k, B.coord k w ≠ 0)
    (hzero : ∀ (k : Fin 3) (f : V →ₗ[K] K), f (B k) = 0 → f v = 0 → f w = 0 → f = 0) :
    ∃ α β γ : K, α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧ ∀ u, Q u = B.coord 0 u * B.coord 1 u * α +
      B.coord 0 u * B.coord 2 u * β + B.coord 1 u * B.coord 2 u * γ := by
  obtain ⟨α, β, γ, hexp⟩ : ∃ α β γ : K, ∀ u, Q u = B.coord 0 u * B.coord 1 u * α +
      B.coord 0 u * B.coord 2 u * β + B.coord 1 u * B.coord 2 u * γ := by
    refine ⟨polar Q (B 0) (B 1), polar Q (B 0) (B 2), polar Q (B 1) (B 2), fun u => ?_⟩
    have h0 (k : Fin 3) : Q.comp B.equivFun.symm.toLinearMap (Pi.single k 1) = 0 := by simp [hB]
    simpa [h0, hB, polar, add_smul, Finset.sum_add_distrib] using
      apply_fin_three (Q.comp B.equivFun.symm.toLinearMap) (B.equivFun u)
  -- If a coefficient is zero, then `Q` is the product of a coordinate and a linear form `f`, and
  -- `f` vanishes at `v` and `w`.
  have hfactor (k : Fin 3) (f : V →ₗ[K] K) (hf : f (B k) = 0)
      (hkf : ∀ u, B.coord k u * f u = Q u) : f = 0 :=
    hzero k f hf ((mul_eq_zero.1 ((hkf v).trans hv)).resolve_left (hcv k))
      ((mul_eq_zero.1 ((hkf w).trans hw)).resolve_left (hcw k))
  have hα : α ≠ 0 := by
    rintro rfl
    have := hfactor 2 (β • B.coord 0 + γ • B.coord 1) (by simp) fun u => by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hexp]
      ring
    have hβ : β = 0 := by simpa using congr($this (B 0))
    have hγ : γ = 0 := by simpa using congr($this (B 1))
    exact hQ (QuadraticMap.ext fun u => by simp [hexp, hβ, hγ])
  refine ⟨α, β, γ, hα, ?_, ?_, hexp⟩
  · rintro rfl
    have := hfactor 1 (α • B.coord 0 + γ • B.coord 2) (by simp) fun u => by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hexp]
      ring
    exact hα (by simpa using congr($this (B 0)))
  · rintro rfl
    have := hfactor 0 (α • B.coord 1 + β • B.coord 2) (by simp) fun u => by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hexp]
      ring
    exact hα (by simpa using congr($this (B 1)))

/-- Let the quadratic form `Q ≠ 0` vanish at the vectors of a basis `B` and at vectors `v l` with
nonzero coordinates, such that a linear form vanishing at a vector of `B` and at two of the `v l` is
zero. If there are two vectors `v l`, then there are at most `q - 2`. -/
private theorem natCard_add_two_le [Finite K] {κ : Type*} {Q : QuadraticForm K V} (hQ : Q ≠ 0)
    (B : Basis (Fin 3) K V) (hB : ∀ k, Q (B k) = 0) {v : κ → V} (hv : ∀ l, Q (v l) = 0)
    (hcoord : ∀ k l, B.coord k (v l) ≠ 0)
    (hzero : ∀ (k : Fin 3) (l m : κ), l ≠ m → ∀ f : V →ₗ[K] K,
      f (B k) = 0 → f (v l) = 0 → f (v m) = 0 → f = 0)
    (hκ : 1 < Nat.card κ) : Nat.card κ + 2 ≤ Nat.card K := by
  obtain ⟨l, m, hlm⟩ : ∃ l m : κ, l ≠ m := by
    have : Finite κ := Nat.finite_of_card_ne_zero (by omega)
    exact (Finite.one_lt_card_iff_nontrivial.1 hκ).exists_pair_ne
  obtain ⟨α, β, γ, hα, hβ, hγ, hexp⟩ := exists_coeff_ne_zero hQ B hB (hv l) (hv m)
    (hcoord · l) (hcoord · m) (fun k f => hzero k l m hlm f)
  have hQv (l : κ) := (hexp _).symm.trans (hv l)
  -- The ratio of the first two coordinates embeds the `v l` into `K \ {0, -γ / β}`.
  have hmem (l : κ) : B.coord 0 (v l) / B.coord 1 (v l) ∈ ({0, -γ / β} : Set K)ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨div_ne_zero (hcoord 0 l) (hcoord 1 l), fun h0 => ?_⟩
    rw [div_eq_div_iff (hcoord 1 l) hβ] at h0
    refine mul_ne_zero (mul_ne_zero (hcoord 0 l) (hcoord 1 l)) hα ?_
    linear_combination hQv l - B.coord 2 (v l) * h0
  have hcard := Nat.card_le_card_of_injective (Set.codRestrict _ _ hmem) <|
    Set.injective_codRestrict hmem |>.2 fun l m h => by
      by_contra hne
      dsimp only at h
      rw [div_eq_div_iff (hcoord 1 l) (hcoord 1 m)] at h
      have := hzero 2 l m hne (B.coord 1 (v m) • B.coord 0 - B.coord 0 (v m) • B.coord 1) (by simp)
        (by simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
            linear_combination h) (by simp [mul_comm])
      exact hcoord 1 m (by simpa using congr($this (B 0)))
  have h₂ := Set.ncard_add_ncard_compl ({0, -γ / β} : Set K)
  rw [Set.ncard_pair (div_ne_zero (neg_ne_zero.2 hγ) hβ).symm, ← Nat.card_coe_set_eq] at h₂
  omega

/-- Over a finite field with `q` elements, a conic has at most `max 4 (q + 1)` points in general
position. The conic is the zero set of a nonzero quadratic form on a three-dimensional space, and
can be degenerate. -/
theorem IsGeneralPosition.natCard_le_max_of_quadraticForm [Finite K] (hV : finrank K V = 3)
    {x : ι → ℙ K V} (hx : IsGeneralPosition x) {Q : QuadraticForm K V} (hQ : Q ≠ 0)
    (h : ∀ i, Q (x i).rep = 0) : Nat.card ι ≤ max 4 (Nat.card K + 1) := by
  by_contra! hcard
  have : Finite ι := Nat.finite_of_card_ne_zero (by omega)
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  -- Take three of the points as a basis `B`.
  obtain ⟨y⟩ : Nonempty (Fin 3 ↪ ι) := by
    have := Fintype.ofFinite ι
    exact Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
      omega)
  have hli := independent_iff.1
    (hx.independent_comp (by simp [← finrank_eq_rank, hV]) y.injective)
  let B : Basis (Fin 3) K V := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hV])
  have hB (k : Fin 3) : B k = (x (y k)).rep := by simp [B]
  have hy (k : Fin 3) (l : ((Set.range y)ᶜ : Set ι)) : y k ≠ l := fun hk => l.property ⟨k, hk⟩
  have hy₃ := Set.ncard_add_ncard_compl (Set.range y)
  rw [Set.ncard_range_of_injective y.injective, Nat.card_fin, ← Nat.card_coe_set_eq] at hy₃
  have := natCard_add_two_le hQ B (fun k => by rw [hB, h])
    (v := fun l : ((Set.range y)ᶜ : Set ι) => (x l).rep) (fun l => h l) (fun k l h0 => ?_)
    (fun k l m hlm f hk hl hm => hx.eq_zero_of_apply_rep hV (hy k l) (hy k m)
      (Subtype.coe_injective.ne hlm) (hB k ▸ hk) hl hm) (by omega)
  · omega
  -- If the `k`-th coordinate of a further point is zero, then the `k`-th coordinate form is zero.
  · obtain ⟨i, j, hij, hik, hjk⟩ :=
      (by decide : ∀ k : Fin 3, ∃ i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k) k
    have := hx.eq_zero_of_apply_rep hV (y.injective.ne hij) (hy i l) (hy j l) (f := B.coord k)
      (by simp [← hB, hik]) (by simp [← hB, hjk]) h0
    simpa using congr($this (B k))

end Projectivization
