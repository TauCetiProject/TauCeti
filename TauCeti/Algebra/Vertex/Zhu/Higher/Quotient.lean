/-
Copyright (c) 2023 Fedor K. Popov. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Leonardo Rastelli, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Zhu.Higher.Ideal

/-! # Higher Zhu products, units, and level maps -/

public section

noncomputable section

open scoped VertexOperator
open Finset VertexOperator

namespace TauCeti.VertexOperatorAlgebraAxioms

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (A : VertexOperatorAlgebraAxioms K V)

/-! ### Compatibility of consecutive products -/

private theorem higherZhuStar_sum_succ_sub_sum (n : ℕ) (R : ℕ → V) :
    (∑ m ∈ range (n + 2),
        (((-1 : K) ^ m) * (Nat.choose (m + n + 1) (n + 1) : K)) • (R m + R (m + 1))) -
      ∑ m ∈ range (n + 1),
        (((-1 : K) ^ m) * (Nat.choose (m + n) n : K)) • R m =
      ((((-1 : K) ^ n) * (Nat.choose (n + n + 1) (n + 1) : K)) +
        ((-1 : K) ^ (n + 1)) * (Nat.choose (n + 1 + n + 1) (n + 1) : K)) • R (n + 1) +
      (((-1 : K) ^ (n + 1)) * (Nat.choose (n + 1 + n + 1) (n + 1) : K)) • R (n + 2) := by
  let p : ℕ → K := fun m ↦ (-1 : K) ^ m * (Nat.choose (m + n + 1) (n + 1) : K)
  let c : ℕ → K := fun m ↦ (-1 : K) ^ m * (Nat.choose (m + n) n : K)
  have hcoef (m : ℕ) : p (m + 1) + p m = c (m + 1) := by
    have hc := Nat.choose_succ_succ (m + n + 1) n
    have hcK : (Nat.choose (m + n + 2) (n + 1) : K) =
        Nat.choose (m + n + 1) n + Nat.choose (m + n + 1) (n + 1) := by
      exact_mod_cast hc
    simp only [p, c, pow_succ]
    rw [show m + 1 + n + 1 = m + n + 2 by omega,
      show m + 1 + n = m + n + 1 by omega]
    linear_combination (-((-1 : K) ^ m)) * hcK
  change (∑ m ∈ range (n + 2), p m • (R m + R (m + 1))) -
      ∑ m ∈ range (n + 1), c m • R m =
    (p n + p (n + 1)) • R (n + 1) + p (n + 1) • R (n + 2)
  simp_rw [smul_add]
  rw [sum_add_distrib]
  have hfirst : (∑ m ∈ range (n + 2), p m • R m) =
      (∑ m ∈ range (n + 1), p (m + 1) • R (m + 1)) + p 0 • R 0 := by
    rw [show n + 2 = (n + 1) + 1 by omega, sum_range_succ']
  have hsecond : (∑ m ∈ range (n + 2), p m • R (m + 1)) =
      (∑ m ∈ range (n + 1), p m • R (m + 1)) + p (n + 1) • R (n + 2) := by
    rw [show n + 2 = (n + 1) + 1 by omega, sum_range_succ]
  have hold : (∑ m ∈ range (n + 1), c m • R m) =
      (∑ m ∈ range n, c (m + 1) • R (m + 1)) + c 0 • R 0 := by
    rw [sum_range_succ']
  rw [hfirst, hsecond, hold]
  rw [show
    ((∑ m ∈ range (n + 1), p (m + 1) • R (m + 1)) + p 0 • R 0) +
        ((∑ m ∈ range (n + 1), p m • R (m + 1)) + p (n + 1) • R (n + 2)) -
        ((∑ m ∈ range n, c (m + 1) • R (m + 1)) + c 0 • R 0) =
      ((∑ m ∈ range (n + 1), p (m + 1) • R (m + 1)) +
        ∑ m ∈ range (n + 1), p m • R (m + 1) -
        ∑ m ∈ range n, c (m + 1) • R (m + 1)) +
        (p 0 • R 0 - c 0 • R 0) + p (n + 1) • R (n + 2) by abel,
    ← sum_add_distrib, sum_range_succ]
  have hcancel : (∑ m ∈ range n, (p (m + 1) • R (m + 1) + p m • R (m + 1))) =
      ∑ m ∈ range n, c (m + 1) • R (m + 1) := by
    exact sum_congr rfl fun m _ ↦ by rw [← add_smul, hcoef]
  rw [hcancel]
  simp only [add_sub_cancel_left, add_left_inj]
  have hp0 : p 0 = c 0 := by simp [p, c]
  rw [hp0, sub_self, add_zero]
  rw [← add_smul, add_comm]

/-- The level-`n+1` and level-`n` DLM products are congruent modulo `Oₙ(V)`.  After Pascal
expands the numerator, all interior residues telescope; the two boundary residues have pole orders
`2n+2` and `2n+3`, so DLM Lemma 2.1(i) absorbs both. -/
theorem higherZhuStar_succ_sub_mem_higherZhuIdeal (n : ℕ) (u v : V) :
    A.higherZhuStar (n + 1) u v - A.higherZhuStar n u v ∈ A.higherZhuIdeal n := by
  refine A.apply_mem_of_forall_mem_grading
    ((A.higherZhuStar (n + 1)).flip v - (A.higherZhuStar n).flip v) (fun d u hu ↦ ?_) u
  let R : ℕ → V := fun m ↦ A.zhuResidueProduct n (n + m + 1) u v
  have hterm (m : ℕ) :
      A.zhuResidueProduct (n + 1) (n + 1 + m + 1) u v = R m + R (m + 1) := by
    simp only [R]
    rw [A.zhuResidueProduct_apply_of_mem (n + 1) (n + 1 + m + 1) hu,
      A.zhuResidueProduct_apply_of_mem n (n + m + 1) hu,
      A.zhuResidueProduct_apply_of_mem n (n + (m + 1) + 1) hu]
    rw [show n + 1 + m + 1 = (n + m + 1) + 1 by omega,
      show d + ((n : ℤ) + 1) = (d + n) + 1 by ring,
      zhuResidue_add_one_succ]
    abel
  simp only [LinearMap.sub_apply, LinearMap.flip_apply, higherZhuStar,
    LinearMap.sum_apply, LinearMap.smul_apply]
  simp only [Nat.cast_add, Nat.cast_one]
  simp_rw [hterm]
  change (∑ x ∈ range (n + 2),
      (((-1 : K) ^ x) * (Nat.choose (x + n + 1) (n + 1) : K)) • (R x + R (x + 1))) -
    ∑ x ∈ range (n + 1),
      (((-1 : K) ^ x) * (Nat.choose (x + n) n : K)) • R x ∈ A.higherZhuIdeal n
  rw [higherZhuStar_sum_succ_sub_sum]
  refine (A.higherZhuIdeal n).add_mem ((A.higherZhuIdeal n).smul_mem _ ?_)
    ((A.higherZhuIdeal n).smul_mem _ ?_)
  · simpa [R, show n + (n + 1) + 1 = 2 * n + 2 by omega] using
      A.higherZhuResidueProduct_mem_higherZhuIdeal n (k := 0) (m := 0) (by omega) u v
  · simpa [R, show n + (n + 2) + 1 = 2 * n + 2 + 1 by omega] using
      A.higherZhuResidueProduct_mem_higherZhuIdeal n (k := 0) (m := 1) (by omega) u v

/-! ### Comparison of consecutive levels -/

/-- **DLM Proposition 2.4, first inclusion.** The full higher Zhu subspaces form a descending
chain: `Oₙ₊₁(V) ⊆ Oₙ(V)`.  For a circle generator this is Lemma 2.1(i) at level `n`
with `k = 1` and `m = 2`; the `(L(-1) + L(0))` generators are common to all levels. -/
theorem higherZhuIdeal_succ_le (n : ℕ) :
    A.higherZhuIdeal (n + 1) ≤ A.higherZhuIdeal n := by
  rw [A.higherZhuIdeal_le_iff]
  constructor
  · intro u v
    simpa [higherZhuCircle, show 2 * (n + 1) + 2 = 2 * n + 2 + 2 by omega] using
      A.higherZhuResidueProduct_mem_higherZhuIdeal n (k := 1) (m := 2) (by omega) u v
  · exact A.L_neg_one_add_L_zero_apply_mem_higherZhuIdeal n

/-- The formulation `Oₙ(V) ⊆ Oₙ₋₁(V)` for a positive level `n`. -/
theorem higherZhuIdeal_le_pred {n : ℕ} (hn : 1 ≤ n) :
    A.higherZhuIdeal n ≤ A.higherZhuIdeal (n - 1) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using A.higherZhuIdeal_succ_le n

/-- Every higher Zhu subspace is contained in the level-zero Zhu subspace. -/
theorem higherZhuIdeal_le_zero (n : ℕ) : A.higherZhuIdeal n ≤ A.higherZhuIdeal 0 := by
  induction n with
  | zero => exact le_rfl
  | succ n => exact (A.higherZhuIdeal_succ_le n).trans (by assumption)

/-! ### The linear quotient -/

/-- The level-`n` higher Zhu quotient `Aₙ(V) = V / Oₙ(V)`.  No multiplication structure is
asserted here. -/
def HigherZhuAlgebra (n : ℕ) : Type _ :=
  V ⧸ A.higherZhuIdeal n

namespace HigherZhuAlgebra

instance (n : ℕ) : AddCommGroup (A.HigherZhuAlgebra n) :=
  inferInstanceAs (AddCommGroup (V ⧸ A.higherZhuIdeal n))

instance (n : ℕ) : Module K (A.HigherZhuAlgebra n) :=
  inferInstanceAs (Module K (V ⧸ A.higherZhuIdeal n))

/-- The quotient map `V → Aₙ(V)`. -/
def mk (n : ℕ) : V →ₗ[K] A.HigherZhuAlgebra n :=
  (A.higherZhuIdeal n).mkQ

variable {A}

/-- Every higher Zhu class is represented by a state. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk A n) :=
  (A.higherZhuIdeal n).mkQ_surjective

/-- Two states determine the same higher Zhu class precisely when their difference lies in
`Oₙ(V)`. -/
theorem mk_eq_mk_iff {n : ℕ} {u v : V} : mk A n u = mk A n v ↔ u - v ∈ A.higherZhuIdeal n :=
  Submodule.Quotient.eq _

/-- A state has zero class precisely when it lies in `Oₙ(V)`. -/
@[simp]
theorem mk_eq_zero_iff {n : ℕ} {u : V} : mk A n u = 0 ↔ u ∈ A.higherZhuIdeal n :=
  Submodule.Quotient.mk_eq_zero _

/-- The kernel of the higher Zhu quotient map is `Oₙ(V)`. -/
@[simp]
theorem ker_mk (n : ℕ) : LinearMap.ker (mk A n) = A.higherZhuIdeal n :=
  (A.higherZhuIdeal n).ker_mkQ

/-- The canonical linear map from the level-zero higher quotient to the landed Zhu algebra. -/
def zeroLinearMap (A : VertexOperatorAlgebraAxioms K V) :
    A.HigherZhuAlgebra 0 →ₗ[K] A.ZhuAlgebra :=
  (A.higherZhuIdeal 0).liftQ (ZhuAlgebra.mk A) <| by
    rw [ZhuAlgebra.ker_mk, A.higherZhuIdeal_zero]

/-- The canonical level-zero map commutes with the quotient maps. -/
@[simp]
theorem zeroLinearMap_mk (u : V) :
    zeroLinearMap A (mk A 0 u) = ZhuAlgebra.mk A u :=
  Submodule.liftQ_apply _ _ _

/-- The canonical level-zero map is bijective. -/
theorem zeroLinearMap_bijective : Function.Bijective (zeroLinearMap A) := by
  constructor
  · intro x y hxy
    obtain ⟨u, rfl⟩ := mk_surjective 0 x
    obtain ⟨v, rfl⟩ := mk_surjective 0 y
    rw [zeroLinearMap_mk, zeroLinearMap_mk] at hxy
    exact mk_eq_mk_iff.2 <| A.higherZhuIdeal_zero.symm ▸ ZhuAlgebra.mk_eq_mk_iff.1 hxy
  · intro x
    obtain ⟨u, rfl⟩ := ZhuAlgebra.mk_surjective x
    exact ⟨mk A 0 u, zeroLinearMap_mk u⟩

/-- The level-zero higher Zhu quotient is linearly equivalent to the landed Zhu algebra. -/
def zeroLinearEquiv (A : VertexOperatorAlgebraAxioms K V) :
    A.HigherZhuAlgebra 0 ≃ₗ[K] A.ZhuAlgebra :=
  LinearEquiv.ofBijective (zeroLinearMap A) (zeroLinearMap_bijective (A := A))

/-- The level-zero equivalence commutes with the quotient maps. -/
@[simp]
theorem zeroLinearEquiv_mk (u : V) :
    zeroLinearEquiv A (mk A 0 u) = ZhuAlgebra.mk A u :=
  (LinearEquiv.ofBijective_apply _ _).trans (zeroLinearMap_mk u)

/-! ### Descended bilinear product and unit -/

/-- For a fixed first representative, the higher Zhu product descends in its second variable. -/
private def productRightLift (n : ℕ) (u : V) :
    A.HigherZhuAlgebra n →ₗ[K] A.HigherZhuAlgebra n :=
  (A.higherZhuIdeal n).liftQ
    ((mk A n).comp (A.higherZhuStar n u)) <| by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, mk_eq_zero_iff]
      exact A.higherZhuStar_mem_higherZhuIdeal_of_right_mem n u hx

@[simp]
private theorem productRightLift_mk (n : ℕ) (u v : V) :
    productRightLift (A := A) n u (mk A n v) = mk A n (A.higherZhuStar n u v) :=
  Submodule.liftQ_apply _ _ _

/-- The first-variable lift of the descended higher Zhu product. -/
private def productLift (n : ℕ) :
    V →ₗ[K] A.HigherZhuAlgebra n →ₗ[K] A.HigherZhuAlgebra n where
  toFun u := productRightLift (A := A) n u
  map_add' u v := by
    apply LinearMap.ext
    intro x
    obtain ⟨w, rfl⟩ := mk_surjective n x
    simp only [productRightLift_mk, map_add, LinearMap.add_apply]
  map_smul' c u := by
    apply LinearMap.ext
    intro x
    obtain ⟨w, rfl⟩ := mk_surjective n x
    simp only [productRightLift_mk, map_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- The bilinear higher Zhu product on the quotient.  No associativity assertion is made. -/
def product (n : ℕ) :
    A.HigherZhuAlgebra n →ₗ[K] A.HigherZhuAlgebra n →ₗ[K] A.HigherZhuAlgebra n :=
  (A.higherZhuIdeal n).liftQ (productLift (A := A) n) <| by
    intro x hx
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro y
    obtain ⟨v, rfl⟩ := mk_surjective n y
    change productRightLift (A := A) n x (mk A n v) = 0
    rw [productRightLift_mk, mk_eq_zero_iff]
    exact A.higherZhuStar_mem_higherZhuIdeal_of_left_mem n hx v

/-- The quotient product is represented by `*ₙ`. -/
@[simp]
theorem product_mk_mk (n : ℕ) (u v : V) :
    product (A := A) n (mk A n u) (mk A n v) = mk A n (A.higherZhuStar n u v) := by
  change
    ((A.higherZhuIdeal n).liftQ (productLift (A := A) n) _
      ((A.higherZhuIdeal n).mkQ u)) (mk A n v) = _
  calc
    _ = productLift (A := A) n u (mk A n v) := congrArg
      (fun f : A.HigherZhuAlgebra n →ₗ[K] A.HigherZhuAlgebra n => f (mk A n v))
      (Submodule.liftQ_apply (A.higherZhuIdeal n) (productLift (A := A) n) u)
    _ = _ := productRightLift_mk n u v

/-- The product is independent of both choices of representatives. -/
theorem product_mk_congr (n : ℕ) {u u' v v' : V}
    (hu : u - u' ∈ A.higherZhuIdeal n) (hv : v - v' ∈ A.higherZhuIdeal n) :
    product (A := A) n (mk A n u) (mk A n v) =
      product (A := A) n (mk A n u') (mk A n v') := by
  rw [mk_eq_mk_iff.mpr hu, mk_eq_mk_iff.mpr hv]

/-- The vacuum class is the distinguished unit of the descended product. -/
def unit (n : ℕ) : A.HigherZhuAlgebra n := mk A n A.vacuum

/-- The vacuum class is a left unit. -/
theorem product_unit_left (n : ℕ) (x : A.HigherZhuAlgebra n) :
    product (A := A) n (unit (A := A) n) x = x := by
  obtain ⟨u, rfl⟩ := mk_surjective n x
  rw [unit, product_mk_mk, A.higherZhuStar_vacuum_left]

/-- The vacuum class is a right unit. -/
theorem product_unit_right (n : ℕ) (x : A.HigherZhuAlgebra n) :
    product (A := A) n x (unit (A := A) n) = x := by
  obtain ⟨u, rfl⟩ := mk_surjective n x
  rw [unit, product_mk_mk]
  exact mk_eq_mk_iff.2 (A.higherZhuStar_vacuum_right_sub_mem_higherZhuIdeal n u)

/-! ### Level maps -/

/-- The canonical linear map `Aₙ₊₁(V) → Aₙ(V)`. -/
def levelMapSucc (n : ℕ) : A.HigherZhuAlgebra (n + 1) →ₗ[K] A.HigherZhuAlgebra n :=
  (A.higherZhuIdeal (n + 1)).liftQ (mk A n) <| by
    rw [ker_mk]
    exact A.higherZhuIdeal_succ_le n

/-- The level map is induced by the identity on states. -/
@[simp]
theorem levelMapSucc_mk (n : ℕ) (u : V) :
    levelMapSucc (A := A) n (mk A (n + 1) u) = mk A n u :=
  Submodule.liftQ_apply _ _ _

/-- Every consecutive-level map is surjective. -/
theorem levelMapSucc_surjective (n : ℕ) : Function.Surjective (levelMapSucc (A := A) n) := by
  intro x
  obtain ⟨u, rfl⟩ := mk_surjective n x
  exact ⟨mk A (n + 1) u, levelMapSucc_mk n u⟩

/-- The canonical linear map from `Aₙ(V)` to the landed Zhu algebra `A(V)`. -/
def toZhuAlgebra (n : ℕ) : A.HigherZhuAlgebra n →ₗ[K] A.ZhuAlgebra :=
  (A.higherZhuIdeal n).liftQ (ZhuAlgebra.mk A) <| by
    rw [ZhuAlgebra.ker_mk, ← A.higherZhuIdeal_zero]
    exact A.higherZhuIdeal_le_zero n

/-- The map to Zhu's algebra is induced by the identity on states. -/
@[simp]
theorem toZhuAlgebra_mk (n : ℕ) (u : V) :
    toZhuAlgebra (A := A) n (mk A n u) = ZhuAlgebra.mk A u :=
  Submodule.liftQ_apply _ _ _

/-- The canonical map `Aₙ(V) → A(V)` is surjective. -/
theorem toZhuAlgebra_surjective (n : ℕ) : Function.Surjective (toZhuAlgebra (A := A) n) := by
  intro x
  obtain ⟨u, rfl⟩ := ZhuAlgebra.mk_surjective x
  exact ⟨mk A n u, toZhuAlgebra_mk n u⟩

/-- The direct map to Zhu's algebra is compatible with every consecutive level map. -/
theorem toZhuAlgebra_comp_levelMapSucc (n : ℕ) :
    (toZhuAlgebra (A := A) n).comp (levelMapSucc (A := A) n) =
      toZhuAlgebra (A := A) (n + 1) := by
  apply LinearMap.ext
  intro x
  obtain ⟨u, rfl⟩ := mk_surjective (n + 1) x
  simp

/-- Every level-`n` circle product has zero class. -/
@[simp]
theorem mk_higherZhuCircle (n : ℕ) (u v : V) : mk A n (A.higherZhuCircle n u v) = 0 :=
  mk_eq_zero_iff.2 (A.higherZhuCircle_mem_higherZhuIdeal n u v)

/-- Consecutive DLM products define the same class at the lower level. -/
theorem mk_higherZhuStar_succ_eq_mk_higherZhuStar (n : ℕ) (u v : V) :
    mk A n (A.higherZhuStar (n + 1) u v) = mk A n (A.higherZhuStar n u v) :=
  mk_eq_mk_iff.2 (A.higherZhuStar_succ_sub_mem_higherZhuIdeal n u v)

/-- Consecutive-level maps intertwine the descended products. -/
theorem levelMapSucc_product (n : ℕ) (x y : A.HigherZhuAlgebra (n + 1)) :
    levelMapSucc (A := A) n (product (A := A) (n + 1) x y) =
      product (A := A) n (levelMapSucc (A := A) n x) (levelMapSucc (A := A) n y) := by
  obtain ⟨u, rfl⟩ := mk_surjective (n + 1) x
  obtain ⟨v, rfl⟩ := mk_surjective (n + 1) y
  rw [product_mk_mk, levelMapSucc_mk, levelMapSucc_mk, levelMapSucc_mk, product_mk_mk]
  exact mk_higherZhuStar_succ_eq_mk_higherZhuStar n u v

/-- Consecutive-level maps preserve the distinguished unit. -/
theorem levelMapSucc_unit (n : ℕ) :
    levelMapSucc (A := A) n (unit (A := A) (n + 1)) = unit (A := A) n := by
  change levelMapSucc (A := A) n (mk A (n + 1) A.vacuum) = mk A n A.vacuum
  exact levelMapSucc_mk n A.vacuum

/-- Every higher product has the same image in Zhu's algebra as the level-zero product. -/
private theorem toZhuAlgebra_mk_higherZhuStar (n : ℕ) (u v : V) :
    ZhuAlgebra.mk A (A.higherZhuStar n u v) = ZhuAlgebra.mk A (A.higherZhuStar 0 u v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      apply Eq.trans ?_ ih
      rw [ZhuAlgebra.mk_eq_mk_iff, ← A.higherZhuIdeal_zero]
      exact A.higherZhuIdeal_le_zero n
        (A.higherZhuStar_succ_sub_mem_higherZhuIdeal n u v)

/-- The canonical map to Zhu's algebra intertwines the descended product with multiplication. -/
theorem toZhuAlgebra_product (n : ℕ) (x y : A.HigherZhuAlgebra n) :
    toZhuAlgebra (A := A) n (product (A := A) n x y) =
      toZhuAlgebra (A := A) n x * toZhuAlgebra (A := A) n y := by
  obtain ⟨u, rfl⟩ := mk_surjective n x
  obtain ⟨v, rfl⟩ := mk_surjective n y
  rw [product_mk_mk, toZhuAlgebra_mk, toZhuAlgebra_mk, toZhuAlgebra_mk,
    ← ZhuAlgebra.mk_zhuStar, ← A.higherZhuStar_zero]
  exact toZhuAlgebra_mk_higherZhuStar n u v

/-- The canonical map to Zhu's algebra preserves the distinguished unit. -/
theorem toZhuAlgebra_unit (n : ℕ) :
    toZhuAlgebra (A := A) n (unit (A := A) n) = 1 := by
  rw [unit, toZhuAlgebra_mk, ZhuAlgebra.mk_vacuum]

/-- Every vector `(L(-1) + L(0))u` has zero class. -/
@[simp]
theorem mk_L_neg_one_add_L_zero (n : ℕ) (u : V) :
    mk A n ((A.L (-1) + A.L 0) u) = 0 :=
  mk_eq_zero_iff.2 (A.L_neg_one_add_L_zero_apply_mem_higherZhuIdeal n u)

end HigherZhuAlgebra

end TauCeti.VertexOperatorAlgebraAxioms
