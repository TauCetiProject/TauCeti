/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.LinearAlgebra.RootSystem.Reduced

/-!
# Coordinate coroot functionals

For a base `b` of a crystallographic root pairing `P`, the pairings `P.pairingIn ℤ (i : ι) j`
define the coordinate coroot functional `b.corootEval S j : (b.support → S) →ₗ[S] S` over any
commutative ring `S` without `[P.IsRootSystem]` or an algebra map `R → S`. When `P` is a
crystallographic reduced root pairing with `[Finite ι]` over a characteristic-zero domain `R`, and
`S` is a partially ordered commutative ring whose order is compatible with addition
(`[PartialOrder S] [IsOrderedAddMonoid S]`), at any coordinate vector `y : b.support → S` where
every simple coroot functional `b.corootEval S (k : ι) y` is strictly positive, positivity of
`b.corootEval S j y` characterizes `j ∈ posRoots P b`. When the cast Cartan matrix has determinant
in `nonZeroDivisors S`, evaluating simple coroots (and hence forming simple-root combinations in
`S ⊗[R] M` or along an injective ring homomorphism `S →+* R`) is injective.

## Main definitions and results
* `RootPairing.Base.corootEval`: coordinate evaluation of the `j`-th coroot on `b.support → S`.
* `RootPairing.Base.corootEval_comp_addMonoidHom`: additive homomorphisms commute with `corootEval`.
* `RootPairing.Base.corootEval_coe_support_eq_mulVec`: the vector of simple-coroot evaluations as
  the cast transposed Cartan matrix applied to `y`.
* `RootPairing.Base.coroot'_sum_smul_root`, `RootPairing.Base.liftBaseChange_coroot'_sum_tmul_root`:
  agreement of `corootEval` with `P.coroot'` on simple-root combinations in `M` and `S ⊗[R] M`.
* `RootPairing.Base.corootEval_coe_support_injective`,
  `RootPairing.Base.sum_tmul_root_injective`, `RootPairing.Base.sum_map_smul_root_injective`:
  injectivity of simple-coroot evaluations and simple-root combinations whenever the cast Cartan
  matrix determinant lies in `nonZeroDivisors S`.
* `RootPairing.Base.exists_corootEval_eq_sum_nat_of_mem_posRoots`,
  `RootPairing.Base.corootEval_pos_iff_mem_posRoots`,
  `RootPairing.Base.corootEval_ne_zero_of_forall_pos`: positive coroot expansion and sign
  characterization (for `[Finite ι] [CharZero R] [IsDomain R] [P.IsReduced]` and
  `[PartialOrder S] [IsOrderedAddMonoid S]`).
-/

public section

open Matrix TauCeti

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic] (b : P.Base)

/-- Evaluation of the `j`-th coroot functional on formal simple-root coordinate vectors
`b.support → S`, defined using the crystallographic integer pairings `⟨αᵢ, αⱼ^∨⟩`. -/
noncomputable def corootEval (S : Type*) [CommRing S] (j : ι) : (b.support → S) →ₗ[S] S where
  toFun y := ∑ i : b.support, (P.pairingIn ℤ (i : ι) j : S) * y i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c y := by simp [mul_left_comm, Finset.mul_sum]

/-- Explicit formula for `RootPairing.Base.corootEval`. -/
theorem corootEval_apply (S : Type*) [CommRing S] (j : ι) (y : b.support → S) :
    b.corootEval S j y = ∑ i : b.support, (P.pairingIn ℤ (i : ι) j : S) * y i := (rfl)

/-- Any additive homomorphism `f : S →+ T` commutes with `corootEval`. -/
theorem corootEval_comp_addMonoidHom {F S T : Type*} [CommRing S] [CommRing T]
    [FunLike F S T] [AddMonoidHomClass F S T] (f : F) (j : ι) (y : b.support → S) :
    b.corootEval T j (fun i ↦ f (y i)) = f (b.corootEval S j y) := by
  simp only [corootEval_apply, map_sum, ← zsmul_eq_mul, map_zsmul]

/-- On `Pi.single i c`, `corootEval` evaluates to the `i`-th pairing scaled by `c`. -/
@[simp] theorem corootEval_single [DecidableEq b.support] (S : Type*) [CommRing S] (j : ι)
    (i : b.support) (c : S) :
    b.corootEval S j (Pi.single i c) = (P.pairingIn ℤ (i : ι) j : S) * c := by
  simp [corootEval_apply, Pi.single_apply]

/-- On a simple root `k : b.support`, `corootEval` pairs against column `k` of `b.cartanMatrix`. -/
theorem corootEval_coe_support (S : Type*) [CommRing S] (k : b.support) (y : b.support → S) :
    b.corootEval S (k : ι) y = ∑ i : b.support, (b.cartanMatrix i k : S) * y i := by
  simp_rw [corootEval_apply, b.cartanMatrixIn_def ℤ]

/-- As a vector indexed by `b.support`, the simple-coroot evaluations `b.corootEval S (k : ι) y`
equal the transposed Cartan matrix applied to `y`. -/
theorem corootEval_coe_support_eq_mulVec (S : Type*) [CommRing S] (y : b.support → S) :
    (fun k : b.support ↦ b.corootEval S (k : ι) y) =
      (b.cartanMatrix.map (Int.castRingHom S))ᵀ *ᵥ y := by
  ext k
  simp [corootEval_coe_support, mulVec, dotProduct]

/-- For any ring homomorphism `f : S →+* R`, `P.coroot' j` agrees with `f ∘ b.corootEval S j` on
simple-root combinations `∑ i, f (y i) • P.root i`. -/
theorem coroot'_sum_map_smul_root {S : Type*} [CommRing S] (f : S →+* R) (j : ι)
    (y : b.support → S) :
    P.coroot' j (∑ i : b.support, f (y i) • P.root i) = f (b.corootEval S j y) := by
  simp [corootEval_apply, ← P.algebraMap_pairingIn ℤ, mul_comm]

/-- On `∑ i, y i • P.root i` in `M`, `P.coroot' j` agrees with `b.corootEval R j y`. -/
theorem coroot'_sum_smul_root (j : ι) (y : b.support → R) :
    P.coroot' j (∑ i : b.support, y i • P.root i) = b.corootEval R j y :=
  b.coroot'_sum_map_smul_root (RingHom.id R) j y

open TensorProduct in
/-- After scalar extension to a commutative `R`-algebra `S`, lifting `P.coroot' j` to
`S ⊗[R] M →ₗ[S] S` evaluates on simple-root coordinate combinations to `b.corootEval S j`. -/
theorem liftBaseChange_coroot'_sum_tmul_root {S : Type*} [CommRing S] [Algebra R S]
    (j : ι) (y : b.support → S) :
    LinearMap.liftBaseChange S (Algebra.linearMap R S ∘ₗ P.coroot' j)
      (∑ i : b.support, y i ⊗ₜ[R] P.root i) = b.corootEval S j y := by
  simp [corootEval_apply, ← P.algebraMap_pairingIn ℤ, mul_comm]

/-- When the cast Cartan matrix has determinant in `nonZeroDivisors S`, the simple-coroot
evaluation map `y ↦ (fun k : b.support ↦ b.corootEval S (k : ι) y)` is injective. -/
theorem corootEval_coe_support_injective [DecidableEq b.support] (S : Type*) [CommRing S]
    (hdet : (b.cartanMatrix.map (Int.castRingHom S)).det ∈ nonZeroDivisors S) :
    Function.Injective fun (y : b.support → S) (k : b.support) ↦ b.corootEval S (k : ι) y := by
  intro y₁ y₂ h
  have hdet' : (b.cartanMatrix.map (Int.castRingHom S))ᵀ.det ∈ nonZeroDivisors S := by
    simpa [Matrix.det_transpose] using hdet
  exact Matrix.mulVec_injective_of_det_mem_nonZeroDivisors hdet' <| by
    simpa only [← b.corootEval_coe_support_eq_mulVec S] using h

open TensorProduct in
/-- When the cast Cartan matrix has determinant in `nonZeroDivisors S`, a simple-root coordinate
combination in `S ⊗[R] M` uniquely determines its coefficients. -/
theorem sum_tmul_root_injective [DecidableEq b.support] (S : Type*) [CommRing S] [Algebra R S]
    (hdet : (b.cartanMatrix.map (Int.castRingHom S)).det ∈ nonZeroDivisors S) :
    Function.Injective (fun u : b.support → S ↦ ∑ i : b.support, u i ⊗ₜ[R] P.root i) :=
  fun u₁ u₂ h ↦ b.corootEval_coe_support_injective S hdet <| funext fun k ↦ by
    simpa only [b.liftBaseChange_coroot'_sum_tmul_root] using
      congrArg (LinearMap.liftBaseChange S (Algebra.linearMap R S ∘ₗ P.coroot' (k : ι))) h

/-- When the cast Cartan matrix has determinant in `nonZeroDivisors S`, a simple-root coordinate
combination along an injective ring homomorphism `f : S →+* R` uniquely determines its
coefficients. -/
theorem sum_map_smul_root_injective [DecidableEq b.support] {S : Type*} [CommRing S]
    (hdet : (b.cartanMatrix.map (Int.castRingHom S)).det ∈ nonZeroDivisors S)
    (f : S →+* R) (hf : Function.Injective f) :
    Function.Injective (fun u : b.support → S ↦ ∑ i : b.support, f (u i) • P.root i) :=
  fun u₁ u₂ h ↦ b.corootEval_coe_support_injective S hdet <| funext fun k ↦
    hf <| by
      simpa only [b.coroot'_sum_map_smul_root f (k : ι)] using congrArg (P.coroot' (k : ι)) h

/-- Root negation negates `corootEval`. -/
@[simp] theorem corootEval_reflectionPerm_self [CharZero R] (S : Type*) [CommRing S] (j : ι) :
    b.corootEval S (P.reflectionPerm j j) = -b.corootEval S j := by
  ext y; simp [corootEval_apply, P.pairingIn_reflectionPerm_self_right, ← Finset.sum_neg_distrib]

variable [Finite ι] [CharZero R] [IsDomain R] [P.IsReduced]

/-- Positive coroot expansion for `corootEval`: for a positive root `j`, `b.corootEval S j` is a
nonnegative integer combination of the simple `corootEval` functionals, not all zero. -/
theorem exists_corootEval_eq_sum_nat_of_mem_posRoots {j : ι} (hj : j ∈ posRoots P b) :
    ∃ f : b.support → ℕ, (∃ k : b.support, f k ≠ 0) ∧
      ∀ (S : Type*) [CommRing S] (y : b.support → S),
        b.corootEval S j y = ∑ k : b.support, (f k : S) * b.corootEval S (k : ι) y := by
  have := P.flip_isReduced; obtain ⟨f, ⟨k₀, hk₀, hfk₀⟩, hcor'⟩ :=
    exists_coroot'_eq_sum_nat_of_mem_posRoots P b hj
  have hint (i : b.support) :
      P.pairingIn ℤ (i : ι) j = ∑ k : b.support, (f k : ℤ) * P.pairingIn ℤ (i : ι) (k : ι) := by
    apply FaithfulSMul.algebraMap_injective ℤ R
    have hval := LinearMap.congr_fun hcor' (P.root i)
    rw [root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ, LinearMap.sum_apply,
      ← Finset.sum_coe_sort b.support] at hval
    rw [hval, map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [← P.algebraMap_pairingIn ℤ]
  refine ⟨fun k ↦ f k, ⟨⟨k₀, hk₀⟩, hfk₀⟩, fun S _ y ↦ ?_⟩
  simp only [corootEval_apply, Finset.mul_sum, hint, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

variable {S : Type*} [CommRing S] [PartialOrder S] [IsOrderedAddMonoid S]

/-- Positive simple coroot evaluations imply positive evaluation on every positive root. -/
theorem corootEval_pos_of_mem_posRoots {y : b.support → S}
    (hy : ∀ k : b.support, 0 < b.corootEval S (k : ι) y) {j : ι} (hj : j ∈ posRoots P b) :
    0 < b.corootEval S j y := by
  obtain ⟨f, ⟨k₀, hk₀⟩, hsum⟩ := b.exists_corootEval_eq_sum_nat_of_mem_posRoots hj
  rw [hsum S y]; simp_rw [← nsmul_eq_mul]; exact Finset.sum_pos'
    (fun k _ ↦ nsmul_nonneg (hy k).le _) ⟨k₀, Finset.mem_univ k₀, nsmul_pos (hy k₀) hk₀⟩

/-- Positive simple coroot evaluations imply negative evaluation on every negative root. -/
theorem corootEval_neg_of_mem_negRoots {y : b.support → S}
    (hy : ∀ k : b.support, 0 < b.corootEval S (k : ι) y) {j : ι} (hj : j ∈ negRoots P b) :
    b.corootEval S j y < 0 := by
  simpa using b.corootEval_pos_of_mem_posRoots hy
    ((mem_posRoots P b _).mpr ((isPos_reflectionPerm_self_iff_mem_negRoots P b j).mpr hj))

/-- At `y` with positive simple coroots, `0 < b.corootEval S j y` characterizes `posRoots P b`. -/
theorem corootEval_pos_iff_mem_posRoots {y : b.support → S}
    (hy : ∀ k : b.support, 0 < b.corootEval S (k : ι) y) (j : ι) :
    0 < b.corootEval S j y ↔ j ∈ posRoots P b :=
  ⟨fun h ↦ by_contra fun hn ↦ lt_asymm (b.corootEval_neg_of_mem_negRoots hy
    ((not_mem_posRoots_iff_mem_negRoots P b j).mp hn)) h, b.corootEval_pos_of_mem_posRoots hy⟩

/-- When all simple coroot evaluations are positive, no coroot functional vanishes. -/
theorem corootEval_ne_zero_of_forall_pos {y : b.support → S}
    (hy : ∀ k : b.support, 0 < b.corootEval S (k : ι) y) (j : ι) :
    b.corootEval S j y ≠ 0 :=
  (em (j ∈ posRoots P b)).elim (fun hj ↦ (b.corootEval_pos_of_mem_posRoots hy hj).ne') fun hj ↦
    (b.corootEval_neg_of_mem_negRoots hy ((not_mem_posRoots_iff_mem_negRoots P b j).mp hj)).ne

end RootPairing.Base
