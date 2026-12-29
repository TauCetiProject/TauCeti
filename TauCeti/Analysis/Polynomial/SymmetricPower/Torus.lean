/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Analysis.Polynomial.SymmetricPower.Pair
public import TauCeti.RingTheory.Polynomial.SymmetricPower
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.RingTheory.Polynomial.SymmetricPower.Pair

/-!
# Tangent spaces of products of curves in elementary symmetric coordinates

The elementary symmetric coordinates `Sym.coeffEquiv K n` of an unordered tuple are the lower
coefficients of its monic polynomial `P = ∏ (X - xᵢ)`. The derivative of `P` in the root `xᵢ` is
`-∏_{j ≠ i} (X - xⱼ)`, whose coefficients form the vector `Sym.rootDeriv x i`. The product of `n`
curves in `ℂ` with velocities `vᵢ` at the points `xᵢ` therefore has the real span of the vectors
`vᵢ • Sym.rootDeriv x i` as tangent space in these coordinates. This is `Sym.torusTangentSpace x v`;
for the attaching curves of a Heegaard diagram it is the tangent space of the torus `T_α` or `T_β`.

Adjoining a root `q` multiplies `P` by `X - q`. On derivatives of the other roots this is the linear
map `Sym.consLinear q`, and the derivative in `q` is `Sym.consDeriv s`, the vector of all the
coefficients of `-P`. The tangent space at the larger tuple is accordingly the sum of the image of
the smaller one and a line (`Sym.torusTangentSpace_cons`). Evaluation at `q` vanishes on the image
of `Sym.consLinear q` and takes the value `-P(q)` on `Sym.consDeriv s`, so the two are independent
when `q` is not in the tuple.

## Main definitions

* `Sym.consLinear`, `Sym.consDeriv`: the derivatives of the coordinates of `q ::ₛ s` in `s` and `q`.
* `Sym.rootDeriv`: the derivative of the coordinates of `Sym.ofFn x` in the point `x i`.
* `Sym.torusTangentSpace`: the tangent space of a product of curves.

## Main results

* `Sym.hasFDerivAt_coeffEquiv_ofFn`: the derivative of the elementary symmetric coordinates.
* `Sym.range_fderiv_coeffEquiv_ofFn`: the tangent space is the range of the derivative of the
  parametrization of the product of curves.
* `Sym.linearIndependent_rootDeriv`: at distinct points these derivatives are independent.
* `Sym.torusTangentSpace_cons`: the effect of adjoining a point.
* `Sym.torusTangentSpace_comp_perm`: the tangent space does not depend on the order of the curves.
* `Sym.pairTangentSpace_eq_torusTangentSpace`: the case of two curves.
* `Sym.finrank_torusTangentSpace`: at distinct points of immersed curves it has real dimension `n`.
-/

public section

noncomputable section

open Module Polynomial

namespace Sym

section Algebra

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Multiplication by `X - q` on polynomials of degree less than `n`, in coefficients: the
derivative of the elementary symmetric coordinates of `q ::ₛ s` in those of `s`. -/
def consLinear (q : R) : (Fin n → R) →ₗ[R] Fin (n + 1) → R where
  toFun c := (Fin.cons 0 c : Fin (n + 1) → R) - q • (Fin.snoc c 0 : Fin (n + 1) → R)
  map_add' c d := by
    have h₁ : (Fin.cons 0 (c + d) : Fin (n + 1) → R) = Fin.cons 0 c + Fin.cons 0 d := by
      funext k; cases k using Fin.cases <;> simp
    have h₂ : (Fin.snoc (c + d) 0 : Fin (n + 1) → R) = Fin.snoc c 0 + Fin.snoc d 0 := by
      funext k; cases k using Fin.lastCases <;> simp
    rw [h₁, h₂, smul_add]
    abel
  map_smul' r c := by
    have h₁ : (Fin.cons 0 (r • c) : Fin (n + 1) → R) = r • Fin.cons 0 c := by
      funext k; cases k using Fin.cases <;> simp
    have h₂ : (Fin.snoc (r • c) 0 : Fin (n + 1) → R) = r • Fin.snoc c 0 := by
      funext k; cases k using Fin.lastCases <;> simp
    rw [h₁, h₂, RingHom.id_apply, smul_sub, smul_comm]

/-- The coordinates of `Sym.consLinear q c`. -/
theorem consLinear_apply (q : R) (c : Fin n → R) : consLinear q c =
    (Fin.cons 0 c : Fin (n + 1) → R) - q • (Fin.snoc c 0 : Fin (n + 1) → R) := (rfl)

/-- `Sym.consLinear q` multiplies by `X - q`: if `c` are the coefficients of `p`, of degree less
than `n`, the result has the coefficients of `(X - q) p`. -/
theorem consLinear_coeff (q : R) {p : R[X]} (hp : p.degree < n) :
    consLinear q (fun i : Fin n ↦ p.coeff i) = fun i : Fin (n + 1) ↦ ((X - C q) * p).coeff i := by
  funext k
  have hs : (Fin.snoc (fun i : Fin n ↦ p.coeff i) 0 : Fin (n + 1) → R) k = p.coeff k := by
    cases k using Fin.lastCases with
    | last => simpa using (coeff_eq_zero_of_degree_lt hp).symm
    | cast i => simp
  rw [consLinear_apply, Pi.sub_apply, Pi.smul_apply, hs, sub_mul, coeff_sub, coeff_C_mul,
    smul_eq_mul]
  cases k using Fin.cases <;> simp

/-- The polynomial with coefficients `Sym.consLinear q c` vanishes at `q`. -/
theorem sum_consLinear_mul_pow (q : R) (c : Fin n → R) :
    ∑ k, consLinear q c k * q ^ (k : ℕ) = 0 := by
  have h₁ : ∑ k : Fin (n + 1), (Fin.cons 0 c : Fin (n + 1) → R) k * q ^ (k : ℕ) =
      q * ∑ k, c k * q ^ (k : ℕ) := by
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.cons_zero, zero_mul, Fin.cons_succ, Fin.val_succ, zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h₂ : ∑ k : Fin (n + 1), (Fin.snoc c 0 : Fin (n + 1) → R) k * q ^ (k : ℕ) =
      ∑ k, c k * q ^ (k : ℕ) := by
    rw [Fin.sum_univ_castSucc]
    simp
  simp only [consLinear_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc,
    Finset.sum_sub_distrib, h₁, ← Finset.mul_sum, h₂, sub_self]

/-- Multiplication by `X - q` is injective. -/
theorem consLinear_injective (q : R) :
    Function.Injective (consLinear q : (Fin n → R) →ₗ[R] Fin (n + 1) → R) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  set p : R[X] := ((degreeLTEquiv R n).symm c).val
  have hp : p.degree < n := mem_degreeLT.1 ((degreeLTEquiv R n).symm c).property
  have hpc : (fun i : Fin n ↦ p.coeff i) = c := (degreeLTEquiv R n).apply_symm_apply c
  have h0 : (X - C q) * p = 0 := by
    ext k
    rcases lt_or_ge k (n + 1) with hk | hk
    · rw [← hpc, consLinear_coeff q hp] at hc
      exact congrFun hc ⟨k, hk⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have hp' (j : ℕ) (hj : n ≤ j) : p.coeff j = 0 :=
        coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast hj))
      rw [sub_mul, coeff_sub, coeff_C_mul, ← add_assoc, coeff_X_mul, hp' _ (by omega),
        hp' _ (by omega)]
      simp
  rw [← hpc, (monic_X_sub_C q).mul_right_eq_zero_iff.1 h0]
  rfl

/-- The coefficients of `-∏_{j ≠ i} (X - xⱼ)`: the derivative of the elementary symmetric
coordinates of the unordered tuple `Sym.ofFn x` in the point `x i`. -/
def rootDeriv (x : Fin n → R) (i : Fin n) : Fin n → R :=
  fun k ↦ -(∏ j ∈ Finset.univ.erase i, (X - C (x j))).coeff k

/-- The coordinates of `Sym.rootDeriv x i`. -/
theorem rootDeriv_apply (x : Fin n → R) (i k : Fin n) :
    rootDeriv x i k = -(∏ j ∈ Finset.univ.erase i, (X - C (x j))).coeff k := (rfl)

/-- Permuting the points permutes the derivatives. -/
theorem rootDeriv_comp_perm (x : Fin n → R) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    rootDeriv (x ∘ σ) i = rootDeriv x (σ i) := by
  funext k
  rw [rootDeriv_apply, rootDeriv_apply]
  exact congrArg (fun p : R[X] ↦ -p.coeff k) (Finset.prod_equiv σ (by simp) fun _ _ ↦ rfl)

/-- After adjoining a point `q`, the derivatives in the old points are multiplied by `X - q`. -/
@[simp]
theorem rootDeriv_cons_succ (q : R) (x : Fin n → R) (i : Fin n) :
    rootDeriv (Fin.cons q x : Fin (n + 1) → R) i.succ = consLinear q (rootDeriv x i) := by
  have hdeg : (∏ j ∈ Finset.univ.erase i, (X - C (x j))).degree < (n : WithBot ℕ) := by
    refine ((degree_prod_le _ _).trans (Finset.sum_le_sum fun j _ ↦
      degree_X_sub_C_le (x j))).trans_lt ?_
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.sub_lt i.pos one_pos
  have hprod : ∏ j ∈ Finset.univ.erase i.succ, (X - C ((Fin.cons q x : Fin (n + 1) → R) j)) =
      (X - C q) * ∏ j ∈ Finset.univ.erase i, (X - C (x j)) := by
    have h : (Finset.univ.erase i.succ : Finset (Fin (n + 1))) =
        Finset.cons 0 ((Finset.univ.erase i).map (Fin.succEmb n)) (by simp) := by
      ext j
      cases j using Fin.cases <;> simp [(Fin.succ_ne_zero _).symm]
    rw [h, Finset.prod_cons, Finset.prod_map]
    simp
  have hneg : rootDeriv x i = -fun k : Fin n ↦ (∏ j ∈ Finset.univ.erase i, (X - C (x j))).coeff k :=
    rfl
  rw [hneg, map_neg, consLinear_coeff q hdeg]
  funext k
  rw [rootDeriv_apply, hprod, Pi.neg_apply]

/-- The value at `y` of the polynomial with coefficients `Sym.rootDeriv x i`. -/
theorem sum_rootDeriv_mul_pow (x : Fin n → R) (i : Fin n) (y : R) :
    ∑ k, rootDeriv x i k * y ^ (k : ℕ) = -∏ j ∈ Finset.univ.erase i, (y - x j) := by
  have hdeg := (natDegree_prod_le (Finset.univ.erase i) fun j ↦ X - C (x j)).trans
    (Finset.sum_le_sum fun j _ ↦ natDegree_X_sub_C_le (x j))
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one] at hdeg
  have h := eval_eq_sum_range' (hdeg.trans_lt (Nat.sub_lt i.pos one_pos)) y
  rw [eval_prod, Finset.sum_range] at h
  simp only [eval_sub, eval_X, eval_C] at h
  simp only [rootDeriv_apply, neg_mul, Finset.sum_neg_distrib, h]

/-- At distinct points the derivatives in the points are linearly independent. -/
theorem linearIndependent_rootDeriv [IsDomain R] {x : Fin n → R} (hx : Function.Injective x) :
    LinearIndependent R (rootDeriv x) := by
  refine Fintype.linearIndependent_iff.2 fun g hg i ↦ ?_
  -- evaluate the polynomials at `x i`
  have h : ∑ j, g j * ∑ k, rootDeriv x j k * x i ^ (k : ℕ) = 0 := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Finset.sum_mul]
    simpa using congrArg (· * x i ^ (k : ℕ)) (congrFun hg k)
  simp only [sum_rootDeriv_mul_pow] at h
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj.symm, Finset.mem_univ i⟩) (sub_self _),
      neg_zero, mul_zero]) (by simp)] at h
  refine (mul_eq_zero.1 h).resolve_right (neg_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j hj ↦ ?_))
  exact sub_ne_zero.2 (hx.ne (Finset.ne_of_mem_erase hj).symm)

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- The derivative of the elementary symmetric coordinates of `q ::ₛ s` in `q`: the coefficients
of `-P`, where `P` is the monic polynomial of `s`, including the leading one. -/
def consDeriv (s : Sym K n) : Fin (n + 1) → K := -Fin.snoc (coeffEquiv K n s) 1

/-- `Sym.consDeriv s` in the elementary symmetric coordinates of `s`. -/
theorem consDeriv_def (s : Sym K n) :
    consDeriv s = -(Fin.snoc (coeffEquiv K n s) 1 : Fin (n + 1) → K) := (rfl)

/-- `Sym.consDeriv s` consists of the coefficients of the negative of the monic polynomial. -/
theorem consDeriv_apply (s : Sym K n) (k : Fin (n + 1)) :
    consDeriv s k = -(toMonic s : K[X]).coeff k := by
  rw [consDeriv_def, Pi.neg_apply]
  congr 1
  cases k using Fin.lastCases with
  | last =>
    have h := monic_toMonic s
    rw [Monic, leadingCoeff, natDegree_toMonic] at h
    simp [h]
  | cast i => rw [Fin.snoc_castSucc, coeffEquiv_apply_eq_coeff, Fin.val_castSucc]

/-- The value at `q` of the polynomial with coefficients `Sym.consDeriv s`. -/
theorem sum_consDeriv_mul_pow (s : Sym K n) (q : K) :
    ∑ k, consDeriv s k * q ^ (k : ℕ) = -(toMonic s : K[X]).eval q := by
  rw [eval_eq_sum_range, natDegree_toMonic,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ (toMonic s : K[X]).coeff k * q ^ k),
    ← Finset.sum_neg_distrib]
  simp only [consDeriv_apply, neg_mul]

/-- The elementary symmetric coordinates of `q ::ₛ s` are affine in `q`, with slope
`Sym.consDeriv s`. -/
theorem coeffEquiv_cons (q : K) (s : Sym K n) : coeffEquiv K (n + 1) (q ::ₛ s) =
    (Fin.cons 0 (coeffEquiv K n s) : Fin (n + 1) → K) + q • consDeriv s := by
  funext k
  rw [coeffEquiv_apply_eq_coeff, toMonic_cons, sub_mul, coeff_sub, coeff_C_mul, Pi.add_apply,
    Pi.smul_apply, consDeriv_apply, smul_eq_mul, mul_neg, ← sub_eq_add_neg]
  congr 1
  cases k using Fin.cases with
  | zero => simp
  | succ i => rw [Fin.val_succ, coeff_X_mul, Fin.cons_succ, coeffEquiv_apply_eq_coeff]

/-- The elementary symmetric coordinates of `q ::ₛ s` are affine in those of `s`, with linear part
`Sym.consLinear q`. -/
theorem coeffEquiv_cons_eq_consLinear_add (q : K) (s : Sym K n) : coeffEquiv K (n + 1) (q ::ₛ s) =
    consLinear q (coeffEquiv K n s) + Pi.single (Fin.last n) (-q) := by
  rw [coeffEquiv_cons, consLinear_apply, consDeriv_def]
  funext k
  cases k using Fin.lastCases <;>
    simp [sub_eq_add_neg, -coeffEquiv_apply, (Fin.castSucc_lt_last _).ne]

/-- After adjoining a point `q`, the derivative in `q` is `Sym.consDeriv`. -/
@[simp]
theorem rootDeriv_cons_zero (q : K) (x : Fin n → K) :
    rootDeriv (Fin.cons q x : Fin (n + 1) → K) 0 = consDeriv (ofFn x) := by
  funext k
  have h : (Finset.univ.erase 0 : Finset (Fin (n + 1))) = Finset.univ.map (Fin.succEmb n) := by
    ext j
    cases j using Fin.cases <;> simp
  rw [rootDeriv_apply, consDeriv_apply, toMonic_ofFn, h, Finset.prod_map]
  simp

end Algebra

section Deriv

variable {𝕜 K : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField K] [IsAlgClosed K]
  [NormedAlgebra 𝕜 K] {n : ℕ}

variable (𝕜) in
omit [IsAlgClosed K] in
/-- `Sym.consLinear q` as a continuous linear map over a smaller field `𝕜`. -/
def consCLM (q : K) : (Fin n → K) →L[𝕜] Fin (n + 1) → K :=
  ContinuousLinearMap.restrictScalars 𝕜 ⟨consLinear q, (consLinear q).continuous_on_pi⟩

omit [IsAlgClosed K] in
/-- `Sym.consCLM` agrees with `Sym.consLinear`. -/
@[simp]
theorem consCLM_apply (q : K) (c : Fin n → K) : consCLM 𝕜 q c = consLinear q c := (rfl)

/-- If the elementary symmetric coordinates of `w y` have derivative `w'` and `q y` has derivative
`q'`, those of `q y ::ₛ w y` have derivative
`u ↦ Sym.consLinear (q y) (w' u) + q' u • Sym.consDeriv (w y)`. -/
theorem hasFDerivAt_coeffEquiv_cons {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {q : E → K} {q' : E →L[𝕜] K} {w : E → Sym K n} {w' : E →L[𝕜] Fin n → K} {y : E}
    (hq : HasFDerivAt q q' y) (hw : HasFDerivAt (fun y ↦ coeffEquiv K n (w y)) w' y) :
    HasFDerivAt (fun y ↦ coeffEquiv K (n + 1) (q y ::ₛ w y))
      ((consCLM 𝕜 (q y)).comp w' + q'.smulRight (consDeriv (w y))) y := by
  -- `consLinear q` is affine in `q`, with slope the difference of its values at `1` and `0`
  have key (a : K) (c : Fin n → K) :
      consLinear a c = consLinear 0 c + a • (consLinear 1 c - consLinear 0 c) := by
    simp only [consLinear_apply]
    module
  have hs (c : Fin n → K) (a b : K) : (Fin.snoc c (a + b) : Fin (n + 1) → K) =
      Fin.snoc c a + Pi.single (Fin.last n) b := by
    funext k
    cases k using Fin.lastCases <;> simp [(Fin.castSucc_lt_last _).ne]
  have hD (s : Sym K n) : consDeriv s = consLinear 1 (coeffEquiv K n s) -
      consLinear 0 (coeffEquiv K n s) - Pi.single (Fin.last n) 1 := by
    have h := hs (coeffEquiv K n s) 0 1
    rw [zero_add] at h
    rw [consDeriv_def, h]
    simp only [consLinear_apply]
    module
  have h₀ := (consCLM 𝕜 (0 : K)).hasFDerivAt.comp y hw
  have h₁ := (consCLM 𝕜 (1 : K)).hasFDerivAt.comp y hw
  have h := h₀.add (hq.smul ((h₁.sub h₀).sub_const (Pi.single (Fin.last n) (1 : K))))
  refine (h.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun u ↦ ?_)
  · simp only [Pi.add_apply, Pi.smul_apply', Pi.sub_apply, Function.comp_apply, consCLM_apply, ← hD]
    rw [coeffEquiv_cons, consLinear_apply, zero_smul, sub_zero]
  · have hu := key (q y) (w' u)
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, consCLM_apply,
      Function.comp_apply, ContinuousLinearMap.smulRight_apply,
      Pi.sub_apply, ← hD]
    rw [hu, add_assoc]

/-- Along a curve of unordered tuples, adjoining a fixed point `q` applies `Sym.consLinear q` to the
derivative of the elementary symmetric coordinates. -/
theorem hasDerivAt_coeffEquiv_cons_const (q : K) {w : 𝕜 → Sym K n} {d : Fin n → K} {z : 𝕜}
    (hw : HasDerivAt (fun z ↦ coeffEquiv K n (w z)) d z) :
    HasDerivAt (fun z ↦ coeffEquiv K (n + 1) (q ::ₛ w z)) (consLinear q d) z :=
  (hasFDerivAt_coeffEquiv_cons (hasFDerivAt_const q z) hw.hasFDerivAt).hasDerivAt.congr_deriv
    (by simp)

/-- The derivative of the elementary symmetric coordinates of the unordered tuple of the values of
`x₁, …, xₙ` is `∑ xᵢ' • Sym.rootDeriv x i`. -/
theorem hasFDerivAt_coeffEquiv_ofFn {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {x : Fin n → E → K} {x' : Fin n → E →L[𝕜] K} {y : E}
    (hx : ∀ i, HasFDerivAt (x i) (x' i) y) :
    HasFDerivAt (fun y ↦ coeffEquiv K n (ofFn fun i ↦ x i y))
      (∑ i, (x' i).smulRight (rootDeriv (fun i ↦ x i y) i)) y := by
  induction n with
  | zero => exact hasFDerivAt_pi'.2 fun i ↦ i.elim0
  | succ n ih =>
    have hcons (y : E) : (fun i ↦ x i y) = Fin.cons (x 0 y) fun i : Fin n ↦ x i.succ y := by
      funext i
      cases i using Fin.cases <;> simp
    simp only [hcons, ofFn_cons]
    refine (hasFDerivAt_coeffEquiv_cons (hx 0) (ih fun i ↦ hx i.succ)).congr_fderiv
      (ContinuousLinearMap.ext fun u ↦ ?_)
    simp [Fin.sum_univ_succ, rootDeriv_cons_zero, rootDeriv_cons_succ, add_comm]

end Deriv

section Torus

variable {n : ℕ}

/-- The tangent space at the unordered tuple `Sym.ofFn x` of a product of `n` curves in `ℂ`, with
velocity `v i` at the point `x i`, in elementary symmetric coordinates. -/
def torusTangentSpace (x v : Fin n → ℂ) : Submodule ℝ (Fin n → ℂ) :=
  Submodule.span ℝ (Set.range fun i ↦ v i • rootDeriv x i)

/-- `Sym.torusTangentSpace x v` is the real span of the derivatives in the points `x i`, in the
directions `v i`. -/
theorem torusTangentSpace_def (x v : Fin n → ℂ) :
    torusTangentSpace x v = Submodule.span ℝ (Set.range fun i ↦ v i • rootDeriv x i) := (rfl)

/-- `Sym.torusTangentSpace` is the range of the derivative of the parametrization of a product of
curves. -/
theorem range_fderiv_coeffEquiv_ofFn {γ : Fin n → ℝ → ℂ} {τ : Fin n → ℝ}
    (hγ : ∀ i, DifferentiableAt ℝ (γ i) (τ i)) :
    (fderiv ℝ (fun t : Fin n → ℝ ↦ coeffEquiv ℂ n (ofFn fun i ↦ γ i (t i))) τ).range =
      torusTangentSpace (fun i ↦ γ i (τ i)) fun i ↦ deriv (γ i) (τ i) := by
  have h := hasFDerivAt_coeffEquiv_ofFn (x := fun i (t : Fin n → ℝ) ↦ γ i (t i)) fun i ↦
    (hγ i).hasDerivAt.hasFDerivAt.comp τ (hasFDerivAt_apply (𝕜 := ℝ) i τ)
  rw [h.fderiv, torusTangentSpace, ← Fintype.range_linearCombination]
  congr 1
  refine LinearMap.ext fun t ↦ ?_
  simp [Fintype.linearCombination_apply, ← Complex.coe_smul, smul_smul]

/-- The tangent space does not depend on the order of the curves. -/
theorem torusTangentSpace_comp_perm (x v : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    torusTangentSpace (x ∘ σ) (v ∘ σ) = torusTangentSpace x v := by
  simp only [torusTangentSpace, rootDeriv_comp_perm, Function.comp_apply]
  exact congrArg _ (σ.surjective.range_comp fun i ↦ v i • rootDeriv x i)

/-- Adjoining a curve with velocity `p` at `q` applies `Sym.consLinear q` to the tangent space and
adds the real line spanned by `p • Sym.consDeriv (Sym.ofFn x)`. -/
theorem torusTangentSpace_cons (q p : ℂ) (x v : Fin n → ℂ) :
    torusTangentSpace (Fin.cons q x) (Fin.cons p v) =
      Submodule.span ℝ {p • consDeriv (ofFn x)} ⊔
        (torusTangentSpace x v).map ((consLinear q).restrictScalars ℝ) := by
  rw [torusTangentSpace, torusTangentSpace, Submodule.map_span, ← Submodule.span_union,
    Fin.range_fin_succ, ← Set.range_comp, Set.singleton_union]
  congr 2
  · simp [rootDeriv_cons_zero]
  · congr 1
    funext i
    simp [Fin.tail, rootDeriv_cons_succ]

/-- The tangent space of the torus of two curves, in terms of their velocities. -/
theorem pairTangentSpace_eq_torusTangentSpace {a b : ℝ → ℂ} {s : ℝ} (ha : DifferentiableAt ℝ a s)
    (hb : DifferentiableAt ℝ b s) : TauCeti.pairTangentSpace a b s =
      torusTangentSpace ![a s, b s] ![deriv a s, deriv b s] := by
  have h₀ : rootDeriv ![a s, b s] 0 = ![b s, -1] := by
    funext k
    have h : (Finset.univ.erase 0 : Finset (Fin 2)) = {1} := by decide
    rw [rootDeriv_apply, h, Finset.prod_singleton]
    fin_cases k <;> simp [coeff_X, coeff_C]
  have h₁ : rootDeriv ![a s, b s] 1 = ![a s, -1] := by
    funext k
    have h : (Finset.univ.erase 1 : Finset (Fin 2)) = {0} := by decide
    rw [rootDeriv_apply, h, Finset.prod_singleton]
    fin_cases k <;> simp [coeff_X, coeff_C]
  rw [TauCeti.pairTangentSpace_eq_span ha hb, torusTangentSpace_def]
  congr 1
  ext y
  simp [Fin.exists_fin_two, h₀, h₁, eq_comm]

/-- At distinct points of immersed curves the tangent space has real dimension `n`. -/
theorem finrank_torusTangentSpace {x v : Fin n → ℂ} (hx : Function.Injective x)
    (hv : ∀ i, v i ≠ 0) : finrank ℝ (torusTangentSpace x v) = n := by
  have h := (linearIndependent_rootDeriv hx).units_smul fun i ↦ Units.mk0 (v i) (hv i)
  have h' := finrank_span_eq_card (h.restrict_scalars' ℝ)
  rwa [Fintype.card_fin] at h'

end Torus

end Sym
