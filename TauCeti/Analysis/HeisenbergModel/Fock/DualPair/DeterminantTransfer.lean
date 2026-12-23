/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.PosBlock
import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.CircleMean
import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.DeterminantPolarization

/-!
# Moving an identity of functionals to explicit products of determinants

Let `T` be a finite type of places. Fix bijections `j : m ⊕ l ≃ n` and `f : p ⊕ l ≃ b`, which give
signs `+1` on `m` and `p` and `-1` on `l`, and `e : p ⊕ a ≃ m`. The families in `U(n)^T` act on two
Fock spaces: with `U(a)^T` on that of `a × n` matrices, and with `U(b)^T` on that of `n × b`
matrices. For constant `p × m` matrices `η τ i`, `i : ι τ`, there are two products of determinants:

* `TauCeti.stackedDetProd e η`, in the variables of the first space: the product of the determinants
  of the `η τ i` stacked over the positive columns;
* `TauCeti.matchedPoly j f η`, in the variables of the second space.

Suppose that a family of continuous functionals on the first space is equivariant under `U(n)^T` and
invariant under `U(a)^T`, and that its values at one vector `v` are the values of a linear form on
polynomials at the translates of one matched polynomial. The main theorem moves this identity from
`v` to the explicit products: up to a number `κ` depending only on `v`, the functional at the
stacked product of `η` is the linear form at the matched polynomial of `η`, for all `η`.

The number `κ` comes from a circle mean, which reduces an invariant functional at any vector to its
value at the stacked product of the standard frame `(1 0)`. Both products transform by the same law
under the positive block `U(m)^T` of `U(n)^T`, so the identity holds for the unitary translates of
the frame. By polarization it holds for all `η`. The number `κ` may be zero.

## Main results

* `TauCeti.Fock.exists_forall_mul_apply_stackedDetProd_eq_apply_matchedPoly`: the identity for the
  explicit products of determinants.

## Attribution

Adapted from `New.Rows.exists_mul_apply_eq_apply_matchedPoly` and its auxiliary lemmas
`New.Rows.mul_apply_eq_apply_matchedPoly_unitary`, `New.Rows.frameTorus` and
`New.Rows.det_frameTorus` in `src/New/Determinant/Exchange/ExplicitMatching.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from <https://github.com/lsernau/grh-lean>. The source takes the infinite places of a
number field and a nonempty `a`, and only asserts that some polynomial can serve as the matched
polynomial of the standard frame.
-/

public section

open Matrix MvPolynomial Sum Function Real
open scoped MatrixGroups

namespace TauCeti.Fock

variable {T a b l m n p : Type*} [Fintype T] [DecidableEq T] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

omit [Fintype a] [DecidableEq a] [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] in
/-- The entries of the diagonal matrix with `z⁻¹ ^ 2` on `p` and `z⁻¹` on `a`, for
`e : p ⊕ a ≃ m`. -/
private noncomputable def frameTorus (e : p ⊕ a ≃ m) (z : Circle) : m → Circle :=
  Sum.elim (fun _ ↦ z⁻¹ ^ 2) (fun _ ↦ z⁻¹) ∘ e.symm

omit [Fintype a] [DecidableEq a] [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n] [Fintype p] [DecidableEq p] in
/-- The diagonal matrix of the circle mean is the positive block of `frameTorus`. -/
private theorem extend_eq_frameTorus (j : m ⊕ l ≃ n) (e : p ⊕ a ≃ m) (z : Circle) :
    extend (j ∘ inl ∘ e ∘ inr) (fun _ ↦ z⁻¹)
        (fun i ↦ if blockSigns j i = 1 then z⁻¹ ^ 2 else 1) =
      Sum.elim (frameTorus e z) 1 ∘ j.symm := by
  funext i
  obtain ⟨i, rfl⟩ := j.surjective i
  rcases i with i | i
  · obtain ⟨i, rfl⟩ := e.surjective i
    rcases i with i | i
    · rw [extend_apply' _ _ _ (by simp)]
      simp [frameTorus]
    · have h := (j.injective.comp (inl_injective.comp (e.injective.comp
        inr_injective))).extend_apply (fun _ ↦ z⁻¹)
          (fun i ↦ if blockSigns j i = 1 then z⁻¹ ^ 2 else 1) i
      simpa [frameTorus] using h
  · rw [extend_apply' _ _ _ (by simp)]
    simp

omit [DecidableEq a] [DecidableEq p] in
/-- The determinant of the diagonal matrix `frameTorus e z`. -/
private theorem det_diagTorus_frameTorus (e : p ⊕ a ≃ m) (z : Circle) :
    ((diagTorus (1 : m → ℤˣ) (frameTorus e z) : GL m ℂ) : Matrix m m ℂ).det =
      ((z⁻¹ : Circle) : ℂ) ^ (2 * Fintype.card p + Fintype.card a) := by
  rw [val_diagTorus, det_diagonal, ← e.prod_comp]
  simp [frameTorus, Fintype.prod_sum_type, pow_add, pow_mul]

omit [Fintype a] [DecidableEq a] [Fintype p] [DecidableEq p] in
/-- Multiplying the standard frame by `frameTorus e z` scales it by `z⁻¹ ^ 2`. -/
private theorem submatrix_one_mul_diagTorus (e : p ⊕ a ≃ m) (z : Circle) :
    (1 : Matrix m m ℂ).submatrix (e ∘ inl) id *
        ((diagTorus (1 : m → ℤˣ) (frameTorus e z) : GL m ℂ) : Matrix m m ℂ)ᵀ =
      (((z⁻¹ : Circle) : ℂ) ^ 2) • (1 : Matrix m m ℂ).submatrix (e ∘ inl) id := by
  rw [val_diagTorus, diagonal_transpose]
  ext i k
  obtain ⟨k, rfl⟩ := e.surjective k
  rcases k with k | k <;> simp [frameTorus, Matrix.one_apply]

omit [DecidableEq T] [Fintype l] [DecidableEq l] [Fintype m] [Fintype n] [DecidableEq n] in
/-- The product of stacked determinants of the standard frame, placed in the positive columns, is a
product of powers of minors. -/
private theorem rename_stackedDetProd_submatrix_one {ι : T → Type*} [∀ τ, Fintype (ι τ)]
    (j : m ⊕ l ≃ n) (e : p ⊕ a ≃ m) :
    rename (Prod.map id (Prod.map id (j ∘ inl))) (stackedDetProd e fun τ (_ : ι τ) ↦
        (1 : Matrix m m ℂ).submatrix (e ∘ inl) id) =
      ∏ τ, (variableMinor τ id (j ∘ inl ∘ e ∘ inr) : MvPolynomial (T × a × n) ℂ) ^
        Fintype.card (ι τ) := by
  have h (τ : T) : stackedDetAt τ ((1 : Matrix m m ℂ).submatrix (e ∘ inl) id) e =
      variableMinor τ id (e ∘ inr) := stackedDetAt_submatrix_one e.toEmbedding τ
  simp only [stackedDetProd_def, h, Finset.prod_const, Finset.card_univ, map_prod, map_pow]
  refine Finset.prod_congr rfl fun τ _ ↦ congrArg (· ^ _) ?_
  simp only [variableMinor_def, mvPolynomialMinor_eq_det_submatrix, AlgHom.map_det]
  congr 1
  ext
  simp [mvPolynomialX_apply]

/-- Translating a functional by the positive block of `k`, at the product for the standard frame,
moves `k` to the frame, at the cost of a power of the determinants of `k`. -/
private theorem apply_posBlockHom_eq_apply_stackedDetProd {ι : T → Type*} [∀ τ, Fintype (ι τ)]
    {γ : T → ℤ} (j : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
    {ℓ : (T → unitaryGroup (blockSigns j)) →
      FockSpace (blockSign T (pairSigns (1 : a → ℤˣ) (blockSigns j))) →L[ℂ] ℂ}
    (hℓ : ∀ g x w, ℓ g (piPairWeil 1 (blockSigns j) T γ 0 x w) = ℓ (g * x.2) w)
    (k : T → unitaryGroup (1 : m → ℤˣ)) :
    ℓ (fun τ ↦ posBlockHom j (k τ)) (polyVector _
        (∏ τ, variableMinor τ id (j ∘ inl ∘ e ∘ inr) ^ Fintype.card (ι τ))) =
      (∏ τ, ((k τ : GL m ℂ) : Matrix m m ℂ).det ^ Fintype.card (ι τ))⁻¹ *
        ℓ 1 (polyVector _ (rename (Prod.map id (Prod.map id (j ∘ inl)))
          (stackedDetProd e fun τ (_ : ι τ) ↦
            (1 : Matrix m m ℂ).submatrix (e ∘ inl) id * ((k τ : GL m ℂ) : Matrix m m ℂ)ᵀ))) := by
  have h := congrArg (ℓ 1) (piPairWeil_posBlockHom_polyVector_stackedDetProd j γ 0 e
    (fun τ (_ : ι τ) ↦
      (1 : Matrix m m ℂ).submatrix (e ∘ inl) id * ((k τ : GL m ℂ) : Matrix m m ℂ)ᵀ) 1 k)
  have h_cancel (τ : T) : (1 : Matrix m m ℂ).submatrix (e ∘ inl) id *
      ((k τ : GL m ℂ) : Matrix m m ℂ)ᵀ * (((k τ : GL m ℂ)⁻¹ : GL m ℂ) : Matrix m m ℂ)ᵀ =
        (1 : Matrix m m ℂ).submatrix (e ∘ inl) id := by
    rw [Matrix.mul_assoc, ← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      transpose_one, Matrix.mul_one]
  simp only [h_cancel, rename_stackedDetProd_submatrix_one] at h
  rw [hℓ, one_mul, map_smul, smul_eq_mul] at h
  rw [h]
  congr 1
  simp [_root_.zpow_neg, Finset.prod_inv_distrib]

omit [DecidableEq a] in
/-- The integrand of the circle mean is constant: the matched polynomial of the frame translated by
`k * frameTorus e z` is a power of `z` times that of the frame translated by `k`. -/
private theorem pow_mul_apply_posBlockHom_mul_diagTorus {ι : T → Type*} [∀ τ, Fintype (ι τ)]
    {γ : T → ℤ} (hγ : ∀ τ, γ τ = Fintype.card l - Fintype.card (ι τ))
    (j : m ⊕ l ≃ n) (f : p ⊕ l ≃ b) (e : p ⊕ a ≃ m) {V : Type*}
    {v : V} {ℓ : (T → unitaryGroup (blockSigns j)) → V → ℂ}
    {ℓ' : MvPolynomial (T × n × b) ℂ →ₗ[ℂ] ℂ}
    (h_match : ∀ (x : T → unitaryGroup (blockSigns j)) (Q : MvPolynomial (T × n × b) ℂ),
      piPairWeil (blockSigns j) (blockSigns f) T γ 0 (x, 1) (polyVector _
        (matchedPoly j f fun τ (_ : ι τ) ↦ (1 : Matrix m m ℂ).submatrix (e ∘ inl) id)) =
          polyVector _ Q →
      ℓ x v = ℓ' Q)
    (k : T → unitaryGroup (1 : m → ℤˣ)) (z : Circle) :
    ((z⁻¹ : Circle) : ℂ) ^ (Fintype.card a * ∑ τ, Fintype.card (ι τ)) *
        ℓ (fun τ ↦ posBlockHom j (k τ * diagTorus 1 (frameTorus e z))) v =
      (∏ τ, ((k τ : GL m ℂ) : Matrix m m ℂ).det ^ Fintype.card (ι τ))⁻¹ *
        ℓ' (matchedPoly j f fun τ (_ : ι τ) ↦
          (1 : Matrix m m ℂ).submatrix (e ∘ inl) id * ((k τ : GL m ℂ) : Matrix m m ℂ)ᵀ) := by
  have h_frame (τ : T) : (1 : Matrix m m ℂ).submatrix (e ∘ inl) id *
      (((k τ * diagTorus 1 (frameTorus e z) : unitaryGroup (1 : m → ℤˣ)) : GL m ℂ) :
        Matrix m m ℂ)ᵀ = (((z⁻¹ : Circle) : ℂ) ^ 2) •
          ((1 : Matrix m m ℂ).submatrix (e ∘ inl) id * ((k τ : GL m ℂ) : Matrix m m ℂ)ᵀ) := by
    rw [Subgroup.coe_mul, Units.val_mul, transpose_mul, ← Matrix.mul_assoc,
      submatrix_one_mul_diagTorus, Matrix.smul_mul]
  have h_law := piPairWeil_posBlockHom_polyVector_matchedPoly j γ 0 f
    (fun τ (_ : ι τ) ↦ (1 : Matrix m m ℂ).submatrix (e ∘ inl) id)
    (fun τ ↦ k τ * diagTorus 1 (frameTorus e z))
  simp only [h_frame, matchedPoly_smul, ← map_smul] at h_law
  rw [h_match _ _ h_law, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc]
  congr 1
  simp only [hγ, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  have hk := GeneralLinearGroup.det_ne_zero (k τ : GL m ℂ)
  rw [Subgroup.coe_mul, Units.val_mul, det_mul, det_diagTorus_frameTorus,
    show (Fintype.card l - Fintype.card (ι τ) - Fintype.card l : ℤ) = -Fintype.card (ι τ) by ring,
    _root_.zpow_neg, zpow_natCast]
  field_simp [hk]
  ring

/-- The transfer identity for the unitary translates of the standard frame. -/
private theorem mul_apply_eq_apply_matchedPoly_unitary {ι : T → Type*} [∀ τ, Fintype (ι τ)]
    {γ : T → ℤ} (hγ : ∀ τ, γ τ = Fintype.card l - Fintype.card (ι τ))
    (j : m ⊕ l ≃ n) (f : p ⊕ l ≃ b) (e : p ⊕ a ≃ m)
    {v : FockSpace (blockSign T (pairSigns (1 : a → ℤˣ) (blockSigns j)))} {κ : ℂ}
    (hκ : ∀ ℓ : FockSpace (blockSign T (pairSigns (1 : a → ℤˣ) (blockSigns j))) →L[ℂ] ℂ,
      (∀ u w, ℓ (piPairWeil 1 (blockSigns j) T γ 0 (u, 1) w) = ℓ w) →
      κ * ℓ (polyVector _ (∏ τ, variableMinor τ id (j ∘ inl ∘ e ∘ inr) ^ Fintype.card (ι τ))) =
        (2 * π)⁻¹ • ∫ θ : ℝ in 0..2 * π,
          ((Circle.exp θ)⁻¹ : ℂ) ^ (Fintype.card a * ∑ τ, Fintype.card (ι τ)) *
            ℓ (piPairWeil 1 (blockSigns j) T γ 0
              (fun _ ↦ diagTorus 1 fun _ ↦ (Circle.exp θ)⁻¹,
                fun _ ↦ diagTorus (blockSigns j)
                  (extend (j ∘ inl ∘ e ∘ inr) (fun _ ↦ (Circle.exp θ)⁻¹)
                    fun i ↦ if blockSigns j i = 1 then (Circle.exp θ)⁻¹ ^ 2 else 1)) v))
    {ℓ : (T → unitaryGroup (blockSigns j)) →
      FockSpace (blockSign T (pairSigns (1 : a → ℤˣ) (blockSigns j))) →L[ℂ] ℂ}
    {ℓ' : MvPolynomial (T × n × b) ℂ →ₗ[ℂ] ℂ}
    (hℓ : ∀ g x w, ℓ g (piPairWeil 1 (blockSigns j) T γ 0 x w) = ℓ (g * x.2) w)
    (h_match : ∀ (x : T → unitaryGroup (blockSigns j)) (Q : MvPolynomial (T × n × b) ℂ),
      piPairWeil (blockSigns j) (blockSigns f) T γ 0 (x, 1) (polyVector _
        (matchedPoly j f fun τ (_ : ι τ) ↦ (1 : Matrix m m ℂ).submatrix (e ∘ inl) id)) =
          polyVector _ Q →
      ℓ x v = ℓ' Q)
    (k : T → unitaryGroup (1 : m → ℤˣ)) :
    κ * ℓ 1 (polyVector _ (rename (Prod.map id (Prod.map id (j ∘ inl)))
        (stackedDetProd e fun τ (_ : ι τ) ↦
          (1 : Matrix m m ℂ).submatrix (e ∘ inl) id * ((k τ : GL m ℂ) : Matrix m m ℂ)ᵀ))) =
      ℓ' (matchedPoly j f fun τ (_ : ι τ) ↦
        (1 : Matrix m m ℂ).submatrix (e ∘ inl) id * ((k τ : GL m ℂ) : Matrix m m ℂ)ᵀ) := by
  let D : ℂ := ∏ τ, ((k τ : GL m ℂ) : Matrix m m ℂ).det ^ Fintype.card (ι τ)
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun τ _ ↦
    pow_ne_zero _ (GeneralLinearGroup.det_ne_zero (k τ : GL m ℂ))
  have h := hκ (ℓ fun τ ↦ posBlockHom j (k τ)) fun u w ↦ by rw [hℓ, mul_one]
  have h_int (θ : ℝ) : ((Circle.exp θ)⁻¹ : ℂ) ^ (Fintype.card a * ∑ τ, Fintype.card (ι τ)) *
      ℓ (fun τ ↦ posBlockHom j (k τ)) (piPairWeil 1 (blockSigns j) T γ 0
        (fun _ ↦ diagTorus 1 fun _ ↦ (Circle.exp θ)⁻¹,
          fun _ ↦ diagTorus (blockSigns j)
            (extend (j ∘ inl ∘ e ∘ inr) (fun _ ↦ (Circle.exp θ)⁻¹)
              fun i ↦ if blockSigns j i = 1 then (Circle.exp θ)⁻¹ ^ 2 else 1)) v) =
      D⁻¹ * ℓ' (matchedPoly j f fun τ (_ : ι τ) ↦
        (1 : Matrix m m ℂ).submatrix (e ∘ inl) id * ((k τ : GL m ℂ) : Matrix m m ℂ)ᵀ) := by
    rw [hℓ, extend_eq_frameTorus, ← posBlockHom_diagTorus,
      ← pow_mul_apply_posBlockHom_mul_diagTorus (ℓ := fun g ↦ ℓ g) hγ j f e h_match k,
      Circle.coe_inv]
    congr 3
    funext τ
    exact (map_mul (posBlockHom j) _ _).symm
  simp only [h_int, intervalIntegral.integral_const, sub_zero, smul_smul] at h
  rw [inv_mul_cancel₀ (by positivity), one_smul, apply_posBlockHom_eq_apply_stackedDetProd j e hℓ k,
    mul_left_comm] at h
  exact mul_left_cancel₀ (inv_ne_zero hD) h

/-- **Transfer to explicit products of determinants.** Let `f : p ⊕ l ≃ b`, `j : m ⊕ l ≃ n` and
`e : p ⊕ a ≃ m`, and let `γ τ = card l - card (ι τ)`. Let `Q₀` be the matched polynomial of the
standard frame `(1 0)`. For every Fock vector `v` there is a number `κ` with the following property.
Let `ℓ g`, for `g ∈ U(n)^T`, be continuous functionals and `ℓ'` a linear form on polynomials with

* `ℓ g (ω(u, h) w) = ℓ (g h) w` for the action `ω` of `U(a)^T × U(n)^T`;
* `ℓ x v = ℓ' Q` whenever `x ∈ U(n)^T` carries the Fock vector of `Q₀` to that of `Q`.

Then `κ * ℓ 1` at the Fock vector of `stackedDetProd e η` is `ℓ' (matchedPoly j f η)`, for all
families `η` of `p × m` matrices. -/
theorem exists_forall_mul_apply_stackedDetProd_eq_apply_matchedPoly {ι : T → Type*}
    [∀ τ, Fintype (ι τ)] {γ : T → ℤ} (hγ : ∀ τ, γ τ = Fintype.card l - Fintype.card (ι τ))
    (j : m ⊕ l ≃ n) (f : p ⊕ l ≃ b) (e : p ⊕ a ≃ m)
    (v : FockSpace (blockSign T (pairSigns (1 : a → ℤˣ) (blockSigns j)))) :
    ∃ κ : ℂ, ∀ (ℓ : (T → unitaryGroup (blockSigns j)) →
        FockSpace (blockSign T (pairSigns (1 : a → ℤˣ) (blockSigns j))) →L[ℂ] ℂ)
        (ℓ' : MvPolynomial (T × n × b) ℂ →ₗ[ℂ] ℂ),
      (∀ g x w, ℓ g (piPairWeil 1 (blockSigns j) T γ 0 x w) = ℓ (g * x.2) w) →
      (∀ (x : T → unitaryGroup (blockSigns j)) (Q : MvPolynomial (T × n × b) ℂ),
        piPairWeil (blockSigns j) (blockSigns f) T γ 0 (x, 1) (polyVector _
          (matchedPoly j f fun τ (_ : ι τ) ↦ (1 : Matrix m m ℂ).submatrix (e ∘ inl) id)) =
            polyVector _ Q →
        ℓ x v = ℓ' Q) →
      ∀ η : (τ : T) → ι τ → Matrix p m ℂ,
        κ * ℓ 1 (polyVector _ (rename (Prod.map id (Prod.map id (j ∘ inl)))
          (stackedDetProd e η))) = ℓ' (matchedPoly j f η) := by
  obtain ⟨κ, hκ⟩ := exists_forall_mul_map_polyVector_eq_circle_mean (blockSigns j)
    (j ∘ inl ∘ e ∘ inr) (by simp) (fun τ ↦ Fintype.card (ι τ)) (by simpa using hγ) v
  refine ⟨κ, fun ℓ ℓ' hℓ h_match η ↦ ?_⟩
  -- Both sides are linear in the two products, so polarization reduces to unitary translates.
  obtain ⟨c, h₁, h₂⟩ := (Embedding.inl.trans e.toEmbedding
    ).exists_stackedDetProd_matchedPoly_eq_sum_unitary e j f η
  rw [h₁, h₂]
  simp only [map_finsuppSum, map_smul, Finsupp.mul_sum, mul_smul_comm]
  refine Finsupp.sum_congr fun u _ ↦ congrArg (c u • ·) ?_
  let k (τ : T) : unitaryGroup (1 : m → ℤˣ) :=
    (unitaryEquivOfEq (unitaryGroup_one (ι := m))).symm (u τ)
  have hk (τ : T) : ((k τ : GL m ℂ) : Matrix m m ℂ) = u τ := coe_unitaryEquivOfEq_symm _ _
  have h := mul_apply_eq_apply_matchedPoly_unitary hγ j f e hκ hℓ h_match k
  simp only [hk] at h
  exact h

end TauCeti.Fock
