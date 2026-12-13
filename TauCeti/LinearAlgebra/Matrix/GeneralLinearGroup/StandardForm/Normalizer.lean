/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.LeftMultipliers
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.Permutation
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.StandardForm
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Corner.Conjugation
import TauCeti.LinearAlgebra.Matrix.IdealEntries

/-!
# Left multipliers and conjugation stabilizer of the standard-form value

Let `A` be a commutative ring, `I` an ideal of `A`, `n ≥ 1` and `κ : GL_n(A, I) → C` a
homomorphism satisfying the hypotheses of `Ideal.StandardForm.value_eq_value`, so that the value
function `f = Ideal.standardFormValue I κ` on `GL (n + 1) A` is computed by any standard form.
Following Bass, Milnor and Serre, this file studies two subgroups attached to `f`:

* the conjugation stabilizer `N` of `f` in `GL (n + 1) A`, the matrices `g` with
  `f (g x g⁻¹) = f x` for every `x`, that is `Function.conjStabilizer`;
* when `C` is a group, the left multipliers `H` of `f` in `GL_{n+1}(A, I)`, the matrices `h` with
  `f (h x) = f h * f x` for every `x`, that is `OneHom.leftMultipliers` of
  `Ideal.standardFormValueOneHom`.

The first part of the file shows that, for `n ≥ 2`, `N` contains the elementary matrices
`e_{i,j}(c)` off the first column and the last row, that is with `j ≠ 0` and `i ≠ n`, for any
`c ∈ A`. These include the elementary generators used by Bass, Milnor and Serre in the proof of
their Lemma 9.4; its diagonal generators are not treated here. Except at the corner `e_{0,n}(c)`,
a commutator of two others, conjugation carries a standard form to a standard form with the same
value. For the first-row and last-column elementary matrices this uses that `κ` kills the
elementary matrices at level `I`, which follows from the hypotheses on `κ`
(`Ideal.map_eq_one_of_coe_eq_transvectionUnit`).

The second part concerns `H`. The value function is multiplicative on `GL_{n+1}(A, I)` exactly
when `H` is the whole group. `N` normalizes `H`, and a left corner matrix `L(a, y)` of
`GL_{n+1}(A, I)` lies in `H` when `κ a = 1`, and for every `a` when every matrix of
`GL_{n+1}(A, I)` has a standard form. Suppose that `N` contains the signed cyclic permutation
matrix `σ = TauCeti.signedCycleGL n`, for instance that `N` contains the elementary subgroup. Then
`H` contains `e_{n,0}(t)`, which `σ⁻¹` conjugates to the left corner matrix `e_{0,1}(-t)`. If
moreover every matrix of `GL_{n+1}(A, I)` has a standard form, `H` contains
`R(b, p) = R(1, p b⁻¹) R(b, 0)`, where `R(1, p b⁻¹)` is a left corner matrix and `σ` conjugates
`R(b, 0)` to `L(b, 0)`. Then the three factors of each standard form `L(a, y) e_{n,0}(t) R(b, p)`
lie in `H`, so `H` is the whole group.

## Main definitions

* `Ideal.standardFormValueOneHom`: the value function on `GL_{n+1}(A, I)`, as a map preserving
  `1`.
* `Ideal.standardFormValueHom`: the value function on `GL_{n+1}(A, I)`, as a homomorphism, when
  every matrix of `GL_{n+1}(A, I)` has a standard form and `N` contains the signed cyclic
  permutation matrix (Corollary 9.3).

## Main results

* `Ideal.map_eq_one_of_coe_eq_transvectionUnit`: `κ` kills the elementary matrices at level `I`.
* `Ideal.transvectionUnit_mem_conjStabilizer`: for `n ≥ 2`, the elementary matrices off the first
  column and the last row lie in `N` (cases of Lemma 9.4).
* `Ideal.leftCornerGL_mem_leftMultipliers`, `Ideal.mem_leftMultipliers_of_forall_apply_last`,
  `Ideal.leftCornerGL_mem_leftMultipliers_of_map_eq_one`: the left corner matrices at level `I`
  are left multipliers (Lemma 9.1 a)).
* `Ideal.mul_mul_inv_mem_leftMultipliers`: `N` normalizes `H` (Lemma 9.1 b)).
* `Ideal.leftMultipliers_standardFormValueOneHom_eq_top`: if every matrix of `GL_{n+1}(A, I)`
  has a standard form and `N` contains the signed cyclic permutation matrix, then `H` is the whole
  group (Lemma 9.2).

## References

* H. Bass, J. Milnor, J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS **33** (1967), §9.
-/

public section

open Matrix Function

variable {A : Type*} [CommRing A]

namespace Ideal

open TauCeti

variable {n : ℕ} [NeZero n] (I : Ideal A)

section Stabilizer

variable {C : Type*} [MulOneClass C]
  (κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C)
  (hrel : ∀ t ∈ I, ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
    I.OrientedRel 0 t ((x : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)
      ((x' : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) → κ x = κ x')
  (hconj : ∀ e ∈ elementarySubgroup (Fin n) A,
    ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
      (x' : GL (Fin n) A) = e * x * e⁻¹ → κ x' = κ x)

/-- Under the hypotheses of `Ideal.StandardForm.value_eq_value`, the value function on
`GL_{n+1}(A, I)`, as a map preserving `1`. -/
noncomputable def standardFormValueOneHom :
    OneHom (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker C where
  toFun g := I.standardFormValue κ g
  map_one' := by simpa using standardFormValue_one κ hrel hconj

@[simp]
theorem standardFormValueOneHom_apply
    (g : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker) :
    I.standardFormValueOneHom κ hrel hconj g = I.standardFormValue κ g :=
  (rfl)

variable {I κ}

/-! ### Matrices preserving the values -/

include hrel hconj in
/-- A subgroup of `GL_{n+1}(A)` lies in the conjugation stabilizer of the value function as soon as
conjugation by each of its elements carries each standard form to a standard form with the same
value. -/
theorem le_conjStabilizer_of_exists_value_eq {K : Subgroup (GL (Fin (n + 1)) A)}
    (h : ∀ g ∈ K, ∀ x (s : I.StandardForm x),
      ∃ s' : I.StandardForm (g * x * g⁻¹), s'.value κ = s.value κ) :
    K ≤ conjStabilizer (I.standardFormValue κ) := by
  refine fun g hg ↦ mem_conjStabilizer_iff.2 fun x ↦ ?_
  rcases isEmpty_or_nonempty (I.StandardForm x) with hx | hx
  · rw [standardFormValue_of_isEmpty κ hx, standardFormValue_of_isEmpty κ]
    refine ⟨fun s ↦ ?_⟩
    obtain ⟨s', -⟩ := h _ (K.inv_mem hg) _ s
    exact hx.false ((by group : g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x) ▸ s')
  · obtain ⟨s⟩ := hx
    obtain ⟨s', hs'⟩ := h g hg x s
    rw [standardFormValue_eq_value κ hrel hconj s', standardFormValue_eq_value κ hrel hconj s, hs']

include hconj in
/-- Conjugation by an interior elementary matrix `e_{i,j}(r)`, whose two indices differ from `0` and
from the last index, carries a standard form `L(a, y) e_{n,0}(t) R(b, p)` to a standard form with
the same value: `e_{i,j}(r)` commutes with `e_{n,0}(t)` and is an elementary matrix inside each
corner, so the conjugate is `L(e a e⁻¹, e y) e_{n,0}(t) R(e' b e'⁻¹, p e'⁻¹)` for elementary
matrices `e` and `e'` of size `n`, and `κ` is invariant under conjugation by them. -/
theorem StandardForm.exists_value_eq_transvectionUnit_conj {i j : Fin (n + 1)} (hij : i ≠ j)
    (hi₀ : i ≠ 0) (hj₀ : j ≠ 0) (hi : i ≠ Fin.last n) (hj : j ≠ Fin.last n) (r : A)
    {x : GL (Fin (n + 1)) A} (s : I.StandardForm x) :
    ∃ s' : I.StandardForm (transvectionUnit hij r * x * (transvectionUnit hij r)⁻¹),
      s'.value κ = s.value κ := by
  obtain ⟨i₁, rfl⟩ := Fin.exists_castSucc_eq.2 hi
  obtain ⟨j₁, rfl⟩ := Fin.exists_castSucc_eq.2 hj
  obtain ⟨i₂, hi₂⟩ := Fin.exists_succ_eq.2 hi₀
  obtain ⟨j₂, hj₂⟩ := Fin.exists_succ_eq.2 hj₀
  have h₁ : i₁ ≠ j₁ := fun h ↦ hij (congrArg Fin.castSucc h)
  have h₂ : i₂ ≠ j₂ := fun h ↦ hij (by rw [← hi₂, ← hj₂, h])
  have eL : transvectionUnit hij r * leftCornerGL (s.a : GL (Fin n) A) s.y *
      (transvectionUnit hij r)⁻¹ = leftCornerGL (transvectionUnit h₁ r * (s.a : GL (Fin n) A) *
        (transvectionUnit h₁ r)⁻¹)
        ((transvectionUnit h₁ r : Matrix (Fin n) (Fin n) A) *ᵥ s.y) := by
    rw [transvectionUnit_castSucc_eq_leftCornerGL h₁, leftCornerGL_mul_leftCornerGL_mul_inv]
  have eR : transvectionUnit hij r * rightCornerGL (s.b : GL (Fin n) A) s.p *
      (transvectionUnit hij r)⁻¹ = rightCornerGL (transvectionUnit h₂ r * (s.b : GL (Fin n) A) *
        (transvectionUnit h₂ r)⁻¹) (s.p ᵥ* (((transvectionUnit h₂ r)⁻¹ : GL (Fin n) A) :
          Matrix (Fin n) (Fin n) A)) := by
    rw [transvectionUnit_congr hij ((Fin.succ_injective n).ne h₂) hi₂.symm hj₂.symm,
      transvectionUnit_succ_eq_rightCornerGL h₂, rightCornerGL_mul_rightCornerGL_mul_inv]
  have hε : transvectionUnit hij r * transvectionUnit Fin.last_pos'.ne' s.t *
      (transvectionUnit hij r)⁻¹ = transvectionUnit Fin.last_pos'.ne' s.t := by
    rw [(commute_transvectionUnit hij Fin.last_pos'.ne' (Fin.castSucc_ne_last j₁) hi₀.symm r
      s.t).eq, mul_inv_cancel_right]
  refine ⟨⟨⟨_, (MonoidHom.normal_ker _).conj_mem _ s.a.property (transvectionUnit h₁ r)⟩,
    (transvectionUnit h₁ r : Matrix (Fin n) (Fin n) A) *ᵥ s.y, s.t,
    ⟨_, (MonoidHom.normal_ker _).conj_mem _ s.b.property (transvectionUnit h₂ r)⟩,
    s.p ᵥ* (((transvectionUnit h₂ r)⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A),
    Matrix.mulVec_apply_mem_left _ s.y_mem, s.t_mem, Matrix.vecMul_apply_mem_right _ s.p_mem,
    ?_⟩, ?_⟩
  · conv_rhs => rw [← s.mul_eq]
    rw [← conj_mul, ← conj_mul, eL, hε, eR]
  · rw [StandardForm.value_def, StandardForm.value_def]
    exact congr_arg₂ (· * ·) (hconj _ (transvectionUnit_mem_elementarySubgroup h₁ r) _ _ rfl)
      (hconj _ (transvectionUnit_mem_elementarySubgroup h₂ r) _ _ rfl)

include hrel in
/-- `κ` kills the elementary matrices of the first row at level `I`: for `t = 0` the oriented
relation at the first index relates `e_{0,j}(c)` to the identity. -/
theorem map_eq_one_of_coe_eq_transvectionUnit_row_zero {j : Fin n} (hj : 0 ≠ j) {c : A}
    (x : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker)
    (hx : (x : GL (Fin n) A) = transvectionUnit hj c) : κ x = 1 := by
  refine (hrel 0 I.zero_mem x 1 <| orientedRel_def.2 ⟨Matrix.single 0 j c,
    by rw [Matrix.single_apply_of_col_ne _ _ hj.symm]; exact I.zero_mem, ?_, ?_⟩).trans (map_one κ)
  · rw [hx, coe_transvectionUnit_eq_one_add_single]
    ext k l
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.single_apply]
    split_ifs with h
    · rw [Pi.mulSingle_eq_of_ne (h.2 ▸ hj.symm), mul_one]
    · rw [zero_mul]
  · ext k l
    simp only [Matrix.add_apply, Matrix.diagonal_mul, OneMemClass.coe_one, Units.val_one,
      add_eq_left]
    rcases eq_or_ne k 0 with rfl | hk
    · rw [Pi.mulSingle_eq_same, zero_mul]
    · rw [Matrix.single_apply_of_row_ne hk.symm, mul_zero]

include hrel in
/-- `κ` kills the elementary matrices of the first column at level `I`: for `t = 0` the oriented
relation at the first index relates the identity to `e_{i,0}(c)`. -/
theorem map_eq_one_of_coe_eq_transvectionUnit_col_zero {i : Fin n} (hi : i ≠ 0) {c : A}
    (x : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker)
    (hx : (x : GL (Fin n) A) = transvectionUnit hi c) : κ x = 1 := by
  refine ((hrel 0 I.zero_mem 1 x <| orientedRel_def.2 ⟨Matrix.single i 0 c,
    by rw [Matrix.single_apply_of_row_ne hi]; exact I.zero_mem, ?_, ?_⟩).symm.trans (map_one κ))
  · ext k l
    simp only [Matrix.add_apply, Matrix.mul_diagonal, OneMemClass.coe_one, Units.val_one,
      add_eq_left]
    rcases eq_or_ne l 0 with rfl | hl
    · rw [Pi.mulSingle_eq_same, mul_zero]
    · rw [Matrix.single_apply_of_col_ne _ _ hl.symm, zero_mul]
  · rw [hx, coe_transvectionUnit_eq_one_add_single]
    ext k l
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.single_apply]
    split_ifs with h
    · rw [Pi.mulSingle_eq_of_ne (h.1 ▸ hi), one_mul]
    · rw [mul_zero]

include hrel hconj in
/-- **`κ` kills the elementary matrices at level `I`.** The elementary matrices of the first row
and column are killed by `Ideal.map_eq_one_of_coe_eq_transvectionUnit_row_zero` and
`Ideal.map_eq_one_of_coe_eq_transvectionUnit_col_zero`, and every other elementary matrix
`e_{i,j}(c)` is the commutator of `e_{i,0}(c)` with `e_{0,j}(1)`, on which `κ` is trivial by its
invariance under conjugation. -/
theorem map_eq_one_of_coe_eq_transvectionUnit {i j : Fin n} (hij : i ≠ j) {c : A}
    (x : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker)
    (hx : (x : GL (Fin n) A) = transvectionUnit hij c) : κ x = 1 := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact map_eq_one_of_coe_eq_transvectionUnit_row_zero hrel hij x hx
  rcases eq_or_ne j 0 with rfl | hj
  · exact map_eq_one_of_coe_eq_transvectionUnit_col_zero hrel hij x hx
  have hc : c ∈ I := by
    have := (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).1 x.property i j
    rwa [hx, coe_transvectionUnit_apply_same, Matrix.one_apply_ne hij, sub_zero] at this
  have hX : transvectionUnit hi c ∈
      (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker := by
    rw [MonoidHom.mem_ker, map_transvectionUnit, Ideal.Quotient.eq_zero_iff_mem.2 hc,
      transvectionUnit_zero]
  have hY := (MonoidHom.normal_ker _).conj_mem _ (inv_mem hX) (transvectionUnit hj.symm 1)
  have hcomm := commutatorElement_transvectionUnit hi hj.symm hij c 1
  rw [mul_one] at hcomm
  have hxXY : x = ⟨_, hX⟩ * ⟨_, hY⟩ := Subtype.ext <| by
    rw [hx, ← hcomm, commutatorElement_def]
    simp only [Subgroup.coe_mul, mul_assoc]
  have hX₁ := map_eq_one_of_coe_eq_transvectionUnit_col_zero hrel hi ⟨_, hX⟩ rfl
  rw [hxXY, map_mul, hX₁, one_mul,
    hconj _ (transvectionUnit_mem_elementarySubgroup hj.symm 1) ⟨_, inv_mem hX⟩ ⟨_, hY⟩ rfl]
  calc κ ⟨_, inv_mem hX⟩ = κ ⟨_, inv_mem hX⟩ * κ ⟨_, hX⟩ := by rw [hX₁, mul_one]
    _ = 1 := by
      rw [← map_mul, ← map_one κ]
      exact congr_arg κ (Subtype.ext (inv_mul_cancel _))

include hconj in
/-- If `κ` kills the elementary matrices at level `I`, conjugation by the first-row elementary
matrix `e_{0,j}(r)`, for an index `j` other than `0` and the last index and for any `r ∈ A`,
carries a standard form `L(a, y) e_{n,0}(t) R(b, p)` to a standard form with the same value: the
conjugate of `e_{n,0}(t)` is `e_{n,0}(t) e_{n,j}(-t r)`, and `e_{n,j}(-t r)` is absorbed into the
right corner matrix. -/
theorem StandardForm.exists_value_eq_transvectionUnit_zero_conj
    (hkill : ∀ {i j : Fin n} (hij : i ≠ j) {c : A}
      (x : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker),
        (x : GL (Fin n) A) = transvectionUnit hij c → κ x = 1)
    {j : Fin (n + 1)} (hj₀ : 0 ≠ j) (hj : j ≠ Fin.last n) (r : A) {x : GL (Fin (n + 1)) A}
    (s : I.StandardForm x) :
    ∃ s' : I.StandardForm (transvectionUnit hj₀ r * x * (transvectionUnit hj₀ r)⁻¹),
      s'.value κ = s.value κ := by
  obtain ⟨j₁, rfl⟩ := Fin.exists_castSucc_eq.2 hj
  obtain ⟨j₂, hj₂⟩ := Fin.exists_succ_eq.2 hj₀.symm
  obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 (Fin.last_pos' (n := n)).ne'
  have h₁ : (0 : Fin n) ≠ j₁ := fun h ↦ hj₀ (by rw [← h, Fin.castSucc_zero])
  have hkj : k ≠ j₂ := fun h ↦ Fin.castSucc_ne_last j₁ (by rw [← hj₂, ← hk, h])
  have hr : -(s.t * r) ∈ I := I.neg_mem (I.mul_mem_right _ s.t_mem)
  have hkI : transvectionUnit hkj (-(s.t * r)) ∈
      (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker := by
    rw [MonoidHom.mem_ker, map_transvectionUnit, Ideal.Quotient.eq_zero_iff_mem.2 hr,
      transvectionUnit_zero]
  have eL : transvectionUnit hj₀ r * leftCornerGL (s.a : GL (Fin n) A) s.y *
      (transvectionUnit hj₀ r)⁻¹ = leftCornerGL (transvectionUnit h₁ r * (s.a : GL (Fin n) A) *
        (transvectionUnit h₁ r)⁻¹)
        ((transvectionUnit h₁ r : Matrix (Fin n) (Fin n) A) *ᵥ s.y) := by
    rw [transvectionUnit_congr hj₀ ((Fin.castSucc_injective n).ne h₁) Fin.castSucc_zero.symm rfl,
      transvectionUnit_castSucc_eq_leftCornerGL h₁, leftCornerGL_mul_leftCornerGL_mul_inv]
  have eR : transvectionUnit hj₀ r * rightCornerGL (s.b : GL (Fin n) A) s.p *
      (transvectionUnit hj₀ r)⁻¹ = rightCornerGL (s.b : GL (Fin n) A) (s.p + Pi.single j₂ r ᵥ*
        ((s.b : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) - Pi.single j₂ r) := by
    rw [transvectionUnit_congr hj₀ (Fin.succ_ne_zero j₂).symm rfl hj₂.symm,
      transvectionUnit_zero_succ_eq_rightCornerGL, rightCornerGL_one_mul_rightCornerGL_mul_inv]
  have hR := (MonoidHom.normal_ker _).conj_mem _
    ((rightCornerGL_mem_ker_map_quotientMk_iff I _ _).2 ⟨s.b.property, s.p_mem⟩)
    (transvectionUnit hj₀ r)
  rw [eR, rightCornerGL_mem_ker_map_quotientMk_iff] at hR
  have hε : transvectionUnit hj₀ r * transvectionUnit Fin.last_pos'.ne' s.t *
      (transvectionUnit hj₀ r)⁻¹ = transvectionUnit Fin.last_pos'.ne' s.t *
        rightCornerGL (transvectionUnit hkj (-(s.t * r))) 0 := by
    rw [mul_inv_eq_iff_eq_mul.1 (commutatorElement_transvectionUnit_reverse hj₀
      Fin.last_pos'.ne' (Fin.castSucc_ne_last j₁).symm r s.t),
      (commute_transvectionUnit (Fin.castSucc_ne_last j₁).symm Fin.last_pos'.ne'
      (Fin.castSucc_ne_last j₁) Fin.last_pos'.ne'.symm _ _).eq, transvectionUnit_congr
      (Fin.castSucc_ne_last j₁).symm ((Fin.succ_injective n).ne hkj) hk.symm hj₂.symm,
      transvectionUnit_succ_eq_rightCornerGL hkj]
  refine ⟨⟨⟨_, (MonoidHom.normal_ker _).conj_mem _ s.a.property (transvectionUnit h₁ r)⟩,
    (transvectionUnit h₁ r : Matrix (Fin n) (Fin n) A) *ᵥ s.y, s.t, ⟨_, hkI⟩ * s.b,
    s.p + Pi.single j₂ r ᵥ* ((s.b : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) - Pi.single j₂ r,
    Matrix.mulVec_apply_mem_left _ s.y_mem, s.t_mem, hR.2, ?_⟩, ?_⟩
  · conv_rhs => rw [← s.mul_eq]
    rw [← conj_mul, ← conj_mul, eL, hε, eR]
    simp only [mul_assoc, rightCornerGL_mul_rightCornerGL, Matrix.zero_vecMul, add_zero,
      Subgroup.coe_mul]
  · rw [StandardForm.value_def, StandardForm.value_def]
    dsimp only
    rw [map_mul, hkill hkj ⟨_, hkI⟩ rfl, one_mul]
    exact congr_arg (· * κ s.b) (hconj _ (transvectionUnit_mem_elementarySubgroup h₁ r) _ _ rfl)

include hconj in
/-- If `κ` kills the elementary matrices at level `I`, conjugation by the last-column elementary
matrix `e_{i,n}(r)`, for an index `i` other than `0` and the last index and for any `r ∈ A`,
carries a standard form `L(a, y) e_{n,0}(t) R(b, p)` to a standard form with the same value: the
conjugate of `e_{n,0}(t)` is `e_{i,0}(r t) e_{n,0}(t)`, and `e_{i,0}(r t)` is absorbed into the
left corner matrix. -/
theorem StandardForm.exists_value_eq_transvectionUnit_last_conj
    (hkill : ∀ {i j : Fin n} (hij : i ≠ j) {c : A}
      (x : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker),
        (x : GL (Fin n) A) = transvectionUnit hij c → κ x = 1)
    {i : Fin (n + 1)} (hi₀ : i ≠ 0) (hi : i ≠ Fin.last n) (r : A) {x : GL (Fin (n + 1)) A}
    (s : I.StandardForm x) :
    ∃ s' : I.StandardForm (transvectionUnit hi r * x * (transvectionUnit hi r)⁻¹),
      s'.value κ = s.value κ := by
  obtain ⟨i₁, rfl⟩ := Fin.exists_castSucc_eq.2 hi
  obtain ⟨i₂, hi₂⟩ := Fin.exists_succ_eq.2 hi₀
  obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 (Fin.last_pos' (n := n)).ne'
  have h₁ : i₁ ≠ 0 := fun h ↦ hi₀ (by rw [h, Fin.castSucc_zero])
  have h₂ : i₂ ≠ k := fun h ↦ Fin.castSucc_ne_last i₁ (by rw [← hi₂, ← hk, h])
  have hkI : transvectionUnit h₁ (r * s.t) ∈
      (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker := by
    rw [MonoidHom.mem_ker, map_transvectionUnit,
      Ideal.Quotient.eq_zero_iff_mem.2 (I.mul_mem_left _ s.t_mem), transvectionUnit_zero]
  have eL : transvectionUnit hi r * leftCornerGL (s.a : GL (Fin n) A) s.y *
      (transvectionUnit hi r)⁻¹ = leftCornerGL (s.a : GL (Fin n) A) (s.y + Pi.single i₁ r -
        ((s.a : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) *ᵥ Pi.single i₁ r) := by
    rw [transvectionUnit_castSucc_last_eq_leftCornerGL, leftCornerGL_one_mul_leftCornerGL_mul_inv]
  have hL := (MonoidHom.normal_ker _).conj_mem _
    ((leftCornerGL_mem_ker_map_quotientMk_iff I _ _).2 ⟨s.a.property, s.y_mem⟩)
    (transvectionUnit hi r)
  rw [eL, leftCornerGL_mem_ker_map_quotientMk_iff] at hL
  have eR : transvectionUnit hi r * rightCornerGL (s.b : GL (Fin n) A) s.p *
      (transvectionUnit hi r)⁻¹ = rightCornerGL (transvectionUnit h₂ r * (s.b : GL (Fin n) A) *
        (transvectionUnit h₂ r)⁻¹) (s.p ᵥ* (((transvectionUnit h₂ r)⁻¹ : GL (Fin n) A) :
          Matrix (Fin n) (Fin n) A)) := by
    rw [transvectionUnit_congr hi ((Fin.succ_injective n).ne h₂) hi₂.symm hk.symm,
      transvectionUnit_succ_eq_rightCornerGL h₂, rightCornerGL_mul_rightCornerGL_mul_inv]
  have hε : transvectionUnit hi r * transvectionUnit Fin.last_pos'.ne' s.t *
      (transvectionUnit hi r)⁻¹ = leftCornerGL (transvectionUnit h₁ (r * s.t)) 0 *
        transvectionUnit Fin.last_pos'.ne' s.t := by
    rw [mul_inv_eq_iff_eq_mul.1 (commutatorElement_transvectionUnit hi Fin.last_pos'.ne' hi₀ r s.t),
      transvectionUnit_congr hi₀ ((Fin.castSucc_injective n).ne h₁) rfl Fin.castSucc_zero.symm,
      transvectionUnit_castSucc_eq_leftCornerGL h₁]
  refine ⟨⟨s.a * ⟨_, hkI⟩,
    s.y + Pi.single i₁ r - ((s.a : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) *ᵥ Pi.single i₁ r,
    s.t, ⟨_, (MonoidHom.normal_ker _).conj_mem _ s.b.property (transvectionUnit h₂ r)⟩,
    s.p ᵥ* (((transvectionUnit h₂ r)⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A),
    hL.2, s.t_mem, Matrix.vecMul_apply_mem_right _ s.p_mem, ?_⟩, ?_⟩
  · conv_rhs => rw [← s.mul_eq]
    rw [← conj_mul, ← conj_mul, eL, hε, eR]
    simp only [← mul_assoc, leftCornerGL_mul_leftCornerGL, Matrix.mulVec_zero, zero_add,
      Subgroup.coe_mul]
  · rw [StandardForm.value_def, StandardForm.value_def]
    dsimp only
    rw [map_mul, hkill h₁ ⟨_, hkI⟩ rfl, mul_one]
    exact congr_arg (κ s.a * ·) (hconj _ (transvectionUnit_mem_elementarySubgroup h₂ r) _ _ rfl)

include hrel hconj in
/-- **Elementary matrices off the first column and the last row preserve the values**
(Bass–Milnor–Serre, Lemma 9.4): for `n ≥ 2`, conjugation by `e_{i,j}(c)`, for `j ≠ 0`, `i ≠ n`
and any `c ∈ A`, preserves the values of the value function. Conjugation carries standard forms to
standard forms with the same value, except for the corner `e_{0,n}(c)`, the commutator of
`e_{0,1}(c)` with `e_{1,n}(1)`. -/
theorem transvectionUnit_mem_conjStabilizer (hn : 2 ≤ n) {i j : Fin (n + 1)} (hij : i ≠ j)
    (hj₀ : j ≠ 0) (hi : i ≠ Fin.last n) (c : A) :
    transvectionUnit hij c ∈ conjStabilizer (I.standardFormValue κ) := by
  have key {i j : Fin (n + 1)} (hij : i ≠ j) (hj₀ : j ≠ 0) (hi : i ≠ Fin.last n)
      (h : i ≠ 0 ∨ j ≠ Fin.last n) (c : A) :
      transvectionUnit hij c ∈ conjStabilizer (I.standardFormValue κ) := by
    refine le_conjStabilizer_of_exists_value_eq hrel hconj (K := (transvectionHom hij).range) ?_
      ⟨.ofAdd c, by simp⟩
    rintro _ ⟨r, rfl⟩ x s
    rw [transvectionHom_apply]
    rcases eq_or_ne i 0 with rfl | hi₀
    · exact StandardForm.exists_value_eq_transvectionUnit_zero_conj hconj
        (map_eq_one_of_coe_eq_transvectionUnit hrel hconj) hij (h.resolve_left fun h' ↦ h' rfl) _ s
    rcases eq_or_ne j (Fin.last n) with rfl | hj
    · exact StandardForm.exists_value_eq_transvectionUnit_last_conj hconj
        (map_eq_one_of_coe_eq_transvectionUnit hrel hconj) hi₀ hij _ s
    · exact StandardForm.exists_value_eq_transvectionUnit_conj hconj hij hi₀ hj₀ hi hj _ s
  by_cases h : i ≠ 0 ∨ j ≠ Fin.last n
  · exact key hij hj₀ hi h c
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = Fin.last n := by simpa [not_or] using h
  have h₁ : (⟨1, by omega⟩ : Fin (n + 1)) ≠ 0 := by simp [Fin.ext_iff]
  have h₂ : (⟨1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
    rw [Ne, Fin.ext_iff, Fin.val_last, Fin.val_mk]
    omega
  have hcomm := commutatorElement_transvectionUnit h₁.symm h₂ hij c 1
  rw [mul_one] at hcomm
  have ha := key h₁.symm h₁ hij (Or.inr h₂) c
  have hb := key h₂ (Fin.last_pos'.ne' : Fin.last n ≠ 0) h₂ (Or.inl h₁) 1
  rw [← hcomm, commutatorElement_def]
  exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)

end Stabilizer

section Multipliers

variable {I} {C : Type*} [Group C]
  {κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C}
  (hrel : ∀ t ∈ I, ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
    I.OrientedRel 0 t ((x : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)
      ((x' : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) → κ x = κ x')
  (hconj : ∀ e ∈ elementarySubgroup (Fin n) A,
    ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
      (x' : GL (Fin n) A) = e * x * e⁻¹ → κ x' = κ x)

/-! ### Left multipliers -/

/-- **Left corner matrices are left multipliers** (Bass–Milnor–Serre, Lemma 9.1 a)): if every
matrix of `GL_{n+1}(A, I)` has a standard form, the value function splits on the left at every
left corner matrix at level `I`. -/
theorem leftCornerGL_mem_leftMultipliers
    (hex : ∀ g ∈ (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker,
      Nonempty (I.StandardForm g))
    (a : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) {y : Fin n → A}
    (hy : ∀ i, y i ∈ I) :
    ⟨leftCornerGL (a : GL (Fin n) A) y,
        (leftCornerGL_mem_ker_map_quotientMk_iff I _ _).2 ⟨a.property, hy⟩⟩ ∈
      (I.standardFormValueOneHom κ hrel hconj).leftMultipliers := by
  refine OneHom.mem_leftMultipliers_iff.2 fun x ↦ ?_
  simp only [standardFormValueOneHom_apply, Subgroup.coe_mul]
  rw [standardFormValue_leftCornerGL_mul κ hrel hconj a hy (hex x x.property),
    standardFormValue_leftCornerGL κ hrel hconj a hy]

/-- A left corner matrix at level `I` whose corner is killed by `κ` is a left multiplier, whether or
not every matrix of `GL_{n+1}(A, I)` has a standard form: multiplying on the left by it preserves
and reflects the existence of a standard form, and does not change the value. -/
theorem leftCornerGL_mem_leftMultipliers_of_map_eq_one
    (a : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) {y : Fin n → A}
    (hy : ∀ i, y i ∈ I) (ha : κ a = 1) :
    ⟨leftCornerGL (a : GL (Fin n) A) y,
        (leftCornerGL_mem_ker_map_quotientMk_iff I _ _).2 ⟨a.property, hy⟩⟩ ∈
      (I.standardFormValueOneHom κ hrel hconj).leftMultipliers := by
  refine OneHom.mem_leftMultipliers_iff.2 fun x ↦ ?_
  simp only [standardFormValueOneHom_apply, Subgroup.coe_mul]
  rw [standardFormValue_leftCornerGL κ hrel hconj a hy, ha, one_mul]
  rcases isEmpty_or_nonempty (I.StandardForm (x : GL (Fin (n + 1)) A)) with hx | hx
  · rw [standardFormValue_of_isEmpty κ hx, standardFormValue_of_isEmpty κ]
    exact not_nonempty_iff.1 fun h ↦ not_nonempty_iff.2 hx
      ((nonempty_standardForm_leftCornerGL_mul_iff a hy).1 h)
  · rw [standardFormValue_leftCornerGL_mul κ hrel hconj a hy hx, ha, one_mul]

/-- A matrix of `GL_{n+1}(A, I)` whose last row is the last standard row is a left multiplier,
when every matrix of `GL_{n+1}(A, I)` has a standard form. -/
theorem mem_leftMultipliers_of_forall_apply_last
    (hex : ∀ g ∈ (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker,
      Nonempty (I.StandardForm g))
    (g : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker)
    (hg : ∀ j, ((g : GL (Fin (n + 1)) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (Fin.last n) j =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (Fin.last n) j) :
    g ∈ (I.standardFormValueOneHom κ hrel hconj).leftMultipliers := by
  have hmem : (g : GL (Fin (n + 1)) A) ∈
      Set.range (uncurry (leftCornerGL : GL (Fin n) A → (Fin n → A) → _)) := by
    rw [range_uncurry_leftCornerGL, SetLike.mem_coe, mem_columnRowFixingSubgroup_iff]
    exact ⟨fun _ h ↦ (Set.notMem_empty _ h).elim, fun i hi j ↦ by
      rw [Set.mem_singleton_iff.1 hi]; exact hg j⟩
  obtain ⟨⟨a, y⟩, hay⟩ := hmem
  have hk := g.property
  rw [← hay, uncurry_apply_pair, leftCornerGL_mem_ker_map_quotientMk_iff] at hk
  convert leftCornerGL_mem_leftMultipliers hrel hconj hex ⟨a, hk.1⟩ hk.2
  exact hay.symm

/-- **The conjugation stabilizer normalizes the left multipliers** (Bass–Milnor–Serre,
Lemma 9.1 b)): conjugating a left multiplier by a matrix of `GL_{n+1}(A)` that preserves every
value of the value function gives a left multiplier. -/
theorem mul_mul_inv_mem_leftMultipliers {g : GL (Fin (n + 1)) A}
    (hg : g ∈ conjStabilizer (I.standardFormValue κ))
    {h : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker}
    (hh : h ∈ (I.standardFormValueOneHom κ hrel hconj).leftMultipliers) :
    ⟨g * h * g⁻¹, (MonoidHom.normal_ker _).conj_mem _ h.property g⟩ ∈
      (I.standardFormValueOneHom κ hrel hconj).leftMultipliers := by
  refine OneHom.mem_leftMultipliers_iff.2 fun x ↦ ?_
  have hginv := (conjStabilizer (I.standardFormValue κ)).inv_mem hg
  have hx : g⁻¹ * (x : GL (Fin (n + 1)) A) * g⁻¹⁻¹ ∈
      (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker :=
    (MonoidHom.normal_ker _).conj_mem _ x.property g⁻¹
  have key := OneHom.mem_leftMultipliers_iff.1 hh ⟨_, hx⟩
  simp only [standardFormValueOneHom_apply, Subgroup.coe_mul] at key ⊢
  calc I.standardFormValue κ (g * h * g⁻¹ * x)
      = I.standardFormValue κ (g * (h * (g⁻¹ * x * g⁻¹⁻¹)) * g⁻¹) := by congr 1; group
    _ = I.standardFormValue κ h * I.standardFormValue κ x := by
      rw [mem_conjStabilizer_iff.1 hg, key, mem_conjStabilizer_iff.1 hginv]
    _ = I.standardFormValue κ (g * h * g⁻¹) * I.standardFormValue κ x := by
      rw [mem_conjStabilizer_iff.1 hg]

/-- If conjugation by the signed cyclic permutation matrix `σ` preserves the values of the value
function, then a lower left elementary matrix `e_{n,0}(t)` of `GL_{n+1}(A, I)` is a left
multiplier: `σ⁻¹` conjugates it to `e_{0,1}(-t)`, a left corner matrix whose corner `κ` kills. -/
theorem transvectionUnit_mem_leftMultipliers
    (hσ : signedCycleGL n ∈ conjStabilizer (I.standardFormValue κ))
    {t : A} (ht : transvectionUnit Fin.last_pos'.ne' t ∈
      (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker) :
    ⟨transvectionUnit Fin.last_pos'.ne' t, ht⟩ ∈
      (I.standardFormValueOneHom κ hrel hconj).leftMultipliers := by
  have htI : -t ∈ I := by
    have := (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).1 ht (Fin.last n) 0
    rw [coe_transvectionUnit_apply_same, Matrix.one_apply_ne Fin.last_pos'.ne', sub_zero] at this
    exact I.neg_mem this
  have h₀₁ := (MonoidHom.normal_ker _).conj_mem _ ht (signedCycleGL n)⁻¹
  rw [inv_inv, signedCycleGL_inv_mul_transvectionUnit_mul_signedCycleGL] at h₀₁
  have hL : (⟨_, h₀₁⟩ : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker) ∈
      (I.standardFormValueOneHom κ hrel hconj).leftMultipliers := by
    rcases eq_or_ne (Fin.succ (0 : Fin n)) (Fin.last n) with h | h
    · have hy (i : Fin n) : (Pi.single 0 (-t) : Fin n → A) i ∈ I := by
        rcases eq_or_ne i 0 with rfl | hi
        · rw [Pi.single_eq_same]
          exact htI
        · rw [Pi.single_eq_of_ne hi]
          exact I.zero_mem
      convert leftCornerGL_mem_leftMultipliers_of_map_eq_one hrel hconj 1 hy (map_one κ) using 2
      rw [transvectionUnit_congr _ (Fin.castSucc_ne_last 0) Fin.castSucc_zero.symm h,
        transvectionUnit_castSucc_last_eq_leftCornerGL, OneMemClass.coe_one]
    · obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.2 h
      have h0k : (0 : Fin n) ≠ k := fun h0 ↦
        Fin.succ_ne_zero (0 : Fin n) (by rw [← hk, ← h0, Fin.castSucc_zero])
      have hkI : transvectionUnit h0k (-t) ∈
          (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker := by
        rw [MonoidHom.mem_ker, map_transvectionUnit, Ideal.Quotient.eq_zero_iff_mem.2 htI,
          transvectionUnit_zero]
      convert leftCornerGL_mem_leftMultipliers_of_map_eq_one hrel hconj ⟨_, hkI⟩
        (fun _ ↦ I.zero_mem) (map_eq_one_of_coe_eq_transvectionUnit hrel hconj h0k _ rfl) using 2
      rw [transvectionUnit_congr _ ((Fin.castSucc_injective n).ne h0k) Fin.castSucc_zero.symm
        hk.symm, transvectionUnit_castSucc_eq_leftCornerGL h0k]
      rfl
  convert mul_mul_inv_mem_leftMultipliers hrel hconj hσ hL using 2
  dsimp only
  rw [← signedCycleGL_inv_mul_transvectionUnit_mul_signedCycleGL]
  group

/-- If every matrix of `GL_{n+1}(A, I)` has a standard form and conjugation by the signed cyclic
permutation matrix `σ` preserves the values of the value function, then the right corner matrices
at level `I` are left multipliers: `R(b, p) = R(1, p b⁻¹) R(b, 0)`, where `R(1, p b⁻¹)` has
standard last row and `σ` conjugates `R(b, 0)` to `L(b, 0)`. -/
theorem rightCornerGL_mem_leftMultipliers
    (hex : ∀ g ∈ (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker,
      Nonempty (I.StandardForm g))
    (hσ : signedCycleGL n ∈ conjStabilizer (I.standardFormValue κ))
    (b : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) {p : Fin n → A}
    (hp : ∀ j, p j ∈ I) :
    ⟨rightCornerGL (b : GL (Fin n) A) p,
        (rightCornerGL_mem_ker_map_quotientMk_iff I _ _).2 ⟨b.property, hp⟩⟩ ∈
      (I.standardFormValueOneHom κ hrel hconj).leftMultipliers := by
  have hq : ∀ j, (p ᵥ* (((b : GL (Fin n) A)⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)) j ∈ I :=
    Matrix.vecMul_apply_mem_right _ hp
  have hR₁ : (⟨_, (rightCornerGL_mem_ker_map_quotientMk_iff I 1 _).2 ⟨one_mem _, hq⟩⟩ :
      (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker) ∈
      (I.standardFormValueOneHom κ hrel hconj).leftMultipliers := by
    refine mem_leftMultipliers_of_forall_apply_last hrel hconj hex _ fun j ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
    rw [← Fin.succ_last]
    induction j using Fin.cases with
    | zero => simp only [coe_rightCornerGL_succ_zero, Matrix.one_apply_ne (Fin.succ_ne_zero _)]
    | succ j =>
      simp only [coe_rightCornerGL_succ_succ, Units.val_one, Matrix.one_apply, Fin.succ_inj]
  have hR₂ : (⟨_, (rightCornerGL_mem_ker_map_quotientMk_iff I _ 0).2
        ⟨b.property, fun _ ↦ zero_mem _⟩⟩ :
      (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker) ∈
      (I.standardFormValueOneHom κ hrel hconj).leftMultipliers := by
    have h := mul_mul_inv_mem_leftMultipliers hrel hconj (inv_mem hσ)
      (leftCornerGL_mem_leftMultipliers hrel hconj hex b (y := 0) fun _ ↦ zero_mem _)
    convert h using 2
    dsimp only
    rw [inv_inv, signedCycleGL_inv_mul_leftCornerGL_mul_signedCycleGL]
  convert Subgroup.mul_mem _ hR₁ hR₂
  ext : 1
  simp only [Subgroup.coe_mul, rightCornerGL_mul_rightCornerGL, one_mul, zero_add,
    Matrix.vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.vecMul_one]

/-- **Every matrix is a left multiplier** (the case of Bass–Milnor–Serre, Lemma 9.2, used for
Corollary 9.3): if every matrix of `GL_{n+1}(A, I)` has a standard form and conjugation by the
signed cyclic permutation matrix preserves the values of the value function, then every matrix of
`GL_{n+1}(A, I)` is a left multiplier, since the three factors of its standard form are. -/
theorem leftMultipliers_standardFormValueOneHom_eq_top
    (hex : ∀ g ∈ (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker,
      Nonempty (I.StandardForm g))
    (hσ : signedCycleGL n ∈ conjStabilizer (I.standardFormValue κ)) :
    (I.standardFormValueOneHom κ hrel hconj).leftMultipliers = ⊤ := by
  refine eq_top_iff.2 fun g _ ↦ ?_
  obtain ⟨s⟩ := hex g g.property
  have ht : transvectionUnit Fin.last_pos'.ne' s.t ∈
      (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker := by
    rw [MonoidHom.mem_ker, map_transvectionUnit, Ideal.Quotient.eq_zero_iff_mem.2 s.t_mem,
      transvectionUnit_zero]
  convert Subgroup.mul_mem _ (Subgroup.mul_mem _
    (leftCornerGL_mem_leftMultipliers hrel hconj hex s.a s.y_mem)
    (transvectionUnit_mem_leftMultipliers hrel hconj hσ ht))
    (rightCornerGL_mem_leftMultipliers hrel hconj hex hσ s.b s.p_mem)
  exact Subtype.ext s.mul_eq.symm

variable (I κ) in
/-- **The extended homomorphism** (Bass–Milnor–Serre, Corollary 9.3): if every matrix of
`GL_{n+1}(A, I)` has a standard form and conjugation by the signed cyclic permutation matrix
`TauCeti.signedCycleGL n` preserves the values of the value function, then the value function is a
homomorphism on `GL_{n+1}(A, I)`. Bass, Milnor and Serre ask instead that conjugation by every
matrix of `GE_{n+1}(A)` preserve the values; the signed cyclic permutation matrix is elementary
(`TauCeti.signedCycleGL_mem_elementarySubgroup`). -/
noncomputable def standardFormValueHom
    (hex : ∀ g ∈ (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker,
      Nonempty (I.StandardForm g))
    (hσ : signedCycleGL n ∈ conjStabilizer (I.standardFormValue κ)) :
    (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker →* C where
  __ := I.standardFormValueOneHom κ hrel hconj
  map_mul' := OneHom.leftMultipliers_eq_top_iff.1
    (leftMultipliers_standardFormValueOneHom_eq_top hrel hconj hex hσ)

@[simp]
theorem standardFormValueHom_apply
    (hex : ∀ g ∈ (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker,
      Nonempty (I.StandardForm g))
    (hσ : signedCycleGL n ∈ conjStabilizer (I.standardFormValue κ))
    (g : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker) :
    I.standardFormValueHom κ hrel hconj hex hσ g = I.standardFormValue κ g :=
  (rfl)

end Multipliers

end Ideal
