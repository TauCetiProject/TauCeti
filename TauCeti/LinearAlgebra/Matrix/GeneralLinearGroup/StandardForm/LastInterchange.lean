/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.StandardForm.Elementary

import TauCeti.LinearAlgebra.Matrix.IdealEntries

/-!
# The last interchange preserves the standard-form value

Let `A` be a commutative ring, `I` an ideal of `A`, `n ≥ 1` and `κ : GL_{n+1}(A, I) → C` a monoid
homomorphism satisfying the hypotheses of `Ideal.StandardForm.value_eq_value`. Write
`f = Ideal.standardFormValue I κ` for the value function on `GL (n + 2) A`, and `w` for the signed
transposition `e_{m,N}(1) e_{N,m}(-1) e_{m,N}(1)` of the last two coordinates `m = n` and
`N = n + 1`. This file proves the last interchange of Bass, Milnor and Serre (§10, general step):
if every matrix of `GL_{n+2}(A, I)` and every matrix of `GL_{n+1}(A, I)` has a standard form,
then conjugation by `w` preserves every value of `f`
(`Ideal.transvectionWeylElement_mem_conjStabilizer_of_nonempty_standardForm`).

The argument is a two-step decomposition. Write a matrix `σ` of `GL_{n+2}(A, I)` in standard form
`L(a, y) e_{N,0}(t) R(b, p)`, and its corner `a` in standard form `L(a', y') e_{m,0}(t') R'`.
Comparing first columns, `σ = ℓ θ R(b', p')` with

* `ℓ = L(L(a', y'), (z, 0))` a left corner matrix whose last column is `0` above its diagonal entry,
  where `z = y - yₘ y'`;
* `θ = L(e_{m,0}(c), 0) e_{N,0}(t)` with `c = t' + yₘ t`, which has value `1`;
* `R(b', p')` a right corner matrix.

Conjugation by `w` preserves each shape: `w = R(w', 0)` for the signed transposition `w'` of the
last two coordinates of `GL (n + 1) A`, so `w R(b', p') w⁻¹ = R(w' b' w'⁻¹, p' w'⁻¹)`; moreover
`w ℓ w⁻¹ = L(L(a', z), (-y', 0))` and `w θ w⁻¹ = L(e_{m,0}(t), 0) e_{N,0}(-c)`. The two values are
then `κ(L(a', y')) κ(b')` and `κ(L(a', z)) κ(w' b' w'⁻¹)`, which agree because `κ` is invariant
under elementary conjugation and kills the left corner matrices `L(1, v)` at level `I`
(`Ideal.map_eq_one_of_coe_eq_leftCornerGL_one`). Neither invariance of `κ` under permutation or
diagonal matrices nor a choice of standard form of the conjugate is needed.

Under stable range at most `n` and relative transitivity of `GL_n(A, I)` on `Um(A, I)`, both
existence hypotheses hold (`TauCeti.HasStableRangeLE.nonempty_standardForm`,
`TauCeti.HasStableRangeLE.exists_mem_ker_mulVec_single_eq`). When `κ` moreover takes values in a
group, is invariant under the rotation permutation and has a transpose-stable kernel, the last
interchange completes the normalizer argument of
`Ideal.transvectionWeylElement_mem_conjStabilizer_iff`: the elementary subgroup preserves the
values, and the value function is multiplicative on `GL_{n+2}(A, I)`
(`TauCeti.HasStableRangeLE.standardFormValue_mul`, through `Ideal.standardFormValueHom`).

## Main results

* `Ideal.map_eq_one_of_coe_eq_leftCornerGL_one`: `κ` kills the left corner matrices `L(1, y)` at
  level `I`.
* `Ideal.transvectionWeylElement_mem_conjStabilizer_of_nonempty_standardForm`: **the last
  interchange**, conjugation by the signed transposition of the last two coordinates preserves
  the values, when standard forms exist in both ranks.
* `TauCeti.HasStableRangeLE.transvectionWeylElement_mem_conjStabilizer`: the same under stable
  range at most `n` and relative transitivity in rank `n`.
* `TauCeti.HasStableRangeLE.elementarySubgroup_le_conjStabilizer`: under these hypotheses, and
  for `κ` with values in a group, invariant under the rotation permutation and with a
  transpose-stable kernel, conjugation by every elementary matrix preserves the values.
* `TauCeti.HasStableRangeLE.standardFormValue_mul`: under the same hypotheses, the value function
  is multiplicative on `GL_{n+2}(A, I)`.

## References

* H. Bass, J. Milnor, J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS **33** (1967), §10, pp. 115–118.
-/

public section

open Matrix Function

namespace Ideal

open TauCeti

variable {A : Type*} [CommRing A] {I : Ideal A}

section LeftCorner

variable {C : Type*} [MulOneClass C] {n : ℕ}
  {κ : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker →* C}
  (hrel : ∀ t ∈ I, ∀ x x' : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker,
    I.OrientedRel 0 t ((x : GL (Fin (n + 1)) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
      ((x' : GL (Fin (n + 1)) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) A) → κ x = κ x')
  (hconj : ∀ e ∈ elementarySubgroup (Fin (n + 1)) A,
    ∀ x x' : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker,
      (x' : GL (Fin (n + 1)) A) = e * x * e⁻¹ → κ x' = κ x)

include hrel hconj in
/-- `κ` kills the left corner matrices `L(1, y) = [[1, y], [0, 1]]` at level `I`: such a matrix is
the product of the last-column elementary matrices `e_{i,n}(yᵢ)`, each killed by `κ`. -/
theorem map_eq_one_of_coe_eq_leftCornerGL_one {y : Fin n → A} (hy : ∀ i, y i ∈ I)
    (x : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker)
    (hx : (x : GL (Fin (n + 1)) A) = leftCornerGL 1 y) : κ x = 1 := by
  suffices h : ∀ s : Finset (Fin n),
      ∀ x : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker,
        (x : GL (Fin (n + 1)) A) = leftCornerGL 1 (∑ i ∈ s, Pi.single i (y i)) → κ x = 1 from
    h Finset.univ x (by rw [hx, Finset.univ_sum_single])
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    rw [Finset.sum_empty, leftCornerGL_one_zero] at hx
    rw [show x = 1 from Subtype.ext hx, map_one]
  | insert i s hi ih =>
    intro x hx
    have hv (j : Fin n) : (∑ i ∈ s, Pi.single i (y i) : Fin n → A) j ∈ I := by
      rw [Finset.sum_apply]
      refine I.sum_mem fun k _ ↦ ?_
      rcases eq_or_ne j k with rfl | h
      · rw [Pi.single_eq_same]
        exact hy j
      · rw [Pi.single_eq_of_ne h]
        exact I.zero_mem
    have h₁ := (leftCornerGL_mem_ker_map_quotientMk_iff I 1 _).2 ⟨one_mem _, hv⟩
    have h₂ := transvectionUnit_mem_ker_map_quotientMk (Fin.castSucc_ne_last i) (hy i)
    have hx' : x = ⟨_, h₁⟩ * ⟨_, h₂⟩ := Subtype.ext <| by
      rw [hx, Finset.sum_insert hi, Subgroup.coe_mul, Subgroup.coe_mk, Subgroup.coe_mk,
        transvectionUnit_castSucc_last_eq_leftCornerGL, leftCornerGL_mul_leftCornerGL, one_mul,
        Units.val_one, one_mulVec]
    rw [hx', map_mul, ih _ rfl, map_eq_one_of_coe_eq_transvectionUnit hrel hconj _ _ rfl, one_mul]

end LeftCorner

section Conjugation

/-! ### Conjugation by the last interchange -/

variable {k : ℕ}

private theorem swap_apply_castSucc_castSucc (i : Fin (k + 1)) :
    Equiv.swap (Fin.last (k + 1)).castSucc (Fin.last (k + 1 + 1)) i.castSucc.castSucc =
      i.castSucc.castSucc :=
  Equiv.swap_apply_of_ne_of_ne ((Fin.castSucc_injective _).ne (Fin.castSucc_ne_last i))
    (Fin.castSucc_ne_last _)

/-- Conjugation by the last interchange `w` exchanges the last two columns of
`L(L(a, y), (z, 0))` up to sign: `w L(L(a, y), (z, 0)) w⁻¹ = L(L(a, z), (-y, 0))`. -/
private theorem transvectionWeylElement_mul_leftCornerGL_mul_inv (a : GL (Fin (k + 1)) A)
    (y z : Fin (k + 1) → A) :
    transvectionWeylElement (A := A) (Fin.castSucc_ne_last (Fin.last (k + 1))) *
        leftCornerGL (leftCornerGL a y) (Fin.snoc z 0) *
        (transvectionWeylElement (A := A) (Fin.castSucc_ne_last (Fin.last (k + 1))))⁻¹ =
      leftCornerGL (leftCornerGL a z) (Fin.snoc (-y) 0) := by
  have hsw := swap_apply_castSucc_castSucc (k := k)
  ext i j
  rw [coe_transvectionWeylElement_mul_mul_inv_apply]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => induction j using Fin.lastCases <;> simp [hsw, Fin.castSucc_ne_last]
  | cast i =>
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j => induction j using Fin.lastCases <;> simp [hsw, Fin.castSucc_ne_last]
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp [hsw, Fin.castSucc_ne_last]
      | cast j =>
        induction j using Fin.lastCases <;>
          simp [hsw, Fin.castSucc_ne_last]

/-- Conjugation by the last interchange `w` exchanges the parameters of the two lowest
first-column elementary matrices up to sign:
`w e_{m,0}(c) e_{m+1,0}(t) w⁻¹ = e_{m,0}(t) e_{m+1,0}(-c)`. -/
private theorem transvectionWeylElement_mul_leftCornerGL_transvectionUnit_mul_inv (c t : A) :
    transvectionWeylElement (A := A) (Fin.castSucc_ne_last (Fin.last (k + 1))) *
        (leftCornerGL (transvectionUnit (Fin.last_pos'.ne' : Fin.last (k + 1) ≠ 0) c) 0 *
          transvectionUnit (Fin.last_pos'.ne' : Fin.last (k + 1 + 1) ≠ 0) t) *
        (transvectionWeylElement (A := A) (Fin.castSucc_ne_last (Fin.last (k + 1))))⁻¹ =
      leftCornerGL (transvectionUnit (Fin.last_pos'.ne' : Fin.last (k + 1) ≠ 0) t) 0 *
        transvectionUnit (Fin.last_pos'.ne' : Fin.last (k + 1 + 1) ≠ 0) (-c) := by
  have hsw := swap_apply_castSucc_castSucc (k := k)
  ext i j
  rw [coe_transvectionWeylElement_mul_mul_inv_apply, coe_mul_transvectionUnit_apply,
    coe_mul_transvectionUnit_apply]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [Matrix.transvection]
    | cast j =>
      induction j using Fin.lastCases <;>
        simp [hsw, Fin.castSucc_ne_last, Matrix.transvection, Matrix.single_apply,
          (Fin.castSucc_ne_last _).symm, @eq_comm (Fin (k + 1 + 1)) 0]
  | cast i =>
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j =>
        induction j using Fin.lastCases <;>
          simp [hsw, Fin.castSucc_ne_last, Matrix.transvection, Matrix.single_apply,
            (Fin.castSucc_ne_last _).symm, @eq_comm (Fin (k + 1 + 1)) 0]
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp [hsw, Fin.castSucc_ne_last, Matrix.transvection, (Fin.castSucc_ne_last _).symm,
          @eq_comm (Fin (k + 1 + 1)) 0]
      | cast j =>
        induction j using Fin.lastCases <;>
          simp [hsw, Fin.castSucc_ne_last, Matrix.transvection,
            (Fin.castSucc_ne_last _).symm, @eq_comm (Fin (k + 1 + 1)) 0]

end Conjugation

section Decomposition

variable {n : ℕ} [NeZero n]

/-- **The two-step decomposition**: given standard forms `σ = L(a, y) e_{N,0}(t) R(b, p)` and
`a = L(a', y') e_{m,0}(t') R'`, the matrix `σ` is
`L(L(a', y'), (z, 0)) L(e_{m,0}(c), 0) e_{N,0}(t)` times a right corner matrix at level `I`,
where `u = yₘ`, `z = y - u y'` and `c = t' + u t`. -/
private theorem exists_eq_leftCornerGL_mul_mul_rightCornerGL {σ : GL (Fin (n + 1 + 1)) A}
    (s : I.StandardForm σ) (s' : I.StandardForm (s.a : GL (Fin (n + 1)) A)) :
    ∃ b ∈ (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker,
      ∃ p : Fin (n + 1) → A, (∀ j, p j ∈ I) ∧
        σ = leftCornerGL (leftCornerGL (s'.a : GL (Fin n) A) s'.y)
            (Fin.snoc (fun i ↦ s.y i.castSucc - s.y (Fin.last n) * s'.y i) 0) *
          (leftCornerGL (transvectionUnit (Fin.last_pos'.ne' : Fin.last n ≠ 0)
              (s'.t + s.y (Fin.last n) * s.t)) 0 *
            transvectionUnit (Fin.last_pos'.ne' : Fin.last (n + 1) ≠ 0) s.t *
              rightCornerGL b p) := by
  set z : Fin n → A := fun i ↦ s.y i.castSucc - s.y (Fin.last n) * s'.y i with hz_def
  set c := s'.t + s.y (Fin.last n) * s.t with hc_def
  set ℓ := leftCornerGL (leftCornerGL (s'.a : GL (Fin n) A) s'.y) (Fin.snoc z 0)
  set θ := leftCornerGL (transvectionUnit (Fin.last_pos'.ne' : Fin.last n ≠ 0) c) 0 *
    transvectionUnit (Fin.last_pos'.ne' : Fin.last (n + 1) ≠ 0) s.t with hθ_def
  -- `ℓ θ` and `σ` have the same first column
  have hcol (i : Fin (n + 1 + 1)) :
      ((ℓ * θ : GL (Fin (n + 1 + 1)) A) : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) A) i 0 =
        (σ : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) A) i 0 := by
    rw [hθ_def, ← mul_assoc, leftCornerGL_mul_leftCornerGL, Matrix.mulVec_zero, zero_add]
    induction i using Fin.lastCases with
    | last =>
      rw [s.apply_last_zero, Units.val_mul, coe_leftCornerGL_mul_apply_last,
        coe_transvectionUnit_apply_same]
    | cast i =>
      rw [coe_leftCornerGL_mul_transvectionUnit_castSucc_zero, s.apply_castSucc_zero]
      induction i using Fin.lastCases with
      | last =>
        rw [Units.val_mul, coe_leftCornerGL_mul_apply_last, coe_transvectionUnit_apply_same,
          s'.apply_last_zero]
        simp [hc_def]
      | cast i =>
        rw [coe_leftCornerGL_mul_transvectionUnit_castSucc_zero, s'.apply_castSucc_zero]
        simp only [hz_def, hc_def, Fin.snoc_castSucc]
        ring
  -- so `(ℓ θ)⁻¹ σ` is a right corner matrix, at level `I` since `ℓ`, `θ` and `σ` are
  obtain ⟨⟨b, p⟩, hbp⟩ := inv_mul_mem_range_uncurry_rightCornerGL_iff.2 hcol
  rw [Function.uncurry_apply_pair] at hbp
  have hsnoc (i : Fin (n + 1)) : (Fin.snoc z 0 : Fin (n + 1) → A) i ∈ I := by
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simpa [hz_def] using I.sub_mem (s.y_mem _) (I.mul_mem_left _ (s'.y_mem i))
  have hℓ : ℓ ∈ (GeneralLinearGroup.map (n := Fin (n + 1 + 1)) (Ideal.Quotient.mk I)).ker :=
    (leftCornerGL_mem_ker_map_quotientMk_iff I _ _).2
      ⟨(leftCornerGL_mem_ker_map_quotientMk_iff I _ _).2 ⟨s'.a.property, s'.y_mem⟩, hsnoc⟩
  have hθ : θ ∈ (GeneralLinearGroup.map (n := Fin (n + 1 + 1)) (Ideal.Quotient.mk I)).ker :=
    (leftCornerGL_mul_transvectionUnit_mem_ker_map_quotientMk_iff I _ 0 _ _).2
      ⟨transvectionUnit_mem_ker_map_quotientMk _ (I.add_mem s'.t_mem (I.mul_mem_left _ s.t_mem)),
        fun _ ↦ I.zero_mem, s.t_mem⟩
  obtain ⟨hb, hp⟩ := (rightCornerGL_mem_ker_map_quotientMk_iff I b p).1
    (hbp ▸ mul_mem (inv_mem (mul_mem hℓ hθ)) s.mem_ker)
  exact ⟨b, hb, p, hp, by rw [← mul_assoc, hbp, mul_inv_cancel_left]⟩

end Decomposition

section Interchange

variable {C : Type*} [MulOneClass C] {n : ℕ} [NeZero n]
  {κ : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker →* C}
  (hrel : ∀ t ∈ I, ∀ x x' : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker,
    I.OrientedRel 0 t ((x : GL (Fin (n + 1)) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
      ((x' : GL (Fin (n + 1)) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) A) → κ x = κ x')
  (hconj : ∀ e ∈ elementarySubgroup (Fin (n + 1)) A,
    ∀ x x' : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker,
      (x' : GL (Fin (n + 1)) A) = e * x * e⁻¹ → κ x' = κ x)

include hrel hconj in
/-- The value of `L(L(a, y), (z, 0)) L(e_{m,0}(c), 0) e_{N,0}(t) R(b, p)` at level `I` is
`κ(L(a, 0)) κ(b)`, whatever `y`, `z`, `c`, `t` and `p` are. -/
private theorem standardFormValue_leftCornerGL_mul_mul_rightCornerGL
    (hex : ∀ g ∈ (GeneralLinearGroup.map (n := Fin (n + 1 + 1)) (Ideal.Quotient.mk I)).ker,
      Nonempty (I.StandardForm g))
    (a : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) {y z : Fin n → A}
    (hy : ∀ i, y i ∈ I) (hz : ∀ i, z i ∈ I) {c t : A} (hc : c ∈ I) (ht : t ∈ I)
    (b : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker)
    {p : Fin (n + 1) → A} (hp : ∀ j, p j ∈ I) :
    I.standardFormValue κ (leftCornerGL (leftCornerGL (a : GL (Fin n) A) y) (Fin.snoc z 0) *
      (leftCornerGL (transvectionUnit (Fin.last_pos'.ne' : Fin.last n ≠ 0) c) 0 *
        transvectionUnit (Fin.last_pos'.ne' : Fin.last (n + 1) ≠ 0) t *
          rightCornerGL (b : GL (Fin (n + 1)) A) p)) =
      κ ⟨_, (leftCornerGL_mem_ker_map_quotientMk_iff I (a : GL (Fin n) A) 0).2
        ⟨a.property, fun _ ↦ I.zero_mem⟩⟩ * κ b := by
  have he := transvectionUnit_mem_ker_map_quotientMk (Fin.last_pos'.ne' : Fin.last n ≠ 0) hc
  have hθ := (leftCornerGL_mul_transvectionUnit_mem_ker_map_quotientMk_iff I _ 0
    (Fin.last_pos'.ne' : Fin.last (n + 1) ≠ 0) t).2 ⟨he, fun _ ↦ I.zero_mem, ht⟩
  have hR := (rightCornerGL_mem_ker_map_quotientMk_iff I _ _).2 ⟨b.property, hp⟩
  have hℓ := (leftCornerGL_mem_ker_map_quotientMk_iff I (a : GL (Fin n) A) y).2 ⟨a.property, hy⟩
  have hsnoc (i : Fin (n + 1)) : (Fin.snoc z 0 : Fin (n + 1) → A) i ∈ I := by
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simpa using hz i
  -- the middle factor `L(e_{m,0}(c), 0) e_{N,0}(t)` has value `1`
  have hval : I.standardFormValue κ
      (leftCornerGL (transvectionUnit (Fin.last_pos'.ne' : Fin.last n ≠ 0) c) 0 *
        transvectionUnit (Fin.last_pos'.ne' : Fin.last (n + 1) ≠ 0) t) = 1 := by
    rw [standardFormValue_eq_value κ hrel hconj ⟨⟨_, he⟩, 0, t, 1, 0, fun _ ↦ I.zero_mem, ht,
      fun _ ↦ I.zero_mem, by simp⟩, StandardForm.value_def,
      map_eq_one_of_coe_eq_transvectionUnit hrel hconj _ _ rfl, map_one, one_mul]
  -- `κ(L(a, y)) = κ(L(1, y)) κ(L(a, 0)) = κ(L(a, 0))`
  have hL : (⟨_, hℓ⟩ : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker) =
      ⟨_, (leftCornerGL_mem_ker_map_quotientMk_iff I 1 y).2 ⟨one_mem _, hy⟩⟩ *
        ⟨_, (leftCornerGL_mem_ker_map_quotientMk_iff I (a : GL (Fin n) A) 0).2
          ⟨a.property, fun _ ↦ I.zero_mem⟩⟩ :=
    Subtype.ext (by simp [leftCornerGL_mul_leftCornerGL])
  rw [standardFormValue_leftCornerGL_mul κ hrel hconj ⟨_, hℓ⟩ hsnoc (hex _ (mul_mem hθ hR)),
    standardFormValue_mul_rightCornerGL κ hrel hconj b hp (hex _ hθ), hval, one_mul, hL, map_mul,
    map_eq_one_of_coe_eq_leftCornerGL_one hrel hconj hy _ rfl, one_mul]


include hrel hconj in
/-- **The last interchange** (Bass–Milnor–Serre, §10): if every matrix of `GL_{n+2}(A, I)` and
every matrix of `GL_{n+1}(A, I)` has a standard form at level `I`, conjugation by the signed
transposition `e_{m,N}(1) e_{N,m}(-1) e_{m,N}(1)` of the last two coordinates `m = n`, `N = n + 1`
preserves the values of the value function on `GL (n + 2) A`. -/
theorem transvectionWeylElement_mem_conjStabilizer_of_nonempty_standardForm
    (hex : ∀ g ∈ (GeneralLinearGroup.map (n := Fin (n + 1 + 1)) (Ideal.Quotient.mk I)).ker,
      Nonempty (I.StandardForm g))
    (hex' : ∀ g ∈ (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker,
      Nonempty (I.StandardForm g)) :
    transvectionWeylElement (A := A) (Fin.castSucc_ne_last (Fin.last n)) ∈
      conjStabilizer (I.standardFormValue κ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  set w : GL (Fin (k + 1 + 1 + 1)) A :=
    transvectionWeylElement (Fin.castSucc_ne_last (Fin.last (k + 1))) with hw_def
  set w' : GL (Fin (k + 1 + 1)) A := transvectionWeylElement (Fin.castSucc_ne_last (Fin.last k))
  have hw : w = rightCornerGL w' 0 :=
    transvectionWeylElement_succ_eq_rightCornerGL (Fin.castSucc_ne_last (Fin.last k))
  refine mem_conjStabilizer_iff.2 fun σ ↦ ?_
  by_cases hσ : σ ∈ (GeneralLinearGroup.map (n := Fin (k + 1 + 1 + 1)) (Ideal.Quotient.mk I)).ker
  swap
  · have hσ' : w * σ * w⁻¹ ∉
        (GeneralLinearGroup.map (n := Fin (k + 1 + 1 + 1)) (Ideal.Quotient.mk I)).ker :=
      fun h ↦ hσ (by simpa [mul_assoc] using (MonoidHom.normal_ker _).conj_mem _ h w⁻¹)
    rw [standardFormValue_of_isEmpty κ ⟨fun s ↦ hσ' s.mem_ker⟩,
      standardFormValue_of_isEmpty κ ⟨fun s ↦ hσ s.mem_ker⟩]
  -- write `σ = ℓ θ R(b, p)` from standard forms of `σ` and of its corner `a`
  obtain ⟨s⟩ := hex σ hσ
  obtain ⟨s'⟩ := hex' _ s.a.property
  obtain ⟨b, hb, p, hp, hσeq⟩ := exists_eq_leftCornerGL_mul_mul_rightCornerGL s s'
  have hz (i : Fin (k + 1)) : s.y i.castSucc - s.y (Fin.last (k + 1)) * s'.y i ∈ I :=
    I.sub_mem (s.y_mem _) (I.mul_mem_left _ (s'.y_mem i))
  have hc : s'.t + s.y (Fin.last (k + 1)) * s.t ∈ I := I.add_mem s'.t_mem (I.mul_mem_left _ s.t_mem)
  have hwb : w' * b * w'⁻¹ ∈
      (GeneralLinearGroup.map (n := Fin (k + 1 + 1)) (Ideal.Quotient.mk I)).ker :=
    (MonoidHom.normal_ker _).conj_mem _ hb w'
  -- conjugation by `w` preserves the shape of each of the three factors
  have hR : w * rightCornerGL b p * w⁻¹ =
      rightCornerGL (w' * b * w'⁻¹) (p ᵥ* ((w'⁻¹ : GL (Fin (k + 1 + 1)) A) :
        Matrix (Fin (k + 1 + 1)) (Fin (k + 1 + 1)) A)) := by
    rw [hw]
    simp
  rw [hσeq, show ∀ x y z : GL (Fin (k + 1 + 1 + 1)) A, w * (x * (y * z)) * w⁻¹ =
      w * x * w⁻¹ * (w * y * w⁻¹ * (w * z * w⁻¹)) by intros; group, hw_def,
    transvectionWeylElement_mul_leftCornerGL_mul_inv,
    transvectionWeylElement_mul_leftCornerGL_transvectionUnit_mul_inv, ← hw_def, hR,
    standardFormValue_leftCornerGL_mul_mul_rightCornerGL hrel hconj hex s'.a s'.y_mem hz hc s.t_mem
      ⟨b, hb⟩ hp,
    standardFormValue_leftCornerGL_mul_mul_rightCornerGL hrel hconj hex s'.a hz
      (z := -s'.y) (fun i ↦ I.neg_mem (s'.y_mem i)) s.t_mem (I.neg_mem hc) ⟨_, hwb⟩
      (Matrix.vecMul_apply_mem_right _ hp),
    hconj w' (transvectionWeylElement_mem_elementarySubgroup _) ⟨b, hb⟩ ⟨_, hwb⟩ rfl]

include hrel hconj in
/-- **The last interchange under stable range** (Bass–Milnor–Serre, §10, general step): if `A`
has stable range at most `n` and every vector of `Um(A, I)` of length `n` is the first column of
a matrix of `GL_n(A, I)`, conjugation by the signed transposition of the last two coordinates
preserves the values of the value function on `GL (n + 2) A`. -/
theorem _root_.TauCeti.HasStableRangeLE.transvectionWeylElement_mem_conjStabilizer
    (hA : HasStableRangeLE A n)
    (htrans : ∀ v ∈ I.relUnimodular (0 : Fin n),
      ∃ a ∈ (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
        (a : Matrix (Fin n) (Fin n) A) *ᵥ Pi.single 0 1 = v) :
    transvectionWeylElement (A := A) (Fin.castSucc_ne_last (Fin.last n)) ∈
      conjStabilizer (I.standardFormValue κ) :=
  transvectionWeylElement_mem_conjStabilizer_of_nonempty_standardForm hrel hconj
    (fun _ hg ↦ (hA.mono n.le_succ).nonempty_standardForm
      (fun _ hv ↦ hA.exists_mem_ker_mulVec_single_eq htrans hv) hg)
    (fun _ hg ↦ hA.nonempty_standardForm htrans hg)

end Interchange

section Homomorphism

variable {n : ℕ} [NeZero n] {C : Type*} [Group C]
  {κ : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker →* C}
  (hrel : ∀ t ∈ I, ∀ x x' : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker,
    I.OrientedRel 0 t ((x : GL (Fin (n + 1)) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
      ((x' : GL (Fin (n + 1)) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) A) → κ x = κ x')
  (hconj : ∀ e ∈ elementarySubgroup (Fin (n + 1)) A,
    ∀ x x' : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker,
      (x' : GL (Fin (n + 1)) A) = e * x * e⁻¹ → κ x' = κ x)
  (hrot : ∀ x x' : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker,
    (x' : GL (Fin (n + 1)) A) =
      permutationGL (finRotate (n + 1)) * (x : GL (Fin (n + 1)) A) *
        (permutationGL (finRotate (n + 1)))⁻¹ → κ x' = κ x)
  (htr : ∀ x, κ x = 1 →
    κ (GeneralLinearGroup.transposeMulEquivKerMap (Fin (n + 1)) (Ideal.Quotient.mk I) x).unop = 1)

include hrel hconj hrot htr in
/-- **The elementary subgroup preserves the values** (Bass–Milnor–Serre, Proposition 8.6 at the
end of §10): under stable range at most `n` and relative transitivity in rank `n`, if `κ` takes
values in a group, is invariant under the rotation permutation and has a transpose-stable kernel,
conjugation by every elementary matrix of `GL (n + 2) A` preserves the values of the value
function. -/
theorem _root_.TauCeti.HasStableRangeLE.elementarySubgroup_le_conjStabilizer
    (hA : HasStableRangeLE A n)
    (htrans : ∀ v ∈ I.relUnimodular (0 : Fin n),
      ∃ a ∈ (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
        (a : Matrix (Fin n) (Fin n) A) *ᵥ Pi.single 0 1 = v) :
    elementarySubgroup (Fin (n + 1 + 1)) A ≤ conjStabilizer (I.standardFormValue κ) :=
  (transvectionWeylElement_mem_conjStabilizer_iff hrel hconj hrot htr
    (by simp [Fin.ext_iff, NeZero.ne n]) _).1
      (hA.transvectionWeylElement_mem_conjStabilizer hrel hconj htrans)

include hrel hconj hrot htr in
/-- **The value function is multiplicative** (Bass–Milnor–Serre, Corollary 9.3 and the end of
§10): under stable range at most `n` and relative transitivity in rank `n`, if `κ` takes values in
a group, is invariant under the rotation permutation and has a transpose-stable kernel, the value
function is multiplicative on `GL_{n+2}(A, I)`. -/
theorem _root_.TauCeti.HasStableRangeLE.standardFormValue_mul
    (hA : HasStableRangeLE A n)
    (htrans : ∀ v ∈ I.relUnimodular (0 : Fin n),
      ∃ a ∈ (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
        (a : Matrix (Fin n) (Fin n) A) *ᵥ Pi.single 0 1 = v)
    {g h : GL (Fin (n + 1 + 1)) A}
    (hg : g ∈ (GeneralLinearGroup.map (n := Fin (n + 1 + 1)) (Ideal.Quotient.mk I)).ker)
    (hh : h ∈ (GeneralLinearGroup.map (n := Fin (n + 1 + 1)) (Ideal.Quotient.mk I)).ker) :
    I.standardFormValue κ (g * h) = I.standardFormValue κ g * I.standardFormValue κ h := by
  have hex (x) (hx : x ∈ (GeneralLinearGroup.map (n := Fin (n + 1 + 1))
      (Ideal.Quotient.mk I)).ker) : Nonempty (I.StandardForm x) :=
    (hA.mono n.le_succ).nonempty_standardForm
      (fun _ hv ↦ hA.exists_mem_ker_mulVec_single_eq htrans hv) hx
  have hσ := hA.elementarySubgroup_le_conjStabilizer hrel hconj hrot htr htrans
    (signedCycleGL_mem_elementarySubgroup (n + 1))
  simpa using map_mul (I.standardFormValueHom κ hrel hconj hex hσ) ⟨g, hg⟩ ⟨h, hh⟩

end Homomorphism

end Ideal
