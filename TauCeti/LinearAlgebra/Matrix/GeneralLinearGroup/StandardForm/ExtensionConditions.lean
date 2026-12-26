/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.StandardForm.Extension
public import Mathlib.RingTheory.DedekindDomain.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.StandardForm.LastInterchange
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.StandardForm.RankThree
import TauCeti.RingTheory.StableRange.Commutative

/-!
# The conditions of Bass, Milnor and Serre for extending homomorphisms on `GLₙ(A, I)`

Let `I` be an ideal of a commutative ring `A` and write `GLₙ(A, I)` for the kernel of
`GLₙ(A) → GLₙ(A ⧸ I)`. Bass, Milnor and Serre extend a homomorphism `κ : GLₙ(A, I) → C` to
`GL_{n+1}(A, I)` by the formula `g ↦ κ a * κ b` for a standard form
`g = L(a, y) e_{n,0}(t) R(b, p)`. This file collects the conditions on `κ` that make this work in
a structure `Ideal.ExtensionConditions`, and shows that the extended homomorphism satisfies them
again. The extension can therefore be iterated.

The conditions are:

* `κ` takes the same value at matrices in the oriented relation `Rel I t` with `t ∈ I`;
* `κ` is invariant under conjugation by elementary matrices and by invertible diagonal matrices;
* the kernel of `κ` is stable under transposition.

The point is the first condition for the extension `ψ`. Let `g` and `h` in `GL_{n+1}(A, I)` be
in the oriented relation `Rel I t`, and let `g = L(a, y) e_{n,0}(t c) R(b, p)` be a standard form.
Dividing `g` by `e_{n,0}(t c) R(b, p)` and `h` by the related matrix `e_{n,0}(c) R(b, t p)` gives
related matrices, and the second quotient again has the last standard row. So
`h = L(a', y') e_{n,0}(c) R(b, t p)` with `a` and `a'` in the relation `Rel I t`, whence
`ψ g = κ a * κ b = κ a' * κ b = ψ h`.

## Main definitions

* `Ideal.ExtensionConditions κ`: the conditions on a homomorphism `κ` on `GLₙ(A, I)`.

## Main results

* `Ideal.StandardForm.exists_orientedRel_a`: a standard form of `g` gives a standard form of every
  matrix `h` in oriented relation with `g`, with the same right block and related left blocks.
* `Ideal.StandardForm.value_eq_standardFormValue_of_orientedRel`: the value function takes the same
  value at related matrices.
* `Ideal.ExtensionConditions.standardFormValueHom`: the extended homomorphism satisfies the
  conditions.
* `Ideal.ExtensionConditions.elementarySubgroup_le_conjStabilizer`: over a ring whose nonzero
  primes are maximal, conjugation by elementary matrices preserves the values of the value function
  of a homomorphism `κ` that satisfies the conditions, for every `n ≥ 2`.

## References

* H. Bass, J. Milnor, J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS **33** (1967), §8, conditions (8.2)–(8.4), and
  §§9–10.
-/

public section

open Function Matrix TauCeti

namespace Ideal

variable {A : Type*} [CommRing A] {I : Ideal A} {n : ℕ} [NeZero n] {C : Type*}

/-- **The conditions of Bass, Milnor and Serre** on a homomorphism `κ : GLₙ(A, I) →* C` under which
the value `κ a * κ b` of a standard form `L(a, y) e_{n,0}(t) R(b, p)` extends `κ` to
`GL_{n+1}(A, I)`. -/
structure ExtensionConditions [MulOneClass C]
    (κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C) : Prop where
  /-- `κ` takes the same value at matrices in the oriented relation `Rel I t`, for `t ∈ I`. -/
  eq_of_orientedRel : ∀ t ∈ I,
    ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
      I.OrientedRel 0 t ((x : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)
        ((x' : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) → κ x = κ x'
  /-- `κ` is invariant under conjugation by elementary matrices. -/
  conj_elementary : ∀ e ∈ elementarySubgroup (Fin n) A,
    ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
      (x' : GL (Fin n) A) = e * x * e⁻¹ → κ x' = κ x
  /-- `κ` is invariant under conjugation by invertible diagonal matrices. -/
  conj_diagonal : ∀ (d : Fin n → Aˣ)
    (x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker),
      (x' : GL (Fin n) A) = GeneralLinearGroup.diagonal d * x * (GeneralLinearGroup.diagonal d)⁻¹ →
        κ x' = κ x
  /-- The kernel of `κ` is stable under transposition. -/
  transpose_eq_one : ∀ x, κ x = 1 →
    κ (GeneralLinearGroup.transposeMulEquivKerMap (Fin n) (Ideal.Quotient.mk I) x).unop = 1

/-- A homomorphism that satisfies the conditions is invariant under conjugation by permutation
matrices, since the matrix of a transposition is the product of an elementary matrix and a
diagonal one. -/
theorem ExtensionConditions.conj_permutationGL [MulOneClass C]
    {κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C}
    (hκ : I.ExtensionConditions κ) (σ : Equiv.Perm (Fin n))
    (x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker)
    (hx' : (x' : GL (Fin n) A) =
      permutationGL σ * (x : GL (Fin n) A) * (permutationGL σ)⁻¹) : κ x' = κ x := by
  induction σ using Equiv.Perm.swap_induction_on generalizing x' with
  | one => exact congrArg κ (Subtype.ext (by simpa using hx'))
  | swap_mul σ i j hij ih =>
    -- the matrix of `swap i j` is a diagonal matrix times a signed Weyl word
    have hP : permutationGL (k := A) (Equiv.swap i j) =
        (GeneralLinearGroup.diagonal (Pi.mulSingle j (-1 : Aˣ)))⁻¹ *
          transvectionWeylElement hij := by
      rw [transvectionWeylElement_eq_diagGL_mul_permutationGL, inv_mul_cancel_left]
    set y : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker :=
      ⟨_, (MonoidHom.normal_ker _).conj_mem _ x.property (permutationGL σ)⟩
    have hy_eq : (y : GL (Fin n) A) = permutationGL σ * (x : GL (Fin n) A) *
        (permutationGL σ)⁻¹ := rfl
    rw [← ih y hy_eq, ← hκ.conj_elementary _ (transvectionWeylElement_mem_elementarySubgroup hij) y
      ⟨_, (MonoidHom.normal_ker _).conj_mem _ y.property (transvectionWeylElement hij)⟩ rfl]
    refine (hκ.conj_diagonal (Pi.mulSingle j (-1 : Aˣ)) x' _ ?_).symm
    rw [hx', map_mul, hP]
    simp only [hy_eq]
    group

omit [NeZero n] in
/-- The off-diagonal entries of the first row of a matrix congruent to the identity modulo `I` lie
in `I`. -/
private theorem apply_zero_mem_of_mem_ker {x : GL (Fin (n + 1)) A}
    (hx : x ∈ (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker)
    {j : Fin (n + 1)} (hj : j ≠ 0) : (x : Matrix (Fin (n + 1)) (Fin (n + 1)) A) 0 j ∈ I := by
  simpa [Matrix.one_apply_ne hj.symm] using
    (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).1 hx 0 j

/-- If `k` is in oriented relation with `L(a, y) e_{n,0}(t c)` at the first index, for `c` the lower
left entry of `k`, then `k = L(a', y') e_{n,0}(c)` for a matrix `a'` related to `a`. -/
private theorem exists_eq_leftCornerGL_mul_of_orientedRel {t : A} {a : GL (Fin n) A}
    {y : Fin n → A} {k : GL (Fin (n + 1)) A} (hne : Fin.last n ≠ 0) {c : A}
    (hc : (k : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (Fin.last n) 0 = c)
    (hrow : leftCornerGL a y * transvectionUnit hne (t * c) ∈
      (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker)
    (hR : I.OrientedRel 0 t ((leftCornerGL a y * transvectionUnit hne (t * c) :
      GL (Fin (n + 1)) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
        (k : Matrix (Fin (n + 1)) (Fin (n + 1)) A)) :
    ∃ (a' : GL (Fin n) A) (y' : Fin n → A), k = leftCornerGL a' y' * transvectionUnit hne c ∧
      I.OrientedRel 0 t (a : Matrix (Fin n) (Fin n) A) (a' : Matrix (Fin n) (Fin n) A) := by
  -- divide by the related matrices `e_{n,0}(t c)` and `e_{n,0}(c)`
  have hR' := hR.mul (orientedRel_transvectionUnit_col (I := I) hne t (-c)) fun _ ↦
    apply_zero_mem_of_mem_ker hrow
  rw [← Units.val_mul, ← Units.val_mul, mul_neg, ← transvectionUnit_inv,
    mul_inv_cancel_right] at hR'
  -- the last row of the quotient of `k` is the last standard row
  have hlast (j : Fin (n + 1)) :
      ((k * transvectionUnit hne (-c) : GL (Fin (n + 1)) A) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) A) (Fin.last n) j =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (Fin.last n) j := by
    rcases eq_or_ne j 0 with rfl | hj
    · have h₁ : (k : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (Fin.last n) (Fin.last n) = 1 := by
        rw [← (orientedRel_iff.1 hR).2.2.2 _ _ hne hne, coe_mul_transvectionUnit_apply]
        simp [hne]
      rw [coe_mul_transvectionUnit_apply, hc, h₁, Matrix.one_apply_ne hne]
      simp
    · rw [← (orientedRel_iff.1 hR').2.2.2 _ _ hne hj]
      induction j using Fin.lastCases with
      | last => simp
      | cast j => simp [(Fin.castSucc_ne_last j).symm]
  obtain ⟨⟨a', y'⟩, hay⟩ := mem_range_uncurry_leftCornerGL_iff.2 hlast
  rw [uncurry_apply_pair] at hay
  rw [← hay] at hR'
  exact ⟨a', y', by rw [hay, ← transvectionUnit_inv, inv_mul_cancel_right], hR'.of_leftCornerGL⟩

/-- **Standard forms of related matrices**: if `g` has a standard form at level `I` and `h` is a
matrix of `GL_{n+1}(A, I)` in oriented relation with `g` at the first index, then `h` has a
standard form with the same right block whose left block is related to that of `g`. For
`g = L(a, y) e_{n,0}(t c) R(b, p)` it has the shape `h = L(a', y') e_{n,0}(c) R(b, t p)`. -/
theorem StandardForm.exists_orientedRel_a {t : A} {g h : GL (Fin (n + 1)) A}
    (s : I.StandardForm g)
    (hh : h ∈ (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker)
    (hR : I.OrientedRel 0 t (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
      (h : Matrix (Fin (n + 1)) (Fin (n + 1)) A)) :
    ∃ s' : I.StandardForm h, s'.b = s.b ∧
      I.OrientedRel 0 t ((s.a : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)
        ((s'.a : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) := by
  have hne : Fin.last n ≠ 0 := Fin.last_pos'.ne'
  -- the parameter of `g` is `t c`, for `c` the lower left entry of `h`
  set c := (h : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (Fin.last n) 0
  have hc : c ∈ I := by
    simpa [Matrix.one_apply_ne hne] using
      (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).1 hh (Fin.last n) 0
  have htp (j : Fin n) : (t • s.p) j ∈ I := I.mul_mem_left _ (s.p_mem j)
  -- divide `g` by `R(b, p)` and `h` by the related matrix `R(b, t p)`
  have hgR : g * (rightCornerGL (s.b : GL (Fin n) A) s.p)⁻¹ =
      leftCornerGL (s.a : GL (Fin n) A) s.y * transvectionUnit hne (t * c) := by
    rw [mul_inv_eq_iff_eq_mul,
      ← s.apply_last_zero.symm.trans ((orientedRel_iff.1 hR).2.1 _ hne)]
    exact s.mul_eq.symm
  obtain ⟨a, y, hay, ha⟩ := exists_eq_leftCornerGL_mul_of_orientedRel (I := I) (t := t) (c := c)
    (k := h * (rightCornerGL (s.b : GL (Fin n) A) (t • s.p))⁻¹) hne
    (by rw [rightCornerGL_inv, Units.val_mul, coe_mul_rightCornerGL_apply_zero])
    (hgR ▸ mul_mem s.mem_ker (inv_mem
      ((rightCornerGL_mem_ker_map_quotientMk_iff I _ _).2 ⟨s.b.property, s.p_mem⟩)))
    (by
      rw [← hgR, Units.val_mul, Units.val_mul]
      refine hR.mul ?_ fun _ ↦ apply_zero_mem_of_mem_ker s.mem_ker
      simp only [rightCornerGL_inv, smul_vecMul, ← smul_neg]
      exact orientedRel_rightCornerGL _ _)
  rw [mul_inv_eq_iff_eq_mul] at hay
  have hker : leftCornerGL a y * transvectionUnit hne c ∈
      (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker := by
    rw [← mul_inv_eq_iff_eq_mul.2 hay]
    exact mul_mem hh (inv_mem
      ((rightCornerGL_mem_ker_map_quotientMk_iff I _ _).2 ⟨s.b.property, htp⟩))
  obtain ⟨ha', hy, -⟩ := (leftCornerGL_mul_transvectionUnit_mem_ker_map_quotientMk_iff I _ _ _ _).1
    hker
  exact ⟨⟨⟨a, ha'⟩, y, c, s.b, t • s.p, hy, hc, htp, hay.symm⟩, rfl, ha⟩

/-- **The value function respects the oriented relation**: under the hypotheses of
`Ideal.StandardForm.value_eq_value`, if `g` has a standard form at level `I` and `h` is a matrix of
`GL_{n+1}(A, I)` in oriented relation `Rel I t` with `g`, where `t ∈ I`, then the value function at
`h` is the value of the standard form of `g`. -/
theorem StandardForm.value_eq_standardFormValue_of_orientedRel [MulOneClass C]
    (κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C)
    (hrel : ∀ t ∈ I, ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
      I.OrientedRel 0 t ((x : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)
        ((x' : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) → κ x = κ x')
    (hconj : ∀ e ∈ elementarySubgroup (Fin n) A,
      ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
        (x' : GL (Fin n) A) = e * x * e⁻¹ → κ x' = κ x)
    {t : A} (ht : t ∈ I) {g h : GL (Fin (n + 1)) A} (s : I.StandardForm g)
    (hh : h ∈ (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker)
    (hR : I.OrientedRel 0 t (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
      (h : Matrix (Fin (n + 1)) (Fin (n + 1)) A)) :
    s.value κ = I.standardFormValue κ h := by
  obtain ⟨s', hb, ha⟩ := s.exists_orientedRel_a hh hR
  rw [standardFormValue_eq_value κ hrel hconj s', StandardForm.value_def, StandardForm.value_def,
    hb, hrel t ht _ _ ha]

/-- **The extended homomorphism satisfies the conditions again**: if `κ : GLₙ(A, I) →* C` satisfies
the conditions of Bass, Milnor and Serre, every matrix of `GL_{n+1}(A, I)` has a standard form and
conjugation by elementary matrices preserves the values of the value function, then the extension
of `κ` to `GL_{n+1}(A, I)` satisfies the conditions. -/
theorem ExtensionConditions.standardFormValueHom [Group C]
    {κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C}
    (hκ : I.ExtensionConditions κ)
    (hex : ∀ g ∈ (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker,
      Nonempty (I.StandardForm g))
    (hE : elementarySubgroup (Fin (n + 1)) A ≤ conjStabilizer (I.standardFormValue κ)) :
    I.ExtensionConditions (I.standardFormValueHom κ hκ.eq_of_orientedRel hκ.conj_elementary hex
      (hE (signedCycleGL_mem_elementarySubgroup n))) where
  eq_of_orientedRel t ht x x' h := by
    obtain ⟨s⟩ := hex x x.property
    rw [standardFormValueHom_apply, standardFormValueHom_apply,
      standardFormValue_eq_value κ hκ.eq_of_orientedRel hκ.conj_elementary s,
      s.value_eq_standardFormValue_of_orientedRel κ hκ.eq_of_orientedRel hκ.conj_elementary ht
        x'.property h]
  conj_elementary e he x x' hx' :=
    standardFormValueHom_conj_of_mem_conjStabilizer _ _ hex _ (hE he) x x' hx'
  conj_diagonal d x x' hx' := standardFormValueHom_conj_of_mem_conjStabilizer _ _ hex _
    (diagGL_mem_conjStabilizer hκ.eq_of_orientedRel hκ.conj_elementary hκ.conj_diagonal d) x x' hx'
  transpose_eq_one x hx := by
    -- the transpose is a conjugate of the reflected transpose by a permutation matrix
    have hP : permutationGL (k := A) (Equiv.swap 0 (Fin.last n)) ∈
        conjStabilizer (I.standardFormValue κ) := by
      have h0 : (0 : Fin (n + 1)) ≠ Fin.last n := Fin.last_pos'.ne
      rw [← inv_mul_cancel_left (GeneralLinearGroup.diagonal (Pi.mulSingle (Fin.last n) (-1 : Aˣ)))
        (permutationGL _), ← transvectionWeylElement_eq_diagGL_mul_permutationGL h0]
      exact mul_mem (inv_mem (diagGL_mem_conjStabilizer hκ.eq_of_orientedRel hκ.conj_elementary
        hκ.conj_diagonal _)) (hE (transvectionWeylElement_mem_elementarySubgroup h0))
    have h := GeneralLinearGroup.unop_reflectedTranspose (x : GL (Fin (n + 1)) A)
    rw [standardFormValueHom_apply] at hx ⊢
    rw [GeneralLinearGroup.coe_unop_transposeMulEquivKerMap,
      ← map_conj_of_mem_conjStabilizer (inv_mem hP), inv_inv, ← h,
      standardFormValue_reflectedTranspose κ hκ.eq_of_orientedRel hκ.conj_elementary
        (hκ.conj_permutationGL _) hκ.transpose_eq_one]
    simp [hx]

/-- Over a commutative ring whose nonzero primes are maximal and for `n ≥ 2`, conjugation by
elementary matrices of `GL_{n+1}(A)` preserves the values of the value function of a homomorphism on
`GLₙ(A, I)` that satisfies the conditions. For `n = 2` this is
`Ideal.elementarySubgroup_le_conjStabilizer_fin_three` and for `n ≥ 3` it is
`TauCeti.HasStableRangeLE.elementarySubgroup_le_conjStabilizer`. -/
theorem ExtensionConditions.elementarySubgroup_le_conjStabilizer [Ring.DimensionLEOne A] [Group C]
    (hn : 2 ≤ n) {κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C}
    (hκ : I.ExtensionConditions κ) :
    elementarySubgroup (Fin (n + 1)) A ≤ conjStabilizer (I.standardFormValue κ) := by
  have hA := hasStableRangeLE_two_of_dimensionLEOne A
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases k with
  | zero =>
    exact elementarySubgroup_le_conjStabilizer_fin_three hκ.eq_of_orientedRel hκ.conj_elementary
      (hκ.conj_diagonal _) hκ.transpose_eq_one
  | succ k =>
    exact (hA.mono (Nat.le_add_left 2 k)).elementarySubgroup_le_conjStabilizer
      hκ.eq_of_orientedRel hκ.conj_elementary (hκ.conj_permutationGL _) hκ.transpose_eq_one
      fun _ hv ↦ hA.exists_mem_ker_mulVec_single_eq_of_mem_relUnimodular hv

end Ideal
