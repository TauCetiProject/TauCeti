/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.StandardForm.Normalizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Corner.Conjugation
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Transvection

/-!
# Homomorphisms on `GL_{n+1}(A, I)` and their restriction to the upper left corner

Let `A` be a commutative ring, `I` an ideal of `A` and `n ≥ 2`. A homomorphism `ψ` on the
congruence subgroup `GL_{n+1}(A, I)` that is invariant under conjugation by elementary matrices is
determined, at every matrix with a standard form `L(a, y) e_{n,0}(t) R(b, p)` at level `I`, by its
restriction `κ` to the matrices `L(a, 0) = a ⊕ 1`: its value there is `κ a * κ b`. Indeed `ψ` kills
the elementary matrices of `GL_{n+1}(A, I)`, so it kills `L(1, y)`, `e_{n,0}(t)` and `R(1, p)`, and
the signed cyclic permutation matrix, which is elementary, conjugates `R(b, 0)` to `L(b, 0)`.

This is the converse of the construction of `Ideal.standardFormValueHom`, which extends a
homomorphism `κ` on `GL_n(A, I)` by the formula `κ a * κ b`: the extension restricts to `κ`, and it
is the only extension that is invariant under conjugation by elementary matrices.

## Main results

* `Ideal.StandardForm.map_eq_value`: `ψ` is computed by standard forms from its restriction to the
  matrices `L(a, 0)`.
* `Ideal.monoidHom_ext_of_forall_leftCornerGL`: if every matrix of `GL_{n+1}(A, I)` has a standard
  form, two homomorphisms invariant under conjugation by elementary matrices are equal as soon as
  they agree on the matrices `L(a, 0)`.
* `Ideal.standardFormValueHom_eq_of_coe_eq_leftCornerGL`, `Ideal.standardFormValueHom_conj`,
  `Ideal.eq_standardFormValueHom`: the extended homomorphism takes the value `κ a` at `L(a, y)`, is
  invariant under the matrices preserving the value function, and is unique.

## References

* H. Bass, J. Milnor, J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS **33** (1967), §§8–9.
-/

public section

open Matrix Function TauCeti

namespace Ideal

variable {A : Type*} [CommRing A] {I : Ideal A} {n : ℕ} [NeZero n] {C : Type*}

section Uniqueness

variable [MulOneClass C]
  {ψ : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker →* C}
  (hψ : ∀ e ∈ elementarySubgroup (Fin (n + 1)) A,
    ∀ x x' : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker,
      (x' : GL (Fin (n + 1)) A) = e * x * e⁻¹ → ψ x' = ψ x)

omit [NeZero n] in
include hψ in
/-- `ψ` kills the values at vectors with entries in `I` of a homomorphism `U` from the additive
group of vectors to `GL_{n+1}(A)` that carries the vectors with one nonzero entry to elementary
matrices. -/
private theorem map_eq_one_of_forall_single (hn : 2 ≤ n)
    (U : Multiplicative (Fin n → A) →* GL (Fin (n + 1)) A)
    (hU : ∀ i t, ∃ (k l : Fin (n + 1)) (hkl : k ≠ l),
      U (.ofAdd (Pi.single i t)) = transvectionUnit hkl t)
    {y : Fin n → A} (hy : ∀ i, y i ∈ I)
    (x : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker)
    (hx : (x : GL (Fin (n + 1)) A) = U (.ofAdd y)) : ψ x = 1 := by
  suffices h : ∃ x' : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker,
      (x' : GL (Fin (n + 1)) A) = U (.ofAdd y) ∧ ψ x' = 1 by
    obtain ⟨x', hx', h⟩ := h
    rwa [Subtype.ext (hx.trans hx'.symm)]
  rw [← Finset.univ_sum_single y]
  refine Finset.sum_induction _ (fun z ↦ ∃ x' : (GeneralLinearGroup.map (n := Fin (n + 1))
    (Ideal.Quotient.mk I)).ker, (x' : GL (Fin (n + 1)) A) = U (.ofAdd z) ∧ ψ x' = 1) ?_
    ⟨1, by simp⟩ fun i _ ↦ ?_
  · rintro z z' ⟨x₁, h₁, h₁'⟩ ⟨x₂, h₂, h₂'⟩
    exact ⟨x₁ * x₂, by simp [h₁, h₂], by simp [h₁', h₂']⟩
  · obtain ⟨k, l, hkl, h⟩ := hU i (y i)
    exact ⟨⟨_, transvectionUnit_mem_ker_map_quotientMk hkl (hy i)⟩, h.symm,
      map_eq_one_of_coe_eq_transvectionUnit_of_three_le_card (by simpa using hn) hψ hkl _ rfl⟩

include hψ in
/-- **A homomorphism is computed by standard forms**: for `n ≥ 2`, if `ψ` is invariant under
conjugation by elementary matrices and restricts to `κ` on the matrices `L(a, 0)`, its value at a
matrix with a standard form `L(a, y) e_{n,0}(t) R(b, p)` is `κ a * κ b`. -/
theorem StandardForm.map_eq_value (hn : 2 ≤ n)
    {κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C}
    (hκ : ∀ a : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
      ψ ⟨leftCornerGL (a : GL (Fin n) A) 0, (leftCornerGL_mem_ker_map_quotientMk_iff I _ _).2
        ⟨a.property, fun _ ↦ I.zero_mem⟩⟩ = κ a)
    (x : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker)
    (s : I.StandardForm (x : GL (Fin (n + 1)) A)) : ψ x = s.value κ := by
  have hL := (leftCornerGL_mem_ker_map_quotientMk_iff I 1 s.y).2 ⟨one_mem _, s.y_mem⟩
  have hR := (rightCornerGL_mem_ker_map_quotientMk_iff I 1 s.p).2 ⟨one_mem _, s.p_mem⟩
  have hb := (rightCornerGL_mem_ker_map_quotientMk_iff I (s.b : GL (Fin n) A) 0).2
    ⟨s.b.property, fun _ ↦ I.zero_mem⟩
  have ht := transvectionUnit_mem_ker_map_quotientMk
    (Fin.last_pos'.ne' : Fin.last n ≠ 0) s.t_mem
  have hx : x = ⟨_, hL⟩ * ⟨_, (leftCornerGL_mem_ker_map_quotientMk_iff I (s.a : GL (Fin n) A) 0).2
      ⟨s.a.property, fun _ ↦ I.zero_mem⟩⟩ * ⟨_, ht⟩ * (⟨_, hb⟩ * ⟨_, hR⟩) := by
    refine Subtype.ext (s.mul_eq.symm.trans ?_)
    simp [leftCornerGL_mul_leftCornerGL, rightCornerGL_mul_rightCornerGL]
  have hL' : ψ ⟨_, hL⟩ = 1 := map_eq_one_of_forall_single hψ hn
    { toFun := fun y ↦ leftCornerGL 1 y.toAdd
      map_one' := leftCornerGL_one_zero
      map_mul' := fun y z ↦ by simp [leftCornerGL_mul_leftCornerGL, add_comm] }
    (fun i t ↦ ⟨_, _, Fin.castSucc_ne_last i,
      (transvectionUnit_castSucc_last_eq_leftCornerGL i t).symm⟩) s.y_mem _ rfl
  have hR' : ψ ⟨_, hR⟩ = 1 := map_eq_one_of_forall_single hψ hn
    { toFun := fun y ↦ rightCornerGL 1 y.toAdd
      map_one' := rightCornerGL_one_zero
      map_mul' := fun y z ↦ by simp [rightCornerGL_mul_rightCornerGL, add_comm] }
    (fun j t ↦ ⟨_, _, (Fin.succ_ne_zero j).symm,
      (transvectionUnit_zero_succ_eq_rightCornerGL j t).symm⟩) s.p_mem _ rfl
  have hb' : ψ ⟨_, hb⟩ = κ s.b := by
    rw [← hκ]
    refine hψ _ (inv_mem (signedCycleGL_mem_elementarySubgroup n)) _ _ ?_
    rw [inv_inv, signedCycleGL_inv_mul_leftCornerGL_mul_signedCycleGL]
  refine (congrArg ψ hx).trans ?_
  rw [map_mul, map_mul, map_mul, map_mul, hL', hR', hb', hκ,
    map_eq_one_of_coe_eq_transvectionUnit_of_three_le_card (by simpa using hn) hψ _ ⟨_, ht⟩ rfl,
    StandardForm.value_def, one_mul, mul_one, mul_one]

include hψ in
/-- **Homomorphisms are determined by the upper left corner**: for `n ≥ 2`, if every matrix of
`GL_{n+1}(A, I)` has a standard form, two homomorphisms on `GL_{n+1}(A, I)` invariant under
conjugation by elementary matrices are equal as soon as they agree on the matrices `L(a, 0)`. -/
theorem monoidHom_ext_of_forall_leftCornerGL (hn : 2 ≤ n)
    (hex : ∀ g ∈ (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker,
      Nonempty (I.StandardForm g))
    {ψ' : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker →* C}
    (hψ' : ∀ e ∈ elementarySubgroup (Fin (n + 1)) A,
      ∀ x x' : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker,
        (x' : GL (Fin (n + 1)) A) = e * x * e⁻¹ → ψ' x' = ψ' x)
    (h : ∀ (a : GL (Fin n) A) (ha : leftCornerGL a 0 ∈
      (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker),
        ψ ⟨_, ha⟩ = ψ' ⟨_, ha⟩) : ψ = ψ' := by
  let κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C :=
    { toFun a := ψ ⟨leftCornerGL (a : GL (Fin n) A) 0,
        (leftCornerGL_mem_ker_map_quotientMk_iff I _ _).2 ⟨a.property, fun _ ↦ I.zero_mem⟩⟩
      map_one' := (congrArg ψ (Subtype.ext leftCornerGL_one_zero)).trans (map_one ψ)
      map_mul' a b := by
        rw [← map_mul]
        exact congrArg ψ (Subtype.ext (by simp [leftCornerGL_mul_leftCornerGL])) }
  refine MonoidHom.ext fun x ↦ ?_
  obtain ⟨s⟩ := hex x x.property
  rw [StandardForm.map_eq_value (κ := κ) hψ hn (fun _ ↦ rfl) x s,
    StandardForm.map_eq_value (κ := κ) hψ' hn (fun _ ↦ (h _ _).symm) x s]

end Uniqueness

section Homomorphism

variable [Group C]
  {κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C}
  (hrel : ∀ t ∈ I, ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
    I.OrientedRel 0 t ((x : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)
      ((x' : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) → κ x = κ x')
  (hconj : ∀ e ∈ elementarySubgroup (Fin n) A,
    ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
      (x' : GL (Fin n) A) = e * x * e⁻¹ → κ x' = κ x)
  (hex : ∀ g ∈ (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker,
    Nonempty (I.StandardForm g))
  (hσ : signedCycleGL n ∈ conjStabilizer (I.standardFormValue κ))

/-- **The extended homomorphism restricts to `κ`** on the upper left corner: its value at
`L(a, y)` is `κ a`. -/
theorem standardFormValueHom_eq_of_coe_eq_leftCornerGL
    (a : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) {y : Fin n → A}
    (x : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker)
    (hx : (x : GL (Fin (n + 1)) A) = leftCornerGL (a : GL (Fin n) A) y) :
    I.standardFormValueHom κ hrel hconj hex hσ x = κ a := by
  have hy := ((leftCornerGL_mem_ker_map_quotientMk_iff I _ _).1 (hx ▸ x.property)).2
  rw [standardFormValueHom_apply, hx, standardFormValue_leftCornerGL κ hrel hconj a hy]

/-- The extended homomorphism is invariant under conjugation by the matrices that preserve the
values of the value function. -/
theorem standardFormValueHom_conj {g : GL (Fin (n + 1)) A}
    (hg : g ∈ conjStabilizer (I.standardFormValue κ))
    (x x' : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker)
    (hx' : (x' : GL (Fin (n + 1)) A) = g * x * g⁻¹) :
    I.standardFormValueHom κ hrel hconj hex hσ x' =
      I.standardFormValueHom κ hrel hconj hex hσ x := by
  rw [standardFormValueHom_apply, standardFormValueHom_apply, hx',
    map_conj_of_mem_conjStabilizer hg]

/-- **Uniqueness of the extended homomorphism**: for `n ≥ 2`, a homomorphism on `GL_{n+1}(A, I)`
that is invariant under conjugation by elementary matrices and restricts to `κ` on the matrices
`L(a, 0)` is the extended homomorphism. -/
theorem eq_standardFormValueHom (hn : 2 ≤ n)
    {ψ : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker →* C}
    (hψ : ∀ e ∈ elementarySubgroup (Fin (n + 1)) A,
      ∀ x x' : (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker,
        (x' : GL (Fin (n + 1)) A) = e * x * e⁻¹ → ψ x' = ψ x)
    (h : ∀ a : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
      ψ ⟨leftCornerGL (a : GL (Fin n) A) 0, (leftCornerGL_mem_ker_map_quotientMk_iff I _ _).2
        ⟨a.property, fun _ ↦ I.zero_mem⟩⟩ = κ a) :
    ψ = I.standardFormValueHom κ hrel hconj hex hσ := by
  refine MonoidHom.ext fun x ↦ ?_
  obtain ⟨s⟩ := hex x x.property
  rw [StandardForm.map_eq_value hψ hn h x s, standardFormValueHom_apply,
    standardFormValue_eq_value κ hrel hconj s]

end Homomorphism

end Ideal
