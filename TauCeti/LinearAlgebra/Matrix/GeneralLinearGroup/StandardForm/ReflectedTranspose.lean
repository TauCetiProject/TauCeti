/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.LeftMultipliers
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ReflectedTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.StandardForm

/-!
# The reflected transpose of a standard form

Let `A` be a commutative ring, `I` an ideal of `A`, and `κ : GL_m(A, I) → C` a monoid
homomorphism, where `GL_m(A, I)` is the group of invertible matrices congruent to the identity
modulo `I`. Transposition is an anti-automorphism of `GL_m(A, I)` (`Ideal.transposeMulEquiv`).
When the kernel of `κ` is stable under transposition, `κ x ↦ κ xᵀ` is well defined on the
image of `κ` and reverses products: it is an isomorphism from the image onto its opposite,
equal to its own inverse (`Ideal.transposeMrangeEquiv`). It is defined on the image of `κ`
only.

Now let `n ≥ 1`. The reflected transpose `τ` of `GL (n + 1) A` (`TauCeti.reflectedTranspose`)
reverses products, exchanges left and right corner matrices and fixes `e_{n,0}(t)`. So it carries
a standard form `g = L(a, y) e_{n,0}(t) R(b, p)` to the standard form
`τ g = τ R(b, p) e_{n,0}(t) τ L(a, y)`, whose blocks are the transposes of `b` and `a` with their
indices rotated by one (`Ideal.StandardForm.reflectedTranspose`). Suppose that `κ` satisfies the
hypotheses of `Ideal.StandardForm.value_eq_value`, is invariant under conjugation by permutation
matrices, which absorbs the rotation, and has a kernel stable under transposition. Then the value
function `f = Ideal.standardFormValue I κ` satisfies the **reflected formula**
`f(τ g) = f(g)ᵀ`, the right side computed by the transpose on the image of `κ`
(`Ideal.standardFormValue_reflectedTranspose`). Consequently the conjugation stabilizer of `f`,
the elements `g` with `f(g x g⁻¹) = f(x)` for all `x`, is stable under `τ`
(`Ideal.unop_reflectedTranspose_mem_conjStabilizer`).

## Main definitions

* `Ideal.transposeMulEquiv I m`: transposition on `GL_m(A, I)`.
* `Ideal.transposeMrangeEquiv I κ htr`: the transpose on the image of `κ`.
* `Ideal.StandardForm.reflectedTranspose s`: the reflected transpose of a standard form.

## Main results

* `Ideal.coe_unop_transposeMrangeEquiv_mk`: the transpose on the image sends `κ x` to `κ xᵀ`;
  `Ideal.unop_transposeMrangeEquiv_unop_transposeMrangeEquiv`: it is an involution.
* `Ideal.StandardForm.value_reflectedTranspose`: the value of the reflected transpose of a
  standard form `s` is `κ(bᵀ) κ(aᵀ)`.
* `Ideal.standardFormValue_reflectedTranspose`: the reflected formula `f(τ g) = f(g)ᵀ`.
* `Ideal.unop_reflectedTranspose_mem_conjStabilizer`: the conjugation stabilizer of `f` is stable
  under the reflected transpose.

## References

* H. Bass, J. Milnor, J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS **33** (1967), §9.
-/

public section

open Matrix MulOpposite TauCeti

variable {A : Type*} [CommRing A]

namespace Ideal

variable (I : Ideal A)

/-! ## Transposition on `GL_m(A, I)` -/

section Transpose

variable (m : Type*) [Fintype m] [DecidableEq m]

/-- Transposition, as an anti-automorphism of the group `GL_m(A, I)` of invertible matrices
congruent to the identity modulo `I`. -/
def transposeMulEquiv :
    (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker ≃*
      ((GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker)ᵐᵒᵖ where
  toFun x := op ⟨(GeneralLinearGroup.transposeMulEquiv m x).unop,
    (unop_transposeMulEquiv_mem_ker_map_quotientMk_iff I _).2 x.property⟩
  invFun x := ⟨(GeneralLinearGroup.transposeMulEquiv m x.unop).unop,
    (unop_transposeMulEquiv_mem_ker_map_quotientMk_iff I _).2 x.unop.property⟩
  left_inv x := Subtype.ext <| Units.ext <| by simp
  right_inv x := unop_injective <| Subtype.ext <| Units.ext <| by simp
  map_mul' x y := unop_injective <| Subtype.ext <| Units.ext <| by simp

variable {m}

/-- The matrix underlying the transpose of `x ∈ GL_m(A, I)` is the transpose of `x`. -/
@[simp]
theorem coe_unop_transposeMulEquiv
    (x : (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker) :
    ((I.transposeMulEquiv m x).unop : GL m A) =
      (GeneralLinearGroup.transposeMulEquiv m (x : GL m A)).unop :=
  (rfl)

/-- Transposing twice gives back the matrix. -/
@[simp]
theorem unop_transposeMulEquiv_unop_transposeMulEquiv
    (x : (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker) :
    (I.transposeMulEquiv m (I.transposeMulEquiv m x).unop).unop = x :=
  Subtype.ext <| Units.ext <| by simp

end Transpose

/-! ## The transpose on the image of `κ` -/

section Image

variable {m : Type*} [Fintype m] [DecidableEq m] {C : Type*} [MulOneClass C]
  (κ : (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker →* C)
  (htr : ∀ x, κ x = 1 → κ (I.transposeMulEquiv m x).unop = 1)

include htr in
/-- If the kernel of `κ` is stable under transposition, the value of `κ` at the transpose of `x`
depends only on `κ x`. -/
theorem map_unop_transposeMulEquiv_eq_of_map_eq
    {x y : (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker} (h : κ x = κ y) :
    κ (I.transposeMulEquiv m x).unop = κ (I.transposeMulEquiv m y).unop := by
  have h₁ : κ (x * y⁻¹) = 1 := by rw [map_mul, h, ← map_mul, mul_inv_cancel, map_one]
  have h₂ : κ ((I.transposeMulEquiv m y).unop⁻¹ * (I.transposeMulEquiv m x).unop) = 1 := by
    simpa only [map_mul, map_inv, unop_mul, unop_inv] using htr _ h₁
  calc κ (I.transposeMulEquiv m x).unop
      = κ ((I.transposeMulEquiv m y).unop *
          ((I.transposeMulEquiv m y).unop⁻¹ * (I.transposeMulEquiv m x).unop)) := by
        rw [mul_inv_cancel_left]
    _ = κ (I.transposeMulEquiv m y).unop := by rw [map_mul, h₂, mul_one]

/-- The transpose of a preimage of `c` under `κ`, chosen once for all. -/
private noncomputable def transposeMrangeAux (c : MonoidHom.mrange κ) :
    MonoidHom.mrange κ :=
  ⟨κ (I.transposeMulEquiv m (MonoidHom.mem_mrange.1 c.property).choose).unop, _, rfl⟩

include htr in
private theorem coe_transposeMrangeAux
    (x : (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker) (c : MonoidHom.mrange κ)
    (hx : κ x = c) : (transposeMrangeAux I κ c : C) = κ (I.transposeMulEquiv m x).unop :=
  map_unop_transposeMulEquiv_eq_of_map_eq I κ htr
    ((MonoidHom.mem_mrange.1 c.property).choose_spec.trans hx.symm)

/-- **The transpose on the image of `κ`**: when the kernel of `κ` is stable under transposition,
`κ x ↦ κ xᵀ` is a well-defined map on the image of `κ`
(`Ideal.coe_unop_transposeMrangeEquiv_mk`). It reverses products, so it is an isomorphism onto
the opposite of the image, and it is its own inverse
(`Ideal.unop_transposeMrangeEquiv_unop_transposeMrangeEquiv`). It is defined on the image of `κ`
only. -/
noncomputable def transposeMrangeEquiv :
    MonoidHom.mrange κ ≃* (MonoidHom.mrange κ)ᵐᵒᵖ where
  toFun c := op (transposeMrangeAux I κ c)
  invFun c := transposeMrangeAux I κ c.unop
  left_inv c := by
    obtain ⟨x, hx⟩ := MonoidHom.mem_mrange.1 c.property
    refine Subtype.ext ?_
    dsimp only
    rw [unop_op, coe_transposeMrangeAux I κ htr (I.transposeMulEquiv m x).unop _
      (coe_transposeMrangeAux I κ htr x c hx).symm, unop_transposeMulEquiv_unop_transposeMulEquiv,
      hx]
  right_inv c := by
    obtain ⟨x, hx⟩ := MonoidHom.mem_mrange.1 c.unop.property
    refine unop_injective (Subtype.ext ?_)
    dsimp only
    rw [unop_op, coe_transposeMrangeAux I κ htr (I.transposeMulEquiv m x).unop _
      (coe_transposeMrangeAux I κ htr x c.unop hx).symm,
      unop_transposeMulEquiv_unop_transposeMulEquiv, hx]
  map_mul' c d := by
    obtain ⟨x, hx⟩ := MonoidHom.mem_mrange.1 c.property
    obtain ⟨y, hy⟩ := MonoidHom.mem_mrange.1 d.property
    refine unop_injective (Subtype.ext ?_)
    rw [unop_op, unop_mul, unop_op, unop_op, Submonoid.coe_mul,
      coe_transposeMrangeAux I κ htr (x * y) _ (by rw [map_mul, hx, hy, Submonoid.coe_mul]),
      coe_transposeMrangeAux I κ htr x c hx, coe_transposeMrangeAux I κ htr y d hy, map_mul,
      unop_mul, map_mul]

/-- The transpose on the image of `κ` sends `κ x` to `κ xᵀ`. -/
theorem coe_unop_transposeMrangeEquiv_mk
    (x : (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker) :
    ((I.transposeMrangeEquiv κ htr ⟨κ x, x, rfl⟩).unop : C) =
      κ (I.transposeMulEquiv m x).unop :=
  coe_transposeMrangeAux I κ htr x _ rfl

/-- The transpose on the image of `κ` is its own inverse. -/
theorem transposeMrangeEquiv_symm_apply_op (c : MonoidHom.mrange κ) :
    (I.transposeMrangeEquiv κ htr).symm (op c) = (I.transposeMrangeEquiv κ htr c).unop :=
  (rfl)

/-- Applying the transpose on the image of `κ` twice gives back the element. -/
@[simp]
theorem unop_transposeMrangeEquiv_unop_transposeMrangeEquiv (c : MonoidHom.mrange κ) :
    (I.transposeMrangeEquiv κ htr (I.transposeMrangeEquiv κ htr c).unop).unop = c := by
  rw [← transposeMrangeEquiv_symm_apply_op, op_unop, MulEquiv.symm_apply_apply]

end Image

/-! ## The reflected transpose of a standard form -/

section ReflectedTranspose

variable {n : ℕ} [NeZero n] {I} {g : GL (Fin (n + 1)) A}

/-- The **reflected transpose of a standard form** `g = L(a, y) e_{n,0}(t) R(b, p)`. Since the
reflected transpose `τ` reverses products, exchanges left and right corner matrices and fixes
`e_{n,0}(t)`, the product `τ R(b, p) e_{n,0}(t) τ L(a, y)` is a standard form of `τ g`. Its left
block is the transpose of `b` with its indices rotated back by one, and its right block is the
transpose of `a` with its indices rotated forward by one
(`TauCeti.unop_reflectedTranspose_rightCornerGL`, `TauCeti.unop_reflectedTranspose_leftCornerGL`).
-/
def StandardForm.reflectedTranspose (s : I.StandardForm g) :
    I.StandardForm (reflectedTranspose n g).unop where
  a := ⟨(permutationGL (finRotate n).symm)⁻¹ *
      (GeneralLinearGroup.transposeMulEquiv (Fin n) (s.b : GL (Fin n) A)).unop *
        permutationGL (finRotate n).symm,
    (MonoidHom.normal_ker _).conj_mem' _
      ((unop_transposeMulEquiv_mem_ker_map_quotientMk_iff I _).2 s.b.property) _⟩
  y := s.p ∘ (finRotate n).symm
  t := s.t
  b := ⟨(permutationGL (finRotate n))⁻¹ *
      (GeneralLinearGroup.transposeMulEquiv (Fin n) (s.a : GL (Fin n) A)).unop *
        permutationGL (finRotate n),
    (MonoidHom.normal_ker _).conj_mem' _
      ((unop_transposeMulEquiv_mem_ker_map_quotientMk_iff I _).2 s.a.property) _⟩
  p := s.y ∘ finRotate n
  y_mem _ := s.p_mem _
  t_mem := s.t_mem
  p_mem _ := s.y_mem _
  mul_eq := by
    have h := congr_arg (fun x ↦ (TauCeti.reflectedTranspose n x).unop) s.mul_eq
    simp only [map_mul, unop_mul, unop_reflectedTranspose_rightCornerGL,
      unop_reflectedTranspose_transvectionUnit_last_zero, unop_reflectedTranspose_leftCornerGL] at h
    rw [← h, mul_assoc]

variable {C : Type*} [MulOneClass C]
  (κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C)

/-- If `κ` is invariant under conjugation by permutation matrices, the value of the reflected
transpose of a standard form `s` is `κ(bᵀ) κ(aᵀ)`, for `a` and `b` the blocks of `s`. -/
theorem StandardForm.value_reflectedTranspose
    (hperm : ∀ σ : Equiv.Perm (Fin n),
      ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
        (x' : GL (Fin n) A) =
          permutationGL σ * (x : GL (Fin n) A) * (permutationGL σ)⁻¹ → κ x' = κ x)
    (s : I.StandardForm g) :
    s.reflectedTranspose.value κ =
      κ (I.transposeMulEquiv (Fin n) s.b).unop * κ (I.transposeMulEquiv (Fin n) s.a).unop := by
  rw [StandardForm.value_def]
  congr 1
  · exact hperm (finRotate n).symm⁻¹ _ _ (by rw [map_inv, inv_inv]; rfl)
  · exact hperm (finRotate n)⁻¹ _ _ (by rw [map_inv, inv_inv]; rfl)

variable
  (hrel : ∀ t ∈ I, ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
    I.OrientedRel 0 t ((x : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)
      ((x' : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) → κ x = κ x')
  (hconj : ∀ e ∈ elementarySubgroup (Fin n) A,
    ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
      (x' : GL (Fin n) A) = e * x * e⁻¹ → κ x' = κ x)
  (hperm : ∀ σ : Equiv.Perm (Fin n),
    ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
      (x' : GL (Fin n) A) =
        permutationGL σ * (x : GL (Fin n) A) * (permutationGL σ)⁻¹ → κ x' = κ x)
  (htr : ∀ x, κ x = 1 → κ (I.transposeMulEquiv (Fin n) x).unop = 1)

include hrel hconj hperm in
/-- **The reflected formula**: under the hypotheses of `Ideal.StandardForm.value_eq_value`,
invariance under conjugation by permutation matrices and transpose-stability of the kernel of
`κ`, the value function at the reflected transpose of `g` is the transpose, on the image of `κ`,
of its value at `g`. Both sides are `1` when `g` has no standard form. -/
theorem standardFormValue_reflectedTranspose (g : GL (Fin (n + 1)) A) :
    I.standardFormValue κ (reflectedTranspose n g).unop =
      ((I.transposeMrangeEquiv κ htr ⟨_, I.standardFormValue_mem_mrange κ g⟩).unop : C) := by
  rcases isEmpty_or_nonempty (I.StandardForm g) with h | h
  · have h' : IsEmpty (I.StandardForm (reflectedTranspose n g).unop) :=
      ⟨fun s' ↦ h.false <| unop_reflectedTranspose_unop_reflectedTranspose g ▸
        s'.reflectedTranspose⟩
    have h₁ : (⟨_, I.standardFormValue_mem_mrange κ g⟩ : MonoidHom.mrange κ) = 1 :=
      Subtype.ext (standardFormValue_of_isEmpty κ h)
    rw [standardFormValue_of_isEmpty κ h', h₁, map_one, unop_one, OneMemClass.coe_one]
  · obtain ⟨s⟩ := h
    have h₁ : (⟨_, I.standardFormValue_mem_mrange κ g⟩ : MonoidHom.mrange κ) =
        ⟨κ (s.a * s.b), _, rfl⟩ :=
      Subtype.ext ((standardFormValue_eq_value κ hrel hconj s).trans
        ((StandardForm.value_def κ s).trans (map_mul κ _ _).symm))
    rw [standardFormValue_eq_value κ hrel hconj s.reflectedTranspose,
      StandardForm.value_reflectedTranspose κ hperm, h₁, coe_unop_transposeMrangeEquiv_mk,
      map_mul, unop_mul, map_mul]

include hrel hconj hperm htr in
/-- **The conjugation stabilizer of the value function is stable under the reflected transpose**:
if conjugation by `g` preserves every value of `f`, so does conjugation by the reflected
transpose of `g`. -/
theorem unop_reflectedTranspose_mem_conjStabilizer
    (hg : g ∈ Function.conjStabilizer (I.standardFormValue κ)) :
    (reflectedTranspose n g).unop ∈ Function.conjStabilizer (I.standardFormValue κ) := by
  refine Function.mem_conjStabilizer_iff.2 fun x ↦ ?_
  obtain ⟨x, rfl⟩ : ∃ x', (reflectedTranspose n x').unop = x :=
    ⟨_, unop_reflectedTranspose_unop_reflectedTranspose x⟩
  have h : (reflectedTranspose n g).unop * (reflectedTranspose n x).unop *
      ((reflectedTranspose n g).unop)⁻¹ = (reflectedTranspose n (g⁻¹ * x * g)).unop := by
    simp only [map_mul, map_inv, unop_mul, unop_inv, mul_assoc]
  have hfx : I.standardFormValue κ (g⁻¹ * x * g) = I.standardFormValue κ x := by
    simpa using Function.map_conj_of_mem_conjStabilizer (inv_mem hg) x
  rw [h, standardFormValue_reflectedTranspose κ hrel hconj hperm htr,
    standardFormValue_reflectedTranspose κ hrel hconj hperm htr]
  simp only [hfx]

end ReflectedTranspose

end Ideal
