/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import TauCeti.LinearAlgebra.Complex.Complexification

/-!
# The complexification of a real basis

A basis `(b_i)` of a real vector space `X` is also a basis of its complexification
`X_ℂ = X ⊕ i X` over `ℂ` (`Module.Basis.complexification`), with the same vectors `b_i ∈ X ⊆ X_ℂ`.
The coordinates of `x + i y` in it are `b_i*(x) + i b_i*(y)`
(`Module.Basis.complexification_repr_apply`): the complex coordinates of a vector are read from the
real coordinates of its real and imaginary parts. It is the basis that `X ⊆ X_ℂ`, a base change
of `X` to `ℂ` (`TauCeti.Complexification.isBaseChange`), deduces from `b` (`IsBaseChange.basis`).

## Main definitions

* `Module.Basis.complexification`: the basis of `X_ℂ` over `ℂ` with the vectors of a real basis of
  `X`.
-/

public section

noncomputable section

namespace Module.Basis

open TauCeti TauCeti.Complexification

variable {ι X : Type*} [AddCommGroup X] [Module ℝ X]

/-- The **complexification** of a basis `(b_i)` of a real vector space `X`: the basis of its
complexification `X_ℂ` over `ℂ` with the same vectors `b_i`, deduced from `b` by the base change
`X ⊆ X_ℂ` (`TauCeti.Complexification.isBaseChange`). -/
def complexification (b : Basis ι ℝ X) : Basis ι ℂ (Complexification X) :=
  (Complexification.isBaseChange X).basis b

@[simp]
theorem complexification_apply (b : Basis ι ℝ X) (i : ι) :
    b.complexification i = Complexification.ofReal (b i) := by
  rw [complexification]
  simpa using (Complexification.isBaseChange X).basis_apply b i

/-- The coordinates of `x + i y` in the complexification of a real basis `b` are
`b_i*(x) + i b_i*(y)`. -/
@[simp]
theorem complexification_repr_apply (b : Basis ι ℝ X) (z : Complexification X) (i : ι) :
    b.complexification.repr z i = b.repr z.re i + Complex.I * b.repr z.im i := by
  have h : ∀ x : X, b.complexification.repr (Complexification.ofReal x) i = b.repr x i :=
    fun x ↦ by
      rw [complexification]
      simpa using (Complexification.isBaseChange X).basis_repr_comp_apply b x i
  conv_lhs => rw [← re_add_I_smul_im z]
  rw [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  exact congrArg₂ _ (h _) (congrArg _ (h _))

theorem complexification_coord_apply (b : Basis ι ℝ X) (z : Complexification X) (i : ι) :
    b.complexification.coord i z = b.coord i z.re + Complex.I * b.coord i z.im :=
  complexification_repr_apply b z i

end Module.Basis
