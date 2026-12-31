/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Basic

/-!
# The invariant metric of Appell–Humbert data

Let `D = (B, χ)` be an Appell–Humbert datum for a subgroup `L` of a complex normed space `V`
(`TauCeti.AppellHumbertData`). Its factor of automorphy has absolute value

`|e_l (z)| = exp ((Re B (z + l, z + l) - Re B (z, z)) / 2)`

(`TauCeti.AppellHumbertData.norm_factor_eq_exp_sub`), since the real part of `B` is symmetric. So
for a function `f` with `f (z + l) = e_l (z) f (z)`, for instance a theta function, the function
`|f (z)|² exp (-Re B (z, z))` is `L`-periodic
(`TauCeti.AppellHumbertData.periodic_norm_sq_mul_exp`). In other words, `exp (-Re B (z, z))` is a
Hermitian metric on the trivial line bundle on `V` that is invariant under the action of `L` through
the factor of automorphy, and it defines a metric on the line bundle of `D` on `V ⧸ L`. For the
datum of a Hermitian form `H` (`TauCeti.AppellHumbertData.ofHermitian`), where
`B (u, z) = π H (z, u)`, it is the classical metric `exp (-π H (z, z))`.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, Chapter 2.
-/

public section

open Complex
namespace TauCeti.AppellHumbertData

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  (D : AppellHumbertData L)

/-- The absolute value of the factor of automorphy is `exp (Re B (l, z) + Re B (l, l) / 2)`. -/
@[simp]
theorem norm_factor (l : L) (z : V) :
    ‖D.factor l z‖ = Real.exp ((D.form l z).re + (D.form l l).re / 2) := by
  rw [factor_def, norm_mul, Circle.norm_coe, one_mul, norm_exp, add_re, div_ofNat_re]

/-- The absolute value of the factor of automorphy is a coboundary: it is
`exp ((Re B (z + l, z + l) - Re B (z, z)) / 2)`. -/
theorem norm_factor_eq_exp_sub (l : L) (z : V) :
    ‖D.factor l z‖ =
      Real.exp (((D.form (z + l) (z + l)).re - (D.form z z).re) / 2) := by
  rw [norm_factor]
  congr 1
  simp only [map_add, _root_.add_apply, add_re, D.re_form_comm z l]
  ring

/-- **The metric `exp (-Re B (z, z))` is invariant**: if `f (z + l) = e_l (z) f (z)`, then the
function `|f (z)|² exp (-Re B (z, z))` has the period `l`. -/
theorem periodic_norm_sq_mul_exp {f : V → ℂ} {l : L}
    (hf : ∀ z, f (z + l) = D.factor l z * f z) :
    Function.Periodic (fun z ↦ ‖f z‖ ^ 2 * Real.exp (-(D.form z z).re)) l := fun z ↦ by
  simp only [hf, norm_mul, norm_factor_eq_exp_sub, mul_pow, ← Real.exp_natCast_mul]
  rw [mul_right_comm, ← Real.exp_add, mul_comm]
  congr 2
  push_cast
  ring

end TauCeti.AppellHumbertData
