/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Pi
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Basic

/-!
# Polynomial functions on the special linear group

The `k`-valued functions on `SL n k` given by a polynomial in the matrix entries form a subalgebra
of all functions. It is defined as the image of the algebra
`TauCeti.Matrix.GeneralLinearGroup.polynomialFunctions` of polynomial functions on `GL n k` under
restriction along `SL n k → GL n k`. Since the determinant is `1` on `SL n k`, restricting the
rational functions on `GL n k` gives nothing more.

## Main definitions

* `TauCeti.Matrix.SpecialLinearGroup.polynomialFunctions`: the subalgebra of polynomial functions
  on `SL (Fin n) k`.

## Main results

* `TauCeti.Matrix.SpecialLinearGroup.polynomialFunctions_def`: it is the image of the polynomial
  functions on `GL n k` under restriction.
* `TauCeti.Matrix.SpecialLinearGroup.mem_polynomialFunctions`: its elements are the functions given
  by evaluating a polynomial at the matrix entries.
* `TauCeti.Matrix.SpecialLinearGroup.comp_toGL_mem_polynomialFunctions`: a polynomial function on
  `GL n k` restricts to a polynomial function on `SL n k`.
-/

public section

open Matrix MvPolynomial

namespace TauCeti.Matrix.SpecialLinearGroup

variable {k : Type*} [CommRing k] {n : ℕ}

variable (k n) in
/-- **The polynomial functions on `SL n k`**: the restrictions to `SL n k` of the polynomial
functions on `GL n k`. By `TauCeti.Matrix.SpecialLinearGroup.mem_polynomialFunctions` these are the
functions obtained by evaluating a polynomial in the matrix entries. -/
noncomputable def polynomialFunctions :
    Subalgebra k (_root_.Matrix.SpecialLinearGroup (Fin n) k → k) :=
  (GeneralLinearGroup.polynomialFunctions k n).map
    (TauCeti.AlgHom.funLeft k (fun _ : GL (Fin n) k => k) _root_.Matrix.SpecialLinearGroup.toGL)

/-- **The polynomial functions on `SL n k` are the image of those on `GL n k`** under restriction
along `SL n k → GL n k`. -/
theorem polynomialFunctions_def :
    polynomialFunctions k n = (GeneralLinearGroup.polynomialFunctions k n).map
      (TauCeti.AlgHom.funLeft k (fun _ : GL (Fin n) k => k)
        _root_.Matrix.SpecialLinearGroup.toGL) :=
  (rfl)

/-- **Membership in the polynomial functions on `SL n k`**: `f` is polynomial exactly when some
polynomial in the matrix entries evaluates to `f s` at every `s`. -/
theorem mem_polynomialFunctions {f : _root_.Matrix.SpecialLinearGroup (Fin n) k → k} :
    f ∈ polynomialFunctions k n ↔ ∃ P : MvPolynomial (Fin n × Fin n) k,
      ∀ s : _root_.Matrix.SpecialLinearGroup (Fin n) k,
        f s = MvPolynomial.eval (fun p => (s : Matrix (Fin n) (Fin n) k) p.1 p.2) P := by
  rw [polynomialFunctions_def, Subalgebra.mem_map]
  constructor
  · rintro ⟨F, hF, rfl⟩
    obtain ⟨P, hP⟩ := GeneralLinearGroup.mem_polynomialFunctions.mp hF
    exact ⟨P, fun s => (AlgHom.funLeft_apply _ F s).trans (hP _)⟩
  · rintro ⟨P, hP⟩
    exact ⟨_, GeneralLinearGroup.mem_polynomialFunctions.mpr ⟨P, fun _ => rfl⟩,
      funext fun s => (AlgHom.funLeft_apply _ _ s).trans (hP s).symm⟩

/-- A polynomial function on `GL n k` restricts to a polynomial function on `SL n k`. -/
theorem comp_toGL_mem_polynomialFunctions {f : GL (Fin n) k → k}
    (hf : f ∈ GeneralLinearGroup.polynomialFunctions k n) :
    (fun s => f (_root_.Matrix.SpecialLinearGroup.toGL s)) ∈ polynomialFunctions k n :=
  Subalgebra.mem_map.mpr ⟨f, hf, funext (AlgHom.funLeft_apply _ f)⟩

/-- The matrix entries themselves are polynomial functions. -/
@[simp]
theorem entry_mem_polynomialFunctions (i j : Fin n) :
    (fun s : _root_.Matrix.SpecialLinearGroup (Fin n) k => (s : Matrix (Fin n) (Fin n) k) i j) ∈
      polynomialFunctions k n :=
  comp_toGL_mem_polynomialFunctions (GeneralLinearGroup.entry_mem_polynomialFunctions i j)

end TauCeti.Matrix.SpecialLinearGroup
