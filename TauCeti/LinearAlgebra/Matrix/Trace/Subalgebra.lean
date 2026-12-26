/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Matrix traces and polynomial trace elements in a submodule or subalgebra

Let `K` be an `R`-algebra, `S` an index type and `𝕋` an `R`-submodule of `S → K`. This file shows
that the traces of a family of matrices indexed by `S` lie in `𝕋` if the coefficients of degree
`card n - 1` of their characteristic polynomials do. It also shows that, if the traces of a family
of representations `ρ x`, `x ∈ S`, lie in `𝕋`, then so do the traces of the `P(ρ x h) * ρ x g` for
polynomials `P` over `R`. When `𝕋` is an `R`-subalgebra, it packages the latter as elements of `𝕋`.
The model case is a Hecke algebra `𝕋`, viewed as functions on its systems of eigenvalues `x ∈ S`,
and the Galois representations `ρ x` attached to them.

* `TauCeti.trace_mem_submodule_of_charpoly_coeff_mem`: if the degree-`(card n - 1)` coefficient of
  `(M x).charpoly` lies in `𝕋`, then `fun x ↦ (M x).trace` lies in `𝕋`.
* `TauCeti.trace_aeval_mul_mem_submodule`: for a family of monoid representations
  `ρ : S → G →* Matrix n n K` whose traces lie in `𝕋`, the function
  `x ↦ (Polynomial.aeval (ρ x h) P * ρ x g).trace` lies in `𝕋` for every `P : R[X]` and `h, g : G`.
* `TauCeti.traceElement hρ P h g`: this function as an element of a subalgebra `𝕋`, written
  `tr[P(h) g]`. It is `R`-linear in `P` (`TauCeti.traceElement_add`, `TauCeti.traceElement_sub`,
  `TauCeti.traceElement_smul`), and for `P = 1` it is the trace of `ρ x g`
  (`TauCeti.traceElement_one`).
* `TauCeti.traceElement_X_sub_one_mul`: `tr[((X - 1) P)(h) g] = tr[P(h) (h g)] - tr[P(h) g]`, with
  the case `P = 1` in `TauCeti.traceElement_one_mul_sub_eq`.

## Provenance

Adapted from `New.Patching.BaseLevel.traceElement` and `New.Patching.BaseLevel.tameTrace_one` in
`grh/src/New/Congruences/FirstOrder/TiedTraces.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `ℓ`-adic Hecke algebras and Galois
representations to an arbitrary `R`-subalgebra of `S → K` and an arbitrary family of monoid
representations `S → G →* Matrix n n K`.
-/

public section

open Matrix Polynomial

namespace TauCeti

variable {R K S n G : Type*} [Fintype n] [DecidableEq n]

/-- If the coefficient of degree `Fintype.card n - 1` of `(M x).charpoly` lies in `𝕋`, then
`fun x ↦ (M x).trace` lies in `𝕋`. -/
theorem trace_mem_submodule_of_charpoly_coeff_mem [Ring R] [CommRing K] [Module R K]
    {𝕋 : Submodule R (S → K)} {M : S → Matrix n n K}
    (hM : (fun x ↦ (M x).charpoly.coeff (Fintype.card n - 1)) ∈ 𝕋) :
    (fun x ↦ (M x).trace) ∈ 𝕋 := by
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · have hzero : (fun x ↦ (M x).trace) = 0 := by
      funext x
      simp [Matrix.trace]
    rw [hzero]
    exact 𝕋.zero_mem
  · have hneg : (fun x ↦ (M x).trace) = -fun x ↦ (M x).charpoly.coeff (Fintype.card n - 1) := by
      funext x
      simp [Matrix.trace_eq_neg_charpoly_coeff]
    rw [hneg]
    exact neg_mem hM

variable [Monoid G]

section Semiring

variable [CommSemiring R] [Semiring K] [Algebra R K]

/-- For a family of matrix representations `ρ : S → G →* Matrix n n K` whose traces lie in an
`R`-submodule `𝕋` of `S → K`, the polynomial trace function
`x ↦ (Polynomial.aeval (ρ x h) P * ρ x g).trace` lies in `𝕋` for every `P : R[X]` and `h, g : G`. -/
theorem trace_aeval_mul_mem_submodule {𝕋 : Submodule R (S → K)}
    {ρ : S → G →* Matrix n n K} (hρ : ∀ g : G, (fun x ↦ (ρ x g).trace) ∈ 𝕋)
    (P : R[X]) (h g : G) :
    (fun x ↦ (Polynomial.aeval (ρ x h) P * ρ x g).trace) ∈ 𝕋 := by
  have heq : (fun x ↦ (Polynomial.aeval (ρ x h) P * ρ x g).trace) =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k • fun x ↦ (ρ x (h ^ k * g)).trace := by
    funext x
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, Matrix.trace_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Pi.smul_apply, smul_mul_assoc, Matrix.trace_smul, map_mul, map_pow]
  rw [heq]
  exact sum_mem fun k _ ↦ 𝕋.smul_mem (P.coeff k) (hρ (h ^ k * g))

variable {𝕋 : Subalgebra R (S → K)} {ρ : S → G →* Matrix n n K}
  (hρ : ∀ g : G, (fun x ↦ (ρ x g).trace) ∈ 𝕋)

/-- The polynomial trace element `tr[P(h) g]`: the function
`x ↦ (Polynomial.aeval (ρ x h) P * ρ x g).trace` as an element of the `R`-subalgebra
`𝕋 : Subalgebra R (S → K)`. -/
noncomputable def traceElement (P : R[X]) (h g : G) : 𝕋 :=
  ⟨fun x ↦ (Polynomial.aeval (ρ x h) P * ρ x g).trace,
    trace_aeval_mul_mem_submodule (𝕋 := Subalgebra.toSubmodule 𝕋) hρ P h g⟩

/-- The value of `traceElement hρ P h g` at `x` is the trace of `P(ρ x h) * ρ x g`. -/
@[simp]
theorem traceElement_apply (P : R[X]) (h g : G) (x : S) :
    (traceElement hρ P h g).val x = (Polynomial.aeval (ρ x h) P * ρ x g).trace := by
  rfl

/-- For `P = 1` the trace element is the trace of `ρ x g`, whatever `h` is. -/
@[simp]
theorem traceElement_one (h g : G) :
    traceElement hρ 1 h g = ⟨fun x ↦ (ρ x g).trace, hρ g⟩ := by
  ext x
  simp

/-- The trace element is additive in the polynomial. -/
theorem traceElement_add (P Q : R[X]) (h g : G) :
    traceElement hρ (P + Q) h g = traceElement hρ P h g + traceElement hρ Q h g := by
  ext x
  simp [add_mul]

/-- The trace element commutes with multiplication of the polynomial by a scalar. -/
theorem traceElement_smul (r : R) (P : R[X]) (h g : G) :
    traceElement hρ (r • P) h g = r • traceElement hρ P h g := by
  ext x
  simp

end Semiring

section Ring

variable [CommRing R] [Ring K] [Algebra R K] {𝕋 : Subalgebra R (S → K)}
  {ρ : S → G →* Matrix n n K} (hρ : ∀ g : G, (fun x ↦ (ρ x g).trace) ∈ 𝕋)

/-- The trace element is compatible with subtraction of polynomials. -/
theorem traceElement_sub (P Q : R[X]) (h g : G) :
    traceElement hρ (P - Q) h g = traceElement hρ P h g - traceElement hρ Q h g := by
  ext x
  simp [sub_mul]

/-- Multiplying the polynomial by `X - 1` takes the difference of the trace elements at `h * g` and
at `g`. -/
theorem traceElement_X_sub_one_mul (P : R[X]) (h g : G) :
    traceElement hρ ((X - 1) * P) h g =
      traceElement hρ P h (h * g) - traceElement hρ P h g := by
  ext x
  simp [mul_comm (X - 1) P, mul_sub, sub_mul, mul_assoc]

/-- The difference of the traces at `γ * g` and at `g` is the trace element `tr[(γ - 1) g]`. -/
theorem traceElement_one_mul_sub_eq (h γ g : G) :
    traceElement hρ 1 h (γ * g) - traceElement hρ 1 h g = traceElement hρ (X - 1) γ g := by
  simpa using (traceElement_X_sub_one_mul hρ 1 γ g).symm

end Ring

end TauCeti
