/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.BilinearMap

import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Bilinear maps from their values on bases

A bilinear map is determined by its values on pairs of basis vectors, and these values can be
prescribed arbitrarily. `Module.Basis.constr₂` is the resulting bilinear map, the two-variable
counterpart of Mathlib's `Module.Basis.constr`; no finiteness of the bases is needed. Properties
of a bilinear map that are linear in each argument can be checked on bases or on spanning sets.

## Main definitions

* `Module.Basis.constr₂`: the bilinear map with prescribed values on pairs of basis vectors.

## Main results

* `LinearMap.apply_eq_neg_apply_of_basis`: a bilinear map that is skew-symmetric on a basis is
  skew-symmetric.
* `LinearMap.den_apply_apply_eq_one_of_mem_span`: a rational-valued `ℤ`-bilinear map that is
  integral on two sets is integral on their spans.
-/

public section

namespace Module.Basis

variable {ι κ R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
  [AddCommMonoid P] [Module R M] [Module R N] [Module R P]

/-- The bilinear map with prescribed values `f i j` on the pairs of basis vectors `b i`, `b' j`. -/
noncomputable def constr₂ (b : Basis ι R M) (b' : Basis κ R N) (f : ι → κ → P) :
    M →ₗ[R] N →ₗ[R] P :=
  b.constr R fun i ↦ b'.constr R (f i)

@[simp]
theorem constr₂_basis (b : Basis ι R M) (b' : Basis κ R N) (f : ι → κ → P) (i : ι) (j : κ) :
    b.constr₂ b' f (b i) (b' j) = f i j := by
  simp [constr₂, constr_basis]

end Module.Basis

namespace LinearMap

/-- A bilinear map that is skew-symmetric on the vectors of a basis is skew-symmetric. -/
theorem apply_eq_neg_apply_of_basis {ι R M P : Type*} [CommSemiring R] [AddCommMonoid M]
    [AddCommGroup P] [Module R M] [Module R P] (b : Module.Basis ι R M) {B : M →ₗ[R] M →ₗ[R] P}
    (h : ∀ i j, B (b i) (b j) = -B (b j) (b i)) (x y : M) : B x y = -B y x := by
  have hB : B = -B.flip := ext_basis b b fun i j ↦ by simpa using h i j
  exact congr_fun₂ hB x y

/-- A rational-valued `ℤ`-bilinear map that takes integer values on two sets takes integer values
on their spans. -/
theorem den_apply_apply_eq_one_of_mem_span {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (B : M →ₗ[ℤ] N →ₗ[ℤ] ℚ) {s : Set M} {t : Set N} (h : ∀ x ∈ s, ∀ y ∈ t, (B x y).den = 1)
    {x : M} {y : N} (hx : x ∈ Submodule.span ℤ s) (hy : y ∈ Submodule.span ℤ t) :
    (B x y).den = 1 := by
  obtain ⟨n, hn⟩ := BilinMap.apply_apply_mem_of_mem_span
    (range (Int.castAddHom ℚ).toIntLinearMap) s t B
    (fun x hx y hy ↦ ⟨_, Rat.intCast_num_of_den_eq_one (h x hx y hy)⟩) x y hx hy
  rw [← hn]
  exact Rat.den_intCast n

end LinearMap
