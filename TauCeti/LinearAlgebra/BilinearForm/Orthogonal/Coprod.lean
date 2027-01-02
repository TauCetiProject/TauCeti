/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# Adding a separating family to vectors orthogonal to it

Let `B` be a bilinear form on `E`, and let `j : V → E` be a linear map which pulls `B` back to a
left-separating form `η` on `V`. A vector `x + j v`, where `x` is left orthogonal to the image of
`j`, is then a null vector of `B` only if `v = 0`. So the null vectors of `B` in the sum of the
image of `j` and a submodule left orthogonal to it all lie in that submodule, and such a sum is
direct.

These facts apply to the sum of a possibly degenerate part and a nondegenerate one inside a space
with a possibly degenerate form, for instance the sum of the orbit directions and a symplectic slice
at a point of a Hamiltonian action with isotropic orbit, which is the orthogonal of the orbit
directions.

## Main results

* `LinearMap.BilinForm.apply_add_eq_zero_iff_of_separatingLeft`: `x + j v` is a null vector exactly
  when `v = 0` and `x` is a null vector.
* `LinearMap.BilinForm.injective_coprod_of_separatingLeft`: if `f` is injective with values left
  orthogonal to the image of `j`, then `(w, v) ↦ f w + j v` is injective.
-/

public section

namespace LinearMap.BilinForm

variable {R E V W : Type*} [CommRing R] [AddCommGroup E] [Module R E] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] {B : LinearMap.BilinForm R E} {η : LinearMap.BilinForm R V}
  {j : V →ₗ[R] E}

/-- Let `j` pull `B` back to a left-separating form, and let `x` be left orthogonal to the image of
`j`. Then `x + j v` is a null vector of `B` exactly when `v = 0` and `x` is a null vector. -/
theorem apply_add_eq_zero_iff_of_separatingLeft (hη : η.SeparatingLeft)
    (hj : ∀ v v', B (j v) (j v') = η v v') {x : E} (hx : ∀ v, B x (j v) = 0) {v : V} :
    B (x + j v) = 0 ↔ v = 0 ∧ B x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h.1, h.2]⟩
  obtain rfl : v = 0 := hη v fun v' ↦ by simpa [hx, hj] using LinearMap.congr_fun h (j v')
  exact ⟨rfl, by simpa using h⟩

/-- Let `j` pull `B` back to a left-separating form, and let `f` be an injective linear map with
values left orthogonal to the image of `j`. Then `(w, v) ↦ f w + j v` is injective. -/
theorem injective_coprod_of_separatingLeft (hη : η.SeparatingLeft)
    (hj : ∀ v v', B (j v) (j v') = η v v') {f : W →ₗ[R] E} (hf : Function.Injective f)
    (hfj : ∀ w v, B (f w) (j v) = 0) : Function.Injective (f.coprod j) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨w, v⟩ hwv
  rw [LinearMap.coprod_apply] at hwv
  obtain ⟨rfl, -⟩ := (apply_add_eq_zero_iff_of_separatingLeft hη hj (hfj w)).1
    ((congrArg B hwv).trans (map_zero B))
  exact Prod.ext (hf (by simpa using hwv)) rfl

end LinearMap.BilinForm
