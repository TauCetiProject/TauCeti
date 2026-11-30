/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Orthogonal families and complements

An indexed family `v` is orthogonal for a sesquilinear map `B` when `B (v i) (v j) = 0` for
`i ≠ j`. Rescaling each member of the family by a scalar keeps it orthogonal; in particular
rescaling the members of a basis by units, as in `Module.Basis.unitsSMul`, gives an orthogonal
basis. For a bilinear pairing of vector spaces, we also compute the change in an orthogonal
complement when the subspace is intersected with the orthogonal of a finite-dimensional subspace.

## Main results

* `LinearMap.IsOrthoᵢ.smul`: rescaling the members of an orthogonal family keeps it orthogonal.
* `LinearMap.IsOrthoᵢ.unitsSMul`: rescaling an orthogonal basis by units keeps it orthogonal.
* `Submodule.orthogonalBilin_inf_orthogonalBilin_flip`: for finite-dimensional `X`,
  the right orthogonal of `S ∩ ᗮX` is `Sᗮ + X`.
-/

public section

open Module

namespace LinearMap.IsOrthoᵢ

variable {R R₁ M M₁ ι : Type*} [CommSemiring R] [CommSemiring R₁] [AddCommMonoid M₁]
  [Module R₁ M₁] [AddCommMonoid M] [Module R M] {I₁ I₁' : R₁ →+* R}
  {B : M₁ →ₛₗ[I₁] M₁ →ₛₗ[I₁'] M}

/-- Rescaling the members of an orthogonal family keeps it orthogonal. -/
theorem smul {v : ι → M₁} (hv : B.IsOrthoᵢ v) (c : ι → R₁) : B.IsOrthoᵢ fun i => c i • v i := by
  intro i j hij
  simp only [Function.onFun, map_smulₛₗ, LinearMap.smul_apply, LinearMap.isOrthoᵢ_def.1 hv i j hij,
    smul_zero]

/-- Rescaling the members of an orthogonal basis by units keeps it orthogonal. -/
theorem unitsSMul {b : Basis ι R₁ M₁} (hb : B.IsOrthoᵢ b) (c : ι → R₁ˣ) :
    B.IsOrthoᵢ (b.unitsSMul c) := by
  have h : ⇑(b.unitsSMul c) = fun i => (c i : R₁) • b i :=
    funext fun i => by rw [Basis.unitsSMul_apply, Units.smul_def]
  rw [h]
  exact hb.smul _

end LinearMap.IsOrthoᵢ

namespace Submodule

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- For a finite-dimensional subspace `X`, imposing orthogonality to `X` on `S` enlarges
the orthogonal of `S` by exactly `X`. The two orthogonals use opposite sides of the pairing. -/
theorem orthogonalBilin_inf_orthogonalBilin_flip (S : Submodule K M) (B : M →ₗ[K] N →ₗ[K] K)
    (X : Submodule K N) [FiniteDimensional K X] :
    (S ⊓ X.orthogonalBilin B.flip).orthogonalBilin B = S.orthogonalBilin B ⊔ X := by
  rw [← comap_dualAnnihilator_eq_orthogonalBilin B, Subspace.dualAnnihilator_inf_eq,
    ← dualCoannihilator_map_eq_orthogonalBilin (B := B.flip) X,
    Subspace.dualCoannihilator_dualAnnihilator_eq, ← comap_dualAnnihilator_eq_orthogonalBilin B S]
  have h := comap_map_sup_of_comap_le (p := S.dualAnnihilator.comap B.flip ⊔ X)
    (f := B.flip) (q := S.dualAnnihilator) le_sup_left
  rwa [map_sup, sup_right_comm, sup_eq_right.mpr (map_comap_le B.flip S.dualAnnihilator)] at h

/-- For a scalar-valued pairing, the left orthogonal of the right orthogonal of a
finite-dimensional subspace is its sum with the left kernel of the pairing. -/
theorem orthogonalBilin_flip_orthogonalBilin (X : Submodule K M) [FiniteDimensional K X]
    (B : M →ₗ[K] N →ₗ[K] K) :
    (X.orthogonalBilin B).orthogonalBilin B.flip = X ⊔ B.ker := by
  simpa only [LinearMap.flip_flip, top_inf_eq, orthogonalBilin_top_eq_ker, sup_comm] using
    (⊤ : Submodule K N).orthogonalBilin_inf_orthogonalBilin_flip B.flip X

end Submodule
