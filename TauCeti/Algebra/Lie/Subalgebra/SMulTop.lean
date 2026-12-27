/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The rescaled Lie subalgebra `a • L`

For a Lie algebra `L` over a commutative ring `R` and a scalar `a ∈ R`, the multiples `a • x` of
the elements of `L` form a Lie subalgebra `LieSubalgebra.smulTop R L a`, since
`⁅a • x, a • y⁆ = a • (a • ⁅x, y⁆)`. Its underlying submodule is the pointwise multiple `a • ⊤`.
When `a` is a regular scalar on `L`, multiplication by `a` identifies `L` with `a • L` as modules,
so every basis `b` of `L` gives the basis `a • b` of `a • L` (`Module.Basis.smulTop`).

For a Lie lattice `L` over a discrete valuation ring with uniformiser `π`, the Lie subalgebras
`πⁿ • L` are the lattices whose completed enveloping algebras are the deformations
`Û(πⁿ L)_K` of Ardakov and Wadsley.

## References

* K. Ardakov and S. J. Wadsley, *On irreducible representations of compact p-adic analytic
  groups*, Annals of Mathematics 178 (2013), §3.5 and §3.7.
-/

public section

open scoped Pointwise

namespace LieSubalgebra

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The Lie subalgebra `a • L` of the multiples of the elements of `L` by a scalar `a`. Its
underlying submodule is the pointwise multiple `a • ⊤`. -/
def smulTop (a : R) : LieSubalgebra R L where
  toSubmodule := a • ⊤
  lie_mem' := by
    rintro _ _ ⟨x, -, rfl⟩ ⟨y, -, rfl⟩
    exact ⟨a • ⁅x, y⁆, trivial, by simp only [DistribSMul.toLinearMap_apply, smul_lie, lie_smul]⟩

variable {R L}

@[simp]
theorem toSubmodule_smulTop (a : R) : (smulTop R L a).toSubmodule = a • ⊤ :=
  (rfl)

@[simp]
theorem mem_smulTop {a : R} {x : L} : x ∈ smulTop R L a ↔ ∃ y : L, a • y = x := by
  rw [← mem_toSubmodule, toSubmodule_smulTop, Submodule.mem_smul_pointwise_iff_exists]
  simp

theorem smul_mem_smulTop (a : R) (x : L) : a • x ∈ smulTop R L a :=
  mem_smulTop.2 ⟨x, rfl⟩

@[simp]
theorem smulTop_one : smulTop R L 1 = ⊤ :=
  eq_top_iff.2 fun x _ => mem_smulTop.2 ⟨x, one_smul R x⟩

/-- Multiples of `a * c` are multiples of `c`. -/
theorem smulTop_mul_le (a c : R) : smulTop R L (a * c) ≤ smulTop R L c := by
  intro _ hx
  obtain ⟨x, rfl⟩ := mem_smulTop.1 hx
  exact mem_smulTop.2 ⟨a • x, by rw [smul_comm, mul_smul]⟩

end LieSubalgebra

noncomputable section

namespace Module.Basis

open LieSubalgebra

variable {R L ι : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {a : R}

/-- Multiplication by a regular scalar `a` as a linear equivalence from `L` onto `a • L`. -/
private def smulTopEquiv (ha : IsSMulRegular L a) : L ≃ₗ[R] smulTop R L a :=
  LinearEquiv.ofBijective
    { toFun x := ⟨a • x, smul_mem_smulTop a x⟩
      map_add' x y := Subtype.ext (smul_add a x y)
      map_smul' c x := Subtype.ext (smul_comm a c x) }
    ⟨fun x y hxy => ha (congrArg Subtype.val hxy), fun ⟨_, hy⟩ => by
      obtain ⟨x, rfl⟩ := mem_smulTop.1 hy
      exact ⟨x, rfl⟩⟩

/-- **A basis of the rescaled Lie subalgebra.** If `b` is a basis of `L` and the scalar `a` is
regular on `L`, then `a • b` is a basis of the Lie subalgebra `a • L`. -/
def smulTop (b : Basis ι R L) (ha : IsSMulRegular L a) : Basis ι R (smulTop R L a) :=
  b.map (smulTopEquiv ha)

@[simp]
theorem coe_smulTop_apply (b : Basis ι R L) (ha : IsSMulRegular L a) (i : ι) :
    (b.smulTop ha i : L) = a • b i :=
  (rfl)

/-- The inclusion `(a * c) • L ≤ c • L` sends the basis `(a * c) • b` to `a` times the basis
`c • b`. -/
theorem inclusion_smulTop_mul_smulTop {c : R} (b : Basis ι R L) (hac : IsSMulRegular L (a * c))
    (i : ι) : inclusion (smulTop_mul_le a c) (b.smulTop hac i) = a • b.smulTop hac.of_mul i :=
  Subtype.ext <| by simp [mul_smul]

end Module.Basis

end
