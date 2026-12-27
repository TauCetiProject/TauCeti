/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import TauCeti.Algebra.Module.Submodule.Pointwise.SMulTop

/-!
# The rescaled Lie subalgebra `a • L`

For a module `M` over a commutative semiring `R` and a scalar `a ∈ R` that is regular on `M`,
multiplication by `a` identifies `M` with the pointwise multiple `a • ⊤` of its top submodule
(`Submodule.smulTopEquiv`), so every basis `b` of `M` gives the basis `a • b` of `a • ⊤`
(`Module.Basis.smulTop`) and `a • ⊤` is free when `M` is (`Submodule.free_smul_top`). For any
`a`, the module `a • ⊤` is finite when `M` is.

For a Lie algebra `L` over a commutative ring `R`, the multiples `a • x` of the elements of `L`
form a Lie subalgebra `LieSubalgebra.smulTop R L a`, since `⁅a • x, a • y⁆ = a • (a • ⁅x, y⁆)`. Its
underlying submodule is `a • ⊤`, so for a regular `a` a basis `b` of `L` gives the basis `a • b`
of the Lie subalgebra `a • L` (`LieSubalgebra.smulTopBasis`) and `a • L` is free when `L` is
(`LieSubalgebra.free_smulTop`).

For a Lie lattice `L` over a discrete valuation ring with uniformiser `π`, the Lie subalgebras
`πⁿ • L` are the lattices whose completed enveloping algebras are the deformations
`Û(πⁿ L)_K` of Ardakov and Wadsley.

## References

* K. Ardakov and S. J. Wadsley, *On irreducible representations of compact p-adic analytic
  groups*, Annals of Mathematics 178 (2013), §3.5 and §3.7.
-/

public section

open scoped Pointwise

noncomputable section

namespace Submodule

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {a : R}

/-- Multiplication by a regular scalar `a` as a linear equivalence from `M` onto the pointwise
multiple `a • ⊤` of its top submodule. -/
def smulTopEquiv (ha : IsSMulRegular M a) : M ≃ₗ[R] (a • ⊤ : Submodule R M) :=
  LinearEquiv.ofBijective
    { toFun x := ⟨a • x, smul_mem_pointwise_smul x a ⊤ trivial⟩
      map_add' x y := Subtype.ext (smul_add a x y)
      map_smul' c x := Subtype.ext (smul_comm a c x) }
    ⟨fun x y hxy => ha (congrArg Subtype.val hxy), fun ⟨_, hy⟩ => by
      obtain ⟨x, rfl⟩ := mem_smul_top_iff_exists.1 hy
      exact ⟨x, rfl⟩⟩

@[simp]
theorem coe_smulTopEquiv_apply (ha : IsSMulRegular M a) (x : M) :
    (smulTopEquiv ha x : M) = a • x :=
  (rfl)

@[simp]
theorem smulTopEquiv_symm_apply_mk (ha : IsSMulRegular M a) (x : M) :
    (smulTopEquiv ha).symm ⟨a • x, smul_mem_pointwise_smul x a ⊤ trivial⟩ = x :=
  (smulTopEquiv ha).symm_apply_apply x

/-- The pointwise multiple `a • ⊤` of a free module by a regular scalar `a` is free. -/
theorem free_smul_top [Module.Free R M] (ha : IsSMulRegular M a) :
    Module.Free R (a • ⊤ : Submodule R M) :=
  Module.Free.of_equiv (smulTopEquiv ha)

/-- The pointwise multiple `a • ⊤` of a finite module is finite, as the image of
multiplication by `a`. -/
instance finite_smul_top [Module.Finite R M] (a : R) : Module.Finite R (a • ⊤ : Submodule R M) :=
  Module.Finite.of_surjective
    ((DistribSMul.toLinearMap R M a).codRestrict _ fun x => smul_mem_pointwise_smul x a ⊤ trivial)
    fun ⟨_, hy⟩ => by
      obtain ⟨x, rfl⟩ := mem_smul_top_iff_exists.1 hy
      exact ⟨x, rfl⟩

end Submodule

namespace Module.Basis

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {a : R}

/-- **A basis of a rescaled module.** If `b` is a basis of `M` and the scalar `a` is regular on
`M`, then `a • b` is a basis of the pointwise multiple `a • ⊤` of the top submodule. -/
def smulTop (b : Basis ι R M) (ha : IsSMulRegular M a) : Basis ι R (a • ⊤ : Submodule R M) :=
  b.map (Submodule.smulTopEquiv ha)

@[simp]
theorem coe_smulTop_apply (b : Basis ι R M) (ha : IsSMulRegular M a) (i : ι) :
    (b.smulTop ha i : M) = a • b i :=
  (rfl)

/-- The coordinates of `a • x` in the basis `a • b` are the coordinates of `x` in `b`. -/
@[simp]
theorem repr_smulTop (b : Basis ι R M) (ha : IsSMulRegular M a) (x : M) :
    (b.smulTop ha).repr ⟨a • x, Submodule.smul_mem_pointwise_smul x a ⊤ trivial⟩ = b.repr x := by
  simp [smulTop]

end Module.Basis

end

namespace LieSubalgebra

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The Lie subalgebra `a • L` of the multiples of the elements of `L` by a scalar `a`. Its
underlying submodule is the pointwise multiple `a • ⊤`. -/
def smulTop (a : R) : LieSubalgebra R L where
  toSubmodule := a • ⊤
  lie_mem' {_ _} hx hy := by
    obtain ⟨x, rfl⟩ := Submodule.mem_smul_top_iff_exists.1 hx
    obtain ⟨y, rfl⟩ := Submodule.mem_smul_top_iff_exists.1 hy
    rw [smul_lie, lie_smul]
    exact Submodule.smul_mem_pointwise_smul _ a ⊤ trivial

variable {R L}

@[simp]
theorem toSubmodule_smulTop (a : R) : (smulTop R L a).toSubmodule = a • ⊤ :=
  (rfl)

@[simp]
theorem mem_smulTop {a : R} {x : L} : x ∈ smulTop R L a ↔ ∃ y : L, a • y = x := by
  rw [← mem_toSubmodule, toSubmodule_smulTop, Submodule.mem_smul_top_iff_exists]

theorem smul_mem_smulTop (a : R) (x : L) : a • x ∈ smulTop R L a :=
  mem_smulTop.2 ⟨x, rfl⟩

@[simp]
theorem smulTop_zero : smulTop R L 0 = ⊥ := by
  ext x
  simp [eq_comm]

@[simp]
theorem smulTop_one : smulTop R L 1 = ⊤ :=
  eq_top_iff.2 fun x _ => mem_smulTop.2 ⟨x, one_smul R x⟩

/-- Multiples of `a * c` are multiples of `c`. -/
theorem smulTop_mul_le (a c : R) : smulTop R L (a * c) ≤ smulTop R L c := by
  intro _ hx
  obtain ⟨x, rfl⟩ := mem_smulTop.1 hx
  exact mem_smulTop.2 ⟨a • x, by rw [smul_comm, mul_smul]⟩

section Basis

variable {ι : Type*} {a : R}

/-- **A basis of the rescaled Lie subalgebra.** If `b` is a basis of `L` and the scalar `a` is
regular on `L`, then `a • b` is a basis of the Lie subalgebra `a • L`. This is the module basis
`Module.Basis.smulTop` of `a • ⊤`, the underlying submodule of `a • L` (`toSubmodule_smulTop`). -/
noncomputable def smulTopBasis (b : Module.Basis ι R L) (ha : IsSMulRegular L a) :
    Module.Basis ι R (smulTop R L a) :=
  b.smulTop ha

@[simp]
theorem coe_smulTopBasis_apply (b : Module.Basis ι R L) (ha : IsSMulRegular L a) (i : ι) :
    (smulTopBasis b ha i : L) = a • b i :=
  (rfl)

/-- The coordinates of `a • x` in the basis `a • b` of `a • L` are the coordinates of `x` in
`b`. -/
@[simp]
theorem repr_smulTopBasis (b : Module.Basis ι R L) (ha : IsSMulRegular L a) (x : L) :
    (smulTopBasis b ha).repr ⟨a • x, smul_mem_smulTop a x⟩ = b.repr x :=
  b.repr_smulTop ha x

/-- The Lie subalgebra `a • L` of a free Lie algebra `L` is free for a regular scalar `a`. -/
theorem free_smulTop [Module.Free R L] (ha : IsSMulRegular L a) :
    Module.Free R (smulTop R L a) :=
  Submodule.free_smul_top ha

/-- The Lie subalgebra `a • L` of a finite Lie algebra `L` is finite. -/
instance finite_smulTop [Module.Finite R L] (a : R) : Module.Finite R (smulTop R L a) :=
  Submodule.finite_smul_top a

/-- The inclusion `(a * c) • L ≤ c • L` sends the basis `(a * c) • b` to `a` times the basis
`c • b`. -/
theorem inclusion_smulTopBasis_mul_smulTopBasis {c : R} (b : Module.Basis ι R L)
    (hac : IsSMulRegular L (a * c)) (i : ι) :
    inclusion (smulTop_mul_le a c) (smulTopBasis b hac i) = a • smulTopBasis b hac.of_mul i :=
  Subtype.ext <| by simp [mul_smul]

end Basis

end LieSubalgebra
