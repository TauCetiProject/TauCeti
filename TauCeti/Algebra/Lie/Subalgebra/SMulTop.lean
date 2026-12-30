/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Subalgebra
public import TauCeti.Algebra.Module.Submodule.Pointwise.SMulTop

/-!
# The rescaled Lie subalgebra `a • L`

For a Lie algebra `L` over a commutative ring `R`, the multiples `a • x` of the elements of `L`
form a Lie subalgebra `LieSubalgebra.smulTop R L a`, since `⁅a • x, a • y⁆ = a • (a • ⁅x, y⁆)`. Its
underlying submodule is `a • ⊤`, so for a regular `a` a basis `b` of `L` gives the basis `a • b`
of the Lie subalgebra `a • L` (`LieSubalgebra.smulTopBasis`, from the module basis
`Module.Basis.smulTop`) and `a • L` is free when `L` is (`LieSubalgebra.free_smulTop`). Every
bracket of `a • L` is divisible by every divisor `c` of `a` inside `a • L`
(`LieSubalgebra.lie_mem_span_singleton_smul_top_of_dvd`), so `a • L` is abelian modulo `c`.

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

/-- **Brackets in `a • L` are divisible by every divisor of `a`.** For `x = a • x'` and
`y = a • y'` in `a • L`, the bracket `⁅x, y⁆ = a • (a • ⁅x', y'⁆)` is `a` times an element of
`a • L`; so if `c ∣ a`, every bracket of `a • L` lies in `c • (a • L)`. For a uniformiser `π` and
`a = πⁿ` with `n ≥ 1`, this says that `πⁿ L` becomes abelian modulo `π`. -/
theorem lie_mem_span_singleton_smul_top_of_dvd {a c : R} (hca : c ∣ a) (x y : smulTop R L a) :
    ⁅x, y⁆ ∈ Ideal.span {c} • (⊤ : Submodule R (smulTop R L a)) := by
  obtain ⟨d, rfl⟩ := hca
  obtain ⟨x', hx⟩ := mem_smulTop.1 x.property
  obtain ⟨y', hy⟩ := mem_smulTop.1 y.property
  have h : ⁅x, y⁆ = c • d • (⟨(c * d) • ⁅x', y'⁆, smul_mem_smulTop _ _⟩ : smulTop R L (c * d)) := by
    ext
    rw [coe_bracket, ← hx, ← hy, smul_lie, lie_smul, SetLike.val_smul, SetLike.val_smul,
      Subtype.coe_mk]
    simp only [smul_smul, mul_assoc]
  rw [h]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self c) Submodule.mem_top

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
  b.coe_smulTop_apply ha i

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
  Submodule.finite_smul_top (R := R) (M := L) a

/-- The inclusion `(a * c) • L ≤ c • L` sends the basis `(a * c) • b` to `a` times the basis
`c • b`. -/
theorem inclusion_smulTopBasis_mul_smulTopBasis {c : R} (b : Module.Basis ι R L)
    (hac : IsSMulRegular L (a * c)) (i : ι) :
    inclusion (smulTop_mul_le a c) (smulTopBasis b hac i) = a • smulTopBasis b hac.of_mul i :=
  Subtype.ext <| by simp [mul_smul]

end Basis

end LieSubalgebra
