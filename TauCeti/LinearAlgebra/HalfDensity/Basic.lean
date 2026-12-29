/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Density.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Half-densities on real vector spaces

A `HalfDensity V m` is a real-valued function on `m`-tuples of vectors of `V` transforming by the
positive square root `√|det T|` of the absolute determinant of an ambient linear endomorphism `T`.
As for `TauCeti.Density`, geometric applications take `m` to be the dimension of `V`, values may be
negative, and no orientation is chosen.

Half-densities are the functions `TauCeti.CharDensity χ V m` for the character `χ = √|·|` of the
determinant (`TauCeti.sqrtAbsHom`). Their vector space structure, their coordinate in a basis
(`Module.Basis.charDensityEquiv`) and their transport along linear equivalences
(`LinearEquiv.mapCharDensity`) are those of `TauCeti.LinearAlgebra.CharDensity.Basic`.

The space of half-densities is the positive square root of the space of densities:

* the product of two half-densities is a density, bilinearly (`TauCeti.HalfDensity.mul`), and the
  square of a half-density is nonnegative;
* a nonnegative density `ρ` is the square of the half-density `v ↦ √(ρ v)`
  (`TauCeti.Density.sqrt`, `TauCeti.Density.mul_sqrt_self`);
* in top degree, half-densities with equal squares agree up to sign
  (`Module.Basis.halfDensity_mul_self_eq_mul_self_iff`).

Products are compatible with transport (`LinearEquiv.mapCharDensity_mul`).

The underlying construction adapts Li Xuanji’s implementation of densities in Tau Ceti PR #22145,
through `TauCeti.LinearAlgebra.CharDensity.Basic`.

## References

* W. Graham, D. A. Vogan, Jr.,
  [*Geometric quantization for nilpotent coadjoint orbits*](https://math.mit.edu/~dav/quant.pdf),
  Definition 5.5.
* N. M. J. Woodhouse, *Geometric Quantization*, second edition, Oxford, 1992.
-/

public section

namespace TauCeti

/-- The multiplicative character `x ↦ √|x|` of the real numbers. -/
noncomputable def sqrtAbsHom : ℝ →*₀ ℝ where
  toFun x := √|x|
  map_zero' := by rw [abs_zero, Real.sqrt_zero]
  map_one' := by rw [abs_one, Real.sqrt_one]
  map_mul' x y := by rw [abs_mul, Real.sqrt_mul (abs_nonneg x)]

@[simp]
theorem sqrtAbsHom_apply (x : ℝ) : sqrtAbsHom x = √|x| := (rfl)

/-- The character `√|·|` is continuous. -/
instance : Fact (ContinuousOn sqrtAbsHom {0}ᶜ) :=
  ⟨(continuous_abs.sqrt.congr fun x ↦ (sqrtAbsHom_apply x).symm).continuousOn⟩

/-- A top-dimensional half-density, expressed on `m`-tuples by the transformation law with the
square root of the absolute determinant. The top-dimensional case has `m = Module.finrank ℝ V`.
Values may be negative; positivity is not part of the carrier. -/
abbrev HalfDensity (V : Type*) [AddCommGroup V] [Module ℝ V] (m : ℕ) :=
  CharDensity sqrtAbsHom V m

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}

namespace HalfDensity

/-- The half-density transformation law in function-coercion notation. -/
theorem comp_apply (μ : HalfDensity V m) (T : V →ₗ[ℝ] V) (v : Fin m → V) :
    μ (T ∘ v) = √|LinearMap.det T| * μ v := by
  rw [CharDensity.comp_apply, sqrtAbsHom_apply]

/-- A half-density evaluated on an arbitrary tuple is its value on a basis multiplied by the
square root of the absolute determinant of that tuple. -/
theorem apply_eq_sqrt_abs_det_mul (μ : HalfDensity V m) (b : Module.Basis (Fin m) ℝ V)
    (v : Fin m → V) : μ v = √|b.det v| * μ b := by
  rw [μ.apply_eq_char_det_mul b v, sqrtAbsHom_apply]

/-! ### Products of half-densities -/

/-- The pointwise product of two half-densities, the underlying function of
`TauCeti.HalfDensity.mul`. -/
private noncomputable def mulAux (μ ν : HalfDensity V m) : Density V m where
  toFun v := μ v * ν v
  map_comp T v := by
    rw [comp_apply, comp_apply, mul_mul_mul_comm, Real.mul_self_sqrt (abs_nonneg _), absHom_apply]

private theorem mulAux_apply (μ ν : HalfDensity V m) (v : Fin m → V) :
    mulAux μ ν v = μ v * ν v := rfl

/-- **The product of two half-densities is a density.** The product `v ↦ μ v * ν v`, as a bilinear
map. -/
noncomputable def mul : HalfDensity V m →ₗ[ℝ] HalfDensity V m →ₗ[ℝ] Density V m :=
  LinearMap.mk₂ ℝ mulAux
    (fun μ₁ μ₂ ν ↦ CharDensity.ext fun v ↦ by
      simp only [CharDensity.add_apply, mulAux_apply, add_mul])
    (fun c μ ν ↦ CharDensity.ext fun v ↦ by
      simp only [CharDensity.smul_apply, mulAux_apply, smul_mul_assoc])
    (fun μ ν₁ ν₂ ↦ CharDensity.ext fun v ↦ by
      simp only [CharDensity.add_apply, mulAux_apply, mul_add])
    (fun c μ ν ↦ CharDensity.ext fun v ↦ by
      simp only [CharDensity.smul_apply, mulAux_apply, mul_smul_comm])

@[simp]
theorem mul_apply (μ ν : HalfDensity V m) (v : Fin m → V) : mul μ ν v = μ v * ν v :=
  (rfl)

protected theorem mul_comm (μ ν : HalfDensity V m) : mul μ ν = mul ν μ :=
  CharDensity.ext fun v ↦ by rw [mul_apply, mul_apply, _root_.mul_comm]

/-- The square of a half-density is a nonnegative density. -/
theorem mul_self_apply_nonneg (μ : HalfDensity V m) (v : Fin m → V) : 0 ≤ mul μ μ v := by
  rw [mul_apply]
  exact mul_self_nonneg _

end HalfDensity

/-! ### Square roots of densities -/

namespace Density

/-- The square root of a density: the half-density `v ↦ √(ρ v)`. Where `ρ` is negative it takes the
value zero. -/
noncomputable def sqrt (ρ : Density V m) : HalfDensity V m where
  toFun v := √(ρ v)
  map_comp T v := by
    rw [comp_apply, Real.sqrt_mul (abs_nonneg _), sqrtAbsHom_apply]

@[simp]
theorem sqrt_apply (ρ : Density V m) (v : Fin m → V) : ρ.sqrt v = √(ρ v) :=
  (rfl)

@[simp]
theorem sqrt_zero : (0 : Density V m).sqrt = 0 :=
  CharDensity.ext fun v ↦ by
    rw [sqrt_apply, CharDensity.zero_apply, CharDensity.zero_apply, Real.sqrt_zero]

/-- A nonnegative density is the square of its square root. -/
@[simp]
theorem mul_sqrt_self {ρ : Density V m} (hρ : ∀ v, 0 ≤ ρ v) :
    HalfDensity.mul ρ.sqrt ρ.sqrt = ρ :=
  CharDensity.ext fun v ↦ by rw [HalfDensity.mul_apply, sqrt_apply, Real.mul_self_sqrt (hρ v)]

/-- The square root of the square of a half-density is its absolute value. -/
theorem sqrt_mul_self_apply (μ : HalfDensity V m) (v : Fin m → V) :
    (HalfDensity.mul μ μ).sqrt v = |μ v| := by
  rw [sqrt_apply, HalfDensity.mul_apply, Real.sqrt_mul_self_eq_abs]

end Density

end TauCeti

open TauCeti

variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V'] {m : ℕ}

/-- In top degree the product of two half-densities vanishes only when one of them does. -/
theorem Module.Basis.halfDensity_mul_eq_zero_iff (b : Module.Basis (Fin m) ℝ V)
    {μ ν : HalfDensity V m} : HalfDensity.mul μ ν = 0 ↔ μ = 0 ∨ ν = 0 := by
  rw [← CharDensity.apply_basis_eq_zero_iff _ b, HalfDensity.mul_apply, mul_eq_zero,
    CharDensity.apply_basis_eq_zero_iff, CharDensity.apply_basis_eq_zero_iff]

/-- In top degree two half-densities have the same square exactly when they agree up to sign. -/
theorem Module.Basis.halfDensity_mul_self_eq_mul_self_iff (b : Module.Basis (Fin m) ℝ V)
    {μ ν : HalfDensity V m} :
    HalfDensity.mul μ μ = HalfDensity.mul ν ν ↔ μ = ν ∨ μ = -ν := by
  constructor
  · intro h
    have hb : μ b * μ b = ν b * ν b := by
      rw [← HalfDensity.mul_apply, h, HalfDensity.mul_apply]
    rcases mul_self_eq_mul_self_iff.1 hb with h | h
    · exact .inl (b.charDensity_ext h)
    · exact .inr (b.charDensity_ext (by rw [h, CharDensity.neg_apply]))
  · rintro (rfl | rfl)
    · rfl
    · exact CharDensity.ext fun v ↦ by
        simp only [HalfDensity.mul_apply, CharDensity.neg_apply, neg_mul_neg]

/-- Transport along a linear equivalence is compatible with products of half-densities. -/
theorem LinearEquiv.mapCharDensity_mul (e : V ≃ₗ[ℝ] V') (μ ν : HalfDensity V m) :
    e.mapCharDensity (HalfDensity.mul μ ν) =
      HalfDensity.mul (e.mapCharDensity μ) (e.mapCharDensity ν) :=
  CharDensity.ext fun v ↦ by simp only [LinearEquiv.mapCharDensity_apply, HalfDensity.mul_apply]
