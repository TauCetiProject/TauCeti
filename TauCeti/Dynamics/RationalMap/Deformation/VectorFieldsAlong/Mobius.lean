/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.RationalMap.Deformation.VectorFieldsAlong.Basic
public import TauCeti.FieldTheory.RatFunc.Mobius.Basic
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.RingTheory.Coprime.Lemmas

/-!
# Möbius changes of coordinates in the space of vector fields along a rational map

The space `T_f` of holomorphic vector fields along a rational function `f`
(`RatFunc.vectorFieldsAlong`) consists of sections `z ↦ w(z) ∂/∂ζ`, at the point `ζ = f(z)`, of the
pullback of the tangent bundle of the projective line by `f`. A change of coordinates on the source
or on the target of `f` by a linear fractional transformation therefore transports `T_f` to the
corresponding space of the composite map (`f ∘ A` or `B ∘ f`), and this file shows that it does so
isomorphically.

* **Source.** For `A ∈ GL₂(K)`, substituting `A` for `X` (`Matrix.GeneralLinearGroup.mobiusAut A`)
  sends `f` to `f ∘ A` and a vector field `w` along `f` to `w ∘ A`. This is a linear isomorphism
  `T_f ≃ T_{f ∘ A}` (`RatFunc.vectorFieldsAlongMobiusAutEquiv`).
* **Target.** For `a d - b c ≠ 0`, the map `B(ζ) = (a ζ + b) / (c ζ + d)` has derivative
  `B'(ζ) = (a d - b c) / (c ζ + d)²`, and `w ↦ (B' ∘ f) · w` is a linear isomorphism
  `T_f ≃ T_{B ∘ f}` (`RatFunc.vectorFieldsAlongMobiusCompEquiv`), as long as `c f + d ≠ 0`, that
  is, `B ∘ f` is not the constant `∞`.

Composing the two equivalences, for Möbius maps `A` and `B` with `B ∘ f ∘ A` not the constant `∞`
(that is, `c (f ∘ A) + d ≠ 0`), the map `w ↦ (B' ∘ f ∘ A) · (w ∘ A)` is a linear isomorphism from
`T_f` onto `T_g`, `g = B ∘ f ∘ A` (`RatFunc.vectorFieldsAlongMobiusEquiv`). Replacing `A` by `A⁻¹`
gives the form `w ↦ (B' ∘ f ∘ A⁻¹) · (w ∘ A⁻¹)`, `T_f ≃ T_{B ∘ f ∘ A⁻¹}`; in this form,
conjugation `A ∘ f ∘ A⁻¹` is the case `B = A` (`a, b, c, d` the entries of `A`).

The proofs are algebraic. Write `f = P / Q` in lowest terms with `n = max (deg P) (deg Q)`, so that
`T_f = {N / Q² : deg N ≤ 2 n}`. After the substitution, `f ∘ A = P' / Q'` where `P'`, `Q'` are the
homogeneous substitutions of `A` into `P`, `Q` in degree `n` (`Polynomial.homogSubst`); since the
substitution preserves the map degree (`Matrix.GeneralLinearGroup.mapDegree_mobiusAut`), this
representation is again in lowest terms (`RatFunc.isCoprime_of_max_natDegree_le_mapDegree_div`),
and `N / Q²` becomes `N' / Q'²` with `N'` the substitution of `A` into `N` in degree `2 n`. On the
target, `B ∘ f = (a P + b Q) / (c P + d Q)`, again in lowest terms and of the same degree, and
`(B' ∘ f) · N / Q² = (a d - b c) N / (c P + d Q)²`.

## Main results

* `RatFunc.mobiusAut_mem_vectorFieldsAlong_iff`: `w ∘ A ∈ T_{f ∘ A}` if and only if `w ∈ T_f`.
* `RatFunc.vectorFieldsAlongMobiusAutEquiv`: the linear isomorphism `T_f ≃ T_{f ∘ A}`.
* `RatFunc.C_div_sq_mul_mem_vectorFieldsAlong_iff`: `(B' ∘ f) · w ∈ T_{B ∘ f}` if and only if
  `w ∈ T_f`.
* `RatFunc.vectorFieldsAlongMobiusCompEquiv`: the linear isomorphism `T_f ≃ T_{B ∘ f}`.
* `RatFunc.vectorFieldsAlongMobiusEquiv`: the linear isomorphism `T_f ≃ T_{B ∘ f ∘ A}`.

## References

* C. T. McMullen, *Riemann Surfaces, Dynamics and Geometry*, course notes, Harvard University,
  §5.10.
-/

public section

open scoped Polynomial

open Matrix.GeneralLinearGroup

namespace RatFunc

variable {K : Type*} [Field K]

/-! ### Changes of coordinates on the source -/

/-- Substituting a linear fractional transformation `A` carries a holomorphic vector field along
`f` to one along `f ∘ A`. -/
private theorem mobiusAut_mem_vectorFieldsAlong (A : GL (Fin 2) K) {f w : RatFunc K}
    (hw : w ∈ f.vectorFieldsAlong) : mobiusAut A w ∈ (mobiusAut A f).vectorFieldsAlong := by
  obtain ⟨N, hN, rfl⟩ := mem_vectorFieldsAlong_iff.1 hw
  set n := max f.num.natDegree f.denom.natDegree
  set P := f.num.homogSubst n A
  set Q := f.denom.homogSubst n A
  have hQ₀ : Q ≠ 0 :=
    (Polynomial.homogSubst_eq_zero_iff (le_max_right _ _) A.det_ne_zero).not.2 f.denom_ne_zero
  -- `f ∘ A = P / Q`, a representation of degree at most `n = deg f = deg (f ∘ A)`, hence in
  -- lowest terms
  have hf : mobiusAut A f = algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q := by
    rw [mobiusAut_eq_div_homogSubst, mapDegree_def]
  have hmap : (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q).mapDegree = n := by
    rw [← hf, mapDegree_mobiusAut, mapDegree_def]
  have hcop : IsCoprime P Q := isCoprime_of_max_natDegree_le_mapDegree_div hQ₀
    (hmap ▸ max_le (Polynomial.natDegree_homogSubst_le _ _ _)
      (Polynomial.natDegree_homogSubst_le _ _ _))
  rw [hf, mem_vectorFieldsAlong_div_iff hcop hQ₀, ← mapDegree_div_of_isCoprime hcop, hmap]
  -- `N / denom(f)²` becomes `N' / Q²`, with `N'` the substitution of `A` into `N` in degree `2 n`
  refine ⟨N.homogSubst (2 * n) A, Polynomial.natDegree_homogSubst_le _ _ _, ?_⟩
  rw [mobiusAut_algebraMap_div_algebraMap A hN
      (Polynomial.natDegree_pow_le_of_le 2 (le_max_right _ _)),
    Polynomial.sq_homogSubst _ (le_max_right _ _)]

/-- **Möbius changes of coordinates on the source.** Substituting a linear fractional
transformation `A` for `X` identifies the holomorphic vector fields along `f` with those along
`f ∘ A`: `w ∘ A ∈ T_{f ∘ A}` if and only if `w ∈ T_f`. -/
@[simp]
theorem mobiusAut_mem_vectorFieldsAlong_iff {A : GL (Fin 2) K} {f w : RatFunc K} :
    mobiusAut A w ∈ (mobiusAut A f).vectorFieldsAlong ↔ w ∈ f.vectorFieldsAlong := by
  refine ⟨fun h ↦ ?_, mobiusAut_mem_vectorFieldsAlong A⟩
  simpa using mobiusAut_mem_vectorFieldsAlong A⁻¹ h

/-- Substituting `A` maps `T_f` onto `T_{f ∘ A}`. -/
theorem map_vectorFieldsAlong_mobiusAut (A : GL (Fin 2) K) (f : RatFunc K) :
    f.vectorFieldsAlong.map ((mobiusAut A).toLinearEquiv : RatFunc K →ₗ[K] RatFunc K) =
      (mobiusAut A f).vectorFieldsAlong := by
  ext y
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, AlgEquiv.toLinearEquiv_apply]
  refine ⟨?_, fun hy ↦ ⟨(mobiusAut A).symm y, ?_, (mobiusAut A).apply_symm_apply y⟩⟩
  · rintro ⟨w, hw, rfl⟩
    exact mobiusAut_mem_vectorFieldsAlong_iff.2 hw
  · rwa [← mobiusAut_mem_vectorFieldsAlong_iff (A := A), AlgEquiv.apply_symm_apply]

/-- **Möbius changes of coordinates on the source**, as a linear isomorphism `T_f ≃ T_{f ∘ A}`,
`w ↦ w ∘ A`, given by substituting the linear fractional transformation `A` for `X`. -/
noncomputable def vectorFieldsAlongMobiusAutEquiv (f : RatFunc K) (A : GL (Fin 2) K) :
    f.vectorFieldsAlong ≃ₗ[K] (mobiusAut A f).vectorFieldsAlong :=
  (mobiusAut A).toLinearEquiv.ofSubmodules _ _ (map_vectorFieldsAlong_mobiusAut A f)

@[simp]
theorem coe_vectorFieldsAlongMobiusAutEquiv_apply (f : RatFunc K) (A : GL (Fin 2) K)
    (w : f.vectorFieldsAlong) :
    (f.vectorFieldsAlongMobiusAutEquiv A w : RatFunc K) = mobiusAut A w := (rfl)

@[simp]
theorem coe_vectorFieldsAlongMobiusAutEquiv_symm_apply (f : RatFunc K) (A : GL (Fin 2) K)
    (w : (mobiusAut A f).vectorFieldsAlong) :
    ((f.vectorFieldsAlongMobiusAutEquiv A).symm w : RatFunc K) = (mobiusAut A).symm w := (rfl)

/-! ### Changes of coordinates on the target -/

section Target

variable {a b c d : K} {f : RatFunc K}

/-- The multiplier `B' ∘ f = (a d - b c) / (c f + d)²` is nonzero. -/
private theorem C_div_sq_ne_zero (hdet : a * d - b * c ≠ 0) (hf : C c * f + C d ≠ 0) :
    C (a * d - b * c) / (C c * f + C d) ^ 2 ≠ 0 :=
  div_ne_zero ((map_ne_zero C).2 hdet) (pow_ne_zero _ hf)

/-- **Möbius changes of coordinates on the target.** Let `B(ζ) = (a ζ + b) / (c ζ + d)` with
`a d - b c ≠ 0`, and let `f` be a rational function with `c f + d ≠ 0`. Multiplication by
`B' ∘ f = (a d - b c) / (c f + d)²` identifies the holomorphic vector fields along `f` with those
along `B ∘ f`: `(B' ∘ f) · w ∈ T_{B ∘ f}` if and only if `w ∈ T_f`. -/
theorem C_div_sq_mul_mem_vectorFieldsAlong_iff (hdet : a * d - b * c ≠ 0)
    (hf : C c * f + C d ≠ 0) {w : RatFunc K} :
    C (a * d - b * c) / (C c * f + C d) ^ 2 * w ∈
        ((C a * f + C b) / (C c * f + C d)).vectorFieldsAlong ↔
      w ∈ f.vectorFieldsAlong := by
  set n := max f.num.natDegree f.denom.natDegree
  set P := Polynomial.C a * f.num + Polynomial.C b * f.denom
  set Q := Polynomial.C c * f.num + Polynomial.C d * f.denom
  have hden : algebraMap K[X] (RatFunc K) f.denom ≠ 0 := algebraMap_ne_zero f.denom_ne_zero
  -- `x f + y = (x num + y denom) / denom`, with `num` and `denom` treated as opaque elements
  have hlin (x y : K) : C x * f + C y = algebraMap K[X] (RatFunc K)
      (Polynomial.C x * f.num + Polynomial.C y * f.denom) /
        algebraMap K[X] (RatFunc K) f.denom := by
    have h := f.num_div_denom
    simp only [map_add, map_mul, algebraMap_C]
    generalize algebraMap K[X] (RatFunc K) f.num = p at h ⊢
    generalize algebraMap K[X] (RatFunc K) f.denom = q at h hden ⊢
    rw [← h]
    field_simp
  have hfQ : C c * f + C d =
      algebraMap K[X] (RatFunc K) Q / algebraMap K[X] (RatFunc K) f.denom := hlin c d
  have hQ₀ : Q ≠ 0 := by
    rintro h
    rw [hfQ, h, map_zero, zero_div] at hf
    exact hf rfl
  have hg : (C a * f + C b) / (C c * f + C d) =
      algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q := by
    rw [hlin a b, hlin c d, div_div_div_cancel_right₀ hden]
  -- `P = a num + b denom` and `Q = c num + d denom` are relatively prime of degree `n`, since the
  -- coefficient matrix is invertible
  have hcop : IsCoprime P Q := f.isCoprime_num_denom.mul_add_mul_of_isUnit (by
    rw [← map_mul, ← map_mul, ← map_sub]
    exact Polynomial.isUnit_C.2 hdet.isUnit)
  have hmax : max P.natDegree Q.natDegree = n := Polynomial.max_natDegree_C_mul_add_C_mul hdet _ _
  -- in these coordinates the map is `N / denom(f)² ↦ (a d - b c) N / Q²`
  have hC : (C (a * d - b * c) : RatFunc K) ≠ 0 := (map_ne_zero C).2 hdet
  have hQ : algebraMap K[X] (RatFunc K) Q ≠ 0 := algebraMap_ne_zero hQ₀
  rw [hg, mem_vectorFieldsAlong_div_iff hcop hQ₀, mem_vectorFieldsAlong_iff, hmax, hfQ]
  constructor
  · rintro ⟨N, hN, h⟩
    refine ⟨Polynomial.C (a * d - b * c)⁻¹ * N,
      (Polynomial.natDegree_C_mul_le _ _).trans hN, ?_⟩
    simp only [map_mul, map_pow, algebraMap_C, map_inv₀] at h ⊢
    field_simp at h ⊢
    linear_combination h
  · rintro ⟨N, hN, rfl⟩
    refine ⟨Polynomial.C (a * d - b * c) * N,
      (Polynomial.natDegree_C_mul_le _ _).trans hN, ?_⟩
    simp only [map_mul, map_pow, algebraMap_C]
    field_simp

/-- Multiplication by `B' ∘ f = (a d - b c) / (c f + d)²` maps `T_f` onto `T_{B ∘ f}`. -/
theorem map_vectorFieldsAlong_mulLeft (hdet : a * d - b * c ≠ 0) (hf : C c * f + C d ≠ 0) :
    f.vectorFieldsAlong.map (LinearMap.mulLeft K (C (a * d - b * c) / (C c * f + C d) ^ 2)) =
      ((C a * f + C b) / (C c * f + C d)).vectorFieldsAlong := by
  have hu := C_div_sq_ne_zero hdet hf
  ext y
  simp only [Submodule.mem_map, LinearMap.mulLeft_apply]
  refine ⟨?_, fun hy ↦ ⟨(C (a * d - b * c) / (C c * f + C d) ^ 2)⁻¹ * y, ?_, ?_⟩⟩
  · rintro ⟨w, hw, rfl⟩
    exact (C_div_sq_mul_mem_vectorFieldsAlong_iff hdet hf).2 hw
  · rwa [← C_div_sq_mul_mem_vectorFieldsAlong_iff hdet hf, mul_inv_cancel_left₀ hu]
  · rw [mul_inv_cancel_left₀ hu]

/-- **Möbius changes of coordinates on the target**, as a linear isomorphism `T_f ≃ T_{B ∘ f}`,
`w ↦ (B' ∘ f) · w`, for `B(ζ) = (a ζ + b) / (c ζ + d)` with `a d - b c ≠ 0` and `c f + d ≠ 0`. -/
noncomputable def vectorFieldsAlongMobiusCompEquiv (f : RatFunc K) (hdet : a * d - b * c ≠ 0)
    (hf : C c * f + C d ≠ 0) :
    f.vectorFieldsAlong ≃ₗ[K] ((C a * f + C b) / (C c * f + C d)).vectorFieldsAlong :=
  ((Units.mk0 _ (C_div_sq_ne_zero hdet hf)).mulLeftLinearEquiv K (RatFunc K)).ofSubmodules _ _
    (map_vectorFieldsAlong_mulLeft hdet hf)

@[simp]
theorem coe_vectorFieldsAlongMobiusCompEquiv_apply (f : RatFunc K) (hdet : a * d - b * c ≠ 0)
    (hf : C c * f + C d ≠ 0) (w : f.vectorFieldsAlong) :
    (f.vectorFieldsAlongMobiusCompEquiv hdet hf w : RatFunc K) =
      C (a * d - b * c) / (C c * f + C d) ^ 2 * w := (rfl)

@[simp]
theorem coe_vectorFieldsAlongMobiusCompEquiv_symm_apply (f : RatFunc K)
    (hdet : a * d - b * c ≠ 0) (hf : C c * f + C d ≠ 0)
    (w : ((C a * f + C b) / (C c * f + C d)).vectorFieldsAlong) :
    ((f.vectorFieldsAlongMobiusCompEquiv hdet hf).symm w : RatFunc K) =
      (C (a * d - b * c) / (C c * f + C d) ^ 2)⁻¹ * w := (rfl)

end Target

/-! ### Changes of coordinates on the source and on the target -/

section SourceTarget

variable {a b c d : K}

/-- **Möbius changes of coordinates**, as a linear isomorphism `T_f ≃ T_{B ∘ f ∘ A}`,
`w ↦ (B' ∘ f ∘ A) · (w ∘ A)`, for a linear fractional transformation `A` substituted for `X` and
`B(ζ) = (a ζ + b) / (c ζ + d)` with `a d - b c ≠ 0` and `c (f ∘ A) + d ≠ 0`. Applied to `A⁻¹` it is
the isomorphism `w ↦ (B' ∘ f ∘ A⁻¹) · (w ∘ A⁻¹)` from `T_f` onto `T_{B ∘ f ∘ A⁻¹}`. -/
noncomputable def vectorFieldsAlongMobiusEquiv (f : RatFunc K) (A : GL (Fin 2) K)
    (hdet : a * d - b * c ≠ 0) (hf : C c * mobiusAut A f + C d ≠ 0) :
    f.vectorFieldsAlong ≃ₗ[K]
      ((C a * mobiusAut A f + C b) / (C c * mobiusAut A f + C d)).vectorFieldsAlong :=
  (f.vectorFieldsAlongMobiusAutEquiv A).trans
    ((mobiusAut A f).vectorFieldsAlongMobiusCompEquiv hdet hf)

@[simp]
theorem coe_vectorFieldsAlongMobiusEquiv_apply (f : RatFunc K) (A : GL (Fin 2) K)
    (hdet : a * d - b * c ≠ 0) (hf : C c * mobiusAut A f + C d ≠ 0) (w : f.vectorFieldsAlong) :
    (f.vectorFieldsAlongMobiusEquiv A hdet hf w : RatFunc K) =
      C (a * d - b * c) / (C c * mobiusAut A f + C d) ^ 2 * mobiusAut A w := (rfl)

@[simp]
theorem coe_vectorFieldsAlongMobiusEquiv_symm_apply (f : RatFunc K) (A : GL (Fin 2) K)
    (hdet : a * d - b * c ≠ 0) (hf : C c * mobiusAut A f + C d ≠ 0)
    (w : ((C a * mobiusAut A f + C b) / (C c * mobiusAut A f + C d)).vectorFieldsAlong) :
    ((f.vectorFieldsAlongMobiusEquiv A hdet hf).symm w : RatFunc K) =
      (mobiusAut A).symm ((C (a * d - b * c) / (C c * mobiusAut A f + C d) ^ 2)⁻¹ * w) := (rfl)

end SourceTarget

end RatFunc
