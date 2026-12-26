/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.Tactic.FastInstance
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Real-linear evaluation and scalar multiplication on the complex plane

A real-linear map out of the complex plane is determined by its values at `1` and `I`.
It lifts to a complex-linear map exactly when it sends `I` to `I • L 1`
(`LinearMap.exists_restrictScalars_eq_iff_apply_I_eq`).
In particular, a complex scalar action decomposes into its real and imaginary parts.
This decomposition applies to any real module structure compatible with the complex action.

For a real-linear map `L` into a complex module, its defect from complex linearity
`e ↦ L e + I • L (I * e)` is conjugate-linear and is therefore determined by its value at `1`.
A real-linear map is unchanged by conjugating its argument exactly when it vanishes at `I`
(`LinearMap.forall_apply_conj_eq_iff`). A real-linear map with `L I = A (L 1)`, for `A`
squaring to `-1`, satisfies `L (b * I) = A (L b)` for every `b`
(`LinearMap.apply_mul_I_eq_of_apply_I_eq`), so it vanishes once it vanishes at one nonzero point
(`LinearMap.eq_zero_of_apply_I_eq_of_apply_eq_zero`), and a real-linear map intertwines
multiplication by `I` with such an `A` exactly when `L I = A (L 1)`
(`LinearMap.forall_apply_I_mul_eq_iff_apply_I_eq`), or equivalently when
`L 1 + A (L I) = 0` (`LinearMap.forall_apply_I_mul_eq_iff`). The same test at `1` decides it
modulo an `A`-invariant submodule (`LinearMap.forall_apply_sub_apply_I_mul_mem_iff`). Two
real-linear maps that anticommute with such structures agree once they agree at one frame vector
(`LinearMap.eq_of_apply_eq_of_anticommute`), so a two-sided Cauchy–Riemann identity is tested at
that vector (`LinearMap.add_comp_comp_eq_smul_iff_apply_one`).
A real linear functional on `ℂ` killing a unit vector `τ` is a multiple of the cross product
`w ↦ (conj τ * w).im` with `τ` (`LinearMap.apply_eq_mul_im_conj_mul`), and this cross product,
measured from a base point, commutes with affine combinations
(`Complex.im_conj_mul_smul_add_smul_sub`).
A real-bilinear map is unchanged by conjugating both arguments exactly when it vanishes at
`(1, I)` and `(I, 1)` (`LinearMap.forall_apply_conj_apply_conj_eq_iff`).
Multiplication by `I` and by `-I` are mutually inverse on any complex multiplication action,
and multiplying twice by `I` is negation in a complex module (`Complex.I_smul_I_smul`).
Multiplication by `I` squares to `-1` as a real-linear endomorphism of a complex module
(`Complex.toLinearMap_I_comp_toLinearMap_I`), so it negates a real scalar multiple it surrounds
(`Complex.I_smul_smul_I_smul`).

A real-linear map between complex modules that commutes with multiplication by `I` is complex
linear (`LinearMap.map_smul_of_map_I_smul`, `LinearMap.complexOfMapISmul`), and one that
anticommutes with it is conjugate-linear (`LinearMap.map_smul_eq_conj_smul_of_map_I_smul`). An
additive map which at each vector either commutes or anticommutes with `I` does one of the two
everywhere (`AddMonoidHom.forall_map_I_smul_eq_or_forall_map_I_smul_eq_neg`), so a real-linear
such map is semilinear for the identity or for complex conjugation
(`LinearMap.exists_algHom_map_smul_of_map_I_smul`). The non-instance `RestrictScalars.realModule`
normalizes the restricted real module at the additive-group parent for use in constructions on real
modules.

Likewise an `ℝ`-algebra map out of the complex plane is determined by its value at `I`, so a
conjugacy `g z = w * f z * w⁻¹` by a unit `w` between two such maps holds everywhere once it holds
at `I` (`Units.conj_complexAlgHom_apply`).

A star-closed complex subspace contains the real and imaginary parts of its elements
(`StarMemClass.realPart_mem` and `StarMemClass.imaginaryPart_mem`).
The real part `ℜ a = (a + a*) / 2` of an element of a complex star module is `a` corrected by
half its skew difference `a* - a` (`TauCeti.realPart_eq_add_half_star_sub`). Every element `a` of
a complex star module is a complex combination of skew-adjoint ones, its skew-adjoint part plus `I`
times the skew-adjoint part of `-I • a` (`TauCeti.skewAdjointPart_add_I_smul_skewAdjointPart`).
Hence, in a complex star algebra, an element commuting with every skew-adjoint element commutes
with everything
(`TauCeti.commute_of_forall_mem_skewAdjoint_commute`). For a real-linear `J`
with `J ∘ J = -1`, the map `a + b i ↦ a - b J` from `ℂ` is multiplicative
(`TauCeti.re_smul_sub_im_smul_apply_mul`). Multiplication by `-I` is a real linear equivalence
from the skew-adjoint onto the self-adjoint elements, with inverse multiplication by `I`
(`skewAdjoint.negISMulEquiv`), extending Mathlib's `skewAdjoint.negISMul`. The self-adjoint
complex numbers are the real ones (`Complex.mem_range_algebraMap_of_isSelfAdjoint`), and `I`, as a
unit, is skew-adjoint (`Complex.val_mk0_I_mem_skewAdjoint`).

A vector lies in the real span of a complex basis exactly when its coordinates are real
(`Module.Basis.mem_span_real_range_iff`). In particular, the real span of the standard basis of
`ι → ℂ` is `ℝ^ι`, the vectors with real entries (`TauCeti.mem_span_real_range_basisFun_iff`).
-/

public section

/-- The restricted real module indexed by the inherited additive-group parent.
This normalizes the inherited additive-monoid instance of the scalar-restriction type alias. -/
@[expose, instance_reducible]
noncomputable def RestrictScalars.realModule (M : Type*) [AddCommGroup M] [Module ℂ M] :
    @Module ℝ (RestrictScalars ℝ ℂ M) Real.semiring
      (instAddCommGroupRestrictScalars ℝ ℂ M).toAddCommMonoid :=
  fast_instance% RestrictScalars.module ℝ ℂ M


namespace LinearMap

/-- A real-linear map out of the complex plane is evaluated in the real basis `(1,I)`. -/
theorem apply_eq_re_smul_one_add_im_smul_I {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (L : ℂ →ₗ[ℝ] F) (z : ℂ) : L z = z.re • L 1 + z.im • L Complex.I := by
  -- Fold the right side into `L` of the real-basis expansion `z.re • 1 + z.im • I = z`.
  rw [← map_smul, ← map_smul, ← map_add]
  simp

/-- A real-linear map out of `ℂ` is the restriction of a complex-linear map exactly when
it sends `I` to `I • ℓ 1`. In normed spaces, Mathlib’s `LinearMap.complexOfReal`
(`Mathlib.Analysis.Complex.Conformal`) constructs the lift in the reverse direction. -/
theorem exists_restrictScalars_eq_iff_apply_I_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [Module ℂ E] [CompatibleSMul ℂ E ℝ ℂ] (ℓ : ℂ →ₗ[ℝ] E) :
    (∃ L : ℂ →ₗ[ℂ] E, L.restrictScalars ℝ = ℓ) ↔ ℓ Complex.I = Complex.I • ℓ 1 := by
  constructor
  · rintro ⟨L, rfl⟩
    simpa only [smul_eq_mul, mul_one, restrictScalars_apply] using L.map_smul Complex.I (1 : ℂ)
  · intro h
    let L := toSpanSingleton ℂ E (ℓ 1)
    have h₁ : L.restrictScalars ℝ 1 = ℓ 1 := by
      rw [restrictScalars_apply, toSpanSingleton_apply_one]
    have hI : L.restrictScalars ℝ Complex.I = ℓ Complex.I := by
      simpa only [L, restrictScalars_apply, toSpanSingleton_apply] using h.symm
    refine ⟨L, ext fun z ↦ ?_⟩
    rw [(L.restrictScalars ℝ).apply_eq_re_smul_one_add_im_smul_I,
      ℓ.apply_eq_re_smul_one_add_im_smul_I, h₁, hI]

/-- Let `a : ℂ → T` be a surjective real-linear map carrying multiplication by `I` to `j`, in the
sense that `a I = j (a 1)`. Two real-linear maps `P Q : T → U` that both anticommute with `j` and
`J`, `P ∘ j = -J ∘ P`, agree as soon as they agree at `a 1`. -/
theorem eq_of_apply_eq_of_anticommute {T U : Type*} [AddCommGroup T] [Module ℝ T]
    [AddCommGroup U] [Module ℝ U] (a : ℂ →ₗ[ℝ] T) (ha : Function.Surjective a)
    (j : T →ₗ[ℝ] T) (J : U →ₗ[ℝ] U) (haI : a Complex.I = j (a 1)) {P Q : T →ₗ[ℝ] U}
    (hP : ∀ w, P (j w) = -J (P w)) (hQ : ∀ w, Q (j w) = -J (Q w)) (h : P (a 1) = Q (a 1)) :
    P = Q := by
  have hI : P (a Complex.I) = Q (a Complex.I) := by rw [haI, hP, hQ, h]
  ext w
  obtain ⟨z, rfl⟩ := ha w
  rw [← comp_apply, ← comp_apply, apply_eq_re_smul_one_add_im_smul_I (P ∘ₗ a),
    apply_eq_re_smul_one_add_im_smul_I (Q ∘ₗ a), comp_apply, comp_apply, comp_apply, comp_apply,
    h, hI]

/-- **A two-sided Cauchy–Riemann identity is tested at one frame vector.** Let `a : ℂ → T` be a
surjective real-linear map with `a I = j (a 1)`, where `j² = -1` on `T` and `J² = -1` on `U`, and
let `N : T → U` anticommute with `j` and `J`. For an injective real-linear `b : U → E` carrying
`J` to `K`, the identity `L + J ∘ L ∘ j = 2 • N` holds exactly when its image under `b` holds at
the frame vector `a 1`, written as `b (L (a 1)) + K (b (L (a I))) = 2 • b (N (a 1))`. -/
theorem add_comp_comp_eq_smul_iff_apply_one {T U E : Type*} [AddCommGroup T] [Module ℝ T]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup E] [Module ℝ E]
    (a : ℂ →ₗ[ℝ] T) (ha : Function.Surjective a) (b : U →ₗ[ℝ] E) (hb : Function.Injective b)
    (j : T →ₗ[ℝ] T) (J : U →ₗ[ℝ] U) (K : E →ₗ[ℝ] E) (L N : T →ₗ[ℝ] U)
    (hj : ∀ w, j (j w) = -w) (hJ : ∀ v, J (J v) = -v)
    (hN : ∀ w, N (j w) = -J (N w)) (haI : a Complex.I = j (a 1))
    (hbJ : ∀ w, b (J w) = K (b w)) :
    L + J ∘ₗ L ∘ₗ j = (2 : ℝ) • N ↔
      b (L (a 1)) + K (b (L (a Complex.I))) = (2 : ℝ) • b (N (a 1)) := by
  have hP (w : T) : (L + J ∘ₗ L ∘ₗ j) (j w) = -J ((L + J ∘ₗ L ∘ₗ j) w) := by
    simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, hj, map_neg,
      map_add, hJ]
    abel
  have hQ (w : T) : ((2 : ℝ) • N) (j w) = -J (((2 : ℝ) • N) w) := by
    simp only [LinearMap.smul_apply, hN, map_smul, smul_neg]
  refine ⟨fun h ↦ ?_, fun h ↦ eq_of_apply_eq_of_anticommute a ha j J haI hP hQ ?_⟩
  · have h1 := congrArg b (LinearMap.congr_fun h (a 1))
    simpa only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.smul_apply, map_add, map_smul, ← haI, hbJ] using h1
  · apply hb
    simpa only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.smul_apply, map_add, map_smul, ← haI, hbJ] using h

end LinearMap

namespace Complex

/-- Multiplication by `-I` undoes multiplication by `I`. -/
theorem I_smul_neg_I_smul {X : Type*} [MulAction ℂ X] (x : X) : I • (-I • x) = x := by
  rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]

/-- Multiplication by `I` undoes multiplication by `-I`. -/
theorem neg_I_smul_I_smul {X : Type*} [MulAction ℂ X] (x : X) : -I • (I • x) = x := by
  rw [smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]

/-- Multiplying twice by `I` is negation. -/
theorem I_smul_I_smul {X : Type*} [AddCommGroup X] [Module ℂ X] (x : X) : I • I • x = -x := by
  rw [smul_smul, I_mul_I, neg_one_smul]

/-- Multiplication by `I` squares to `-1` as a real-linear endomorphism of a complex module. -/
theorem toLinearMap_I_comp_toLinearMap_I {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℝ W]
    [IsScalarTower ℝ ℂ W] :
    DistribSMul.toLinearMap ℝ W I ∘ₗ DistribSMul.toLinearMap ℝ W I = -LinearMap.id :=
  LinearMap.ext fun v ↦ by simp [smul_smul]

/-- Multiplication by `I` on both sides of a real scalar multiplication negates it:
`I • c • I • z = -(c • z)`. -/
theorem I_smul_smul_I_smul {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℝ W]
    [IsScalarTower ℝ ℂ W] (c : ℝ) (z : W) : I • c • I • z = -(c • z) := by
  rw [smul_comm I c, smul_smul I I, I_mul_I, neg_one_smul, smul_neg]

/-- Decompose a complex scalar action into its real and imaginary parts. -/
@[simp]
lemma re_smul_add_im_smul {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V]
    [IsScalarTower ℝ ℂ V] (z : ℂ) (v : V) :
    z.re • v + z.im • (I • v) = z • v := by
  simpa only [LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply, one_smul]
    using (LinearMap.apply_eq_re_smul_one_add_im_smul_I
      ((LinearMap.toSpanSingleton ℂ V v).restrictScalars ℝ) z).symm

end Complex

namespace Submodule

/-- A real submodule of a complex module is the restriction of scalars of a complex submodule
exactly when it is closed under multiplication by `Complex.I`. -/
theorem exists_restrictScalars_eq_iff_I_smul_mem {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module ℂ V] [IsScalarTower ℝ ℂ V] (P : Submodule ℝ V) :
    (∃ Q : Submodule ℂ V, Q.restrictScalars ℝ = P) ↔ ∀ z ∈ P, Complex.I • z ∈ P := by
  constructor
  · rintro ⟨Q, rfl⟩ z hz
    simpa only [restrictScalars_mem] using Q.smul_mem Complex.I
      ((restrictScalars_mem ℝ Q z).1 hz)
  · intro h
    let Q : Submodule ℂ V :=
      { P.toAddSubmonoid with
        smul_mem' := fun c z hz ↦ by
          rw [← Complex.re_smul_add_im_smul c z]
          exact P.add_mem (P.smul_mem c.re hz) (P.smul_mem c.im (h z hz)) }
    refine ⟨Q, Submodule.ext fun z ↦ ?_⟩
    -- Q and P have the same underlying additive submonoid.
    rw [restrictScalars_mem]
    rfl

end Submodule

namespace Module.Basis

/-- A vector lies in the real span of a complex basis exactly when its coordinates are real. -/
theorem mem_span_real_range_iff {ι M : Type*} [AddCommGroup M] [Module ℝ M] [Module ℂ M]
    [IsScalarTower ℝ ℂ M] (b : Basis ι ℂ M) (m : M) :
    m ∈ Submodule.span ℝ (Set.range b) ↔ ∀ i, (b.repr m i).im = 0 := by
  rw [b.mem_span_iff_repr_mem ℝ]
  refine forall_congr' fun i ↦ ⟨?_, fun h ↦ ⟨(b.repr m i).re, Complex.ext (by simp) (by simp [h])⟩⟩
  rintro ⟨r, hr⟩
  simp [← hr]

end Module.Basis

namespace LinearMap

open Complex ComplexConjugate

/-- Rotating `L 1 + I • L I` by the conjugate of `e` gives the derivative of `L` along `e` plus
`I` times its derivative along `I * e`: the map `e ↦ L e + I • L (I * e)` is conjugate-linear. For
`L` the derivative of a map `u` at `w + r e^{iθ}` and `e = e^{iθ}`, these are the radial derivative
and `r⁻¹` times the angular derivative of `(r, θ) ↦ u (w + r e^{iθ})`. -/
theorem conj_smul_apply_one_add_I_smul_apply_I {F : Type*} [AddCommGroup F] [Module ℝ F]
    [Module ℂ F] [IsScalarTower ℝ ℂ F] (L : ℂ →ₗ[ℝ] F) (e : ℂ) :
    conj e • (L 1 + I • L I) = L e + I • L (I * e) := by
  rw [L.apply_eq_re_smul_one_add_im_smul_I e, L.apply_eq_re_smul_one_add_im_smul_I (I * e),
    ← re_smul_add_im_smul (conj e)]
  simp only [mul_re, I_re, I_im, mul_im, conj_re, conj_im, smul_add, smul_smul, I_mul_I]
  module

/-- A real-linear map out of the complex plane is unchanged by conjugating its argument exactly
when it vanishes at `I`. -/
theorem forall_apply_conj_eq_iff {F : Type*} [AddCommGroup F] [Module ℝ F] (L : ℂ →ₗ[ℝ] F) :
    (∀ z, L (conj z) = L z) ↔ L I = 0 := by
  refine ⟨fun h ↦ ?_, fun hL z ↦ ?_⟩
  · -- `L (conj I) = -L I`, so `L I` equals its own negative.
    simpa [neg_eq_iff_add_eq_zero, ← two_smul ℝ] using h I
  · rw [L.apply_eq_re_smul_one_add_im_smul_I (conj z), L.apply_eq_re_smul_one_add_im_smul_I z, hL]
    simp

/-- If a real-linear map out of the complex plane sends `I` to `A (L 1)`, where `A` squares to
`-1`, then so does its precomposition with multiplication by any `b`: `L (b * I) = A (L b)`. -/
theorem apply_mul_I_eq_of_apply_I_eq {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : ℂ →ₗ[ℝ] F) {A : F →ₗ[ℝ] F} (hL : L I = A (L 1)) (hA : ∀ v, A (A v) = -v) (b : ℂ) :
    L (b * I) = A (L b) := by
  rw [L.apply_eq_re_smul_one_add_im_smul_I, L.apply_eq_re_smul_one_add_im_smul_I b, hL]
  simp [hA]
  module

/-- A real-linear map out of the complex plane with `L I = A (L 1)`, where `A` squares to `-1`,
vanishes as soon as it vanishes at a single nonzero point. -/
theorem eq_zero_of_apply_I_eq_of_apply_eq_zero {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : ℂ →ₗ[ℝ] F) {A : F →ₗ[ℝ] F} (hL : L I = A (L 1)) (hA : ∀ v, A (A v) = -v) {w : ℂ}
    (hw : w ≠ 0) (h : L w = 0) : L = 0 := by
  have hwI : L (w * I) = 0 := by rw [L.apply_mul_I_eq_of_apply_I_eq hL hA, h, map_zero]
  ext v
  -- Every `v` is a real combination of `w` and `w * I`.
  have hv : v = (v / w).re • w + (v / w).im • (w * I) :=
    calc v = v / w * w := (div_mul_cancel₀ v hw).symm
      _ = _ := by
        conv_lhs => rw [← re_add_im (v / w)]
        rw [real_smul, real_smul]
        ring
  rw [hv]
  simp [-real_smul, h, hwI]

/-- A real-linear map `L` out of the complex plane intertwines multiplication by `I` with an
endomorphism `A` squaring to `-1` exactly when `L I = A (L 1)`. -/
@[simp]
theorem forall_apply_I_mul_eq_iff_apply_I_eq {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : ℂ →ₗ[ℝ] F) {A : F →ₗ[ℝ] F} (hA : ∀ v, A (A v) = -v) :
    (∀ w, L (I * w) = A (L w)) ↔ L I = A (L 1) := by
  refine ⟨?_, ?_⟩
  · intro h
    rw [← mul_one I, h 1]
  · intro h w
    rw [mul_comm]
    exact L.apply_mul_I_eq_of_apply_I_eq h hA w

/-- A real-linear map `L` out of the complex plane intertwines multiplication by `I` with an
endomorphism `A` squaring to `-1` exactly when `L 1 + A (L I) = 0`: the value at `I` is then
determined by the value at `1`. -/
theorem forall_apply_I_mul_eq_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : ℂ →ₗ[ℝ] F) {A : F →ₗ[ℝ] F} (hA : ∀ v, A (A v) = -v) :
    (∀ w, L (I * w) = A (L w)) ↔ L 1 + A (L I) = 0 := by
  rw [L.forall_apply_I_mul_eq_iff_apply_I_eq hA]
  constructor
  · intro h
    rw [h, hA, add_neg_cancel]
  · intro h
    rw [eq_neg_of_add_eq_zero_left h, map_neg, hA, neg_neg]

/-- A real-linear map `L` out of the complex plane intertwines multiplication by `I` with an
endomorphism `A` squaring to `-1` modulo an `A`-invariant submodule `P` exactly when it does so at
`1`: `A (L w) - L (I * w) ∈ P` for every `w` as soon as `A (L 1) - L I ∈ P`. -/
@[simp]
theorem forall_apply_sub_apply_I_mul_mem_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : ℂ →ₗ[ℝ] F) {A : F →ₗ[ℝ] F} (hA : ∀ v, A (A v) = -v) {P : Submodule ℝ F}
    (hP : ∀ v ∈ P, A v ∈ P) :
    (∀ w, A (L w) - L (I * w) ∈ P) ↔ A (L 1) - L I ∈ P := by
  refine ⟨fun h ↦ by simpa using h 1, fun h w ↦ ?_⟩
  -- The defect at `I` is `-A` of the defect at `1`, and the defect is real linear in `w`.
  have hI : A (L I) - L (I * I) = -A (A (L 1) - L I) := by
    rw [I_mul_I, map_neg, map_sub, hA]
    abel
  have key : A (L w) - L (I * w) = w.re • (A (L 1) - L I) + w.im • (A (L I) - L (I * I)) := by
    rw [L.apply_eq_re_smul_one_add_im_smul_I w, L.apply_eq_re_smul_one_add_im_smul_I (I * w),
      I_mul_I, map_neg]
    simp only [map_add, map_smul, mul_re, mul_im, I_re, I_im]
    module
  rw [key, hI]
  exact P.add_mem (P.smul_mem _ h) (P.smul_mem _ (P.neg_mem (hP _ h)))

/-- A real-bilinear map on the complex plane is unchanged by conjugating both arguments exactly
when `B 1 I = B I 1 = 0`. -/
theorem forall_apply_conj_apply_conj_eq_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    (B : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] F) :
    (∀ v e, B (conj v) (conj e) = B v e) ↔ B 1 I = 0 ∧ B I 1 = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ v e ↦ ?_⟩
  -- Conjugation negates `I` and fixes `1`, so `B 1 I` and `B I 1` equal their own negatives.
  · simpa [neg_eq_iff_add_eq_zero, ← two_smul ℝ] using h 1 I
  · simpa [neg_eq_iff_add_eq_zero, ← two_smul ℝ] using h I 1
  -- Expand both arguments in the real basis `(1, I)`; the mixed terms are the ones that vanish.
  · simp [B.apply_eq_re_smul_one_add_im_smul_I (conj v), B.apply_eq_re_smul_one_add_im_smul_I v,
      (B 1).apply_eq_re_smul_one_add_im_smul_I (conj e), (B 1).apply_eq_re_smul_one_add_im_smul_I e,
      (B I).apply_eq_re_smul_one_add_im_smul_I (conj e), (B I).apply_eq_re_smul_one_add_im_smul_I e,
      h₁, h₂]

/-- A real linear functional on `ℂ` killing a unit vector `τ` is a multiple of the cross product
with `τ`: `f w = f (i τ) (τ × w)`. -/
theorem apply_eq_mul_im_conj_mul {f : ℂ →ₗ[ℝ] ℝ} {τ : ℂ} (hτ : conj τ * τ = 1)
    (hf : f τ = 0) (w : ℂ) : f w = f (I * τ) * (conj τ * w).im := by
  have hw : w = (conj τ * w).re • τ + (conj τ * w).im • (I * τ) := by
    calc w = conj τ * w * τ := by rw [mul_right_comm, hτ, one_mul]
      _ = _ := by
        conv_lhs => rw [← re_add_im (conj τ * w)]
        simp only [real_smul]
        ring
  conv_lhs => rw [hw]
  simp [-real_smul, hf, mul_comm]

end LinearMap

namespace Complex

open ComplexConjugate

/-- The cross product with a fixed vector `c`, measured from a base point `p`, is affine:
it commutes with affine combinations `a • x + b • y`, `a + b = 1`. -/
theorem im_conj_mul_smul_add_smul_sub {a b : ℝ} (hab : a + b = 1) (c x y p : ℂ) :
    (conj c * (a • x + b • y - p)).im = a * (conj c * (x - p)).im + b * (conj c * (y - p)).im := by
  have : a • x + b • y - p = a • (x - p) + b • (y - p) := by
    calc a • x + b • y - p = a • x + b • y - (a + b) • p := by rw [hab, one_smul]
      _ = _ := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [this]
  simp only [real_smul, mul_add, mul_left_comm _ (a : ℂ), mul_left_comm _ (b : ℂ), add_im,
    im_ofReal_mul]

end Complex

namespace StarMemClass

open scoped ComplexStarModule

variable {A : Type*} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]
  {S : Type*} [SetLike S A] [AddMemClass S A] [StarMemClass S A] [SMulMemClass S ℂ A] {M : S}

/-- A star-closed complex subspace contains the real part of each element. -/
theorem realPart_mem {x : A} (hx : x ∈ M) : (ℜ x : A) ∈ M := by
  rw [realPart_apply_coe, ← Complex.coe_smul]
  exact SMulMemClass.smul_mem _ (add_mem hx (star_mem hx))

/-- A star-closed complex subspace contains the imaginary part of each element. -/
theorem imaginaryPart_mem {x : A} (hx : x ∈ M) : (ℑ x : A) ∈ M := by
  simpa only [neg_smul, map_neg, realPart_I_smul, neg_neg] using
    realPart_mem (SMulMemClass.smul_mem (-Complex.I) hx)

end StarMemClass

namespace TauCeti

open scoped ComplexStarModule in
/-- The real part `(a + a*) / 2` is `a` plus half the skew difference `a* - a`. -/
theorem realPart_eq_add_half_star_sub {A : Type*} [AddCommGroup A] [Module ℂ A]
    [StarAddMonoid A] [StarModule ℂ A] (a : A) :
    (ℜ a : A) = a + (2 : ℝ)⁻¹ • (star a - a) := by
  rw [realPart_apply_coe]
  module

/-- An element of a complex star module is its skew-adjoint part plus `I` times the skew-adjoint
part of `-I • a`: every element is a complex combination of skew-adjoint ones. -/
theorem skewAdjointPart_add_I_smul_skewAdjointPart {A : Type*} [AddCommGroup A] [Module ℂ A]
    [StarAddMonoid A] [StarModule ℂ A] (a : A) :
    (skewAdjointPart ℝ a : A) + Complex.I • (skewAdjointPart ℝ (-Complex.I • a) : A) = a := by
  simp only [skewAdjointPart_apply_coe, invOf_eq_inv, star_smul, Complex.star_def, map_neg,
    Complex.conj_I, neg_neg]
  match_scalars <;> simp only [map_inv₀, map_ofNat] <;>
    linear_combination (-1 / 2 : ℂ) * Complex.I_sq

open scoped ComplexStarModule in
/-- In a complex star algebra, an element commuting with every skew-adjoint element commutes with
every element: `a = -I • (I • ℜ a) + I • ℑ a`, where `I • ℜ a` and `I • ℑ a` are skew-adjoint. -/
theorem commute_of_forall_mem_skewAdjoint_commute {A : Type*} [Ring A] [StarRing A]
    [Algebra ℂ A] [StarModule ℂ A] {x : A} (h : ∀ y ∈ skewAdjoint A, Commute y x) (a : A) :
    Commute a x := by
  have hI (b : selfAdjoint A) : Complex.I • (b : A) ∈ skewAdjoint A :=
    Complex.I_smul_mem_skewAdjoint_iff_isSelfAdjoint.mpr b.property
  rw [← realPart_add_I_smul_imaginaryPart a, ← Complex.neg_I_smul_I_smul (ℜ a : A)]
  exact ((h _ (hI _)).smul_left _).add_left (h _ (hI _))

/-- The real span of the standard basis of `ι → ℂ` is `ℝ^ι`, the vectors with real entries. -/
theorem mem_span_real_range_basisFun_iff {ι : Type*} [Finite ι] (w : ι → ℂ) :
    w ∈ Submodule.span ℝ (Set.range (Pi.basisFun ℂ ι)) ↔ ∀ i, (w i).im = 0 := by
  simp [(Pi.basisFun ℂ ι).mem_span_real_range_iff]

/-- When `J ∘ J = -1` for a real-linear `J`, the map `a + b i ↦ a - b J` from `ℂ` is
multiplicative: transforming by `d` and then by `c` is transforming by `c * d`. -/
theorem re_smul_sub_im_smul_apply_mul {V F : Type*} [AddCommGroup V] [Module ℝ V] [FunLike F V V]
    [LinearMapClass F ℝ V V] {J : F} (hJ : ∀ y, J (J y) = -y) (c d : ℂ) (x : V) :
    c.re • (d.re • x - d.im • J x) - c.im • J (d.re • x - d.im • J x) =
      (c * d).re • x - (c * d).im • J x := by
  rw [map_sub, map_smul, map_smul, hJ, Complex.mul_re, Complex.mul_im]
  module

end TauCeti

namespace skewAdjoint

open Complex

variable {A : Type*} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]

/-- **The skew-adjoint elements are `-I` times the self-adjoint ones**: Mathlib's
`skewAdjoint.negISMul`, `a ↦ -I • a`, is a real linear equivalence from the skew-adjoint onto the
self-adjoint elements of a complex star module, with inverse `a ↦ I • a`. -/
def negISMulEquiv : skewAdjoint A ≃ₗ[ℝ] selfAdjoint A :=
  { skewAdjoint.negISMul with
    invFun a := ⟨I • (a : A), I_smul_mem_skewAdjoint_iff_isSelfAdjoint.mpr a.property⟩
    left_inv a := Subtype.ext (skewAdjoint.I_smul_neg_I a)
    right_inv a := Subtype.ext (by simp [smul_smul]) }

@[simp]
theorem coe_negISMulEquiv_apply (a : skewAdjoint A) : (negISMulEquiv a : A) = -I • (a : A) :=
  skewAdjoint.negISMul_apply_coe a

@[simp]
theorem coe_negISMulEquiv_symm_apply (a : selfAdjoint A) :
    (negISMulEquiv.symm a : A) = I • (a : A) :=
  (rfl)

end skewAdjoint

/-- **The self-adjoint complex numbers are the real ones**: `ℝ` is the fixed ring of complex
conjugation. Together with `Complex.val_mk0_I_mem_skewAdjoint`, this supplies the hypotheses of
the quadratic-algebra results of `TauCeti.Algebra.Star.SelfAdjoint.BaseChange` for `ℂ / ℝ`. -/
theorem Complex.mem_range_algebraMap_of_isSelfAdjoint (c : ℂ) (hc : IsSelfAdjoint c) :
    c ∈ Set.range (algebraMap ℝ ℂ) :=
  ⟨c.re, by rw [Complex.coe_algebraMap, ← Complex.conj_eq_iff_re, ← Complex.star_def, hc.star_eq]⟩

/-- **`I` is a skew-adjoint unit of `ℂ`**: the unit `Units.mk0 I I_ne_zero` has value `I`, which is
skew-adjoint by Mathlib's `Complex.I_mem_skewAdjoint`. This is the skew-adjoint unit `t` of the
quadratic-algebra results of `TauCeti.Algebra.Star.SelfAdjoint.BaseChange` for `ℂ / ℝ`. -/
theorem Complex.val_mk0_I_mem_skewAdjoint :
    ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) ∈ skewAdjoint ℂ := by
  rw [Units.val_mk0]
  exact Complex.I_mem_skewAdjoint

section ComplexOfMapISmul

namespace AddMonoidHom

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- An additive map between complex modules which sends each `I • v` either to `I • u v` or to
`-(I • u v)` does so with one common sign. For a real-linear map this makes it complex linear
(`LinearMap.map_smul_of_map_I_smul`) or conjugate linear
(`LinearMap.map_smul_eq_conj_smul_of_map_I_smul`). -/
theorem forall_map_I_smul_eq_or_forall_map_I_smul_eq_neg (u : V →+ W)
    (h : ∀ v, u (Complex.I • v) = Complex.I • u v ∨ u (Complex.I • v) = -(Complex.I • u v)) :
    (∀ v, u (Complex.I • v) = Complex.I • u v) ∨ ∀ v, u (Complex.I • v) = -(Complex.I • u v) := by
  -- If the signs at `v` and `w` differ, the sign at `v + w` forces `u v = 0` or `u w = 0`, and at
  -- a vector with `u v = 0` both signs hold.
  by_contra! hne
  obtain ⟨⟨v, hv⟩, w, hw⟩ := hne
  have hv' := (h v).resolve_left hv
  have hw' := (h w).resolve_right hw
  rcases h (v + w) with h' | h' <;> rw [smul_add, map_add, map_add, hv', hw'] at h'
  · exact hv (by rw [hv']; linear_combination (norm := module) h')
  · exact hw (by rw [hw']; linear_combination (norm := module) h')

end AddMonoidHom

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℝ W] [Module ℂ W] [IsScalarTower ℝ ℂ W]

namespace LinearMap

/-- A real-linear map between complex modules that commutes with multiplication by `I` is
complex linear: `u (z • v) = z • u v`. -/
theorem map_smul_of_map_I_smul (u : V →ₗ[ℝ] W) (h : ∀ v, u (Complex.I • v) = Complex.I • u v)
    (z : ℂ) (v : V) : u (z • v) = z • u v := by
  -- Split `z • v` into real multiples of `v` and `I • v`.
  rw [← Complex.re_smul_add_im_smul z v, map_add, map_smul, map_smul, h,
    Complex.re_smul_add_im_smul]

/-- A real-linear map between complex modules that commutes with multiplication by `I`, as a
complex-linear map. -/
def complexOfMapISmul (u : V →ₗ[ℝ] W) (h : ∀ v, u (Complex.I • v) = Complex.I • u v) :
    V →ₗ[ℂ] W where
  toFun := u
  map_add' := u.map_add
  map_smul' := u.map_smul_of_map_I_smul h

@[simp]
theorem coe_complexOfMapISmul (u : V →ₗ[ℝ] W) (h : ∀ v, u (Complex.I • v) = Complex.I • u v) :
    ⇑(u.complexOfMapISmul h) = u :=
  funext fun _ ↦ rfl

@[simp]
theorem restrictScalars_complexOfMapISmul (u : V →ₗ[ℝ] W)
    (h : ∀ v, u (Complex.I • v) = Complex.I • u v) :
    (u.complexOfMapISmul h).restrictScalars ℝ = u :=
  LinearMap.ext fun _ ↦ rfl

/-- A real-linear map between complex modules that anticommutes with multiplication by `I` is
conjugate-linear: `u (z • v) = conj z • u v`. -/
theorem map_smul_eq_conj_smul_of_map_I_smul (u : V →ₗ[ℝ] W)
    (h : ∀ v, u (Complex.I • v) = -(Complex.I • u v)) (z : ℂ) (v : V) :
    u (z • v) = starRingEnd ℂ z • u v := by
  conv_rhs => rw [← Complex.re_smul_add_im_smul]
  rw [← Complex.re_smul_add_im_smul z v, map_add, map_smul, map_smul, h, Complex.conj_re,
    Complex.conj_im, smul_neg, neg_smul]

/-- A real-linear map between complex modules which sends each `I • v` either to `I • u v` or to
`-(I • u v)` is semilinear for the identity or for complex conjugation. -/
theorem exists_algHom_map_smul_of_map_I_smul (u : V →ₗ[ℝ] W)
    (h : ∀ v, u (Complex.I • v) = Complex.I • u v ∨ u (Complex.I • v) = -(Complex.I • u v)) :
    ∃ σ : ℂ →ₐ[ℝ] ℂ, ∀ (z : ℂ) (v : V), u (z • v) = σ z • u v := by
  rcases u.toAddMonoidHom.forall_map_I_smul_eq_or_forall_map_I_smul_eq_neg h with h | h
  · exact ⟨AlgHom.id ℝ ℂ, u.map_smul_of_map_I_smul h⟩
  · exact ⟨Complex.conjAe.toAlgHom, u.map_smul_eq_conj_smul_of_map_I_smul h⟩

end LinearMap

end ComplexOfMapISmul

namespace Units

/-- **Conjugation of an `ℝ`-algebra map out of `ℂ` is detected on `Complex.I`.** If `g` agrees with
the `w`-conjugate of `f` at `i` then it agrees with it everywhere: conjugation by `w` is an
`ℝ`-algebra automorphism, and `ℝ`-algebra maps out of `ℂ` are determined by their value at `i`. -/
theorem conj_complexAlgHom_apply {A : Type*} [Semiring A] [Algebra ℝ A] (w : Aˣ)
    (f g : ℂ →ₐ[ℝ] A) (h : g Complex.I = (w : A) * f Complex.I * ((w⁻¹ : Aˣ) : A)) (z : ℂ) :
    g z = (w : A) * f z * ((w⁻¹ : Aˣ) : A) := by
  have hfg : g = (MulSemiringAction.toAlgHom ℝ A (ConjAct.toConjAct w)).comp f :=
    Complex.algHom_ext (by simpa [ConjAct.units_smul_def] using h)
  simpa [ConjAct.units_smul_def] using DFunLike.congr_fun hfg z

end Units
