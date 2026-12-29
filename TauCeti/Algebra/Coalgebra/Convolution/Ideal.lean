/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.Algebra.Coalgebra.Convolution
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.RingTheory.Nilpotent.UnipotentRoot

/-!
# Convolution algebras with coefficients in an ideal

Let `C` be a coalgebra over `R` and `I` an ideal of a commutative `R`-algebra `B`. A linear map
`f : C → B` has values in `I` exactly when its reduction modulo `I` vanishes
(`Ideal.Quotient.convPostcomp_mkₐ_eq_zero_iff`). Convolution multiplies the ideals of values
(`LinearMap.convMul_apply_mem_ideal_mul`), so the `n`-th convolution power of `f` has values in
`I ^ n` (`LinearMap.convPow_apply_mem_ideal_pow`). So a linear map with values in a nilpotent
ideal is nilpotent for convolution (`WithConv.isNilpotent_of_forall_mem`). If a family of ideals
intersects in `0`, a linear map is determined by its reductions modulo the members of the family
(`WithConv.eq_of_forall_convPostcomp_mkₐ_eq`); for the ideals `(t ^ M)` of a power series ring this
is how identities in the convolution algebra are checked on the finite jet levels.

For points `x` and `y` of a bialgebra, the product differs from `x + y - 1` by the convolution
product `(x - 1) * (y - 1)` (`AlgHom.convMul_apply_sub_eq_sum`). So if `x` and `y` are congruent to
the identity modulo `I`, then the product is `x + y - 1` modulo `I * I`.
-/

public section

open WithConv

variable {R C B : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [CommRing B] [Algebra R B]

namespace Ideal.Quotient

/-- A linear map is killed by reduction modulo `I` exactly when it has values in `I`. -/
theorem convPostcomp_mkₐ_eq_zero_iff {I : Ideal B} {f : WithConv (C →ₗ[R] B)} :
    (Ideal.Quotient.mkₐ R I).convPostcomp f = 0 ↔ ∀ c, f.ofConv c ∈ I := by
  refine ⟨fun hf c => ?_, fun hf => ?_⟩
  · simpa [Ideal.Quotient.eq_zero_iff_mem] using congrArg (fun F => F.ofConv c) hf
  · ext c
    simpa [Ideal.Quotient.eq_zero_iff_mem] using hf c

end Ideal.Quotient

namespace LinearMap

/-- The convolution product of a linear map with values in an ideal `I` and one with values in an
ideal `J` has values in `I * J`. -/
theorem convMul_apply_mem_ideal_mul {B : Type*} [CommSemiring B] [Algebra R B] {I J : Ideal B}
    {f g : WithConv (C →ₗ[R] B)} (hf : ∀ c, f.ofConv c ∈ I) (hg : ∀ c, g.ofConv c ∈ J) (c : C) :
    (f * g).ofConv c ∈ I * J := by
  have hmem := convMul_apply_mem_mul (M := I.restrictScalars R) (N := J.restrictScalars R) hf hg c
  rwa [← Ideal.restrictScalars_mul, Submodule.restrictScalars_mem] at hmem

/-- The `n`-th convolution power of a linear map with values in an ideal `I` has values in
`I ^ n`. -/
theorem convPow_apply_mem_ideal_pow {I : Ideal B} {f : WithConv (C →ₗ[R] B)}
    (hf : ∀ c, f.ofConv c ∈ I) (n : ℕ) (c : C) : (f ^ n).ofConv c ∈ I ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hmem := convPow_apply_mem_pow (M := I.restrictScalars R) hf n c
  rwa [← Submodule.restrictScalars_pow hn.ne'] at hmem

end LinearMap

namespace WithConv

/-- A linear map with values in a nilpotent ideal is nilpotent for convolution. -/
theorem isNilpotent_of_forall_mem {I : Ideal B} (hI : IsNilpotent I) {f : WithConv (C →ₗ[R] B)}
    (hf : ∀ c, f.ofConv c ∈ I) : IsNilpotent f := by
  obtain ⟨n, hn⟩ := hI
  refine ⟨n, ofConv_injective (LinearMap.ext fun c => ?_)⟩
  simpa [hn] using LinearMap.convPow_apply_mem_ideal_pow hf n c

/-- If a family of ideals intersects in `0`, a linear map is determined by its reductions modulo
the members of the family. -/
theorem eq_of_forall_convPostcomp_mkₐ_eq {ι : Sort*} {I : ι → Ideal B} (hI : ⨅ i, I i = ⊥)
    {f f' : WithConv (C →ₗ[R] B)}
    (h : ∀ i, (Ideal.Quotient.mkₐ R (I i)).convPostcomp f =
      (Ideal.Quotient.mkₐ R (I i)).convPostcomp f') : f = f' := by
  rw [← sub_eq_zero]
  refine ofConv_injective (LinearMap.ext fun c => ?_)
  have hmem : (f - f').ofConv c ∈ ⨅ i, I i := Ideal.mem_iInf.2 fun i =>
    Ideal.Quotient.convPostcomp_mkₐ_eq_zero_iff.1 (by rw [map_sub, h i, sub_self]) c
  simpa [hI] using hmem

end WithConv

section

variable {A : Type*} [CommRing A] [Algebra R A] {I : Ideal A} {r : ℕ}

/-- A map is congruent to the unit modulo `I` exactly when its reduction is the unit. -/
theorem Ideal.Quotient.convPostcomp_mkₐ_eq_one_iff {f : WithConv (C →ₗ[R] A)} :
    (Ideal.Quotient.mkₐ R I).convPostcomp f = 1 ↔ ∀ x, (f - 1) x ∈ I := by
  rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mkₐ R I).convPostcomp, ← map_sub]
  exact Ideal.Quotient.convPostcomp_mkₐ_eq_zero_iff

/-- For `r` invertible in `A`, a unipotent `r`-th root of `f` is congruent to `1` if `f` is. -/
theorem IsUnit.sub_one_mem_of_pow (hr : IsUnit (r : A)) {f v : WithConv (C →ₗ[R] A)}
    (hf : ∀ x, (f - 1) x ∈ I) (hv : IsNilpotent (v - 1)) (hvf : v ^ r = f) (x : C) :
    (v - 1) x ∈ I := by
  let π := (Ideal.Quotient.mkₐ R I).convPostcomp (C := C)
  have hr' : IsUnit (r : A ⧸ I) := hr.natCast_of_algebra
  have h : π v = 1 := (IsUnit.existsUnique_isNilpotent_sub_one_and_pow_eq
    (u := (1 : WithConv (C →ₗ[R] A ⧸ I))) hr'.natCast_of_algebra (by simp)).unique
      ⟨by simpa using hv.map π, by
        rw [← map_pow, hvf, Ideal.Quotient.convPostcomp_mkₐ_eq_one_iff.mpr hf]⟩ ⟨by simp, one_pow r⟩
  exact Ideal.Quotient.convPostcomp_mkₐ_eq_one_iff.mp h x

variable {H : Type*} [Semiring H] [Bialgebra R H]

/-- A point congruent to the identity modulo a nilpotent ideal is unipotent for convolution. -/
theorem IsNilpotent.isNilpotent_toLinearMap_sub_one (hI : IsNilpotent I)
    {g : WithConv (H →ₐ[R] A)}
    (hg : ∀ x, g x - algebraMap R A (Coalgebra.counit x) ∈ I) :
    IsNilpotent (toConv g.ofConv.toLinearMap - 1) :=
  WithConv.isNilpotent_of_forall_mem hI (by simpa using hg)

/-- **The product of two points to second order at the identity.** This is the identity
`x * y - (x + y - 1) = (x - 1) * (y - 1)` in the convolution algebra, evaluated at `h` through a
representation of the coproduct of `h`. -/
theorem AlgHom.convMul_apply_sub_eq_sum {ι : Type*} (x y : WithConv (H →ₐ[R] A)) {h : H}
    (𝓡 : Coalgebra.Repr R h ι) :
    (x * y).ofConv h - (x.ofConv h + y.ofConv h - (1 : WithConv (H →ₐ[R] A)).ofConv h) =
      ∑ i ∈ 𝓡.index,
        (x.ofConv (𝓡.left i) - (1 : WithConv (H →ₐ[R] A)).ofConv (𝓡.left i)) *
          (y.ofConv (𝓡.right i) - (1 : WithConv (H →ₐ[R] A)).ofConv (𝓡.right i)) := by
  have hr (a b : WithConv (H →ₐ[R] A)) : (a * b).ofConv h =
      ∑ i ∈ 𝓡.index, a.ofConv (𝓡.left i) * b.ofConv (𝓡.right i) := by
    simp [AlgHom.convMul_apply, ← 𝓡.eq]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← hr, one_mul, mul_one]
  abel

end
