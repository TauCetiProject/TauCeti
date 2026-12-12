/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.Algebra.Coalgebra.Convolution

/-!
# Convolution algebras with coefficients in an ideal

Let `C` be a coalgebra over `R` and `I` an ideal of a commutative `R`-algebra `B`. A linear map
`f : C → B` has values in `I` exactly when its reduction modulo `I` vanishes
(`Ideal.Quotient.convPostcomp_mkₐ_eq_zero_iff`), and then its `n`-th convolution power has values
in `I ^ n` (`LinearMap.convPow_apply_mem_ideal_pow`). So a linear map with values in a nilpotent
ideal is nilpotent for convolution (`WithConv.isNilpotent_of_forall_mem`). If a family of ideals
intersects in `0`, a linear map is determined by its reductions modulo the members of the family
(`WithConv.eq_of_forall_convPostcomp_mkₐ_eq`); for the ideals `(t ^ M)` of a power series ring this
is how identities in the convolution algebra are checked on the finite jet levels.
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
