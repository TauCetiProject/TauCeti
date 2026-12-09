/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import TauCeti.Algebra.Module.LinearMap.EndQuotient
import Mathlib.Algebra.Ring.GeomSum

/-!
# Geometric sums of endomorphisms congruent to the identity

The reduction of endomorphisms over the residue ring, `Ideal.endMapQuot`, agrees with Mathlib's
reduction of linear maps, `LinearMap.reduceModIdeal`. The image of `f ^ n - 1` is the image of
the geometric sum `∑ i < n, f ^ i` under `f - 1`. An endomorphism congruent to the identity modulo
`IM` has geometric sum congruent to scalar multiplication, and taking a power whose exponent lies
in `I` improves the congruence to `I²M`.
-/

public section

open LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Reduction of endomorphisms over the residue ring is Mathlib's reduction of linear maps. -/
theorem Ideal.endMapQuot_eq_reduceModIdeal (I : Ideal R) (f : Module.End R M) :
    Ideal.endMapQuot I M f = LinearMap.reduceModIdeal I f := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (I • (⊤ : Submodule R M)) x
  simp [Ideal.endMapQuot_eq_mapQSMulTop]

namespace Module.End

/-- The image of `f ^ n - 1` is the image of the length-`n` geometric sum of `f` under
`f - 1`. -/
theorem range_pow_sub_one_eq_map_range_geom_sum (f : End R M) (n : ℕ) :
    LinearMap.range (f ^ n - 1) =
      (LinearMap.range (∑ i ∈ Finset.range n, f ^ i)).map (f - 1) := by
  rw [← mul_geom_sum, mul_eq_comp, LinearMap.range_comp]

/-- If `f` is the identity modulo `IM`, its geometric sum of length `n` acts as `n`
modulo `IM`. -/
theorem range_geom_sum_sub_natCast_le (f : End R M) (I : Ideal R) (n : ℕ)
    (hf : LinearMap.range (f - 1) ≤ I • ⊤) :
    LinearMap.range ((∑ i ∈ Finset.range n, f ^ i) - (n : End R M)) ≤ I • ⊤ := by
  have h : Ideal.endMapQ I M f = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.endMapQ I M), ← map_sub, ← RingHom.mem_ker]
    exact (Ideal.mem_ker_endMapQ_iff I M).2 hf
  exact (Ideal.mem_ker_endMapQ_iff I M).1 (by simp [RingHom.mem_ker, h])

/-- If `f` is the identity modulo `IM`, its geometric sum of length `n` agrees with scalar
multiplication by `n` modulo `IM` at every point. -/
theorem geom_sum_apply_sub_smul_mem (f : End R M) (I : Ideal R) (n : ℕ)
    (hf : LinearMap.range (f - 1) ≤ I • ⊤) (x : M) :
    (∑ i ∈ Finset.range n, f ^ i) x - (n : R) • x ∈ I • (⊤ : Submodule R M) := by
  simpa only [LinearMap.sub_apply, natCast_apply_eq_smul, Nat.cast_smul_eq_nsmul] using
    f.range_geom_sum_sub_natCast_le I n hf (LinearMap.mem_range_self _ x)

/-- Raising to a power that lies in `I` improves congruence to the identity from `I` to `I²`. -/
theorem range_pow_sub_one_le_sq_smul (f : End R M) (I : Ideal R) {n : ℕ}
    (hn : (n : R) ∈ I) (hf : LinearMap.range (f - 1) ≤ I • ⊤) :
    LinearMap.range (f ^ n - 1) ≤ I ^ 2 • ⊤ := by
  have hN : LinearMap.range (∑ i ∈ Finset.range n, f ^ i) ≤ I • ⊤ := by
    rintro _ ⟨x, rfl⟩
    simpa only [sub_add_cancel] using (I • (⊤ : Submodule R M)).add_mem
      (f.geom_sum_apply_sub_smul_mem I n hf x)
      (Submodule.smul_mem_smul hn (Submodule.mem_top (x := x)))
  rw [range_pow_sub_one_eq_map_range_geom_sum]
  refine (Submodule.map_mono hN).trans ?_
  rw [Submodule.map_smul'', ← LinearMap.range_eq_map, pow_two, Submodule.mul_smul]
  gcongr

end Module.End
